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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Appendix A: Triangle Hide Lemma and Separating-Line Crossing Helper

This module formalizes:
1. `orient_comb₃`: affine-combination linearity of `orient` for three points.
2. `mem_interior_triangle_iff`: barycentric characterization of the open interior of a
   non-degenerate triangle `△ abc`.
3. **Lemma A.1 (`lem:triangleHide`)**: barycentric pigeonhole proof that any segment meeting the
   interior of a triangle `△ abc` has an endpoint-to-vertex segment meeting `interior (△ abc)`.
4. `segCross_of_lineCross_TTI`: when `p, q ∉ convexHull ℝ C` and `openSegment ℝ p q` meets
   `convexHull ℝ C`, any `CC`-segment crossing `lineThrough p q` properly crosses `s(p, q)`.
-/

public section

namespace Papers.arxiv_2307_00853

/-- Linearity of `orient u v` on a 3-point affine combination. -/
theorem orient_comb₃ (u v a b c : Point) {la lb lc : ℝ} (hsum : la + lb + lc = 1) :
    orient u v (la • a + lb • b + lc • c) =
      la * orient u v a + lb * orient u v b + lc * orient u v c := by
  rw [orient_eq, orient_eq, orient_eq, orient_eq]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hu0 : (v 1 - u 1) * u 0 * (la + lb + lc) = (v 1 - u 1) * u 0 := by rw [hsum, mul_one]
  have hu1 : (v 0 - u 0) * u 1 * (la + lb + lc) = (v 0 - u 0) * u 1 := by rw [hsum, mul_one]
  linear_combination hu1 - hu0

/-- Barycentric characterization of the open interior of a non-degenerate triangle `△(a, b, c)`:
`z ∈ interior (convexHull ℝ {a, b, c})` iff all three normalized orientations are strictly
positive. -/
theorem mem_interior_triangle_iff {a b c z : Point} (habc : orient a b c ≠ 0) :
    z ∈ interior (convexHull ℝ ({a, b, c} : Set Point)) ↔
      0 < orient b c z / orient a b c ∧
      0 < orient c a z / orient a b c ∧
      0 < orient a b z / orient a b c := by
  let la : Point → ℝ := fun x ↦ orient b c x / orient a b c
  let lb : Point → ℝ := fun x ↦ orient c a x / orient a b c
  let lc : Point → ℝ := fun x ↦ orient a b x / orient a b c
  have hsum : ∀ x : Point, la x + lb x + lc x = 1 := fun x ↦ by
    dsimp only [la, lb, lc]; field_simp [habc]
    rw [orient_eq, orient_eq, orient_eq, orient_eq]; ring
  have hcomb : ∀ x : Point, la x • a + lb x • b + lc x • c = x := fun x ↦ by
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    dsimp only [la, lb, lc]; field_simp [habc]
    rw [orient_eq, orient_eq, orient_eq, orient_eq]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue]; ring
    · simp only [Fin.mk_one, Fin.isValue]; ring
  have hcont_or : ∀ u v : Point, Continuous (fun x : Point ↦ orient u v x) := fun u v ↦ by
    have hfn : (fun x : Point ↦ orient u v x) =
        fun x ↦ (v 0 - u 0) * (x 1 - u 1) - (v 1 - u 1) * (x 0 - u 0) := by
      ext x; exact orient_eq u v x
    rw [hfn]
    fun_prop
  have hcont_la : Continuous la := (hcont_or b c).div_const _
  have hcont_lb : Continuous lb := (hcont_or c a).div_const _
  have hcont_lc : Continuous lc := (hcont_or a b).div_const _
  constructor
  · intro hz
    have hnonneg : ∀ x ∈ convexHull ℝ ({a, b, c} : Set Point),
        0 ≤ la x ∧ 0 ≤ lb x ∧ 0 ≤ lc x := by
      let S_pos : Set Point := {x | 0 ≤ la x ∧ 0 ≤ lb x ∧ 0 ≤ lc x}
      have hconvS : Convex ℝ S_pos := by
        intro x hx y hy c₁ c₂ hc₁ hc₂ hcsum
        change 0 ≤ la x ∧ 0 ≤ lb x ∧ 0 ≤ lc x at hx
        change 0 ≤ la y ∧ 0 ≤ lb y ∧ 0 ≤ lc y at hy
        change 0 ≤ la (c₁ • x + c₂ • y) ∧ 0 ≤ lb (c₁ • x + c₂ • y) ∧ 0 ≤ lc (c₁ • x + c₂ • y)
        dsimp only [la, lb, lc] at hx hy ⊢
        rw [orient_comb₂ _ _ _ _ hcsum, orient_comb₂ _ _ _ _ hcsum, orient_comb₂ _ _ _ _ hcsum,
          add_div, add_div, add_div, mul_div_assoc, mul_div_assoc, mul_div_assoc, mul_div_assoc,
          mul_div_assoc, mul_div_assoc]
        exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
      apply convexHull_min _ hconvS
      intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      change 0 ≤ la x ∧ 0 ≤ lb x ∧ 0 ≤ lc x
      dsimp only [la, lb, lc]
      have hcyc1 : orient b c a = orient a b c := by rw [orient_eq, orient_eq]; ring
      have hcyc2 : orient c a b = orient a b c := by rw [orient_eq, orient_eq]; ring
      rcases hx with rfl | rfl | rfl
      · rw [hcyc1, div_self habc, orient_self_right, zero_div,
          orient_self_left, zero_div]; norm_num
      · rw [orient_self_left, zero_div, hcyc2, div_self habc,
          orient_self_right, zero_div]; norm_num
      · rw [orient_self_right, zero_div, orient_self_left, zero_div,
          div_self habc]; norm_num
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
    have hpos_of : ∀ (u v w : Point), orient u v w = orient a b c →
        (∀ x ∈ convexHull ℝ ({a, b, c} : Set Point), 0 ≤ orient u v x / orient a b c) →
        0 < orient u v z / orient a b c := by
      intro u v w h_eq hge
      have hge_z := hge z (interior_subset hz)
      rcases lt_or_eq_of_le hge_z with hgt | heq0
      · exact hgt
      · exfalso
        have hwu : w ≠ u := fun h ↦ by
          subst h; rw [orient_self_left] at h_eq; exact habc h_eq.symm
        have hnorm : 0 < ‖w - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwu)
        set t := ε / (2 * ‖w - u‖)
        have ht0 : 0 < t := div_pos hε (by positivity)
        set x := z - t • (w - u)
        have hx_ball : x ∈ Metric.ball z ε := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub : x - z = -(t • (w - u)) := by dsimp only [x]; abel
          rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg ht0.le]
          dsimp only [t]; field_simp [hnorm.ne']; linarith
        have hx_ge := hge x (interior_subset (hball hx_ball))
        have hx_or : orient u v x = orient u v z - t * orient u v w := by
          dsimp only [x]; rw [orient_eq, orient_eq, orient_eq]
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have hx_div : orient u v x / orient a b c = orient u v z / orient a b c - t := by
          rw [hx_or, h_eq, sub_div, mul_div_cancel_right₀ _ habc]
        linarith
    refine ⟨hpos_of b c a (by rw [orient_eq, orient_eq]; ring) (fun x hx ↦ (hnonneg x hx).1),
      hpos_of c a b (by rw [orient_eq, orient_eq]; ring) (fun x hx ↦ (hnonneg x hx).2.1),
      hpos_of a b c rfl (fun x hx ↦ (hnonneg x hx).2.2)⟩
  · rintro ⟨ha, hb, hc⟩
    let U : Set Point := {x | 0 < la x ∧ 0 < lb x ∧ 0 < lc x}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const hcont_la).inter
        ((isOpen_lt continuous_const hcont_lb).inter (isOpen_lt continuous_const hcont_lc))
    have hU_sub : U ⊆ convexHull ℝ ({a, b, c} : Set Point) := by
      intro x ⟨h1, h2, h3⟩
      have h12 : 0 < la x + lb x := add_pos h1 h2
      have hxy : (la x / (la x + lb x)) • a + (lb x / (la x + lb x)) • b ∈
          convexHull ℝ ({a, b, c} : Set Point) :=
        convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp)) (div_nonneg h1.le h12.le) (div_nonneg h2.le h12.le)
          (by field_simp [h12.ne'])
      have hx_eq : x = (la x + lb x) •
          ((la x / (la x + lb x)) • a + (lb x / (la x + lb x)) • b) + lc x • c := by
        conv_lhs => rw [← hcomb x]
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [h12.ne']
      rw [hx_eq]
      exact convex_convexHull ℝ _ hxy (subset_convexHull ℝ _ (by simp)) h12.le h3.le (hsum x)
    exact interior_maximal hU_sub hU_open ⟨ha, hb, hc⟩

/-- **Lemma A.1 (`lem:triangleHide`)**: For any triangle `△ abc` and any segment `pq` intersecting
`interior (convexHull ℝ {a, b, c})`, at least one of the six segments `pa, pb, pc, qa, qb, qc`
intersects `interior (convexHull ℝ {a, b, c})`. -/
theorem lem_triangleHide {a b c p q : Point}
    (hinter : (segment ℝ p q ∩ interior (convexHull ℝ ({a, b, c} : Set Point))).Nonempty) :
    ∃ x ∈ ({p, q} : Finset Point), ∃ y ∈ ({a, b, c} : Finset Point),
      (openSegment ℝ x y ∩ interior (convexHull ℝ ({a, b, c} : Set Point))).Nonempty := by
  classical
  obtain ⟨m, ⟨α, β, hα0, hβ0, hαβ, hm_eq⟩, hm_int⟩ := hinter
  have habc : orient a b c ≠ 0 := by
    intro h0
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior m hm_int
    by_cases hab : a = b
    · subst hab
      by_cases hac : a = c
      · subst hac
        have hsub : convexHull ℝ ({a, a, a} : Set Point) ⊆ {a} := by
          apply convexHull_min _ (convex_singleton a)
          intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl | rfl <;> rfl
        set x : Point := m + WithLp.toLp 2 ![ε / 2, 0]
        have hx_ball : x ∈ Metric.ball m ε := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub' : x - m = WithLp.toLp 2 ![ε / 2, 0] := by dsimp only [x]; abel
          rw [hsub', EuclideanSpace.norm_eq]
          simp [Fin.sum_univ_two, Real.sqrt_sq (by linarith : 0 ≤ ε / 2)]; linarith
        have hm_a : m = a := hsub (interior_subset hm_int)
        have hx_a : x = a := hsub (interior_subset (hball hx_ball))
        have := congrArg (fun pt : Point ↦ pt 0) (hx_a.trans hm_a.symm)
        simp [x] at this; linarith
      · obtain ⟨v, hv_ne, c₀, hnorm⟩ := (isLine_lineThrough hac).exists_normal
        have hsub : ∀ z ∈ convexHull ℝ ({a, a, c} : Set Point), inner ℝ v z = c₀ := by
          let L : Set Point := {z | inner ℝ v z = c₀}
          have hconvL : Convex ℝ L := by
            intro u hu w hw t₁ t₂ _ _ ht
            change inner ℝ v u = c₀ at hu; change inner ℝ v w = c₀ at hw
            change inner ℝ v (t₁ • u + t₂ • w) = c₀
            rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hu, hw]
            linear_combination c₀ * ht
          apply convexHull_min _ hconvL
          intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl | rfl
          · exact (hnorm z).mp ((mem_lineThrough_iff_orient_eq_zero hac).mpr (orient_self_left _ _))
          · exact (hnorm z).mp ((mem_lineThrough_iff_orient_eq_zero hac).mpr (orient_self_left _ _))
          · exact (hnorm z).mp
              ((mem_lineThrough_iff_orient_eq_zero hac).mpr (orient_self_right _ _))
        exact notMem_interior_convexHull_of_forall_inner_ge hv_ne
          (fun z hz ↦ by
            have := hsub z (subset_convexHull ℝ _ hz); have := hsub m (interior_subset hm_int)
            linarith) hm_int
    · obtain ⟨v, hv_ne, c₀, hnorm⟩ := (isLine_lineThrough hab).exists_normal
      have hsub : ∀ z ∈ convexHull ℝ ({a, b, c} : Set Point), inner ℝ v z = c₀ := by
        let L : Set Point := {z | inner ℝ v z = c₀}
        have hconvL : Convex ℝ L := by
          intro u hu w hw t₁ t₂ _ _ ht
          change inner ℝ v u = c₀ at hu; change inner ℝ v w = c₀ at hw
          change inner ℝ v (t₁ • u + t₂ • w) = c₀
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hu, hw]
          linear_combination c₀ * ht
        apply convexHull_min _ hconvL
        intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl
        · exact (hnorm z).mp ((mem_lineThrough_iff_orient_eq_zero hab).mpr (orient_self_left _ _))
        · exact (hnorm z).mp ((mem_lineThrough_iff_orient_eq_zero hab).mpr (orient_self_right _ _))
        · exact (hnorm z).mp ((mem_lineThrough_iff_orient_eq_zero hab).mpr h0)
      exact notMem_interior_convexHull_of_forall_inner_ge hv_ne
        (fun z hz ↦ by
          have := hsub z (subset_convexHull ℝ _ hz); have := hsub m (interior_subset hm_int)
          linarith) hm_int
  -- Barycentric pigeonhole!
  let la : Point → ℝ := fun x ↦ orient b c x / orient a b c
  let lb : Point → ℝ := fun x ↦ orient c a x / orient a b c
  let lc : Point → ℝ := fun x ↦ orient a b x / orient a b c
  obtain ⟨hma, hmb, hmc⟩ := (mem_interior_triangle_iff habc).mp hm_int
  have hma_or : 0 < la p ∨ 0 < la q := by
    have h1 : la m = α * la p + β * la q := by
      dsimp only [la]; rw [← hm_eq, orient_comb₂ _ _ _ _ hαβ, add_div, mul_div_assoc, mul_div_assoc]
    by_contra h; push Not at h; nlinarith
  have hmb_or : 0 < lb p ∨ 0 < lb q := by
    have h1 : lb m = α * lb p + β * lb q := by
      dsimp only [lb]; rw [← hm_eq, orient_comb₂ _ _ _ _ hαβ, add_div, mul_div_assoc, mul_div_assoc]
    by_contra h; push Not at h; nlinarith
  have hmc_or : 0 < lc p ∨ 0 < lc q := by
    have h1 : lc m = α * lc p + β * lc q := by
      dsimp only [lc]; rw [← hm_eq, orient_comb₂ _ _ _ _ hαβ, add_div, mul_div_assoc, mul_div_assoc]
    by_contra h; push Not at h; nlinarith
  have hhit_a : ∀ x : Point, 0 < lb x → 0 < lc x →
      (openSegment ℝ x a ∩ interior (convexHull ℝ ({a, b, c} : Set Point))).Nonempty := by
    intro x hxb hxc
    set s : ℝ := if 0 < la x then 1 / 2 else (1 - la x) / (2 - la x)
    have hs0 : 0 < s := by
      dsimp only [s]; split_ifs with h
      · norm_num
      · push Not at h; exact div_pos (by linarith) (by linarith)
    have hs1 : s < 1 := by
      dsimp only [s]; split_ifs with h
      · norm_num
      · push Not at h; exact (div_lt_one (by linarith)).mpr (by linarith)
    have hla_pos : 0 < (1 - s) * la x + s := by
      dsimp only [s]; split_ifs with h
      · linarith
      · push Not at h
        have hden : 0 < 2 - la x := by linarith
        have heq : (1 - (1 - la x) / (2 - la x)) * la x + (1 - la x) / (2 - la x) =
            1 / (2 - la x) := by field_simp [hden.ne']; ring
        rw [heq]; exact div_pos one_pos hden
    refine ⟨(1 - s) • x + s • a, ⟨1 - s, s, by linarith, hs0, by ring, rfl⟩,
      (mem_interior_triangle_iff habc).mpr ⟨?_, ?_, ?_⟩⟩
    · have hcyc : orient b c a = orient a b c := by rw [orient_eq, orient_eq]; ring
      rw [orient_affine_comb, add_div, mul_div_assoc, mul_div_assoc,
        hcyc, div_self habc, mul_one]; exact hla_pos
    · rw [orient_affine_comb, orient_self_right, mul_zero, add_zero, mul_div_assoc]
      exact mul_pos (by linarith) hxb
    · rw [orient_affine_comb, orient_self_left, mul_zero, add_zero, mul_div_assoc]
      exact mul_pos (by linarith) hxc
  have hhit_b : ∀ x : Point, 0 < la x → 0 < lc x →
      (openSegment ℝ x b ∩ interior (convexHull ℝ ({a, b, c} : Set Point))).Nonempty := by
    intro x hxa hxc
    set s : ℝ := if 0 < lb x then 1 / 2 else (1 - lb x) / (2 - lb x)
    have hs0 : 0 < s := by
      dsimp only [s]; split_ifs with h
      · norm_num
      · push Not at h; exact div_pos (by linarith) (by linarith)
    have hs1 : s < 1 := by
      dsimp only [s]; split_ifs with h
      · norm_num
      · push Not at h; exact (div_lt_one (by linarith)).mpr (by linarith)
    have hlb_pos : 0 < (1 - s) * lb x + s := by
      dsimp only [s]; split_ifs with h
      · linarith
      · push Not at h
        have hden : 0 < 2 - lb x := by linarith
        have heq : (1 - (1 - lb x) / (2 - lb x)) * lb x + (1 - lb x) / (2 - lb x) =
            1 / (2 - lb x) := by field_simp [hden.ne']; ring
        rw [heq]; exact div_pos one_pos hden
    refine ⟨(1 - s) • x + s • b, ⟨1 - s, s, by linarith, hs0, by ring, rfl⟩,
      (mem_interior_triangle_iff habc).mpr ⟨?_, ?_, ?_⟩⟩
    · rw [orient_affine_comb, orient_self_left, mul_zero, add_zero, mul_div_assoc]
      exact mul_pos (by linarith) hxa
    · have hcyc : orient c a b = orient a b c := by rw [orient_eq, orient_eq]; ring
      rw [orient_affine_comb, add_div, mul_div_assoc, mul_div_assoc,
        hcyc, div_self habc, mul_one]; exact hlb_pos
    · rw [orient_affine_comb, orient_self_right, mul_zero, add_zero, mul_div_assoc]
      exact mul_pos (by linarith) hxc
  have hhit_c : ∀ x : Point, 0 < la x → 0 < lb x →
      (openSegment ℝ x c ∩ interior (convexHull ℝ ({a, b, c} : Set Point))).Nonempty := by
    intro x hxa hxb
    set s : ℝ := if 0 < lc x then 1 / 2 else (1 - lc x) / (2 - lc x)
    have hs0 : 0 < s := by
      dsimp only [s]; split_ifs with h
      · norm_num
      · push Not at h; exact div_pos (by linarith) (by linarith)
    have hs1 : s < 1 := by
      dsimp only [s]; split_ifs with h
      · norm_num
      · push Not at h; exact (div_lt_one (by linarith)).mpr (by linarith)
    have hlc_pos : 0 < (1 - s) * lc x + s := by
      dsimp only [s]; split_ifs with h
      · linarith
      · push Not at h
        have hden : 0 < 2 - lc x := by linarith
        have heq : (1 - (1 - lc x) / (2 - lc x)) * lc x + (1 - lc x) / (2 - lc x) =
            1 / (2 - lc x) := by field_simp [hden.ne']; ring
        rw [heq]; exact div_pos one_pos hden
    refine ⟨(1 - s) • x + s • c, ⟨1 - s, s, by linarith, hs0, by ring, rfl⟩,
      (mem_interior_triangle_iff habc).mpr ⟨?_, ?_, ?_⟩⟩
    · rw [orient_affine_comb, orient_self_right, mul_zero, add_zero, mul_div_assoc]
      exact mul_pos (by linarith) hxa
    · rw [orient_affine_comb, orient_self_left, mul_zero, add_zero, mul_div_assoc]
      exact mul_pos (by linarith) hxb
    · rw [orient_affine_comb, add_div, mul_div_assoc, mul_div_assoc,
        div_self habc, mul_one]; exact hlc_pos
  rcases hma_or with hpa | hqa <;> rcases hmb_or with hpb | hqb <;> rcases hmc_or with hpc | hqc
  · exact ⟨p, by simp, c, by simp, hhit_c p hpa hpb⟩
  · exact ⟨p, by simp, c, by simp, hhit_c p hpa hpb⟩
  · exact ⟨p, by simp, b, by simp, hhit_b p hpa hpc⟩
  · exact ⟨q, by simp, a, by simp, hhit_a q hqb hqc⟩
  · exact ⟨p, by simp, a, by simp, hhit_a p hpb hpc⟩
  · exact ⟨q, by simp, b, by simp, hhit_b q hqa hqc⟩
  · exact ⟨q, by simp, c, by simp, hhit_c q hqa hqb⟩
  · exact ⟨q, by simp, c, by simp, hhit_c q hqa hqb⟩

/-- When `p, q ∉ convexHull ℝ C` and `openSegment ℝ p q` meets `convexHull ℝ C`, any `CC`-segment
`s(a, b)` crossing `lineThrough p q` properly crosses `s(p, q)` itself. -/
theorem segCross_of_lineCross_TTI {C : Finset Point} {p q a b : Point}
    (hp_out : p ∉ convexHull ℝ (C : Set Point)) (hq_out : q ∉ convexHull ℝ (C : Set Point))
    (hpq : p ≠ q) (hTTI : (openSegment ℝ p q ∩ convexHull ℝ (C : Set Point)).Nonempty)
    (haC : a ∈ C) (hbC : b ∈ C) (hlc : LineCrossSeg (lineThrough p q) s(a, b)) :
    SegCross s(p, q) s(a, b) := by
  rw [lineCrossSeg_lineThrough_iff hpq] at hlc
  set γ := (-orient p q a) / (orient p q b - orient p q a)
  have hden_ne : orient p q b - orient p q a ≠ 0 := fun h0 ↦ by
    have heq : orient p q b = orient p q a := sub_eq_zero.mp h0
    rw [heq] at hlc; nlinarith [sq_nonneg (orient p q a)]
  have hγ0 : 0 < γ := by
    dsimp only [γ]
    rcases lt_or_gt_of_ne (show orient p q a ≠ 0 from fun h ↦ by
        rw [h, zero_mul] at hlc; exact lt_irrefl 0 hlc) with h1 | h1
    · exact div_pos (by linarith) (by nlinarith)
    · exact div_pos_of_neg_of_neg (by linarith) (by nlinarith)
  have hγ1 : γ < 1 := by
    dsimp only [γ]
    rcases lt_or_gt_of_ne (show orient p q a ≠ 0 from fun h ↦ by
        rw [h, zero_mul] at hlc; exact lt_irrefl 0 hlc) with h1 | h1
    · exact (div_lt_one (by nlinarith)).mpr (by nlinarith)
    · rw [div_lt_one_of_neg (by nlinarith)]; nlinarith
  set m : Point := (1 - γ) • a + γ • b
  have hm_or : orient p q m = 0 := by
    dsimp only [m]; rw [orient_affine_comb]; dsimp only [γ]; field_simp [hden_ne]; ring
  obtain ⟨t, ht_eq⟩ := exists_affine_param_of_orient_eq_zero hpq hm_or
  have hm_hull : m ∈ convexHull ℝ (C : Set Point) :=
    convex_convexHull ℝ _ (subset_convexHull ℝ _ (Finset.mem_coe.mpr haC))
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr hbC)) (by linarith) hγ0.le (by ring)
  obtain ⟨c, ⟨α₁, α₂, hα₁0, hα₂0, hαsum, hc_eq⟩, hc_hull⟩ := hTTI
  have ht0 : 0 < t := by
    by_contra hle; push Not at hle
    have hden : 0 < α₂ - t := by linarith
    have hp_comb : p = (α₂ / (α₂ - t)) • m + ((-t) / (α₂ - t)) • c := by
      rw [ht_eq, ← hc_eq]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hden.ne']; linear_combination (t * p i) * hαsum
    exact hp_out (by
      rw [hp_comb]
      exact convex_convexHull ℝ _ hm_hull hc_hull (div_nonneg hα₂0.le hden.le)
        (div_nonneg (by linarith) hden.le) (by field_simp [hden.ne']; ring))
  have ht1 : t < 1 := by
    by_contra hge; push Not at hge
    have hden : 0 < t - α₂ := by linarith
    have hq_comb : q = ((1 - α₂) / (t - α₂)) • m + ((t - 1) / (t - α₂)) • c := by
      rw [ht_eq, ← hc_eq]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hden.ne']; linear_combination ((1 - t) * p i) * hαsum
    exact hq_out (by
      rw [hq_comb]
      exact convex_convexHull ℝ _ hm_hull hc_hull (div_nonneg (by linarith) hden.le)
        (div_nonneg (by linarith) hden.le) (by field_simp [hden.ne']; ring))
  rw [segCross_mk]
  exact properCross_of_inter_params ht0 ht1 hγ0 hγ1 ht_eq.symm
    (fun h ↦ by rw [h, zero_mul] at hlc; exact lt_irrefl 0 hlc)

end Papers.arxiv_2307_00853
