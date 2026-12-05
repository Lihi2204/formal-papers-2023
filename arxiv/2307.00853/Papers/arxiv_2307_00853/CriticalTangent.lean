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

public import Papers.arxiv_2307_00853.TriangleHide

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix B: Critical Line and Critical Tangent Lemmas (Lemmas B.1 and B.2)

This module formalizes:
1. `IsSupportingLine`: supporting tangent line to a convex body `B`.
2. **Lemma B.1 (`lem:Icritical`)**: if a line `ℓ` passes through an endpoint of one of two
   crossing segments and crosses the other, then an insertion choice strictly drops
   `linePotential ℓ`.
3. **Lemma B.2 (`lem:criticalTangent`)**: elementary zero-Grünbaum proof that for a convex body `B`
   with nonempty interior and two crossing segments `q₁ q₃, q₂ q₄` (`q₁, q₂, q₃ ∉ B`,
   `q₄ ∉ interior B`, `segment ℝ q₁ q₃` disjoint from `interior B`), at least one of the six
   supporting tangent lines to `B` through `q₁, q₂, q₃` crosses `s(q₁, q₃)` or `s(q₂, q₄)`.
4. `exists_two_tangents_convexHull`: explicit construction of two distinct supporting tangent lines
   to `convexHull ℝ C` through any `q ∉ convexHull ℝ C` when `|C| ≥ 3` is in convex general
   position.
-/

public section

namespace Papers.arxiv_2307_00853

/-! ### Pairwise Distinctness from `ProperCross` and Line Uniqueness -/

/-- Endpoints of the first segment of a proper crossing are distinct. -/
theorem ProperCross.ne_12 {a b c d : Point} (h : ProperCross a b c d) : a ≠ b := by
  intro hab; subst hab
  have h1 := properCross_iff.mp h
  rw [orient_eq] at h1; simp only [sub_self, zero_mul] at h1; exact lt_irrefl 0 h1.1

/-- First endpoint of the first segment differs from first endpoint of the second segment. -/
theorem ProperCross.ne_13 {a b c d : Point} (h : ProperCross a b c d) : a ≠ c := by
  intro hac; subst hac
  have h1 := properCross_iff.mp h
  rw [orient_self_left, zero_mul] at h1; exact lt_irrefl 0 h1.1

/-- First endpoint of the first segment differs from second endpoint of the second segment. -/
theorem ProperCross.ne_14 {a b c d : Point} (h : ProperCross a b c d) : a ≠ d :=
  h.swap_right.ne_13

/-- Second endpoint of the first segment differs from first endpoint of the second segment. -/
theorem ProperCross.ne_23 {a b c d : Point} (h : ProperCross a b c d) : b ≠ c :=
  h.swap_left.ne_13

/-- Second endpoint of the first segment differs from second endpoint of the second segment. -/
theorem ProperCross.ne_24 {a b c d : Point} (h : ProperCross a b c d) : b ≠ d :=
  h.swap_left.swap_right.ne_13

/-- Endpoints of the second segment of a proper crossing are distinct. -/
theorem ProperCross.ne_34 {a b c d : Point} (h : ProperCross a b c d) : c ≠ d :=
  h.symm.ne_12

private theorem lineThrough_eq_of_mem {a b c d : Point} (hab : a ≠ b) (hcd : c ≠ d)
    (hc : c ∈ lineThrough a b) (hd : d ∈ lineThrough a b) :
    lineThrough c d = lineThrough a b := by
  have hc0 : orient a b c = 0 := (mem_lineThrough_iff_orient_eq_zero hab).mp hc
  have hd0 : orient a b d = 0 := (mem_lineThrough_iff_orient_eq_zero hab).mp hd
  refine SetLike.ext fun x ↦ ?_
  rw [mem_lineThrough_iff_orient_eq_zero hcd, mem_lineThrough_iff_orient_eq_zero hab]
  have hab_nz : b 0 - a 0 ≠ 0 ∨ b 1 - a 1 ≠ 0 := by
    by_contra h0; push Not at h0; apply hab; ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> linarith
  have hcd_nz : d 0 - c 0 ≠ 0 ∨ d 1 - c 1 ≠ 0 := by
    by_contra h0; push Not at h0; apply hcd; ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> linarith
  rw [orient_eq] at hc0 hd0
  rw [orient_eq, orient_eq]
  constructor
  · intro hcdx
    rcases hcd_nz with hdx | hdy
    · have : (d 0 - c 0) * ((b 0 - a 0) * (x 1 - a 1) - (b 1 - a 1) * (x 0 - a 0)) = 0 := by
        linear_combination (x 0 - c 0) * hd0 - (x 0 - d 0) * hc0 + (b 0 - a 0) * hcdx
      exact (mul_eq_zero.mp this).resolve_left hdx
    · have : (d 1 - c 1) * ((b 0 - a 0) * (x 1 - a 1) - (b 1 - a 1) * (x 0 - a 0)) = 0 := by
        linear_combination (x 1 - c 1) * hd0 - (x 1 - d 1) * hc0 + (b 1 - a 1) * hcdx
      exact (mul_eq_zero.mp this).resolve_left hdy
  · intro habx
    rcases hab_nz with hdx | hdy
    · have : (b 0 - a 0) * ((d 0 - c 0) * (x 1 - c 1) - (d 1 - c 1) * (x 0 - c 0)) = 0 := by
        linear_combination -(x 0 - c 0) * hd0 + (x 0 - d 0) * hc0 + (d 0 - c 0) * habx
      exact (mul_eq_zero.mp this).resolve_left hdx
    · have : (b 1 - a 1) * ((d 0 - c 0) * (x 1 - c 1) - (d 1 - c 1) * (x 0 - c 0)) = 0 := by
        linear_combination -(x 1 - c 1) * hd0 + (x 1 - d 1) * hc0 + (d 1 - c 1) * habx
      exact (mul_eq_zero.mp this).resolve_left hdy

/-! ### Supporting Tangent Lines -/

/-- A line `ℓ` is a supporting tangent line to a set `B` if `B` lies in one closed half-plane
bounded by `ℓ` and `B ∩ ℓ` is nonempty. -/
def IsSupportingLine (B : Set Point) (ℓ : AffineSubspace ℝ Point) : Prop :=
  ∃ v : Point, v ≠ 0 ∧ ∃ c : ℝ,
    (∀ x, x ∈ ℓ ↔ inner ℝ v x = c) ∧
    (∀ x ∈ B, c ≤ inner ℝ v x) ∧
    (∃ b ∈ B, inner ℝ v b = c)

/-- Every supporting line is a line (`IsLine`). -/
theorem IsSupportingLine.isLine {B : Set Point} {ℓ : AffineSubspace ℝ Point}
    (h : IsSupportingLine B ℓ) : IsLine ℓ := by
  obtain ⟨v, hv, c, hnorm, _, _⟩ := h
  have hℓ : ℓ = normalLine v c := SetLike.ext fun x ↦ by rw [hnorm, mem_normalLine_iff hv]
  rw [hℓ]; exact isLine_normalLine hv c

/-- A supporting line to `B` does not cross any segment with both endpoints in `B`. -/
theorem IsSupportingLine.not_lineCrossSeg {B : Set Point} {ℓ : AffineSubspace ℝ Point}
    (h : IsSupportingLine B ℓ) {a b : Point} (ha : a ∈ B) (hb : b ∈ B) :
    ¬ LineCrossSeg ℓ s(a, b) := by
  obtain ⟨v, _, c, hnorm, hge, _⟩ := h
  rw [lineCrossSeg_iff_of_normal hnorm a b]
  have h1 := hge a ha
  have h2 := hge b hb
  nlinarith

/-- If `ℓ` is a supporting line to `B` passing through `q ∉ B` with contact point `b ∈ B`, then
`ℓ = lineThrough b q` and `B` lies in one closed `orient b q`-half-plane. -/
theorem IsSupportingLine.orient_side {B : Set Point} {ℓ : AffineSubspace ℝ Point}
    (h : IsSupportingLine B ℓ) {q : Point} (hqℓ : q ∈ ℓ) (hqB : q ∉ B) :
    ∃ b ∈ B, b ∈ ℓ ∧ b ≠ q ∧ ℓ = lineThrough b q ∧
      ((∀ x ∈ B, 0 ≤ orient b q x) ∨ (∀ x ∈ B, orient b q x ≤ 0)) := by
  obtain ⟨v, hv_ne, c, hnorm, hge, b, hbB, hbc⟩ := h
  have hbq : b ≠ q := fun h ↦ hqB (h ▸ hbB)
  have hqc : inner ℝ v q = c := (hnorm q).mp hqℓ
  have hℓ_eq : ℓ = lineThrough b q := by
    refine SetLike.ext fun x ↦ ?_
    rw [hnorm x, mem_lineThrough_iff_orient_eq_zero hbq]
    have hdot_bq : v 0 * (q 0 - b 0) + v 1 * (q 1 - b 1) = 0 := by
      have h1 : inner ℝ v (q - b) = 0 := by rw [inner_sub_right, hqc, hbc, sub_self]
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at h1
      simp only [star_trivial, PiLp.sub_apply] at h1; linarith
    have hv_nz : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h0; push Not at h0; apply hv_ne; ext i; fin_cases i <;> simp [h0]
    have hbq_nz : q 0 - b 0 ≠ 0 ∨ q 1 - b 1 ≠ 0 := by
      by_contra h0; push Not at h0; apply hbq; ext i; fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> linarith
    rw [orient_eq]
    have hinner : inner ℝ v x - c = v 0 * (x 0 - b 0) + v 1 * (x 1 - b 1) := by
      rw [← hbc, ← inner_sub_right, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two]
      simp only [star_trivial, PiLp.sub_apply]; ring
    constructor
    · intro hx
      have h0 : v 0 * (x 0 - b 0) + v 1 * (x 1 - b 1) = 0 := by linarith
      rcases hv_nz with hv0 | hv1
      · have : v 0 * ((q 0 - b 0) * (x 1 - b 1) - (q 1 - b 1) * (x 0 - b 0)) = 0 := by
          linear_combination (x 1 - b 1) * hdot_bq - (q 1 - b 1) * h0
        exact (mul_eq_zero.mp this).resolve_left hv0
      · have : v 1 * ((q 0 - b 0) * (x 1 - b 1) - (q 1 - b 1) * (x 0 - b 0)) = 0 := by
          linear_combination -(x 0 - b 0) * hdot_bq + (q 0 - b 0) * h0
        exact (mul_eq_zero.mp this).resolve_left hv1
    · intro hor
      suffices h0 : v 0 * (x 0 - b 0) + v 1 * (x 1 - b 1) = 0 by linarith
      rcases hbq_nz with hdx | hdy
      · have : (q 0 - b 0) * (v 0 * (x 0 - b 0) + v 1 * (x 1 - b 1)) = 0 := by
          linear_combination (x 0 - b 0) * hdot_bq + v 1 * hor
        exact (mul_eq_zero.mp this).resolve_left hdx
      · have : (q 1 - b 1) * (v 0 * (x 0 - b 0) + v 1 * (x 1 - b 1)) = 0 := by
          linear_combination (x 1 - b 1) * hdot_bq - v 0 * hor
        exact (mul_eq_zero.mp this).resolve_left hdy
  -- Express `orient b q x` as a nonzero constant multiple of `inner ℝ v x - c`!
  have hrel : ∃ α : ℝ, α ≠ 0 ∧ ∀ x : Point, orient b q x = α * (inner ℝ v x - c) := by
    have hdot_bq : v 0 * (q 0 - b 0) + v 1 * (q 1 - b 1) = 0 := by
      have h1 : inner ℝ v (q - b) = 0 := by rw [inner_sub_right, hqc, hbc, sub_self]
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at h1
      simp only [star_trivial, PiLp.sub_apply] at h1; linarith
    have hnorm_v : 0 < v 0 ^ 2 + v 1 ^ 2 := by
      by_contra hle; push Not at hle
      have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      apply hv_ne; ext i; fin_cases i <;> simp [h0, h1]
    set α := (v 1 * (q 0 - b 0) - v 0 * (q 1 - b 1)) / (v 0 ^ 2 + v 1 ^ 2)
    have hα_ne : α ≠ 0 := by
      intro h0
      have hnum : v 1 * (q 0 - b 0) - v 0 * (q 1 - b 1) = 0 :=
        (div_eq_zero_iff.mp h0).resolve_right hnorm_v.ne'
      have hsq : (v 0 ^ 2 + v 1 ^ 2) * ((q 0 - b 0) ^ 2 + (q 1 - b 1) ^ 2) = 0 := by
        linear_combination (v 0 * (q 0 - b 0) + v 1 * (q 1 - b 1)) * hdot_bq +
          (v 1 * (q 0 - b 0) - v 0 * (q 1 - b 1)) * hnum
      have hbq0 : (q 0 - b 0) ^ 2 + (q 1 - b 1) ^ 2 = 0 :=
        (mul_eq_zero.mp hsq).resolve_left hnorm_v.ne'
      have hx0 : q 0 - b 0 = 0 := by nlinarith [sq_nonneg (q 0 - b 0), sq_nonneg (q 1 - b 1)]
      have hy0 : q 1 - b 1 = 0 := by nlinarith [sq_nonneg (q 0 - b 0), sq_nonneg (q 1 - b 1)]
      apply hbq; ext i; fin_cases i <;> [exact (sub_eq_zero.mp hx0).symm;
        exact (sub_eq_zero.mp hy0).symm]
    refine ⟨α, hα_ne, fun x ↦ ?_⟩
    have hinner : inner ℝ v x - c = v 0 * (x 0 - b 0) + v 1 * (x 1 - b 1) := by
      rw [← hbc, ← inner_sub_right, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two]
      simp only [star_trivial, PiLp.sub_apply]; ring
    rw [orient_eq, hinner]; dsimp only [α]
    field_simp [hnorm_v.ne']
    linear_combination (v 0 * (x 1 - b 1) - v 1 * (x 0 - b 0)) * hdot_bq
  obtain ⟨α, hα_ne, hα_eq⟩ := hrel
  refine ⟨b, hbB, (hnorm b).mpr hbc, hbq, hℓ_eq, ?_⟩
  rcases lt_or_gt_of_ne hα_ne with hneg | hpos
  · right; intro x hx; rw [hα_eq x]
    exact mul_nonpos_of_nonpos_of_nonneg hneg.le (by linarith [hge x hx])
  · left; intro x hx; rw [hα_eq x]; exact mul_nonneg hpos.le (by linarith [hge x hx])

/-! ### Lemma B.1 (`lem:Icritical`) -/

/-- **Lemma B.1 (`lem:Icritical`)**: Consider two crossing segments `s(p₁, p₂)` and `s(p₃, p₄)`
and a line `ℓ` containing `p₁` and crossing `s(p₃, p₄)`. Then one of the two flip outcome pairs
`{s(p₁, p₃), s(p₂, p₄)}` or `{s(p₁, p₄), s(p₂, p₃)}` has zero segments crossing `ℓ`. -/
theorem lem_Icritical {p₁ p₂ p₃ p₄ : Point} {ℓ : AffineSubspace ℝ Point}
    (hcr : SegCross s(p₁, p₂) s(p₃, p₄)) (hℓ : IsLine ℓ)
    (hp₁ : p₁ ∈ ℓ) (hlc : LineCrossSeg ℓ s(p₃, p₄)) :
    ∃ t₁ t₂ : Sym2 Point,
      IsFlipOutcome s(p₁, p₂) s(p₃, p₄) t₁ t₂ ∧
      ¬ LineCrossSeg ℓ t₁ ∧ ¬ LineCrossSeg ℓ t₂ := by
  obtain ⟨v, _, c, hnorm⟩ := hℓ.exists_normal
  have h1 : inner ℝ v p₁ = c := (hnorm p₁).mp hp₁
  have h34 : (inner ℝ v p₃ - c) * (inner ℝ v p₄ - c) < 0 :=
    (lineCrossSeg_iff_of_normal hnorm p₃ p₄).mp hlc
  by_cases h24 : 0 ≤ (inner ℝ v p₂ - c) * (inner ℝ v p₄ - c)
  · refine ⟨s(p₁, p₃), s(p₂, p₄),
      (isFlipOutcome_iff ..).mpr ⟨hcr, p₁, p₂, p₃, p₄, rfl, rfl, Or.inl rfl⟩, ?_, ?_⟩
    · rw [lineCrossSeg_iff_of_normal hnorm, h1, sub_self, zero_mul]; exact lt_irrefl 0
    · rw [lineCrossSeg_iff_of_normal hnorm]; linarith
  · push Not at h24
    have h23 : 0 ≤ (inner ℝ v p₂ - c) * (inner ℝ v p₃ - c) := by
      have h4_ne : inner ℝ v p₄ - c ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero] at h34; exact lt_irrefl 0 h34
      have hmul : (inner ℝ v p₄ - c) ^ 2 * ((inner ℝ v p₂ - c) * (inner ℝ v p₃ - c)) =
          ((inner ℝ v p₂ - c) * (inner ℝ v p₄ - c)) *
          ((inner ℝ v p₃ - c) * (inner ℝ v p₄ - c)) := by ring
      have hpos : 0 < (inner ℝ v p₄ - c) ^ 2 * ((inner ℝ v p₂ - c) * (inner ℝ v p₃ - c)) := by
        rw [hmul]; exact mul_pos_of_neg_of_neg h24 h34
      exact (pos_of_mul_pos_right hpos (sq_nonneg _)).le
    refine ⟨s(p₁, p₄), s(p₂, p₃),
      (isFlipOutcome_iff ..).mpr ⟨hcr, p₁, p₂, p₃, p₄, rfl, rfl, Or.inr rfl⟩, ?_, ?_⟩
    · rw [lineCrossSeg_iff_of_normal hnorm, h1, sub_self, zero_mul]; exact lt_irrefl 0
    · rw [lineCrossSeg_iff_of_normal hnorm]; linarith

/-- Potential-decrease form of Lemma B.1 (`lem:Icritical`): flipping `s(p₁, p₂)` and `s(p₃, p₄)`
when `p₁ ∈ ℓ` and `LineCrossSeg ℓ s(p₃, p₄)` strictly decreases `linePotential ℓ`. -/
theorem exists_flip_linePotential_lt {p₁ p₂ p₃ p₄ : Point} {ℓ : AffineSubspace ℝ Point}
    (hcr : SegCross s(p₁, p₂) s(p₃, p₄)) (hℓ : IsLine ℓ)
    (hp₁ : p₁ ∈ ℓ) (hlc : LineCrossSeg ℓ s(p₃, p₄)) (R : Multiset (Sym2 Point)) :
    ∃ t₁ t₂ : Sym2 Point,
      IsFlipOutcome s(p₁, p₂) s(p₃, p₄) t₁ t₂ ∧
      linePotential ℓ (t₁ ::ₘ t₂ ::ₘ R) < linePotential ℓ (s(p₁, p₂) ::ₘ s(p₃, p₄) ::ₘ R) := by
  obtain ⟨t₁, t₂, hf, hnt₁, hnt₂⟩ := lem_Icritical hcr hℓ hp₁ hlc
  classical
  refine ⟨t₁, t₂, hf, ?_⟩
  rw [linePotential_cons, linePotential_cons, linePotential_cons, linePotential_cons]
  simp only [hnt₁, hnt₂, hlc, ↓reduceIte]
  omega

/-! ### Lemma B.2 (`lem:criticalTangent`) -/

/-- Helper: if a line `ℓ` contains `q_k` (`k ∈ {1, 2, 3}`) and crosses neither `s(q₁, q₃)` nor
`s(q₂, q₄)` where `ProperCross q₁ q₃ q₂ q₄`, then all four points `{q₁, q₂, q₃, q₄}` lie in one
closed half-plane of `ℓ`. -/
private theorem all_four_same_side_of_not_cross {q₁ q₂ q₃ q₄ : Point}
    (hcr : ProperCross q₁ q₃ q₂ q₄) {ℓ : AffineSubspace ℝ Point}
    (hmem : q₁ ∈ ℓ ∨ q₂ ∈ ℓ ∨ q₃ ∈ ℓ)
    (hno13 : ¬ LineCrossSeg ℓ s(q₁, q₃)) (hno24 : ¬ LineCrossSeg ℓ s(q₂, q₄)) :
    ∀ {b q : Point}, b ≠ q → ℓ = lineThrough b q →
      (∀ x ∈ ({q₁, q₂, q₃, q₄} : Set Point), 0 ≤ orient b q x) ∨
      (∀ x ∈ ({q₁, q₂, q₃, q₄} : Set Point), orient b q x ≤ 0) := by
  intro b q hbq hℓ_eq
  obtain ⟨t, u, ht0, ht1, hu0, hu1, hm_eq⟩ := hcr.exists_inter_params
  have hor_eq : (1 - t) * orient b q q₁ + t * orient b q q₃ =
      (1 - u) * orient b q q₂ + u * orient b q q₄ := by
    have h1 := congrArg (orient b q) hm_eq
    rwa [orient_affine_comb, orient_affine_comb] at h1
  rw [hℓ_eq, lineCrossSeg_lineThrough_iff hbq] at hno13 hno24
  push Not at hno13 hno24
  have h1_or : orient b q q₁ = 0 ∨ orient b q q₂ = 0 ∨ orient b q q₃ = 0 := by
    rcases hmem with h | h | h
    · left; exact (mem_lineThrough_iff_orient_eq_zero hbq).mp (hℓ_eq ▸ h)
    · right; left; exact (mem_lineThrough_iff_orient_eq_zero hbq).mp (hℓ_eq ▸ h)
    · right; right; exact (mem_lineThrough_iff_orient_eq_zero hbq).mp (hℓ_eq ▸ h)
  have hgoal_iff : ((0 ≤ orient b q q₁ ∧ 0 ≤ orient b q q₂ ∧ 0 ≤ orient b q q₃ ∧
      0 ≤ orient b q q₄) ∨
      (orient b q q₁ ≤ 0 ∧ orient b q q₂ ≤ 0 ∧ orient b q q₃ ≤ 0 ∧ orient b q q₄ ≤ 0)) →
      (∀ x ∈ ({q₁, q₂, q₃, q₄} : Set Point), 0 ≤ orient b q x) ∨
      (∀ x ∈ ({q₁, q₂, q₃, q₄} : Set Point), orient b q x ≤ 0) := by
    rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · left; intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    · right; intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
  apply hgoal_iff
  rcases h1_or with h1 | h2 | h3
  · rcases le_or_gt 0 (orient b q q₂) with h2p | h2n
    · by_cases h2z : orient b q q₂ = 0
      · rcases le_or_gt 0 (orient b q q₄) with h4p | h4n
        · left; refine ⟨by linarith, by linarith, by nlinarith, h4p⟩
        · right; refine ⟨by linarith, by linarith, by nlinarith, h4n.le⟩
      · have h2gt : 0 < orient b q q₂ := lt_of_le_of_ne h2p (Ne.symm h2z)
        have h4p : 0 ≤ orient b q q₄ := by nlinarith
        left; refine ⟨by linarith, h2p, by nlinarith, h4p⟩
    · have h4n : orient b q q₄ ≤ 0 := by nlinarith
      right; refine ⟨by linarith, h2n.le, by nlinarith, h4n⟩
  · rcases le_or_gt 0 (orient b q q₁) with h1p | h1n
    · by_cases h1z : orient b q q₁ = 0
      · rcases le_or_gt 0 (orient b q q₃) with h3p | h3n
        · left; refine ⟨by linarith, by linarith, h3p, by nlinarith⟩
        · right; refine ⟨by linarith, by linarith, h3n.le, by nlinarith⟩
      · have h1gt : 0 < orient b q q₁ := lt_of_le_of_ne h1p (Ne.symm h1z)
        have h3p : 0 ≤ orient b q q₃ := by nlinarith
        left; refine ⟨h1p, by linarith, h3p, by nlinarith⟩
    · have h3n : orient b q q₃ ≤ 0 := by nlinarith
      right; refine ⟨h1n.le, by linarith, h3n, by nlinarith⟩
  · rcases le_or_gt 0 (orient b q q₂) with h2p | h2n
    · by_cases h2z : orient b q q₂ = 0
      · rcases le_or_gt 0 (orient b q q₄) with h4p | h4n
        · left; refine ⟨by nlinarith, by linarith, by linarith, h4p⟩
        · right; refine ⟨by nlinarith, by linarith, by linarith, h4n.le⟩
      · have h2gt : 0 < orient b q q₂ := lt_of_le_of_ne h2p (Ne.symm h2z)
        have h4p : 0 ≤ orient b q q₄ := by nlinarith
        left; refine ⟨by nlinarith, h2p, by linarith, h4p⟩
    · have h4n : orient b q q₄ ≤ 0 := by nlinarith
      right; refine ⟨by nlinarith, h2n.le, by linarith, h4n⟩

/-- Helper: given a point `z ∈ openSegment ℝ b₁ b₁'` (`b₁, b₁' ∈ B`) lying on `openSegment ℝ q₁ q₃`
with `orient q₁ q₃ b₁ > 0 > orient q₁ q₃ b₁'`, `segment ℝ q₁ q₃` meets `interior B`. -/
private theorem seg_inter_interior_of_cross_chord {B : Set Point} (hconv : Convex ℝ B)
    (hint : (interior B).Nonempty) {b₁ b₁' q₁ q₃ : Point}
    (hb₁ : b₁ ∈ B) (hb₁' : b₁' ∈ B)
    (hu_or : 0 < orient q₁ q₃ b₁ ∧ orient q₁ q₃ b₁' < 0)
    {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (hz_eq : (1 - t) • q₁ + t • q₃ = (1 - u) • b₁ + u • b₁') :
    (segment ℝ q₁ q₃ ∩ interior B).Nonempty := by
  have hb_ne : b₁ ≠ b₁' := fun h ↦ by subst h; linarith
  obtain ⟨b₀, hb₀_int⟩ := hint
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior b₀ hb₀_int
  -- Pick `b₀' ∈ interior B` strictly off `lineThrough b₁ b₁'`!
  obtain ⟨b₀', hb₀'_int, hb₀'_ne⟩ : ∃ b₀' ∈ interior B, orient b₁ b₁' b₀' ≠ 0 := by
    by_cases h0 : orient b₁ b₁' b₀ = 0
    · obtain ⟨v, hv_ne, _, _⟩ := (isLine_lineThrough hb_ne).exists_normal
      set w : Point := WithLp.toLp 2 ![-(b₁' 1 - b₁ 1), b₁' 0 - b₁ 0]
      have hw_norm_pos : 0 < ‖w‖ := by
        rw [norm_pos_iff]
        intro hw0; apply hb_ne; ext i; fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
        · have := congrArg (fun p : Point ↦ p 1) hw0
          simp only [w, PiLp.zero_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at this
          linarith
        · have := congrArg (fun p : Point ↦ p 0) hw0
          simp only [w, PiLp.zero_apply, Matrix.cons_val_zero] at this; linarith
      set δ := ε / (2 * ‖w‖)
      have hδ0 : 0 < δ := div_pos hε (by positivity)
      set b₀' := b₀ + δ • w
      have hb₀'_ball : b₀' ∈ Metric.ball b₀ ε := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : b₀' - b₀ = δ • w := by dsimp only [b₀']; abel
        rw [hsub, norm_smul, Real.norm_of_nonneg hδ0.le]
        dsimp only [δ]; field_simp [hw_norm_pos.ne']; linarith
      refine ⟨b₀', hball hb₀'_ball, ?_⟩
      have hor_b₀' : orient b₁ b₁' b₀' = orient b₁ b₁' b₀ +
          δ * ((b₁' 0 - b₁ 0) ^ 2 + (b₁' 1 - b₁ 1) ^ 2) := by
        dsimp only [b₀', w]; rw [orient_eq, orient_eq]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      rw [hor_b₀', h0, zero_add]
      have hsq : 0 < (b₁' 0 - b₁ 0) ^ 2 + (b₁' 1 - b₁ 1) ^ 2 := by
        by_contra hle; push Not at hle
        have h0' : b₁' 0 - b₁ 0 = 0 := by
          nlinarith [sq_nonneg (b₁' 0 - b₁ 0), sq_nonneg (b₁' 1 - b₁ 1)]
        have h1' : b₁' 1 - b₁ 1 = 0 := by
          nlinarith [sq_nonneg (b₁' 0 - b₁ 0), sq_nonneg (b₁' 1 - b₁ 1)]
        apply hb_ne; ext i; fin_cases i <;> [exact (sub_eq_zero.mp h0').symm;
          exact (sub_eq_zero.mp h1').symm]
      exact (mul_pos hδ0 hsq).ne'
    · exact ⟨b₀, hb₀_int, h0⟩
  -- `q₁` and `q₃` lie on strictly opposite sides of `lineThrough b₁ b₁'`!
  set z : Point := (1 - t) • q₁ + t • q₃
  have hz_or0 : orient b₁ b₁' z = 0 := by
    rw [hz_eq, orient_affine_comb, orient_self_left, orient_self_right]; ring
  have hq₁_ne : orient b₁ b₁' q₁ ≠ 0 := by
    intro h0
    have hq₁_on := (mem_lineThrough_iff_orient_eq_zero hb_ne).mpr h0
    have h1 : (1 - t) * orient b₁ b₁' q₁ + t * orient b₁ b₁' q₃ = 0 := by
      have := hz_or0; dsimp only [z] at this; rwa [orient_affine_comb] at this
    have hq₃0 : orient b₁ b₁' q₃ = 0 := by nlinarith
    have hdet : orient q₁ q₃ b₁ - orient q₁ q₃ b₁' =
        orient b₁ b₁' q₃ - orient b₁ b₁' q₁ := by
      rw [orient_eq, orient_eq, orient_eq, orient_eq]; ring
    linarith
  have h1 : (1 - t) * orient b₁ b₁' q₁ + t * orient b₁ b₁' q₃ = 0 := by
    have := hz_or0; dsimp only [z] at this; rwa [orient_affine_comb] at this
  have htri_sub : interior (convexHull ℝ ({b₁, b₁', b₀'} : Set Point)) ⊆ interior B := by
    apply interior_mono
    apply convexHull_min _ hconv
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact hb₁
    · exact hb₁'
    · exact interior_subset hb₀'_int
  -- Pick `w ∈ {q₁, q₃}` on the same strict side of `lineThrough b₁ b₁'` as `b₀'`!
  obtain ⟨w, hw_seg, hw_pos⟩ : ∃ w : Point,
      (∀ δ : ℝ, 0 < δ → δ < 1 → (1 - δ) • z + δ • w ∈ segment ℝ q₁ q₃) ∧
      0 < orient b₁ b₁' w / orient b₁ b₁' b₀' := by
    rcases lt_or_gt_of_ne (div_ne_zero hq₁_ne hb₀'_ne) with hneg | hpos
    · refine ⟨q₃, fun δ hδ0 hδ1 ↦ ?_, ?_⟩
      · set s := (1 - δ) * t + δ
        refine ⟨1 - s, s, ?_, ?_, by ring, ?_⟩
        · have := mul_lt_of_lt_one_right (show 0 < 1 - δ by linarith) ht1
          dsimp only [s]; linarith
        · exact (add_pos (mul_pos (by linarith) ht0) hδ0).le
        · dsimp only [z, s]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      · have hdiv : (1 - t) * (orient b₁ b₁' q₁ / orient b₁ b₁' b₀') +
            t * (orient b₁ b₁' q₃ / orient b₁ b₁' b₀') = 0 := by
          rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, h1, zero_div]
        nlinarith
    · refine ⟨q₁, fun δ hδ0 hδ1 ↦ ?_, hpos⟩
      set s := (1 - δ) * t
      refine ⟨1 - s, s, ?_, ?_, by ring, ?_⟩
      · have := mul_lt_of_lt_one_right (show 0 < 1 - δ by linarith) ht1
        dsimp only [s]; linarith
      · exact (mul_pos (by linarith) ht0).le
      · dsimp only [z, s]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  -- Move from `z` slightly toward `w` into `interior △(b₁, b₁', b₀') ⊆ interior B`!
  set c1 := orient b₁' b₀' z / orient b₁ b₁' b₀'
  set c2 := orient b₀' b₁ z / orient b₁ b₁' b₀'
  set w1 := orient b₁' b₀' w / orient b₁ b₁' b₀'
  set w2 := orient b₀' b₁ w / orient b₁ b₁' b₀'
  have hc1 : 0 < c1 := by
    have hcyc : orient b₁' b₀' b₁ = orient b₁ b₁' b₀' := by rw [orient_eq, orient_eq]; ring
    dsimp only [c1]; rw [hz_eq, orient_affine_comb, orient_self_left, mul_zero, add_zero,
      hcyc, mul_div_cancel_right₀ _ hb₀'_ne]; linarith
  have hc2 : 0 < c2 := by
    have hcyc : orient b₀' b₁ b₁' = orient b₁ b₁' b₀' := by rw [orient_eq, orient_eq]; ring
    dsimp only [c2]; rw [hz_eq, orient_affine_comb, orient_self_right, mul_zero, zero_add,
      hcyc, mul_div_cancel_right₀ _ hb₀'_ne]; exact hu0
  set d1 := |w1| + 1
  set d2 := |w2| + 1
  have hd1 : 0 < d1 := by dsimp only [d1]; linarith [abs_nonneg w1]
  have hd2 : 0 < d2 := by dsimp only [d2]; linarith [abs_nonneg w2]
  set δ := min (1 / 2) (min (c1 / (2 * d1)) (c2 / (2 * d2)))
  have hδ0 : 0 < δ :=
    lt_min (by norm_num) (lt_min (div_pos hc1 (by positivity)) (div_pos hc2 (by positivity)))
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨(1 - δ) • z + δ • w, hw_seg δ hδ0 hδ1,
    htri_sub ((mem_interior_triangle_iff hb₀'_ne).mpr ⟨?_, ?_, ?_⟩)⟩
  · rw [orient_affine_comb, add_div, mul_div_assoc, mul_div_assoc]
    have hle1 : δ ≤ c1 / (2 * d1) := (min_le_right _ _).trans (min_le_left _ _)
    have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
    have habs : -d1 < w1 := by have := neg_abs_le w1; dsimp only [d1]; linarith
    have hmul_le : δ * d1 ≤ c1 / 2 := by
      have := mul_le_mul_of_nonneg_right hle1 hd1.le
      have hsimp : c1 / (2 * d1) * d1 = c1 / 2 := by field_simp [hd1.ne']
      linarith
    change 0 < (1 - δ) * c1 + δ * w1
    nlinarith [mul_lt_mul_of_pos_left habs hδ0,
      mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ≤ 1 - δ by linarith) hc1.le]
  · rw [orient_affine_comb, add_div, mul_div_assoc, mul_div_assoc]
    have hle2 : δ ≤ c2 / (2 * d2) := (min_le_right _ _).trans (min_le_right _ _)
    have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
    have habs : -d2 < w2 := by have := neg_abs_le w2; dsimp only [d2]; linarith
    have hmul_le : δ * d2 ≤ c2 / 2 := by
      have := mul_le_mul_of_nonneg_right hle2 hd2.le
      have hsimp : c2 / (2 * d2) * d2 = c2 / 2 := by field_simp [hd2.ne']
      linarith
    change 0 < (1 - δ) * c2 + δ * w2
    nlinarith [mul_lt_mul_of_pos_left habs hδ0,
      mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ≤ 1 - δ by linarith) hc2.le]
  · rw [orient_affine_comb, hz_or0, mul_zero, zero_add, mul_div_assoc]
    exact mul_pos hδ0 hw_pos

/-- **Lemma B.2 (`lem:criticalTangent`)**: Let `B` be a convex body with nonempty interior and let
`s(q₁, q₃), s(q₂, q₄)` be crossing segments with `q₁, q₂, q₃ ∉ B` and `segment ℝ q₁ q₃` disjoint
from `interior B`. Given two distinct supporting tangent lines `ℓ_k, ℓ_k'` to `B` through each
`q_k` (`k ∈ {1, 2, 3}`), none containing two points of `{q₁, q₂, q₃}`, at least one of these six
lines crosses `s(q₁, q₃)` or `s(q₂, q₄)`. -/
theorem lem_criticalTangent {B : Set Point} (hconv : Convex ℝ B) (hint : (interior B).Nonempty)
    {q₁ q₂ q₃ q₄ : Point} (hcr : ProperCross q₁ q₃ q₂ q₄)
    (hq₁B : q₁ ∉ B) (hq₂B : q₂ ∉ B) (hq₃B : q₃ ∉ B)
    (hdisj : Disjoint (segment ℝ q₁ q₃) (interior B))
    {ℓ₁ ℓ₁' ℓ₂ ℓ₂' ℓ₃ ℓ₃' : AffineSubspace ℝ Point}
    (hs₁ : IsSupportingLine B ℓ₁) (hq₁_1 : q₁ ∈ ℓ₁)
    (hs₁' : IsSupportingLine B ℓ₁') (hq₁_2 : q₁ ∈ ℓ₁') (hne₁ : ℓ₁ ≠ ℓ₁')
    (hs₂ : IsSupportingLine B ℓ₂) (hq₂_1 : q₂ ∈ ℓ₂)
    (hs₂' : IsSupportingLine B ℓ₂') (hq₂_2 : q₂ ∈ ℓ₂') (hne₂ : ℓ₂ ≠ ℓ₂')
    (hs₃ : IsSupportingLine B ℓ₃) (hq₃_1 : q₃ ∈ ℓ₃)
    (hs₃' : IsSupportingLine B ℓ₃') (hq₃_2 : q₃ ∈ ℓ₃') (hne₃ : ℓ₃ ≠ ℓ₃')
    (hgp₁ : q₂ ∉ ℓ₁ ∧ q₃ ∉ ℓ₁ ∧ q₂ ∉ ℓ₁' ∧ q₃ ∉ ℓ₁')
    (hgp₂ : q₁ ∉ ℓ₂ ∧ q₃ ∉ ℓ₂ ∧ q₁ ∉ ℓ₂' ∧ q₃ ∉ ℓ₂')
    (hgp₃ : q₁ ∉ ℓ₃ ∧ q₂ ∉ ℓ₃ ∧ q₁ ∉ ℓ₃' ∧ q₂ ∉ ℓ₃') :
    ∃ ℓ ∈ ({ℓ₁, ℓ₁', ℓ₂, ℓ₂', ℓ₃, ℓ₃'} : Set (AffineSubspace ℝ Point)),
      LineCrossSeg ℓ s(q₁, q₃) ∨ LineCrossSeg ℓ s(q₂, q₄) := by
  by_contra hnone
  push Not at hnone
  have hnc : ∀ ℓ ∈ ({ℓ₁, ℓ₁', ℓ₂, ℓ₂', ℓ₃, ℓ₃'} : Set (AffineSubspace ℝ Point)),
      ¬ LineCrossSeg ℓ s(q₁, q₃) ∧ ¬ LineCrossSeg ℓ s(q₂, q₄) := hnone
  -- Extract oriented tangent data `(b_k, q_k)` with `B ⊆ {orient b_k q_k x ≥ 0}` (`+`-tangent)
  -- and `(b_k', q_k)` with `B ⊆ {orient b_k' q_k x ≤ 0}` (`-`-tangent) for each `k ∈ {1, 2, 3}`!
  have hpair_orient : ∀ {q : Point} {L₁ L₂ : AffineSubspace ℝ Point}, q ∉ B →
      IsSupportingLine B L₁ → q ∈ L₁ → IsSupportingLine B L₂ → q ∈ L₂ → L₁ ≠ L₂ →
      ∃ bP bM : Point, bP ∈ B ∧ bM ∈ B ∧ bP ≠ q ∧ bM ≠ q ∧
        ((L₁ = lineThrough bP q ∧ L₂ = lineThrough bM q) ∨
         (L₂ = lineThrough bP q ∧ L₁ = lineThrough bM q)) ∧
        (∀ x ∈ B, 0 ≤ orient bP q x) ∧ (∀ x ∈ B, orient bM q x ≤ 0) := by
    intro q L₁ L₂ hqB hS1 hq1 hS2 hq2 hne
    obtain ⟨b₁, hb₁B, _, hb₁q, hL1_eq, hside1⟩ := hS1.orient_side hq1 hqB
    obtain ⟨b₂, hb₂B, _, hb₂q, hL2_eq, hside2⟩ := hS2.orient_side hq2 hqB
    have hnot_same : ¬ ((∀ x ∈ B, 0 ≤ orient b₁ q x) ∧ (∀ x ∈ B, 0 ≤ orient b₂ q x)) := by
      rintro ⟨h1, h2⟩
      have ha := h1 b₂ hb₂B
      have hb := h2 b₁ hb₁B
      have hswap : orient b₂ q b₁ = -orient b₁ q b₂ := by
        rw [orient_eq, orient_eq]; ring
      have h0 : orient b₁ q b₂ = 0 := by linarith
      have hb₂_on : b₂ ∈ lineThrough b₁ q := (mem_lineThrough_iff_orient_eq_zero hb₁q).mpr h0
      apply hne; rw [hL1_eq, hL2_eq]
      exact (lineThrough_eq_of_mem hb₁q hb₂q hb₂_on
        ((mem_lineThrough_iff_orient_eq_zero hb₁q).mpr (orient_self_right _ _))).symm
    have hnot_same_neg : ¬ ((∀ x ∈ B, orient b₁ q x ≤ 0) ∧ (∀ x ∈ B, orient b₂ q x ≤ 0)) := by
      rintro ⟨h1, h2⟩
      have ha := h1 b₂ hb₂B
      have hb := h2 b₁ hb₁B
      have hswap : orient b₂ q b₁ = -orient b₁ q b₂ := by
        rw [orient_eq, orient_eq]; ring
      have h0 : orient b₁ q b₂ = 0 := by linarith
      have hb₂_on : b₂ ∈ lineThrough b₁ q := (mem_lineThrough_iff_orient_eq_zero hb₁q).mpr h0
      apply hne; rw [hL1_eq, hL2_eq]
      exact (lineThrough_eq_of_mem hb₁q hb₂q hb₂_on
        ((mem_lineThrough_iff_orient_eq_zero hb₁q).mpr (orient_self_right _ _))).symm
    rcases hside1 with h1p | h1n <;> rcases hside2 with h2p | h2n
    · exact absurd ⟨h1p, h2p⟩ hnot_same
    · exact ⟨b₁, b₂, hb₁B, hb₂B, hb₁q, hb₂q, Or.inl ⟨hL1_eq, hL2_eq⟩, h1p, h2n⟩
    · exact ⟨b₂, b₁, hb₂B, hb₁B, hb₂q, hb₁q, Or.inr ⟨hL2_eq, hL1_eq⟩, h2p, h1n⟩
    · exact absurd ⟨h1n, h2n⟩ hnot_same_neg
  obtain ⟨b₁P, b₁M, hb₁PB, hb₁MB, hb₁Pq, hb₁Mq, h1eq, h1P_B, h1M_B⟩ :=
    hpair_orient hq₁B hs₁ hq₁_1 hs₁' hq₁_2 hne₁
  obtain ⟨b₂P, b₂M, hb₂PB, hb₂MB, hb₂Pq, hb₂Mq, h2eq, h2P_B, h2M_B⟩ :=
    hpair_orient hq₂B hs₂ hq₂_1 hs₂' hq₂_2 hne₂
  obtain ⟨b₃P, b₃M, hb₃PB, hb₃MB, hb₃Pq, hb₃Mq, h3eq, h3P_B, h3M_B⟩ :=
    hpair_orient hq₃B hs₃ hq₃_1 hs₃' hq₃_2 hne₃
  -- Pack the 3 `+`-lines and 3 `-`-lines with their Q-side property and general-position exclusion!
  let Q : Set Point := {q₁, q₂, q₃, q₄}
  have hQ_side : ∀ (L : AffineSubspace ℝ Point) (b q : Point),
      L ∈ ({ℓ₁, ℓ₁', ℓ₂, ℓ₂', ℓ₃, ℓ₃'} : Set (AffineSubspace ℝ Point)) →
      (q₁ ∈ L ∨ q₂ ∈ L ∨ q₃ ∈ L) → b ≠ q → L = lineThrough b q →
      (∀ x ∈ Q, 0 ≤ orient b q x) ∨ (∀ x ∈ Q, orient b q x ≤ 0) :=
    fun L b q hL hqL hbq hLeq ↦
      all_four_same_side_of_not_cross hcr hqL (hnc L hL).1 (hnc L hL).2 hbq hLeq
  have h1P_Q : (∀ x ∈ Q, 0 ≤ orient b₁P q₁ x) ∨ (∀ x ∈ Q, orient b₁P q₁ x ≤ 0) := by
    rcases h1eq with ⟨hA, _⟩ | ⟨hA, _⟩
    · exact hQ_side ℓ₁ b₁P q₁ (by simp) (Or.inl hq₁_1) hb₁Pq hA
    · exact hQ_side ℓ₁' b₁P q₁ (by simp) (Or.inl hq₁_2) hb₁Pq hA
  have h1M_Q : (∀ x ∈ Q, 0 ≤ orient b₁M q₁ x) ∨ (∀ x ∈ Q, orient b₁M q₁ x ≤ 0) := by
    rcases h1eq with ⟨_, hA⟩ | ⟨_, hA⟩
    · exact hQ_side ℓ₁' b₁M q₁ (by simp) (Or.inl hq₁_2) hb₁Mq hA
    · exact hQ_side ℓ₁ b₁M q₁ (by simp) (Or.inl hq₁_1) hb₁Mq hA
  have h2P_Q : (∀ x ∈ Q, 0 ≤ orient b₂P q₂ x) ∨ (∀ x ∈ Q, orient b₂P q₂ x ≤ 0) := by
    rcases h2eq with ⟨hA, _⟩ | ⟨hA, _⟩
    · exact hQ_side ℓ₂ b₂P q₂ (by simp) (Or.inr (Or.inl hq₂_1)) hb₂Pq hA
    · exact hQ_side ℓ₂' b₂P q₂ (by simp) (Or.inr (Or.inl hq₂_2)) hb₂Pq hA
  have h2M_Q : (∀ x ∈ Q, 0 ≤ orient b₂M q₂ x) ∨ (∀ x ∈ Q, orient b₂M q₂ x ≤ 0) := by
    rcases h2eq with ⟨_, hA⟩ | ⟨_, hA⟩
    · exact hQ_side ℓ₂' b₂M q₂ (by simp) (Or.inr (Or.inl hq₂_2)) hb₂Mq hA
    · exact hQ_side ℓ₂ b₂M q₂ (by simp) (Or.inr (Or.inl hq₂_1)) hb₂Mq hA
  have h3P_Q : (∀ x ∈ Q, 0 ≤ orient b₃P q₃ x) ∨ (∀ x ∈ Q, orient b₃P q₃ x ≤ 0) := by
    rcases h3eq with ⟨hA, _⟩ | ⟨hA, _⟩
    · exact hQ_side ℓ₃ b₃P q₃ (by simp) (Or.inr (Or.inr hq₃_1)) hb₃Pq hA
    · exact hQ_side ℓ₃' b₃P q₃ (by simp) (Or.inr (Or.inr hq₃_2)) hb₃Pq hA
  have h3M_Q : (∀ x ∈ Q, 0 ≤ orient b₃M q₃ x) ∨ (∀ x ∈ Q, orient b₃M q₃ x ≤ 0) := by
    rcases h3eq with ⟨_, hA⟩ | ⟨_, hA⟩
    · exact hQ_side ℓ₃' b₃M q₃ (by simp) (Or.inr (Or.inr hq₃_2)) hb₃Mq hA
    · exact hQ_side ℓ₃ b₃M q₃ (by simp) (Or.inr (Or.inr hq₃_1)) hb₃Mq hA
  -- Helper: general-position non-collinearity for the 6 lines.
  have hnot_on_1P : q₂ ∉ lineThrough b₁P q₁ ∧ q₃ ∉ lineThrough b₁P q₁ := by
    rcases h1eq with ⟨hA, _⟩ | ⟨hA, _⟩
    · rw [← hA]; exact ⟨hgp₁.1, hgp₁.2.1⟩
    · rw [← hA]; exact ⟨hgp₁.2.2.1, hgp₁.2.2.2⟩
  have hnot_on_1M : q₂ ∉ lineThrough b₁M q₁ ∧ q₃ ∉ lineThrough b₁M q₁ := by
    rcases h1eq with ⟨_, hA⟩ | ⟨_, hA⟩
    · rw [← hA]; exact ⟨hgp₁.2.2.1, hgp₁.2.2.2⟩
    · rw [← hA]; exact ⟨hgp₁.1, hgp₁.2.1⟩
  have hnot_on_2P : q₁ ∉ lineThrough b₂P q₂ ∧ q₃ ∉ lineThrough b₂P q₂ := by
    rcases h2eq with ⟨hA, _⟩ | ⟨hA, _⟩
    · rw [← hA]; exact ⟨hgp₂.1, hgp₂.2.1⟩
    · rw [← hA]; exact ⟨hgp₂.2.2.1, hgp₂.2.2.2⟩
  have hnot_on_2M : q₁ ∉ lineThrough b₂M q₂ ∧ q₃ ∉ lineThrough b₂M q₂ := by
    rcases h2eq with ⟨_, hA⟩ | ⟨_, hA⟩
    · rw [← hA]; exact ⟨hgp₂.2.2.1, hgp₂.2.2.2⟩
    · rw [← hA]; exact ⟨hgp₂.1, hgp₂.2.1⟩
  have hnot_on_3P : q₁ ∉ lineThrough b₃P q₃ ∧ q₂ ∉ lineThrough b₃P q₃ := by
    rcases h3eq with ⟨hA, _⟩ | ⟨hA, _⟩
    · rw [← hA]; exact ⟨hgp₃.1, hgp₃.2.1⟩
    · rw [← hA]; exact ⟨hgp₃.2.2.1, hgp₃.2.2.2⟩
  have hnot_on_3M : q₁ ∉ lineThrough b₃M q₃ ∧ q₂ ∉ lineThrough b₃M q₃ := by
    rcases h3eq with ⟨_, hA⟩ | ⟨_, hA⟩
    · rw [← hA]; exact ⟨hgp₃.2.2.1, hgp₃.2.2.2⟩
    · rw [← hA]; exact ⟨hgp₃.1, hgp₃.2.1⟩
  -- Case 2 engine: if ANY line separates `B` from `Q` (with at most 1 of `{q₁, q₂, q₃}` on it),
  -- then among the 3 `+`-lines there is ≤ 1 `O+` line AND ≤ 1 `S+` line → contradiction (`3 ≤ 2`)!
  have hcase2 : (∃ v : Point, v ≠ 0 ∧ ∃ c : ℝ,
      (∀ x ∈ B, c ≤ inner ℝ v x) ∧ (∀ x ∈ Q, inner ℝ v x ≤ c) ∧
      (∀ x y : Point, x ∈ ({q₁, q₂, q₃} : Set Point) → y ∈ ({q₁, q₂, q₃} : Set Point) →
        x ≠ y → inner ℝ v x = c → inner ℝ v y < c)) → False := by
    rintro ⟨v, hv_ne, c, hvB, hvQ, hv_uniq⟩
    -- At most 1 `O+` line among the 3 `+`-lines!
    have hnot_two_O : ∀ {b_a q_a b_b q_b : Point}, b_a ∈ B → b_b ∈ B →
        q_a ∈ Q → q_b ∈ Q → b_a ≠ q_a → b_b ≠ q_b → q_b ∉ lineThrough b_a q_a →
        (∀ x ∈ B, 0 ≤ orient b_a q_a x) → (∀ x ∈ Q, orient b_a q_a x ≤ 0) →
        (∀ x ∈ B, 0 ≤ orient b_b q_b x) → (∀ x ∈ Q, orient b_b q_b x ≤ 0) → False := by
      intro b_a q_a b_b q_b hbaB hbbB hqaQ hqbQ hbaqa hbbqb hqb_not haB haQ hbB hbQ
      have hid : orient b_b q_b q_a - orient b_b q_b b_a =
          orient b_a q_a b_b - orient b_a q_a q_b := by
        rw [orient_eq, orient_eq, orient_eq, orient_eq]; ring
      have h1 := hbQ q_a hqaQ
      have h2 := hbB b_a hbaB
      have h3 := haB b_b hbbB
      have h4 := haQ q_b hqbQ
      have hqb0 : orient b_a q_a q_b = 0 := by linarith
      exact hqb_not ((mem_lineThrough_iff_orient_eq_zero hbaqa).mpr hqb0)
    -- At most 1 `S+` line among the 3 `+`-lines!
    have hnot_two_S : ∀ {b_a q_a b_b q_b : Point}, b_a ∈ B → b_b ∈ B →
        q_a ∉ B → q_b ∉ B → q_a ∈ ({q₁, q₂, q₃} : Set Point) →
        q_b ∈ ({q₁, q₂, q₃} : Set Point) → q_a ≠ q_b → b_a ≠ q_a → b_b ≠ q_b →
        q_b ∉ lineThrough b_a q_a → q_a ∉ lineThrough b_b q_b →
        (∀ x ∈ B, 0 ≤ orient b_a q_a x) → (∀ x ∈ Q, 0 ≤ orient b_a q_a x) →
        (∀ x ∈ B, 0 ≤ orient b_b q_b x) → (∀ x ∈ Q, 0 ≤ orient b_b q_b x) → False := by
      intro b_a q_a b_b q_b hbaB hbbB hqaB hqbB hqa3 hqb3 hqab hbaqa hbbqb
        hqb_not hqa_not haB haQ hbB hbQ
      have hqaQ : q_a ∈ Q := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hqa3 ⊢
        rcases hqa3 with rfl | rfl | rfl <;> simp [Q]
      have hqbQ : q_b ∈ Q := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hqb3 ⊢
        rcases hqb3 with rfl | rfl | rfl <;> simp [Q]
      have hqaqb_ba : 0 < orient q_a q_b b_a := by
        have hge : 0 ≤ orient b_a q_a q_b := haQ q_b hqbQ
        have hne : orient b_a q_a q_b ≠ 0 := fun h0 ↦
          hqb_not ((mem_lineThrough_iff_orient_eq_zero hbaqa).mpr h0)
        have hcyc : orient q_a q_b b_a = orient b_a q_a q_b := by rw [orient_cycle]
        rw [hcyc]; exact lt_of_le_of_ne hge (Ne.symm hne)
      have hqaqb_bb : orient q_a q_b b_b < 0 := by
        have hge : 0 ≤ orient b_b q_b q_a := hbQ q_a hqaQ
        have hne : orient b_b q_b q_a ≠ 0 := fun h0 ↦
          hqa_not ((mem_lineThrough_iff_orient_eq_zero hbbqb).mpr h0)
        have hcyc : orient q_a q_b b_b = -orient b_b q_b q_a := by
          rw [orient_eq, orient_eq]; ring
        rw [hcyc]; linarith [lt_of_le_of_ne hge (Ne.symm hne)]
      set u := orient q_a q_b b_a / (orient q_a q_b b_a - orient q_a q_b b_b)
      have hden : 0 < orient q_a q_b b_a - orient q_a q_b b_b := by linarith
      have hu0 : 0 < u := div_pos hqaqb_ba hden
      have hu1 : u < 1 := (div_lt_one hden).mpr (by linarith)
      set m : Point := (1 - u) • b_a + u • b_b
      have hm_or : orient q_a q_b m = 0 := by
        dsimp only [m]; rw [orient_affine_comb]; dsimp only [u]; field_simp [hden.ne']; ring
      obtain ⟨t, ht_eq⟩ := exists_affine_param_of_orient_eq_zero hqab hm_or
      have hbab_qa : orient b_a b_b q_a ≤ 0 := by
        have h1 : orient b_a b_b q_a = -orient b_a q_a b_b := by rw [orient_eq, orient_eq]; ring
        linarith [haB b_b hbbB]
      have hbab_qb : 0 ≤ orient b_a b_b q_b := by
        have h1 : orient b_a b_b q_b = orient b_b q_b b_a := by rw [orient_eq, orient_eq]; ring
        linarith [hbB b_a hbaB]
      have hbab_ne : orient b_a b_b q_a ≠ 0 ∨ orient b_a b_b q_b ≠ 0 := by
        by_contra hboth; push Not at hboth
        have hdet : orient q_a q_b b_a - orient q_a q_b b_b =
            orient b_a b_b q_b - orient b_a b_b q_a := by
          rw [orient_eq, orient_eq, orient_eq, orient_eq]; ring
        linarith
      have hbab_m : (1 - t) * orient b_a b_b q_a + t * orient b_a b_b q_b = 0 := by
        have h1 : orient b_a b_b ((1 - t) • q_a + t • q_b) = 0 := by
          rw [← ht_eq]; dsimp only [m]
          rw [orient_affine_comb, orient_self_left, orient_self_right]; ring
        rwa [orient_affine_comb] at h1
      have ht0 : 0 ≤ t := by
        rcases hbab_ne with h1 | h2
        · have : orient b_a b_b q_a < 0 := lt_of_le_of_ne hbab_qa h1
          nlinarith
        · have : 0 < orient b_a b_b q_b := lt_of_le_of_ne hbab_qb (Ne.symm h2)
          nlinarith
      have ht1 : t ≤ 1 := by
        rcases hbab_ne with h1 | h2
        · have : orient b_a b_b q_a < 0 := lt_of_le_of_ne hbab_qa h1
          nlinarith
        · have : 0 < orient b_a b_b q_b := lt_of_le_of_ne hbab_qb (Ne.symm h2)
          nlinarith
      have hm_B : m ∈ B := hconv hbaB hbbB (by linarith) hu0.le (by ring)
      have ht_pos : 0 < t := lt_of_le_of_ne ht0 (fun h ↦ by
        rw [← h, sub_zero, one_smul, zero_smul, add_zero] at ht_eq
        exact hqaB (ht_eq ▸ hm_B))
      have ht_lt : t < 1 := lt_of_le_of_ne ht1 (fun h ↦ by
        rw [h, sub_self, zero_smul, one_smul, zero_add] at ht_eq
        exact hqbB (ht_eq ▸ hm_B))
      have hvm_ge : c ≤ inner ℝ v m := hvB m hm_B
      have hvm_eq : inner ℝ v m = (1 - t) * inner ℝ v q_a + t * inner ℝ v q_b := by
        rw [ht_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have hqa_le := hvQ q_a hqaQ
      have hqb_le := hvQ q_b hqbQ
      have hqa_eq : inner ℝ v q_a = c := by nlinarith
      have hqb_lt : inner ℝ v q_b < c := hv_uniq q_a q_b hqa3 hqb3 hqab hqa_eq
      nlinarith
    -- Now Pigeonhole on the 3 `+`-lines (`1P`, `2P`, `3P`): at least two share `S+` or `O+`!
    have hq12 : q₁ ≠ q₂ := hcr.ne_13
    have hq13 : q₁ ≠ q₃ := hcr.ne_12
    have hq23 : q₂ ≠ q₃ := hcr.ne_23.symm
    rcases h1P_Q with h1S | h1O <;> rcases h2P_Q with h2S | h2O <;> rcases h3P_Q with h3S | h3O
    · exact hnot_two_S hb₁PB hb₂PB hq₁B hq₂B (by simp) (by simp) hq12 hb₁Pq hb₂Pq
        hnot_on_1P.1 hnot_on_2P.1 h1P_B h1S h2P_B h2S
    · exact hnot_two_S hb₁PB hb₂PB hq₁B hq₂B (by simp) (by simp) hq12 hb₁Pq hb₂Pq
        hnot_on_1P.1 hnot_on_2P.1 h1P_B h1S h2P_B h2S
    · exact hnot_two_S hb₁PB hb₃PB hq₁B hq₃B (by simp) (by simp) hq13 hb₁Pq hb₃Pq
        hnot_on_1P.2 hnot_on_3P.1 h1P_B h1S h3P_B h3S
    · exact hnot_two_O hb₂PB hb₃PB (by simp [Q]) (by simp [Q]) hb₂Pq hb₃Pq
        hnot_on_2P.2 h2P_B h2O h3P_B h3O
    · exact hnot_two_S hb₂PB hb₃PB hq₂B hq₃B (by simp) (by simp) hq23 hb₂Pq hb₃Pq
        hnot_on_2P.2 hnot_on_3P.2 h2P_B h2S h3P_B h3S
    · exact hnot_two_O hb₁PB hb₃PB (by simp [Q]) (by simp [Q]) hb₁Pq hb₃Pq
        hnot_on_1P.2 h1P_B h1O h3P_B h3O
    · exact hnot_two_O hb₁PB hb₂PB (by simp [Q]) (by simp [Q]) hb₁Pq hb₂Pq
        hnot_on_1P.1 h1P_B h1O h2P_B h2O
    · exact hnot_two_O hb₁PB hb₂PB (by simp [Q]) (by simp [Q]) hb₁Pq hb₂Pq
        hnot_on_1P.1 h1P_B h1O h2P_B h2O
  -- Helper: any `O+` or `O-` line feeds directly into `hcase2`!
  have hsep_of_orient : ∀ {b q : Point} (hq3 : q ∈ ({q₁, q₂, q₃} : Set Point)),
      b ≠ q → (∀ x ∈ ({q₁, q₂, q₃} : Set Point), x ≠ q → x ∉ lineThrough b q) →
      ((∀ x ∈ B, 0 ≤ orient b q x) ∧ (∀ x ∈ Q, orient b q x ≤ 0)) ∨
      ((∀ x ∈ B, orient b q x ≤ 0) ∧ (∀ x ∈ Q, 0 ≤ orient b q x)) → False := by
    intro b q hq3 hbq hgp hside
    set w₀ : Point := WithLp.toLp 2 ![-(q 1 - b 1), q 0 - b 0]
    have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ by
      apply hbq; ext i; fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
      · have := congrArg (fun p : Point ↦ p 1) h0
        simp only [w₀, PiLp.zero_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at this
        linarith
      · have := congrArg (fun p : Point ↦ p 0) h0
        simp only [w₀, PiLp.zero_apply, Matrix.cons_val_zero] at this; linarith
    have hor_eq_inner : ∀ x : Point, orient b q x = inner ℝ w₀ x - inner ℝ w₀ b := fun x ↦ by
      rw [orient_eq, EuclideanSpace.inner_eq_star_dotProduct,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotProduct, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp only [star_trivial, w₀, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rcases hside with ⟨hB, hQ⟩ | ⟨hB, hQ⟩
    · refine hcase2 ⟨w₀, hw₀_ne, inner ℝ w₀ b, fun x hx ↦ by linarith [hB x hx, hor_eq_inner x],
        fun x hx ↦ by linarith [hQ x hx, hor_eq_inner x], fun x y hx3 hy3 hxy hxc ↦ ?_⟩
      have hxq : x = q := by
        by_contra hne
        exact hgp x hx3 hne ((mem_lineThrough_iff_orient_eq_zero hbq).mpr
          (by rw [hor_eq_inner x, hxc, sub_self]))
      subst hxq
      have hy_ne : orient b x y ≠ 0 := fun h0 ↦
        hgp y hy3 hxy.symm ((mem_lineThrough_iff_orient_eq_zero hbq).mpr h0)
      have hy_le := hQ y (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy3 ⊢
        rcases hy3 with rfl | rfl | rfl <;> simp [Q])
      have hy_lt : orient b x y < 0 := lt_of_le_of_ne hy_le hy_ne
      linarith [hor_eq_inner y]
    · refine hcase2 ⟨-w₀, neg_ne_zero.mpr hw₀_ne, -inner ℝ w₀ b,
        fun x hx ↦ by rw [inner_neg_left]; linarith [hB x hx, hor_eq_inner x],
        fun x hx ↦ by rw [inner_neg_left]; linarith [hQ x hx, hor_eq_inner x],
        fun x y hx3 hy3 hxy hxc ↦ ?_⟩
      rw [inner_neg_left] at hxc ⊢
      have hxq : x = q := by
        by_contra hne
        exact hgp x hx3 hne ((mem_lineThrough_iff_orient_eq_zero hbq).mpr
          (by rw [hor_eq_inner x]; linarith))
      subst hxq
      have hy_ne : orient b x y ≠ 0 := fun h0 ↦
        hgp y hy3 hxy.symm ((mem_lineThrough_iff_orient_eq_zero hbq).mpr h0)
      have hy_ge := hQ y (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy3 ⊢
        rcases hy3 with rfl | rfl | rfl <;> simp [Q])
      have hy_gt : 0 < orient b x y := lt_of_le_of_ne hy_ge (Ne.symm hy_ne)
      linarith [hor_eq_inner y]
  -- Eliminate all `O` cases at `q₁` and `q₃`, reducing to Case 1!
  have hgp1_all : ∀ x ∈ ({q₁, q₂, q₃} : Set Point), x ≠ q₁ →
      x ∉ lineThrough b₁P q₁ ∧ x ∉ lineThrough b₁M q₁ := by
    intro x hx hne; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact ⟨hnot_on_1P.1, hnot_on_1M.1⟩
    · exact ⟨hnot_on_1P.2, hnot_on_1M.2⟩
  have hgp3_all : ∀ x ∈ ({q₁, q₂, q₃} : Set Point), x ≠ q₃ →
      x ∉ lineThrough b₃P q₃ ∧ x ∉ lineThrough b₃M q₃ := by
    intro x hx hne; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨hnot_on_3P.1, hnot_on_3M.1⟩
    · exact ⟨hnot_on_3P.2, hnot_on_3M.2⟩
    · exact absurd rfl hne
  have h1P_S : ∀ x ∈ Q, 0 ≤ orient b₁P q₁ x := h1P_Q.resolve_right (fun hO ↦
    hsep_of_orient (by simp) hb₁Pq (fun x hx hn ↦ (hgp1_all x hx hn).1) (Or.inl ⟨h1P_B, hO⟩))
  have h1M_S : ∀ x ∈ Q, orient b₁M q₁ x ≤ 0 := h1M_Q.resolve_left (fun hO ↦
    hsep_of_orient (by simp) hb₁Mq (fun x hx hn ↦ (hgp1_all x hx hn).2) (Or.inr ⟨h1M_B, hO⟩))
  have h3P_S : ∀ x ∈ Q, 0 ≤ orient b₃P q₃ x := h3P_Q.resolve_right (fun hO ↦
    hsep_of_orient (by simp) hb₃Pq (fun x hx hn ↦ (hgp3_all x hx hn).1) (Or.inl ⟨h3P_B, hO⟩))
  have h3M_S : ∀ x ∈ Q, orient b₃M q₃ x ≤ 0 := h3M_Q.resolve_left (fun hO ↦
    hsep_of_orient (by simp) hb₃Mq (fun x hx hn ↦ (hgp3_all x hx hn).2) (Or.inr ⟨h3M_B, hO⟩))
  -- Case 1: `q₃` lies in the cone of `B` from `q₁` AND `q₁` lies in the cone of `B` from `q₃`!
  have hray : ∀ {q_s q_t bP bM : Point}, q_s ≠ q_t → bP ∈ B → bM ∈ B → bP ≠ q_s → bM ≠ q_s →
      q_t ∉ lineThrough bP q_s → q_t ∉ lineThrough bM q_s →
      lineThrough bP q_s ≠ lineThrough bM q_s →
      0 ≤ orient bP q_s q_t → orient bM q_s q_t ≤ 0 →
      0 ≤ orient bP q_s bM →
      ∃ t u : ℝ, 0 < t ∧ 0 < u ∧ u < 1 ∧
        (1 - t) • q_s + t • q_t = (1 - u) • bP + u • bM ∧
        0 < orient q_s q_t bP ∧ orient q_s q_t bM < 0 := by
    intro q_s q_t bP bM hst hbPB hbMB hbPq hbMq hqt_notP hqt_notM hne_L hPge hMle hPMge
    have hPgt : 0 < orient bP q_s q_t := lt_of_le_of_ne hPge (fun h0 ↦
      hqt_notP ((mem_lineThrough_iff_orient_eq_zero hbPq).mpr h0.symm))
    have hMlt : orient bM q_s q_t < 0 := lt_of_le_of_ne hMle (fun h0 ↦
      hqt_notM ((mem_lineThrough_iff_orient_eq_zero hbMq).mpr h0))
    have hPMgt : 0 < orient bP q_s bM := lt_of_le_of_ne hPMge (fun h0 ↦ by
      apply hne_L
      exact lineThrough_eq_of_mem hbPq hbMq
        ((mem_lineThrough_iff_orient_eq_zero hbPq).mpr h0.symm)
        ((mem_lineThrough_iff_orient_eq_zero hbPq).mpr (orient_self_right _ _)) |>.symm)
    have hst_P : 0 < orient q_s q_t bP := by
      have : orient q_s q_t bP = orient bP q_s q_t := by rw [orient_cycle]
      linarith
    have hst_M : orient q_s q_t bM < 0 := by
      have : orient q_s q_t bM = orient bM q_s q_t := by rw [orient_cycle]
      linarith
    set u := orient q_s q_t bP / (orient q_s q_t bP - orient q_s q_t bM)
    have hden : 0 < orient q_s q_t bP - orient q_s q_t bM := by linarith
    have hu0 : 0 < u := div_pos hst_P hden
    have hu1 : u < 1 := (div_lt_one hden).mpr (by linarith)
    set z : Point := (1 - u) • bP + u • bM
    have hz_or : orient q_s q_t z = 0 := by
      dsimp only [z]; rw [orient_affine_comb]; dsimp only [u]; field_simp [hden.ne']; ring
    obtain ⟨t, ht_eq⟩ := exists_affine_param_of_orient_eq_zero hst hz_or
    have ht0 : 0 < t := by
      have h1 := congrArg (orient bP q_s) ht_eq
      dsimp only [z] at h1
      rw [orient_affine_comb, orient_affine_comb, orient_self_left, orient_self_right] at h1
      nlinarith
    exact ⟨t, u, ht0, hu0, hu1, ht_eq.symm, hst_P, hst_M⟩
  have hL1_ne : lineThrough b₁P q₁ ≠ lineThrough b₁M q₁ := by
    rcases h1eq with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · rw [← hA, ← hB]; exact hne₁
    · rw [← hA, ← hB]; exact hne₁.symm
  have hL3_ne : lineThrough b₃P q₃ ≠ lineThrough b₃M q₃ := by
    rcases h3eq with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · rw [← hA, ← hB]; exact hne₃
    · rw [← hA, ← hB]; exact hne₃.symm
  obtain ⟨t₁, u₁, ht₁0, hu₁0, hu₁1, hz₁_eq, h1_orP, h1_orM⟩ :=
    hray hcr.ne_12 hb₁PB hb₁MB hb₁Pq hb₁Mq hnot_on_1P.2 hnot_on_1M.2 hL1_ne
      (h1P_S q₃ (by simp [Q])) (h1M_S q₃ (by simp [Q])) (h1P_B b₁M hb₁MB)
  obtain ⟨s₃, u₃, hs₃0, hu₃0, hu₃1, hz₃_eq, h3_orP, h3_orM⟩ :=
    hray hcr.ne_12.symm hb₃PB hb₃MB hb₃Pq hb₃Mq hnot_on_3P.1 hnot_on_3M.1 hL3_ne
      (h3P_S q₁ (by simp [Q])) (h3M_S q₁ (by simp [Q])) (h3P_B b₃M hb₃MB)
  by_cases ht₁1 : t₁ < 1
  · exact Set.not_disjoint_iff_nonempty_inter.mpr
      (seg_inter_interior_of_cross_chord hconv hint hb₁PB hb₁MB ⟨h1_orP, h1_orM⟩
        ht₁0 ht₁1 hu₁0 hu₁1 hz₁_eq) hdisj
  · push Not at ht₁1
    by_cases hs₃1 : s₃ < 1
    · have hhit := seg_inter_interior_of_cross_chord hconv hint hb₃PB hb₃MB ⟨h3_orP, h3_orM⟩
        hs₃0 hs₃1 hu₃0 hu₃1 hz₃_eq
      rw [segment_symm] at hhit
      exact Set.not_disjoint_iff_nonempty_inter.mpr hhit hdisj
    · push Not at hs₃1
      -- `t₁ ≥ 1` and `s₃ ≥ 1` → `q₁` lies on `segment z₃ z₁ ⊆ B`, contradicting `q₁ ∉ B`!
      set z₁ : Point := (1 - t₁) • q₁ + t₁ • q₃
      set z₃ : Point := (1 - s₃) • q₃ + s₃ • q₁
      have hz₁B : z₁ ∈ B := hz₁_eq ▸ hconv hb₁PB hb₁MB (by linarith) hu₁0.le (by ring)
      have hz₃B : z₃ ∈ B := hz₃_eq ▸ hconv hb₃PB hb₃MB (by linarith) hu₃0.le (by ring)
      have hden : 0 < t₁ + s₃ - 1 := by linarith
      have hq₁_eq : q₁ = (t₁ / (t₁ + s₃ - 1)) • z₃ + ((s₃ - 1) / (t₁ + s₃ - 1)) • z₁ := by
        dsimp only [z₁, z₃]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hden.ne']; ring
      exact hq₁B (hq₁_eq ▸ hconv hz₃B hz₁B (div_nonneg ht₁0.le hden.le)
        (div_nonneg (by linarith) hden.le) (by field_simp [hden.ne']; ring))

/-! ### Constructing Two Supporting Tangents to `convexHull ℝ C` -/

/-- When `|C| ≥ 3` is in convex and affine general position, `interior (convexHull ℝ C)` is
nonempty. -/
theorem nonempty_interior_convexHull_of_card_ge_three {C : Finset Point}
    (hgen : EuclideanSpace.InAffineGeneralPosition (C : Set Point)) (hcard : 3 ≤ C.card) :
    (interior (convexHull ℝ (C : Set Point))).Nonempty := by
  have h1 : 2 < C.card := by omega
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :
      ∃ a ∈ C, ∃ b ∈ C, ∃ c ∈ C, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
    have hcard1 : 2 ≤ (C.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
    obtain ⟨b, hb_er⟩ := Finset.card_pos.mp (by omega : 0 < (C.erase a).card)
    have hcard2 : 1 ≤ ((C.erase a).erase b).card := by
      rw [Finset.card_erase_of_mem hb_er]; omega
    obtain ⟨c, hc_er⟩ := Finset.card_pos.mp (by omega : 0 < ((C.erase a).erase b).card)
    have hb := Finset.mem_of_mem_erase hb_er
    have hba := Finset.ne_of_mem_erase hb_er
    have hc_er1 := Finset.mem_of_mem_erase hc_er
    have hcb := Finset.ne_of_mem_erase hc_er
    have hc := Finset.mem_of_mem_erase hc_er1
    have hca := Finset.ne_of_mem_erase hc_er1
    exact ⟨a, ha, b, hb, c, hc, hba.symm, hca.symm, hcb.symm⟩
  have habc : orient a b c ≠ 0 := orient_ne_zero_of_inAffineGeneralPosition hgen
    (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) (Finset.mem_coe.mpr hc) hab hac hbc
  set g : Point := (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c
  have hg_int : g ∈ interior (convexHull ℝ ({a, b, c} : Set Point)) := by
    rw [mem_interior_triangle_iff habc]
    have hsum : (1 / 3 : ℝ) + 1 / 3 + 1 / 3 = 1 := by norm_num
    refine ⟨?_, ?_, ?_⟩
    · have hcyc : orient b c a = orient a b c := by rw [orient_eq, orient_eq]; ring
      dsimp only [g]
      rw [orient_comb₃ _ _ _ _ _ hsum]
      simp only [orient_self_left, orient_self_right, hcyc, mul_zero, add_zero]
      rw [mul_div_cancel_right₀ _ habc]; norm_num
    · have hcyc : orient c a b = orient a b c := by rw [orient_eq, orient_eq]; ring
      dsimp only [g]
      rw [orient_comb₃ _ _ _ _ _ hsum]
      simp only [orient_self_left, orient_self_right, hcyc, mul_zero, zero_add, add_zero]
      rw [mul_div_cancel_right₀ _ habc]; norm_num
    · dsimp only [g]
      rw [orient_comb₃ _ _ _ _ _ hsum]
      simp only [orient_self_left, orient_self_right, mul_zero, zero_add]
      rw [mul_div_cancel_right₀ _ habc]; norm_num
  have hsub : ({a, b, c} : Set Point) ⊆ (C : Set Point) := by
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> exact Finset.mem_coe.mpr ‹_›
  exact ⟨g, interior_mono (convexHull_mono hsub) hg_int⟩

/-- Given `C` with `|C| ≥ 3` in affine general position and `q ∉ convexHull ℝ C`, there exist two
distinct supporting tangent lines `ℓ₁ = lineThrough q b₁` and `ℓ₂ = lineThrough q b₂`
(`b₁, b₂ ∈ C`) to `convexHull ℝ C` passing through `q`. -/
theorem exists_two_tangents_convexHull {C : Finset Point}
    (hgen : EuclideanSpace.InAffineGeneralPosition (C : Set Point)) (hcard : 3 ≤ C.card)
    {q : Point} (hq_out : q ∉ convexHull ℝ (C : Set Point)) :
    ∃ b₁ ∈ C, ∃ b₂ ∈ C,
      IsSupportingLine (convexHull ℝ (C : Set Point)) (lineThrough q b₁) ∧
      IsSupportingLine (convexHull ℝ (C : Set Point)) (lineThrough q b₂) ∧
      lineThrough q b₁ ≠ lineThrough q b₂ := by
  classical
  have hC_ne : C.Nonempty := Finset.card_pos.mp (by omega)
  have hcomp : IsCompact (convexHull ℝ (C : Set Point)) :=
    Set.Finite.isCompact_convexHull (𝕜 := ℝ) C.finite_toSet
  have hconv : Convex ℝ (convexHull ℝ (C : Set Point)) := convex_convexHull ℝ _
  have hclosed : IsClosed (convexHull ℝ (C : Set Point)) := hcomp.isClosed
  obtain ⟨f, α, β, hfq, hαβ, hβ⟩ :=
    geometric_hahn_banach_compact_closed (convex_singleton q) isCompact_singleton
      hconv hclosed (Set.disjoint_singleton_left.mpr hq_out)
  -- Extract Riesz vector `u` representing `f` with `inner ℝ u q < inner ℝ u x` for all `x ∈ C`!
  set u : Point := (InnerProductSpace.toDual ℝ Point).symm f
  have hu_eq : ∀ x : Point, inner ℝ u x = f x := fun x ↦
    InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Point)
  have hu_sep : ∀ x ∈ C, 0 < inner ℝ u (x - q) := fun x hx ↦ by
    rw [inner_sub_right, hu_eq x, hu_eq q]
    linarith [hfq q rfl, hβ x (subset_convexHull ℝ _ (Finset.mem_coe.mpr hx))]
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    obtain ⟨c₀, hc₀⟩ := hC_ne
    have := hu_sep c₀ hc₀; rw [h0, inner_zero_left] at this; exact lt_irrefl 0 this
  -- Maximize and minimize the tangent slope `orient q (q + u) c / inner ℝ u (c - q)` over `c ∈ C`!
  let slope : Point → ℝ := fun c ↦ orient q (q + u) c / inner ℝ u (c - q)
  obtain ⟨b₁, hb₁C, hb₁_min⟩ := C.exists_min_image slope hC_ne
  obtain ⟨b₂, hb₂C, hb₂_max⟩ := C.exists_max_image slope hC_ne
  have hqb₁ : q ≠ b₁ := fun h ↦ hq_out (h ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hb₁C))
  have hqb₂ : q ≠ b₂ := fun h ↦ hq_out (h ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hb₂C))
  -- Key identity: `orient q b x` has the exact same sign as `slope x - slope b`!
  have hor_slope : ∀ b ∈ C, ∀ x ∈ C,
      (u 0 ^ 2 + u 1 ^ 2) * orient q b x =
        inner ℝ u (b - q) * inner ℝ u (x - q) * (slope x - slope b) := by
    intro b hb x hx
    have hdb : inner ℝ u (b - q) ≠ 0 := (hu_sep b hb).ne'
    have hdx : inner ℝ u (x - q) ≠ 0 := (hu_sep x hx).ne'
    dsimp only [slope]
    field_simp [hdb, hdx]
    rw [orient_eq, orient_eq, orient_eq, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [star_trivial, PiLp.add_apply, PiLp.sub_apply]
    ring
  have hu_sq : 0 < u 0 ^ 2 + u 1 ^ 2 := by
    by_contra hle; push Not at hle
    have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    apply hu_ne; ext i; fin_cases i <;> simp [h0, h1]
  -- Helper: build `IsSupportingLine` from a one-sided `orient q b` inequality on `C`!
  have hsupp_of_orient : ∀ b ∈ C, q ≠ b →
      ((∀ x ∈ C, 0 ≤ orient q b x) ∨ (∀ x ∈ C, orient q b x ≤ 0)) →
      IsSupportingLine (convexHull ℝ (C : Set Point)) (lineThrough q b) := by
    intro b hb hqb hside
    set w₀ : Point := WithLp.toLp 2 ![-(b 1 - q 1), b 0 - q 0]
    have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ by
      apply hqb; ext i; fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
      · have := congrArg (fun p : Point ↦ p 1) h0
        simp only [w₀, PiLp.zero_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at this
        linarith
      · have := congrArg (fun p : Point ↦ p 0) h0
        simp only [w₀, PiLp.zero_apply, Matrix.cons_val_zero] at this; linarith
    have hor_inner : ∀ x : Point, orient q b x = inner ℝ w₀ x - inner ℝ w₀ q := fun x ↦ by
      rw [orient_eq, EuclideanSpace.inner_eq_star_dotProduct,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotProduct, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp only [star_trivial, w₀, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have hwb : inner ℝ w₀ b = inner ℝ w₀ q := by
      have := hor_inner b; rw [orient_self_right] at this; linarith
    rcases hside with hpos | hneg
    · refine ⟨w₀, hw₀_ne, inner ℝ w₀ q, fun x ↦ ?_, ?_,
        b, subset_convexHull ℝ _ (Finset.mem_coe.mpr hb), hwb⟩
      · rw [mem_lineThrough_iff_orient_eq_zero hqb, hor_inner x, sub_eq_zero]
      · let H : Set Point := {x | inner ℝ w₀ q ≤ inner ℝ w₀ x}
        have hconvH : Convex ℝ H := by
          intro x hx y hy c₁ c₂ hc₁ hc₂ hsum
          change inner ℝ w₀ q ≤ inner ℝ w₀ x at hx
          change inner ℝ w₀ q ≤ inner ℝ w₀ y at hy
          change inner ℝ w₀ q ≤ inner ℝ w₀ (c₁ • x + c₂ • y)
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
          have h1 : c₁ * inner ℝ w₀ q + c₂ * inner ℝ w₀ q = inner ℝ w₀ q := by
            linear_combination inner ℝ w₀ q * hsum
          nlinarith [mul_le_mul_of_nonneg_left hx hc₁, mul_le_mul_of_nonneg_left hy hc₂]
        exact convexHull_min (fun x hx ↦ by
          change inner ℝ w₀ q ≤ inner ℝ w₀ x
          linarith [hpos x (Finset.mem_coe.mp hx), hor_inner x]) hconvH
    · refine ⟨-w₀, neg_ne_zero.mpr hw₀_ne, -inner ℝ w₀ q, fun x ↦ ?_, ?_,
        b, subset_convexHull ℝ _ (Finset.mem_coe.mpr hb), by rw [inner_neg_left, hwb]⟩
      · rw [mem_lineThrough_iff_orient_eq_zero hqb, hor_inner x, inner_neg_left, sub_eq_zero]
        constructor <;> intro h <;> linarith
      · let H : Set Point := {x | -inner ℝ w₀ q ≤ inner ℝ (-w₀) x}
        have hconvH : Convex ℝ H := by
          intro x hx y hy c₁ c₂ hc₁ hc₂ hsum
          change -inner ℝ w₀ q ≤ inner ℝ (-w₀) x at hx
          change -inner ℝ w₀ q ≤ inner ℝ (-w₀) y at hy
          change -inner ℝ w₀ q ≤ inner ℝ (-w₀) (c₁ • x + c₂ • y)
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
          have h1 : c₁ * (-inner ℝ w₀ q) + c₂ * (-inner ℝ w₀ q) = -inner ℝ w₀ q := by
            linear_combination -inner ℝ w₀ q * hsum
          nlinarith [mul_le_mul_of_nonneg_left hx hc₁, mul_le_mul_of_nonneg_left hy hc₂]
        exact convexHull_min (fun x hx ↦ by
          change -inner ℝ w₀ q ≤ inner ℝ (-w₀) x
          rw [inner_neg_left]; linarith [hneg x (Finset.mem_coe.mp hx), hor_inner x]) hconvH
  have hs₁ : IsSupportingLine (convexHull ℝ (C : Set Point)) (lineThrough q b₁) := by
    refine hsupp_of_orient b₁ hb₁C hqb₁ (Or.inl (fun x hx ↦ ?_))
    have h1 := hor_slope b₁ hb₁C x hx
    have h2 : 0 ≤ slope x - slope b₁ := sub_nonneg.mpr (hb₁_min x hx)
    have h3 : 0 ≤ inner ℝ u (b₁ - q) * inner ℝ u (x - q) * (slope x - slope b₁) :=
      mul_nonneg (mul_pos (hu_sep b₁ hb₁C) (hu_sep x hx)).le h2
    nlinarith
  have hs₂ : IsSupportingLine (convexHull ℝ (C : Set Point)) (lineThrough q b₂) := by
    refine hsupp_of_orient b₂ hb₂C hqb₂ (Or.inr (fun x hx ↦ ?_))
    have h1 := hor_slope b₂ hb₂C x hx
    have h2 : slope x - slope b₂ ≤ 0 := sub_nonpos.mpr (hb₂_max x hx)
    have h3 : inner ℝ u (b₂ - q) * inner ℝ u (x - q) * (slope x - slope b₂) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_pos (hu_sep b₂ hb₂C) (hu_sep x hx)).le h2
    nlinarith
  have hne : lineThrough q b₁ ≠ lineThrough q b₂ := by
    intro heq
    -- Then `slope b₁ = slope b₂`, so every `x ∈ C` lies on `lineThrough q b₁`,
    -- contradicting `|C| ≥ 3`.
    have hsb : slope b₂ = slope b₁ := by
      have hor0 : orient q b₁ b₂ = 0 :=
        (mem_lineThrough_iff_orient_eq_zero hqb₁).mp
          (heq ▸ (mem_lineThrough_iff_orient_eq_zero hqb₂).mpr (orient_self_right _ _))
      have h1 := hor_slope b₁ hb₁C b₂ hb₂C
      rw [hor0, mul_zero] at h1
      have hpos := mul_pos (hu_sep b₁ hb₁C) (hu_sep b₂ hb₂C)
      linarith [(mul_eq_zero.mp h1.symm).resolve_left hpos.ne']
    have hall_on : ∀ x ∈ C, x ∈ lineThrough q b₁ := fun x hx ↦ by
      have hsx : slope x = slope b₁ := le_antisymm (hsb ▸ hb₂_max x hx) (hb₁_min x hx)
      have h1 := hor_slope b₁ hb₁C x hx
      rw [hsx, sub_self, mul_zero] at h1
      exact (mem_lineThrough_iff_orient_eq_zero hqb₁).mpr
        ((mul_eq_zero.mp h1).resolve_left hu_sq.ne')
    obtain ⟨g, hg_int⟩ := nonempty_interior_convexHull_of_card_ge_three hgen hcard
    obtain ⟨v, hv_ne, c₀, hnorm⟩ := (isLine_lineThrough hqb₁).exists_normal
    have hall_eq : ∀ x ∈ convexHull ℝ (C : Set Point), inner ℝ v x = c₀ := by
      let L : Set Point := {x | inner ℝ v x = c₀}
      have hconvL : Convex ℝ L := by
        intro x hx y hy c₁ c₂ _ _ hsum
        change inner ℝ v x = c₀ at hx; change inner ℝ v y = c₀ at hy
        change inner ℝ v (c₁ • x + c₂ • y) = c₀
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hx, hy]
        linear_combination c₀ * hsum
      exact convexHull_min (fun x hx ↦ (hnorm x).mp (hall_on x (Finset.mem_coe.mp hx))) hconvL
    exact notMem_interior_convexHull_of_forall_inner_ge hv_ne
      (fun x hx ↦ by
        have := hall_eq x (subset_convexHull ℝ _ hx)
        have := hall_eq g (interior_subset hg_int); linarith) hg_int
  exact ⟨b₁, hb₁C, b₂, hb₂C, hs₁, hs₂, hne⟩

end Papers.arxiv_2307_00853
