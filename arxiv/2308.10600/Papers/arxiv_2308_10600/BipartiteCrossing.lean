module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Robert Ganian, Sebastian
   Röder, Florian Schager, "Fixed-Parameter Algorithms for Computing RAC Drawings of Graphs",
   arXiv:2308.10600, https://arxiv.org/abs/2308.10600. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2308_10600.StraightLineNonplanar

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Thales Semicircle Lemma and Bipartite Crossing Obstructions

Establishes core zero-topology algebraic obstructions for straight-line RAC drawings of general
graphs and complete bipartite graphs:

## Main results

* `StraightLineDrawing.IsRAC.not_cross_two_incident`: two distinct edges incident to a common
  vertex cannot both properly cross the same edge.
* `thales_semicircle_no_two_crossings`: given two distinct vertices `u ≠ v` in any straight-line
  RAC drawing, no two edge crossings `(u, x₁) ⊥ (v, y₁)` and `(u, x₂) ⊥ (v, y₂)` with `x₁ ≠ x₂`
  and `y₁ ≠ y₂` can occur on the same strict side of line `u v`. (Drives `K_{3,5}`, `K_{4,4}`,
  and Lemma 5 of `arXiv:2308.10600`.)
* `bipartite_edge_crossings_le_one`: in a straight-line RAC drawing of `completeBipartiteGraph A B`,
  every edge participates in at most one proper crossing.
* `bipartite_paired_uncrossed`: if `a₁ b₁` and `a₂ b₂` cross in a straight-line RAC drawing of
  `completeBipartiteGraph A B`, the companion edge `a₁ b₂` is uncrossed.
-/

public section

namespace Papers.arxiv_2308_10600

open SimpleGraph

/-! ### 0. Shared Algebraic Helpers (`quadArea2`, Plücker Identity, Segment Symmetry) -/

/-- `dot2 z z` equals `Complex.normSq z`. -/
theorem dot2_self_eq_normSq (z : ℂ) : dot2 z z = Complex.normSq z := by
  rw [dot2_eq, Complex.normSq_apply]

/-- Real part of `segPt p q t`. -/
theorem segPt_re (p q : ℂ) (t : ℝ) : (segPt p q t).re = p.re + t * (q.re - p.re) := by
  rw [segPt_eq]; simp [Complex.real_smul]

/-- Imaginary part of `segPt p q t`. -/
theorem segPt_im (p q : ℂ) (t : ℝ) : (segPt p q t).im = p.im + t * (q.im - p.im) := by
  rw [segPt_eq]; simp [Complex.real_smul]

/-- Twice the signed area of the quadrilateral `(v₀, v₁, v₂, v₃)`. -/
def quadArea2 (v₀ v₁ v₂ v₃ : ℂ) : ℝ :=
  cross2 v₀ v₁ + cross2 v₁ v₂ + cross2 v₂ v₃ + cross2 v₃ v₀

/-- Expanding `quadArea2` about any reference point `x`. -/
theorem quadArea2_eq_sum_cross2 (x v₀ v₁ v₂ v₃ : ℂ) :
    quadArea2 v₀ v₁ v₂ v₃ =
      cross2 (v₀ - x) (v₁ - x) + cross2 (v₁ - x) (v₂ - x) +
      cross2 (v₂ - x) (v₃ - x) + cross2 (v₃ - x) (v₀ - x) := by
  unfold quadArea2
  rw [cross2_eq, cross2_eq, cross2_eq, cross2_eq, cross2_eq, cross2_eq, cross2_eq, cross2_eq]
  simp only [Complex.sub_re, Complex.sub_im]
  ring

/-- `quadArea2` is invariant under cyclic shift. -/
theorem quadArea2_cyclic (v₀ v₁ v₂ v₃ : ℂ) :
    quadArea2 v₁ v₂ v₃ v₀ = quadArea2 v₀ v₁ v₂ v₃ := by
  unfold quadArea2; ring

/-- Reversing orientation negates `quadArea2`. -/
theorem quadArea2_rev (v₀ v₁ v₂ v₃ : ℂ) :
    quadArea2 v₀ v₃ v₂ v₁ = -quadArea2 v₀ v₁ v₂ v₃ := by
  unfold quadArea2
  rw [cross2_antisymm v₀ v₃, cross2_antisymm v₃ v₂, cross2_antisymm v₂ v₁, cross2_antisymm v₁ v₀]
  ring

/-- Orientation-preserving planar similarities scale `quadArea2` by `Complex.normSq φ.scale`. -/
theorem PlanarSim.quadArea2_mul (φ : PlanarSim) (v₀ v₁ v₂ v₃ : ℂ) :
    quadArea2 (φ.apply v₀) (φ.apply v₁) (φ.apply v₂) (φ.apply v₃) =
      Complex.normSq φ.scale * quadArea2 v₀ v₁ v₂ v₃ := by
  rw [quadArea2_eq_sum_cross2 (φ.apply 0), quadArea2_eq_sum_cross2 0]
  simp only [PlanarSim.apply_sub, PlanarSim.cross2_mul, dot2_self_eq_normSq]
  ring

/-- The 2D Plücker / Grassmann identity for `cross2`. -/
theorem plucker_cross2 (u₀ u₁ u₂ u₃ : ℂ) :
    cross2 u₀ u₂ * cross2 u₁ u₃ =
      cross2 u₀ u₁ * cross2 u₂ u₃ + cross2 u₀ u₃ * cross2 u₁ u₂ := by
  rw [cross2_eq, cross2_eq, cross2_eq, cross2_eq, cross2_eq, cross2_eq]
  ring

/-- Flipping the first segment preserves `SegProperCrosses`. -/
theorem segProperCrosses_flip_left {a b c d : ℂ} (h : SegProperCrosses a b c d) :
    SegProperCrosses b a c d := by
  obtain ⟨s, hs, t, ht, heq⟩ := (segProperCrosses_iff _ _ _ _).mp h
  exact (segProperCrosses_iff _ _ _ _).mpr
    ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, t, ht, by rw [segPt_one_sub]; exact heq⟩

/-- Flipping the second segment preserves `SegProperCrosses`. -/
theorem segProperCrosses_flip_right {a b c d : ℂ} (h : SegProperCrosses a b c d) :
    SegProperCrosses a b d c := by
  obtain ⟨s, hs, t, ht, heq⟩ := (segProperCrosses_iff _ _ _ _).mp h
  exact (segProperCrosses_iff _ _ _ _).mpr
    ⟨s, hs, 1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by rw [segPt_one_sub]; exact heq⟩

/-- Swapping the two segments preserves `SegProperCrosses`. -/
theorem segProperCrosses_comm {a b c d : ℂ} (h : SegProperCrosses a b c d) :
    SegProperCrosses c d a b := by
  obtain ⟨s, hs, t, ht, heq⟩ := (segProperCrosses_iff _ _ _ _).mp h
  exact (segProperCrosses_iff _ _ _ _).mpr ⟨t, ht, s, hs, heq.symm⟩

/-- Complex conjugation preserves and reflects `SegProperCrosses`. -/
theorem segProperCrosses_conj_iff {a b c d : ℂ} :
    SegProperCrosses (starRingEnd ℂ a) (starRingEnd ℂ b) (starRingEnd ℂ c) (starRingEnd ℂ d) ↔
      SegProperCrosses a b c d := by
  rw [segProperCrosses_iff, segProperCrosses_iff]
  constructor <;> rintro ⟨s, hs, t, ht, heq⟩
  · exact ⟨s, hs, t, ht, (starRingEnd ℂ).injective (by rw [conj_segPt, conj_segPt]; exact heq)⟩
  · exact ⟨s, hs, t, ht, by rw [← conj_segPt, ← conj_segPt, heq]⟩

/-- In a straight-line RAC drawing, two distinct edges incident to a common vertex `u` cannot both
properly cross the same edge `a b`. -/
theorem StraightLineDrawing.IsRAC.not_cross_two_incident {V : Type*} {G : SimpleGraph V}
    {D : StraightLineDrawing G} (hD : D.IsRAC) {a b u x y : V}
    (hab : G.Adj a b) (hux : G.Adj u x) (huy : G.Adj u y) (hxy : x ≠ y)
    (h1 : s(a, b) ≠ s(u, x)) (h2 : s(a, b) ≠ s(u, y))
    (hc1 : SegProperCrosses (D.vertex a) (D.vertex b) (D.vertex u) (D.vertex x))
    (hc2 : SegProperCrosses (D.vertex a) (D.vertex b) (D.vertex u) (D.vertex y)) : False := by
  have horth1 := (orthogonal_iff _ _).mp ((D.isRAC_iff.mp hD) hab hux h1 hc1)
  have horth2 := (orthogonal_iff _ _).mp ((D.isRAC_iff.mp hD) hab huy h2 hc2)
  have hba : D.vertex b - D.vertex a ≠ 0 :=
    sub_ne_zero.mpr (fun h => hab.ne (D.vertex_injective h).symm)
  have hcol : cross2 (D.vertex x - D.vertex u) (D.vertex y - D.vertex u) = 0 := by
    have hns : 0 < dot2 (D.vertex b - D.vertex a) (D.vertex b - D.vertex a) := dot2_self_pos hba
    have hid : dot2 (D.vertex b - D.vertex a) (D.vertex b - D.vertex a) *
        cross2 (D.vertex x - D.vertex u) (D.vertex y - D.vertex u) =
      dot2 (D.vertex b - D.vertex a) (D.vertex x - D.vertex u) *
        cross2 (D.vertex b - D.vertex a) (D.vertex y - D.vertex u) -
      dot2 (D.vertex b - D.vertex a) (D.vertex y - D.vertex u) *
        cross2 (D.vertex b - D.vertex a) (D.vertex x - D.vertex u) := by
      rw [dot2_eq, dot2_eq, dot2_eq, cross2_eq, cross2_eq, cross2_eq]; ring
    rw [horth1, horth2, zero_mul, zero_mul, sub_self] at hid
    exact (mul_eq_zero.mp hid).resolve_left hns.ne'
  have hxu : D.vertex x - D.vertex u ≠ 0 :=
    sub_ne_zero.mpr (fun h => hux.ne (D.vertex_injective h).symm)
  obtain ⟨r, hr⟩ := exists_smul_eq_of_cross2_eq_zero hxu hcol
  obtain ⟨s₁, hs₁, t₁, ht₁, heq₁⟩ := (segProperCrosses_iff _ _ _ _).mp hc1
  obtain ⟨s₂, hs₂, t₂, ht₂, heq₂⟩ := (segProperCrosses_iff _ _ _ _).mp hc2
  have hteq : t₁ = r * t₂ := by
    have hdiff : segPt (D.vertex a) (D.vertex b) s₁ - segPt (D.vertex a) (D.vertex b) s₂ =
        (s₁ - s₂) • (D.vertex b - D.vertex a) := by
      rw [segPt_eq, segPt_eq, Complex.real_smul, Complex.real_smul, Complex.real_smul]
      push_cast; ring
    have hdiff2 : segPt (D.vertex u) (D.vertex x) t₁ - segPt (D.vertex u) (D.vertex y) t₂ =
        (t₁ - r * t₂) • (D.vertex x - D.vertex u) := by
      rw [segPt_eq, segPt_eq, hr, smul_smul, Complex.real_smul, Complex.real_smul,
        Complex.real_smul]
      push_cast; ring
    have heq' : (s₁ - s₂) • (D.vertex b - D.vertex a) =
        (t₁ - r * t₂) • (D.vertex x - D.vertex u) := by
      rw [← hdiff, heq₁, heq₂, hdiff2]
    have hd := congrArg (fun z => dot2 z (D.vertex x - D.vertex u)) heq'
    rw [dot2_smul_left, horth1, mul_zero, dot2_smul_left] at hd
    have hpos : 0 < dot2 (D.vertex x - D.vertex u) (D.vertex x - D.vertex u) := dot2_self_pos hxu
    have := (mul_eq_zero.mp hd.symm).resolve_right hpos.ne'
    linarith
  have hrpos : 0 < r := by nlinarith [ht₁.1, ht₂.1]
  rcases lt_trichotomy r 1 with hlt | rfl | hgt
  · apply D.vertex_notMem_openSeg hux y
    refine (onOpenSeg_iff _ _ _).mpr ⟨r, ⟨hrpos, hlt⟩, ?_⟩
    rw [segPt_eq, ← hr]; ring
  · rw [one_smul] at hr
    exact hxy (D.vertex_injective (by linear_combination -hr))
  · apply D.vertex_notMem_openSeg huy x
    refine (onOpenSeg_iff _ _ _).mpr ⟨r⁻¹, ⟨inv_pos.mpr hrpos, inv_lt_one_of_one_lt₀ hgt⟩, ?_⟩
    rw [segPt_eq, hr, smul_smul, inv_mul_cancel₀ hrpos.ne', one_smul]; ring

/-! ### 1. Thales Semicircle Lemma -/

private theorem thales_semicircle_hlt {V : Type*} {G : SimpleGraph V}
    {D' : StraightLineDrawing G} (hD' : D'.IsRAC) {u v a₁ b₁ a₂ : V}
    (huv : u ≠ v) (hu' : D'.vertex u = (-1 : ℂ)) (hv' : D'.vertex v = (1 : ℂ))
    (ha₁ : G.Adj u a₁) (hb₁ : G.Adj v b₁) (ha₂ : G.Adj u a₂)
    (ha12 : a₁ ≠ a₂) (h1 : s(u, a₁) ≠ s(v, b₁))
    {sa₁ tb₁ sa₂ : ℝ} (hsa₁ : sa₁ ∈ Set.Ioo (0 : ℝ) 1) (htb₁ : tb₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hsa₂ : sa₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hp_ : segPt (D'.vertex u) (D'.vertex a₁) sa₁ = segPt (D'.vertex v) (D'.vertex b₁) tb₁)
    (hpy_ : 0 < (segPt (D'.vertex u) (D'.vertex a₁) sa₁).im)
    (hqy_ : 0 < (segPt (D'.vertex u) (D'.vertex a₂) sa₂).im)
    (hpc : (segPt (D'.vertex u) (D'.vertex a₁) sa₁).re ^ 2 +
      (segPt (D'.vertex u) (D'.vertex a₁) sa₁).im ^ 2 = 1)
    (hqc : (segPt (D'.vertex u) (D'.vertex a₂) sa₂).re ^ 2 +
      (segPt (D'.vertex u) (D'.vertex a₂) sa₂).im ^ 2 = 1)
    (hlt : (segPt (D'.vertex u) (D'.vertex a₁) sa₁).re <
      (segPt (D'.vertex u) (D'.vertex a₂) sa₂).re) : False := by
  set P := segPt (D'.vertex u) (D'.vertex a₁) sa₁
  set Q := segPt (D'.vertex u) (D'.vertex a₂) sa₂
  have hP1 : P.re < 1 := by nlinarith
  have hPneg : -1 < P.re := by nlinarith
  have hQ1 : Q.re < 1 := by nlinarith
  have hQneg : -1 < Q.re := by nlinarith
  set det := (Q.re + 1) * P.im - Q.im * (P.re - 1)
  have hdet_gt_P : 2 * P.im < det := by
    have hdiff : det - 2 * P.im = (1 - P.re) * Q.im - (1 - Q.re) * P.im := by ring
    have h1' : P.im ^ 2 = 1 - P.re ^ 2 := by linarith
    have h2' : Q.im ^ 2 = 1 - Q.re ^ 2 := by linarith
    have hid : ((1 - P.re) * Q.im) ^ 2 - ((1 - Q.re) * P.im) ^ 2 =
        (1 - P.re) * (1 - Q.re) * (2 * (Q.re - P.re)) := by
      calc ((1 - P.re) * Q.im) ^ 2 - ((1 - Q.re) * P.im) ^ 2
          = (1 - P.re) ^ 2 * Q.im ^ 2 - (1 - Q.re) ^ 2 * P.im ^ 2 := by ring
        _ = (1 - P.re) ^ 2 * (1 - Q.re ^ 2) - (1 - Q.re) ^ 2 * (1 - P.re ^ 2) := by rw [h1', h2']
        _ = (1 - P.re) * (1 - Q.re) * (2 * (Q.re - P.re)) := by ring
    have hpos : 0 < (1 - P.re) * (1 - Q.re) * (2 * (Q.re - P.re)) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    have hpos1 : 0 < (1 - P.re) * Q.im := mul_pos (by linarith) hqy_
    have hpos2 : 0 < (1 - Q.re) * P.im := mul_pos (by linarith) hpy_
    nlinarith
  have hdet_gt_Q : 2 * Q.im < det := by
    have hdiff : det - 2 * Q.im = (1 + Q.re) * P.im - (1 + P.re) * Q.im := by ring
    have h1' : P.im ^ 2 = 1 - P.re ^ 2 := by linarith
    have h2' : Q.im ^ 2 = 1 - Q.re ^ 2 := by linarith
    have hid : ((1 + Q.re) * P.im) ^ 2 - ((1 + P.re) * Q.im) ^ 2 =
        (1 + P.re) * (1 + Q.re) * (2 * (Q.re - P.re)) := by
      calc ((1 + Q.re) * P.im) ^ 2 - ((1 + P.re) * Q.im) ^ 2
          = (1 + Q.re) ^ 2 * P.im ^ 2 - (1 + P.re) ^ 2 * Q.im ^ 2 := by ring
        _ = (1 + Q.re) ^ 2 * (1 - P.re ^ 2) - (1 + P.re) ^ 2 * (1 - Q.re ^ 2) := by rw [h1', h2']
        _ = (1 + P.re) * (1 + Q.re) * (2 * (Q.re - P.re)) := by ring
    have hpos : 0 < (1 + P.re) * (1 + Q.re) * (2 * (Q.re - P.re)) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    have hpos1 : 0 < (1 + Q.re) * P.im := mul_pos (by linarith) hpy_
    have hpos2 : 0 < (1 + P.re) * Q.im := mul_pos (by linarith) hqy_
    nlinarith
  have hdet_pos : 0 < det := by linarith
  set α := 2 * P.im / det
  set β := 2 * Q.im / det
  have hα : α ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by linarith) hdet_pos, (div_lt_one hdet_pos).mpr hdet_gt_P⟩
  have hβ : β ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by linarith) hdet_pos, (div_lt_one hdet_pos).mpr hdet_gt_Q⟩
  have hPQ_eq : segPt (D'.vertex u) Q α = segPt (D'.vertex v) P β := by
    rw [segPt_eq, segPt_eq, hu', hv']
    apply Complex.ext
    · simp only [Complex.add_re, Complex.neg_re, Complex.one_re, Complex.real_smul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
        zero_mul, sub_zero, α, β]
      field_simp [hdet_pos.ne']
      simp only [det]; ring
    · simp only [Complex.add_im, Complex.neg_im, Complex.one_im, Complex.real_smul,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im,
        neg_zero, zero_add, zero_mul, sub_zero, add_zero, α, β]
      field_simp [hdet_pos.ne']
  have hcross_new : SegProperCrosses (D'.vertex v) (D'.vertex b₁) (D'.vertex u) (D'.vertex a₂) := by
    refine (segProperCrosses_iff _ _ _ _).mpr
      ⟨β * tb₁, ⟨mul_pos hβ.1 htb₁.1, by nlinarith [hβ.1, hβ.2, htb₁.1, htb₁.2]⟩,
       α * sa₂, ⟨mul_pos hα.1 hsa₂.1, by nlinarith [hα.1, hα.2, hsa₂.1, hsa₂.2]⟩, ?_⟩
    have h1' : segPt (D'.vertex v) (D'.vertex b₁) (β * tb₁) = segPt (D'.vertex v) P β := by
      simp only [P, hp_, segPt_eq, Complex.real_smul]; push_cast; ring
    have h2' : segPt (D'.vertex u) (D'.vertex a₂) (α * sa₂) = segPt (D'.vertex u) Q α := by
      simp only [Q, segPt_eq, Complex.real_smul]; push_cast; ring
    rw [h1', h2', hPQ_eq]
  have hne_new : s(v, b₁) ≠ s(u, a₂) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨hvu, _⟩ | ⟨hva, _⟩
    · exact huv hvu.symm
    · have hQ0 : Q.im = 0 := by
        simp only [Q, segPt_eq, ← hva, hu', hv', Complex.add_im, Complex.neg_im, Complex.one_im,
          Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.sub_im, neg_zero, zero_mul, sub_zero, add_zero, mul_zero]
      linarith
  exact hD'.not_cross_two_incident hb₁ ha₁ ha₂ ha12 h1.symm hne_new
    ((segProperCrosses_iff _ _ _ _).mpr ⟨tb₁, htb₁, sa₁, hsa₁, hp_.symm⟩) hcross_new

/-- **Thales Semicircle Lemma**: In any straight-line RAC drawing `D`, let `u ≠ v` be two vertices.
No two edge crossings `(u, x₁) ⊥ (v, y₁)` at `p` and `(u, x₂) ⊥ (v, y₂)` at `q` with `x₁ ≠ x₂` and
`y₁ ≠ y₂` can lie on the same strict side of the line `u → v` (i.e., `cross2 (v - u) (p - u)` and
`cross2 (v - u) (q - u)` cannot have the same nonzero sign). -/
theorem thales_semicircle_no_two_crossings {V : Type*} {G : SimpleGraph V}
    {D : StraightLineDrawing G} (hD : D.IsRAC) {u v x₁ y₁ x₂ y₂ : V} (huv : u ≠ v)
    (hux₁ : G.Adj u x₁) (hvy₁ : G.Adj v y₁) (hux₂ : G.Adj u x₂) (hvy₂ : G.Adj v y₂)
    (hx12 : x₁ ≠ x₂) (_hy12 : y₁ ≠ y₂)
    (hne1 : s(u, x₁) ≠ s(v, y₁)) (hne2 : s(u, x₂) ≠ s(v, y₂))
    {s₁ t₁ s₂ t₂ : ℝ} (hs₁ : s₁ ∈ Set.Ioo (0 : ℝ) 1) (ht₁ : t₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hs₂ : s₂ ∈ Set.Ioo (0 : ℝ) 1) (ht₂ : t₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : segPt (D.vertex u) (D.vertex x₁) s₁ = segPt (D.vertex v) (D.vertex y₁) t₁)
    (hq : segPt (D.vertex u) (D.vertex x₂) s₂ = segPt (D.vertex v) (D.vertex y₂) t₂)
    (hsame : 0 < cross2 (D.vertex v - D.vertex u) (segPt (D.vertex u) (D.vertex x₁) s₁ -
      D.vertex u) *
      cross2 (D.vertex v - D.vertex u) (segPt (D.vertex u) (D.vertex x₂) s₂ - D.vertex u)) :
    False := by
  have huv_pt : D.vertex u ≠ D.vertex v := fun h => huv (D.vertex_injective h)
  let φ := PlanarSim.normalizeNegOneOne huv_pt
  let D₁ := D.mapSim φ
  have hD₁ : D₁.IsRAC := hD.mapSim φ
  have hu₁ : D₁.vertex u = (-1 : ℂ) := by
    rw [D.mapSim_vertex]; exact PlanarSim.normalizeNegOneOne_left huv_pt
  have hv₁ : D₁.vertex v = (1 : ℂ) := by
    rw [D.mapSim_vertex]; exact PlanarSim.normalizeNegOneOne_right huv_pt
  have hp₁ : segPt (D₁.vertex u) (D₁.vertex x₁) s₁ = segPt (D₁.vertex v) (D₁.vertex y₁) t₁ := by
    simp only [D₁, StraightLineDrawing.mapSim_vertex]
    rw [← φ.apply_segPt, ← φ.apply_segPt, hp]
  have hq₁ : segPt (D₁.vertex u) (D₁.vertex x₂) s₂ = segPt (D₁.vertex v) (D₁.vertex y₂) t₂ := by
    simp only [D₁, StraightLineDrawing.mapSim_vertex]
    rw [← φ.apply_segPt, ← φ.apply_segPt, hq]
  have hsame₁ : 0 < (segPt (D₁.vertex u) (D₁.vertex x₁) s₁).im *
      (segPt (D₁.vertex u) (D₁.vertex x₂) s₂).im := by
    have hns : 0 < dot2 φ.scale φ.scale := dot2_self_pos φ.scale_ne_zero
    have hc1 : cross2 (D₁.vertex v - D₁.vertex u)
        (segPt (D₁.vertex u) (D₁.vertex x₁) s₁ - D₁.vertex u) =
        2 * (segPt (D₁.vertex u) (D₁.vertex x₁) s₁).im := by
      rw [hu₁, hv₁, cross2_eq]; simp; norm_num
    have hc2 : cross2 (D₁.vertex v - D₁.vertex u)
        (segPt (D₁.vertex u) (D₁.vertex x₂) s₂ - D₁.vertex u) =
        2 * (segPt (D₁.vertex u) (D₁.vertex x₂) s₂).im := by
      rw [hu₁, hv₁, cross2_eq]; simp; norm_num
    have hmul : cross2 (D₁.vertex v - D₁.vertex u)
          (segPt (D₁.vertex u) (D₁.vertex x₁) s₁ - D₁.vertex u) *
        cross2 (D₁.vertex v - D₁.vertex u)
          (segPt (D₁.vertex u) (D₁.vertex x₂) s₂ - D₁.vertex u) =
        (dot2 φ.scale φ.scale) ^ 2 *
          (cross2 (D.vertex v - D.vertex u) (segPt (D.vertex u) (D.vertex x₁) s₁ - D.vertex u) *
           cross2 (D.vertex v - D.vertex u) (segPt (D.vertex u) (D.vertex x₂) s₂ -
             D.vertex u)) := by
      simp only [D₁, StraightLineDrawing.mapSim_vertex]
      rw [← φ.apply_segPt, ← φ.apply_segPt, φ.apply_sub, φ.apply_sub, φ.apply_sub,
        PlanarSim.cross2_mul, PlanarSim.cross2_mul]
      ring
    rw [hc1, hc2] at hmul
    nlinarith [sq_pos_of_pos hns]
  have hupper : ∀ (D' : StraightLineDrawing G), D'.IsRAC →
      D'.vertex u = (-1 : ℂ) → D'.vertex v = (1 : ℂ) →
      segPt (D'.vertex u) (D'.vertex x₁) s₁ = segPt (D'.vertex v) (D'.vertex y₁) t₁ →
      segPt (D'.vertex u) (D'.vertex x₂) s₂ = segPt (D'.vertex v) (D'.vertex y₂) t₂ →
      0 < (segPt (D'.vertex u) (D'.vertex x₁) s₁).im →
      0 < (segPt (D'.vertex u) (D'.vertex x₂) s₂).im → False := by
    intro D' hD' hu' hv' hp' hq' hpy hqy
    set p := segPt (D'.vertex u) (D'.vertex x₁) s₁
    set q := segPt (D'.vertex u) (D'.vertex x₂) s₂
    have hcr1 : SegProperCrosses (D'.vertex u) (D'.vertex x₁) (D'.vertex v) (D'.vertex y₁) :=
      (segProperCrosses_iff _ _ _ _).mpr ⟨s₁, hs₁, t₁, ht₁, hp'⟩
    have hcr2 : SegProperCrosses (D'.vertex u) (D'.vertex x₂) (D'.vertex v) (D'.vertex y₂) :=
      (segProperCrosses_iff _ _ _ _).mpr ⟨s₂, hs₂, t₂, ht₂, hq'⟩
    have horth1 := (orthogonal_iff _ _).mp ((D'.isRAC_iff.mp hD') hux₁ hvy₁ hne1 hcr1)
    have horth2 := (orthogonal_iff _ _).mp ((D'.isRAC_iff.mp hD') hux₂ hvy₂ hne2 hcr2)
    have hp_circ : p.re ^ 2 + p.im ^ 2 = 1 := by
      have hpu : p - (-1 : ℂ) = s₁ • (D'.vertex x₁ - D'.vertex u) := by
        simp only [p, segPt_eq, hu']; ring
      have hpv : p - (1 : ℂ) = t₁ • (D'.vertex y₁ - D'.vertex v) := by
        simp only [p, hp', segPt_eq, hv']; ring
      have hd : dot2 (p - (-1 : ℂ)) (p - (1 : ℂ)) = 0 := by
        rw [hpu, hpv, dot2_smul_left, dot2_smul_right, horth1, mul_zero, mul_zero]
      rw [dot2_eq] at hd; simp at hd; linarith
    have hq_circ : q.re ^ 2 + q.im ^ 2 = 1 := by
      have hqu : q - (-1 : ℂ) = s₂ • (D'.vertex x₂ - D'.vertex u) := by
        simp only [q, segPt_eq, hu']; ring
      have hqv : q - (1 : ℂ) = t₂ • (D'.vertex y₂ - D'.vertex v) := by
        simp only [q, hq', segPt_eq, hv']; ring
      have hd : dot2 (q - (-1 : ℂ)) (q - (1 : ℂ)) = 0 := by
        rw [hqu, hqv, dot2_smul_left, dot2_smul_right, horth2, mul_zero, mul_zero]
      rw [dot2_eq] at hd; simp at hd; linarith
    rcases lt_trichotomy p.re q.re with hlt | heq | hgt
    · exact thales_semicircle_hlt hD' huv hu' hv' hux₁ hvy₁ hux₂ hx12 hne1 hs₁ ht₁ hs₂
        hp' hpy hqy hp_circ hq_circ hlt
    · have hpq_im : p.im = q.im := by
        have hsq : (p.im - q.im) * (p.im + q.im) = 0 := by
          have : p.im ^ 2 = q.im ^ 2 := by rw [heq] at hp_circ; linarith
          nlinarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_right (by linarith))
      have hpq : p = q := Complex.ext heq hpq_im
      have hne_new : s(v, y₁) ≠ s(u, x₂) := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨hvu, _⟩ | ⟨hvx, _⟩
        · exact huv hvu.symm
        · have : q.im = 0 := by
            simp only [q, segPt_eq, ← hvx, hu', hv', Complex.add_im, Complex.neg_im, Complex.one_im,
              Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.sub_im, neg_zero, zero_mul, sub_zero, add_zero, mul_zero]
          linarith
      exact hD'.not_cross_two_incident hvy₁ hux₁ hux₂ hx12 hne1.symm hne_new
        ((segProperCrosses_iff _ _ _ _).mpr ⟨t₁, ht₁, s₁, hs₁, hp'.symm⟩)
        ((segProperCrosses_iff _ _ _ _).mpr ⟨t₁, ht₁, s₂, hs₂, hp'.symm.trans hpq⟩)
    · exact thales_semicircle_hlt hD' huv hu' hv' hux₂ hvy₂ hux₁ hx12.symm hne2 hs₂ ht₂ hs₁
        hq' hqy hpy hq_circ hp_circ hgt
  rcases mul_pos_iff.mp hsame₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hupper D₁ hD₁ hu₁ hv₁ hp₁ hq₁ h1 h2
  · refine hupper D₁.conj hD₁.conj
      (by rw [D₁.conj_vertex, hu₁]; simp) (by rw [D₁.conj_vertex, hv₁]; simp)
      (by simp only [StraightLineDrawing.conj_vertex]
          rw [← conj_segPt, ← conj_segPt, hp₁])
      (by simp only [StraightLineDrawing.conj_vertex]
          rw [← conj_segPt, ← conj_segPt, hq₁]) ?_ ?_
    · simp only [StraightLineDrawing.conj_vertex]; rw [← conj_segPt]; simp; linarith
    · simp only [StraightLineDrawing.conj_vertex]; rw [← conj_segPt]; simp; linarith

/-! ### 2. Bipartite Single-Crossing and Companion-Edge Obstructions -/

/-- Two crossing edges of `completeBipartiteGraph A B` have disjoint endpoints. -/
theorem bipartite_cross_disjoint {A B : Type*}
    {D : StraightLineDrawing (completeBipartiteGraph A B)} (hD : D.IsRAC)
    {a₁ a₂ : A} {b₁ b₂ : B}
    (hne : s((Sum.inl a₁ : A ⊕ B), Sum.inr b₁) ≠ s(Sum.inl a₂, Sum.inr b₂))
    (hcr : SegProperCrosses (D.vertex (Sum.inl a₁)) (D.vertex (Sum.inr b₁))
      (D.vertex (Sum.inl a₂)) (D.vertex (Sum.inr b₂))) :
    a₁ ≠ a₂ ∧ b₁ ≠ b₂ := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact hD.not_cross_of_shared_vertex (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
      (fun h => hne (by rw [h])) hcr
  · rintro rfl
    exact hD.not_cross_of_shared_vertex (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
      (fun h => hne (by rw [h])) (segProperCrosses_flip_right (segProperCrosses_flip_left hcr))

private theorem bipartite_edge_cross_opp_top {A B : Type*}
    {D' : StraightLineDrawing (completeBipartiteGraph A B)} (hD' : D'.IsRAC)
    {a u₁ u₂ : A} {b v₁ v₂ : B} {x y : ℝ}
    (ha0 : D'.vertex (Sum.inl a) = 0) (hb1 : D'.vertex (Sum.inr b) = 1)
    (hu1a : u₁ ≠ a) (hv2b : v₂ ≠ b)
    (hx0 : 0 < x) (hxy : x < y) (hy1 : y < 1)
    (hu1r : (D'.vertex (Sum.inl u₁)).re = x) (hv1r : (D'.vertex (Sum.inr v₁)).re = x)
    (hu2r : (D'.vertex (Sum.inl u₂)).re = y) (hv2r : (D'.vertex (Sum.inr v₂)).re = y)
    (hu1i : (D'.vertex (Sum.inl u₁)).im < 0) (hv1i : 0 < (D'.vertex (Sum.inr v₁)).im)
    (hu2i : 0 < (D'.vertex (Sum.inl u₂)).im) (hv2i : (D'.vertex (Sum.inr v₂)).im < 0) : False := by
  have hD'_iff := D'.isRAC_iff.mp hD'
  have h1_lt : y * (-(D'.vertex (Sum.inl u₁)).im) < x * (-(D'.vertex (Sum.inr v₂)).im) := by
    by_contra hge; push Not at hge
    rcases lt_or_eq_of_le hge with hgt | heq
    · have hcross : SegProperCrosses (D'.vertex (Sum.inl a)) (D'.vertex (Sum.inr v₂))
          (D'.vertex (Sum.inl u₁)) (D'.vertex (Sum.inr v₁)) := by
        set s := x / y
        have hs : s ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨div_pos hx0 (by linarith), (div_lt_one (by linarith)).mpr hxy⟩
        set t := (s * (D'.vertex (Sum.inr v₂)).im - (D'.vertex (Sum.inl u₁)).im) /
          ((D'.vertex (Sum.inr v₁)).im - (D'.vertex (Sum.inl u₁)).im)
        have hnum_pos : 0 < s * (D'.vertex (Sum.inr v₂)).im - (D'.vertex (Sum.inl u₁)).im := by
          have hypos : 0 < y := by linarith
          have : s * (D'.vertex (Sum.inr v₂)).im - (D'.vertex (Sum.inl u₁)).im =
              (y * (-(D'.vertex (Sum.inl u₁)).im) - x * (-(D'.vertex (Sum.inr v₂)).im)) / y := by
            simp only [s]; field_simp [hypos.ne']; ring
          rw [this]; exact div_pos (by linarith) hypos
        have ht : t ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨div_pos hnum_pos (by linarith),
           (div_lt_one (by linarith)).mpr (by nlinarith [hs.1])⟩
        refine (segProperCrosses_iff _ _ _ _).mpr ⟨s, hs, t, ht, ?_⟩
        rw [ha0, segPt_eq, segPt_eq]
        apply Complex.ext
        · simp only [zero_add, sub_zero, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re, Complex.sub_re,
            hu1r, hv1r, hv2r, sub_self, mul_zero, add_zero, s]
          field_simp [(by linarith : y ≠ 0)]
        · simp only [zero_add, sub_zero, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero, Complex.add_im, Complex.sub_im, t]
          have hne : (D'.vertex (Sum.inr v₁)).im - (D'.vertex (Sum.inl u₁)).im ≠ 0 := by linarith
          field_simp [hne]; ring
      have hne : s((Sum.inl a : A ⊕ B), Sum.inr v₂) ≠ s(Sum.inl u₁, Sum.inr v₁) := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
        · exact hu1a (Sum.inl.inj h').symm
        · cases h'
      have horth := (orthogonal_iff _ _).mp
        (hD'_iff (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hne hcross)
      rw [ha0, sub_zero, dot2_eq] at horth
      simp only [Complex.sub_re, Complex.sub_im, hu1r, hv1r, sub_self, mul_zero,
        zero_add] at horth
      nlinarith
    · apply D'.vertex_notMem_openSeg
        (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl a) (Sum.inr v₂))
        (Sum.inl u₁)
      refine (onOpenSeg_iff _ _ _).mpr ⟨x / y,
        ⟨div_pos hx0 (by linarith), (div_lt_one (by linarith)).mpr hxy⟩, ?_⟩
      rw [ha0, segPt_eq]; apply Complex.ext
      · simp only [zero_add, sub_zero, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, hu1r, hv2r]
        field_simp [(by linarith : y ≠ 0)]
      · simp only [zero_add, sub_zero, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
        field_simp [(by linarith : y ≠ 0)]; linarith
  have h2_lt : (1 - x) * (-(D'.vertex (Sum.inr v₂)).im) <
      (1 - y) * (-(D'.vertex (Sum.inl u₁)).im) := by
    by_contra hge; push Not at hge
    rcases lt_or_eq_of_le hge with hgt | heq
    · have hcross : SegProperCrosses (D'.vertex (Sum.inr b)) (D'.vertex (Sum.inl u₁))
          (D'.vertex (Sum.inr v₂)) (D'.vertex (Sum.inl u₂)) := by
        set s := (1 - y) / (1 - x)
        have hs : s ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
        set t := (s * (D'.vertex (Sum.inl u₁)).im - (D'.vertex (Sum.inr v₂)).im) /
          ((D'.vertex (Sum.inl u₂)).im - (D'.vertex (Sum.inr v₂)).im)
        have hnum_pos : 0 < s * (D'.vertex (Sum.inl u₁)).im - (D'.vertex (Sum.inr v₂)).im := by
          have h1x : 0 < 1 - x := by linarith
          have : s * (D'.vertex (Sum.inl u₁)).im - (D'.vertex (Sum.inr v₂)).im =
              ((1 - x) * (-(D'.vertex (Sum.inr v₂)).im) -
                (1 - y) * (-(D'.vertex (Sum.inl u₁)).im)) / (1 - x) := by
            simp only [s]; field_simp [h1x.ne']; ring
          rw [this]; exact div_pos (by linarith) h1x
        have ht : t ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨div_pos hnum_pos (by linarith),
           (div_lt_one (by linarith)).mpr (by nlinarith [hs.1])⟩
        refine (segProperCrosses_iff _ _ _ _).mpr ⟨s, hs, t, ht, ?_⟩
        rw [hb1, segPt_eq, segPt_eq]
        apply Complex.ext
        · simp only [Complex.add_re, Complex.one_re, Complex.real_smul, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, zero_mul, sub_zero,
            hu1r, hu2r, hv2r, sub_self, mul_zero, add_zero, s]
          field_simp [(by linarith : 1 - x ≠ 0)]; ring
        · simp only [Complex.add_im, Complex.one_im, zero_add, Complex.real_smul, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, sub_zero, zero_mul, add_zero, t]
          have hne : (D'.vertex (Sum.inl u₂)).im - (D'.vertex (Sum.inr v₂)).im ≠ 0 := by linarith
          field_simp [hne]; ring
      have hne : s((Sum.inr b : A ⊕ B), Sum.inl u₁) ≠ s(Sum.inr v₂, Sum.inl u₂) := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
        · exact hv2b (Sum.inr.inj h').symm
        · cases h'
      have horth := (orthogonal_iff _ _).mp
        (hD'_iff (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) hne hcross)
      rw [hb1, dot2_eq] at horth
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_im, sub_zero, hu2r, hv2r, sub_self,
        mul_zero, zero_add] at horth
      nlinarith
    · apply D'.vertex_notMem_openSeg
        (Or.inr ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inr b) (Sum.inl u₁))
        (Sum.inr v₂)
      refine (onOpenSeg_iff _ _ _).mpr ⟨(1 - y) / (1 - x),
        ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
      rw [hb1, segPt_eq]; apply Complex.ext
      · simp only [Complex.add_re, Complex.one_re, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, zero_mul, sub_zero, hu1r, hv2r]
        field_simp [(by linarith : 1 - x ≠ 0)]; ring
      · simp only [Complex.add_im, Complex.one_im, zero_add, Complex.real_smul, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, sub_zero, zero_mul, add_zero]
        field_simp [(by linarith : 1 - x ≠ 0)]; linarith
  have hprod := mul_lt_mul'' h1_lt h2_lt (mul_nonneg (by linarith) (by linarith))
    (mul_nonneg (by linarith) (by linarith))
  have hpos : 0 < (-(D'.vertex (Sum.inl u₁)).im) * (-(D'.vertex (Sum.inr v₂)).im) :=
    mul_pos (by linarith) (by linarith)
  nlinarith

/-- In a straight-line RAC drawing of `completeBipartiteGraph A B`, every edge has at most one
proper crossing. -/
theorem bipartite_edge_crossings_le_one {A B : Type*}
    {D : StraightLineDrawing (completeBipartiteGraph A B)} (hD : D.IsRAC)
    {a c e : A} {b d f : B}
    (h1 : s((Sum.inl a : A ⊕ B), Sum.inr b) ≠ s(Sum.inl c, Sum.inr d))
    (h2 : s((Sum.inl a : A ⊕ B), Sum.inr b) ≠ s(Sum.inl e, Sum.inr f))
    (h3 : s((Sum.inl c : A ⊕ B), Sum.inr d) ≠ s(Sum.inl e, Sum.inr f))
    (hc1 : SegProperCrosses (D.vertex (Sum.inl a)) (D.vertex (Sum.inr b))
      (D.vertex (Sum.inl c)) (D.vertex (Sum.inr d)))
    (hc2 : SegProperCrosses (D.vertex (Sum.inl a)) (D.vertex (Sum.inr b))
      (D.vertex (Sum.inl e)) (D.vertex (Sum.inr f))) : False := by
  have hdisj1 := bipartite_cross_disjoint hD h1 hc1
  have hdisj2 := bipartite_cross_disjoint hD h2 hc2
  have hce : c ≠ e := by
    rintro rfl
    have hdf : d ≠ f := fun h => h3 (by rw [h])
    exact hD.not_cross_two_incident (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
      (fun h => hdf (Sum.inr.inj h)) h1 h2 hc1 hc2
  have hdf : d ≠ f := by
    rintro rfl
    have h1' : s((Sum.inl a : A ⊕ B), Sum.inr b) ≠ s(Sum.inr d, Sum.inl c) := by
      rwa [Sym2.eq_swap (a := Sum.inr d) (b := Sum.inl c)]
    have h2' : s((Sum.inl a : A ⊕ B), Sum.inr b) ≠ s(Sum.inr d, Sum.inl e) := by
      rwa [Sym2.eq_swap (a := Sum.inr d) (b := Sum.inl e)]
    exact hD.not_cross_two_incident (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
      (fun h => hce (Sum.inl.inj h)) h1' h2'
      (segProperCrosses_flip_right hc1) (segProperCrosses_flip_right hc2)
  have hab_pt : D.vertex (Sum.inl a) ≠ D.vertex (Sum.inr b) :=
    fun h => by cases D.vertex_injective h
  let φ := PlanarSim.normalizeZeroOne hab_pt
  let D' := D.mapSim φ
  have hD' : D'.IsRAC := hD.mapSim φ
  have hD'_iff := D'.isRAC_iff.mp hD'
  have ha0 : D'.vertex (Sum.inl a) = 0 := by
    rw [D.mapSim_vertex]; exact PlanarSim.normalizeZeroOne_left hab_pt
  have hb1 : D'.vertex (Sum.inr b) = 1 := by
    rw [D.mapSim_vertex]; exact PlanarSim.normalizeZeroOne_right hab_pt
  have hc1' : SegProperCrosses (D'.vertex (Sum.inl a)) (D'.vertex (Sum.inr b))
      (D'.vertex (Sum.inl c)) (D'.vertex (Sum.inr d)) := by
    simp only [D', StraightLineDrawing.mapSim_vertex]; exact φ.segProperCrosses_iff.mpr hc1
  have hc2' : SegProperCrosses (D'.vertex (Sum.inl a)) (D'.vertex (Sum.inr b))
      (D'.vertex (Sum.inl e)) (D'.vertex (Sum.inr f)) := by
    simp only [D', StraightLineDrawing.mapSim_vertex]; exact φ.segProperCrosses_iff.mpr hc2
  have hver : ∀ {u : A} {v : B},
      s((Sum.inl a : A ⊕ B), Sum.inr b) ≠ s(Sum.inl u, Sum.inr v) →
      SegProperCrosses (D'.vertex (Sum.inl a)) (D'.vertex (Sum.inr b))
        (D'.vertex (Sum.inl u)) (D'.vertex (Sum.inr v)) →
      ∃ x ∈ Set.Ioo (0 : ℝ) 1,
        (D'.vertex (Sum.inl u)).re = x ∧ (D'.vertex (Sum.inr v)).re = x ∧
        ((0 < (D'.vertex (Sum.inl u)).im ∧ (D'.vertex (Sum.inr v)).im < 0) ∨
         ((D'.vertex (Sum.inl u)).im < 0 ∧ 0 < (D'.vertex (Sum.inr v)).im)) := by
    intro u v hne hcr
    have horth := (orthogonal_iff _ _).mp (hD'_iff (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hne hcr)
    rw [ha0, hb1, sub_zero, dot2_eq] at horth
    simp only [Complex.one_re, Complex.one_im, one_mul, zero_mul, add_zero, Complex.sub_re] at horth
    obtain ⟨s, hs, t, ht, heq⟩ := (segProperCrosses_iff _ _ _ _).mp hcr
    rw [ha0, hb1, segPt_eq, segPt_eq] at heq
    have hre := congrArg Complex.re heq
    have him := congrArg Complex.im heq
    simp only [Complex.add_re, zero_add, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_re, Complex.sub_im, sub_zero, mul_one, zero_mul, add_zero,
      Complex.add_im, Complex.mul_im] at hre him
    have hre_eq : (D'.vertex (Sum.inl u)).re = (D'.vertex (Sum.inr v)).re := by linarith
    have hx_eq : (D'.vertex (Sum.inl u)).re = s := by
      rw [hre_eq, sub_self, mul_zero, add_zero] at hre; exact hre_eq.trans hre.symm
    refine ⟨s, hs, hx_eq, by linarith, ?_⟩
    have hu_ne : (D'.vertex (Sum.inl u)).im ≠ 0 := by
      intro h0
      have hv0 : (D'.vertex (Sum.inr v)).im = 0 := by nlinarith [ht.1]
      have hsame : D'.vertex (Sum.inl u) = D'.vertex (Sum.inr v) :=
        Complex.ext hre_eq (h0.trans hv0.symm)
      cases D'.vertex_injective hsame
    rcases lt_or_gt_of_ne hu_ne with hneg | hpos
    · right; exact ⟨hneg, by nlinarith [ht.1, ht.2]⟩
    · left; exact ⟨hpos, by nlinarith [ht.1, ht.2]⟩
  obtain ⟨x₁, hx₁, hcre, hdre, hcim⟩ := hver h1 hc1'
  obtain ⟨x₂, hx₂, here, hfre, heim⟩ := hver h2 hc2'
  have hsame_top : ∀ {u₁ : A} {v₂ : B} {x y : ℝ},
      0 < x → x < y → y < 1 →
      (D'.vertex (Sum.inl u₁)).re = x → (D'.vertex (Sum.inr v₂)).re = y →
      ((D'.vertex (Sum.inl u₁)).im < 0 ∧ 0 < (D'.vertex (Sum.inr v₂)).im ∨
       0 < (D'.vertex (Sum.inl u₁)).im ∧ (D'.vertex (Sum.inr v₂)).im < 0) → False := by
    intro u₁ v₂ x y hx0 hxy hy1 hu1r hv2r hsgn
    have hcross : SegProperCrosses (D'.vertex (Sum.inl a)) (D'.vertex (Sum.inr b))
        (D'.vertex (Sum.inl u₁)) (D'.vertex (Sum.inr v₂)) := by
      set t := -(D'.vertex (Sum.inl u₁)).im /
        ((D'.vertex (Sum.inr v₂)).im - (D'.vertex (Sum.inl u₁)).im)
      have ht : t ∈ Set.Ioo (0 : ℝ) 1 := by
        rcases hsgn with ⟨hn, hp⟩ | ⟨hp, hn⟩
        · exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
        · exact ⟨div_pos_of_neg_of_neg (by linarith) (by linarith),
            (div_lt_one_of_neg (by linarith)).mpr (by linarith)⟩
      set s := x + t * (y - x)
      have hs : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
      refine (segProperCrosses_iff _ _ _ _).mpr ⟨s, hs, t, ht, ?_⟩
      rw [ha0, hb1]
      apply Complex.ext
      · rw [segPt_re, segPt_re]; simp [hu1r, hv2r, s]
      · rw [segPt_im, segPt_im]
        simp only [Complex.zero_im, Complex.one_im, sub_self, mul_zero, add_zero, t]
        have hne : (D'.vertex (Sum.inr v₂)).im - (D'.vertex (Sum.inl u₁)).im ≠ 0 := by
          rcases hsgn with ⟨hn, hp⟩ | ⟨hp, hn⟩ <;> linarith
        field_simp [hne]; ring
    have hne : s((Sum.inl a : A ⊕ B), Sum.inr b) ≠ s(Sum.inl u₁, Sum.inr v₂) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
      · have : (0 : ℝ) = x := by rw [← Complex.zero_re, ← ha0, h', hu1r]
        linarith
      · cases h'
    have horth := (orthogonal_iff _ _).mp
      (hD'_iff (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hne hcross)
    rw [ha0, hb1, sub_zero, dot2_eq] at horth
    simp only [Complex.one_re, Complex.one_im, one_mul, zero_mul, add_zero, Complex.sub_re,
      hu1r, hv2r] at horth
    linarith
  have ha0c : D'.conj.vertex (Sum.inl a) = 0 := by rw [D'.conj_vertex, ha0]; simp
  have hb1c : D'.conj.vertex (Sum.inr b) = 1 := by rw [D'.conj_vertex, hb1]; simp
  rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
  · rcases hcim with ⟨hc_p, hd_n⟩ | ⟨hc_n, hd_p⟩ <;> rcases heim with ⟨he_p, hf_n⟩ | ⟨he_n, hf_p⟩
    · exact hsame_top hx₁.1 hlt hx₂.2 hcre hfre (Or.inr ⟨hc_p, hf_n⟩)
    · exact bipartite_edge_cross_opp_top hD'.conj ha0c hb1c hdisj1.1.symm hdisj2.2.symm
        hx₁.1 hlt hx₂.2 (by simpa [StraightLineDrawing.conj_vertex] using hcre)
        (by simpa [StraightLineDrawing.conj_vertex] using hdre)
        (by simpa [StraightLineDrawing.conj_vertex] using here)
        (by simpa [StraightLineDrawing.conj_vertex] using hfre)
        (by simp [StraightLineDrawing.conj_vertex]; linarith)
        (by simp [StraightLineDrawing.conj_vertex]; linarith)
        (by simp [StraightLineDrawing.conj_vertex]; linarith)
        (by simp [StraightLineDrawing.conj_vertex]; linarith)
    · exact bipartite_edge_cross_opp_top hD' ha0 hb1 hdisj1.1.symm hdisj2.2.symm
        hx₁.1 hlt hx₂.2 hcre hdre here hfre hc_n hd_p he_p hf_n
    · exact hsame_top hx₁.1 hlt hx₂.2 hcre hfre (Or.inl ⟨hc_n, hf_p⟩)
  · have hcol : ∀ {u₁ v₁ u₂ v₂ : A ⊕ B}, (completeBipartiteGraph A B).Adj u₁ v₁ →
        (completeBipartiteGraph A B).Adj u₂ v₂ → u₁ ≠ u₂ →
        (D'.vertex u₁).re = x₁ → (D'.vertex v₁).re = x₁ →
        (D'.vertex u₂).re = x₁ → (D'.vertex v₂).re = x₁ →
        0 < (D'.vertex u₁).im → (D'.vertex v₁).im < 0 →
        0 < (D'.vertex u₂).im → (D'.vertex v₂).im < 0 → False := by
      intro u₁ v₁ u₂ v₂ huv₁ huv₂ h12 hu1r hv1r hu2r hv2r hu1i hv1i hu2i hv2i
      rcases lt_trichotomy (D'.vertex u₁).im (D'.vertex u₂).im with hlt | heq | hgt
      · apply D'.vertex_notMem_openSeg huv₂.symm u₁
        refine (onOpenSeg_iff _ _ _).mpr
          ⟨((D'.vertex u₁).im - (D'.vertex v₂).im) / ((D'.vertex u₂).im - (D'.vertex v₂).im),
           ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
        rw [segPt_eq]; apply Complex.ext
        · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.sub_re, zero_mul, hu1r, hu2r, hv2r, sub_self, mul_zero,
            add_zero]
        · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.sub_im, zero_mul, add_zero]
          field_simp [(by linarith : (D'.vertex u₂).im - (D'.vertex v₂).im ≠ 0)]; ring
      · exact h12 (D'.vertex_injective (Complex.ext (hu1r.trans hu2r.symm) heq))
      · apply D'.vertex_notMem_openSeg huv₁.symm u₂
        refine (onOpenSeg_iff _ _ _).mpr
          ⟨((D'.vertex u₂).im - (D'.vertex v₁).im) / ((D'.vertex u₁).im - (D'.vertex v₁).im),
           ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
        rw [segPt_eq]; apply Complex.ext
        · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.sub_re, zero_mul, hu1r, hu2r, hv1r, sub_self, mul_zero,
            add_zero]
        · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.sub_im, zero_mul, add_zero]
          field_simp [(by linarith : (D'.vertex u₁).im - (D'.vertex v₁).im ≠ 0)]; ring
    rcases hcim with ⟨hc_p, hd_n⟩ | ⟨hc_n, hd_p⟩ <;> rcases heim with ⟨he_p, hf_n⟩ | ⟨he_n, hf_p⟩
    · exact hcol (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (fun h => hce (Sum.inl.inj h))
        hcre hdre here hfre hc_p hd_n he_p hf_n
    · exact hcol (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (by simp)
        hcre hdre hfre here hc_p hd_n hf_p he_n
    · exact hcol (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (by simp)
        hdre hcre here hfre hd_p hc_n he_p hf_n
    · exact hcol (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (fun h => hdf (Sum.inr.inj h))
        hdre hcre hfre here hd_p hc_n hf_p he_n
  · rcases heim with ⟨he_p, hf_n⟩ | ⟨he_n, hf_p⟩ <;> rcases hcim with ⟨hc_p, hd_n⟩ | ⟨hc_n, hd_p⟩
    · exact hsame_top hx₂.1 hgt hx₁.2 here hdre (Or.inr ⟨he_p, hd_n⟩)
    · exact bipartite_edge_cross_opp_top hD'.conj ha0c hb1c hdisj2.1.symm hdisj1.2.symm
        hx₂.1 hgt hx₁.2 (by simpa [StraightLineDrawing.conj_vertex] using here)
        (by simpa [StraightLineDrawing.conj_vertex] using hfre)
        (by simpa [StraightLineDrawing.conj_vertex] using hcre)
        (by simpa [StraightLineDrawing.conj_vertex] using hdre)
        (by simp [StraightLineDrawing.conj_vertex]; linarith)
        (by simp [StraightLineDrawing.conj_vertex]; linarith)
        (by simp [StraightLineDrawing.conj_vertex]; linarith)
        (by simp [StraightLineDrawing.conj_vertex]; linarith)
    · exact bipartite_edge_cross_opp_top hD' ha0 hb1 hdisj2.1.symm hdisj1.2.symm
        hx₂.1 hgt hx₁.2 here hfre hcre hdre he_n hf_p hc_p hd_n
    · exact hsame_top hx₂.1 hgt hx₁.2 here hdre (Or.inl ⟨he_n, hd_p⟩)

private theorem bipartite_paired_not_in_tri {A B : Type*}
    {D' : StraightLineDrawing (completeBipartiteGraph A B)} (hD' : D'.IsRAC)
    {a₁ a₂ : A} {b₁ b₂ : B} {u v w z : ℝ}
    (ha12 : a₁ ≠ a₂) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hz : 0 < z)
    (ha₁' : D'.vertex (Sum.inl a₁) = (-u : ℝ)) (hb₁' : D'.vertex (Sum.inr b₁) = (v : ℝ))
    (ha₂' : D'.vertex (Sum.inl a₂) = Complex.I * (-w : ℝ))
    (hb₂' : D'.vertex (Sum.inr b₂) = Complex.I * (z : ℝ))
    (hcr1' : SegProperCrosses (D'.vertex (Sum.inl a₁)) (D'.vertex (Sum.inr b₁))
      (D'.vertex (Sum.inl a₂)) (D'.vertex (Sum.inr b₂)))
    (x : A ⊕ B) (hxr : (D'.vertex x).re < 0) (hxi : 0 < (D'.vertex x).im)
    (htri : u * (D'.vertex x).im < z * ((D'.vertex x).re + u)) : False := by
  rcases x with a' | b'
  · have hcross_ab : SegProperCrosses (D'.vertex (Sum.inl a₂)) (D'.vertex (Sum.inr b₂))
        (D'.vertex (Sum.inl a')) (D'.vertex (Sum.inr b₁)) := by
      set s := (-(D'.vertex (Sum.inl a')).re) / (v - (D'.vertex (Sum.inl a')).re)
      have hs : s ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
      set y₀ := (1 - s) * (D'.vertex (Sum.inl a')).im
      have hy₀ : 0 < y₀ ∧ y₀ < z := by
        refine ⟨mul_pos (by linarith [hs.2]) hxi, ?_⟩
        have hy1 : y₀ < (D'.vertex (Sum.inl a')).im := by nlinarith [hs.1]
        have : (D'.vertex (Sum.inl a')).im < z := by nlinarith
        linarith
      set t := (y₀ + w) / (z + w)
      have ht : t ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨div_pos (by linarith [hy₀.1]) (by linarith),
         (div_lt_one (by linarith)).mpr (by linarith [hy₀.2])⟩
      refine (segProperCrosses_iff _ _ _ _).mpr ⟨t, ht, s, hs, ?_⟩
      rw [ha₂', hb₂', hb₁']; apply Complex.ext
      · rw [segPt_re, segPt_re]; simp [s]
        field_simp [(by linarith : v - (D'.vertex (Sum.inl a')).re ≠ 0)]; ring
      · rw [segPt_im, segPt_im]; simp [t, y₀]
        field_simp [(by linarith : z + w ≠ 0)]; ring
    have hne_a' : a' ≠ a₁ := fun h => by subst h; rw [ha₁'] at hxi; simp at hxi
    have hne_a'2 : a' ≠ a₂ := fun h => by subst h; rw [ha₂'] at hxr; simp at hxr
    have h1' : s((Sum.inl a₂ : A ⊕ B), Sum.inr b₂) ≠ s(Sum.inl a₁, Sum.inr b₁) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
      · exact ha12 (Sum.inl.inj h').symm
      · cases h'
    have h2' : s((Sum.inl a₂ : A ⊕ B), Sum.inr b₂) ≠ s(Sum.inl a', Sum.inr b₁) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
      · exact hne_a'2 (Sum.inl.inj h').symm
      · cases h'
    have h3' : s((Sum.inl a₁ : A ⊕ B), Sum.inr b₁) ≠ s(Sum.inl a', Sum.inr b₁) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
      · exact hne_a' (Sum.inl.inj h').symm
      · cases h'
    exact bipartite_edge_crossings_le_one hD' h1' h2' h3' (segProperCrosses_comm hcr1') hcross_ab
  · have hcross_ab : SegProperCrosses (D'.vertex (Sum.inl a₁)) (D'.vertex (Sum.inr b₁))
        (D'.vertex (Sum.inl a₂)) (D'.vertex (Sum.inr b')) := by
      set t := w / ((D'.vertex (Sum.inr b')).im + w)
      have ht : t ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨div_pos hw (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
      set x₀ := t * (D'.vertex (Sum.inr b')).re
      have hx₀ : -u < x₀ ∧ x₀ < 0 := by
        refine ⟨?_, mul_neg_of_pos_of_neg ht.1 hxr⟩
        have hx1 : (D'.vertex (Sum.inr b')).re < x₀ := by nlinarith [ht.2]
        have : -u < (D'.vertex (Sum.inr b')).re := by nlinarith
        linarith
      set s := (x₀ + u) / (v + u)
      have hs : s ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨div_pos (by linarith [hx₀.1]) (by linarith),
         (div_lt_one (by linarith)).mpr (by linarith [hx₀.2])⟩
      refine (segProperCrosses_iff _ _ _ _).mpr ⟨s, hs, t, ht, ?_⟩
      rw [ha₁', hb₁', ha₂']; apply Complex.ext
      · rw [segPt_re, segPt_re]; simp [s, x₀]
        field_simp [(by linarith : v + u ≠ 0)]; ring
      · rw [segPt_im, segPt_im]; simp [t]
        field_simp [(by linarith : (D'.vertex (Sum.inr b')).im + w ≠ 0)]; ring
    have hne_b' : b' ≠ b₂ := fun h => by subst h; rw [hb₂'] at hxr; simp at hxr
    have h1' : s((Sum.inl a₁ : A ⊕ B), Sum.inr b₁) ≠ s(Sum.inl a₂, Sum.inr b₂) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
      · exact ha12 (Sum.inl.inj h')
      · cases h'
    have h2' : s((Sum.inl a₁ : A ⊕ B), Sum.inr b₁) ≠ s(Sum.inl a₂, Sum.inr b') := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
      · exact ha12 (Sum.inl.inj h')
      · cases h'
    have h3' : s((Sum.inl a₂ : A ⊕ B), Sum.inr b₂) ≠ s(Sum.inl a₂, Sum.inr b') := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
      · exact hne_b' (Sum.inr.inj h').symm
      · cases h'
    exact bipartite_edge_crossings_le_one hD' h1' h2' h3' hcr1' hcross_ab

private theorem bipartite_paired_ray_in {A B : Type*}
    {D' : StraightLineDrawing (completeBipartiteGraph A B)} (hD' : D'.IsRAC)
    {a₁ a₂ a₃ : A} {b₁ b₂ b₃ : B} {u v w z s lam : ℝ} {q : ℂ}
    (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃) (hb23 : b₂ ≠ b₃)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hz : 0 < z)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hlam : 0 < lam)
    (ha₁' : D'.vertex (Sum.inl a₁) = (-u : ℝ)) (hb₁' : D'.vertex (Sum.inr b₁) = (v : ℝ))
    (ha₂' : D'.vertex (Sum.inl a₂) = Complex.I * (-w : ℝ))
    (hb₂' : D'.vertex (Sum.inr b₂) = Complex.I * (z : ℝ))
    (hcr1' : SegProperCrosses (D'.vertex (Sum.inl a₁)) (D'.vertex (Sum.inr b₁))
      (D'.vertex (Sum.inl a₂)) (D'.vertex (Sum.inr b₂)))
    (hq_re : q.re = -u * (1 - s)) (hq_im : q.im = z * s)
    (x_in : A ⊕ B) (hxr : (D'.vertex x_in).re = q.re + lam * z)
    (hxi : (D'.vertex x_in).im = q.im - lam * u)
    (hseg : ∀ r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 →
      ∃ t' ∈ Set.Ioo (0 : ℝ) 1,
        segPt q (D'.vertex x_in) r =
          segPt (D'.vertex (Sum.inl a₃)) (D'.vertex (Sum.inr b₃)) t') : False := by
  have hne1' : s((Sum.inl a₁ : A ⊕ B), Sum.inr b₁) ≠ s(Sum.inl a₂, Sum.inr b₂) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
    · exact ha12 (Sum.inl.inj h')
    · cases h'
  have hne2' : s((Sum.inl a₁ : A ⊕ B), Sum.inr b₁) ≠ s(Sum.inl a₃, Sum.inr b₃) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
    · exact ha13 (Sum.inl.inj h')
    · cases h'
  have hne3' : s((Sum.inl a₂ : A ⊕ B), Sum.inr b₂) ≠ s(Sum.inl a₃, Sum.inr b₃) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
    · exact hb23 (Sum.inr.inj h')
    · cases h'
  by_cases hxr0 : (D'.vertex x_in).re < 0
  · by_cases hxi0 : 0 < (D'.vertex x_in).im
    · apply bipartite_paired_not_in_tri hD' ha12 hu hv hw hz ha₁' hb₁' ha₂' hb₂' hcr1' x_in
        hxr0 hxi0
      rw [hxr, hxi, hq_re, hq_im]
      nlinarith [sq_pos_of_pos hu, sq_pos_of_pos hz]
    · push Not at hxi0
      set r := q.im / (lam * u)
      have hr_pos : 0 < r := div_pos (by rw [hq_im]; exact mul_pos hz hs.1) (mul_pos hlam hu)
      have hr_le : r ≤ 1 := (div_le_one (mul_pos hlam hu)).mpr (by linarith)
      rcases lt_or_eq_of_le hr_le with hr_lt | hr_eq
      · obtain ⟨t', ht', hpt'⟩ := hseg r ⟨hr_pos, hr_lt⟩
        set x₀ := q.re + r * (lam * z)
        have hx₀_lt : x₀ < 0 := by
          have : x₀ = (1 - r) * q.re + r * (D'.vertex x_in).re := by
            dsimp only [x₀]; rw [hxr]; ring
          have hqr_neg : q.re < 0 := by rw [hq_re]; nlinarith [hs.2]
          rw [this]; nlinarith [hr_pos, hr_lt, hxr0, hqr_neg]
        have hx₀_gt : -u < x₀ := by
          have : x₀ - (-u) = u * s + r * (lam * z) := by
            dsimp only [x₀]; rw [hq_re]; ring
          linarith [mul_pos hu hs.1, mul_pos hr_pos (mul_pos hlam hz)]
        have hcr_new : SegProperCrosses (D'.vertex (Sum.inl a₁)) (D'.vertex (Sum.inr b₁))
            (D'.vertex (Sum.inl a₃)) (D'.vertex (Sum.inr b₃)) := by
          refine (segProperCrosses_iff _ _ _ _).mpr
            ⟨(x₀ + u) / (v + u), ⟨div_pos (by linarith) (by linarith),
              (div_lt_one (by linarith)).mpr (by linarith)⟩, t', ht', ?_⟩
          rw [← hpt', ha₁', hb₁']; apply Complex.ext
          · rw [segPt_re, segPt_re]; simp [hxr]
            field_simp [(by linarith : v + u ≠ 0)]; simp only [x₀]; ring
          · rw [segPt_im, segPt_im]; simp [hxi, r]
            field_simp [(mul_pos hlam hu).ne']; ring
        exact bipartite_edge_crossings_le_one hD' hne1' hne2' hne3' hcr1' hcr_new
      · have hxi_eq : (D'.vertex x_in).im = 0 := by
          have : q.im = lam * u := (div_eq_one_iff_eq (mul_pos hlam hu).ne').mp hr_eq
          linarith
        have hxr_gt : -u < (D'.vertex x_in).re := by
          rw [hxr, hq_re]; nlinarith [hs.1, mul_pos hlam hz]
        apply D'.vertex_notMem_openSeg
          (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl a₁) (Sum.inr b₁)) x_in
        refine (onOpenSeg_iff _ _ _).mpr ⟨((D'.vertex x_in).re + u) / (v + u),
          ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
        rw [ha₁', hb₁']; apply Complex.ext
        · rw [segPt_re]; simp
          field_simp [(by linarith : v + u ≠ 0)]; ring
        · rw [segPt_im]; simp [hxi_eq]
  · push Not at hxr0
    set rx := (-q.re) / (lam * z)
    set ry := q.im / (lam * u)
    have hrx_pos : 0 < rx := div_pos (by rw [hq_re]; nlinarith [hs.2]) (mul_pos hlam hz)
    have hry_pos : 0 < ry := div_pos (by rw [hq_im]; exact mul_pos hz hs.1) (mul_pos hlam hu)
    have hrx_le : rx ≤ 1 := (div_le_one (mul_pos hlam hz)).mpr (by linarith)
    rcases lt_trichotomy rx ry with hxy | hxy | hyx
    · rcases lt_or_eq_of_le hrx_le with hrx_lt | hrx_eq
      · obtain ⟨t', ht', hpt'⟩ := hseg rx ⟨hrx_pos, hrx_lt⟩
        set y₀ := q.im - rx * (lam * u)
        have hy₀ : 0 < y₀ ∧ y₀ < z := by
          refine ⟨?_, ?_⟩
          · have : rx * (lam * u) < ry * (lam * u) := mul_lt_mul_of_pos_right hxy (mul_pos hlam hu)
            have h2 : ry * (lam * u) = q.im := div_mul_cancel₀ _ (mul_pos hlam hu).ne'
            linarith
          · dsimp only [y₀]; rw [hq_im]; nlinarith [hs.2, mul_pos hrx_pos (mul_pos hlam hu)]
        have hcr_new : SegProperCrosses (D'.vertex (Sum.inl a₂)) (D'.vertex (Sum.inr b₂))
            (D'.vertex (Sum.inl a₃)) (D'.vertex (Sum.inr b₃)) := by
          refine (segProperCrosses_iff _ _ _ _).mpr
            ⟨(y₀ + w) / (z + w), ⟨div_pos (by linarith [hy₀.1]) (by linarith),
              (div_lt_one (by linarith)).mpr (by linarith [hy₀.2])⟩, t', ht', ?_⟩
          rw [← hpt', ha₂', hb₂']; apply Complex.ext
          · rw [segPt_re, segPt_re]; simp [hxr, rx]
            field_simp [(mul_pos hlam hz).ne']; ring
          · rw [segPt_im, segPt_im]; simp [hxi, y₀]
            field_simp [(by linarith : z + w ≠ 0)]; ring
        exact bipartite_edge_crossings_le_one hD' hne1'.symm hne3' hne2'
          (segProperCrosses_comm hcr1') hcr_new
      · have hxr_eq : (D'.vertex x_in).re = 0 := by
          have : -q.re = lam * z := (div_eq_one_iff_eq (mul_pos hlam hz).ne').mp hrx_eq
          linarith
        have hxi_pos : 0 < (D'.vertex x_in).im := by
          have : 1 < ry := by linarith
          have : lam * u < q.im := (one_lt_div (mul_pos hlam hu)).mp this
          linarith
        have hxi_lt : (D'.vertex x_in).im < z := by
          rw [hxi, hq_im]; nlinarith [hs.2, mul_pos hlam hu]
        apply D'.vertex_notMem_openSeg
          (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl a₂) (Sum.inr b₂)) x_in
        refine (onOpenSeg_iff _ _ _).mpr ⟨((D'.vertex x_in).im + w) / (z + w),
          ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
        rw [ha₂', hb₂']; apply Complex.ext
        · rw [segPt_re]; simp [hxr_eq]
        · rw [segPt_im]; simp
          field_simp [(by linarith : z + w ≠ 0)]; ring
    · rcases lt_or_eq_of_le hrx_le with hrx_lt | hrx_eq
      · obtain ⟨t', ht', hpt'⟩ := hseg rx ⟨hrx_pos, hrx_lt⟩
        have hpt0 : segPt (D'.vertex (Sum.inl a₃)) (D'.vertex (Sum.inr b₃)) t' = 0 := by
          rw [← hpt']; apply Complex.ext
          · rw [segPt_re]; simp [hxr, rx]
            field_simp [(mul_pos hlam hz).ne']; ring
          · rw [segPt_im]; simp [hxi, hxy, ry]
            field_simp [(mul_pos hlam hu).ne']; ring
        have hcr_new : SegProperCrosses (D'.vertex (Sum.inl a₁)) (D'.vertex (Sum.inr b₁))
            (D'.vertex (Sum.inl a₃)) (D'.vertex (Sum.inr b₃)) := by
          refine (segProperCrosses_iff _ _ _ _).mpr
            ⟨u / (v + u), ⟨div_pos hu (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩,
             t', ht', ?_⟩
          rw [hpt0, ha₁', hb₁']; apply Complex.ext
          · rw [segPt_re]; simp
            field_simp [(by linarith : v + u ≠ 0)]; ring
          · rw [segPt_im]; simp
        exact bipartite_edge_crossings_le_one hD' hne1' hne2' hne3' hcr1' hcr_new
      · have hx0 : D'.vertex x_in = 0 := by
          have h1' : -q.re = lam * z := (div_eq_one_iff_eq (mul_pos hlam hz).ne').mp hrx_eq
          have h2' : q.im = lam * u :=
            (div_eq_one_iff_eq (mul_pos hlam hu).ne').mp (hxy.symm.trans hrx_eq)
          exact Complex.ext (by rw [hxr, Complex.zero_re]; linarith)
            (by rw [hxi, Complex.zero_im]; linarith)
        apply D'.vertex_notMem_openSeg
          (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl a₁) (Sum.inr b₁)) x_in
        refine (onOpenSeg_iff _ _ _).mpr ⟨u / (v + u),
          ⟨div_pos hu (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
        rw [hx0, ha₁', hb₁']; apply Complex.ext
        · rw [segPt_re]; simp
          field_simp [(by linarith : v + u ≠ 0)]; ring
        · rw [segPt_im]; simp
    · have hry_lt : ry < 1 := lt_of_lt_of_le hyx hrx_le
      obtain ⟨t', ht', hpt'⟩ := hseg ry ⟨hry_pos, hry_lt⟩
      set x₀ := q.re + ry * (lam * z)
      have hx₀ : -u < x₀ ∧ x₀ < 0 := by
        refine ⟨?_, ?_⟩
        · dsimp only [x₀]; rw [hq_re]; nlinarith [hs.1, mul_pos hry_pos (mul_pos hlam hz)]
        · have : ry * (lam * z) < rx * (lam * z) := mul_lt_mul_of_pos_right hyx (mul_pos hlam hz)
          have h2 : rx * (lam * z) = -q.re := div_mul_cancel₀ _ (mul_pos hlam hz).ne'
          linarith
      have hcr_new : SegProperCrosses (D'.vertex (Sum.inl a₁)) (D'.vertex (Sum.inr b₁))
          (D'.vertex (Sum.inl a₃)) (D'.vertex (Sum.inr b₃)) := by
        refine (segProperCrosses_iff _ _ _ _).mpr
          ⟨(x₀ + u) / (v + u), ⟨div_pos (by linarith [hx₀.1]) (by linarith),
            (div_lt_one (by linarith)).mpr (by linarith [hx₀.2])⟩, t', ht', ?_⟩
        rw [← hpt', ha₁', hb₁']; apply Complex.ext
        · rw [segPt_re, segPt_re]; simp [hxr]
          field_simp [(by linarith : v + u ≠ 0)]; simp only [x₀]; ring
        · rw [segPt_im, segPt_im]; simp [hxi, ry]
          field_simp [(mul_pos hlam hu).ne']; ring
      exact bipartite_edge_crossings_le_one hD' hne1' hne2' hne3' hcr1' hcr_new

/-- If `a₁ b₁` crosses `a₂ b₂` in a straight-line RAC drawing of `completeBipartiteGraph A B`, then
the companion edge `a₁ b₂` is uncrossed by every edge `a₃ b₃`. -/
theorem bipartite_paired_uncrossed {A B : Type*}
    {D : StraightLineDrawing (completeBipartiteGraph A B)} (hD : D.IsRAC)
    {a₁ a₂ a₃ : A} {b₁ b₂ b₃ : B}
    (ha12 : a₁ ≠ a₂) (_hb12 : b₁ ≠ b₂)
    (hcr : SegProperCrosses (D.vertex (Sum.inl a₁)) (D.vertex (Sum.inr b₁))
      (D.vertex (Sum.inl a₂)) (D.vertex (Sum.inr b₂)))
    (hne : s((Sum.inl a₁ : A ⊕ B), Sum.inr b₂) ≠ s(Sum.inl a₃, Sum.inr b₃))
    (hcr' : SegProperCrosses (D.vertex (Sum.inl a₁)) (D.vertex (Sum.inr b₂))
      (D.vertex (Sum.inl a₃)) (D.vertex (Sum.inr b₃))) : False := by
  have hdisj := bipartite_cross_disjoint hD hne hcr'
  obtain ⟨s₀, hs₀, t₀, ht₀, hpeq⟩ := (segProperCrosses_iff _ _ _ _).mp hcr
  set p := segPt (D.vertex (Sum.inl a₁)) (D.vertex (Sum.inr b₁)) s₀
  have hba : D.vertex (Sum.inr b₁) - D.vertex (Sum.inl a₁) ≠ 0 :=
    sub_ne_zero.mpr (fun h => by cases D.vertex_injective h)
  let φ : PlanarSim :=
    { scale := (D.vertex (Sum.inr b₁) - D.vertex (Sum.inl a₁))⁻¹
      shift := -((D.vertex (Sum.inr b₁) - D.vertex (Sum.inl a₁))⁻¹ * p)
      scale_ne_zero := inv_ne_zero hba }
  let D₀ := D.mapSim φ
  have hD₀ : D₀.IsRAC := hD.mapSim φ
  have hcr₀ : SegProperCrosses (D₀.vertex (Sum.inl a₁)) (D₀.vertex (Sum.inr b₁))
      (D₀.vertex (Sum.inl a₂)) (D₀.vertex (Sum.inr b₂)) := by
    simp only [D₀, StraightLineDrawing.mapSim_vertex]; exact φ.segProperCrosses_iff.mpr hcr
  have hcr'₀ : SegProperCrosses (D₀.vertex (Sum.inl a₁)) (D₀.vertex (Sum.inr b₂))
      (D₀.vertex (Sum.inl a₃)) (D₀.vertex (Sum.inr b₃)) := by
    simp only [D₀, StraightLineDrawing.mapSim_vertex]; exact φ.segProperCrosses_iff.mpr hcr'
  have ha1 : D₀.vertex (Sum.inl a₁) = (-s₀ : ℝ) := by
    rw [D.mapSim_vertex, PlanarSim.apply_eq]
    have hpa : D.vertex (Sum.inl a₁) - p =
        (-s₀) • (D.vertex (Sum.inr b₁) - D.vertex (Sum.inl a₁)) := by
      simp only [p, segPt_eq, Complex.real_smul]; push_cast; ring
    calc (D.vertex (Sum.inr b₁) - D.vertex (Sum.inl a₁))⁻¹ * D.vertex (Sum.inl a₁) +
          -((D.vertex (Sum.inr b₁) - D.vertex (Sum.inl a₁))⁻¹ * p)
        = (D.vertex (Sum.inr b₁) - D.vertex (Sum.inl a₁))⁻¹ * (D.vertex (Sum.inl a₁) - p) := by ring
      _ = (D.vertex (Sum.inr b₁) - D.vertex (Sum.inl a₁))⁻¹ *
          ((-s₀ : ℂ) * (D.vertex (Sum.inr b₁) - D.vertex (Sum.inl a₁))) := by
          rw [hpa, Complex.real_smul]; push_cast; rfl
      _ = (-s₀ : ℝ) := by push_cast; rw [mul_left_comm, inv_mul_cancel₀ hba, mul_one]
  have hb1 : D₀.vertex (Sum.inr b₁) = ((1 - s₀ : ℝ) : ℂ) := by
    rw [D.mapSim_vertex, PlanarSim.apply_eq]
    have hpb : D.vertex (Sum.inr b₁) - p =
        (1 - s₀) • (D.vertex (Sum.inr b₁) - D.vertex (Sum.inl a₁)) := by
      simp only [p, segPt_eq, Complex.real_smul]; push_cast; ring
    calc (D.vertex (Sum.inr b₁) - D.vertex (Sum.inl a₁))⁻¹ * D.vertex (Sum.inr b₁) +
          -((D.vertex (Sum.inr b₁) - D.vertex (Sum.inl a₁))⁻¹ * p)
        = (D.vertex (Sum.inr b₁) - D.vertex (Sum.inl a₁))⁻¹ * (D.vertex (Sum.inr b₁) - p) := by ring
      _ = (D.vertex (Sum.inr b₁) - D.vertex (Sum.inl a₁))⁻¹ *
          (((1 - s₀ : ℝ) : ℂ) * (D.vertex (Sum.inr b₁) - D.vertex (Sum.inl a₁))) := by
          rw [hpb, Complex.real_smul]
      _ = ((1 - s₀ : ℝ) : ℂ) := by rw [mul_left_comm, inv_mul_cancel₀ hba, mul_one]
  have hp₀ : segPt (D₀.vertex (Sum.inl a₂)) (D₀.vertex (Sum.inr b₂)) t₀ = 0 := by
    have h1 : φ.apply p = 0 := by rw [PlanarSim.apply_eq]; ring
    rw [← h1]; simp only [D₀, StraightLineDrawing.mapSim_vertex]
    rw [← φ.apply_segPt, ← hpeq]
  have hne12 : s((Sum.inl a₁ : A ⊕ B), Sum.inr b₁) ≠ s(Sum.inl a₂, Sum.inr b₂) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
    · exact ha12 (Sum.inl.inj h')
    · cases h'
  have horth₀ := (orthogonal_iff _ _).mp
    ((D₀.isRAC_iff.mp hD₀) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hne12 hcr₀)
  rw [ha1, hb1, dot2_eq] at horth₀
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero,
    zero_mul, add_zero] at horth₀
  have hre_eq : (D₀.vertex (Sum.inr b₂)).re = (D₀.vertex (Sum.inl a₂)).re := by linarith
  have ha2_re : (D₀.vertex (Sum.inl a₂)).re = 0 := by
    have hre := congrArg Complex.re hp₀
    rw [segPt_eq] at hre
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_re, zero_mul, Complex.zero_re, hre_eq,
      sub_self, mul_zero, add_zero] at hre
    exact hre
  have hb2_re : (D₀.vertex (Sum.inr b₂)).re = 0 := by linarith
  have him_0 : (D₀.vertex (Sum.inl a₂)).im +
      t₀ * ((D₀.vertex (Sum.inr b₂)).im - (D₀.vertex (Sum.inl a₂)).im) = 0 := by
    have him := congrArg Complex.im hp₀
    rw [segPt_eq] at him; simpa [Complex.real_smul] using him
  have hb2_ne : (D₀.vertex (Sum.inr b₂)).im ≠ 0 := by
    intro h0
    have ha20 : (D₀.vertex (Sum.inl a₂)).im = 0 := by nlinarith [ht₀.2]
    cases D₀.vertex_injective (Complex.ext (ha2_re.trans hb2_re.symm) (ha20.trans h0.symm))
  have hpos_z : ∀ (D' : StraightLineDrawing (completeBipartiteGraph A B)), D'.IsRAC →
      ∀ {u v w z : ℝ}, 0 < u → 0 < v → 0 < w → 0 < z →
      D'.vertex (Sum.inl a₁) = (-u : ℝ) → D'.vertex (Sum.inr b₁) = (v : ℝ) →
      D'.vertex (Sum.inl a₂) = Complex.I * (-w : ℝ) → D'.vertex (Sum.inr b₂) = Complex.I * (z : ℝ) →
      SegProperCrosses (D'.vertex (Sum.inl a₁)) (D'.vertex (Sum.inr b₁))
        (D'.vertex (Sum.inl a₂)) (D'.vertex (Sum.inr b₂)) →
      SegProperCrosses (D'.vertex (Sum.inl a₁)) (D'.vertex (Sum.inr b₂))
        (D'.vertex (Sum.inl a₃)) (D'.vertex (Sum.inr b₃)) → False := by
    intro D' hD' u v w z hu hv hw hz ha₁' hb₁' ha₂' hb₂' hcr1' hcr2'
    obtain ⟨s, hs, t, ht, hqeq⟩ := (segProperCrosses_iff _ _ _ _).mp hcr2'
    have horth := (orthogonal_iff _ _).mp
      ((D'.isRAC_iff.mp hD') (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hne hcr2')
    rw [ha₁', hb₂', dot2_eq] at horth
    simp only [Complex.sub_re, Complex.sub_im, Complex.I_mul_re, Complex.I_mul_im,
      Complex.ofReal_re, Complex.ofReal_im, neg_zero, sub_zero, sub_neg_eq_add] at horth
    set q := segPt (D'.vertex (Sum.inl a₁)) (D'.vertex (Sum.inr b₂)) s
    have hq_re : q.re = -u * (1 - s) := by
      simp only [q, ha₁', hb₂', segPt_eq, Complex.add_re, Complex.ofReal_re, Complex.real_smul,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.sub_re,
        sub_neg_eq_add, zero_mul, sub_zero]; ring
    have hq_im : q.im = z * s := by
      simp only [q, ha₁', hb₂', segPt_eq, Complex.add_im, Complex.ofReal_im, Complex.real_smul,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.sub_im,
        one_mul, zero_add, sub_zero, zero_mul, add_zero]; ring
    have hba3 : D'.vertex (Sum.inr b₃) - D'.vertex (Sum.inl a₃) ≠ 0 :=
      sub_ne_zero.mpr (fun h => by cases D'.vertex_injective h)
    have hre_ne : (D'.vertex (Sum.inr b₃)).re - (D'.vertex (Sum.inl a₃)).re ≠ 0 := by
      intro h0
      have him0 : (D'.vertex (Sum.inr b₃)).im - (D'.vertex (Sum.inl a₃)).im = 0 := by nlinarith
      exact hba3 (Complex.ext (by simp [h0]) (by simp [him0]))
    set dx := (D'.vertex (Sum.inr b₃)).re - (D'.vertex (Sum.inl a₃)).re
    set dy := (D'.vertex (Sum.inr b₃)).im - (D'.vertex (Sum.inl a₃)).im
    rcases lt_or_gt_of_ne hre_ne with hdx_neg | hdx_pos
    · refine bipartite_paired_ray_in hD' (lam := t * (-dx) / z) ha12 hdisj.1 hdisj.2
        hu hv hw hz hs (div_pos (mul_pos ht.1 (by linarith)) hz)
        ha₁' hb₁' ha₂' hb₂' hcr1' hq_re hq_im (Sum.inl a₃) ?_ ?_ ?_
      · have hre := congrArg Complex.re hqeq
        rw [segPt_eq] at hre
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.sub_re, zero_mul, sub_zero] at hre
        field_simp [hz.ne']; simp only [q, dx] at hre ⊢; linarith
      · have him := congrArg Complex.im hqeq
        rw [segPt_eq] at him
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.sub_im, zero_mul, add_zero] at him
        have hdy' : z * dy = -u * dx := by linarith
        field_simp [hz.ne']; simp only [q, dy] at him hdy' ⊢; linear_combination -z * him - t * hdy'
      · intro r hr
        refine ⟨(1 - r) * t,
          ⟨mul_pos (by linarith [hr.2]) ht.1, by nlinarith [hr.1, hr.2, ht.1, ht.2]⟩, ?_⟩
        simp only [q, hqeq, segPt_eq, Complex.real_smul]; push_cast; ring
    · refine bipartite_paired_ray_in hD' (lam := (1 - t) * dx / z) ha12 hdisj.1 hdisj.2
        hu hv hw hz hs (div_pos (mul_pos (by linarith [ht.2]) hdx_pos) hz)
        ha₁' hb₁' ha₂' hb₂' hcr1' hq_re hq_im (Sum.inr b₃) ?_ ?_ ?_
      · have hre := congrArg Complex.re hqeq
        rw [segPt_eq] at hre
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.sub_re, zero_mul, sub_zero] at hre
        field_simp [hz.ne']; simp only [q, dx] at hre ⊢; linarith
      · have him := congrArg Complex.im hqeq
        rw [segPt_eq] at him
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.sub_im, zero_mul, add_zero] at him
        have hdy' : z * dy = -u * dx := by linarith
        field_simp [hz.ne']; simp only [q, dy] at him hdy' ⊢
        linear_combination -z * him + (1 - t) * hdy'
      · intro r hr
        refine ⟨t + r * (1 - t),
          ⟨by nlinarith [ht.1, ht.2, hr.1], by nlinarith [ht.1, ht.2, hr.1, hr.2]⟩, ?_⟩
        simp only [q, hqeq, segPt_eq, Complex.real_smul]; push_cast; ring
  rcases lt_or_gt_of_ne hb2_ne with hb2_neg | hb2_pos
  · exact hpos_z D₀.conj hD₀.conj (u := s₀) (v := 1 - s₀)
      (w := (D₀.vertex (Sum.inl a₂)).im) (z := -(D₀.vertex (Sum.inr b₂)).im)
      hs₀.1 (by linarith [hs₀.2]) (by nlinarith [ht₀.1, ht₀.2]) (neg_pos.mpr hb2_neg)
      (by rw [D₀.conj_vertex, ha1]; simp) (by rw [D₀.conj_vertex, hb1]; simp)
      (by rw [D₀.conj_vertex]; apply Complex.ext <;> simp [ha2_re])
      (by rw [D₀.conj_vertex]; apply Complex.ext <;> simp [hb2_re])
      (by simp only [StraightLineDrawing.conj_vertex]; exact segProperCrosses_conj_iff.mpr hcr₀)
      (by simp only [StraightLineDrawing.conj_vertex]; exact segProperCrosses_conj_iff.mpr hcr'₀)
  · exact hpos_z D₀ hD₀ (u := s₀) (v := 1 - s₀)
      (w := -(D₀.vertex (Sum.inl a₂)).im) (z := (D₀.vertex (Sum.inr b₂)).im)
      hs₀.1 (by linarith [hs₀.2]) (by nlinarith [ht₀.1, ht₀.2]) hb2_pos
      ha1 hb1
      (Complex.ext (by simp [ha2_re]) (by simp))
      (Complex.ext (by simp [hb2_re]) (by simp)) hcr₀ hcr'₀

end Papers.arxiv_2308_10600
