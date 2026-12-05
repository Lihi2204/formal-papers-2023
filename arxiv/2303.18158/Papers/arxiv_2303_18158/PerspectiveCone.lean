/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soroosh Shafiee, Fatma Kılınç-Karzan,
   "Constrained Optimization of Rank-One Functions with Indicator Variables", arXiv:2303.18158
   (v1), https://arxiv.org/abs/2303.18158. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.PerspectiveRecession

import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Perspective Functions, Epigraph Cones, and Conic Representations

For a proper, lower semicontinuous, convex function `h : E → EReal` vanishing at `0`, the
origin-pinned perspective `h⁺(x, w)` (`Papers.arxiv_2303_18158.zeroPerspective`) agrees with
`w * h(w⁻¹ • x)` for `0 < w`, vanishes at `(0, 0)`, and takes `⊤` elsewhere, so its epigraph is a
convex cone containing `0`. Its lower semicontinuous hull `h^π(x, w)`
(`Papers.arxiv_2303_18158.closedPerspective`) replaces the boundary slice `w = 0` by
`TauCeti.recessionFun h x`, coinciding with `lim_{s → 0⁺} s h(s⁻¹ • x)` and the support function of
`dom(h⋆)`. Its epigraph equals `closure (epi h⁺)`, is pointed whenever `epi(h)` contains no affine
line (for `E = ℝ`, whenever `h` is nonlinear), and admits homogenized Ben-Tal–Nemirovski conic
representations.

## Main declarations

* `Papers.arxiv_2303_18158.zeroPerspective`, `Papers.arxiv_2303_18158.realEpigraph`,
  `Papers.arxiv_2303_18158.perspEpigraph`, `Papers.arxiv_2303_18158.zeroPerspectiveCone`,
  `Papers.arxiv_2303_18158.closedPerspective`, `Papers.arxiv_2303_18158.closedPerspectiveCone`.
* `Papers.arxiv_2303_18158.tendsto_pos_mul_inv_smul_closedPerspective_zero`,
  `Papers.arxiv_2303_18158.closedPerspective_zero_right_eq_sSup_strongDual`,
  `Papers.arxiv_2303_18158.closedPerspective_eq_biconjugate_erealPerspective`,
  `Papers.arxiv_2303_18158.lowerSemicontinuous_closedPerspective`,
  `Papers.arxiv_2303_18158.closure_perspEpigraph_zeroPerspective_eq`.
* `Papers.arxiv_2303_18158.pointed_perspEpigraph_closedPerspective`,
  `Papers.arxiv_2303_18158.IsLinearEReal`,
  `Papers.arxiv_2303_18158.exists_line_realEpigraph_iff_isLinearEReal`,
  `Papers.arxiv_2303_18158.pointed_perspEpigraph_closedPerspective_of_not_isLinearEReal`,
  `Papers.arxiv_2303_18158.eq_zero_of_sum_eq_zero_of_mem_perspEpigraph_closedPerspective`,
  `Papers.arxiv_2303_18158.perspEpigraph_closedPerspective_conic_repr`.
* `Papers.arxiv_2303_18158.exists_perspEpigraph_zeroPerspective_not_isClosed`,
  `Papers.arxiv_2303_18158.exists_pointed_and_not_pointed_closedPerspective`,
  `Papers.arxiv_2303_18158.exists_perspEpigraph_closedPerspective_conic_repr_witness`.

## Source correspondence

Read against `sections/conic_set.tex`:
* `\label{sec:perspective}` (`conic_set.tex` 5–104): `Papers.arxiv_2303_18158.zeroPerspective`,
  `Papers.arxiv_2303_18158.realEpigraph`, `Papers.arxiv_2303_18158.perspEpigraph`,
  `Papers.arxiv_2303_18158.closedPerspective`,
  `Papers.arxiv_2303_18158.tendsto_pos_mul_inv_smul_closedPerspective_zero`,
  `Papers.arxiv_2303_18158.closedPerspective_zero_right_eq_sSup_strongDual`,
  `Papers.arxiv_2303_18158.perspEpigraph_closedPerspective_conic_repr`.
* `\label{lem:epi:projective}` (`conic_set.tex` 30–39):
  `Papers.arxiv_2303_18158.convex_perspEpigraph_zeroPerspective`,
  `Papers.arxiv_2303_18158.zero_mem_perspEpigraph_zeroPerspective`,
  `Papers.arxiv_2303_18158.smul_mem_perspEpigraph_zeroPerspective`,
  `Papers.arxiv_2303_18158.zeroPerspectiveCone`.
* `\label{lem:epi:perspective}` (`conic_set.tex` 54–89):
  `Papers.arxiv_2303_18158.lowerSemicontinuous_closedPerspective`,
  `Papers.arxiv_2303_18158.isClosed_perspEpigraph_closedPerspective`,
  `Papers.arxiv_2303_18158.convex_perspEpigraph_closedPerspective`,
  `Papers.arxiv_2303_18158.closure_perspEpigraph_zeroPerspective_eq`,
  `Papers.arxiv_2303_18158.closedPerspectiveCone`,
  `Papers.arxiv_2303_18158.pointed_perspEpigraph_closedPerspective`,
  `Papers.arxiv_2303_18158.IsLinearEReal`,
  `Papers.arxiv_2303_18158.exists_line_realEpigraph_iff_isLinearEReal`,
  `Papers.arxiv_2303_18158.pointed_perspEpigraph_closedPerspective_of_not_isLinearEReal`.

## Formalization Notes
None.
-/

public section
noncomputable section

namespace Papers.arxiv_2303_18158

open Filter Set Topology
open scoped BigOperators

/-! ### Section 2.1: Origin-pinned perspective, epigraphs, and closed perspective -/

section ZeroPerspectiveDefs
variable {E : Type*} [Zero E] [SMul ℝ E]
/-- The *origin-pinned perspective function* `h⁺(x, w)` of `h : E → EReal`: equals
`(w : EReal) * h (w⁻¹ • x)` when `0 < w`, `0` at `(0, 0)`, and `⊤` otherwise. -/
def zeroPerspective (h : E → EReal) (p : E × ℝ) : EReal :=
  if 0 < p.2 then (p.2 : EReal) * h (p.2⁻¹ • p.1)
  else @ite EReal (p.2 = 0 ∧ p.1 = 0) (Classical.propDecidable _) 0 ⊤
/-- Defining `ite` formula of `zeroPerspective`. -/
theorem zeroPerspective_def (h : E → EReal) (p : E × ℝ) :
    zeroPerspective h p = if 0 < p.2 then (p.2 : EReal) * h (p.2⁻¹ • p.1)
      else @ite EReal (p.2 = 0 ∧ p.1 = 0) (Classical.propDecidable _) 0 ⊤ := (rfl)
@[simp, grind =] theorem zeroPerspective_of_pos (h : E → EReal) {p : E × ℝ} (hp : 0 < p.2) :
    zeroPerspective h p = (p.2 : EReal) * h (p.2⁻¹ • p.1) := by
  rw [zeroPerspective_def, ite_eq_left hp]
@[simp, grind =] theorem zeroPerspective_zero (h : E → EReal) : zeroPerspective h 0 = 0 := by
  rw [zeroPerspective_def]; simp
@[simp, grind =] theorem zeroPerspective_of_neg (h : E → EReal) {p : E × ℝ} (hp : p.2 < 0) :
    zeroPerspective h p = ⊤ := by
  rw [zeroPerspective_def, ite_eq_right (not_lt_of_gt hp), ite_eq_right]
  rintro ⟨hp0, -⟩; exact hp.ne hp0
@[simp, grind =] theorem zeroPerspective_zero_right_of_ne_zero (h : E → EReal) {x : E}
    (hx : x ≠ 0) : zeroPerspective h (x, 0) = ⊤ := by rw [zeroPerspective_def]; simp [hx]

/-- Outside `p = 0`, `zeroPerspective h p` coincides with `TauCeti.erealPerspective h p`. -/
theorem zeroPerspective_eq_erealPerspective_of_ne_zero (h : E → EReal) {p : E × ℝ} (hp : p ≠ 0) :
    zeroPerspective h p = TauCeti.erealPerspective h p := by
  by_cases hpos : 0 < p.2
  · rw [zeroPerspective_of_pos h hpos, TauCeti.erealPerspective_of_pos h hpos]
  · rw [TauCeti.erealPerspective_of_nonpos h (not_lt.1 hpos), zeroPerspective_def,
      ite_eq_right hpos, ite_eq_right]; rintro ⟨h2, h1⟩; exact hp (Prod.ext h1 h2)

/-- Pointwise domination `zeroPerspective h p ≤ TauCeti.erealPerspective h p`. -/
theorem zeroPerspective_le_erealPerspective (h : E → EReal) (p : E × ℝ) :
    zeroPerspective h p ≤ TauCeti.erealPerspective h p := by
  rcases eq_or_ne p 0 with rfl | hp
  · rw [zeroPerspective_zero, show (0 : E × ℝ) = ((0 : E), (0 : ℝ)) from rfl,
      TauCeti.erealPerspective_of_nonpos h le_rfl]; exact le_top
  · exact (zeroPerspective_eq_erealPerspective_of_ne_zero h hp).le
end ZeroPerspectiveDefs

section ZeroPerspectiveMulAction
variable {E : Type*} [Zero E] [MulAction ℝ E]
/-- Evaluating `zeroPerspective h` at `(x, 1)` recovers `h x`. -/
@[grind =] theorem zeroPerspective_one (h : E → EReal) (x : E) :
    zeroPerspective h (x, 1) = h x := by rw [zeroPerspective_of_pos h zero_lt_one]; simp

/-- If `h : E → EReal` is proper, then `zeroPerspective h` is proper. -/
theorem isProper_zeroPerspective {h : E → EReal} (hh : TauCeti.IsProper h) :
    TauCeti.IsProper (zeroPerspective h) := by
  rw [TauCeti.isProper_iff]
  refine ⟨fun p ↦ ?_, ⟨0, by rw [zeroPerspective_zero]; exact EReal.zero_ne_top⟩⟩
  rcases eq_or_ne p 0 with rfl | hp
  · rw [zeroPerspective_zero]; exact EReal.zero_ne_bot
  · rw [zeroPerspective_eq_erealPerspective_of_ne_zero h hp]; exact hh.erealPerspective.ne_bot p
end ZeroPerspectiveMulAction

section EpigraphDefs
variable {E : Type*}
/-- The real epigraph `{(t, x) : ℝ × E | h x ≤ (t : EReal)}` in `(t, x)`-coordinates. -/
def realEpigraph (h : E → EReal) : Set (ℝ × E) := {q | h q.2 ≤ (q.1 : EReal)}
/-- Defining set-comprehension formula of `realEpigraph`. -/
theorem realEpigraph_def (h : E → EReal) :
    realEpigraph h = {q : ℝ × E | h q.2 ≤ (q.1 : EReal)} := (rfl)
@[simp, grind =] theorem mem_realEpigraph_iff {h : E → EReal} {q : ℝ × E} :
    q ∈ realEpigraph h ↔ h q.2 ≤ (q.1 : EReal) := Iff.rfl
/-- Coordinate swap identifies `realEpigraph h` with `{p : E × ℝ | h p.1 ≤ (p.2 : EReal)}`. -/
theorem swap_mem_epigraph_iff (h : E → EReal) (q : ℝ × E) :
    q.swap ∈ {p : E × ℝ | h p.1 ≤ (p.2 : EReal)} ↔ q ∈ realEpigraph h := Iff.rfl
/-- Image of `realEpigraph h` under `Prod.swap` is `{p : E × ℝ | h p.1 ≤ (p.2 : EReal)}`. -/
theorem image_swap_realEpigraph (h : E → EReal) :
    Prod.swap '' realEpigraph h = {p : E × ℝ | h p.1 ≤ (p.2 : EReal)} := by
  ext ⟨x, t⟩; exact ⟨fun ⟨⟨_, _⟩, hq, heq⟩ ↦ by cases heq; exact hq, fun hxt ↦ ⟨(t, x), hxt, rfl⟩⟩

/-- The perspective epigraph `{(t, x, w) : ℝ × E × ℝ | f (x, w) ≤ (t : EReal)}`. -/
def perspEpigraph (f : E × ℝ → EReal) : Set (ℝ × E × ℝ) := {q | f (q.2.1, q.2.2) ≤ (q.1 : EReal)}
/-- Defining set-comprehension formula of `perspEpigraph`. -/
theorem perspEpigraph_def (f : E × ℝ → EReal) :
    perspEpigraph f = {q : ℝ × E × ℝ | f (q.2.1, q.2.2) ≤ (q.1 : EReal)} := (rfl)
@[simp, grind =] theorem mem_perspEpigraph_iff {f : E × ℝ → EReal} {q : ℝ × E × ℝ} :
    q ∈ perspEpigraph f ↔ f (q.2.1, q.2.2) ≤ (q.1 : EReal) := Iff.rfl
/-- Every point of `perspEpigraph (zeroPerspective h)` has `0 ≤ q.2.2`. -/
theorem nonneg_of_mem_perspEpigraph_zeroPerspective [Zero E] [SMul ℝ E] {h : E → EReal}
    {q : ℝ × E × ℝ} (hq : q ∈ perspEpigraph (zeroPerspective h)) : 0 ≤ q.2.2 := by
  by_contra hneg; rw [not_le] at hneg
  rw [mem_perspEpigraph_iff, zeroPerspective_of_neg h hneg, top_le_iff] at hq
  exact EReal.coe_ne_top q.1 hq
/-- Equivalence with the `0 ≤ w`-restricted carrier for `perspEpigraph (zeroPerspective h)`. -/
theorem perspEpigraph_zeroPerspective_eq_inter_nonneg [Zero E] [SMul ℝ E] (h : E → EReal) :
    perspEpigraph (zeroPerspective h) =
      {q : ℝ × E × ℝ | 0 ≤ q.2.2 ∧ zeroPerspective h (q.2.1, q.2.2) ≤ (q.1 : EReal)} := by
  ext q; exact ⟨fun hq ↦ ⟨nonneg_of_mem_perspEpigraph_zeroPerspective hq, hq⟩, fun hq ↦ hq.2⟩
end EpigraphDefs

section ClosedPerspectiveDefs
variable {E : Type*} [Add E] [SMul ℝ E]
/-- The *closed perspective function* `h^π(x, w)` of `h : E → EReal`: equals
`(w : EReal) * h (w⁻¹ • x)` when `0 < w`, `TauCeti.recessionFun h x` when `w = 0`, and `⊤` when
`w < 0`. -/
def closedPerspective (h : E → EReal) (p : E × ℝ) : EReal :=
  if 0 < p.2 then (p.2 : EReal) * h (p.2⁻¹ • p.1)
  else if p.2 = 0 then TauCeti.recessionFun h p.1 else ⊤
/-- Defining `ite` formula of `closedPerspective`. -/
theorem closedPerspective_def (h : E → EReal) (p : E × ℝ) :
    closedPerspective h p = if 0 < p.2 then (p.2 : EReal) * h (p.2⁻¹ • p.1)
      else if p.2 = 0 then TauCeti.recessionFun h p.1 else ⊤ := (rfl)
@[simp, grind =] theorem closedPerspective_of_pos (h : E → EReal) {p : E × ℝ} (hp : 0 < p.2) :
    closedPerspective h p = (p.2 : EReal) * h (p.2⁻¹ • p.1) := by
  rw [closedPerspective_def, ite_eq_left hp]
@[simp, grind =] theorem closedPerspective_zero_right (h : E → EReal) (x : E) :
    closedPerspective h (x, 0) = TauCeti.recessionFun h x := by rw [closedPerspective_def]; simp
@[simp, grind =] theorem closedPerspective_of_neg (h : E → EReal) {p : E × ℝ} (hp : p.2 < 0) :
    closedPerspective h p = ⊤ := by
  rw [closedPerspective_def, ite_eq_right (not_lt_of_gt hp), ite_eq_right hp.ne]
/-- Every point of `perspEpigraph (closedPerspective h)` has `0 ≤ q.2.2`. -/
theorem nonneg_of_mem_perspEpigraph_closedPerspective {h : E → EReal}
    {q : ℝ × E × ℝ} (hq : q ∈ perspEpigraph (closedPerspective h)) : 0 ≤ q.2.2 := by
  by_contra hneg; rw [not_le] at hneg
  rw [mem_perspEpigraph_iff, closedPerspective_of_neg h hneg, top_le_iff] at hq
  exact EReal.coe_ne_top q.1 hq
/-- Equivalence with the `0 ≤ w`-restricted carrier for `perspEpigraph (closedPerspective h)`. -/
theorem perspEpigraph_closedPerspective_eq_inter_nonneg (h : E → EReal) :
    perspEpigraph (closedPerspective h) =
      {q : ℝ × E × ℝ | 0 ≤ q.2.2 ∧ closedPerspective h (q.2.1, q.2.2) ≤ (q.1 : EReal)} := by
  ext q; exact ⟨fun hq ↦ ⟨nonneg_of_mem_perspEpigraph_closedPerspective hq, hq⟩, fun hq ↦ hq.2⟩
end ClosedPerspectiveDefs

section ClosedPerspectiveModule
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Evaluating `closedPerspective h` at `(x, 1)` recovers `h x`. -/
@[grind =] theorem closedPerspective_one (h : E → EReal) (x : E) :
    closedPerspective h (x, 1) = h x := by rw [closedPerspective_of_pos h zero_lt_one]; simp

/-- For any proper function `h : E → EReal`, `closedPerspective h 0 = 0`. -/
theorem closedPerspective_zero {h : E → EReal} (hh : TauCeti.IsProper h) :
    closedPerspective h 0 = 0 := by
  change closedPerspective h (0, 0) = 0
  rw [closedPerspective_zero_right, TauCeti.recessionFun_zero hh]
/-- Pointwise inequality `closedPerspective h p ≤ zeroPerspective h p`. -/
theorem closedPerspective_le_zeroPerspective (h : E → EReal) (p : E × ℝ) :
    closedPerspective h p ≤ zeroPerspective h p := by
  rcases lt_trichotomy 0 p.2 with hpos | hp0 | hneg
  · rw [closedPerspective_of_pos h hpos, zeroPerspective_of_pos h hpos]
  · rcases p with ⟨x, w⟩; obtain rfl : w = 0 := hp0.symm
    rcases eq_or_ne x 0 with rfl | hx
    · rw [closedPerspective_zero_right, show ((0 : E), (0 : ℝ)) = 0 from rfl, zeroPerspective_zero,
        TauCeti.recessionFun_le_iff]
      intro y hy_top hy_bot t _; rw [smul_zero, add_zero]
      conv_lhs => rw [← EReal.coe_toReal hy_top hy_bot]
      simp
    · rw [zeroPerspective_zero_right_of_ne_zero h hx]; exact le_top
  · rw [zeroPerspective_of_neg h hneg]; exact le_top
/-- Inclusion `perspEpigraph (zeroPerspective h) ⊆ perspEpigraph (closedPerspective h)`. -/
theorem perspEpigraph_zeroPerspective_subset_closedPerspective (h : E → EReal) :
    perspEpigraph (zeroPerspective h) ⊆ perspEpigraph (closedPerspective h) :=
  fun q hq ↦ (closedPerspective_le_zeroPerspective h (q.2.1, q.2.2)).trans hq
/-- Positive homogeneity of degree `1` of `closedPerspective` for `0 < c`. -/
theorem closedPerspective_smul_of_pos (h : E → EReal) {c : ℝ} (hc : 0 < c) (p : E × ℝ) :
    closedPerspective h (c • p) = (c : EReal) * closedPerspective h p := by
  rcases p with ⟨x, w⟩; rcases lt_trichotomy 0 w with hw | rfl | hw
  · rw [closedPerspective_of_pos h (show 0 < (c • (x, w)).2 from mul_pos hc hw),
      closedPerspective_of_pos h hw]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_inv_rev, EReal.coe_mul, mul_assoc,
      ← smul_smul, inv_smul_smul₀ hc.ne']
  · change closedPerspective h (c • x, c * 0) = (c : EReal) * closedPerspective h (x, 0)
    rw [mul_zero, closedPerspective_zero_right, closedPerspective_zero_right,
      TauCeti.recessionFun_smul_of_pos hc x]
  · rw [closedPerspective_of_neg h (show (c • (x, w)).2 < 0 from mul_neg_of_pos_of_neg hc hw),
      closedPerspective_of_neg h hw, EReal.coe_mul_top_of_pos hc]
/-- If `h : E → EReal` is proper, then `closedPerspective h` is proper. -/
theorem isProper_closedPerspective {h : E → EReal} (hh : TauCeti.IsProper h) :
    TauCeti.IsProper (closedPerspective h) := by
  rw [TauCeti.isProper_iff]
  refine ⟨fun ⟨x, w⟩ ↦ ?_, ⟨0, by rw [closedPerspective_zero hh]; exact EReal.zero_ne_top⟩⟩
  rcases lt_trichotomy 0 w with hw | rfl | hw
  · rw [closedPerspective_of_pos h hw]
    exact (EReal.mul_ne_bot _ _).2 ⟨.inl (EReal.coe_ne_bot _), .inr (hh.ne_bot _),
      .inl (EReal.coe_ne_top _), .inl (EReal.coe_nonneg.2 hw.le)⟩
  · rw [closedPerspective_zero_right]; exact hh.recessionFun_ne_bot x
  · rw [closedPerspective_of_neg h hw]; exact top_ne_bot
/-- Convexity of `realEpigraph h` in `ℝ × E` is equivalent to convexity of
`{p : E × ℝ | h p.1 ≤ (p.2 : EReal)}` in `E × ℝ`. -/
theorem convex_realEpigraph_iff {h : E → EReal} :
    Convex ℝ (realEpigraph h) ↔ Convex ℝ {p : E × ℝ | h p.1 ≤ (p.2 : EReal)} :=
  ⟨fun hconv p₁ hp₁ p₂ hp₂ _ _ ha hb hab ↦ hconv (x := p₁.swap) (y := p₂.swap) hp₁ hp₂ ha hb hab,
    fun hconv q₁ hq₁ q₂ hq₂ _ _ ha hb hab ↦ hconv (x := q₁.swap) (y := q₂.swap) hq₁ hq₂ ha hb hab⟩
end ClosedPerspectiveModule

/-! ### Convex cones of `zeroPerspective` and `closedPerspective` epigraphs -/

section EpigraphCones
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]
/-- The origin `0` belongs to `perspEpigraph (zeroPerspective h)`. -/
theorem zero_mem_perspEpigraph_zeroPerspective (h : E → EReal) :
    (0 : ℝ × E × ℝ) ∈ perspEpigraph (zeroPerspective h) := by
  rw [mem_perspEpigraph_iff]; change zeroPerspective h 0 ≤ (0 : EReal); rw [zeroPerspective_zero]
/-- If `h 0 = 0`, then `(0, 0, 1)` belongs to `perspEpigraph (zeroPerspective h)`. -/
theorem unit_mem_perspEpigraph_zeroPerspective {h : E → EReal} (h0 : h 0 = 0) :
    ((0 : ℝ), (0 : E), (1 : ℝ)) ∈ perspEpigraph (zeroPerspective h) := by
  rw [mem_perspEpigraph_iff, zeroPerspective_one, h0, EReal.coe_zero]
/-- Nonnegative scalar multiples preserve `perspEpigraph (zeroPerspective h)`. -/
theorem smul_mem_perspEpigraph_zeroPerspective {h : E → EReal} {c : ℝ} (hc : 0 ≤ c)
    {q : ℝ × E × ℝ} (hq : q ∈ perspEpigraph (zeroPerspective h)) :
    c • q ∈ perspEpigraph (zeroPerspective h) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rw [zero_smul]; exact zero_mem_perspEpigraph_zeroPerspective h
  · rcases q with ⟨t, x, w⟩
    rcases eq_or_lt_of_le (nonneg_of_mem_perspEpigraph_zeroPerspective hq) with rfl | hw_pos
    · rw [mem_perspEpigraph_iff] at hq ⊢
      have hx0 : x = 0 := by
        by_contra hx; rw [zeroPerspective_zero_right_of_ne_zero h hx, top_le_iff] at hq
        exact EReal.coe_ne_top t hq
      subst hx0; change zeroPerspective h 0 ≤ (t : EReal) at hq; rw [zeroPerspective_zero] at hq
      change zeroPerspective h (c • (0 : E), c * 0) ≤ ((c * t : ℝ) : EReal)
      rw [smul_zero, mul_zero, show ((0 : E), (0 : ℝ)) = 0 from rfl, zeroPerspective_zero]
      exact EReal.coe_nonneg.2 (mul_nonneg hc_pos.le (EReal.coe_nonneg.1 hq))
    · rw [mem_perspEpigraph_iff] at hq ⊢
      change zeroPerspective h (x, w) ≤ (t : EReal) at hq
      change zeroPerspective h (c • x, c * w) ≤ ((c * t : ℝ) : EReal)
      rw [zeroPerspective_of_pos h (mul_pos hc_pos hw_pos)]
      rw [zeroPerspective_of_pos h hw_pos] at hq
      simp only [mul_inv_rev, ← smul_smul, inv_smul_smul₀ hc_pos.ne', EReal.coe_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left hq (EReal.coe_nonneg.2 hc_pos.le)

private lemma zeroPerspective_combo_zero_left {h : E → EReal} {t₁ t₂ w₂ a b : ℝ} {x₁ x₂ : E}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hq₁ : (t₁, x₁, 0) ∈ perspEpigraph (zeroPerspective h))
    (hq₂ : (t₂, x₂, w₂) ∈ perspEpigraph (zeroPerspective h)) :
    (a * t₁ + b * t₂, a • x₁ + b • x₂, a * 0 + b * w₂) ∈ perspEpigraph (zeroPerspective h) := by
  have hx₁ : x₁ = 0 := by
    by_contra hx; rw [mem_perspEpigraph_iff, zeroPerspective_zero_right_of_ne_zero h hx,
      top_le_iff] at hq₁; exact EReal.coe_ne_top t₁ hq₁
  subst hx₁; have ht₁ : 0 ≤ t₁ := by
    rw [mem_perspEpigraph_iff] at hq₁; change zeroPerspective h 0 ≤ (t₁ : EReal) at hq₁
    rw [zeroPerspective_zero] at hq₁; exact EReal.coe_nonneg.1 hq₁
  have hbq₂ := smul_mem_perspEpigraph_zeroPerspective hb hq₂
  rw [mem_perspEpigraph_iff] at hbq₂ ⊢
  change zeroPerspective h (b • x₂, b * w₂) ≤ ((b * t₂ : ℝ) : EReal) at hbq₂
  change zeroPerspective h (a • (0 : E) + b • x₂, a * 0 + b * w₂) ≤ ((a * t₁ + b * t₂ : ℝ) : EReal)
  rw [smul_zero, zero_add, mul_zero, zero_add]
  exact hbq₂.trans (EReal.coe_le_coe_iff.2 (by linarith [mul_nonneg ha ht₁]))

private lemma persp_combo_pos_pos {h : E → EReal} (hconv : Convex ℝ (realEpigraph h))
    {t₁ t₂ w₁ w₂ a b : ℝ} {x₁ x₂ : E} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h₁ : (w₁ : EReal) * h (w₁⁻¹ • x₁) ≤ (t₁ : EReal))
    (h₂ : (w₂ : EReal) * h (w₂⁻¹ • x₂) ≤ (t₂ : EReal)) :
    0 < a * w₁ + b * w₂ ∧ ((a * w₁ + b * w₂ : ℝ) : EReal) *
      h ((a * w₁ + b * w₂)⁻¹ • (a • x₁ + b • x₂)) ≤ ((a * t₁ + b * t₂ : ℝ) : EReal) := by
  have hepi := TauCeti.convex_epigraph_erealPerspective (convex_realEpigraph_iff.1 hconv)
  have hw_comb : 0 < a * w₁ + b * w₂ := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact hw₂
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hw₁) (mul_nonneg hb hw₂.le)
  have hp₁ : ((x₁, w₁), t₁) ∈ {r : (E × ℝ) × ℝ | TauCeti.erealPerspective h r.1 ≤ r.2} := by
    rw [mem_ofPred_eq, TauCeti.erealPerspective_of_pos h hw₁]; exact h₁
  have hp₂ : ((x₂, w₂), t₂) ∈ {r : (E × ℝ) × ℝ | TauCeti.erealPerspective h r.1 ≤ r.2} := by
    rw [mem_ofPred_eq, TauCeti.erealPerspective_of_pos h hw₂]; exact h₂
  have hcomb := hepi hp₁ hp₂ ha hb hab
  change TauCeti.erealPerspective h (a • x₁ + b • x₂, a * w₁ + b * w₂) ≤
    ((a * t₁ + b * t₂ : ℝ) : EReal) at hcomb
  rw [TauCeti.erealPerspective_of_pos h hw_comb] at hcomb
  exact ⟨hw_comb, hcomb⟩

/-- Convexity of `perspEpigraph (zeroPerspective h)` whenever `realEpigraph h` is convex. -/
theorem convex_perspEpigraph_zeroPerspective {h : E → EReal}
    (hconv : Convex ℝ (realEpigraph h)) : Convex ℝ (perspEpigraph (zeroPerspective h)) := by
  intro ⟨t₁, x₁, w₁⟩ hq₁ ⟨t₂, x₂, w₂⟩ hq₂ a b ha hb hab
  rcases eq_or_lt_of_le (nonneg_of_mem_perspEpigraph_zeroPerspective hq₁) with rfl | hw₁_pos
  · exact zeroPerspective_combo_zero_left ha hb hq₁ hq₂
  · rcases eq_or_lt_of_le (nonneg_of_mem_perspEpigraph_zeroPerspective hq₂) with rfl | hw₂_pos
    · simpa [add_comm] using zeroPerspective_combo_zero_left hb ha hq₂ hq₁
    · obtain ⟨hw_comb, hle⟩ := persp_combo_pos_pos hconv hw₁_pos hw₂_pos ha hb hab
        ((zeroPerspective_of_pos h (p := (x₁, w₁)) hw₁_pos) ▸ mem_perspEpigraph_iff.1 hq₁)
        ((zeroPerspective_of_pos h (p := (x₂, w₂)) hw₂_pos) ▸ mem_perspEpigraph_iff.1 hq₂)
      rw [mem_perspEpigraph_iff]
      change zeroPerspective h (a • x₁ + b • x₂, a * w₁ + b * w₂) ≤ ((a * t₁ + b * t₂ : ℝ) : EReal)
      rwa [zeroPerspective_of_pos h hw_comb]

/-- The pointed convex cone `epi(h⁺)` in `ℝ × E × ℝ` associated with a convex `realEpigraph h`. -/
def zeroPerspectiveCone (h : E → EReal) (hconv : Convex ℝ (realEpigraph h)) :
    PointedCone ℝ (ℝ × E × ℝ) where
  carrier := perspEpigraph (zeroPerspective h)
  zero_mem' := zero_mem_perspEpigraph_zeroPerspective h
  add_mem' hq₁ hq₂ := by
    simpa [smul_add, smul_smul] using smul_mem_perspEpigraph_zeroPerspective (c := 2) (by norm_num)
      (convex_perspEpigraph_zeroPerspective hconv hq₁ hq₂ (a := 2⁻¹) (b := 2⁻¹)
        (by norm_num) (by norm_num) (by norm_num))
  smul_mem' c {q} hq := smul_mem_perspEpigraph_zeroPerspective c.2 hq
@[simp, grind =] theorem coe_zeroPerspectiveCone (h : E → EReal)
    (hconv : Convex ℝ (realEpigraph h)) :
    (zeroPerspectiveCone h hconv : Set (ℝ × E × ℝ)) = perspEpigraph (zeroPerspective h) := (rfl)
@[simp, grind =] theorem mem_zeroPerspectiveCone_iff {h : E → EReal}
    {hconv : Convex ℝ (realEpigraph h)} {q : ℝ × E × ℝ} :
    q ∈ zeroPerspectiveCone h hconv ↔ q ∈ perspEpigraph (zeroPerspective h) := Iff.rfl
/-- Nonnegative scalar multiples preserve `perspEpigraph (closedPerspective h)` for proper `h`. -/
theorem smul_mem_perspEpigraph_closedPerspective {h : E → EReal} (hh : TauCeti.IsProper h)
    {c : ℝ} (hc : 0 ≤ c) {q : ℝ × E × ℝ} (hq : q ∈ perspEpigraph (closedPerspective h)) :
    c • q ∈ perspEpigraph (closedPerspective h) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rw [zero_smul, mem_perspEpigraph_iff]
    change closedPerspective h 0 ≤ (0 : EReal); rw [closedPerspective_zero hh]
  · rw [mem_perspEpigraph_iff] at hq ⊢
    change closedPerspective h (c • (q.2.1, q.2.2)) ≤ ((c * q.1 : ℝ) : EReal)
    rw [closedPerspective_smul_of_pos h hc_pos, EReal.coe_mul]
    exact mul_le_mul_of_nonneg_left hq (EReal.coe_nonneg.2 hc_pos.le)
private lemma closedPerspective_combo_pos_zero {h : E → EReal} (hh : TauCeti.IsProper h)
    {t₁ t₂ w₁ a b : ℝ} {x₁ x₂ : E} (hw₁ : 0 < w₁) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hq₁ : (t₁, x₁, w₁) ∈ perspEpigraph (closedPerspective h))
    (hq₂ : (t₂, x₂, 0) ∈ perspEpigraph (closedPerspective h)) :
    (a * t₁ + b * t₂, a • x₁ + b • x₂, a * w₁) ∈ perspEpigraph (closedPerspective h) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_mul, zero_smul, zero_add] at hab ⊢; simpa [hab] using hq₂
  · rw [mem_perspEpigraph_iff] at hq₁ hq₂ ⊢
    change closedPerspective h (x₁, w₁) ≤ (t₁ : EReal) at hq₁
    change closedPerspective h (x₂, 0) ≤ (t₂ : EReal) at hq₂
    rw [closedPerspective_of_pos h hw₁] at hq₁; rw [closedPerspective_zero_right] at hq₂
    have hw_comb : 0 < a * w₁ := mul_pos ha_pos hw₁
    change closedPerspective h (a • x₁ + b • x₂, a * w₁) ≤ ((a * t₁ + b * t₂ : ℝ) : EReal)
    rw [closedPerspective_of_pos h hw_comb]
    have hbase : (w₁⁻¹ • x₁, w₁⁻¹ * t₁) ∈ {p : E × ℝ | h p.1 ≤ (p.2 : EReal)} := by
      have hmul := mul_le_mul_of_nonneg_left hq₁ (EReal.coe_nonneg.2 (inv_pos.2 hw₁).le)
      rwa [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hw₁.ne', EReal.coe_one, one_mul,
        ← EReal.coe_mul] at hmul
    have hrec := (TauCeti.mem_recessionCone_epigraph_iff hh).2 hq₂
    have hstep := (Set.mem_recessionCone.1 hrec) _ hbase (b / (a * w₁)) (div_nonneg hb hw_comb.le)
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_ofPred_eq] at hstep
    have hvec : (a * w₁)⁻¹ • (a • x₁ + b • x₂) = w₁⁻¹ • x₁ + (b / (a * w₁)) • x₂ := by
      rw [smul_add, smul_smul, smul_smul]; congr 2 <;> field_simp [ha_pos.ne', hw₁.ne']
    rw [hvec]
    refine (mul_le_mul_of_nonneg_left hstep (EReal.coe_nonneg.2 hw_comb.le)).trans_eq ?_
    rw [← EReal.coe_mul]; congr 1; field_simp [ha_pos.ne', hw₁.ne']

/-- Convexity of `perspEpigraph (closedPerspective h)` for proper `h` with convex
`realEpigraph h`. -/
theorem convex_perspEpigraph_closedPerspective {h : E → EReal} (hh : TauCeti.IsProper h)
    (hconv : Convex ℝ (realEpigraph h)) : Convex ℝ (perspEpigraph (closedPerspective h)) := by
  have hepi_rec := TauCeti.convex_epigraph_recessionFun hh.ne_bot
  intro ⟨t₁, x₁, w₁⟩ hq₁ ⟨t₂, x₂, w₂⟩ hq₂ a b ha hb hab
  rcases eq_or_lt_of_le (nonneg_of_mem_perspEpigraph_closedPerspective hq₁) with rfl | hw₁_pos
  · rcases eq_or_lt_of_le (nonneg_of_mem_perspEpigraph_closedPerspective hq₂) with rfl | hw₂_pos
    · rw [mem_perspEpigraph_iff] at hq₁ hq₂ ⊢
      change closedPerspective h (x₁, 0) ≤ (t₁ : EReal) at hq₁
      change closedPerspective h (x₂, 0) ≤ (t₂ : EReal) at hq₂
      change closedPerspective h (a • x₁ + b • x₂, a * 0 + b * 0) ≤ ((a * t₁ + b * t₂ : ℝ) : EReal)
      rw [mul_zero, mul_zero, add_zero, closedPerspective_zero_right]
      rw [closedPerspective_zero_right] at hq₁ hq₂
      exact hepi_rec (x := (x₁, t₁)) (y := (x₂, t₂)) hq₁ hq₂ ha hb hab
    · simpa [add_comm] using
        closedPerspective_combo_pos_zero hh hw₂_pos hb ha (add_comm b a ▸ hab) hq₂ hq₁
  · rcases eq_or_lt_of_le (nonneg_of_mem_perspEpigraph_closedPerspective hq₂) with rfl | hw₂_pos
    · simpa using closedPerspective_combo_pos_zero hh hw₁_pos ha hb hab hq₁ hq₂
    · obtain ⟨hw_comb, hle⟩ := persp_combo_pos_pos hconv hw₁_pos hw₂_pos ha hb hab
        ((closedPerspective_of_pos h (p := (x₁, w₁)) hw₁_pos) ▸ mem_perspEpigraph_iff.1 hq₁)
        ((closedPerspective_of_pos h (p := (x₂, w₂)) hw₂_pos) ▸ mem_perspEpigraph_iff.1 hq₂)
      rw [mem_perspEpigraph_iff]
      change closedPerspective h (a • x₁ + b • x₂, a * w₁ + b * w₂) ≤
        ((a * t₁ + b * t₂ : ℝ) : EReal)
      rwa [closedPerspective_of_pos h hw_comb]

/-- The pointed convex cone `epi(h^π)` in `ℝ × E × ℝ` for proper `h` with convex
`realEpigraph h`. -/
def closedPerspectiveCone (h : E → EReal) (hh : TauCeti.IsProper h)
    (hconv : Convex ℝ (realEpigraph h)) : PointedCone ℝ (ℝ × E × ℝ) where
  carrier := perspEpigraph (closedPerspective h)
  zero_mem' := by
    rw [mem_perspEpigraph_iff]; change closedPerspective h 0 ≤ (0 : EReal)
    rw [closedPerspective_zero hh]
  add_mem' hq₁ hq₂ := by
    simpa [smul_add, smul_smul] using smul_mem_perspEpigraph_closedPerspective hh (c := 2)
      (by norm_num) (convex_perspEpigraph_closedPerspective hh hconv hq₁ hq₂ (a := 2⁻¹) (b := 2⁻¹)
        (by norm_num) (by norm_num) (by norm_num))
  smul_mem' c {q} hq := smul_mem_perspEpigraph_closedPerspective hh c.2 hq
@[simp, grind =] theorem coe_closedPerspectiveCone (h : E → EReal) (hh : TauCeti.IsProper h)
    (hconv : Convex ℝ (realEpigraph h)) :
    (closedPerspectiveCone h hh hconv : Set (ℝ × E × ℝ)) =
      perspEpigraph (closedPerspective h) := (rfl)
@[simp, grind =] theorem mem_closedPerspectiveCone_iff {h : E → EReal} {hh : TauCeti.IsProper h}
    {hconv : Convex ℝ (realEpigraph h)} {q : ℝ × E × ℝ} :
    q ∈ closedPerspectiveCone h hh hconv ↔ q ∈ perspEpigraph (closedPerspective h) := Iff.rfl
end EpigraphCones

/-! ### Right-hand limit, biconjugate formula, and epigraph closure on locally convex spaces -/

section LocallyConvexPerspective
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
/-- **Right-hand perspective limit at `w = 0`.** On a real locally convex topological vector space
`E`, if `h : E → EReal` is proper, lower semicontinuous, has convex real epigraph, and satisfies
`h 0 = 0`, then `(s : EReal) * h (s⁻¹ • x)` tends to `closedPerspective h (x, 0)` as `s → 0⁺`. -/
theorem tendsto_pos_mul_inv_smul_closedPerspective_zero {h : E → EReal}
    (hh : TauCeti.IsProper h) (hconv : Convex ℝ (realEpigraph h))
    (hlsc : LowerSemicontinuous h) (h0 : h 0 = 0) (x : E) :
    Tendsto (fun s : ℝ ↦ (s : EReal) * h (s⁻¹ • x)) (𝓝[>] 0) (𝓝 (closedPerspective h (x, 0))) := by
  rw [closedPerspective_zero_right]
  have hx₀ : h 0 ≠ ⊤ := by rw [h0]; exact EReal.zero_ne_top
  refine ((TauCeti.tendsto_recessionQuotient_atTop_recessionFun hh (convex_realEpigraph_iff.1 hconv)
    hlsc hx₀ x).comp tendsto_inv_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (_ : 0 < s)
  change (((s⁻¹)⁻¹ : ℝ) : EReal) * (h (0 + s⁻¹ • x) - (h 0).toReal) = (s : EReal) * h (s⁻¹ • x)
  rw [inv_inv, zero_add, h0, EReal.toReal_zero, EReal.coe_zero, sub_zero]
/-- **Support-function formula for `closedPerspective` at `w = 0`.** On a real locally convex
topological vector space `E`, for any proper, lower semicontinuous `h` with convex real epigraph,
`closedPerspective h (x, 0)` equals the support function of `dom(h⋆)` in `StrongDual ℝ E`. -/
theorem closedPerspective_zero_right_eq_sSup_strongDual {h : E → EReal}
    (hh : TauCeti.IsProper h) (hconv : Convex ℝ (realEpigraph h))
    (hlsc : LowerSemicontinuous h) (x : E) :
    closedPerspective h (x, 0) = sSup ((fun ℓ : StrongDual ℝ E ↦ (ℓ x : EReal)) ''
      {ℓ : StrongDual ℝ E | TauCeti.fenchelConjugate (topDualPairing ℝ E).flip h ℓ ≠ ⊤}) := by
  rw [closedPerspective_zero_right]
  exact TauCeti.recessionFun_eq_sSup_strongDual hh (convex_realEpigraph_iff.1 hconv) hlsc x
/-- **Biconjugate identity for `closedPerspective`.** On a real locally convex topological vector
space `E`, if `h : E → EReal` is proper, lower semicontinuous, and has convex real epigraph, then
`closedPerspective h` equals the Legendre–Fenchel biconjugate of `TauCeti.erealPerspective h`. -/
theorem closedPerspective_eq_biconjugate_erealPerspective {h : E → EReal}
    (hh : TauCeti.IsProper h) (hconv : Convex ℝ (realEpigraph h)) (hlsc : LowerSemicontinuous h) :
    closedPerspective h =
      TauCeti.fenchelConjugate (TauCeti.prodPairing (topDualPairing ℝ E).flip).flip
        (TauCeti.fenchelConjugate (TauCeti.prodPairing (topDualPairing ℝ E).flip)
          (TauCeti.erealPerspective h)) := by
  let B : E →ₗ[ℝ] StrongDual ℝ E →ₗ[ℝ] ℝ := (topDualPairing ℝ E).flip
  let P := TauCeti.prodPairing B; let hstar := TauCeti.fenchelConjugate B h
  have hbiconj : TauCeti.fenchelConjugate B.flip hstar = h :=
    TauCeti.fenchelConjugate_flip_fenchelConjugate_eq (B := B) (fun ℓ ↦ ⟨ℓ, fun _ ↦ rfl⟩)
      (convex_realEpigraph_iff.1 hconv) hlsc hh.ne_bot
  obtain ⟨x₀, hx₀⟩ := hh.exists_ne_top
  have hhstar_ne_bot : ∀ ℓ : StrongDual ℝ E, hstar ℓ ≠ ⊥ := TauCeti.fenchelConjugate_ne_bot B hx₀
  have hdom_ne : ∃ ℓ₀ : StrongDual ℝ E, hstar ℓ₀ ≠ ⊤ := by
    by_contra hemp; push Not at hemp; have h1 := (congrFun hbiconj x₀).symm
    rw [show hstar = ⊤ from funext hemp, TauCeti.fenchelConjugate_top] at h1; exact hh.ne_bot x₀ h1
  have hle_biconj : ∀ (ℓ : StrongDual ℝ E) (τ : ℝ) (x : E) (w : ℝ), hstar ℓ ≤ (-τ : ℝ) →
      ((ℓ x + w * τ : ℝ) : EReal) ≤ TauCeti.fenchelConjugate P.flip
        (TauCeti.fenchelConjugate P (TauCeti.erealPerspective h)) (x, w) := fun ℓ τ x w hle_τ ↦ by
    have hterm := TauCeti.sub_le_fenchelConjugate P.flip
      (TauCeti.fenchelConjugate P (TauCeti.erealPerspective h)) (ℓ, τ) (x, w)
    rw [TauCeti.fenchelConjugate_erealPerspective_ite B hh ℓ τ, ite_eq_left hle_τ,
      sub_zero] at hterm
    simpa [P, B, TauCeti.prodPairing_apply, mul_comm] using hterm
  ext ⟨x, w⟩; rcases lt_trichotomy 0 w with hw | rfl | hw
  · refine le_antisymm (EReal.ge_of_forall_gt_iff_ge.1 fun r hr ↦ ?_) ?_
    · rw [closedPerspective_of_pos h hw] at hr
      have hr' : ((w⁻¹ * r : ℝ) : EReal) < h (w⁻¹ • x) := by
        induction hval : h (w⁻¹ • x) with
        | bot => exact absurd hval (hh.ne_bot _)
        | top => exact EReal.coe_lt_top _
        | coe u =>
          rw [hval, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hr
          exact EReal.coe_lt_coe_iff.2 ((inv_mul_lt_iff₀ hw).2 hr)
      rw [← hbiconj, TauCeti.fenchelConjugate_apply, lt_iSup_iff] at hr'; obtain ⟨ℓ, hℓ⟩ := hr'
      have hℓ_top : hstar ℓ ≠ ⊤ := fun htop ↦ not_lt_bot (by rwa [htop, EReal.sub_top] at hℓ)
      set τ : ℝ := -(hstar ℓ).toReal
      refine le_trans (EReal.coe_le_coe_iff.2 ?_)
        (hle_biconj ℓ τ x w (by simp only [τ, neg_neg]; exact EReal.le_coe_toReal hℓ_top))
      simp only [B, LinearMap.flip_apply, topDualPairing_apply, map_smul, smul_eq_mul] at hℓ
      rw [← EReal.coe_toReal hℓ_top (hhstar_ne_bot ℓ), ← EReal.coe_sub, EReal.coe_lt_coe_iff] at hℓ
      have hmul := mul_lt_mul_of_pos_left hℓ hw
      have hsimp : w * (w⁻¹ * ℓ x - (hstar ℓ).toReal) = ℓ x + w * τ := by
        simp only [τ]; field_simp [hw.ne']; ring
      linarith [mul_inv_cancel_left₀ hw.ne' r]
    · have hle := TauCeti.fenchelConjugate_flip_fenchelConjugate_le P (TauCeti.erealPerspective h)
        (x, w)
      rwa [TauCeti.erealPerspective_of_pos h hw, ← closedPerspective_of_pos h hw] at hle
  · rw [closedPerspective_zero_right_eq_sSup_strongDual hh hconv hlsc x]
    refine le_antisymm (sSup_le fun _ ⟨ℓ, hℓ_top, hq⟩ ↦ ?_)
      (TauCeti.fenchelConjugate_le P.flip fun ⟨ℓ, τ⟩ ↦ ?_)
    · rw [← hq]; simpa [P, B] using hle_biconj ℓ (-(hstar ℓ).toReal) x 0
        (by simp only [neg_neg]; exact EReal.le_coe_toReal hℓ_top)
    · rw [TauCeti.fenchelConjugate_erealPerspective_ite B hh ℓ τ]
      by_cases hle_τ : hstar ℓ ≤ (-τ : ℝ)
      · rw [ite_eq_left hle_τ, sub_zero]
        exact le_sSup (by simpa [P, B] using (⟨ℓ, ne_top_of_le_ne_top (EReal.coe_ne_top _) hle_τ,
          rfl⟩ : _ ∈ (fun ℓ' : StrongDual ℝ E ↦ (ℓ' x : EReal)) '' {ℓ' | hstar ℓ' ≠ ⊤}))
      · rw [ite_eq_right hle_τ, EReal.sub_top]; exact bot_le
  · rw [closedPerspective_of_neg h hw]; obtain ⟨ℓ₀, hℓ₀_top⟩ := hdom_ne
    refine (top_le_iff.1 (EReal.ge_of_forall_gt_iff_ge.1 fun z _ ↦ ?_)).symm
    set τ : ℝ := min (-(hstar ℓ₀).toReal) ((z - ℓ₀ x) / w)
    have hle_τ : hstar ℓ₀ ≤ (-τ : ℝ) := (EReal.le_coe_toReal hℓ₀_top).trans
      (EReal.coe_le_coe_iff.2 (by linarith [min_le_left (-(hstar ℓ₀).toReal) ((z - ℓ₀ x) / w)]))
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) (hle_biconj ℓ₀ τ x w hle_τ)
    have hmul := mul_le_mul_of_nonpos_left
      (min_le_right (-(hstar ℓ₀).toReal) ((z - ℓ₀ x) / w)) hw.le
    rw [mul_div_cancel₀ _ hw.ne] at hmul; linarith
/-- Lower semicontinuity of `closedPerspective h` on a real locally convex topological vector
space when `h` is proper, lower semicontinuous, and has convex real epigraph. -/
theorem lowerSemicontinuous_closedPerspective {h : E → EReal} (hh : TauCeti.IsProper h)
    (hconv : Convex ℝ (realEpigraph h)) (hlsc : LowerSemicontinuous h) :
    LowerSemicontinuous (closedPerspective h) := by
  rw [closedPerspective_eq_biconjugate_erealPerspective hh hconv hlsc]
  refine TauCeti.lowerSemicontinuous_fenchelConjugate _ (fun q ↦ ?_) _
  exact ((q.1.continuous.comp continuous_fst).add
    (continuous_snd.mul (continuous_const (y := q.2)))).congr
    fun p ↦ by simp [TauCeti.prodPairing_apply, mul_comm]
/-- Closedness of `perspEpigraph (closedPerspective h)` on a real locally convex topological vector
space when `h` is proper, lower semicontinuous, and has convex real epigraph. -/
theorem isClosed_perspEpigraph_closedPerspective {h : E → EReal} (hh : TauCeti.IsProper h)
    (hconv : Convex ℝ (realEpigraph h)) (hlsc : LowerSemicontinuous h) :
    IsClosed (perspEpigraph (closedPerspective h)) :=
  (lowerSemicontinuous_closedPerspective hh hconv hlsc).isClosed_epigraph.preimage
    (continuous_snd.prodMk (continuous_coe_real_ereal.comp continuous_fst))
/-- **Epigraph closure identity `closure (epi h⁺) = epi h^π`.** On a real locally convex topological
vector space `E`, if `h : E → EReal` is proper, lower semicontinuous, and has convex real epigraph,
then `closure (perspEpigraph (zeroPerspective h)) = perspEpigraph (closedPerspective h)`. -/
theorem closure_perspEpigraph_zeroPerspective_eq {h : E → EReal} (hh : TauCeti.IsProper h)
    (hconv : Convex ℝ (realEpigraph h)) (hlsc : LowerSemicontinuous h) :
    closure (perspEpigraph (zeroPerspective h)) = perspEpigraph (closedPerspective h) := by
  refine Subset.antisymm (closure_minimal (perspEpigraph_zeroPerspective_subset_closedPerspective h)
    (isClosed_perspEpigraph_closedPerspective hh hconv hlsc)) ?_
  rintro ⟨t, x, w⟩ hq
  rcases eq_or_lt_of_le (nonneg_of_mem_perspEpigraph_closedPerspective hq) with rfl | hw_pos
  · rw [mem_perspEpigraph_iff] at hq
    change closedPerspective h (x, 0) ≤ (t : EReal) at hq; rw [closedPerspective_zero_right] at hq
    obtain ⟨x₀, hx₀⟩ := hh.exists_ne_top
    have hrec := (TauCeti.mem_recessionCone_epigraph_iff hh).2 hq
    have hlim : Tendsto (fun ε : ℝ ↦ (t + ε * (h x₀).toReal, x + ε • x₀, ε))
        (𝓝[>] (0 : ℝ)) (𝓝 (t, x, 0)) := by
      have hcont : Continuous (fun ε : ℝ ↦ (t + ε * (h x₀).toReal, x + ε • x₀, ε)) :=
        (continuous_const.add (continuous_id.mul continuous_const)).prodMk
          ((continuous_const.add (continuous_id.smul continuous_const)).prodMk continuous_id)
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim ?_; filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hstep := (Set.mem_recessionCone.1 hrec) _
      (show (x₀, (h x₀).toReal) ∈ {p : E × ℝ | h p.1 ≤ (p.2 : EReal)} from EReal.le_coe_toReal hx₀)
      ε⁻¹ (inv_pos.2 hε).le
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_ofPred_eq] at hstep
    rw [mem_perspEpigraph_iff]
    change zeroPerspective h (x + ε • x₀, ε) ≤ ((t + ε * (h x₀).toReal : ℝ) : EReal)
    rw [zeroPerspective_of_pos h hε,
      show ε⁻¹ • (x + ε • x₀) = x₀ + ε⁻¹ • x by rw [smul_add, inv_smul_smul₀ hε.ne', add_comm]]
    refine (mul_le_mul_of_nonneg_left hstep (EReal.coe_nonneg.2 hε.le)).trans_eq ?_
    rw [← EReal.coe_mul]; congr 1; field_simp [hε.ne']; ring
  · apply subset_closure; rw [mem_perspEpigraph_iff] at hq ⊢
    change closedPerspective h (x, w) ≤ (t : EReal) at hq
    change zeroPerspective h (x, w) ≤ (t : EReal)
    rwa [zeroPerspective_of_pos h hw_pos, ← closedPerspective_of_pos h hw_pos]
end LocallyConvexPerspective

/-! ### Line-free pointedness, univariate nonlinearity, and conic representation -/

section PointednessAndLinearity
/-- **Pointedness of `perspEpigraph (closedPerspective h)`.** For any proper `h : E → EReal` whose
`realEpigraph h` contains no affine line, `perspEpigraph (closedPerspective h)` contains no nonzero
opposite pair `(q, -q)`. -/
theorem pointed_perspEpigraph_closedPerspective {E : Type*} [AddCommGroup E] [Module ℝ E]
    {h : E → EReal} (hh : TauCeti.IsProper h)
    (hnoline : ¬ ∃ q d : ℝ × E, d ≠ 0 ∧ ∀ γ : ℝ, q + γ • d ∈ realEpigraph h)
    {q : ℝ × E × ℝ} (hq : q ∈ perspEpigraph (closedPerspective h))
    (hneg : -q ∈ perspEpigraph (closedPerspective h)) : q = 0 := by
  rcases q with ⟨t, x, w⟩
  have hw_nonpos : w ≤ 0 := by simpa using nonneg_of_mem_perspEpigraph_closedPerspective hneg
  obtain rfl : w = 0 := le_antisymm hw_nonpos (nonneg_of_mem_perspEpigraph_closedPerspective hq)
  rw [mem_perspEpigraph_iff] at hq
  change closedPerspective h (x, 0) ≤ (t : EReal) at hq; rw [closedPerspective_zero_right] at hq
  have hneg' : TauCeti.recessionFun h (-x) ≤ ((-t : ℝ) : EReal) := by
    simpa [mem_perspEpigraph_iff] using hneg
  have hrec_pos := (TauCeti.mem_recessionCone_epigraph_iff hh).2 hq
  have hrec_neg := (TauCeti.mem_recessionCone_epigraph_iff hh).2 hneg'
  obtain ⟨x₀, hx₀⟩ := hh.exists_ne_top
  have hbase : (x₀, (h x₀).toReal) ∈ {p : E × ℝ | h p.1 ≤ (p.2 : EReal)} := EReal.le_coe_toReal hx₀
  by_contra hq_ne
  have hd_ne : ((t, x) : ℝ × E) ≠ 0 := fun htx ↦ by
    injection htx with ht0 hx0; exact hq_ne (by simp [ht0, hx0])
  refine hnoline ⟨((h x₀).toReal, x₀), (t, x), hd_ne, fun γ ↦ ?_⟩
  rcases le_or_gt 0 γ with hγ | hγ
  · simpa [mem_realEpigraph_iff] using (Set.mem_recessionCone.1 hrec_pos) _ hbase γ hγ
  · simpa [mem_realEpigraph_iff, neg_smul, smul_neg] using
      (Set.mem_recessionCone.1 hrec_neg) _ hbase (-γ) (neg_nonneg.2 hγ.le)
/-- Predicate expressing that `h : ℝ → EReal` is a real-valued linear function `x ↦ c * x`. -/
def IsLinearEReal (h : ℝ → EReal) : Prop := ∃ c : ℝ, ∀ x : ℝ, h x = ((c * x : ℝ) : EReal)
/-- Defining formula of `IsLinearEReal`. -/
theorem isLinearEReal_def (h : ℝ → EReal) :
    IsLinearEReal h = (∃ c : ℝ, ∀ x : ℝ, h x = ((c * x : ℝ) : EReal)) := (rfl)
@[simp, grind =] theorem isLinearEReal_iff {h : ℝ → EReal} :
    IsLinearEReal h ↔ ∃ c : ℝ, ∀ x : ℝ, h x = ((c * x : ℝ) : EReal) := Iff.rfl
/-- For a proper univariate function `h : ℝ → EReal` with convex `realEpigraph h` and `h 0 = 0`,
`realEpigraph h` contains an affine line if and only if `IsLinearEReal h`. -/
theorem exists_line_realEpigraph_iff_isLinearEReal {h : ℝ → EReal}
    (hh : TauCeti.IsProper h) (hconv : Convex ℝ (realEpigraph h)) (h0 : h 0 = 0) :
    (∃ q d : ℝ × ℝ, d ≠ 0 ∧ ∀ γ : ℝ, q + γ • d ∈ realEpigraph h) ↔ IsLinearEReal h := by
  constructor
  · rintro ⟨⟨t₀, x₀⟩, ⟨dt, dx⟩, hd_ne, hline⟩; by_cases hdx : dx = 0
    · subst hdx; have hdt : dt ≠ 0 := fun hdt0 ↦ hd_ne (Prod.ext hdt0 rfl)
      have hle_all : ∀ r : ℝ, h x₀ ≤ (r : EReal) := fun r ↦ by
        simpa [mem_realEpigraph_iff, div_mul_cancel₀ _ hdt] using hline ((r - t₀) / dt)
      exfalso; induction hx₀ : h x₀ with
      | bot => exact hh.ne_bot x₀ hx₀
      | top => have htop := hle_all 0; rw [hx₀, top_le_iff] at htop; exact EReal.coe_ne_top 0 htop
      | coe s => have hs := hle_all (s - 1); rw [hx₀, EReal.coe_le_coe_iff] at hs; linarith
    · set c : ℝ := dt / dx; set M : ℝ := t₀ - c * x₀
      have hbound : ∀ x : ℝ, h x ≤ ((c * x + M : ℝ) : EReal) := fun x ↦ by
        have hγ := hline ((x - x₀) / dx)
        simp only [mem_realEpigraph_iff, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
          div_mul_cancel₀ _ hdx, add_sub_cancel] at hγ
        refine hγ.trans_eq ?_; congr 1; simp only [c, M]; field_simp [hdx]; ring
      have hne_top : ∀ x : ℝ, h x ≠ ⊤ := fun x ↦
        ne_top_of_le_ne_top (EReal.coe_ne_top _) (hbound x)
      have hconv_real := TauCeti.convexOn_toReal (convex_realEpigraph_iff.1 hconv) hh.ne_bot
      let φ : ℝ → ℝ := fun x ↦ (h x).toReal - c * x
      have hφ0 : φ 0 = 0 := by simp [φ, h0]
      have hφ_le : ∀ x : ℝ, φ x ≤ M := fun x ↦ by
        have hx := hbound x
        rw [← EReal.coe_toReal (hne_top x) (hh.ne_bot x), EReal.coe_le_coe_iff] at hx; linarith
      have hM_nonneg : 0 ≤ M := by linarith [hφ_le 0]
      have hφ_conv : ∀ {x y a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
          φ (a * x + b * y) ≤ a * φ x + b * φ y := fun {x y _ _} ha hb hab ↦ by
        have hg := hconv_real.2 (hne_top x) (hne_top y) ha hb hab
        simp only [smul_eq_mul] at hg; simp only [φ]; linarith
      have hφ_nonpos : ∀ x : ℝ, φ x ≤ 0 := fun x ↦ by
        by_contra hx_pos; rw [not_le] at hx_pos
        set ε : ℝ := min (2⁻¹ : ℝ) (φ x / (2 * (M + 1)))
        have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hx_pos (by linarith))
        have hε_lt : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
        have hstep := hφ_conv (x := 0) (y := x / ε) (a := 1 - ε) (b := ε)
          (by linarith) hε_pos.le (sub_add_cancel 1 ε)
        rw [mul_zero, zero_add, mul_div_cancel₀ x hε_pos.ne', hφ0, mul_zero, zero_add] at hstep
        have h1 : ε * φ (x / ε) ≤ ε * M := mul_le_mul_of_nonneg_left (hφ_le (x / ε)) hε_pos.le
        have h2 : ε * M ≤ ε * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) hε_pos.le
        have h3 : ε * (M + 1) ≤ φ x / 2 :=
          (mul_le_mul_of_nonneg_right (min_le_right (2⁻¹ : ℝ) (φ x / (2 * (M + 1))))
            (by linarith)).trans_eq (by field_simp [show M + 1 ≠ 0 by linarith])
        linarith
      refine ⟨c, fun x ↦ ?_⟩
      have hmid := hφ_conv (x := x) (y := -x) (a := 2⁻¹) (b := 2⁻¹)
        (by norm_num) (by norm_num) (by norm_num)
      rw [show (2⁻¹ : ℝ) * x + 2⁻¹ * (-x) = 0 by ring, hφ0] at hmid
      have hφ_eq : (h x).toReal = c * x := by
        linarith [hφ_nonpos x, hφ_nonpos (-x), show φ x = (h x).toReal - c * x from rfl,
          show φ (-x) = (h (-x)).toReal - c * (-x) from rfl]
      rw [← EReal.coe_toReal (hne_top x) (hh.ne_bot x), hφ_eq]
  · rintro ⟨c, hc⟩
    exact ⟨(0, 0), (c, 1), by simp, fun γ ↦ by simp [mem_realEpigraph_iff, hc, mul_comm]⟩
/-- For a nonlinear (`¬ IsLinearEReal h`), proper, convex univariate function `h : ℝ → EReal`
with `h 0 = 0`, `perspEpigraph (closedPerspective h)` is pointed. -/
theorem pointed_perspEpigraph_closedPerspective_of_not_isLinearEReal {h : ℝ → EReal}
    (hh : TauCeti.IsProper h) (hconv : Convex ℝ (realEpigraph h)) (h0 : h 0 = 0)
    (hnonlin : ¬ IsLinearEReal h) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ perspEpigraph (closedPerspective h))
    (hneg : -q ∈ perspEpigraph (closedPerspective h)) : q = 0 :=
  pointed_perspEpigraph_closedPerspective hh
    ((exists_line_realEpigraph_iff_isLinearEReal hh hconv h0).not.2 hnonlin) hq hneg
/-- In a pointed `perspEpigraph (closedPerspective h)`, any finite family summing to `0` vanishes
identically. -/
theorem eq_zero_of_sum_eq_zero_of_mem_perspEpigraph_closedPerspective
    {ι E : Type*} [AddCommGroup E] [Module ℝ E] {h : E → EReal}
    (hh : TauCeti.IsProper h) (hconv : Convex ℝ (realEpigraph h))
    (hnoline : ¬ ∃ q d : ℝ × E, d ≠ 0 ∧ ∀ γ : ℝ, q + γ • d ∈ realEpigraph h)
    {I : Finset ι} {q : ι → ℝ × E × ℝ}
    (hq : ∀ i ∈ I, q i ∈ perspEpigraph (closedPerspective h))
    (hsum : ∑ i ∈ I, q i = 0) {j : ι} (hj : j ∈ I) : q j = 0 := by
  classical
  have hneg_eq : -q j = ∑ i ∈ I.erase j, q i := by
    have hsplit := Finset.add_sum_erase I q hj; rw [hsum] at hsplit
    exact neg_eq_iff_add_eq_zero.2 (add_comm (q j) _ ▸ hsplit)
  have hneg_mem : -q j ∈ perspEpigraph (closedPerspective h) := by
    rw [hneg_eq, ← mem_closedPerspectiveCone_iff (hh := hh) (hconv := hconv)]
    exact Submodule.sum_mem (closedPerspectiveCone h hh hconv) fun i hi ↦
      hq i (Finset.mem_of_mem_erase hi)
  exact pointed_perspEpigraph_closedPerspective hh hnoline (hq j hj) hneg_mem
end PointednessAndLinearity

section ConicRepresentation
/-- **Ben-Tal–Nemirovski conic representation of `perspEpigraph (closedPerspective h)`.**
If `h : E → EReal` is proper and its real epigraph admits a conic representation
`realEpigraph h = {q | ∃ u : U, Ht q.1 + Hx q.2 + Hu u + H0 ∈ H}` over a closed convex cone `H` in
a real normed space `Y` and a finite-dimensional auxiliary space `U` satisfying the recession guard
`∀ u, Hu u ∈ H → Hu u = 0`, then `perspEpigraph (closedPerspective h)` admits the homogenized
conic representation `{q | 0 ≤ q.2.2 ∧ ∃ u : U, Ht q.1 + Hx q.2.1 + Hu u + q.2.2 • H0 ∈ H}`. -/
theorem perspEpigraph_closedPerspective_conic_repr
    {E U Y : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {H : PointedCone ℝ Y} (hH_closed : IsClosed (H : Set Y))
    {Ht : ℝ →ₗ[ℝ] Y} {Hx : E →ₗ[ℝ] Y} {Hu : U →ₗ[ℝ] Y} {H0 : Y}
    {h : E → EReal} (hh : TauCeti.IsProper h)
    (hepi : realEpigraph h = {q : ℝ × E | ∃ u : U, Ht q.1 + Hx q.2 + Hu u + H0 ∈ H})
    (hHu : ∀ u : U, Hu u ∈ H → Hu u = 0) :
    perspEpigraph (closedPerspective h) =
      {q : ℝ × E × ℝ | 0 ≤ q.2.2 ∧ ∃ u : U, Ht q.1 + Hx q.2.1 + Hu u + q.2.2 • H0 ∈ H} := by
  ext ⟨t, x, w⟩; constructor
  · intro hq; have hw : 0 ≤ w := nonneg_of_mem_perspEpigraph_closedPerspective hq; refine ⟨hw, ?_⟩
    rcases eq_or_lt_of_le hw with rfl | hw_pos
    · rw [mem_perspEpigraph_iff] at hq
      change closedPerspective h (x, 0) ≤ (t : EReal) at hq; rw [closedPerspective_zero_right] at hq
      have hrec := (TauCeti.mem_recessionCone_epigraph_iff hh).2 hq
      obtain ⟨x₀, hx₀⟩ := hh.exists_ne_top
      have hx₀_mem : (x₀, (h x₀).toReal) ∈ {p : E × ℝ | h p.1 ≤ (p.2 : EReal)} :=
        EReal.le_coe_toReal hx₀
      let H₀' : Y := Ht (h x₀).toReal + Hx x₀ + H0
      let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
      have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ inv_pos.2 (by positivity)
      have hε_tendsto : Tendsto ε atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hex_u : ∀ n : ℕ, ∃ u : U, Ht t + Hx x + Hu u + ε n • H₀' ∈ H := fun n ↦ by
        have hstep := (Set.mem_recessionCone.1 hrec) _ hx₀_mem ((n : ℝ) + 1) (by positivity)
        simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_ofPred_eq] at hstep
        have hmem_epi : ((h x₀).toReal + ((n : ℝ) + 1) * t, x₀ + ((n : ℝ) + 1) • x) ∈
            realEpigraph h := hstep
        rw [hepi, mem_ofPred_eq] at hmem_epi; obtain ⟨u', hu'⟩ := hmem_epi; refine ⟨ε n • u', ?_⟩
        have hscaled := PointedCone.smul_mem H (hε_pos n).le hu'
        have hn_ne : (n : ℝ) + 1 ≠ 0 := by positivity
        have heq : ε n • (Ht ((h x₀).toReal + ((n : ℝ) + 1) * t) +
              Hx (x₀ + ((n : ℝ) + 1) • x) + Hu u' + H0) =
            Ht t + Hx x + Hu (ε n • u') + ε n • H₀' := by
          simp only [ε, H₀', map_add, smul_add, ← map_smul Ht, ← map_smul Hx, ← map_smul Hu,
            smul_eq_mul, smul_smul, inv_mul_cancel_left₀ hn_ne, inv_mul_cancel₀ hn_ne, one_smul]
          abel
        rwa [← heq]
      choose useq huseq using hex_u
      let V : Submodule ℝ Y := LinearMap.range Hu
      have : FiniteDimensional ℝ V := LinearMap.finiteDimensional_range Hu
      let v : ℕ → V := fun n ↦ ⟨Hu (useq n), ⟨useq n, rfl⟩⟩
      by_cases hbdd : ∃ R : ℝ, ∃ᶠ n in atTop, ‖v n‖ ≤ R
      · obtain ⟨R, hfreq⟩ := hbdd
        obtain ⟨v₀, -, φ, hφ_mono, hφ_lim⟩ := (isCompact_closedBall (0 : V) R).tendsto_subseq'
          (hfreq.mono fun n hn ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hn)
        obtain ⟨u₀, hu₀⟩ := v₀.2; refine ⟨u₀, ?_⟩; rw [zero_smul, add_zero, hu₀]
        have hlim_Y : Tendsto (fun k : ℕ ↦ Ht t + Hx x + (v (φ k) : Y) + ε (φ k) • H₀')
            atTop (𝓝 (Ht t + Hx x + (v₀ : Y) + (0 : ℝ) • H₀')) :=
          ((tendsto_const_nhds.add (continuous_subtype_val.tendsto v₀ |>.comp hφ_lim)).add
            ((hε_tendsto.comp hφ_mono.tendsto_atTop).smul tendsto_const_nhds))
        rw [zero_smul, add_zero] at hlim_Y
        exact hH_closed.mem_of_tendsto hlim_Y (Eventually.of_forall fun k ↦ huseq (φ k))
      · exfalso; push Not at hbdd
        have hv_inv_zero : Tendsto (fun n : ℕ ↦ ‖v n‖⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_atTop.2 fun b ↦ (hbdd b).mono fun _ hn ↦ hn.le)
        let wseq : ℕ → V := fun n ↦ ‖v n‖⁻¹ • v n
        have hw_mem : ∀ᶠ n in atTop, wseq n ∈ Metric.sphere (0 : V) 1 := by
          filter_upwards [hbdd 0] with n hn; rw [Metric.mem_sphere, dist_zero_right]
          change ‖‖v n‖⁻¹ • v n‖ = 1
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)), inv_mul_cancel₀ hn.ne']
        obtain ⟨w₀, hw₀_sphere, φ, hφ_mono, hφ_lim⟩ :=
          (isCompact_sphere (0 : V) 1).tendsto_subseq' hw_mem.frequently
        have hw₀_norm : ‖(w₀ : Y)‖ = 1 := by
          simpa [Metric.mem_sphere, dist_zero_right] using hw₀_sphere
        have hlim_Y : Tendsto (fun k : ℕ ↦
            ‖v (φ k)‖⁻¹ • (Ht t + Hx x + ε (φ k) • H₀') + (wseq (φ k) : Y))
            atTop (𝓝 ((0 : ℝ) • (Ht t + Hx x + (0 : ℝ) • H₀') + (w₀ : Y))) :=
          ((hv_inv_zero.comp hφ_mono.tendsto_atTop).smul (tendsto_const_nhds.add
            ((hε_tendsto.comp hφ_mono.tendsto_atTop).smul tendsto_const_nhds))).add
            (continuous_subtype_val.tendsto w₀ |>.comp hφ_lim)
        simp only [zero_smul, zero_add] at hlim_Y
        have hw₀_H : (w₀ : Y) ∈ H := by
          refine hH_closed.mem_of_tendsto hlim_Y (Eventually.of_forall fun k ↦ ?_)
          have hscaled := PointedCone.smul_mem H (inv_nonneg.2 (norm_nonneg (v (φ k))))
            (huseq (φ k))
          have heq : ‖v (φ k)‖⁻¹ • (Ht t + Hx x + Hu (useq (φ k)) + ε (φ k) • H₀') =
              ‖v (φ k)‖⁻¹ • (Ht t + Hx x + ε (φ k) • H₀') + (wseq (φ k) : Y) := by
            simp only [wseq, v, Submodule.coe_smul_of_tower, smul_add]; abel
          rwa [← heq]
        obtain ⟨u₁, hu₁⟩ := w₀.2
        rw [← hu₁, hHu u₁ (hu₁.symm ▸ hw₀_H), norm_zero] at hw₀_norm; exact zero_ne_one hw₀_norm
    · rw [mem_perspEpigraph_iff] at hq
      change closedPerspective h (x, w) ≤ (t : EReal) at hq
      rw [closedPerspective_of_pos h hw_pos] at hq
      have hmem_epi : (w⁻¹ * t, w⁻¹ • x) ∈ realEpigraph h := by
        rw [mem_realEpigraph_iff]
        have hmul := mul_le_mul_of_nonneg_left hq (EReal.coe_nonneg.2 (inv_pos.2 hw_pos).le)
        rwa [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hw_pos.ne', EReal.coe_one, one_mul,
          ← EReal.coe_mul] at hmul
      rw [hepi, mem_ofPred_eq] at hmem_epi; obtain ⟨u₀, hu₀⟩ := hmem_epi; refine ⟨w • u₀, ?_⟩
      have hscaled := PointedCone.smul_mem H hw_pos.le hu₀
      have heq : w • (Ht (w⁻¹ * t) + Hx (w⁻¹ • x) + Hu u₀ + H0) =
          Ht t + Hx x + Hu (w • u₀) + w • H0 := by
        simp only [smul_add, ← map_smul (Ht), ← map_smul (Hx), ← map_smul (Hu), smul_eq_mul,
          smul_smul, mul_inv_cancel_left₀ hw_pos.ne', mul_inv_cancel₀ hw_pos.ne', one_smul]
      rwa [← heq]
  · rintro ⟨hw, u, hu⟩; rcases eq_or_lt_of_le hw with rfl | hw_pos
    · rw [zero_smul, add_zero] at hu; rw [mem_perspEpigraph_iff]
      change closedPerspective h (x, 0) ≤ (t : EReal); rw [closedPerspective_zero_right]
      refine (TauCeti.mem_recessionCone_epigraph_iff hh).1 (Set.mem_recessionCone.2 ?_)
      rintro ⟨x₁, t₁⟩ hxt₁ s hs; have hmem₁ : (t₁, x₁) ∈ realEpigraph h := hxt₁
      rw [hepi, mem_ofPred_eq] at hmem₁; obtain ⟨u₁, hu₁⟩ := hmem₁
      have hcomb : Ht (t₁ + s * t) + Hx (x₁ + s • x) + Hu (u₁ + s • u) + H0 ∈ H := by
        have hsum := H.add_mem hu₁ (PointedCone.smul_mem H hs hu)
        have heq : (Ht t₁ + Hx x₁ + Hu u₁ + H0) + s • (Ht t + Hx x + Hu u) =
            Ht (t₁ + s * t) + Hx (x₁ + s • x) + Hu (u₁ + s • u) + H0 := by
          rw [show s * t = s • t from rfl, map_add, map_smul, map_add, map_smul, map_add, map_smul,
            smul_add, smul_add]; abel
        rwa [← heq]
      change (t₁ + s * t, x₁ + s • x) ∈ realEpigraph h; rw [hepi]; exact ⟨u₁ + s • u, hcomb⟩
    · rw [mem_perspEpigraph_iff]; change closedPerspective h (x, w) ≤ (t : EReal)
      rw [closedPerspective_of_pos h hw_pos]
      have hscaled := PointedCone.smul_mem H (inv_pos.2 hw_pos).le hu
      have hmem_epi : (w⁻¹ * t, w⁻¹ • x) ∈ realEpigraph h := by
        rw [hepi]; refine ⟨w⁻¹ • u, ?_⟩
        have heq : w⁻¹ • (Ht t + Hx x + Hu u + w • H0) =
            Ht (w⁻¹ * t) + Hx (w⁻¹ • x) + Hu (w⁻¹ • u) + H0 := by
          simp only [smul_add, ← map_smul (Ht), ← map_smul (Hx), ← map_smul (Hu), smul_eq_mul,
            smul_smul, inv_mul_cancel₀ hw_pos.ne', one_smul]
        rwa [← heq]
      rw [mem_realEpigraph_iff] at hmem_epi
      refine (mul_le_mul_of_nonneg_left hmem_epi (EReal.coe_nonneg.2 hw_pos.le)).trans_eq ?_
      rw [← EReal.coe_mul, mul_inv_cancel_left₀ hw_pos.ne']
end ConicRepresentation


/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses
private lemma convex_realEpigraph_norm {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    Convex ℝ (realEpigraph fun x : E ↦ (‖x‖ : EReal)) := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb _
  simp only [mem_realEpigraph_iff, EReal.coe_le_coe_iff, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
    Prod.smul_snd, smul_eq_mul] at hq₁ hq₂ ⊢
  exact (norm_add_le _ _).trans (by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]; nlinarith)
/-- **Non-closedness witness for `perspEpigraph (zeroPerspective h)` on `Fin 2 → ℝ`.**
For `h(x) = ‖x‖`, `h` is proper, lower semicontinuous, convex, and vanishes at `0`, yet
`perspEpigraph (zeroPerspective h)` is not closed in `ℝ × (Fin 2 → ℝ) × ℝ`. -/
theorem exists_perspEpigraph_zeroPerspective_not_isClosed :
    ∃ h : (Fin 2 → ℝ) → EReal,
      TauCeti.IsProper h ∧ LowerSemicontinuous h ∧ Convex ℝ (realEpigraph h) ∧ h 0 = 0 ∧
        ¬ IsClosed (perspEpigraph (zeroPerspective h)) := by
  let h : (Fin 2 → ℝ) → EReal := fun x ↦ (‖x‖ : EReal)
  have hh : TauCeti.IsProper h := TauCeti.isProper_coe (fun x : Fin 2 → ℝ ↦ ‖x‖)
  have hlsc : LowerSemicontinuous h :=
    (continuous_coe_real_ereal.comp continuous_norm).lowerSemicontinuous
  refine ⟨h, hh, hlsc, convex_realEpigraph_norm, by simp [h], fun hcl ↦ ?_⟩
  let e₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have he₀_ne : e₀ ≠ 0 := fun heq ↦ (one_ne_zero (α := ℝ)) (by simpa [e₀] using congrFun heq 0)
  have hmem_cl : (‖e₀‖, e₀, (0 : ℝ)) ∈ perspEpigraph (closedPerspective h) := by
    rw [mem_perspEpigraph_iff]; change closedPerspective h (e₀, 0) ≤ (‖e₀‖ : EReal)
    rw [closedPerspective_zero_right, TauCeti.recessionFun_norm]
  rw [← closure_perspEpigraph_zeroPerspective_eq hh convex_realEpigraph_norm hlsc, hcl.closure_eq,
    mem_perspEpigraph_iff] at hmem_cl
  change zeroPerspective h (e₀, 0) ≤ (‖e₀‖ : EReal) at hmem_cl
  rw [zeroPerspective_zero_right_of_ne_zero h he₀_ne, top_le_iff] at hmem_cl
  exact EReal.coe_ne_top _ hmem_cl
/-- **Pointedness vs non-pointedness witness on `ℝ`.** Both `‖x‖` and `‖x‖ ^ 2` are nonlinear and
yield pointed closed-perspective cones (with finite vs infinite boundary slope at `w = 0`), whereas
the linear function `x ↦ x` yields a non-pointed closed-perspective cone containing `±(1, 1, 0)`. -/
theorem exists_pointed_and_not_pointed_closedPerspective :
    ∃ h_abs h_sq h_lin : ℝ → EReal,
      TauCeti.IsProper h_abs ∧ TauCeti.IsProper h_sq ∧ TauCeti.IsProper h_lin ∧
      ¬ IsLinearEReal h_abs ∧ ¬ IsLinearEReal h_sq ∧ IsLinearEReal h_lin ∧
      closedPerspective h_abs (1, 0) = 1 ∧ closedPerspective h_sq (1, 0) = ⊤ ∧
      (∀ q, q ∈ perspEpigraph (closedPerspective h_abs) →
        -q ∈ perspEpigraph (closedPerspective h_abs) → q = 0) ∧
      (∀ q, q ∈ perspEpigraph (closedPerspective h_sq) →
        -q ∈ perspEpigraph (closedPerspective h_sq) → q = 0) ∧
      ∃ q : ℝ × ℝ × ℝ, q ≠ 0 ∧ q ∈ perspEpigraph (closedPerspective h_lin) ∧
        -q ∈ perspEpigraph (closedPerspective h_lin) := by
  let h_abs : ℝ → EReal := fun x ↦ (‖x‖ : EReal)
  let h_sq : ℝ → EReal := fun x ↦ ((‖x‖ ^ 2 : ℝ) : EReal)
  let h_lin : ℝ → EReal := fun x ↦ ((1 * x : ℝ) : EReal)
  have hconv_sq : Convex ℝ (realEpigraph h_sq) := by
    intro q₁ hq₁ q₂ hq₂ a b ha hb hab
    simp only [mem_realEpigraph_iff, h_sq, Real.norm_eq_abs, sq_abs, EReal.coe_le_coe_iff,
      Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hq₁ hq₂ ⊢
    have hdiff : 0 ≤ a * b * (q₁.2 - q₂.2) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have hid : (a * q₁.2 + b * q₂.2) ^ 2 + a * b * (q₁.2 - q₂.2) ^ 2 =
        (a + b) * (a * q₁.2 ^ 2 + b * q₂.2 ^ 2) := by ring
    rw [hab, one_mul] at hid
    linarith [mul_le_mul_of_nonneg_left hq₁ ha, mul_le_mul_of_nonneg_left hq₂ hb]
  have hnonlin_abs : ¬ IsLinearEReal h_abs := by
    rintro ⟨c, hc⟩; have h1 := hc 1; have hm1 := hc (-1)
    simp only [h_abs, Real.norm_eq_abs, abs_one, abs_neg, EReal.coe_eq_coe_iff] at h1 hm1; linarith
  have hnonlin_sq : ¬ IsLinearEReal h_sq := by
    rintro ⟨c, hc⟩; have h1 := hc 1; have hm1 := hc (-1)
    simp only [h_sq, Real.norm_eq_abs, abs_one, abs_neg, one_pow, EReal.coe_eq_coe_iff] at h1 hm1
    linarith
  have hrec_lin : ∀ d : ℝ, TauCeti.recessionFun h_lin d = (d : EReal) := fun d ↦ by
    refine le_antisymm ?_ ?_
    · rw [TauCeti.recessionFun_le_iff]; intro x _ _ t ht
      simp only [h_lin, one_mul, smul_eq_mul, EReal.toReal_coe, ← EReal.coe_sub, ← EReal.coe_mul,
        EReal.coe_le_coe_iff]
      field_simp [ht.ne']; ring_nf; exact le_rfl
    · simpa [h_lin] using TauCeti.mul_sub_toReal_le_recessionFun (f := h_lin) (x := 0) (d := d)
        (EReal.coe_ne_top _) (EReal.coe_ne_bot _) zero_lt_one
  refine ⟨h_abs, h_sq, h_lin, TauCeti.isProper_coe _, TauCeti.isProper_coe _,
    TauCeti.isProper_coe _, hnonlin_abs, hnonlin_sq, ⟨1, fun _ ↦ rfl⟩, ?_, ?_,
    fun q ↦ pointed_perspEpigraph_closedPerspective_of_not_isLinearEReal (TauCeti.isProper_coe _)
      convex_realEpigraph_norm (by simp) hnonlin_abs,
    fun q ↦ pointed_perspEpigraph_closedPerspective_of_not_isLinearEReal (TauCeti.isProper_coe _)
      hconv_sq (by simp) hnonlin_sq, (1, 1, 0), by simp, ?_, ?_⟩
  · rw [closedPerspective_zero_right, TauCeti.recessionFun_norm, norm_one, EReal.coe_one]
  · rw [closedPerspective_zero_right]; exact TauCeti.recessionFun_norm_sq_of_ne_zero one_ne_zero
  · rw [mem_perspEpigraph_iff]; change closedPerspective h_lin (1, 0) ≤ ((1 : ℝ) : EReal)
    rw [closedPerspective_zero_right, hrec_lin]
  · rw [show -((1 : ℝ), (1 : ℝ), (0 : ℝ)) = (-1, -1, 0) by ext <;> simp, mem_perspEpigraph_iff]
    change closedPerspective h_lin (-1, 0) ≤ ((-1 : ℝ) : EReal)
    rw [closedPerspective_zero_right, hrec_lin]

/-- **Positive joint-hypothesis witness for `perspEpigraph_closedPerspective_conic_repr`.**
With `h(x) = |x - 1|`, `U = ℝ`, `Y = ℝ × ℝ × ℝ`, the closed nonnegative orthant `H`, nontrivial
auxiliary map `Hu u = (-u, u, u)`, and nonzero shift `H0 = (0, 1, -1)`, all hypotheses of the
homogenized Ben-Tal–Nemirovski conic representation theorem hold simultaneously and yield its
exact epigraph identity. -/
theorem exists_perspEpigraph_closedPerspective_conic_repr_witness :
    ∃ (H : PointedCone ℝ (ℝ × ℝ × ℝ)) (Ht Hx Hu : ℝ →ₗ[ℝ] ℝ × ℝ × ℝ) (H0 : ℝ × ℝ × ℝ)
      (h : ℝ → EReal),
      IsClosed (H : Set (ℝ × ℝ × ℝ)) ∧ TauCeti.IsProper h ∧ ¬ IsLinearEReal h ∧
      Hu ≠ 0 ∧ H0 ≠ 0 ∧
      realEpigraph h = {q : ℝ × ℝ | ∃ u : ℝ, Ht q.1 + Hx q.2 + Hu u + H0 ∈ H} ∧
      (∀ u : ℝ, Hu u ∈ H → Hu u = 0) ∧
      perspEpigraph (closedPerspective h) =
        {q : ℝ × ℝ × ℝ | 0 ≤ q.2.2 ∧ ∃ u : ℝ, Ht q.1 + Hx q.2.1 + Hu u + q.2.2 • H0 ∈ H} := by
  let H : PointedCone ℝ (ℝ × ℝ × ℝ) :=
    { carrier := {y | 0 ≤ y.1 ∧ 0 ≤ y.2.1 ∧ 0 ≤ y.2.2}
      zero_mem' := ⟨le_rfl, le_rfl, le_rfl⟩
      add_mem' := fun ha hb ↦
        ⟨add_nonneg ha.1 hb.1, add_nonneg ha.2.1 hb.2.1, add_nonneg ha.2.2 hb.2.2⟩
      smul_mem' := fun c _ ha ↦
        ⟨mul_nonneg c.2 ha.1, mul_nonneg c.2 ha.2.1, mul_nonneg c.2 ha.2.2⟩ }
  let Ht : ℝ →ₗ[ℝ] ℝ × ℝ × ℝ :=
    { toFun := fun t ↦ (t, 0, 0)
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }
  let Hx : ℝ →ₗ[ℝ] ℝ × ℝ × ℝ :=
    { toFun := fun x ↦ (0, -x, x)
      map_add' := fun _ _ ↦ by ext <;> dsimp <;> ring
      map_smul' := fun _ _ ↦ by ext <;> dsimp <;> ring }
  let Hu : ℝ →ₗ[ℝ] ℝ × ℝ × ℝ :=
    { toFun := fun u ↦ (-u, u, u)
      map_add' := fun _ _ ↦ by ext <;> dsimp; ring
      map_smul' := fun _ _ ↦ by ext <;> dsimp; ring }
  let H0 : ℝ × ℝ × ℝ := (0, 1, -1)
  let h : ℝ → EReal := fun x ↦ ((|x - 1| : ℝ) : EReal)
  have hH_closed : IsClosed (H : Set (ℝ × ℝ × ℝ)) :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const (continuous_fst.comp continuous_snd)).inter
        (isClosed_le continuous_const (continuous_snd.comp continuous_snd)))
  have hh : TauCeti.IsProper h := TauCeti.isProper_coe (fun x : ℝ ↦ |x - 1|)
  have hnonlin : ¬ IsLinearEReal h := by
    rintro ⟨c, hc⟩
    have h0 := hc 0
    simp [h] at h0
  have hHu_ne : Hu ≠ 0 := fun hzero ↦ by
    have h1 := congrArg (fun f : ℝ →ₗ[ℝ] ℝ × ℝ × ℝ ↦ (f 1).2.1) hzero
    simp [Hu] at h1
  have hH0_ne : H0 ≠ 0 := by simp [H0]
  have hepi : realEpigraph h = {q : ℝ × ℝ | ∃ u : ℝ, Ht q.1 + Hx q.2 + Hu u + H0 ∈ H} := by
    ext ⟨t, x⟩
    simp only [mem_realEpigraph_iff, h, EReal.coe_le_coe_iff, mem_ofPred_eq, abs_le]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨t, ?_, ?_, ?_⟩ <;>
        simp only [Ht, Hx, Hu, H0, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_add_mk, add_zero,
          zero_add] <;> linarith
    · rintro ⟨u, hu1, hu2, hu3⟩
      simp only [Ht, Hx, Hu, H0, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_add_mk, add_zero,
        zero_add] at hu1 hu2 hu3
      exact ⟨by linarith, by linarith⟩
  have hHu : ∀ u : ℝ, Hu u ∈ H → Hu u = 0 := by
    intro u hu
    change 0 ≤ -u ∧ 0 ≤ u ∧ 0 ≤ u at hu
    have hu0 : u = 0 := le_antisymm (by linarith) hu.2.1
    simp [Hu, hu0]
  exact ⟨H, Ht, Hx, Hu, H0, h, hH_closed, hh, hnonlin, hHu_ne, hH0_ne, hepi, hHu,
    perspEpigraph_closedPerspective_conic_repr hH_closed hh hepi hHu⟩
end Witnesses

end Papers.arxiv_2303_18158
end
end
