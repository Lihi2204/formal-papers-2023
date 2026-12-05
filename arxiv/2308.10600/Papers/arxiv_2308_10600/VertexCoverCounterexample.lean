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

public import Papers.arxiv_2308_10600.VertexCoverGeometry

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2308_10600.BipartiteCrossing

/-!
# Counterexample to Literal Lemma 6 (`lemma:max_of_type_2`)

Formalizes a concrete counterexample (`not_literal_max_of_type_2`) to the literal crossing bound
`3 * k + 6 + b` stated in Lemma 6 (`lemma:max_of_type_2`, `main.tex:660`) of arXiv:2308.10600:
on the complete bipartite graph `K_{2, 26}` with vertex cover `C = {0, 1}` (`k = 2`), every vertex
outside `C` has degree `2` (satisfying the Section 5 standing assumption `main.tex:594`) and belongs
to the degree-`2` type `vcTypeClass G C {0, 1}`. For `b = 13` and `β ≡ 1`, we construct an explicit
`13`-bend `β`-restricted RAC drawing in which **all `26`** members of `vcTypeClass G C {0, 1}`
participate in a right-angle crossing, strictly exceeding `3 * 2 + 6 + 13 = 25`.

## Main results

* `not_literal_max_of_type_2`: compiling disproof of the literal `3 * k + 6 + b` bound.
-/

public section

namespace Papers.arxiv_2308_10600

open Cslib.Polygonal

/-- Complete bipartite graph `K_{2, 26}` on `Fin 28` with vertex cover `{0, 1}` and `26` degree-`2`
vertices (`2..14` bend-free, `15..27` one-bend). -/
def exL6Graph : SimpleGraph (Fin 28) where
  Adj a b := (a.val < 2 ∧ 2 ≤ b.val) ∨ (b.val < 2 ∧ 2 ≤ a.val)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

private instance : DecidableRel exL6Graph.Adj := fun a b =>
  inferInstanceAs (Decidable ((a.val < 2 ∧ 2 ≤ b.val) ∨ (b.val < 2 ∧ 2 ≤ a.val)))

private noncomputable def exL6H (i : ℕ) : ℝ := 2 * (i : ℝ) + 2

private noncomputable def exL6W (i : ℕ) : ℂ :=
  (exL6H i) * Complex.I

private noncomputable def exL6B (i : ℕ) : ℂ :=
  ((-1 - exL6H i / 10000 : ℝ) : ℂ) + ((99 / 100 * exL6H i + 1 / 100 : ℝ) : ℂ) * Complex.I

private noncomputable def exL6Z (i : ℕ) : ℂ :=
  ((-1 + exL6H i / 10000 : ℝ) : ℂ) + ((99 / 100 * exL6H i - 1 / 100 : ℝ) : ℂ) * Complex.I

private noncomputable def exL6Pt (x : Fin 28) : ℂ :=
  if x.val = 0 then (-100 : ℂ)
  else if x.val = 1 then (100 : ℂ)
  else if x.val < 15 then exL6W (x.val - 2)
  else exL6Z (x.val - 15)

private noncomputable def exL6BendRoute (i : ℕ) : Route :=
  { bends := 1
    point := fun k =>
      if k.val = 0 then (-100 : ℂ)
      else if k.val = 1 then exL6B i
      else exL6Z i }

private noncomputable def exL6Route (a b : Fin 28) : Route :=
  if a.val = 0 ∧ 15 ≤ b.val then exL6BendRoute (b.val - 15)
  else if b.val = 0 ∧ 15 ≤ a.val then (exL6BendRoute (a.val - 15)).reverse
  else Route.line (exL6Pt a) (exL6Pt b)

private theorem exL6H_bounds {i : ℕ} (hi : i < 13) : 2 ≤ exL6H i ∧ exL6H i ≤ 26 := by
  unfold exL6H
  have h1 : (i : ℝ) ≤ 12 := by exact_mod_cast (show i ≤ 12 by omega)
  have h0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  constructor <;> linarith

private theorem exL6H_sep {i j : ℕ} (hij : i ≠ j) : 2 ≤ |exL6H i - exL6H j| := by
  unfold exL6H
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have h1 : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
    rw [abs_of_neg (by linarith)]; linarith
  · have h1 : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
    rw [abs_of_pos (by linarith)]; linarith

private theorem exL6Pt_re_im_simps :
    (exL6Pt 0).re = -100 ∧ (exL6Pt 0).im = 0 ∧
    (exL6Pt 1).re = 100 ∧ (exL6Pt 1).im = 0 := by
  simp [exL6Pt]

private theorem exL6W_re (i : ℕ) : (exL6W i).re = 0 := by simp [exL6W]
private theorem exL6W_im (i : ℕ) : (exL6W i).im = exL6H i := by simp [exL6W]

private theorem exL6B_re (i : ℕ) : (exL6B i).re = -1 - exL6H i / 10000 := by simp [exL6B]
private theorem exL6B_im (i : ℕ) : (exL6B i).im = 99 / 100 * exL6H i + 1 / 100 := by simp [exL6B]

private theorem exL6BendRoute_pt0 (i : ℕ) {k : Fin ((exL6BendRoute i).bends + 2)} (hk : k.val = 0) :
    (exL6BendRoute i).point k = (-100 : ℂ) := by
  change (if k.val = 0 then (-100 : ℂ) else if k.val = 1 then exL6B i else exL6Z i) = (-100 : ℂ)
  rw [hk]; simp

private theorem exL6BendRoute_pt1 (i : ℕ) {k : Fin ((exL6BendRoute i).bends + 2)} (hk : k.val = 1) :
    (exL6BendRoute i).point k = exL6B i := by
  change (if k.val = 0 then (-100 : ℂ) else if k.val = 1 then exL6B i else exL6Z i) = exL6B i
  rw [hk]; simp

private theorem exL6BendRoute_pt2 (i : ℕ) {k : Fin ((exL6BendRoute i).bends + 2)} (hk : k.val = 2) :
    (exL6BendRoute i).point k = exL6Z i := by
  change (if k.val = 0 then (-100 : ℂ) else if k.val = 1 then exL6B i else exL6Z i) = exL6Z i
  rw [hk]; simp

private theorem segVec_line_zero (a b : ℂ) : segVec (Route.line a b) 0 = b - a := by
  rw [segVec_eq]; rfl

private theorem exL6Z_re (i : ℕ) : (exL6Z i).re = -1 + exL6H i / 10000 := by simp [exL6Z]
private theorem exL6Z_im (i : ℕ) : (exL6Z i).im = 99 / 100 * exL6H i - 1 / 100 := by simp [exL6Z]

/-- Each 1-bend route `(-100) → B_i → Z_i` has strictly increasing real parts, hence is simple and
has no collinear bend. -/
private theorem exL6BendRoute_valid {i : ℕ} (hi : i < 13) :
    (exL6BendRoute i).IsSimple ∧ NoCollinearBend (exL6BendRoute i) := by
  have hb := exL6H_bounds hi
  have hre0 : (-100 : ℂ).re < (exL6B i).re := by
    simp only [Complex.neg_re, Complex.re_ofNat, exL6B_re]; linarith
  have hre1 : (exL6B i).re < (exL6Z i).re := by
    simp only [exL6B_re, exL6Z_re]; linarith
  constructor
  · intro k₁ k₂ s t hs ht heq
    have hre := congrArg Complex.re heq
    rw [Route.eval, Route.eval, ← segPt_eq_lineMap, ← segPt_eq_lineMap, segPt_re, segPt_re] at hre
    have hk1 : k₁.val = 0 ∨ k₁.val = 1 := by
      have := k₁.isLt; simp [exL6BendRoute, Route.segments] at this; omega
    have hk2 : k₂.val = 0 ∨ k₂.val = 1 := by
      have := k₂.isLt; simp [exL6BendRoute, Route.segments] at this; omega
    have hpt0 : ∀ (k : Fin (exL6BendRoute i).segments), k.val = 0 →
        (exL6BendRoute i).point k.castSucc = (-100 : ℂ) ∧
        (exL6BendRoute i).point k.succ = exL6B i := fun k hk =>
      ⟨exL6BendRoute_pt0 i (by simp [hk]), exL6BendRoute_pt1 i (by simp [hk])⟩
    have hpt1 : ∀ (k : Fin (exL6BendRoute i).segments), k.val = 1 →
        (exL6BendRoute i).point k.castSucc = exL6B i ∧
        (exL6BendRoute i).point k.succ = exL6Z i := fun k hk =>
      ⟨exL6BendRoute_pt1 i (by simp [hk]), exL6BendRoute_pt2 i (by simp [hk])⟩
    rcases hk1 with h1 | h1 <;> rcases hk2 with h2 | h2
    · rw [(hpt0 k₁ h1).1, (hpt0 k₁ h1).2, (hpt0 k₂ h2).1, (hpt0 k₂ h2).2] at hre
      have hst : s = t := by nlinarith
      left; simp [Route.position, h1, h2, hst]
    · rw [(hpt0 k₁ h1).1, (hpt0 k₁ h1).2, (hpt1 k₂ h2).1, (hpt1 k₂ h2).2] at hre
      have hs1 : s = 1 := by nlinarith [hs.1, hs.2, ht.1, ht.2]
      have ht0 : t = 0 := by nlinarith [hs.1, hs.2, ht.1, ht.2]
      left; simp [Route.position, h1, h2, hs1, ht0]
    · rw [(hpt1 k₁ h1).1, (hpt1 k₁ h1).2, (hpt0 k₂ h2).1, (hpt0 k₂ h2).2] at hre
      have ht1 : t = 1 := by nlinarith [hs.1, hs.2, ht.1, ht.2]
      have hs0 : s = 0 := by nlinarith [hs.1, hs.2, ht.1, ht.2]
      left; simp [Route.position, h1, h2, hs0, ht1]
    · rw [(hpt1 k₁ h1).1, (hpt1 k₁ h1).2, (hpt1 k₂ h2).1, (hpt1 k₂ h2).2] at hre
      have hst : s = t := by nlinarith
      left; simp [Route.position, h1, h2, hst]
  · rw [noCollinearBend_iff]
    intro k ⟨hc, _⟩
    have hk0 : k.val = 0 := by have := k.isLt; simp [exL6BendRoute] at this; omega
    have h0 : (exL6BendRoute i).point k.castSucc.castSucc = (-100 : ℂ) :=
      exL6BendRoute_pt0 i (by simp [hk0])
    have h1 : (exL6BendRoute i).point k.succ.castSucc = exL6B i :=
      exL6BendRoute_pt1 i (by simp [hk0])
    have h2 : (exL6BendRoute i).point k.succ.succ = exL6Z i :=
      exL6BendRoute_pt2 i (by simp [hk0])
    rw [h0, h1, h2, cross2_eq] at hc
    simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.re_ofNat,
      Complex.im_ofNat, exL6B_re, exL6B_im, exL6Z_re, exL6Z_im] at hc
    nlinarith

/-- Uniform segment disjointness and unique right-angle crossing classification among the 5
geometric segment families of `exL6Graph`. -/
private theorem exL6_seg_props :
    -- 1. `UW(i)` and `UW(j)` (`i ≠ j`) are open-disjoint.
    (∀ i j, i < 13 → j < 13 → i ≠ j →
      ¬ SegProperCrosses (-100 : ℂ) (exL6W i) (-100 : ℂ) (exL6W j)) ∧
    -- 2. `VW(i)` and `VW(j)` (`i ≠ j`) are open-disjoint.
    (∀ i j, i < 13 → j < 13 → i ≠ j →
      ¬ SegProperCrosses (100 : ℂ) (exL6W i) (100 : ℂ) (exL6W j)) ∧
    -- 3. `UW(i)` and `VW(j)` are open-disjoint (`x < 0` vs `x > 0`).
    (∀ i j, i < 13 → j < 13 →
      ¬ SegProperCrosses (-100 : ℂ) (exL6W i) (100 : ℂ) (exL6W j)) ∧
    -- 4. `VZ(i)` and `VZ(j)` (`i ≠ j`) are open-disjoint.
    (∀ i j, i < 13 → j < 13 → i ≠ j →
      ¬ SegProperCrosses (100 : ℂ) (exL6Z i) (100 : ℂ) (exL6Z j)) ∧
    -- 5. `VZ(i)` and `VW(j)` are open-disjoint.
    (∀ i j, i < 13 → j < 13 →
      ¬ SegProperCrosses (100 : ℂ) (exL6Z i) (100 : ℂ) (exL6W j)) ∧
    -- 6. `VZ(i)` and `UW(j)` are open-disjoint.
    (∀ i j, i < 13 → j < 13 →
      ¬ SegProperCrosses (100 : ℂ) (exL6Z i) (-100 : ℂ) (exL6W j)) ∧
    -- 7. `UB(i)` (`(-100, B_i]`, `s ∈ (0, 1]`) never meets `VW(j)` or `VZ(j)`.
    (∀ i j, i < 13 → j < 13 →
      ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        segPt (-100 : ℂ) (exL6B i) s ≠ segPt (100 : ℂ) (exL6W j) t ∧
        segPt (-100 : ℂ) (exL6B i) s ≠ segPt (100 : ℂ) (exL6Z j) t) ∧
    -- 8. `UB(i)` (`s ∈ (0, 1]`) never meets `UW(j)`.
    (∀ i j, i < 13 → j < 13 →
      ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        segPt (-100 : ℂ) (exL6B i) s ≠ segPt (-100 : ℂ) (exL6W j) t) ∧
    -- 9. `UB(i)` (`s ∈ (0, 1]`) and `UB(j)` (`t ∈ (0, 1]`) for `i ≠ j` never meet.
    (∀ i j, i < 13 → j < 13 → i ≠ j →
      ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        segPt (-100 : ℂ) (exL6B i) s ≠ segPt (-100 : ℂ) (exL6B j) t) ∧
    -- 10. `BZ(i)` (`s ∈ [0, 1)`) never meets `VW(j)`, `VZ(j)`, `UB(j)` (`j ≠ i`),
    -- `UW(j)` (`j ≠ i`), or `BZ(j)` (`j ≠ i`).
    (∀ i j, i < 13 → j < 13 →
      ∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        segPt (exL6B i) (exL6Z i) s ≠ segPt (100 : ℂ) (exL6W j) t ∧
        segPt (exL6B i) (exL6Z i) s ≠ segPt (100 : ℂ) (exL6Z j) t) ∧
    (∀ i j, i < 13 → j < 13 → i ≠ j →
      ∀ s ∈ Set.Ico (0 : ℝ) 1,
        (∀ t ∈ Set.Ioc (0 : ℝ) 1, segPt (exL6B i) (exL6Z i) s ≠ segPt (-100 : ℂ) (exL6B j) t) ∧
        (∀ t ∈ Set.Ioo (0 : ℝ) 1, segPt (exL6B i) (exL6Z i) s ≠ segPt (-100 : ℂ) (exL6W j) t) ∧
        (∀ t ∈ Set.Ico (0 : ℝ) 1, segPt (exL6B i) (exL6Z i) s ≠ segPt (exL6B j) (exL6Z j) t)) ∧
    -- 11. `BZ(i)` (`s ∈ [0, 1)`) meets `UW(i)` (`t ∈ (0, 1)`) only at `s = 1/2, t = 99/100`
    -- at an exact right angle!
    (∀ i, i < 13 →
      ∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        segPt (exL6B i) (exL6Z i) s = segPt (-100 : ℂ) (exL6W i) t →
        s ∈ Set.Ioo (0 : ℝ) 1 ∧ Orthogonal (exL6Z i - exL6B i) (exL6W i - (-100 : ℂ))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hi hj hij hcr
    obtain ⟨s, hs, t, ht, heq⟩ := (segProperCrosses_iff _ _ _ _).mp hcr
    have hre := congrArg Complex.re heq; have him := congrArg Complex.im heq
    rw [segPt_re, segPt_re, exL6W_re, exL6W_re] at hre
    rw [segPt_im, segPt_im, exL6W_im, exL6W_im] at him
    simp only [Complex.neg_re, Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat] at hre him
    have hst : s = t := by linarith
    have hsep := exL6H_sep hij
    rw [hst] at him
    rcases le_or_gt 0 (exL6H i - exL6H j) with h | h
    · rw [abs_of_nonneg h] at hsep; nlinarith [ht.1]
    · rw [abs_of_neg h] at hsep; nlinarith [ht.1]
  · intro i j hi hj hij hcr
    obtain ⟨s, hs, t, ht, heq⟩ := (segProperCrosses_iff _ _ _ _).mp hcr
    have hre := congrArg Complex.re heq; have him := congrArg Complex.im heq
    rw [segPt_re, segPt_re, exL6W_re, exL6W_re] at hre
    rw [segPt_im, segPt_im, exL6W_im, exL6W_im] at him
    simp only [Complex.re_ofNat, Complex.im_ofNat] at hre him
    have hst : s = t := by linarith
    have hsep := exL6H_sep hij
    rw [hst] at him
    rcases le_or_gt 0 (exL6H i - exL6H j) with h | h
    · rw [abs_of_nonneg h] at hsep; nlinarith [ht.1]
    · rw [abs_of_neg h] at hsep; nlinarith [ht.1]
  · intro i j _ _ hcr
    obtain ⟨s, hs, t, ht, heq⟩ := (segProperCrosses_iff _ _ _ _).mp hcr
    have hre := congrArg Complex.re heq
    rw [segPt_re, segPt_re, exL6W_re, exL6W_re] at hre
    simp only [Complex.neg_re, Complex.re_ofNat] at hre
    linarith [hs.2, ht.2]
  · intro i j hi hj hij hcr
    obtain ⟨s, hs, t, ht, heq⟩ := (segProperCrosses_iff _ _ _ _).mp hcr
    have hre := congrArg Complex.re heq; have him := congrArg Complex.im heq
    rw [segPt_re, segPt_re, exL6Z_re, exL6Z_re] at hre
    rw [segPt_im, segPt_im, exL6Z_im, exL6Z_im] at him
    simp only [Complex.re_ofNat, Complex.im_ofNat] at hre him
    have hbi := exL6H_bounds hi; have hbj := exL6H_bounds hj; have hsep := exL6H_sep hij
    -- Compare slopes `y / (100 - x)` from `(100, 0)`: disjoint open intervals!
    have hcross : (101 - exL6H j / 10000) * (99 / 100 * exL6H i - 1 / 100) =
        (101 - exL6H i / 10000) * (99 / 100 * exL6H j - 1 / 100) := by
      have h1 : s * (101 - exL6H i / 10000) = t * (101 - exL6H j / 10000) := by linarith
      have h2 : s * (99 / 100 * exL6H i - 1 / 100) = t * (99 / 100 * exL6H j - 1 / 100) := by
        linarith
      nlinarith [hs.1, ht.1]
    rcases le_or_gt 0 (exL6H i - exL6H j) with h | h
    · rw [abs_of_nonneg h] at hsep; nlinarith
    · rw [abs_of_neg h] at hsep; nlinarith
  · intro i j hi hj hcr
    obtain ⟨s, hs, t, ht, heq⟩ := (segProperCrosses_iff _ _ _ _).mp hcr
    have hre := congrArg Complex.re heq; have him := congrArg Complex.im heq
    rw [segPt_re, segPt_re, exL6Z_re, exL6W_re] at hre
    rw [segPt_im, segPt_im, exL6Z_im, exL6W_im] at him
    simp only [Complex.re_ofNat, Complex.im_ofNat] at hre him
    have hbi := exL6H_bounds hi; have hbj := exL6H_bounds hj
    have hcross : 100 * (99 / 100 * exL6H i - 1 / 100) =
        (101 - exL6H i / 10000) * exL6H j := by
      have h1 : s * (101 - exL6H i / 10000) = t * 100 := by linarith
      have h2 : s * (99 / 100 * exL6H i - 1 / 100) = t * exL6H j := by linarith
      nlinarith [hs.1, ht.1]
    by_cases hle : i ≤ j
    · have hij' : exL6H i ≤ exL6H j := by
        unfold exL6H; have : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hle
        linarith
      nlinarith
    · have hji : exL6H j + 2 ≤ exL6H i := by
        unfold exL6H; have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast (show j < i by omega)
        linarith
      nlinarith
  · intro i j hi hj hcr
    obtain ⟨s, hs, t, ht, heq⟩ := (segProperCrosses_iff _ _ _ _).mp hcr
    have hre := congrArg Complex.re heq; have him := congrArg Complex.im heq
    rw [segPt_re, segPt_re, exL6Z_re, exL6W_re] at hre
    rw [segPt_im, segPt_im, exL6Z_im, exL6W_im] at him
    simp only [Complex.neg_re, Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat] at hre him
    have hbi := exL6H_bounds hi; have hbj := exL6H_bounds hj
    have ht_lo : 99 / 100 < t := by nlinarith [hs.2]
    have hs_lo : 100 / 101 < s := by nlinarith [ht.2]
    by_cases hle : i ≤ j
    · have hij' : exL6H i ≤ exL6H j := by
        unfold exL6H; have : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hle
        linarith
      nlinarith [hs.2]
    · have hji : exL6H j + 2 ≤ exL6H i := by
        unfold exL6H; have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast (show j < i by omega)
        linarith
      nlinarith [ht.2]
  · intro i j hi hj s hs t ht
    have hbi := exL6H_bounds hi; have hbj := exL6H_bounds hj
    constructor <;> intro heq <;>
    · have hre := congrArg Complex.re heq
      rw [segPt_re, segPt_re, exL6B_re] at hre
      try rw [exL6W_re] at hre
      try rw [exL6Z_re] at hre
      simp only [Complex.neg_re, Complex.re_ofNat] at hre
      nlinarith [hs.1, hs.2, ht.1, ht.2]
  · intro i j hi hj s hs t ht heq
    have hre := congrArg Complex.re heq; have him := congrArg Complex.im heq
    rw [segPt_re, segPt_re, exL6B_re, exL6W_re] at hre
    rw [segPt_im, segPt_im, exL6B_im, exL6W_im] at him
    simp only [Complex.neg_re, Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat] at hre him
    have hbi := exL6H_bounds hi; have hbj := exL6H_bounds hj
    have hcross : 100 * (99 / 100 * exL6H i + 1 / 100) =
        (99 - exL6H i / 10000) * exL6H j := by
      have h1 : s * (99 - exL6H i / 10000) = t * 100 := by linarith
      have h2 : s * (99 / 100 * exL6H i + 1 / 100) = t * exL6H j := by linarith
      nlinarith [hs.1, ht.1]
    by_cases hle : j ≤ i
    · have hji : exL6H j ≤ exL6H i := by
        unfold exL6H; have : (j : ℝ) ≤ (i : ℝ) := by exact_mod_cast hle
        linarith
      nlinarith
    · have hij' : exL6H i + 2 ≤ exL6H j := by
        unfold exL6H; have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (show i < j by omega)
        linarith
      nlinarith
  · intro i j hi hj hij s hs t ht heq
    have hre := congrArg Complex.re heq; have him := congrArg Complex.im heq
    rw [segPt_re, segPt_re, exL6B_re, exL6B_re] at hre
    rw [segPt_im, segPt_im, exL6B_im, exL6B_im] at him
    simp only [Complex.neg_re, Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat] at hre him
    have hbi := exL6H_bounds hi; have hbj := exL6H_bounds hj; have hsep := exL6H_sep hij
    have hcross : (99 - exL6H j / 10000) * (99 / 100 * exL6H i + 1 / 100) =
        (99 - exL6H i / 10000) * (99 / 100 * exL6H j + 1 / 100) := by
      have h1 : s * (99 - exL6H i / 10000) = t * (99 - exL6H j / 10000) := by linarith
      have h2 : s * (99 / 100 * exL6H i + 1 / 100) = t * (99 / 100 * exL6H j + 1 / 100) := by
        linarith
      nlinarith [hs.1, ht.1]
    rcases le_or_gt 0 (exL6H i - exL6H j) with h | h
    · rw [abs_of_nonneg h] at hsep; nlinarith
    · rw [abs_of_neg h] at hsep; nlinarith
  · intro i j hi hj s hs t ht
    have hbi := exL6H_bounds hi; have hbj := exL6H_bounds hj
    constructor
    · intro heq
      have hre := congrArg Complex.re heq
      rw [segPt_re, segPt_re, exL6B_re, exL6Z_re, exL6W_re] at hre
      simp only [Complex.re_ofNat] at hre
      nlinarith [hs.1, hs.2, ht.1, ht.2]
    · intro heq
      have hre := congrArg Complex.re heq; have him := congrArg Complex.im heq
      rw [segPt_re, segPt_re, exL6B_re, exL6Z_re, exL6Z_re] at hre
      rw [segPt_im, segPt_im, exL6B_im, exL6Z_im, exL6Z_im] at him
      simp only [Complex.re_ofNat, Complex.im_ofNat] at hre him
      by_cases hij : i = j
      · subst hij; nlinarith [hs.1, hs.2, ht.1, ht.2, hbi.1]
      · have hsep := exL6H_sep hij
        have ht_lo : 10099 / 10100 < t := by nlinarith [hs.1, hs.2, hbi.1, hbj.1]
        rcases le_or_gt 0 (exL6H i - exL6H j) with h | h
        · rw [abs_of_nonneg h] at hsep; nlinarith [hs.1, hs.2, ht.1, ht.2, hbi.1, hbj.1]
        · rw [abs_of_neg h] at hsep; nlinarith [hs.1, hs.2, ht.1, ht.2, hbi.1, hbj.1]
  · intro i j hi hj hij s hs
    have hbi := exL6H_bounds hi; have hbj := exL6H_bounds hj; have hsep := exL6H_sep hij
    refine ⟨?_, ?_, ?_⟩
    · intro t ht heq
      have hre := congrArg Complex.re heq; have him := congrArg Complex.im heq
      rw [segPt_re, segPt_re, exL6B_re, exL6Z_re, exL6B_re] at hre
      rw [segPt_im, segPt_im, exL6B_im, exL6Z_im, exL6B_im] at him
      simp only [Complex.neg_re, Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat] at hre him
      have ht_lo : 989 / 990 < t := by nlinarith [hs.1, hs.2, hbi.1, hbj.1]
      rcases le_or_gt 0 (exL6H i - exL6H j) with h | h
      · rw [abs_of_nonneg h] at hsep; nlinarith [hs.1, hs.2, ht.1, ht.2, hbi.1, hbj.1]
      · rw [abs_of_neg h] at hsep; nlinarith [hs.1, hs.2, ht.1, ht.2, hbi.1, hbj.1]
    · intro t ht heq
      have hre := congrArg Complex.re heq; have him := congrArg Complex.im heq
      rw [segPt_re, segPt_re, exL6B_re, exL6Z_re, exL6W_re] at hre
      rw [segPt_im, segPt_im, exL6B_im, exL6Z_im, exL6W_im] at him
      simp only [Complex.neg_re, Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat] at hre him
      have ht_lo : 989 / 1000 < t := by nlinarith [hs.1, hs.2]
      have ht_hi : t < 991 / 1000 := by nlinarith [hs.1, hs.2]
      rcases le_or_gt 0 (exL6H i - exL6H j) with h | h
      · rw [abs_of_nonneg h] at hsep; nlinarith [hs.1, hs.2]
      · rw [abs_of_neg h] at hsep; nlinarith [hs.1, hs.2]
    · intro t ht heq
      have him := congrArg Complex.im heq
      rw [segPt_im, segPt_im, exL6B_im, exL6Z_im, exL6B_im, exL6Z_im] at him
      rcases le_or_gt 0 (exL6H i - exL6H j) with h | h
      · rw [abs_of_nonneg h] at hsep; nlinarith [hs.1, hs.2, ht.1, ht.2]
      · rw [abs_of_neg h] at hsep; nlinarith [hs.1, hs.2, ht.1, ht.2]
  · intro i hi s hs t ht heq
    have hre := congrArg Complex.re heq; have him := congrArg Complex.im heq
    rw [segPt_re, segPt_re, exL6B_re, exL6Z_re, exL6W_re] at hre
    rw [segPt_im, segPt_im, exL6B_im, exL6Z_im, exL6W_im] at him
    simp only [Complex.neg_re, Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat] at hre him
    have hbi := exL6H_bounds hi
    have hprod : (2 * s - 1) * (10000 + exL6H i * exL6H i) = 0 := by
      have h1 : 100 * t = 99 + (2 * s - 1) * exL6H i / 10000 := by linarith
      nlinarith
    have hpos : 0 < 10000 + exL6H i * exL6H i := by nlinarith [mul_self_nonneg (exL6H i)]
    have hs_half : s = 1 / 2 := by nlinarith
    refine ⟨⟨by linarith, hs.2⟩, ?_⟩
    rw [orthogonal_iff, dot2_eq]
    simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.re_ofNat,
      Complex.im_ofNat, exL6Z_re, exL6Z_im, exL6B_re, exL6B_im, exL6W_re, exL6W_im]
    ring

/-- Explicit polyline drawing of `exL6Graph` (`K_{2, 26}`) realizing 26 crossing type-2 vertices. -/
private noncomputable def exL6Drawing : PolylineDrawing exL6Graph := by
  have hpt_inj : Function.Injective exL6Pt := by
    intro a b heq
    have hre := congrArg Complex.re heq; have him := congrArg Complex.im heq
    by_contra hne
    have hne_v : a.val ≠ b.val := fun h => hne (Fin.ext h)
    have ha_lt := a.isLt; have hb_lt := b.isLt
    unfold exL6Pt at hre him
    split_ifs at hre him with ha0 hb0 hb1 hb15 ha1 hb0' hb1' hb15' ha15 hb0'' hb1'' hb15''
    all_goals try omega
    all_goals simp only [Complex.neg_re, Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat,
      exL6W_re, exL6W_im, exL6Z_re, exL6Z_im] at hre him
    all_goals try (have := exL6H_bounds (i := a.val - 2) (by omega); linarith)
    all_goals try (have := exL6H_bounds (i := b.val - 2) (by omega); linarith)
    · have hsep := exL6H_sep (show a.val - 2 ≠ b.val - 2 by omega)
      rcases le_or_gt 0 (exL6H (a.val - 2) - exL6H (b.val - 2)) with h | h
      · rw [abs_of_nonneg h] at hsep; linarith
      · rw [abs_of_neg h] at hsep; linarith
    · have hsep := exL6H_sep (show a.val - 15 ≠ b.val - 15 by omega)
      rcases le_or_gt 0 (exL6H (a.val - 15) - exL6H (b.val - 15)) with h | h
      · rw [abs_of_nonneg h] at hsep; linarith
      · rw [abs_of_neg h] at hsep; linarith
  have hline_symm : ∀ p q : ℂ, Route.line q p = (Route.line p q).reverse := fun p q => by
    dsimp only [Route.line, Route.reverse]; congr 1; funext k; fin_cases k <;> rfl
  have hno_vert : ∀ (a b : Fin 28), exL6Graph.Adj a b → ∀ w : Fin 28,
      exL6Pt w ∉ routeInterior (exL6Route a b) := by
    intro a b hab w hw
    have hpt_not_open : ∀ (x : Fin 28),
        (∀ i < 13, ¬ OnOpenSeg (-100 : ℂ) (exL6W i) (exL6Pt x) ∧
          ¬ OnOpenSeg (100 : ℂ) (exL6W i) (exL6Pt x) ∧
          ¬ OnOpenSeg (100 : ℂ) (exL6Z i) (exL6Pt x) ∧
          ¬ OnOpenSeg (-100 : ℂ) (exL6B i) (exL6Pt x) ∧
          ¬ OnOpenSeg (exL6B i) (exL6Z i) (exL6Pt x) ∧
          exL6Pt x ≠ exL6B i) := by
      intro x i hi
      have hbi := exL6H_bounds hi
      have hx_lt := x.isLt
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hseg; obtain ⟨t, ht, htx⟩ := (onOpenSeg_iff _ _ _).mp hseg
        have hre := congrArg Complex.re htx; have him := congrArg Complex.im htx
        rw [segPt_re, exL6W_re] at hre; rw [segPt_im, exL6W_im] at him
        simp only [Complex.neg_re, Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat] at hre him
        unfold exL6Pt at hre him
        split_ifs at hre him with h0 h1 h15
        · simp only [Complex.neg_re, Complex.re_ofNat] at hre; linarith [ht.1]
        · simp only [Complex.re_ofNat] at hre; linarith [ht.2]
        · rw [exL6W_re] at hre; linarith [ht.2]
        · rw [exL6Z_re] at hre; rw [exL6Z_im] at him
          have hbj := exL6H_bounds (i := x.val - 15) (by omega)
          have ht_v : t = 99 / 100 + exL6H (x.val - 15) / 1000000 := by linarith
          by_cases hle : x.val - 15 ≤ i
          · have h1' : exL6H (x.val - 15) ≤ exL6H i := by
              unfold exL6H; have : ((x.val - 15 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast hle
              linarith
            nlinarith
          · have h1' : exL6H i + 2 ≤ exL6H (x.val - 15) := by
              unfold exL6H
              have : (i : ℝ) + 1 ≤ ((x.val - 15 : ℕ) : ℝ) := by
                exact_mod_cast (show i < x.val - 15 by omega)
              linarith
            nlinarith
      · intro hseg; obtain ⟨t, ht, htx⟩ := (onOpenSeg_iff _ _ _).mp hseg
        have hre := congrArg Complex.re htx
        rw [segPt_re, exL6W_re] at hre; simp only [Complex.re_ofNat] at hre
        unfold exL6Pt at hre
        split_ifs at hre with h0 h1 h15
        · simp only [Complex.neg_re, Complex.re_ofNat] at hre; linarith [ht.2]
        · simp only [Complex.re_ofNat] at hre; linarith [ht.1]
        · rw [exL6W_re] at hre; linarith [ht.2]
        · rw [exL6Z_re] at hre; have := exL6H_bounds (i := x.val - 15) (by omega); linarith [ht.2]
      · intro hseg; obtain ⟨t, ht, htx⟩ := (onOpenSeg_iff _ _ _).mp hseg
        have hre := congrArg Complex.re htx; have him := congrArg Complex.im htx
        rw [segPt_re, exL6Z_re] at hre; rw [segPt_im, exL6Z_im] at him
        simp only [Complex.re_ofNat, Complex.im_ofNat] at hre him
        unfold exL6Pt at hre him
        split_ifs at hre him with h0 h1 h15
        · simp only [Complex.neg_re, Complex.re_ofNat] at hre; nlinarith [ht.2]
        · simp only [Complex.re_ofNat] at hre; nlinarith [ht.1]
        · rw [exL6W_re] at hre; rw [exL6W_im] at him
          have hbj := exL6H_bounds (i := x.val - 2) (by omega)
          have hcross : 100 * (99 / 100 * exL6H i - 1 / 100) =
              (101 - exL6H i / 10000) * exL6H (x.val - 2) := by
            have h1' : t * (101 - exL6H i / 10000) = 100 := by linarith
            have h2' : t * (99 / 100 * exL6H i - 1 / 100) = exL6H (x.val - 2) := by linarith
            nlinarith
          by_cases hle : i ≤ x.val - 2
          · have : exL6H i ≤ exL6H (x.val - 2) := by
              unfold exL6H; have : (i : ℝ) ≤ ((x.val - 2 : ℕ) : ℝ) := by exact_mod_cast hle
              linarith
            nlinarith
          · have : exL6H (x.val - 2) + 2 ≤ exL6H i := by
              unfold exL6H
              have : ((x.val - 2 : ℕ) : ℝ) + 1 ≤ (i : ℝ) := by
                exact_mod_cast (show x.val - 2 < i by omega)
              linarith
            nlinarith
        · rw [exL6Z_re] at hre; rw [exL6Z_im] at him
          have hbj := exL6H_bounds (i := x.val - 15) (by omega)
          rcases le_or_gt (exL6H (x.val - 15)) (exL6H i) with hle | hlt
          · nlinarith [ht.1, ht.2, hbi.1, hbj.1]
          · nlinarith [ht.1, ht.2, hbi.1, hbj.1]
      · intro hseg; obtain ⟨t, ht, htx⟩ := (onOpenSeg_iff _ _ _).mp hseg
        have hre := congrArg Complex.re htx
        rw [segPt_re, exL6B_re] at hre; simp only [Complex.neg_re, Complex.re_ofNat] at hre
        unfold exL6Pt at hre
        split_ifs at hre with h0 h1 h15
        · simp only [Complex.neg_re, Complex.re_ofNat] at hre; nlinarith [ht.1]
        · simp only [Complex.re_ofNat] at hre; nlinarith [ht.2]
        · rw [exL6W_re] at hre; nlinarith [ht.2]
        · rw [exL6Z_re] at hre; have := exL6H_bounds (i := x.val - 15) (by omega); nlinarith [ht.2]
      · intro hseg; obtain ⟨t, ht, htx⟩ := (onOpenSeg_iff _ _ _).mp hseg
        have hre := congrArg Complex.re htx; have him := congrArg Complex.im htx
        rw [segPt_re, exL6B_re, exL6Z_re] at hre; rw [segPt_im, exL6B_im, exL6Z_im] at him
        unfold exL6Pt at hre him
        split_ifs at hre him with h0 h1 h15
        · simp only [Complex.neg_re, Complex.re_ofNat] at hre; nlinarith [ht.1, ht.2]
        · simp only [Complex.re_ofNat] at hre; nlinarith [ht.1, ht.2]
        · rw [exL6W_re] at hre; nlinarith [ht.1, ht.2]
        · rw [exL6Z_re] at hre; rw [exL6Z_im] at him
          have hbj := exL6H_bounds (i := x.val - 15) (by omega)
          by_cases hij : i = x.val - 15
          · subst hij; nlinarith [ht.2]
          · have hsep := exL6H_sep hij
            rcases le_or_gt 0 (exL6H i - exL6H (x.val - 15)) with h | h
            · rw [abs_of_nonneg h] at hsep; nlinarith [ht.1, ht.2]
            · rw [abs_of_neg h] at hsep; nlinarith [ht.1, ht.2]
      · intro hxb
        have hre := congrArg Complex.re hxb; rw [exL6B_re] at hre
        unfold exL6Pt at hre
        split_ifs at hre with h0 h1 h15
        · simp only [Complex.neg_re, Complex.re_ofNat] at hre; linarith
        · simp only [Complex.re_ofNat] at hre; linarith
        · rw [exL6W_re] at hre; linarith
        · rw [exL6Z_re] at hre; have := exL6H_bounds (i := x.val - 15) (by omega); linarith
    have hbend_int : ∀ i < 13, ∀ z ∈ routeInterior (exL6BendRoute i),
        OnOpenSeg (-100 : ℂ) (exL6B i) z ∨ z = exL6B i ∨ OnOpenSeg (exL6B i) (exL6Z i) z := by
      intro i hi z hz
      obtain ⟨k, t, ht, h0, h1, rfl⟩ := (mem_routeInterior_iff _ _).mp hz
      have hk : k.val = 0 ∨ k.val = 1 := by
        have := k.isLt; simp [exL6BendRoute, Route.segments] at this; omega
      rcases hk with hk | hk
      · by_cases ht0 : t = 0
        · exfalso; apply h0; simp [Route.AtEnd, Route.position, hk, ht0]
        · by_cases ht1 : t = 1
          · right; left
            rw [Route.eval, ht1, AffineMap.lineMap_apply_one,
              exL6BendRoute_pt1 i (k := k.succ) (by simp [hk])]
          · left; refine (onOpenSeg_iff _ _ _).mpr
              ⟨t, ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩, ?_⟩
            rw [Route.eval, exL6BendRoute_pt0 i (k := k.castSucc) (by simp [hk]),
              exL6BendRoute_pt1 i (k := k.succ) (by simp [hk]), segPt_eq_lineMap]
      · by_cases ht0 : t = 0
        · right; left
          rw [Route.eval, ht0, AffineMap.lineMap_apply_zero,
            exL6BendRoute_pt1 i (k := k.castSucc) (by simp [hk])]
        · by_cases ht1 : t = 1
          · exfalso; apply h1; simp [Route.AtEnd, Route.position, Route.segments, exL6BendRoute,
              hk, ht1]; norm_num
          · right; right; refine (onOpenSeg_iff _ _ _).mpr
              ⟨t, ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩, ?_⟩
            rw [Route.eval, exL6BendRoute_pt1 i (k := k.castSucc) (by simp [hk]),
              exL6BendRoute_pt2 i (k := k.succ) (by simp [hk]), segPt_eq_lineMap]
    have hcase_ab : ∀ x y : Fin 28, x.val < 2 → 2 ≤ y.val →
        exL6Pt w ∉ routeInterior (exL6Route x y) := by
      intro x y hx hy hmem
      have hy_lt := y.isLt
      by_cases hx0 : x.val = 0
      · by_cases hy15 : 15 ≤ y.val
        · have hre : exL6Route x y = exL6BendRoute (y.val - 15) := by
            simp [exL6Route, hx0, hy15]
          rw [hre] at hmem
          have hp := hpt_not_open w (y.val - 15) (by omega)
          rcases hbend_int (y.val - 15) (by omega) _ hmem with h1 | h2 | h3
          · exact hp.2.2.2.1 h1
          · exact hp.2.2.2.2.2 h2
          · exact hp.2.2.2.2.1 h3
        · have hre : exL6Route x y = Route.line (-100 : ℂ) (exL6W (y.val - 2)) := by
            simp [exL6Route, exL6Pt, hx0, hy15, show ¬ y.val = 0 by omega,
              show ¬ y.val = 1 by omega, show y.val < 15 by omega]
          rw [hre, mem_routeInterior_line_iff] at hmem
          exact (hpt_not_open w (y.val - 2) (by omega)).1 hmem
      · have hx1 : x.val = 1 := by omega
        by_cases hy15 : 15 ≤ y.val
        · have hre : exL6Route x y = Route.line (100 : ℂ) (exL6Z (y.val - 15)) := by
            simp [exL6Route, exL6Pt, show ¬ y.val = 0 by omega,
              show ¬ y.val = 1 by omega, show ¬ y.val < 15 by omega, hx1]
          rw [hre, mem_routeInterior_line_iff] at hmem
          exact (hpt_not_open w (y.val - 15) (by omega)).2.2.1 hmem
        · have hre : exL6Route x y = Route.line (100 : ℂ) (exL6W (y.val - 2)) := by
            simp [exL6Route, exL6Pt, show ¬ y.val = 0 by omega,
              show ¬ y.val = 1 by omega, show y.val < 15 by omega, hx1]
          rw [hre, mem_routeInterior_line_iff] at hmem
          exact (hpt_not_open w (y.val - 2) (by omega)).2.1 hmem
    rcases hab with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · exact hcase_ab a b ha hb hw
    · have hrev : exL6Route a b = (exL6Route b a).reverse := by
        unfold exL6Route
        by_cases hb0 : b.val = 0
        · by_cases ha15 : 15 ≤ a.val
          · simp [hb0, ha15, show ¬ a.val = 0 by omega]
          · simp only [hb0, ha15, show ¬ a.val = 0 by omega, and_false, false_and, ↓reduceIte]
            exact hline_symm _ _
        · simp only [hb0, show ¬ a.val = 0 by omega, false_and, ↓reduceIte]
          exact hline_symm _ _
      rw [hrev, routeInterior_reverse] at hw
      exact hcase_ab b a hb ha hw
  exact
    { vertex := exL6Pt
      route := fun a b _ => exL6Route a b
      vertex_injective := hpt_inj
      route_start := fun a b hab => by
        unfold exL6Route
        split_ifs with h1 h2
        · simp [exL6BendRoute, Route.start, exL6Pt, h1.1]
        · simp [exL6BendRoute, Route.start, Route.reverse, exL6Pt,
            show ¬ a.val = 0 by omega, show ¬ a.val = 1 by omega, show ¬ a.val < 15 by omega]
        · rfl
      route_finish := fun a b hab => by
        unfold exL6Route
        split_ifs with h1 h2
        · simp [exL6BendRoute, Route.finish, Fin.last, exL6Pt,
            show ¬ b.val = 0 by omega, show ¬ b.val = 1 by omega, show ¬ b.val < 15 by omega]
        · simp [exL6BendRoute, Route.finish, Route.reverse, exL6Pt, h2.1]
        · rfl
      route_symm := fun a b hab => by
        unfold exL6Route
        by_cases h1 : a.val = 0 ∧ 15 ≤ b.val
        · have _h2 : ¬ (b.val = 0 ∧ 15 ≤ a.val) := by omega
          simp [h1]
        · by_cases h2 : b.val = 0 ∧ 15 ≤ a.val
          · simp [h2, Route.reverse_reverse]
          · simp only [h1, h2, ↓reduceIte]; exact hline_symm _ _
      route_simple := fun a b hab => by
        have ha_lt := a.isLt; have hb_lt := b.isLt
        unfold exL6Route
        split_ifs with h1 h2
        · exact (exL6BendRoute_valid (by omega)).1
        · exact (exL6BendRoute_valid (by omega)).1.reverse
        · exact Route.isSimple_line (hpt_inj.ne hab.ne)
      route_noCollinear := fun a b hab => by
        have ha_lt := a.isLt; have hb_lt := b.isLt
        unfold exL6Route
        split_ifs with h1 h2
        · exact (exL6BendRoute_valid (by omega)).2
        · exact (exL6BendRoute_valid (by omega)).2.reverse
        · exact noCollinearBend_line _ _
      vertex_notMem_interior := fun a b hab w => hno_vert a b hab w }

private theorem exL6Drawing_route {a b : Fin 28} (hab : exL6Graph.Adj a b) :
    exL6Drawing.route hab = exL6Route a b := rfl

/-- **Counterexample to literal Lemma 6 (`lemma:max_of_type_2`, `main.tex:660`)**:
On `exL6Graph = K_{2, 26}` with vertex cover `C = {0, 1}` (`k = 2`), every vertex outside `C`
has degree `2` (satisfying the Section 5 standing assumption) and belongs to the degree-`2` type
`T = vcTypeClass exL6Graph C {0, 1}`. With `b = 13` and `β ≡ 1`, there exists a `13`-bend
`β`-restricted RAC drawing `D` of `exL6Graph` in which `26` members of `T` are involved in a
crossing, strictly exceeding the literal `3 * k + 6 + b = 25` bound. -/
theorem not_literal_max_of_type_2 :
    let _ : DecidableRel exL6Graph.Adj := Classical.decRel _
    let C : Finset (Fin 28) := {0, 1}
    exL6Graph.IsVertexCover (C : Set (Fin 28)) ∧
    (∀ w : Fin 28, w ∉ C → exL6Graph.degree w = 2) ∧
    ∃ (D : PolylineDrawing exL6Graph),
      D.IsBRAC 13 (fun _ => 1) ∧
      (let _ : DecidablePred (MemberInvolvedInCrossing D) := Classical.decPred _
       3 * C.card + 6 + 13 <
         ((vcTypeClass exL6Graph C {0, 1}).filter (MemberInvolvedInCrossing D)).card) := by
  classical
  let C : Finset (Fin 28) := {0, 1}
  have hC : exL6Graph.IsVertexCover (C : Set (Fin 28)) := by
    intro a b hab
    rcases hab with ⟨h1, _⟩ | ⟨h1, _⟩
    · left; change a ∈ C; simp only [C, Finset.mem_insert, Finset.mem_singleton]
      exact (show a.val = 0 ∨ a.val = 1 by omega).imp Fin.ext Fin.ext
    · right; change b ∈ C; simp only [C, Finset.mem_insert, Finset.mem_singleton]
      exact (show b.val = 0 ∨ b.val = 1 by omega).imp Fin.ext Fin.ext
  have hdeg2 : ∀ w : Fin 28, w ∉ C → exL6Graph.degree w = 2 := by
    intro w hw
    have hw2 : 2 ≤ w.val := by
      by_contra hlt; push Not at hlt
      apply hw; simp only [C, Finset.mem_insert, Finset.mem_singleton]
      exact (show w.val = 0 ∨ w.val = 1 by omega).imp Fin.ext Fin.ext
    have hnbr : exL6Graph.neighborFinset w = C := by
      ext x
      rw [SimpleGraph.mem_neighborFinset]
      change ((w.val < 2 ∧ 2 ≤ x.val) ∨ (x.val < 2 ∧ 2 ≤ w.val)) ↔ x ∈ C
      simp only [C, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · omega
        · exact (show x.val = 0 ∨ x.val = 1 by omega).imp Fin.ext Fin.ext
      · rintro (rfl | rfl) <;> exact Or.inr ⟨by decide, hw2⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr]; decide
  let D : PolylineDrawing exL6Graph := exL6Drawing
  -- Verify `D.IsBRAC 13 (fun _ => 1)` using `exL6_seg_props`.
  have hD_brac : D.IsBRAC 13 (fun _ => 1) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [D.isRAC_iff]
      intro a b a' b' hab hab' hne i j s t hs ht heq hi hj
      -- Normalize both edges to canonical orientation `(c, w)` with `c < 2 ≤ w`.
      have hnorm : ∀ (x y : Fin 28) (hxy : exL6Graph.Adj x y)
          (k : Fin (D.route hxy).segments) (r : ℝ), r ∈ Set.Icc (0 : ℝ) 1 →
          (D.route hxy).eval k r ∈ routeInterior (D.route hxy) →
          ∃ (c w : Fin 28), c.val < 2 ∧ 2 ≤ w.val ∧ s(x, y) = s(c, w) ∧
            ∃ (h : exL6Graph.Adj c w) (k' : Fin (D.route h).segments) (r' : ℝ),
              r' ∈ Set.Icc (0 : ℝ) 1 ∧ (D.route h).eval k' r' = (D.route hxy).eval k r ∧
              (D.route h).eval k' r' ∈ routeInterior (D.route h) ∧
              (r ∈ Set.Ioo (0 : ℝ) 1 ↔ r' ∈ Set.Ioo (0 : ℝ) 1) ∧
              (segVec (D.route hxy) k = segVec (D.route h) k' ∨
               segVec (D.route hxy) k = -segVec (D.route h) k') := by
        intro x y hxy k r hr hint
        have hxy_or : (x.val < 2 ∧ 2 ≤ y.val) ∨ (y.val < 2 ∧ 2 ≤ x.val) := hxy
        rcases hxy_or with ⟨hx, hy⟩ | ⟨hy, hx⟩
        · exact ⟨x, y, hx, hy, rfl, Or.inl ⟨hx, hy⟩, k, r, hr, rfl, hint, Iff.rfl, Or.inl rfl⟩
        · refine ⟨y, x, hy, hx, Sym2.eq_swap, hxy.symm,
            Fin.cast (congrArg Route.segments (D.route_symm hxy).symm) k.rev, 1 - r,
            ⟨by linarith [hr.2], by linarith [hr.1]⟩, ?_, ?_, ?_, Or.inr ?_⟩
          · have hsym := D.route_symm hxy
            have h1 : ∀ (q rq : Route) (he : rq = q.reverse) (m : Fin q.segments),
                rq.eval (Fin.cast (congrArg Route.segments he.symm) m.rev) (1 - r) =
                  q.eval m r := by
              intro q rq he m; subst he
              have hrev := Route.eval_reverse q
                (Fin.cast (congrArg Route.segments (rfl : q.reverse = q.reverse).symm) m.rev)
                (1 - r)
              refine hrev.trans ?_
              rw [sub_sub_cancel]
              congr 1
              apply Fin.ext
              simp only [Fin.val_rev]
              change q.segments - (m.rev.val + 1) = m.val
              simp only [Fin.val_rev]
              omega
            exact h1 (D.route hxy) (D.route hxy.symm) hsym k
          · have hsym := D.route_symm hxy
            have h1 : ∀ (q rq : Route) (he : rq = q.reverse) (m : Fin q.segments),
                rq.eval (Fin.cast (congrArg Route.segments he.symm) m.rev) (1 - r) =
                  q.eval m r := by
              intro q rq he m; subst he
              have hrev := Route.eval_reverse q
                (Fin.cast (congrArg Route.segments (rfl : q.reverse = q.reverse).symm) m.rev)
                (1 - r)
              refine hrev.trans ?_
              rw [sub_sub_cancel]
              congr 1
              apply Fin.ext
              simp only [Fin.val_rev]
              change q.segments - (m.rev.val + 1) = m.val
              simp only [Fin.val_rev]
              omega
            rw [h1 (D.route hxy) (D.route hxy.symm) hsym k, hsym, routeInterior_reverse]; exact hint
          · constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
          · have hsym := D.route_symm hxy
            have h1 : ∀ (q rq : Route) (he : rq = q.reverse) (m : Fin q.segments),
                segVec q m = -segVec rq (Fin.cast (congrArg Route.segments he.symm) m.rev) := by
              intro q rq he m; subst he
              rw [segVec_eq, segVec_eq]; simp only [Route.reverse]
              have hcast : Fin.cast (congrArg Route.segments rfl) m.rev = m.rev := Fin.ext rfl
              rw [hcast]
              have hm : m.val < q.bends + 1 := m.isLt
              have ha' : m.rev.castSucc.rev = m.succ := by
                ext; simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ, Route.segments] at *
                omega
              have hb' : m.rev.succ.rev = m.castSucc := by
                ext; simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ, Route.segments] at *
                omega
              rw [ha', hb']; ring
            exact h1 (D.route hxy) (D.route hxy.symm) hsym k
      obtain ⟨c₁, w₁, hc1, hw1, hsym1, h1, k₁, s', hs', hev1, hint1, hs_iff, hdir1⟩ :=
        hnorm a b hab i s hs hi
      obtain ⟨c₂, w₂, hc2, hw2, hsym2, h2, k₂, t', ht', hev2, hint2, ht_iff, hdir2⟩ :=
        hnorm a' b' hab' j t ht hj
      have hne' : s(c₁, w₁) ≠ s(c₂, w₂) := by rwa [← hsym1, ← hsym2]
      have heq' : (D.route h1).eval k₁ s' = (D.route h2).eval k₂ t' :=
        hev1.trans (heq.trans hev2.symm)
      -- Classify each canonical segment as one of the 5 families `UW, VW, VZ, UB, BZ`.
      have hseg_class : ∀ (c w : Fin 28) (hc : c.val < 2) (hw : 2 ≤ w.val)
          (h : exL6Graph.Adj c w) (k : Fin (D.route h).segments) (r : ℝ),
          r ∈ Set.Icc (0 : ℝ) 1 → (D.route h).eval k r ∈ routeInterior (D.route h) →
          (c.val = 0 ∧ w.val < 15 ∧ r ∈ Set.Ioo (0 : ℝ) 1 ∧
            (D.route h).eval k r = segPt (-100 : ℂ) (exL6W (w.val - 2)) r ∧
            segVec (D.route h) k = exL6W (w.val - 2) - (-100 : ℂ)) ∨
          (c.val = 1 ∧ w.val < 15 ∧ r ∈ Set.Ioo (0 : ℝ) 1 ∧
            (D.route h).eval k r = segPt (100 : ℂ) (exL6W (w.val - 2)) r ∧
            segVec (D.route h) k = exL6W (w.val - 2) - (100 : ℂ)) ∨
          (c.val = 1 ∧ 15 ≤ w.val ∧ r ∈ Set.Ioo (0 : ℝ) 1 ∧
            (D.route h).eval k r = segPt (100 : ℂ) (exL6Z (w.val - 15)) r ∧
            segVec (D.route h) k = exL6Z (w.val - 15) - (100 : ℂ)) ∨
          (c.val = 0 ∧ 15 ≤ w.val ∧ k.val = 0 ∧ r ∈ Set.Ioc (0 : ℝ) 1 ∧
            (D.route h).eval k r = segPt (-100 : ℂ) (exL6B (w.val - 15)) r ∧
            segVec (D.route h) k = exL6B (w.val - 15) - (-100 : ℂ)) ∨
          (c.val = 0 ∧ 15 ≤ w.val ∧ k.val = 1 ∧ r ∈ Set.Ico (0 : ℝ) 1 ∧
            (D.route h).eval k r = segPt (exL6B (w.val - 15)) (exL6Z (w.val - 15)) r ∧
            segVec (D.route h) k = exL6Z (w.val - 15) - exL6B (w.val - 15)) := by
        intro c w hc hw h k r hr hint
        have hw_lt := w.isLt
        by_cases hc0 : c.val = 0
        · by_cases hw15 : 15 ≤ w.val
          · have hreq : D.route h = exL6BendRoute (w.val - 15) := by
              rw [show D.route h = exL6Route c w from exL6Drawing_route h]
              simp [exL6Route, hc0, hw15]
            have hsub : ∀ (q : Route) (he : q = exL6BendRoute (w.val - 15)) (m : Fin q.segments),
                q.eval m r ∈ routeInterior q →
                (m.val = 0 ∧ r ∈ Set.Ioc (0 : ℝ) 1 ∧
                  q.eval m r = segPt (-100 : ℂ) (exL6B (w.val - 15)) r ∧
                  segVec q m = exL6B (w.val - 15) - (-100 : ℂ)) ∨
                (m.val = 1 ∧ r ∈ Set.Ico (0 : ℝ) 1 ∧
                  q.eval m r = segPt (exL6B (w.val - 15)) (exL6Z (w.val - 15)) r ∧
                  segVec q m = exL6Z (w.val - 15) - exL6B (w.val - 15)) := by
              intro q he m hint'
              subst he
              have hm_lt : m.val < 2 := m.isLt
              by_cases hm0 : m.val = 0
              · left
                have hm' : m = 0 := Fin.ext hm0; subst hm'
                have hr0 : r ≠ 0 := by
                  intro h0; subst h0
                  obtain ⟨k', r', hr', h0', h1', hev⟩ := (mem_routeInterior_iff _ _).mp hint'
                  rcases (exL6BendRoute_valid (by omega)).1 k' 0 r' 0 hr'
                      (Set.left_mem_Icc.mpr zero_le_one) hev with hpos | ⟨ha, _⟩ | ⟨ha, _⟩
                  · apply h0'; simp only [Route.AtEnd, Bool.false_eq_true, ↓reduceIte]
                    rw [hpos]; simp [Route.position]
                  · exact h0' ha
                  · exact h1' ha
                refine ⟨rfl, ⟨lt_of_le_of_ne hr.1 (Ne.symm hr0), hr.2⟩,
                  by rw [Route.eval, exL6BendRoute_pt0 _ (k := (0 : Fin _).castSucc) (by simp),
                    exL6BendRoute_pt1 _ (k := (0 : Fin _).succ) (by simp), segPt_eq_lineMap],
                  by rw [segVec_eq, exL6BendRoute_pt0 _ (k := (0 : Fin _).castSucc) (by simp),
                    exL6BendRoute_pt1 _ (k := (0 : Fin _).succ) (by simp)]⟩
              · right
                have hm1 : m.val = 1 := by omega
                have hm' : m = ⟨1, by simp [exL6BendRoute, Route.segments]⟩ := Fin.ext hm1
                subst hm'
                have hr1 : r ≠ 1 := by
                  intro h1; subst h1
                  obtain ⟨k', r', hr', h0', h1', hev⟩ := (mem_routeInterior_iff _ _).mp hint'
                  rcases (exL6BendRoute_valid (by omega)).1 k'
                      ⟨1, by simp [exL6BendRoute, Route.segments]⟩ r' 1 hr'
                      (Set.right_mem_Icc.mpr zero_le_one) hev with hpos | ⟨ha, _⟩ | ⟨ha, _⟩
                  · apply h1'; simp only [Route.AtEnd, ↓reduceIte]
                    rw [hpos]; simp [Route.position, Route.segments, exL6BendRoute]; norm_num
                  · exact h0' ha
                  · exact h1' ha
                refine ⟨rfl, ⟨hr.1, lt_of_le_of_ne hr.2 hr1⟩,
                  by rw [Route.eval,
                    exL6BendRoute_pt1 _ (k := (⟨1, _⟩ : Fin _).castSucc) (by simp),
                    exL6BendRoute_pt2 _ (k := (⟨1, _⟩ : Fin _).succ) (by simp), segPt_eq_lineMap],
                  by rw [segVec_eq,
                    exL6BendRoute_pt1 _ (k := (⟨1, _⟩ : Fin _).castSucc) (by simp),
                    exL6BendRoute_pt2 _ (k := (⟨1, _⟩ : Fin _).succ) (by simp)]⟩
            rcases hsub (D.route h) hreq k hint with hA | hB
            · right; right; right; left; exact ⟨hc0, hw15, hA⟩
            · right; right; right; right; exact ⟨hc0, hw15, hB⟩
          · have hreq : D.route h = Route.line (-100 : ℂ) (exL6W (w.val - 2)) := by
              rw [show D.route h = exL6Route c w from exL6Drawing_route h]
              simp [exL6Route, exL6Pt, hc0, hw15, show ¬ w.val = 0 by omega,
                show ¬ w.val = 1 by omega, show w.val < 15 by omega]
            have hsub : ∀ (q : Route) (he : q = Route.line (-100 : ℂ) (exL6W (w.val - 2)))
                (m : Fin q.segments),
                q.eval m r ∈ routeInterior q →
                r ∈ Set.Ioo (0 : ℝ) 1 ∧
                q.eval m r = segPt (-100 : ℂ) (exL6W (w.val - 2)) r ∧
                segVec q m = exL6W (w.val - 2) - (-100 : ℂ) := by
              intro q he m hint'; subst he
              have hm0 : m = 0 := Fin.ext (show m.val = 0 by
                have := m.isLt; simp [Route.segments, Route.line] at this; omega)
              subst hm0
              have hr_oo : r ∈ Set.Ioo (0 : ℝ) 1 := by
                rw [Route.eval_line, ← segPt_eq_lineMap, mem_routeInterior_line_iff] at hint'
                obtain ⟨r', hr', hev⟩ := (onOpenSeg_iff _ _ _).mp hint'
                have hre := congrArg Complex.re hev
                rw [segPt_re, segPt_re, exL6W_re] at hre; simp at hre
                have : r = r' := by linarith
                rwa [this]
              refine ⟨hr_oo, by rw [Route.eval_line, ← segPt_eq_lineMap], segVec_line_zero _ _⟩
            left; exact ⟨hc0, by omega, hsub (D.route h) hreq k hint⟩
        · have hc1 : c.val = 1 := by omega
          by_cases hw15 : 15 ≤ w.val
          · have hreq : D.route h = Route.line (100 : ℂ) (exL6Z (w.val - 15)) := by
              rw [show D.route h = exL6Route c w from exL6Drawing_route h]
              simp [exL6Route, exL6Pt, show ¬ w.val = 0 by omega,
                show ¬ w.val = 1 by omega, show ¬ w.val < 15 by omega, hc1]
            have hsub : ∀ (q : Route) (he : q = Route.line (100 : ℂ) (exL6Z (w.val - 15)))
                (m : Fin q.segments),
                q.eval m r ∈ routeInterior q →
                r ∈ Set.Ioo (0 : ℝ) 1 ∧
                q.eval m r = segPt (100 : ℂ) (exL6Z (w.val - 15)) r ∧
                segVec q m = exL6Z (w.val - 15) - (100 : ℂ) := by
              intro q he m hint'; subst he
              have hm0 : m = 0 := Fin.ext (show m.val = 0 by
                have := m.isLt; simp [Route.segments, Route.line] at this; omega)
              subst hm0
              have hr_oo : r ∈ Set.Ioo (0 : ℝ) 1 := by
                rw [Route.eval_line, ← segPt_eq_lineMap, mem_routeInterior_line_iff] at hint'
                obtain ⟨r', hr', hev⟩ := (onOpenSeg_iff _ _ _).mp hint'
                have hre := congrArg Complex.re hev
                rw [segPt_re, segPt_re, exL6Z_re] at hre
                simp only [Complex.re_ofNat] at hre
                have := exL6H_bounds (i := w.val - 15) (by omega)
                have : r = r' := by nlinarith
                rwa [this]
              refine ⟨hr_oo, by rw [Route.eval_line, ← segPt_eq_lineMap], segVec_line_zero _ _⟩
            right; right; left; exact ⟨hc1, hw15, hsub (D.route h) hreq k hint⟩
          · have hreq : D.route h = Route.line (100 : ℂ) (exL6W (w.val - 2)) := by
              rw [show D.route h = exL6Route c w from exL6Drawing_route h]
              simp [exL6Route, exL6Pt, show ¬ w.val = 0 by omega,
                show ¬ w.val = 1 by omega, show w.val < 15 by omega, hc1]
            have hsub : ∀ (q : Route) (he : q = Route.line (100 : ℂ) (exL6W (w.val - 2)))
                (m : Fin q.segments),
                q.eval m r ∈ routeInterior q →
                r ∈ Set.Ioo (0 : ℝ) 1 ∧
                q.eval m r = segPt (100 : ℂ) (exL6W (w.val - 2)) r ∧
                segVec q m = exL6W (w.val - 2) - (100 : ℂ) := by
              intro q he m hint'; subst he
              have hm0 : m = 0 := Fin.ext (show m.val = 0 by
                have := m.isLt; simp [Route.segments, Route.line] at this; omega)
              subst hm0
              have hr_oo : r ∈ Set.Ioo (0 : ℝ) 1 := by
                rw [Route.eval_line, ← segPt_eq_lineMap, mem_routeInterior_line_iff] at hint'
                obtain ⟨r', hr', hev⟩ := (onOpenSeg_iff _ _ _).mp hint'
                have hre := congrArg Complex.re hev
                rw [segPt_re, segPt_re, exL6W_re] at hre; simp at hre
                have : r = r' := by linarith
                rwa [this]
              refine ⟨hr_oo, by rw [Route.eval_line, ← segPt_eq_lineMap], segVec_line_zero _ _⟩
            right; left; exact ⟨hc1, by omega, hsub (D.route h) hreq k hint⟩
      have horth_sign : ∀ {v₁ v₂ : ℂ}, Orthogonal v₁ v₂ →
          (segVec (D.route hab) i = v₁ ∨ segVec (D.route hab) i = -v₁) →
          (segVec (D.route hab') j = v₂ ∨ segVec (D.route hab') j = -v₂) →
          Orthogonal (segVec (D.route hab) i) (segVec (D.route hab') j) := by
        intro v₁ v₂ ho h1' h2'
        rw [orthogonal_iff] at ho ⊢
        rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2' <;> rw [h1', h2'] <;> simp [ho]
      obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12⟩ := exL6_seg_props
      have hw1_isLt := w₁.isLt; have hw2_isLt := w₂.isLt
      have hne_w : c₁.val = c₂.val → w₁.val ≠ w₂.val := fun hc hw => by
        apply hne'; rw [Fin.ext hc, Fin.ext hw]
      rcases hseg_class c₁ w₁ hc1 hw1 h1 k₁ s' hs' hint1 with
          ⟨hc1_0, hw1_lt, hs_oo, hev1', hvec1⟩ | ⟨hc1_1, hw1_lt, hs_oo, hev1', hvec1⟩ |
          ⟨hc1_1, hw1_ge, hs_oo, hev1', hvec1⟩ | ⟨hc1_0, hw1_ge, _, hs_oc, hev1', hvec1⟩ |
          ⟨hc1_0, hw1_ge, _, hs_co, hev1', hvec1⟩ <;>
      rcases hseg_class c₂ w₂ hc2 hw2 h2 k₂ t' ht' hint2 with
          ⟨hc2_0, hw2_lt, ht_oo, hev2', hvec2⟩ | ⟨hc2_1, hw2_lt, ht_oo, hev2', hvec2⟩ |
          ⟨hc2_1, hw2_ge, ht_oo, hev2', hvec2⟩ | ⟨hc2_0, hw2_ge, _, ht_oc, hev2', hvec2⟩ |
          ⟨hc2_0, hw2_ge, _, ht_co, hev2', hvec2⟩ <;>
      rw [hev1', hev2'] at heq'
      · exact (p1 _ _ (by omega) (by omega) (by have := hne_w (by omega); omega)
          ((segProperCrosses_iff _ _ _ _).mpr ⟨s', hs_oo, t', ht_oo, heq'⟩)).elim
      · exact (p3 _ _ (by omega) (by omega)
          ((segProperCrosses_iff _ _ _ _).mpr ⟨s', hs_oo, t', ht_oo, heq'⟩)).elim
      · exact (p6 _ _ (by omega) (by omega)
          ((segProperCrosses_iff _ _ _ _).mpr ⟨t', ht_oo, s', hs_oo, heq'.symm⟩)).elim
      · exact (p8 _ _ (by omega) (by omega) t' ht_oc s' hs_oo heq'.symm).elim
      · by_cases hij : w₂.val - 15 = w₁.val - 2
        · rw [hij] at heq' hvec2
          obtain ⟨ht_oo, horth⟩ := p12 _ (by omega) t' ht_co s' hs_oo heq'.symm
          refine ⟨hs_iff.mpr hs_oo, ht_iff.mpr ht_oo, horth_sign ?_ (by rwa [hvec1] at hdir1)
            (by rwa [hvec2] at hdir2)⟩
          rw [orthogonal_iff, dot2_comm, ← orthogonal_iff]; exact horth
        · exact ((p11 _ _ (by omega) (by omega) hij t' ht_co).2.1 s' hs_oo heq'.symm).elim
      · exact (p3 _ _ (by omega) (by omega)
          ((segProperCrosses_iff _ _ _ _).mpr ⟨t', ht_oo, s', hs_oo, heq'.symm⟩)).elim
      · exact (p2 _ _ (by omega) (by omega) (by have := hne_w (by omega); omega)
          ((segProperCrosses_iff _ _ _ _).mpr ⟨s', hs_oo, t', ht_oo, heq'⟩)).elim
      · exact (p5 _ _ (by omega) (by omega)
          ((segProperCrosses_iff _ _ _ _).mpr ⟨t', ht_oo, s', hs_oo, heq'.symm⟩)).elim
      · exact ((p7 _ _ (by omega) (by omega) t' ht_oc s' hs_oo).1 heq'.symm).elim
      · exact ((p10 _ _ (by omega) (by omega) t' ht_co s' hs_oo).1 heq'.symm).elim
      · exact (p6 _ _ (by omega) (by omega)
          ((segProperCrosses_iff _ _ _ _).mpr ⟨s', hs_oo, t', ht_oo, heq'⟩)).elim
      · exact (p5 _ _ (by omega) (by omega)
          ((segProperCrosses_iff _ _ _ _).mpr ⟨s', hs_oo, t', ht_oo, heq'⟩)).elim
      · exact (p4 _ _ (by omega) (by omega) (by have := hne_w (by omega); omega)
          ((segProperCrosses_iff _ _ _ _).mpr ⟨s', hs_oo, t', ht_oo, heq'⟩)).elim
      · exact ((p7 _ _ (by omega) (by omega) t' ht_oc s' hs_oo).2 heq'.symm).elim
      · exact ((p10 _ _ (by omega) (by omega) t' ht_co s' hs_oo).2 heq'.symm).elim
      · exact (p8 _ _ (by omega) (by omega) s' hs_oc t' ht_oo heq').elim
      · exact ((p7 _ _ (by omega) (by omega) s' hs_oc t' ht_oo).1 heq').elim
      · exact ((p7 _ _ (by omega) (by omega) s' hs_oc t' ht_oo).2 heq').elim
      · exact (p9 _ _ (by omega) (by omega) (by have := hne_w (by omega); omega)
          s' hs_oc t' ht_oc heq').elim
      · exact ((p11 _ _ (by omega) (by omega) (by have := hne_w (by omega); omega)
          t' ht_co).1 s' hs_oc heq'.symm).elim
      · by_cases hij : w₁.val - 15 = w₂.val - 2
        · rw [hij] at heq' hvec1
          obtain ⟨hs_oo, horth⟩ := p12 _ (by omega) s' hs_co t' ht_oo heq'
          exact ⟨hs_iff.mpr hs_oo, ht_iff.mpr ht_oo,
            horth_sign horth (by rwa [hvec1] at hdir1) (by rwa [hvec2] at hdir2)⟩
        · exact ((p11 _ _ (by omega) (by omega) hij s' hs_co).2.1 t' ht_oo heq').elim
      · exact ((p10 _ _ (by omega) (by omega) s' hs_co t' ht_oo).1 heq').elim
      · exact ((p10 _ _ (by omega) (by omega) s' hs_co t' ht_oo).2 heq').elim
      · exact ((p11 _ _ (by omega) (by omega) (by have := hne_w (by omega); omega)
          s' hs_co).1 t' ht_oc heq').elim
      · exact ((p11 _ _ (by omega) (by omega) (by have := hne_w (by omega); omega)
          s' hs_co).2.2 t' ht_co heq').elim
    · intro a b hab
      change (exL6Route a b).bends ≤ 1
      unfold exL6Route; split_ifs <;> simp [exL6BendRoute, Route.line, Route.reverse]
    · rw [D.totalBends_eq_sum]
      let bentEdges : Finset exL6Graph.edgeSet :=
        Finset.univ.filter fun e => 0 < D.edgeBends e
      have hsub : bentEdges ⊆ (Finset.univ : Finset (Fin 13)).image fun i =>
          ⟨s(0, ⟨15 + i.val, by omega⟩), Or.inl ⟨by simp, by dsimp; omega⟩⟩ := by
        intro e he
        have hpos := (Finset.mem_filter.mp he).2
        rcases e with ⟨e, he'⟩
        induction e using Sym2.ind with
        | _ a b =>
          have hab : exL6Graph.Adj a b := he'
          have ha_lt := a.isLt; have hb_lt := b.isLt
          change 0 < D.edgeBends ⟨s(a, b), hab⟩ at hpos
          rw [D.edgeBends_mk hab] at hpos
          change 0 < (exL6Route a b).bends at hpos
          unfold exL6Route at hpos
          split_ifs at hpos with h1 h2
          · refine Finset.mem_image.mpr ⟨⟨b.val - 15, by omega⟩, Finset.mem_univ _, Subtype.ext ?_⟩
            dsimp only
            have ha0 : a = 0 := Fin.ext h1.1
            have hb' : (⟨15 + (b.val - 15), by omega⟩ : Fin 28) = b := Fin.ext (by dsimp; omega)
            exact congrArg₂ (fun x y => s(x, y)) ha0.symm hb'
          · refine Finset.mem_image.mpr ⟨⟨a.val - 15, by omega⟩, Finset.mem_univ _, Subtype.ext ?_⟩
            dsimp only
            have hb0 : b = 0 := Fin.ext h2.1
            have ha' : (⟨15 + (a.val - 15), by omega⟩ : Fin 28) = a := Fin.ext (by dsimp; omega)
            exact (congrArg₂ (fun x y => s(x, y)) hb0.symm ha').trans Sym2.eq_swap
          · simp [Route.line] at hpos
      have hcard : bentEdges.card ≤ 13 :=
        (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
      have hsum : ∑ e : exL6Graph.edgeSet, D.edgeBends e = ∑ e ∈ bentEdges, D.edgeBends e := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun e _ hn => ?_
        by_contra hnz; exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hnz⟩)
      rw [hsum]
      calc ∑ e ∈ bentEdges, D.edgeBends e
          ≤ ∑ _e ∈ bentEdges, 1 := Finset.sum_le_sum fun e _ => by
            rcases e with ⟨e, he'⟩; induction e using Sym2.ind with
            | _ a b =>
              change D.edgeBends ⟨s(a, b), he'⟩ ≤ 1
              rw [D.edgeBends_mk he']; change (exL6Route a b).bends ≤ 1
              unfold exL6Route; split_ifs <;> simp [exL6BendRoute, Route.line, Route.reverse]
        _ = bentEdges.card := by simp
        _ ≤ 13 := hcard
  -- Every vertex `w` with `2 ≤ w.val` belongs to `vcTypeClass exL6Graph C {0, 1}` AND crosses!
  refine ⟨hC, ?_, D, hD_brac, ?_⟩
  · intro w hw; convert hdeg2 w hw
  have hC_card : C.card = 2 := by decide
  have hall_cross : ∀ w : Fin 28, 2 ≤ w.val →
      w ∈ (vcTypeClass exL6Graph C {0, 1}).filter (MemberInvolvedInCrossing D) := by
    intro w hw
    have hw_lt := w.isLt
    have hwC : w ∉ C := by
      simp only [C, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => by subst h; omega, fun h => by subst h; omega⟩
    have hwT : w ∈ vcTypeClass exL6Graph C {0, 1} := by
      rw [mem_vcTypeClass_iff]; refine ⟨hwC, ?_⟩
      ext x; simp only [mem_vcType_iff, C, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact fun h => h.1
      · rintro (rfl | rfl) <;> exact ⟨by tauto, Or.inr ⟨by decide, hw⟩⟩
    refine Finset.mem_filter.mpr ⟨hwT, ?_⟩
    -- Pair `w_i = 2 + i` with `z_i = 15 + i`: `(0, w_i)` and `(0, z_i)` cross at `M_i`.
    have hpair_cross : ∀ (i : ℕ) (hi : i < 13),
        let wi : Fin 28 := ⟨2 + i, by omega⟩
        let zi : Fin 28 := ⟨15 + i, by omega⟩
        have hwi : exL6Graph.Adj wi 0 := Or.inr ⟨by decide, by dsimp [wi]; omega⟩
        have hzi : exL6Graph.Adj zi 0 := Or.inr ⟨by decide, by dsimp [zi]; omega⟩
        s(wi, 0) ≠ s(zi, 0) ∧
        ∃ z, z ∈ routeInterior (D.route hwi) ∧ z ∈ routeInterior (D.route hzi) := by
      intro i hi wi zi hwi hzi
      refine ⟨fun h => by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · have := congrArg Fin.val h1; simp [wi, zi] at this
        · have := congrArg Fin.val h1; simp [wi] at this,
        segPt (-100 : ℂ) (exL6W i) (99 / 100), ?_, ?_⟩
      · have hsym : D.route hwi = (Route.line (-100 : ℂ) (exL6W i)).reverse := by
          rw [D.route_symm hwi.symm,
            show D.route hwi.symm = exL6Route 0 wi from exL6Drawing_route _]
          congr 1; simp [exL6Route, exL6Pt, wi, show ¬ 15 ≤ 2 + i by omega,
            show ¬ 2 + i = 1 by omega, show 2 + i < 15 by omega]
        rw [hsym, routeInterior_reverse, mem_routeInterior_line_iff]
        exact (onOpenSeg_iff _ _ _).mpr ⟨99 / 100, by norm_num, rfl⟩
      · have hsym : D.route hzi = (exL6BendRoute i).reverse := by
          rw [show D.route hzi = exL6Route zi 0 from exL6Drawing_route hzi]
          simp [exL6Route, zi]
        rw [hsym, routeInterior_reverse, mem_routeInterior_iff]
        refine ⟨⟨1, by simp [exL6BendRoute, Route.segments]⟩, 1 / 2, by norm_num,
          by simp [Route.AtEnd, Route.position]; norm_num,
          by simp [Route.AtEnd, Route.position, Route.segments, exL6BendRoute]; norm_num, ?_⟩
        rw [Route.eval, exL6BendRoute_pt1 i (by simp), exL6BendRoute_pt2 i (by simp),
          ← segPt_eq_lineMap]
        apply Complex.ext
        · rw [segPt_re, segPt_re, exL6B_re, exL6Z_re, exL6W_re]; simp; ring
        · rw [segPt_im, segPt_im, exL6B_im, exL6Z_im, exL6W_im]; simp; ring
    by_cases hw15 : w.val < 15
    · obtain ⟨hne, z, hz1, hz2⟩ := hpair_cross (w.val - 2) (by omega)
      have hw_eq : (⟨2 + (w.val - 2), by omega⟩ : Fin 28) = w := Fin.ext (by dsimp; omega)
      rw [memberInvolvedInCrossing_iff]
      refine ⟨⟨15 + (w.val - 2), by omega⟩, 0, Or.inr ⟨by decide, by dsimp; omega⟩,
        (memberCrossesEdge_iff D w _).mpr ⟨0, Or.inr ⟨by decide, hw⟩, hw_eq ▸ hne, z, ?_, hz2⟩⟩
      rwa [show D.route (Or.inr ⟨by decide, hw⟩ : exL6Graph.Adj w 0) = exL6Route w 0 from
        exL6Drawing_route _, ← hw_eq]
    · obtain ⟨hne, z, hz1, hz2⟩ := hpair_cross (w.val - 15) (by omega)
      have hw_eq : (⟨15 + (w.val - 15), by omega⟩ : Fin 28) = w := Fin.ext (by dsimp; omega)
      rw [memberInvolvedInCrossing_iff]
      refine ⟨⟨2 + (w.val - 15), by omega⟩, 0, Or.inr ⟨by decide, by dsimp; omega⟩,
        (memberCrossesEdge_iff D w _).mpr ⟨0, Or.inr ⟨by decide, hw⟩, (hw_eq ▸ hne).symm, z,
          ?_, hz1⟩⟩
      rwa [show D.route (Or.inr ⟨by decide, hw⟩ : exL6Graph.Adj w 0) = exL6Route w 0 from
        exL6Drawing_route _, ← hw_eq]
  have hsub26 : (Finset.univ.filter fun w : Fin 28 => 2 ≤ w.val) ⊆
      (vcTypeClass exL6Graph C {0, 1}).filter (MemberInvolvedInCrossing D) := fun w hw =>
    hall_cross w (Finset.mem_filter.mp hw).2
  have h26 : (Finset.univ.filter fun w : Fin 28 => 2 ≤ w.val).card = 26 := by decide
  have hle := Finset.card_le_card hsub26
  suffices hlt : 3 * C.card + 6 + 13 <
      ((vcTypeClass exL6Graph C {0, 1}).filter (MemberInvolvedInCrossing D)).card by
    convert hlt
  omega

end Papers.arxiv_2308_10600
