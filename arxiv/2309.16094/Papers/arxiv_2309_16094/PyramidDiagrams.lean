module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey B. Campbell, "Visible Point Vector
   Partition Identities for Hyperpyramid Lattices", arXiv:2309.16094,
   https://arxiv.org/abs/2309.16094. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_16094.ConeVPV

import Mathlib.Tactic.FinCases

/-!
# Compiled Lattice Array Diagrams (`\eqref{21.09a}`, `\eqref{21.20a}`, `\eqref{21.09ra}`)

Formalization in Lean with standard Lean axioms of the three compiled lattice-vector diagrams in
Geoffrey B. Campbell's *"Visible Point Vector Partition Identities for Hyperpyramid Lattices"*
(`arXiv:2309.16094`, `main.tex`), verifying every visible point
vector (VPV) bolding, layer count, and printed typographical discrepancy:

1. **Section 4 (`\eqref{21.09a}`, `main.tex` lines 857–902)**: `3D` positive closed square-pyramid
   layers `posLeLayer 2 k` for `1 ≤ k ≤ 6` (`1 + 4 + 9 + 16 + 25 + 36 = 91` points with VPV
   counts `1, 3, 8, 12, 24, 24`), together with the layer-5 printing duplicate `(1, 2, 5)`
   replacing `(5, 2, 5)`.
2. **Section 6 (`\eqref{21.20a}`, `main.tex` lines 1354–1364)**: `2D` inverted right-triangle
   apex `(0, 0)` and layers `rightAllLayer 1 k` for `1 ≤ k ≤ 5` (`36` points with VPV counts
   `0; 3, 2, 4, 4, 8`), matching every bolded/unbolded entry in the compiled array.
3. **Section 7 (`\eqref{21.09ra}`, `main.tex` lines 1693–1721)**: `3D` inverted right-square-pyramid
   apex `(0, 0, 0)`, full layers `k = 1, 2, 3` (`9, 25, 49` points with `9, 16, 40` VPVs), the `15`
   printed bottom-diagonal entries of `k = 3`, and the layer-2 printing error substituting invalid
   `(1, 3, 2)` and duplicated `(2, 0, 2)` for the true VPVs `(1, 0, 2)` and `(2, 1, 2)`.
-/

@[expose] public section

namespace Papers.arxiv_2309_16094

open Finset

/-! ### 1. Layer VPV Counting Reductions for 3D Square Pyramids -/

private lemma card_posLeLayer_two_vpv (k : ℕ) :
    #{a ∈ posLeLayer 2 k | IsNatVPV a} =
      #{p ∈ Finset.Icc 1 k ×ˢ Finset.Icc 1 k | Nat.gcd p.1 (Nat.gcd p.2 k) = 1} := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hpos : posLeLayer 2 0 = ∅ := Finset.card_eq_zero.mp (card_posLeLayer_zero 2)
    have hprod : Finset.Icc 1 0 ×ˢ Finset.Icc 1 0 = ∅ := by decide
    rw [hpos, hprod]; simp
  · refine Finset.card_bij (fun a _ ↦ (a 0, a 1)) ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter, mem_posLeLayer] at ha
      have haP := (mem_posLePyramid_2_iff a).mp ha.1.1
      have hlast : a 2 = k := ha.1.2
      have hvpv := (isNatVPV_fin3_iff a).mp ha.2
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      simp only [hlast] at hvpv
      exact ⟨⟨⟨haP.1, hlast ▸ haP.2.2.1⟩, ⟨haP.2.1, hlast ▸ haP.2.2.2⟩⟩, hvpv⟩
    · intro a ha b hb hab
      rw [Finset.mem_filter, mem_posLeLayer] at ha hb
      have h0 : a 0 = b 0 := congrArg Prod.fst hab
      have h1 : a 1 = b 1 := congrArg Prod.snd hab
      ext i; fin_cases i
      · exact h0
      · exact h1
      · exact ha.1.2.trans hb.1.2.symm
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
      refine ⟨![p.1, p.2, k], ?_, rfl⟩
      rw [Finset.mem_filter, mem_posLeLayer, mem_posLePyramid_2_iff, isNatVPV_fin3_iff]
      exact ⟨⟨⟨hp.1.1.1, hp.1.2.1, hp.1.1.2, hp.1.2.2⟩, rfl⟩, by simpa using hp.2⟩

private lemma card_rightAllLayer_two_vpv {k : ℕ} (hk : 1 ≤ k) :
    #{a ∈ rightAllLayer 2 k | IsVPV a} =
      #{p ∈ Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k |
        Nat.gcd p.1.natAbs (Nat.gcd p.2.natAbs k) = 1} := by
  refine Finset.card_bij (fun a _ ↦ (a 0, a 1)) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter, mem_rightAllLayer] at ha
    have haP := (mem_rightPyramidAll_2_iff a).mp ha.1.1
    have hlast : a 2 = (k : ℤ) := ha.1.2
    have hvpv := (isVPV_fin3_iff a).mp ha.2
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc,
      ← abs_le, ← abs_le, ← hlast]
    exact ⟨⟨haP.1, haP.2.1⟩,
      by simpa [hlast, Int.natAbs_natCast] using hvpv⟩
  · intro a ha b hb hab
    rw [Finset.mem_filter, mem_rightAllLayer] at ha hb
    have h0 : a 0 = b 0 := congrArg Prod.fst hab
    have h1 : a 1 = b 1 := congrArg Prod.snd hab
    ext i; fin_cases i
    · exact h0
    · exact h1
    · exact ha.1.2.trans hb.1.2.symm
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc,
      ← abs_le, ← abs_le] at hp
    refine ⟨![p.1, p.2, (k : ℤ)], ?_, rfl⟩
    rw [Finset.mem_filter, mem_rightAllLayer, mem_rightPyramidAll_2_iff, isVPV_fin3_iff]
    exact ⟨⟨⟨by simpa using hp.1.1, by simpa using hp.1.2,
        by simpa using (by exact_mod_cast hk : (1 : ℤ) ≤ k)⟩, rfl⟩,
      by simpa [Int.natAbs_natCast] using hp.2⟩

/-! ### 2. Section 4 Diagram `\eqref{21.09a}` (`main.tex`, lines 857–902) -/

/-- Exact non-VPV `(a, b)` pairs in layer `k` (`1 ≤ k ≤ 6`) of diagram `\eqref{21.09a}`. -/
def diagram21_09aNonVPV (k : ℕ) : Finset (ℕ × ℕ) :=
  match k with
  | 1 => ∅
  | 2 => {(2, 2)}
  | 3 => {(3, 3)}
  | 4 => {(2, 2), (2, 4), (4, 2), (4, 4)}
  | 5 => {(5, 5)}
  | 6 =>
      ((Finset.Icc 1 3 ×ˢ Finset.Icc 1 3).image fun p ↦ (2 * p.1, 2 * p.2)) ∪
        ((Finset.Icc 1 2 ×ˢ Finset.Icc 1 2).image fun p ↦ (3 * p.1, 3 * p.2))
  | _ => ∅

/-- Exact printed layer-5 entries (`k = 5`, lines 872–880 of `main.tex`) of `\eqref{21.09a}`,
recorded as `(isBolded, (a, b, c))`. -/
def diagram21_09aLayer5Printed : List (Bool × (ℕ × ℕ × ℕ)) :=
  [ (true, (1, 5, 5)), (true, (1, 4, 5)), (true, (2, 5, 5)), (true, (1, 3, 5)),
    (true, (2, 4, 5)), (true, (3, 5, 5)), (true, (1, 2, 5)), (true, (2, 3, 5)),
    (true, (3, 4, 5)), (true, (4, 5, 5)), (true, (1, 1, 5)), (true, (2, 2, 5)),
    (true, (3, 3, 5)), (true, (4, 4, 5)), (false, (5, 5, 5)), (true, (2, 1, 5)),
    (true, (3, 2, 5)), (true, (4, 3, 5)), (true, (5, 4, 5)), (true, (3, 1, 5)),
    (true, (4, 2, 5)), (true, (5, 3, 5)), (true, (4, 1, 5)), (true, (1, 2, 5)),
    (true, (5, 1, 5)) ]

/-- Exact VPV counts `1, 3, 8, 12, 24, 24` for layers `k = 1..6` of `posLeLayer 2 k`
in `\eqref{21.09a}`. -/
theorem diagram21_09a_vpv_counts :
    #{a ∈ posLeLayer 2 1 | IsNatVPV a} = 1 ∧
    #{a ∈ posLeLayer 2 2 | IsNatVPV a} = 3 ∧
    #{a ∈ posLeLayer 2 3 | IsNatVPV a} = 8 ∧
    #{a ∈ posLeLayer 2 4 | IsNatVPV a} = 12 ∧
    #{a ∈ posLeLayer 2 5 | IsNatVPV a} = 24 ∧
    #{a ∈ posLeLayer 2 6 | IsNatVPV a} = 24 := by
  simp_rw [card_posLeLayer_two_vpv]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Exact non-VPV set classification across all `91` lattice points in layers `k = 1..6` of
`\eqref{21.09a}`: `(a, b) ∈ [1..k]^2` fails `IsNatVPV ![a, b, k]` iff
`(a, b) ∈ diagram21_09aNonVPV k`. -/
theorem diagram21_09a_nonVPV_classification (k : ℕ) (hk1 : 1 ≤ k) (hk6 : k ≤ 6) :
    {p ∈ Finset.Icc 1 k ×ˢ Finset.Icc 1 k | ¬IsNatVPV ![p.1, p.2, k]} =
      diagram21_09aNonVPV k := by
  have hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Exact correspondence and layer-5 printing erratum check for `\eqref{21.09a}`:
1. All `25` boldings in `diagram21_09aLayer5Printed` agree with `IsNatVPV`.
2. `(1, 2, 5)` is printed twice (lines 875 and 879 of `main.tex`), replacing `(5, 2, 5)`.
3. `![5, 2, 5]` is a genuine VPV in `posLeLayer 2 5`, yet is omitted from
   `diagram21_09aLayer5Printed`. -/
theorem diagram21_09a_layer5_mismatch :
    diagram21_09aLayer5Printed.length = 25 ∧
    (∀ entry ∈ diagram21_09aLayer5Printed,
      entry.1 = decide (IsNatVPV ![entry.2.1, entry.2.2.1, entry.2.2.2])) ∧
    diagram21_09aLayer5Printed.count (true, (1, 2, 5)) = 2 ∧
    (∀ b : Bool, (b, (5, 2, 5)) ∉ diagram21_09aLayer5Printed) ∧
    ![5, 2, 5] ∈ posLeLayer 2 5 ∧
    IsNatVPV ![5, 2, 5] := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, by decide⟩
  rw [mem_posLeLayer, mem_posLePyramid_2_iff]
  decide

/-! ### 3. Section 6 Diagram `\eqref{21.20a}` (`main.tex`, lines 1354–1364) -/

/-- All `36` printed entries (`(0, 0)` and layers `k = 1..5`) of diagram `\eqref{21.20a}`
(`main.tex`, lines 1357–1362), recorded as `(isBolded, (j, k))`. -/
def diagram21_20aPrinted : List (Bool × (ℤ × ℕ)) :=
  [ (false, (-5, 5)), (true, (-4, 5)), (true, (-3, 5)), (true, (-2, 5)),
    (true, (-1, 5)), (false, (0, 5)), (true, (1, 5)), (true, (2, 5)),
    (true, (3, 5)), (true, (4, 5)), (false, (5, 5)),
    (false, (-4, 4)), (true, (-3, 4)), (false, (-2, 4)), (true, (-1, 4)),
    (false, (0, 4)), (true, (1, 4)), (false, (2, 4)), (true, (3, 4)),
    (false, (4, 4)),
    (false, (-3, 3)), (true, (-2, 3)), (true, (-1, 3)), (false, (0, 3)),
    (true, (1, 3)), (true, (2, 3)), (false, (3, 3)),
    (false, (-2, 2)), (true, (-1, 2)), (false, (0, 2)), (true, (1, 2)),
    (false, (2, 2)),
    (true, (-1, 1)), (true, (0, 1)), (true, (1, 1)),
    (false, (0, 0)) ]

/-- Complete verification of the `2D` inverted-triangle diagram `\eqref{21.20a}`:
1. The apex `(0, 0)` lies outside `RightPyramidAll 1` and is not a VPV.
2. Every one of the `36` printed entries agrees with `IsVPV ![j, (k : ℤ)]` and covers
   `{0} ∪ ⋃_{1 ≤ k ≤ 5} rightAllLayer 1 k` without omission or duplication.
3. The layer VPV counts are `3, 2, 4, 4, 8` (`2 * φ(k)` for `k ≥ 2`, `3` at `k = 1`). -/
theorem diagram21_20a_exact :
    (![(0 : ℤ), 0] ∉ RightPyramidAll 1 ∧ ¬IsVPV ![(0 : ℤ), 0]) ∧
    diagram21_20aPrinted.length = 36 ∧
    (∀ entry ∈ diagram21_20aPrinted,
      entry.1 = decide (IsVPV ![entry.2.1, (entry.2.2 : ℤ)]) ∧
      (entry.2.2 = 0 → entry.2.1 = 0) ∧
      (1 ≤ entry.2.2 → ![entry.2.1, (entry.2.2 : ℤ)] ∈ rightAllLayer 1 entry.2.2)) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 5 → ∀ j ∈ Finset.Icc (-(k : ℤ)) k,
      diagram21_20aPrinted.count (decide (IsVPV ![j, (k : ℤ)]), (j, k)) = 1) ∧
    #{a ∈ rightAllLayer 1 1 | IsVPV a} = 3 ∧
    #{a ∈ rightAllLayer 1 2 | IsVPV a} = 2 ∧
    #{a ∈ rightAllLayer 1 3 | IsVPV a} = 4 ∧
    #{a ∈ rightAllLayer 1 4 | IsVPV a} = 4 ∧
    #{a ∈ rightAllLayer 1 5 | IsVPV a} = 8 := by
  refine ⟨⟨fun h ↦ by have h1 := h.2; simp at h1, by decide⟩, by decide, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro entry hent
    have hchk : ∀ e ∈ diagram21_20aPrinted,
        e.1 = decide (IsVPV ![e.2.1, (e.2.2 : ℤ)]) ∧ e.2.2 ≤ 5 ∧
        |e.2.1| ≤ (e.2.2 : ℤ) := by decide
    obtain ⟨hb, _, habs⟩ := hchk entry hent
    refine ⟨hb, fun hk0 ↦ by rw [hk0, Int.ofNat_zero, abs_nonpos_iff] at habs; exact habs,
      fun hk1 ↦ ?_⟩
    rw [mem_rightAllLayer, mem_rightPyramidAll_1_iff]
    exact ⟨⟨by simpa using habs, by simpa using (by exact_mod_cast hk1 : (1 : ℤ) ≤ entry.2.2)⟩,
      rfl⟩
  · intro k hk1 hk5 j hj
    have htab : ∀ p ∈ ((Finset.Icc 1 5).biUnion fun k : ℕ ↦
        (Finset.Icc (-(k : ℤ)) k).map ⟨fun j ↦ (j, k), fun a b h ↦ (Prod.ext_iff.mp h).1⟩),
        diagram21_20aPrinted.count
          (decide (IsVPV ![p.1, (p.2 : ℤ)]), p) = 1 := by decide
    exact htab (j, k) (Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hk5⟩,
      Finset.mem_map.mpr ⟨j, hj, rfl⟩⟩)
  · exact card_rightAllLayer_one_vpv_one
  · rw [card_rightAllLayer_one_vpv_of_two_le (by decide)]; decide
  · rw [card_rightAllLayer_one_vpv_of_two_le (by decide)]; decide
  · rw [card_rightAllLayer_one_vpv_of_two_le (by decide)]; decide
  · rw [card_rightAllLayer_one_vpv_of_two_le (by decide)]; decide

/-! ### 4. Section 7 Diagram `\eqref{21.09ra}` (`main.tex`, lines 1693–1721) -/

/-- The `15` printed bottom-diagonal entries in layer `k = 3` (`x - y ∈ {2, 3, 4}`) of diagram
`\eqref{21.09ra}` (`main.tex`, lines 1697–1701). -/
def diagram21_09raLayer3PartialPrinted : List (Bool × (ℤ × ℤ × ℤ)) :=
  [ (true, (-1, -3, 3)), (true, (0, -2, 3)), (true, (1, -1, 3)), (true, (2, 0, 3)),
    (true, (3, 1, 3)),
    (false, (0, -3, 3)), (true, (1, -2, 3)), (true, (2, -1, 3)), (false, (3, 0, 3)),
    (true, (1, -3, 3)), (true, (2, -2, 3)), (true, (3, -1, 3)),
    (true, (2, -3, 3)), (true, (3, -2, 3)),
    (false, (3, -3, 3)) ]

/-- All `25` printed layer-2 entries (`main.tex`, lines 1703–1711) of `\eqref{21.09ra}`,
recorded as `(isBolded, (x, y, z))`. -/
def diagram21_09raLayer2Printed : List (Bool × (ℤ × ℤ × ℤ)) :=
  [ (false, (-2, 2, 2)), (true, (-2, 1, 2)), (true, (-1, 2, 2)), (false, (-2, 0, 2)),
    (true, (-1, 1, 2)), (false, (0, 2, 2)), (true, (-2, -1, 2)), (true, (-1, 0, 2)),
    (true, (0, 1, 2)), (true, (1, 2, 2)), (false, (-2, -2, 2)), (true, (-1, -1, 2)),
    (false, (0, 0, 2)), (true, (1, 1, 2)), (false, (2, 2, 2)), (true, (-1, -2, 2)),
    (true, (0, -1, 2)), (true, (1, 3, 2)), (false, (2, 0, 2)), (false, (0, -2, 2)),
    (true, (1, -1, 2)), (false, (2, 0, 2)), (true, (1, -2, 2)), (true, (2, -1, 2)),
    (false, (2, -2, 2)) ]

/-- Exact `3D` right-pyramid diagram verification for `\eqref{21.09ra}`:
1. Apex `(0, 0, 0)` lies outside `RightPyramidAll 2` and is not a VPV.
2. Layer counts: `k = 1` has `9` VPVs out of `9`; `k = 2` has `16` VPVs out of `25` (exact
   non-VPVs `{-2, 0, 2} × {-2, 0, 2}`); `k = 3` has `40` VPVs out of `49` (exact non-VPVs
   `{-3, 0, 3} × {-3, 0, 3}`).
3. All `15` printed bottom-diagonal entries of `k = 3` match `rightAllLayer 2 3` and `IsVPV` (`12`
   VPVs and `3` non-VPVs). -/
theorem diagram21_09ra_exact_layers :
    (![(0 : ℤ), 0, 0] ∉ RightPyramidAll 2 ∧ ¬IsVPV ![(0 : ℤ), 0, 0]) ∧
    #{a ∈ rightAllLayer 2 1 | IsVPV a} = 9 ∧
    #{a ∈ rightAllLayer 2 2 | IsVPV a} = 16 ∧
    #{a ∈ rightAllLayer 2 3 | IsVPV a} = 40 ∧
    {p ∈ Finset.Icc (-2 : ℤ) 2 ×ˢ Finset.Icc (-2 : ℤ) 2 | ¬IsVPV ![p.1, p.2, 2]} =
      ({-2, 0, 2} : Finset ℤ) ×ˢ {-2, 0, 2} ∧
    {p ∈ Finset.Icc (-3 : ℤ) 3 ×ˢ Finset.Icc (-3 : ℤ) 3 | ¬IsVPV ![p.1, p.2, 3]} =
      ({-3, 0, 3} : Finset ℤ) ×ˢ {-3, 0, 3} ∧
    diagram21_09raLayer3PartialPrinted.length = 15 ∧
    (∀ entry ∈ diagram21_09raLayer3PartialPrinted,
      entry.1 = decide (IsVPV ![entry.2.1, entry.2.2.1, entry.2.2.2]) ∧
      ![entry.2.1, entry.2.2.1, entry.2.2.2] ∈ rightAllLayer 2 3) := by
  refine ⟨⟨fun h ↦ by have h1 := h.2; simp at h1, by decide⟩, ?_, ?_, ?_, by decide, by decide,
    by decide, ?_⟩
  · rw [card_rightAllLayer_two_vpv (by decide)]; decide
  · rw [card_rightAllLayer_two_vpv (by decide)]; decide
  · rw [card_rightAllLayer_two_vpv (by decide)]; decide
  · intro entry hent
    have hchk : ∀ e ∈ diagram21_09raLayer3PartialPrinted,
        e.1 = decide (IsVPV ![e.2.1, e.2.2.1, e.2.2.2]) ∧
        |e.2.1| ≤ 3 ∧ |e.2.2.1| ≤ 3 ∧ e.2.2.2 = 3 := by decide
    obtain ⟨hb, hx, hy, hz⟩ := hchk entry hent
    refine ⟨hb, ?_⟩
    rw [mem_rightAllLayer, mem_rightPyramidAll_2_iff]
    exact ⟨⟨by simpa [hz] using hx, by simpa [hz] using hy, by simp [hz]⟩, by simp [hz]⟩

/-- Exact layer-2 printing errata check for `\eqref{21.09ra}` (`main.tex` line 1708):
1. All `25` printed boldings agree with `IsVPV`.
2. `(1, 3, 2)` is printed bolded, yet `![1, 3, 2] ∉ RightPyramidAll 2` (`|3| > 2`).
3. `(2, 0, 2)` is printed twice (lines 1708 and 1709 of `main.tex`).
4. True VPVs `![1, 0, 2]` and `![2, 1, 2]` in `rightAllLayer 2 2` are omitted, leaving only
   `15` bolded entries (`14` in `rightAllLayer 2 2`) instead of `16`. -/
theorem diagram21_09ra_layer2_mismatch :
    diagram21_09raLayer2Printed.length = 25 ∧
    (∀ entry ∈ diagram21_09raLayer2Printed,
      entry.1 = decide (IsVPV ![entry.2.1, entry.2.2.1, entry.2.2.2])) ∧
    ((true, (1, 3, 2)) ∈ diagram21_09raLayer2Printed ∧ ![1, 3, 2] ∉ RightPyramidAll 2) ∧
    diagram21_09raLayer2Printed.count (false, (2, 0, 2)) = 2 ∧
    (∀ b : Bool, (b, (1, 0, 2)) ∉ diagram21_09raLayer2Printed ∧
      (b, (2, 1, 2)) ∉ diagram21_09raLayer2Printed) ∧
    (![1, 0, 2] ∈ rightAllLayer 2 2 ∧ IsVPV ![1, 0, 2]) ∧
    (![2, 1, 2] ∈ rightAllLayer 2 2 ∧ IsVPV ![2, 1, 2]) ∧
    (diagram21_09raLayer2Printed.filter fun e ↦ e.1).length = 15 ∧
    #{a ∈ rightAllLayer 2 2 | IsVPV a} = 16 := by
  refine ⟨by decide, by decide, ⟨by decide, fun h ↦ ?_⟩, by decide, by decide,
    ⟨?_, by decide⟩, ⟨?_, by decide⟩, by decide, ?_⟩
  · have h1 := (mem_rightPyramidAll_2_iff ![1, 3, 2]).mp h
    norm_num at h1
  · rw [mem_rightAllLayer, mem_rightPyramidAll_2_iff]
    exact ⟨⟨by norm_num, by norm_num, by norm_num⟩, rfl⟩
  · rw [mem_rightAllLayer, mem_rightPyramidAll_2_iff]
    exact ⟨⟨by norm_num, by norm_num, by norm_num⟩, rfl⟩
  · rw [card_rightAllLayer_two_vpv (by decide)]; decide

end Papers.arxiv_2309_16094
