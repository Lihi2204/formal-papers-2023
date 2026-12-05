module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin O'Bryant, "Bounds for Greedy
   $B_h$-Sets", arXiv:2312.10910, https://arxiv.org/abs/2312.10910, DOI:
   https://doi.org/10.37236/12977. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10910.Defs

import Mathlib.Data.Int.Interval
import Mathlib.Order.Prod.Lex.Basic
import Papers.arxiv_2312_10910.Formulas

/-!
# Lower Bound on $\gamma_5(h)$ via the Odometer Method

This module formalizes Section 5 (`\label{sec:lower bound}`, `main.tex` lines 314–376), Appendix B
(`\label{appendix:B}`, `main.tex` lines 884–1021), and Theorem (`\label{thm:g5 lower}`,
`main.tex` lines 141–144) of Kevin O'Bryant's *Bounds for Greedy $B_h$-Sets* (`arXiv:2312.10910`),
establishing the unconditional lower bound
$$\gamma_5(h) \ge \frac{1}{8} h^4 + \frac{1}{2} h^3$$
for all $h \ge 1$.

## Main declarations

* `Papers.arxiv_2312_10910.greedyBhDelta5`: the Section 5 coefficient set $\Delta \subseteq
  \mathbb{Z}^4$ (`main.tex` lines 320–340).
* `Papers.arxiv_2312_10910.greedyBhDelta5_image_cover`: interval-coverage property of $\Delta$
  from $\gamma_4(h)$ up to
  $\lfloor h/2 \rfloor \gamma_2(h) + \lfloor (h+1)/4 \rfloor \gamma_3(h) +
  \lfloor (h+3)/4 \rfloor \gamma_4(h)$ (`main.tex` lines 352–356).
* `Papers.arxiv_2312_10910.greedyBhSeq_five_lower`,
  `Papers.arxiv_2312_10910.eight_mul_greedyBhSeq_five_ge`: unconditional proof of
  `\label{thm:g5 lower}` for all $h \ge 1$.

## Source correspondence

* Section 1 (`main.tex` lines 141–144): `\label{thm:g5 lower}` (`greedyBhSeq_five_lower`,
  `eight_mul_greedyBhSeq_five_ge`).
* Section 5 (`main.tex` lines 314–376) and Appendix B (`main.tex` lines 884–1021):
  `greedyBhDelta5`, `greedyBhDelta5_image_cover`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2312_10910

section OdometerLowerBound5

/-- Lexicographically ordered 4-tuples `(d4, d3, d2, d1)` representing coefficient vectors in
$\mathbb{Z}^4$ ordered from most significant coordinate `d4` to least significant `d1`. -/
private abbrev DeltaPt := ℤ ×ₗ (ℤ ×ₗ (ℤ ×ₗ ℤ))

private def mkPt (a4 a3 a2 a1 : ℤ) : DeltaPt :=
  toLex (a4, toLex (a3, toLex (a2, a1)))

private def pt4 (v : DeltaPt) : ℤ := (ofLex v).1
private def pt3 (v : DeltaPt) : ℤ := (ofLex (ofLex v).2).1
private def pt2 (v : DeltaPt) : ℤ := (ofLex (ofLex (ofLex v).2).2).1
private def pt1 (v : DeltaPt) : ℤ := (ofLex (ofLex (ofLex v).2).2).2

private lemma pt4_mkPt (a4 a3 a2 a1 : ℤ) : pt4 (mkPt a4 a3 a2 a1) = a4 := rfl
private lemma pt3_mkPt (a4 a3 a2 a1 : ℤ) : pt3 (mkPt a4 a3 a2 a1) = a3 := rfl
private lemma pt2_mkPt (a4 a3 a2 a1 : ℤ) : pt2 (mkPt a4 a3 a2 a1) = a2 := rfl
private lemma pt1_mkPt (a4 a3 a2 a1 : ℤ) : pt1 (mkPt a4 a3 a2 a1) = a1 := rfl

private lemma eq_mkPt (v : DeltaPt) : v = mkPt (pt4 v) (pt3 v) (pt2 v) (pt1 v) := rfl

private lemma mkPt_eq_iff (a4 a3 a2 a1 b4 b3 b2 b1 : ℤ) :
    mkPt a4 a3 a2 a1 = mkPt b4 b3 b2 b1 ↔ a4 = b4 ∧ a3 = b3 ∧ a2 = b2 ∧ a1 = b1 := by
  constructor
  · intro h
    exact ⟨congrArg pt4 h, congrArg pt3 h, congrArg pt2 h, congrArg pt1 h⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

private lemma mkPt_lt_iff (a4 a3 a2 a1 b4 b3 b2 b1 : ℤ) :
    mkPt a4 a3 a2 a1 < mkPt b4 b3 b2 b1 ↔
      a4 < b4 ∨ (a4 = b4 ∧ (a3 < b3 ∨ (a3 = b3 ∧ (a2 < b2 ∨ (a2 = b2 ∧ a1 < b1))))) := by
  simp only [mkPt, Prod.Lex.toLex_lt_toLex]

private lemma mkPt_le_iff (a4 a3 a2 a1 b4 b3 b2 b1 : ℤ) :
    mkPt a4 a3 a2 a1 ≤ mkPt b4 b3 b2 b1 ↔
      a4 < b4 ∨ (a4 = b4 ∧ (a3 < b3 ∨ (a3 = b3 ∧ (a2 < b2 ∨ (a2 = b2 ∧ a1 ≤ b1))))) := by
  simp only [mkPt, Prod.Lex.toLex_le_toLex]

private def deltaU4 (h : ℕ) : ℤ := ((h : ℤ) + 3) / 4

private def deltaL3 (h : ℕ) (a4 : ℤ) : ℤ := a4 - ((h : ℤ) + 1) / 2

private def deltaU3 (h : ℕ) (a4 : ℤ) : ℤ := ((h : ℤ) + 1) / 2 - a4

private def deltaL2 (h : ℕ) (a4 a3 : ℤ) : ℤ := a4 + |a3| - (h : ℤ)

private def deltaU2 (h : ℕ) (a4 a3 : ℤ) : ℤ := (h : ℤ) - a4 - |a3|

private def deltaL1 (h : ℕ) (a4 a3 a2 : ℤ) : ℤ :=
  1 - (h : ℤ) - (if a2 ≤ 0 then a2 else 0) - (if a3 ≤ 0 then a3 else 0) -
    (if a4 ≤ 0 then a4 else 0)

private def deltaU1 (h : ℕ) (a4 a3 a2 : ℤ) : ℤ :=
  (h : ℤ) - (if 0 ≤ a2 then a2 else 0) - (if 0 ≤ a3 then a3 else 0) -
    (if 0 ≤ a4 then a4 else 0)

private def InDelta5 (h : ℕ) (v : DeltaPt) : Prop :=
  1 ≤ pt4 v ∧ pt4 v ≤ deltaU4 h ∧
  deltaL3 h (pt4 v) ≤ pt3 v ∧ pt3 v ≤ deltaU3 h (pt4 v) ∧
  deltaL2 h (pt4 v) (pt3 v) ≤ pt2 v ∧ pt2 v ≤ deltaU2 h (pt4 v) (pt3 v) ∧
  deltaL1 h (pt4 v) (pt3 v) (pt2 v) ≤ pt1 v ∧ pt1 v ≤ deltaU1 h (pt4 v) (pt3 v) (pt2 v)

private def deltaImg (h : ℕ) (v : DeltaPt) : ℤ :=
  pt1 v * 1 + pt2 v * ((h : ℤ) + 1) + pt3 v * ((h : ℤ) ^ 2 + (h : ℤ) + 1) +
    pt4 v * ((h : ℤ) ^ 2 * (((h : ℤ) + 3) / 2) + (3 * (h : ℤ) + 2) / 2)

private def deltaStart : DeltaPt := mkPt 1 0 0 0

private def deltaEnd (h : ℕ) : DeltaPt :=
  mkPt (((h : ℤ) + 3) / 4) (((h : ℤ) + 1) / 4) ((h : ℤ) / 2) 0

private lemma deltaL3_le_deltaU3 {h : ℕ} {a4 : ℤ} (ha4 : a4 ≤ deltaU4 h) :
    deltaL3 h a4 ≤ deltaU3 h a4 := by
  dsimp [deltaL3, deltaU3, deltaU4] at *
  omega

private lemma deltaL2_le_deltaU2 {h : ℕ} {a4 a3 : ℤ}
    (hl3 : deltaL3 h a4 ≤ a3) (hu3 : a3 ≤ deltaU3 h a4) :
    deltaL2 h a4 a3 ≤ deltaU2 h a4 a3 := by
  dsimp [deltaL2, deltaU2, deltaL3, deltaU3] at *
  rcases abs_cases a3 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

private lemma deltaL1_le_zero {h : ℕ} {a4 a3 a2 : ℤ}
    (ha4 : 1 ≤ a4) (hl2 : deltaL2 h a4 a3 ≤ a2) (hu2 : a2 ≤ deltaU2 h a4 a3) :
    deltaL1 h a4 a3 a2 ≤ 0 := by
  dsimp [deltaL1, deltaL2, deltaU2] at *
  rcases abs_cases a3 with ⟨_, _⟩ | ⟨_, _⟩ <;> split_ifs <;> omega

private lemma zero_le_deltaU1 {h : ℕ} {a4 a3 a2 : ℤ}
    (ha4 : 1 ≤ a4) (hl2 : deltaL2 h a4 a3 ≤ a2) (hu2 : a2 ≤ deltaU2 h a4 a3) :
    0 ≤ deltaU1 h a4 a3 a2 := by
  dsimp [deltaU1, deltaL2, deltaU2] at *
  rcases abs_cases a3 with ⟨_, _⟩ | ⟨_, _⟩ <;> split_ifs <;> omega

private lemma deltaL1_le_deltaU1 {h : ℕ} {a4 a3 a2 : ℤ}
    (ha4 : 1 ≤ a4) (hl2 : deltaL2 h a4 a3 ≤ a2) (hu2 : a2 ≤ deltaU2 h a4 a3) :
    deltaL1 h a4 a3 a2 ≤ deltaU1 h a4 a3 a2 :=
  le_trans (deltaL1_le_zero ha4 hl2 hu2) (zero_le_deltaU1 ha4 hl2 hu2)

private lemma deltaStart_mem {h : ℕ} (hh : 1 ≤ h) : InDelta5 h deltaStart := by
  dsimp [InDelta5, deltaStart, pt4, pt3, pt2, pt1, mkPt, deltaU4, deltaL3, deltaU3,
    deltaL2, deltaU2, deltaL1, deltaU1]
  simp only [abs_zero]
  omega

private lemma deltaImg_deltaStart (h : ℕ) :
    deltaImg h deltaStart =
      (h : ℤ) ^ 2 * (((h : ℤ) + 3) / 2) + (3 * (h : ℤ) + 2) / 2 := by
  dsimp [deltaImg, deltaStart, pt4, pt3, pt2, pt1, mkPt]
  ring

private lemma deltaEnd_coords (h : ℕ) :
    pt4 (deltaEnd h) = deltaU4 h ∧
    pt3 (deltaEnd h) = deltaU3 h (pt4 (deltaEnd h)) ∧
    pt2 (deltaEnd h) = deltaU2 h (pt4 (deltaEnd h)) (pt3 (deltaEnd h)) ∧
    pt1 (deltaEnd h) = deltaU1 h (pt4 (deltaEnd h)) (pt3 (deltaEnd h)) (pt2 (deltaEnd h)) := by
  dsimp [deltaEnd, pt4, pt3, pt2, pt1, mkPt, deltaU4, deltaU3, deltaU2, deltaU1]
  refine ⟨rfl, by omega, ?_, ?_⟩
  · rw [abs_of_nonneg (by omega)]
    omega
  · split_ifs <;> omega

private lemma mem_delta_le_deltaEnd {h : ℕ} {v : DeltaPt} (hv : InDelta5 h v) :
    v ≤ deltaEnd h := by
  obtain ⟨h4, h3, h2, h1⟩ := deltaEnd_coords h
  rcases hv with ⟨_, hv4, _, hv3, _, hv2, _, hv1⟩
  rw [eq_mkPt v, eq_mkPt (deltaEnd h), mkPt_le_iff]
  rcases lt_or_eq_of_le (hv4.trans h4.symm.le) with hlt4 | heq4
  · exact Or.inl hlt4
  · refine Or.inr ⟨heq4, ?_⟩
    have hv3' : pt3 v ≤ pt3 (deltaEnd h) := hv3.trans (by rw [h3, heq4])
    rcases lt_or_eq_of_le hv3' with hlt3 | heq3
    · exact Or.inl hlt3
    · refine Or.inr ⟨heq3, ?_⟩
      have hv2' : pt2 v ≤ pt2 (deltaEnd h) := hv2.trans (by rw [h2, heq4, heq3])
      rcases lt_or_eq_of_le hv2' with hlt2 | heq2
      · exact Or.inl hlt2
      · exact Or.inr ⟨heq2, hv1.trans (by rw [h1, heq4, heq3, heq2])⟩

private lemma pt4_lt_deltaU4_of_bounds {h : ℕ} {v : DeltaPt} (hlt : v < deltaEnd h)
    (ha4_hi : pt4 v ≤ deltaU4 h)
    (heq3 : pt3 v = deltaU3 h (pt4 v))
    (heq2 : pt2 v = deltaU2 h (pt4 v) (pt3 v))
    (heq1 : pt1 v = deltaU1 h (pt4 v) (pt3 v) (pt2 v)) :
    pt4 v < deltaU4 h := by
  by_contra hge
  have heq4 : pt4 v = deltaU4 h := by omega
  obtain ⟨e4, e3, e2, e1⟩ := deltaEnd_coords h
  have h4 : pt4 v = pt4 (deltaEnd h) := heq4.trans e4.symm
  have h3' : pt3 v = pt3 (deltaEnd h) := heq3.trans (by rw [e3, h4])
  have h2' : pt2 v = pt2 (deltaEnd h) := heq2.trans (by rw [e2, h4, h3'])
  have h1' : pt1 v = pt1 (deltaEnd h) := heq1.trans (by rw [e1, h4, h3', h2'])
  have hveq : v = deltaEnd h := by
    rw [eq_mkPt v, eq_mkPt (deltaEnd h), mkPt_eq_iff]
    exact ⟨h4, h3', h2', h1'⟩
  exact hlt.ne hveq

private def nextDelta5 (h : ℕ) (v : DeltaPt) : DeltaPt :=
  let a4 := pt4 v
  let a3 := pt3 v
  let a2 := pt2 v
  let a1 := pt1 v
  if a1 < deltaU1 h a4 a3 a2 then
    mkPt a4 a3 a2 (a1 + 1)
  else if a2 < deltaU2 h a4 a3 then
    mkPt a4 a3 (a2 + 1) (deltaL1 h a4 a3 (a2 + 1))
  else if a3 < deltaU3 h a4 then
    let b2 := deltaL2 h a4 (a3 + 1)
    mkPt a4 (a3 + 1) b2 (deltaL1 h a4 (a3 + 1) b2)
  else
    let b3 := deltaL3 h (a4 + 1)
    let b2 := deltaL2 h (a4 + 1) b3
    mkPt (a4 + 1) b3 b2 (deltaL1 h (a4 + 1) b3 b2)

private lemma inDelta5_mkPt {h : ℕ} {a4 a3 a2 a1 : ℤ}
    (h4 : 1 ≤ a4 ∧ a4 ≤ deltaU4 h) (h3 : deltaL3 h a4 ≤ a3 ∧ a3 ≤ deltaU3 h a4)
    (h2 : deltaL2 h a4 a3 ≤ a2 ∧ a2 ≤ deltaU2 h a4 a3)
    (h1 : deltaL1 h a4 a3 a2 ≤ a1 ∧ a1 ≤ deltaU1 h a4 a3 a2) :
    InDelta5 h (mkPt a4 a3 a2 a1) :=
  ⟨h4.1, h4.2, h3.1, h3.2, h2.1, h2.2, h1.1, h1.2⟩

private lemma lt_nextDelta5 (h : ℕ) (v : DeltaPt) : v < nextDelta5 h v := by
  dsimp only [nextDelta5]
  split_ifs
  · conv_lhs => rw [eq_mkPt v]
    exact (mkPt_lt_iff _ _ _ _ _ _ _ _).mpr
      (Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, by omega⟩⟩⟩)
  · conv_lhs => rw [eq_mkPt v]
    exact (mkPt_lt_iff _ _ _ _ _ _ _ _).mpr (Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl (by omega)⟩⟩)
  · conv_lhs => rw [eq_mkPt v]
    exact (mkPt_lt_iff _ _ _ _ _ _ _ _).mpr (Or.inr ⟨rfl, Or.inl (by omega)⟩)
  · conv_lhs => rw [eq_mkPt v]
    exact (mkPt_lt_iff _ _ _ _ _ _ _ _).mpr (Or.inl (by omega))

private lemma nextDelta5_mem {h : ℕ} {v : DeltaPt} (hv : InDelta5 h v) (hlt : v < deltaEnd h) :
    InDelta5 h (nextDelta5 h v) := by
  obtain ⟨ha4_lo, ha4_hi, ha3_lo, ha3_hi, ha2_lo, ha2_hi, ha1_lo, ha1_hi⟩ := hv
  dsimp only [nextDelta5]
  split_ifs with h1 h2 h3
  · exact inDelta5_mkPt ⟨ha4_lo, ha4_hi⟩ ⟨ha3_lo, ha3_hi⟩ ⟨ha2_lo, ha2_hi⟩ (by omega)
  · have hb2 : deltaL2 h (pt4 v) (pt3 v) ≤ pt2 v + 1 ∧
        pt2 v + 1 ≤ deltaU2 h (pt4 v) (pt3 v) := ⟨by omega, by omega⟩
    exact inDelta5_mkPt ⟨ha4_lo, ha4_hi⟩ ⟨ha3_lo, ha3_hi⟩ hb2
      ⟨le_refl _, deltaL1_le_deltaU1 ha4_lo hb2.1 hb2.2⟩
  · have hb3 : deltaL3 h (pt4 v) ≤ pt3 v + 1 ∧ pt3 v + 1 ≤ deltaU3 h (pt4 v) :=
      ⟨by omega, by omega⟩
    have hb2_le := deltaL2_le_deltaU2 hb3.1 hb3.2
    exact inDelta5_mkPt ⟨ha4_lo, ha4_hi⟩ hb3 ⟨le_refl _, hb2_le⟩
      ⟨le_refl _, deltaL1_le_deltaU1 ha4_lo (le_refl _) hb2_le⟩
  · have ha4_lt : pt4 v < deltaU4 h :=
      pt4_lt_deltaU4_of_bounds hlt ha4_hi (by omega) (by omega) (by omega)
    have hb4 : 1 ≤ pt4 v + 1 ∧ pt4 v + 1 ≤ deltaU4 h := ⟨by omega, by omega⟩
    have hb3_le := deltaL3_le_deltaU3 hb4.2
    have hb2_le := deltaL2_le_deltaU2 (le_refl _) hb3_le
    exact inDelta5_mkPt hb4 ⟨le_refl _, hb3_le⟩ ⟨le_refl _, hb2_le⟩
      ⟨le_refl _, deltaL1_le_deltaU1 hb4.1 (le_refl _) hb2_le⟩

private lemma mod4_cases (h : ℕ) :
    ∃ q : ℤ, 0 ≤ q ∧
      (((h : ℤ) = 4 * q ∧ ((h : ℤ) + 3) / 4 = q ∧ ((h : ℤ) + 1) / 4 = q ∧
        (h : ℤ) / 2 = 2 * q ∧ ((h : ℤ) + 1) / 2 = 2 * q ∧
        ((h : ℤ) + 3) / 2 = 2 * q + 1 ∧ (3 * (h : ℤ) + 2) / 2 = 6 * q + 1) ∨
       ((h : ℤ) = 4 * q + 1 ∧ ((h : ℤ) + 3) / 4 = q + 1 ∧ ((h : ℤ) + 1) / 4 = q ∧
        (h : ℤ) / 2 = 2 * q ∧ ((h : ℤ) + 1) / 2 = 2 * q + 1 ∧
        ((h : ℤ) + 3) / 2 = 2 * q + 2 ∧ (3 * (h : ℤ) + 2) / 2 = 6 * q + 2) ∨
       ((h : ℤ) = 4 * q + 2 ∧ ((h : ℤ) + 3) / 4 = q + 1 ∧ ((h : ℤ) + 1) / 4 = q ∧
        (h : ℤ) / 2 = 2 * q + 1 ∧ ((h : ℤ) + 1) / 2 = 2 * q + 1 ∧
        ((h : ℤ) + 3) / 2 = 2 * q + 2 ∧ (3 * (h : ℤ) + 2) / 2 = 6 * q + 4) ∨
       ((h : ℤ) = 4 * q + 3 ∧ ((h : ℤ) + 3) / 4 = q + 1 ∧ ((h : ℤ) + 1) / 4 = q + 1 ∧
        (h : ℤ) / 2 = 2 * q + 1 ∧ ((h : ℤ) + 1) / 2 = 2 * q + 2 ∧
        ((h : ℤ) + 3) / 2 = 2 * q + 3 ∧ (3 * (h : ℤ) + 2) / 2 = 6 * q + 5)) := by
  refine ⟨((h / 4 : ℕ) : ℤ), Int.natCast_nonneg _, ?_⟩
  omega

private lemma step_ii_le_one {h : ℕ} {a4 a3 a2 : ℤ}
    (ha4 : 1 ≤ a4) (hl2 : deltaL2 h a4 a3 ≤ a2) (hu2 : a2 + 1 ≤ deltaU2 h a4 a3) :
    deltaL1 h a4 a3 (a2 + 1) - deltaU1 h a4 a3 a2 + ((h : ℤ) + 1) ≤ 1 := by
  dsimp [deltaL1, deltaU1, deltaL2, deltaU2] at *
  rcases abs_cases a3 with ⟨_, _⟩ | ⟨_, _⟩ <;> split_ifs <;> omega

private lemma step_iii_le_one {h : ℕ} {a4 a3 : ℤ}
    (ha4 : 1 ≤ a4) (hl3 : deltaL3 h a4 ≤ a3) (hu3 : a3 + 1 ≤ deltaU3 h a4) :
    (deltaL1 h a4 (a3 + 1) (deltaL2 h a4 (a3 + 1)) - deltaU1 h a4 a3 (deltaU2 h a4 a3)) +
      (deltaL2 h a4 (a3 + 1) - deltaU2 h a4 a3) * ((h : ℤ) + 1) +
        ((h : ℤ) ^ 2 + (h : ℤ) + 1) ≤ 1 := by
  dsimp [deltaL1, deltaU1, deltaL2, deltaU2, deltaL3, deltaU3] at *
  by_cases ha3 : a3 < 0
  · have h_abs3 : |a3| = -a3 := abs_of_neg ha3
    have h_abs3p : |a3 + 1| = -(a3 + 1) := abs_of_nonpos (by omega)
    have ha2_nn : 0 ≤ (h : ℤ) - a4 - |a3| := by omega
    have hb2_np : a4 + |a3 + 1| - (h : ℤ) ≤ 0 := by omega
    have hl1 : 1 - (h : ℤ) -
        (if a4 + |a3 + 1| - (h : ℤ) ≤ 0 then a4 + |a3 + 1| - (h : ℤ) else 0) -
        (if a3 + 1 ≤ 0 then a3 + 1 else 0) - (if a4 ≤ 0 then a4 else 0) = 1 - a4 := by
      split_ifs <;> omega
    have hu1 : (h : ℤ) - (if 0 ≤ (h : ℤ) - a4 - |a3| then (h : ℤ) - a4 - |a3| else 0) -
        (if 0 ≤ a3 then a3 else 0) - (if 0 ≤ a4 then a4 else 0) = -a3 := by
      split_ifs <;> omega
    rw [hl1, hu1, h_abs3, h_abs3p]
    have hlin : (1 - a4 - -a3) + (a4 + -(a3 + 1) - (h : ℤ) - ((h : ℤ) - a4 - -a3)) *
        ((h : ℤ) + 1) + ((h : ℤ) ^ 2 + (h : ℤ) + 1) =
        (2 - a4 + a3) + (2 * a4 - 2 * a3 - 1 - (h : ℤ)) * ((h : ℤ) + 1) := by ring
    rw [hlin]
    have hm1 : 2 - a4 + a3 ≤ 0 := by omega
    have hm2 : (2 * a4 - 2 * a3 - 1 - (h : ℤ)) * ((h : ℤ) + 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
    linarith
  · have h_abs3 : |a3| = a3 := abs_of_nonneg (by omega)
    have h_abs3p : |a3 + 1| = a3 + 1 := abs_of_nonneg (by omega)
    have ha2_nn : 0 ≤ (h : ℤ) - a4 - |a3| := by omega
    have hb2_np : a4 + |a3 + 1| - (h : ℤ) ≤ 0 := by omega
    have hl1 : 1 - (h : ℤ) -
        (if a4 + |a3 + 1| - (h : ℤ) ≤ 0 then a4 + |a3 + 1| - (h : ℤ) else 0) -
        (if a3 + 1 ≤ 0 then a3 + 1 else 0) - (if a4 ≤ 0 then a4 else 0) = -a4 - a3 := by
      split_ifs <;> omega
    have hu1 : (h : ℤ) - (if 0 ≤ (h : ℤ) - a4 - |a3| then (h : ℤ) - a4 - |a3| else 0) -
        (if 0 ≤ a3 then a3 else 0) - (if 0 ≤ a4 then a4 else 0) = 0 := by
      split_ifs <;> omega
    rw [hl1, hu1, h_abs3, h_abs3p]
    have hlin : (-a4 - a3 - 0) + (a4 + (a3 + 1) - (h : ℤ) - ((h : ℤ) - a4 - a3)) *
        ((h : ℤ) + 1) + ((h : ℤ) ^ 2 + (h : ℤ) + 1) =
        (1 - a4 - a3) + (2 * a4 + 2 * a3 + 1 - (h : ℤ)) * ((h : ℤ) + 1) := by ring
    rw [hlin]
    have hm1 : 1 - a4 - a3 ≤ 0 := by omega
    have hm2 : (2 * a4 + 2 * a3 + 1 - (h : ℤ)) * ((h : ℤ) + 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
    linarith

private lemma step_iv_le_one {h : ℕ} {a4 : ℤ}
    (ha4 : 1 ≤ a4) (ha4_lt : a4 < deltaU4 h) :
    let b3 := deltaL3 h (a4 + 1)
    let b2 := deltaL2 h (a4 + 1) b3
    let b1 := deltaL1 h (a4 + 1) b3 b2
    let a3 := deltaU3 h a4
    let a2 := deltaU2 h a4 a3
    let a1 := deltaU1 h a4 a3 a2
    (b1 - a1) + (b2 - a2) * ((h : ℤ) + 1) + (b3 - a3) * ((h : ℤ) ^ 2 + (h : ℤ) + 1) +
      ((h : ℤ) ^ 2 * (((h : ℤ) + 3) / 2) + (3 * (h : ℤ) + 2) / 2) ≤ 1 := by
  dsimp only [deltaL1, deltaU1, deltaL2, deltaU2, deltaL3, deltaU3, deltaU4] at *
  have ha3_pos : 0 ≤ ((h : ℤ) + 1) / 2 - a4 := by omega
  have hb3_np : a4 + 1 - ((h : ℤ) + 1) / 2 ≤ 0 := by omega
  have ha3_abs : |((h : ℤ) + 1) / 2 - a4| = ((h : ℤ) + 1) / 2 - a4 := abs_of_nonneg ha3_pos
  have hb3_abs : |a4 + 1 - ((h : ℤ) + 1) / 2| = ((h : ℤ) + 1) / 2 - a4 - 1 := by
    rw [abs_of_nonpos hb3_np]; ring
  have ha2_eq : (h : ℤ) - a4 - |((h : ℤ) + 1) / 2 - a4| = (h : ℤ) / 2 := by
    rw [ha3_abs]; omega
  have hb2_eq : a4 + 1 + |a4 + 1 - ((h : ℤ) + 1) / 2| - (h : ℤ) = -((h : ℤ) / 2) := by
    rw [hb3_abs]; omega
  have ha1_eq : (h : ℤ) -
      (if 0 ≤ (h : ℤ) - a4 - |((h : ℤ) + 1) / 2 - a4|
        then (h : ℤ) - a4 - |((h : ℤ) + 1) / 2 - a4| else 0) -
      (if 0 ≤ ((h : ℤ) + 1) / 2 - a4 then ((h : ℤ) + 1) / 2 - a4 else 0) -
      (if 0 ≤ a4 then a4 else 0) = 0 := by
    rw [ha2_eq]
    split_ifs <;> omega
  have hb1_eq : 1 - (h : ℤ) -
      (if a4 + 1 + |a4 + 1 - ((h : ℤ) + 1) / 2| - (h : ℤ) ≤ 0
        then a4 + 1 + |a4 + 1 - ((h : ℤ) + 1) / 2| - (h : ℤ) else 0) -
      (if a4 + 1 - ((h : ℤ) + 1) / 2 ≤ 0 then a4 + 1 - ((h : ℤ) + 1) / 2 else 0) -
      (if a4 + 1 ≤ 0 then a4 + 1 else 0) = -a4 := by
    rw [hb2_eq]
    split_ifs <;> omega
  rw [hb1_eq, ha1_eq, hb2_eq, ha2_eq]
  have hrearr : (-a4 - 0) + (-((h : ℤ) / 2) - (h : ℤ) / 2) * ((h : ℤ) + 1) +
      (a4 + 1 - ((h : ℤ) + 1) / 2 - (((h : ℤ) + 1) / 2 - a4)) *
        ((h : ℤ) ^ 2 + (h : ℤ) + 1) +
      ((h : ℤ) ^ 2 * (((h : ℤ) + 3) / 2) + (3 * (h : ℤ) + 2) / 2) =
      a4 * (2 * (h : ℤ) ^ 2 + 2 * (h : ℤ) + 1) - 2 * ((h : ℤ) / 2) * ((h : ℤ) + 1) +
        (1 - 2 * (((h : ℤ) + 1) / 2)) * ((h : ℤ) ^ 2 + (h : ℤ) + 1) +
        (h : ℤ) ^ 2 * (((h : ℤ) + 3) / 2) + (3 * (h : ℤ) + 2) / 2 := by ring
  rw [hrearr]
  have ha4_ub : a4 ≤ ((h : ℤ) + 3) / 4 - 1 := by omega
  have ha4_mul :
      a4 * (2 * (h : ℤ) ^ 2 + 2 * (h : ℤ) + 1) ≤
        (((h : ℤ) + 3) / 4 - 1) * (2 * (h : ℤ) ^ 2 + 2 * (h : ℤ) + 1) :=
    mul_le_mul_of_nonneg_right ha4_ub (by nlinarith)
  suffices hq : (((h : ℤ) + 3) / 4 - 1) * (2 * (h : ℤ) ^ 2 + 2 * (h : ℤ) + 1) -
      2 * ((h : ℤ) / 2) * ((h : ℤ) + 1) +
      (1 - 2 * (((h : ℤ) + 1) / 2)) * ((h : ℤ) ^ 2 + (h : ℤ) + 1) +
      (h : ℤ) ^ 2 * (((h : ℤ) + 3) / 2) + (3 * (h : ℤ) + 2) / 2 ≤ 1 by
    linarith
  obtain ⟨q, hq_nn, hmod⟩ := mod4_cases h
  rcases hmod with ⟨h0, hd4, _, hd2, hd21, hd23, hd32⟩ |
    ⟨h1, hd4, _, hd2, hd21, hd23, hd32⟩ |
    ⟨h2, hd4, _, hd2, hd21, hd23, hd32⟩ |
    ⟨h3, hd4, _, hd2, hd21, hd23, hd32⟩
  · rw [hd4, hd2, hd21, hd23, hd32, h0]; nlinarith
  · rw [hd4, hd2, hd21, hd23, hd32, h1]; nlinarith
  · rw [hd4, hd2, hd21, hd23, hd32, h2]; nlinarith
  · rw [hd4, hd2, hd21, hd23, hd32, h3]; nlinarith

private lemma deltaImg_nextDelta5_le {h : ℕ} {v : DeltaPt}
    (hv : InDelta5 h v) (hlt : v < deltaEnd h) :
    deltaImg h (nextDelta5 h v) ≤ deltaImg h v + 1 := by
  obtain ⟨ha4_lo, ha4_hi, ha3_lo, _, ha2_lo, _, _, _⟩ := hv
  dsimp only [nextDelta5]
  split_ifs with h1 h2 h3
  · dsimp only [deltaImg]
    simp only [pt4_mkPt, pt3_mkPt, pt2_mkPt, pt1_mkPt]
    linarith
  · have ha1_eq : pt1 v = deltaU1 h (pt4 v) (pt3 v) (pt2 v) := by omega
    have hdiff : deltaImg h (mkPt (pt4 v) (pt3 v) (pt2 v + 1)
          (deltaL1 h (pt4 v) (pt3 v) (pt2 v + 1))) - deltaImg h v =
        deltaL1 h (pt4 v) (pt3 v) (pt2 v + 1) - deltaU1 h (pt4 v) (pt3 v) (pt2 v) +
          ((h : ℤ) + 1) := by
      dsimp only [deltaImg]
      simp only [pt4_mkPt, pt3_mkPt, pt2_mkPt, pt1_mkPt]
      rw [ha1_eq]
      ring
    have hle := step_ii_le_one ha4_lo ha2_lo (by omega)
    linarith
  · have ha1_eq : pt1 v = deltaU1 h (pt4 v) (pt3 v) (pt2 v) := by omega
    have ha2_eq : pt2 v = deltaU2 h (pt4 v) (pt3 v) := by omega
    have hdiff : deltaImg h (mkPt (pt4 v) (pt3 v + 1) (deltaL2 h (pt4 v) (pt3 v + 1))
          (deltaL1 h (pt4 v) (pt3 v + 1) (deltaL2 h (pt4 v) (pt3 v + 1)))) - deltaImg h v =
        (deltaL1 h (pt4 v) (pt3 v + 1) (deltaL2 h (pt4 v) (pt3 v + 1)) -
            deltaU1 h (pt4 v) (pt3 v) (deltaU2 h (pt4 v) (pt3 v))) +
          (deltaL2 h (pt4 v) (pt3 v + 1) - deltaU2 h (pt4 v) (pt3 v)) * ((h : ℤ) + 1) +
            ((h : ℤ) ^ 2 + (h : ℤ) + 1) := by
      dsimp only [deltaImg]
      simp only [pt4_mkPt, pt3_mkPt, pt2_mkPt, pt1_mkPt]
      rw [ha1_eq, ha2_eq]
      ring
    have hle := step_iii_le_one ha4_lo ha3_lo (by omega)
    linarith
  · have ha1_eq : pt1 v = deltaU1 h (pt4 v) (pt3 v) (pt2 v) := by omega
    have ha2_eq : pt2 v = deltaU2 h (pt4 v) (pt3 v) := by omega
    have ha3_eq : pt3 v = deltaU3 h (pt4 v) := by omega
    have ha4_lt : pt4 v < deltaU4 h :=
      pt4_lt_deltaU4_of_bounds hlt ha4_hi ha3_eq
        (ha2_eq.trans (by rw [ha3_eq])) (ha1_eq.trans (by rw [ha3_eq, ha2_eq]))
    have hdiff : deltaImg h (mkPt (pt4 v + 1) (deltaL3 h (pt4 v + 1))
          (deltaL2 h (pt4 v + 1) (deltaL3 h (pt4 v + 1)))
          (deltaL1 h (pt4 v + 1) (deltaL3 h (pt4 v + 1))
            (deltaL2 h (pt4 v + 1) (deltaL3 h (pt4 v + 1))))) - deltaImg h v =
        (deltaL1 h (pt4 v + 1) (deltaL3 h (pt4 v + 1))
            (deltaL2 h (pt4 v + 1) (deltaL3 h (pt4 v + 1))) -
            deltaU1 h (pt4 v) (deltaU3 h (pt4 v)) (deltaU2 h (pt4 v) (deltaU3 h (pt4 v)))) +
          (deltaL2 h (pt4 v + 1) (deltaL3 h (pt4 v + 1)) -
            deltaU2 h (pt4 v) (deltaU3 h (pt4 v))) * ((h : ℤ) + 1) +
          (deltaL3 h (pt4 v + 1) - deltaU3 h (pt4 v)) * ((h : ℤ) ^ 2 + (h : ℤ) + 1) +
          ((h : ℤ) ^ 2 * (((h : ℤ) + 3) / 2) + (3 * (h : ℤ) + 2) / 2) := by
      dsimp only [deltaImg]
      simp only [pt4_mkPt, pt3_mkPt, pt2_mkPt, pt1_mkPt]
      rw [ha1_eq, ha2_eq, ha3_eq]
      ring
    have hle := step_iv_le_one ha4_lo ha4_lt
    linarith

private def deltaFinset (h : ℕ) : Finset DeltaPt :=
  (Finset.Icc (1 : ℤ) (deltaU4 h)).biUnion fun a4 ↦
    (Finset.Icc (deltaL3 h a4) (deltaU3 h a4)).biUnion fun a3 ↦
      (Finset.Icc (deltaL2 h a4 a3) (deltaU2 h a4 a3)).biUnion fun a2 ↦
        (Finset.Icc (deltaL1 h a4 a3 a2) (deltaU1 h a4 a3 a2)).image fun a1 ↦
          mkPt a4 a3 a2 a1

private lemma mem_deltaFinset_iff {h : ℕ} {v : DeltaPt} :
    v ∈ deltaFinset h ↔ InDelta5 h v := by
  simp only [deltaFinset, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc, InDelta5]
  constructor
  · rintro ⟨a4, ha4, a3, ha3, a2, ha2, a1, ha1, rfl⟩
    simp only [pt4_mkPt, pt3_mkPt, pt2_mkPt, pt1_mkPt]
    exact ⟨ha4.1, ha4.2, ha3.1, ha3.2, ha2.1, ha2.2, ha1.1, ha1.2⟩
  · rintro ⟨ha4_lo, ha4_hi, ha3_lo, ha3_hi, ha2_lo, ha2_hi, ha1_lo, ha1_hi⟩
    exact ⟨pt4 v, ⟨ha4_lo, ha4_hi⟩, pt3 v, ⟨ha3_lo, ha3_hi⟩, pt2 v, ⟨ha2_lo, ha2_hi⟩,
      pt1 v, ⟨ha1_lo, ha1_hi⟩, (eq_mkPt v).symm⟩

private lemma deltaImg_surj_aux {h : ℕ} :
    ∀ n : ℕ, ∀ v : DeltaPt, InDelta5 h v → ((deltaFinset h).filter (v ≤ ·)).card = n →
      ∀ z : ℤ, deltaImg h v ≤ z → z ≤ deltaImg h (deltaEnd h) →
        ∃ w : DeltaPt, InDelta5 h w ∧ deltaImg h w = z := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v hv hcard z hz_lo hz_hi
    rcases eq_or_lt_of_le hz_lo with rfl | hz_lt
    · exact ⟨v, hv, rfl⟩
    · have hle_end : v ≤ deltaEnd h := mem_delta_le_deltaEnd hv
      have hne_end : v ≠ deltaEnd h := by
        intro heq
        subst heq
        omega
      have hlt_end : v < deltaEnd h := lt_of_le_of_ne hle_end hne_end
      let v' := nextDelta5 h v
      have hv' : InDelta5 h v' := nextDelta5_mem hv hlt_end
      have hlt_v : v < v' := lt_nextDelta5 h v
      have himg_v' : deltaImg h (nextDelta5 h v) ≤ z := by
        have hstep := deltaImg_nextDelta5_le hv hlt_end
        omega
      have hssub :
          (deltaFinset h).filter (nextDelta5 h v ≤ ·) ⊂ (deltaFinset h).filter (v ≤ ·) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨v, Finset.mem_filter.mpr ⟨mem_deltaFinset_iff.mpr hv, le_refl v⟩, ?_⟩
          intro hmem
          rw [Finset.mem_filter] at hmem
          exact (not_le_of_gt hlt_v) hmem.2
        · intro w hw
          rw [Finset.mem_filter] at hw ⊢
          exact ⟨hw.1, le_trans hlt_v.le hw.2⟩
      have hcard_lt : ((deltaFinset h).filter (nextDelta5 h v ≤ ·)).card < n := by
        rw [← hcard]
        exact Finset.card_lt_card hssub
      exact ih _ hcard_lt (nextDelta5 h v) hv' rfl z himg_v' hz_hi

private lemma deltaImg_surj {h : ℕ} (hh : 1 ≤ h) {z : ℤ}
    (hz_lo : deltaImg h deltaStart ≤ z) (hz_hi : z ≤ deltaImg h (deltaEnd h)) :
    ∃ w : DeltaPt, InDelta5 h w ∧ deltaImg h w = z :=
  deltaImg_surj_aux _ deltaStart (deltaStart_mem hh) rfl z hz_lo hz_hi

private lemma greedyBhSeq_four_int {h : ℕ}
    (hg4 : greedyBhSeq h 4 = h ^ 2 * ((h + 3) / 2) + (3 * h + 2) / 2) :
    (greedyBhSeq h 4 : ℤ) =
      (h : ℤ) ^ 2 * (((h : ℤ) + 3) / 2) + (3 * (h : ℤ) + 2) / 2 := by
  rw [hg4]
  push_cast
  rfl

private lemma mem_greedyBhForbidden_of_delta {h : ℕ} (hh : 1 ≤ h)
    (hg2 : greedyBhSeq h 2 = h + 1)
    (hg3 : greedyBhSeq h 3 = h ^ 2 + h + 1)
    (hg4 : greedyBhSeq h 4 = h ^ 2 * ((h + 3) / 2) + (3 * h + 2) / 2)
    {v : DeltaPt} (hv : InDelta5 h v) {x : ℕ} (hx : (x : ℤ) = deltaImg h v) :
    x ∈ greedyBhForbidden h 4 := by
  obtain ⟨ha4_lo, _, _, _, ha2_lo, ha2_hi, ha1_lo, ha1_hi⟩ := hv
  let d : Fin 4 → ℤ := fun i ↦ match i with
    | ⟨0, _⟩ => pt1 v | ⟨1, _⟩ => pt2 v | ⟨2, _⟩ => pt3 v | ⟨3, _⟩ => pt4 v
  let m : Fin 4 → ℕ := fun i ↦ if 0 < d i then (d i).toNat else 0
  let m' : Fin 4 → ℕ := fun i ↦ if d i < 0 then (-d i).toNat else 0
  have hpos_sum : ((∑ i : Fin 4, m i : ℕ) : ℤ) ≤ (h : ℤ) := by
    rw [Nat.cast_sum]
    have hcast : ∑ i : Fin 4, (m i : ℤ) = ∑ i : Fin 4, (if 0 < d i then d i else 0) :=
      Finset.sum_congr rfl fun i _ ↦ by
        dsimp [m]
        split_ifs with hdi
        · exact Int.toNat_of_nonneg (le_of_lt hdi)
        · simp
    rw [hcast, Fin.sum_univ_four]
    dsimp [d]; dsimp [deltaU1, deltaL2, deltaU2] at ha1_hi ha2_lo ha2_hi
    rcases abs_cases (pt3 v) with ⟨_, _⟩ | ⟨_, _⟩ <;> split_ifs <;> omega
  have hneg_sum : ((∑ i : Fin 4, m' i : ℕ) : ℤ) ≤ ((h - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    have hcast : ∑ i : Fin 4, (m' i : ℤ) = ∑ i : Fin 4, (if d i < 0 then -d i else 0) :=
      Finset.sum_congr rfl fun i _ ↦ by
        dsimp [m']
        split_ifs with hdi
        · exact Int.toNat_of_nonneg (by omega)
        · simp
    rw [hcast, Fin.sum_univ_four, Int.ofNat_sub hh]
    dsimp [d]; dsimp [deltaL1, deltaL2, deltaU2] at ha1_lo ha2_lo ha2_hi
    rcases abs_cases (pt3 v) with ⟨_, _⟩ | ⟨_, _⟩ <;> split_ifs <;> omega
  refine ⟨1, ⟨le_refl 1, hh⟩, m, m', by exact_mod_cast hpos_sum, by exact_mod_cast hneg_sum, ?_⟩
  have hdiff (i : Fin 4) : ((m i : ℚ) - (m' i : ℚ)) = (d i : ℚ) := by
    have hZ : ((m i : ℤ) - (m' i : ℤ)) = d i := by
      dsimp [m, m']
      split_ifs with h1 h2
      · omega
      · rw [Int.toNat_of_nonneg (le_of_lt h1)]; omega
      · rw [Int.toNat_of_nonneg (by omega)]; omega
      · omega
    exact_mod_cast hZ
  have hg4_q : (greedyBhSeq h 4 : ℚ) =
      ((((h : ℤ) ^ 2 * (((h : ℤ) + 3) / 2) + (3 * (h : ℤ) + 2) / 2 : ℤ) : ℚ)) := by
    exact_mod_cast greedyBhSeq_four_int hg4
  simp only [Nat.cast_one, div_one, one_mul]
  rw [Fin.sum_univ_four, (by exact_mod_cast hx : (x : ℚ) = (deltaImg h v : ℚ))]
  simp only [hdiff]
  dsimp [d, deltaImg]
  simp only [greedyBhSeq_one hh, hg2, hg3]
  rw [hg4_q]
  push_cast
  ring

private lemma greedyBhForbidden_three_subset_four {h : ℕ} :
    greedyBhForbidden h 3 ⊆ greedyBhForbidden h 4 := by
  rintro x ⟨r, hr, m, m', hm, hm', hq⟩
  let pad (f : Fin 3 → ℕ) : Fin 4 → ℕ := fun i ↦ if hi : i.1 < 3 then f ⟨i.1, hi⟩ else 0
  have hpad_sum (f : Fin 3 → ℕ) : ∑ i : Fin 4, pad f i = ∑ i : Fin 3, f i := by
    rw [Fin.sum_univ_castSucc]
    simp [pad]
  refine ⟨r, hr, pad m, pad m', hpad_sum m ▸ hm, hpad_sum m' ▸ hm', ?_⟩
  rw [hq]
  congr 1
  symm
  rw [Fin.sum_univ_castSucc]
  simp [pad]

private lemma greedyBhForbidden_four_bdd {h : ℕ} (hh : 1 ≤ h) :
    (greedyBhForbidden h 4)ᶜ.Nonempty := by
  refine ⟨greedyBhSeq h 4 * h + 1, ?_⟩
  rintro ⟨r, hr, m, m', hm, _, hq⟩
  have hr1 : (1 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr.1
  have hr_pos : (0 : ℚ) < (r : ℚ) := by linarith
  have hrx : (r : ℚ) * ((greedyBhSeq h 4 * h + 1 : ℕ) : ℚ) =
      ∑ i : Fin 4, (greedyBhSeq h (i.1 + 1) : ℚ) * ((m i : ℚ) - (m' i : ℚ)) := by
    rw [hq]
    field_simp [hr_pos.ne']
  have hle_sum : ∑ i : Fin 4, (greedyBhSeq h (i.1 + 1) : ℚ) * ((m i : ℚ) - (m' i : ℚ)) ≤
      (greedyBhSeq h 4 : ℚ) * (h : ℚ) := by
    have hterm : ∀ i : Fin 4,
        (greedyBhSeq h (i.1 + 1) : ℚ) * ((m i : ℚ) - (m' i : ℚ)) ≤
          (greedyBhSeq h 4 : ℚ) * (m i : ℚ) := by
      intro i
      have hseq : (greedyBhSeq h (i.1 + 1) : ℚ) ≤ (greedyBhSeq h 4 : ℚ) := by
        exact_mod_cast (strictMono_greedyBhSeq hh).monotone (by omega : i.1 + 1 ≤ 4)
      have hdiff : (m i : ℚ) - (m' i : ℚ) ≤ (m i : ℚ) := by
        have : (0 : ℚ) ≤ (m' i : ℚ) := Nat.cast_nonneg _
        linarith
      calc (greedyBhSeq h (i.1 + 1) : ℚ) * ((m i : ℚ) - (m' i : ℚ))
          ≤ (greedyBhSeq h (i.1 + 1) : ℚ) * (m i : ℚ) :=
            mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg _)
        _ ≤ (greedyBhSeq h 4 : ℚ) * (m i : ℚ) :=
            mul_le_mul_of_nonneg_right hseq (Nat.cast_nonneg _)
    calc ∑ i : Fin 4, (greedyBhSeq h (i.1 + 1) : ℚ) * ((m i : ℚ) - (m' i : ℚ))
        ≤ ∑ i : Fin 4, (greedyBhSeq h 4 : ℚ) * (m i : ℚ) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (greedyBhSeq h 4 : ℚ) * ∑ i : Fin 4, (m i : ℚ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (greedyBhSeq h 4 : ℚ) * (h : ℚ) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact_mod_cast hm
  have h1 : ((greedyBhSeq h 4 * h + 1 : ℕ) : ℚ) ≤
      (r : ℚ) * ((greedyBhSeq h 4 * h + 1 : ℕ) : ℚ) :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) hr1
  push_cast at h1 hrx
  linarith

private lemma eight_mul_deltaImg_deltaEnd (h : ℕ) :
    (h : ℤ) ^ 4 + 4 * (h : ℤ) ^ 3 ≤ 8 * deltaImg h (deltaEnd h) := by
  dsimp [deltaImg, deltaEnd, pt4, pt3, pt2, pt1, mkPt]
  obtain ⟨q, hq_nn, hmod⟩ := mod4_cases h
  rcases hmod with ⟨h0, hd4, hd14, hd2, _, hd23, hd32⟩ |
    ⟨h1, hd4, hd14, hd2, _, hd23, hd32⟩ |
    ⟨h2, hd4, hd14, hd2, _, hd23, hd32⟩ |
    ⟨h3, hd4, hd14, hd2, _, hd23, hd32⟩
  · rw [hd4, hd14, hd2, hd23, hd32, h0]; nlinarith
  · rw [hd4, hd14, hd2, hd23, hd32, h1]; nlinarith
  · rw [hd4, hd14, hd2, hd23, hd32, h2]; nlinarith
  · rw [hd4, hd14, hd2, hd23, hd32, h3]; nlinarith

end OdometerLowerBound5

section MainTheorem

private theorem greedyBhSeq_five_lower_of_formulas {h : ℕ} (hh : 1 ≤ h)
    (hg2 : greedyBhSeq h 2 = h + 1)
    (hg3 : greedyBhSeq h 3 = h ^ 2 + h + 1)
    (hg4 : greedyBhSeq h 4 = h ^ 2 * ((h + 3) / 2) + (3 * h + 2) / 2) :
    (1 / 8 : ℝ) * (h : ℝ) ^ 4 + (1 / 2 : ℝ) * (h : ℝ) ^ 3 ≤ (greedyBhSeq h 5 : ℝ) := by
  by_cases h1 : h = 1
  · subst h1
    norm_num
  · have hcov : ∀ x : ℕ, (x : ℤ) ≤ deltaImg h (deltaEnd h) → x ∈ greedyBhForbidden h 4 := by
      intro x hx
      by_cases hx4 : x < greedyBhSeq h 4
      · rw [greedyBhSeq_succ_eq_mex hh 3] at hx4
        exact greedyBhForbidden_three_subset_four (lt_setMex_imp_mem hx4)
      · have hx_lo : deltaImg h deltaStart ≤ (x : ℤ) := by
          rw [deltaImg_deltaStart, ← greedyBhSeq_four_int hg4]
          exact_mod_cast not_lt.mp hx4
        obtain ⟨w, hw, hw_eq⟩ := deltaImg_surj hh hx_lo hx
        exact mem_greedyBhForbidden_of_delta hh hg2 hg3 hg4 hw hw_eq.symm
    have hnot : greedyBhSeq h 5 ∉ greedyBhForbidden h 4 := by
      rw [greedyBhSeq_succ_eq_mex hh 4]
      exact setMex_notMem (greedyBhForbidden_four_bdd hh)
    have hgt : deltaImg h (deltaEnd h) < (greedyBhSeq h 5 : ℤ) := by
      by_contra hle
      exact hnot (hcov (greedyBhSeq h 5) (not_lt.mp hle))
    have h8 : (h : ℤ) ^ 4 + 4 * (h : ℤ) ^ 3 ≤ 8 * (greedyBhSeq h 5 : ℤ) := by
      have h8end := eight_mul_deltaImg_deltaEnd h
      omega
    have h8r : (h : ℝ) ^ 4 + 4 * (h : ℝ) ^ 3 ≤ 8 * (greedyBhSeq h 5 : ℝ) := by
      exact_mod_cast h8
    linarith

/-- The Section 5 odometer coefficient set $\Delta \subseteq \mathbb{Z}^4$ (`main.tex` lines
320–340), indexed as `d : Fin 4 → ℤ` corresponding to $\langle d_1, d_2, d_3, d_4 \rangle$. -/
def greedyBhDelta5 (h : ℕ) : Set (Fin 4 → ℤ) :=
  { d |
    (∑ i : Fin 4, if 0 ≤ d i then d i else 0) ≤ (h : ℤ) ∧
    1 - (h : ℤ) ≤ (∑ i : Fin 4, if d i < 0 then d i else 0) ∧
    1 ≤ d 3 ∧ d 3 ≤ ((h : ℤ) + 3) / 4 ∧
    d 3 - ((h : ℤ) + 1) / 2 ≤ d 2 ∧ d 2 ≤ ((h : ℤ) + 1) / 2 - d 3 ∧
    d 3 + |d 2| - (h : ℤ) ≤ d 1 ∧ d 1 ≤ (h : ℤ) - d 3 - |d 2| ∧
    1 - (h : ℤ) - (if d 1 ≤ 0 then d 1 else 0) - (if d 2 ≤ 0 then d 2 else 0) -
        (if d 3 ≤ 0 then d 3 else 0) ≤ d 0 ∧
    d 0 ≤ (h : ℤ) - (if 0 ≤ d 1 then d 1 else 0) - (if 0 ≤ d 2 then d 2 else 0) -
        (if 0 ≤ d 3 then d 3 else 0) }

/-- Definitional equality for `greedyBhDelta5`. -/
theorem greedyBhDelta5_def (h : ℕ) :
    greedyBhDelta5 h =
      { d |
        (∑ i : Fin 4, if 0 ≤ d i then d i else 0) ≤ (h : ℤ) ∧
        1 - (h : ℤ) ≤ (∑ i : Fin 4, if d i < 0 then d i else 0) ∧
        1 ≤ d 3 ∧ d 3 ≤ ((h : ℤ) + 3) / 4 ∧
        d 3 - ((h : ℤ) + 1) / 2 ≤ d 2 ∧ d 2 ≤ ((h : ℤ) + 1) / 2 - d 3 ∧
        d 3 + |d 2| - (h : ℤ) ≤ d 1 ∧ d 1 ≤ (h : ℤ) - d 3 - |d 2| ∧
        1 - (h : ℤ) - (if d 1 ≤ 0 then d 1 else 0) - (if d 2 ≤ 0 then d 2 else 0) -
            (if d 3 ≤ 0 then d 3 else 0) ≤ d 0 ∧
        d 0 ≤ (h : ℤ) - (if 0 ≤ d 1 then d 1 else 0) - (if 0 ≤ d 2 then d 2 else 0) -
            (if 0 ≤ d 3 then d 3 else 0) } :=
  rfl

/-- Section 5 interval-coverage theorem (`main.tex` lines 352–356): for $h \ge 1$, every integer
$z$ from $\gamma_4(h)$ up to
$\lfloor h/2 \rfloor \gamma_2(h) + \lfloor (h+1)/4 \rfloor \gamma_3(h) +
\lfloor (h+3)/4 \rfloor \gamma_4(h)$ is the image $\sum_{i=1}^4 d_i \gamma_i(h)$ of some
$d \in \Delta$. -/
theorem greedyBhDelta5_image_cover {h : ℕ} (hh : 1 ≤ h) {z : ℤ}
    (hz_lo : (greedyBhSeq h 4 : ℤ) ≤ z)
    (hz_hi : z ≤ ((h : ℤ) / 2) * (greedyBhSeq h 2 : ℤ) +
      (((h : ℤ) + 1) / 4) * (greedyBhSeq h 3 : ℤ) +
      (((h : ℤ) + 3) / 4) * (greedyBhSeq h 4 : ℤ)) :
    ∃ d ∈ greedyBhDelta5 h, z = ∑ i : Fin 4, d i * (greedyBhSeq h (i.1 + 1) : ℤ) := by
  have hg2 := greedyBhSeq_two hh
  have hg3 := greedyBhSeq_three hh
  have hg4 := greedyBhSeq_four hh
  have hg4_z := greedyBhSeq_four_int hg4
  have hlo' : deltaImg h deltaStart ≤ z := by
    rw [deltaImg_deltaStart, ← hg4_z]; exact hz_lo
  have hhi' : z ≤ deltaImg h (deltaEnd h) := by
    refine hz_hi.trans_eq ?_
    dsimp [deltaImg, deltaEnd, pt4, pt3, pt2, pt1, mkPt]
    rw [hg2, hg3, hg4_z]
    push_cast
    ring
  obtain ⟨w, hw, hw_eq⟩ := deltaImg_surj hh hlo' hhi'
  let d : Fin 4 → ℤ := ![pt1 w, pt2 w, pt3 w, pt4 w]
  refine ⟨d, ?_, ?_⟩
  · obtain ⟨ha4_lo, ha4_hi, ha3_lo, ha3_hi, ha2_lo, ha2_hi, ha1_lo, ha1_hi⟩ := hw
    dsimp [greedyBhDelta5, d]
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp [deltaU4, deltaL3, deltaU3, deltaL2, deltaU2, deltaL1, deltaU1] at *
    refine ⟨?_, ?_, ha4_lo, ha4_hi, ha3_lo, ha3_hi, ha2_lo, ha2_hi, ha1_lo, ha1_hi⟩
    · rcases abs_cases (pt3 w) with ⟨_, _⟩ | ⟨_, _⟩ <;> split_ifs <;> omega
    · rcases abs_cases (pt3 w) with ⟨_, _⟩ | ⟨_, _⟩ <;> split_ifs <;> omega
  · rw [← hw_eq, Fin.sum_univ_four]
    simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add, Fin.isValue,
      Fin.coe_ofNat_eq_mod, Nat.reduceMod, greedyBhSeq_one hh, hg2, hg3, hg4_z]
    dsimp [deltaImg]

/-- The fifth positive element of the greedy $B_h$-set satisfies
$\gamma_5(h) \ge \frac{1}{8} h^4 + \frac{1}{2} h^3$ for every $h \ge 1$
(`\label{thm:g5 lower}`, `main.tex` lines 141–144). -/
theorem greedyBhSeq_five_lower {h : ℕ} (hh : 1 ≤ h) :
    (1 / 8 : ℝ) * (h : ℝ) ^ 4 + (1 / 2 : ℝ) * (h : ℝ) ^ 3 ≤ (greedyBhSeq h 5 : ℝ) :=
  greedyBhSeq_five_lower_of_formulas hh (greedyBhSeq_two hh) (greedyBhSeq_three hh)
    (greedyBhSeq_four hh)

/-- Clearing-denominators natural-number form of Theorem `\label{thm:g5 lower}`:
$h^4 + 4 h^3 \le 8 \gamma_5(h)$ for all $h \ge 1$. -/
theorem eight_mul_greedyBhSeq_five_ge {h : ℕ} (hh : 1 ≤ h) :
    h ^ 4 + 4 * h ^ 3 ≤ 8 * greedyBhSeq h 5 := by
  have hr := greedyBhSeq_five_lower hh
  have hr8 : (h : ℝ) ^ 4 + 4 * (h : ℝ) ^ 3 ≤ 8 * (greedyBhSeq h 5 : ℝ) := by linarith
  exact_mod_cast hr8

end MainTheorem

end Papers.arxiv_2312_10910
