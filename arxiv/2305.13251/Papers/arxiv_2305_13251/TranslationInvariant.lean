module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cao Labora, Francisco Javier
   Fernández, Fernando Adrián F. Tojo, Carlos Villanueva, "Necessary and sufficient conditions
   for distances on the real line", arXiv:2305.13251 (v1), https://arxiv.org/abs/2305.13251.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Subadditive
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2305_13251.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Translation Invariant Distances on the Real Line

Formalization of the Section 1 triangle-inequality erratum check, non-vacuity witness, and
Section 2 characterization of translation invariant distances on `ℝ` via even subadditive
functions, together with the monotone restriction criterion and counterexamples from
`arXiv:2305.13251v1`, using standard Lean axioms.

## Main declarations

- `reversed_triangle_no_distance`: no positive-definite symmetric function satisfies the reversed
  triangle inequality.
- `absDiffDist`, `isDistance_absDiffDist`, `isTranslationInvariant_absDiffDist`: standard
  Euclidean distance on `ℝ` as a non-vacuity witness.
- `isDistance_translationInvariant_iff`: characterization of translation invariant distances in
  terms of even subadditive functions vanishing only at `0`.
- `isDistance_translationInvariant_iff_nonneg`: factorization through `g ‖x - y‖₊` with
  subadditive even extension `evenExt g`.
- `exa1Pos`, `exa1Fun`, `subadditive_exa1Pos`, `not_subadditive_exa1Fun`,
  `not_isDistance_exa1`: subadditive function on `[0, ∞)` whose even extension is not
  subadditive and hence does not induce a metric.
- `nonneg_of_monotone_subadditive`, `subadditive_evenExt_of_monotone`: any monotone subadditive
  function on `[0, ∞)` is non-negative and has subadditive even extension.
- `isDistance_translationInvariant_monotone_iff`: characterization of monotone translation
  invariant distances via monotone subadditive functions on `[0, ∞)`.
- `exa2Pos`, `exa2Fun`, `subadditive_exa2Fun`, `not_monotone_exa2Pos`, `isDistance_exa2`,
  `isTranslationInvariant_exa2`: non-monotone function on `[0, ∞)` whose even extension is
  subadditive and therefore induces a translation invariant metric.

## Source correspondence

- `DR.tex` lines 366–372 (metric axioms, non-vacuity of `IsDistance`).
- `DR.tex` lines 376–388 (Theorem `t0`).
- `DR.tex` lines 390–391 (Remark on factorization via `evenExt`).
- `DR.tex` lines 394–827 (Example `exa1`).
- `DR.tex` lines 829–833 (Remarks including `r1`).
- `DR.tex` lines 835–838 (Corollary `c1`).
- `DR.tex` lines 840–1277 (Example `exa2`).

## Formalization Notes

In `DR.tex` line 370, the triangle inequality is printed with a reversed inequality sign
(`d(x,y) + d(y,z) ≤ d(x,z)`). `reversed_triangle_no_distance` proves that no function satisfying
positive definiteness (`PosDefOffDiag`) and symmetry (`IsSymmetricDist`) can satisfy the
reversed inequality; all results in the paper use the standard inequality
`d(x,z) ≤ d(x,y) + d(y,z)` encoded in `IsDistance`.
-/

public section

namespace Papers.arxiv_2305_13251

open scoped NNReal

private theorem nnnorm_sub_comm (x y : ℝ) : ‖x - y‖₊ = ‖y - x‖₊ :=
  Subtype.ext (norm_sub_rev x y)

/-! ### Section 1 erratum and non-vacuity witness -/

/-- No positive-definite symmetric function `d : ℝ × ℝ → ℝ` satisfies the reversed triangle
inequality `d (x, y) + d (y, z) ≤ d (x, z)`. -/
theorem reversed_triangle_no_distance :
    ¬ ∃ d : ℝ × ℝ → ℝ, PosDefOffDiag d ∧ IsSymmetricDist d ∧
      ∀ x y z : ℝ, d (x, y) + d (y, z) ≤ d (x, z) := by
  rintro ⟨d, hpos, hsymm, hrev⟩
  have h1 : d (0, 1) + d (1, 0) ≤ d (0, 0) := hrev 0 1 0
  have h2 : d (1, 0) = d (0, 1) := (isSymmetricDist_iff d).1 hsymm 1 0
  have hpos' := (posDefOffDiag_iff d).1 hpos
  have h00 : d (0, 0) = 0 := hpos'.2 0
  have h01 : 0 < d (0, 1) := hpos'.1 0 1 zero_ne_one
  linarith

/-- The standard Euclidean distance `(x, y) ↦ |y - x|` on `ℝ`. -/
noncomputable def absDiffDist (p : ℝ × ℝ) : ℝ := |p.2 - p.1|

/-- Function-level formula for `absDiffDist`. -/
theorem absDiffDist_def : absDiffDist = fun p : ℝ × ℝ ↦ |p.2 - p.1| := by rfl

/-- Evaluation formula for `absDiffDist`. -/
@[simp]
theorem absDiffDist_apply (p : ℝ × ℝ) : absDiffDist p = |p.2 - p.1| := by rfl

/-- The standard Euclidean distance `absDiffDist` satisfies `IsDistance`. -/
theorem isDistance_absDiffDist : IsDistance absDiffDist := by
  refine (isDistance_iff absDiffDist).2
    ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · simp [abs_nonneg]
  · simp [abs_eq_zero, sub_eq_zero, eq_comm]
  · simp [abs_sub_comm]
  · simp only [absDiffDist_apply]
    calc
      |z - x| = |(z - y) + (y - x)| := by ring_nf
      _ ≤ |z - y| + |y - x| := abs_add_le _ _
      _ = |y - x| + |z - y| := add_comm _ _

/-- The standard Euclidean distance `absDiffDist` is translation invariant. -/
theorem isTranslationInvariant_absDiffDist : IsTranslationInvariant absDiffDist := by
  refine (isTranslationInvariant_iff absDiffDist).2 fun x y z ↦ ?_
  simp [add_sub_add_right_eq_sub]

/-! ### Characterization of translation invariant distances -/

/-- A function `d : ℝ × ℝ → ℝ` is a translation invariant distance if and only if
`d (x, y) = f (y - x)` for an even subadditive function `f : ℝ → ℝ` with `f 0 = 0` and
`0 < f x` for all `x ≠ 0`. -/
theorem isDistance_translationInvariant_iff (d : ℝ × ℝ → ℝ) :
    (IsTranslationInvariant d ∧ IsDistance d) ↔
      ∃ f : ℝ → ℝ, Function.Even f ∧ Subadditive f ∧ f 0 = 0 ∧
        (∀ x ≠ 0, 0 < f x) ∧ ∀ x y : ℝ, d (x, y) = f (y - x) := by
  constructor
  · rintro ⟨htrans, hdist⟩
    have htr := (isTranslationInvariant_iff d).1 htrans
    refine ⟨fun x ↦ d (0, x), fun x ↦ ?_, fun x y ↦ ?_, hdist.self 0,
      fun x hx ↦ hdist.pos_of_ne hx.symm, fun x y ↦ ?_⟩
    · calc
        d (0, -x) = d (0 + x, -x + x) := (htr 0 (-x) x).symm
        _ = d (x, 0) := by ring_nf
        _ = d (0, x) := hdist.symm x 0
    · calc
        d (0, x + y) = d (0 + (-x), (x + y) + (-x)) := (htr 0 (x + y) (-x)).symm
        _ = d (-x, y) := by ring_nf
        _ ≤ d (-x, 0) + d (0, y) := hdist.triangle (-x) 0 y
        _ = d (-x + x, 0 + x) + d (0, y) := by rw [htr (-x) 0 x]
        _ = d (0, x) + d (0, y) := by ring_nf
    · calc
        d (x, y) = d (x + (-x), y + (-x)) := (htr x y (-x)).symm
        _ = d (0, y - x) := by ring_nf
  · rintro ⟨f, heven, hsub, hf0, hfpos, hd⟩
    refine ⟨(isTranslationInvariant_iff d).2 fun x y z ↦ ?_, isDistance_of_axioms
      (fun x ↦ ?_) (fun x y h ↦ ?_) (fun x y ↦ ?_) (fun x y z ↦ ?_)⟩
    · rw [hd (x + z) (y + z), hd x y, add_sub_add_right_eq_sub]
    · rw [hd x x, sub_self, hf0]
    · by_contra hne
      have hpos : 0 < d (x, y) := by
        rw [hd x y]
        exact hfpos (y - x) (sub_ne_zero.2 (Ne.symm hne))
      linarith
    · rw [hd x y, hd y x, ← heven (x - y), neg_sub]
    · calc
        d (x, z) = f (z - x) := hd x z
        _ = f ((z - y) + (y - x)) := by ring_nf
        _ ≤ f (z - y) + f (y - x) := hsub (z - y) (y - x)
        _ = d (x, y) + d (y, z) := by rw [hd x y, hd y z, add_comm]

/-- A function `d : ℝ × ℝ → ℝ` is a translation invariant distance if and only if it factorizes
as `d (x, y) = g ‖x - y‖₊` for a non-negative `g : ℝ≥0 → ℝ` vanishing only at `0` whose even
extension `evenExt g` is subadditive. -/
theorem isDistance_translationInvariant_iff_nonneg (d : ℝ × ℝ → ℝ) :
    (IsTranslationInvariant d ∧ IsDistance d) ↔
      ∃ g : ℝ≥0 → ℝ, (∀ x, 0 ≤ g x) ∧ g 0 = 0 ∧ (∀ x > 0, 0 < g x) ∧
        Subadditive (evenExt g) ∧ ∀ x y : ℝ, d (x, y) = g ‖x - y‖₊ := by
  rw [isDistance_translationInvariant_iff]
  constructor
  · rintro ⟨f, heven, hsub, hf0, hfpos, hd⟩
    refine ⟨fun x ↦ f (x : ℝ), fun x ↦ ?_, by simpa using hf0, fun x hx ↦ ?_, ?_, fun x y ↦ ?_⟩
    · by_cases hx : x = 0
      · simp [hx, hf0]
      · exact le_of_lt (hfpos x (NNReal.coe_ne_zero.2 hx))
    · exact hfpos x (NNReal.coe_pos.2 hx).ne'
    · have hfeq : evenExt (fun x : ℝ≥0 ↦ f (x : ℝ)) = f := by
        ext x
        rw [evenExt_apply]
        rcases le_total 0 x with hx | hx
        · rw [coe_nnNorm, Real.norm_of_nonneg hx]
        · rw [coe_nnNorm, Real.norm_of_nonpos hx, heven x]
      rwa [hfeq]
    · dsimp only
      rw [hd x y, ← heven (y - x), neg_sub]
      rcases le_total 0 (x - y) with hxy | hxy
      · rw [coe_nnNorm, Real.norm_of_nonneg hxy]
      · rw [coe_nnNorm, Real.norm_of_nonpos hxy, heven (x - y)]
  · rintro ⟨g, _, hg0, hgpos, hsub, hd⟩
    refine ⟨evenExt g, evenExt_neg g, hsub, ?_, fun x hx ↦ ?_, fun x y ↦ ?_⟩
    · rw [evenExt_zero, hg0]
    · rw [evenExt_apply]
      exact hgpos ‖x‖₊ (nnNorm_pos.2 hx)
    · rw [evenExt_apply, nnnorm_sub_comm, hd x y]

/-! ### Subadditive function on `[0, ∞)` whose even extension fails subadditivity -/

/-- Piecewise function on `[0, ∞)` rising linearly from `0` to `1` on `[0, 1]`, falling linearly
from `1` to `1 / 3` on `[1, 5 / 3]`, and constant `1 / 3` on `[5 / 3, ∞)`. -/
noncomputable def exa1Pos (x : ℝ≥0) : ℝ :=
  if (x : ℝ) < 1 then (x : ℝ)
  else if (x : ℝ) < 5 / 3 then 2 - (x : ℝ)
  else 1 / 3

/-- Function-level formula for `exa1Pos`. -/
theorem exa1Pos_def :
    exa1Pos = fun x : ℝ≥0 ↦
      if (x : ℝ) < 1 then (x : ℝ)
      else if (x : ℝ) < 5 / 3 then 2 - (x : ℝ)
      else 1 / 3 := by rfl

/-- Evaluation formula for `exa1Pos`. -/
@[simp]
theorem exa1Pos_apply (x : ℝ≥0) :
    exa1Pos x =
      if (x : ℝ) < 1 then (x : ℝ)
      else if (x : ℝ) < 5 / 3 then 2 - (x : ℝ)
      else 1 / 3 := by rfl

/-- Even extension of `exa1Pos` to `ℝ`. -/
noncomputable def exa1Fun (x : ℝ) : ℝ := evenExt exa1Pos x

/-- Function-level formula for `exa1Fun`. -/
theorem exa1Fun_def : exa1Fun = evenExt exa1Pos := by rfl

/-- Evaluation formula for `exa1Fun`. -/
@[simp]
theorem exa1Fun_apply (x : ℝ) : exa1Fun x = exa1Pos ‖x‖₊ := by
  rw [exa1Fun_def, evenExt_apply]

/-- Piecewise evaluation of `exa1Fun` in terms of `|x|`. -/
theorem exa1Fun_eq_ite (x : ℝ) :
    exa1Fun x =
      if |x| < 1 then |x|
      else if |x| < 5 / 3 then 2 - |x|
      else 1 / 3 := by
  rw [exa1Fun_apply, exa1Pos_apply, coe_nnNorm, Real.norm_eq_abs]

/-- `exa1Pos` is non-negative on `[0, ∞)`. -/
theorem exa1Pos_nonneg (x : ℝ≥0) : 0 ≤ exa1Pos x := by
  rw [exa1Pos_apply]
  split_ifs <;> linarith [NNReal.coe_nonneg x]

/-- `exa1Pos` vanishes at `0`. -/
theorem exa1Pos_zero : exa1Pos 0 = 0 := by
  simp [exa1Pos_apply]

/-- `exa1Pos` is strictly positive on `(0, ∞)`. -/
theorem exa1Pos_pos_of_pos {x : ℝ≥0} (hx : 0 < x) : 0 < exa1Pos x := by
  rw [exa1Pos_apply]
  split_ifs
  · exact NNReal.coe_pos.2 hx
  · linarith
  · norm_num

private theorem exa1Pos_of_lt_one {x : ℝ≥0} (hx : (x : ℝ) < 1) : exa1Pos x = x := by
  rw [exa1Pos_apply]
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hx)

private theorem exa1Pos_le_one (x : ℝ≥0) : exa1Pos x ≤ 1 := by
  rw [exa1Pos_apply]
  split_ifs <;> linarith

private theorem exa1Pos_antitone_ge_one {x y : ℝ≥0} (hx : 1 ≤ (x : ℝ)) (hxy : x ≤ y) :
    exa1Pos y ≤ exa1Pos x := by
  have hxy' : (x : ℝ) ≤ y := NNReal.coe_le_coe.2 hxy
  rw [exa1Pos_apply, exa1Pos_apply]
  split_ifs <;> linarith

/-- `exa1Pos` is subadditive on `[0, ∞)`. -/
theorem subadditive_exa1Pos : Subadditive exa1Pos := by
  have h_wlog : ∀ x y : ℝ≥0, y ≤ x → exa1Pos (x + y) ≤ exa1Pos x + exa1Pos y := by
    intro x y hyx
    have hxy_add : x ≤ x + y := le_self_add
    by_cases h2 : 2 ≤ (x : ℝ) + (y : ℝ)
    · have hx1 : 1 ≤ (x : ℝ) := by linarith [NNReal.coe_le_coe.2 hyx]
      exact (exa1Pos_antitone_ge_one hx1 hxy_add).trans
        (le_add_of_nonneg_right (exa1Pos_nonneg y))
    · push Not at h2
      by_cases h1 : 1 ≤ (x : ℝ) + (y : ℝ)
      · by_cases hx1 : 1 ≤ (x : ℝ)
        · exact (exa1Pos_antitone_ge_one hx1 hxy_add).trans
            (le_add_of_nonneg_right (exa1Pos_nonneg y))
        · push Not at hx1
          have hy1 : (y : ℝ) < 1 := (NNReal.coe_le_coe.2 hyx).trans_lt hx1
          rw [exa1Pos_of_lt_one hx1, exa1Pos_of_lt_one hy1]
          exact (exa1Pos_le_one (x + y)).trans h1
      · push Not at h1
        have hx1 : (x : ℝ) < 1 := by linarith [NNReal.coe_nonneg y]
        have hy1 : (y : ℝ) < 1 := by linarith [NNReal.coe_nonneg x]
        have hsum1 : ((x + y : ℝ≥0) : ℝ) < 1 := by simpa using h1
        rw [exa1Pos_of_lt_one hx1, exa1Pos_of_lt_one hy1, exa1Pos_of_lt_one hsum1]
        simp
  intro x y
  rcases le_total y x with hyx | hxy
  · exact h_wlog x y hyx
  · rw [add_comm x y, add_comm (exa1Pos x) (exa1Pos y)]
    exact h_wlog y x hxy

/-- The even extension `evenExt exa1Pos` is not subadditive on `ℝ`. -/
theorem not_subadditive_exa1Fun : ¬ Subadditive (evenExt exa1Pos) := by
  intro hsub
  have h := hsub 3 (-2)
  have h1 : evenExt exa1Pos (3 + (-2)) = 1 := by
    rw [evenExt_apply]
    norm_num [exa1Pos_apply]
  have h3 : evenExt exa1Pos 3 = 1 / 3 := by
    rw [evenExt_apply]
    norm_num [exa1Pos_apply]
  have hm2 : evenExt exa1Pos (-2) = 1 / 3 := by
    rw [evenExt_apply]
    norm_num [exa1Pos_apply]
  rw [h1, h3, hm2] at h
  norm_num at h

/-- The function `(x, y) ↦ exa1Pos ‖y - x‖₊` is not a distance on `ℝ`. -/
theorem not_isDistance_exa1 : ¬ IsDistance (fun p : ℝ × ℝ ↦ exa1Pos ‖p.2 - p.1‖₊) := by
  intro hd
  apply not_subadditive_exa1Fun
  intro x y
  have htri := hd.triangle (-x) 0 y
  simp only [evenExt_apply]
  have hxy : ‖y - -x‖₊ = ‖x + y‖₊ := by
    congr 1
    ring
  have hx : ‖(0 : ℝ) - -x‖₊ = ‖x‖₊ := by
    congr 1
    ring
  have hy : ‖y - (0 : ℝ)‖₊ = ‖y‖₊ := by simp
  rwa [hxy, hx, hy] at htri

/-! ### Monotone criterion and non-monotone counterexample -/

/-- Any monotone subadditive function on `[0, ∞)` is non-negative. -/
theorem nonneg_of_monotone_subadditive {g : ℝ≥0 → ℝ} (hg_mono : Monotone g)
    (hg_sub : Subadditive g) (x : ℝ≥0) : 0 ≤ g x := by
  have h0 : g 0 ≤ g 0 + g 0 := by simpa using hg_sub 0 0
  exact le_trans (by linarith) (hg_mono (zero_le : (0 : ℝ≥0) ≤ x))

/-- If `g : ℝ≥0 → ℝ` is monotone and subadditive, then its even extension `evenExt g` is
subadditive on `ℝ`. -/
theorem subadditive_evenExt_of_monotone {g : ℝ≥0 → ℝ} (hg_mono : Monotone g)
    (hg_sub : Subadditive g) : Subadditive (evenExt g) := by
  intro x y
  rw [evenExt_apply, evenExt_apply, evenExt_apply]
  exact (hg_mono (nnNorm_add_le x y)).trans (hg_sub ‖x‖₊ ‖y‖₊)

/-- A function `d : ℝ × ℝ → ℝ` is a translation invariant distance satisfying
`d (0, x) ≤ d (0, y)` for `0 ≤ x ≤ y` if and only if `d (x, y) = g ‖y - x‖₊` for a
subadditive monotone function `g : ℝ≥0 → ℝ` with `g 0 = 0` and `0 < g x` for `x > 0`. -/
theorem isDistance_translationInvariant_monotone_iff (d : ℝ × ℝ → ℝ) :
    (IsTranslationInvariant d ∧ IsDistance d ∧
      ∀ x y : ℝ, 0 ≤ x → x ≤ y → d (0, x) ≤ d (0, y)) ↔
      ∃ g : ℝ≥0 → ℝ, Subadditive g ∧ Monotone g ∧ g 0 = 0 ∧
        (∀ x > 0, 0 < g x) ∧ ∀ x y : ℝ, d (x, y) = g ‖y - x‖₊ := by
  constructor
  · rintro ⟨htrans, hdist, hmono⟩
    obtain ⟨f, heven, _, _, _, hd⟩ :=
      (isDistance_translationInvariant_iff d).1 ⟨htrans, hdist⟩
    refine ⟨fun x ↦ d (0, (x : ℝ)), fun x y ↦ ?_, fun x y hxy ↦ ?_, hdist.self 0,
      fun x hx ↦ ?_, fun x y ↦ ?_⟩
    · dsimp only
      have htri : d (0, ((x + y : ℝ≥0) : ℝ)) ≤ d (0, (x : ℝ)) + d ((x : ℝ), (x + y : ℝ)) :=
        hdist.triangle 0 (x : ℝ) ((x + y : ℝ≥0) : ℝ)
      have htr := (isTranslationInvariant_iff d).1 htrans 0 (y : ℝ) (x : ℝ)
      rw [zero_add, add_comm (y : ℝ) (x : ℝ)] at htr
      rw [NNReal.coe_add, htr] at htri
      exact htri
    · exact hmono x y (NNReal.coe_nonneg x) (NNReal.coe_le_coe.2 hxy)
    · exact hdist.pos_of_ne (NNReal.coe_pos.2 hx).ne
    · dsimp only
      rw [hd x y, hd 0 ‖y - x‖₊, sub_zero]
      rcases le_total 0 (y - x) with hxy | hxy
      · rw [coe_nnNorm, Real.norm_of_nonneg hxy]
      · rw [coe_nnNorm, Real.norm_of_nonpos hxy, heven (y - x)]
  · rintro ⟨g, hsub, hmono, hg0, hgpos, hd⟩
    have hsub_ext : Subadditive (evenExt g) := subadditive_evenExt_of_monotone hmono hsub
    have hnonneg : ∀ x : ℝ≥0, 0 ≤ g x := nonneg_of_monotone_subadditive hmono hsub
    have ⟨htrans, hdist⟩ := (isDistance_translationInvariant_iff_nonneg d).2
      ⟨g, hnonneg, hg0, hgpos, hsub_ext, fun x y ↦ by rw [hd x y, nnnorm_sub_comm]⟩
    refine ⟨htrans, hdist, fun x y hx hxy ↦ ?_⟩
    rw [hd 0 x, hd 0 y, sub_zero, sub_zero]
    have hle : ‖x‖₊ ≤ ‖y‖₊ := by
      rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm, Real.norm_of_nonneg hx,
        Real.norm_of_nonneg (hx.trans hxy)]
      exact hxy
    exact hmono hle

/-- Piecewise function on `[0, ∞)` rising linearly from `0` to `1` on `[0, 1]`, falling linearly
from `1` to `2 / 3` on `[1, 4 / 3]`, and constant `2 / 3` on `[4 / 3, ∞)`. -/
noncomputable def exa2Pos (x : ℝ≥0) : ℝ :=
  if (x : ℝ) < 1 then (x : ℝ)
  else if (x : ℝ) < 4 / 3 then 2 - (x : ℝ)
  else 2 / 3

/-- Function-level formula for `exa2Pos`. -/
theorem exa2Pos_def :
    exa2Pos = fun x : ℝ≥0 ↦
      if (x : ℝ) < 1 then (x : ℝ)
      else if (x : ℝ) < 4 / 3 then 2 - (x : ℝ)
      else 2 / 3 := by rfl

/-- Evaluation formula for `exa2Pos`. -/
@[simp]
theorem exa2Pos_apply (x : ℝ≥0) :
    exa2Pos x =
      if (x : ℝ) < 1 then (x : ℝ)
      else if (x : ℝ) < 4 / 3 then 2 - (x : ℝ)
      else 2 / 3 := by rfl

/-- Even extension of `exa2Pos` to `ℝ`. -/
noncomputable def exa2Fun (x : ℝ) : ℝ := evenExt exa2Pos x

/-- Function-level formula for `exa2Fun`. -/
theorem exa2Fun_def : exa2Fun = evenExt exa2Pos := by rfl

/-- Evaluation formula for `exa2Fun`. -/
@[simp]
theorem exa2Fun_apply (x : ℝ) : exa2Fun x = exa2Pos ‖x‖₊ := by
  rw [exa2Fun_def, evenExt_apply]

/-- Piecewise evaluation of `exa2Fun` in terms of `|x|`. -/
theorem exa2Fun_eq_ite (x : ℝ) :
    exa2Fun x =
      if |x| < 1 then |x|
      else if |x| < 4 / 3 then 2 - |x|
      else 2 / 3 := by
  rw [exa2Fun_apply, exa2Pos_apply, coe_nnNorm, Real.norm_eq_abs]

private theorem exa2Fun_even : Function.Even exa2Fun := by
  intro x
  rw [exa2Fun_apply, exa2Fun_apply, nnNorm_neg]

private theorem exa2Fun_nonneg (x : ℝ) : 0 ≤ exa2Fun x := by
  rw [exa2Fun_eq_ite]
  split_ifs <;> linarith [abs_nonneg x]

private theorem exa2Fun_le_one (x : ℝ) : exa2Fun x ≤ 1 := by
  rw [exa2Fun_eq_ite]
  split_ifs <;> linarith [abs_nonneg x]

private theorem exa2Fun_of_nonneg_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    exa2Fun x = x := by
  rw [exa2Fun_eq_ite, abs_of_nonneg hx0]
  split_ifs <;> linarith

private theorem exa2Fun_of_one_le_le_four_thirds {x : ℝ} (hx1 : 1 ≤ x) (hx4 : x ≤ 4 / 3) :
    exa2Fun x = 2 - x := by
  rw [exa2Fun_eq_ite, abs_of_nonneg (by linarith)]
  split_ifs <;> linarith

private theorem exa2Fun_of_four_thirds_le {x : ℝ} (hx : 4 / 3 ≤ x) :
    exa2Fun x = 2 / 3 := by
  rw [exa2Fun_eq_ite, abs_of_nonneg (by linarith)]
  split_ifs <;> linarith

private theorem two_thirds_le_exa2Fun_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    2 / 3 ≤ exa2Fun x := by
  rw [exa2Fun_eq_ite, abs_of_nonneg (by linarith)]
  split_ifs <;> linarith

private theorem third_le_exa2Fun_of_le_neg_third {y : ℝ} (hy : y ≤ -1 / 3) :
    1 / 3 ≤ exa2Fun y := by
  rw [exa2Fun_eq_ite, abs_of_nonpos (by linarith)]
  split_ifs <;> linarith

private theorem exa2Fun_of_neg_one_le_nonpos {y : ℝ} (hy1 : -1 ≤ y) (hy0 : y ≤ 0) :
    exa2Fun y = -y := by
  rw [exa2Fun_eq_ite, abs_of_nonpos hy0]
  split_ifs <;> linarith

private theorem exa2Fun_antitone_ge_one {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    exa2Fun b ≤ exa2Fun a := by
  rw [exa2Fun_eq_ite, exa2Fun_eq_ite, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  split_ifs <;> linarith

private theorem exa2Fun_le_of_le_two_thirds {t x : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 2 / 3)
    (htx : t ≤ x) : exa2Fun t ≤ exa2Fun x := by
  rw [exa2Fun_of_nonneg_le_one ht0 (by linarith), exa2Fun_eq_ite, abs_of_nonneg (by linarith)]
  split_ifs <;> linarith

/-- `exa2Fun` is subadditive on `ℝ`. -/
theorem subadditive_exa2Fun : Subadditive exa2Fun := by
  have h_main : ∀ x y : ℝ, 0 ≤ x + y → y ≤ x → exa2Fun (x + y) ≤ exa2Fun x + exa2Fun y := by
    intro x y hsum hyx
    have hx0 : 0 ≤ x := by linarith
    by_cases h2 : 2 ≤ x + y
    · have hx1 : 1 ≤ x := by linarith
      rw [exa2Fun_of_four_thirds_le (by linarith)]
      linarith [two_thirds_le_exa2Fun_of_one_le hx1, exa2Fun_nonneg y]
    · push Not at h2
      by_cases h1 : 1 ≤ x + y
      · by_cases hx1 : x < 1
        · have hy0 : 0 ≤ y := by linarith
          rw [exa2Fun_of_nonneg_le_one hx0 hx1.le, exa2Fun_of_nonneg_le_one hy0 (by linarith)]
          exact (exa2Fun_le_one (x + y)).trans h1
        · push Not at hx1
          rcases le_or_gt 0 y with hy0 | hy0
          · exact (exa2Fun_antitone_ge_one hx1 (by linarith)).trans
              (le_add_of_nonneg_right (exa2Fun_nonneg y))
          · by_cases h43 : 4 / 3 ≤ x + y
            · rw [exa2Fun_of_four_thirds_le h43]
              linarith [two_thirds_le_exa2Fun_of_one_le hx1, exa2Fun_nonneg y]
            · push Not at h43
              rw [exa2Fun_of_one_le_le_four_thirds h1 h43.le]
              by_cases hy3 : y ≤ -1 / 3
              · linarith [two_thirds_le_exa2Fun_of_one_le hx1,
                  third_le_exa2Fun_of_le_neg_third hy3]
              · push Not at hy3
                have hy_eq : exa2Fun y = -y :=
                  exa2Fun_of_neg_one_le_nonpos (by linarith) hy0.le
                rcases le_or_gt x (4 / 3) with hx4 | hx4
                · rw [exa2Fun_of_one_le_le_four_thirds hx1 hx4, hy_eq]
                  linarith
                · rw [exa2Fun_of_four_thirds_le hx4.le, hy_eq]
                  linarith
      · push Not at h1
        by_cases h23 : 2 / 3 ≤ x + y
        · rw [exa2Fun_of_nonneg_le_one hsum h1.le]
          rcases le_or_gt 0 y with hy0 | hy0
          · rw [exa2Fun_of_nonneg_le_one hx0 (by linarith),
              exa2Fun_of_nonneg_le_one hy0 (by linarith)]
          · by_cases hx1 : x ≤ 1
            · rw [exa2Fun_of_nonneg_le_one hx0 hx1,
                exa2Fun_of_neg_one_le_nonpos (by linarith) hy0.le]
              linarith
            · push Not at hx1
              by_cases hx4 : x ≤ 4 / 3
              · rw [exa2Fun_of_one_le_le_four_thirds hx1.le hx4,
                  exa2Fun_of_neg_one_le_nonpos (by linarith) hy0.le]
                linarith
              · push Not at hx4
                rw [exa2Fun_of_four_thirds_le hx4.le]
                linarith [third_le_exa2Fun_of_le_neg_third (by linarith : y ≤ -1 / 3)]
        · push Not at h23
          rcases le_or_gt 0 y with hy0 | hy0
          · rw [exa2Fun_of_nonneg_le_one hsum (by linarith),
              exa2Fun_of_nonneg_le_one hx0 (by linarith),
              exa2Fun_of_nonneg_le_one hy0 (by linarith)]
          · exact (exa2Fun_le_of_le_two_thirds hsum h23.le (by linarith)).trans
              (le_add_of_nonneg_right (exa2Fun_nonneg y))
  intro x y
  rcases le_total 0 (x + y) with hsum | hsum
  · rcases le_total y x with hyx | hxy
    · exact h_main x y hsum hyx
    · rw [add_comm x y, add_comm (exa2Fun x) (exa2Fun y)]
      exact h_main y x (by linarith) hxy
  · have hsum' : 0 ≤ -x + -y := by linarith
    have heq : exa2Fun (x + y) = exa2Fun (-x + -y) := by
      rw [← exa2Fun_even (x + y)]
      congr 1
      ring
    rw [heq, ← exa2Fun_even x, ← exa2Fun_even y]
    rcases le_total (-y) (-x) with hyx | hxy
    · exact h_main (-x) (-y) hsum' hyx
    · rw [add_comm (-x) (-y), add_comm (exa2Fun (-x)) (exa2Fun (-y))]
      exact h_main (-y) (-x) (by linarith) hxy

/-- `exa2Pos` is not monotone on `[0, ∞)`. -/
theorem not_monotone_exa2Pos : ¬ Monotone exa2Pos := by
  intro hmono
  have hle : (1 : ℝ≥0) ≤ 4 / 3 := by
    rw [← NNReal.coe_le_coe]
    norm_num
  have h := hmono hle
  have h1 : exa2Pos 1 = 1 := by norm_num [exa2Pos_apply]
  have h43 : exa2Pos (4 / 3) = 2 / 3 := by norm_num [exa2Pos_apply]
  rw [h1, h43] at h
  norm_num at h

private theorem exa2_translationInvariant_and_isDistance :
    IsTranslationInvariant (fun p : ℝ × ℝ ↦ exa2Fun (p.2 - p.1)) ∧
      IsDistance (fun p : ℝ × ℝ ↦ exa2Fun (p.2 - p.1)) := by
  refine (isDistance_translationInvariant_iff _).2
    ⟨exa2Fun, exa2Fun_even, subadditive_exa2Fun, ?_, fun x hx ↦ ?_, fun _ _ ↦ rfl⟩
  · exact exa2Fun_of_nonneg_le_one le_rfl zero_le_one
  · rw [exa2Fun_eq_ite]
    have hpos : 0 < |x| := abs_pos.2 hx
    split_ifs <;> linarith

/-- The function `(x, y) ↦ exa2Fun (y - x)` satisfies `IsDistance`. -/
theorem isDistance_exa2 : IsDistance (fun p : ℝ × ℝ ↦ exa2Fun (p.2 - p.1)) :=
  exa2_translationInvariant_and_isDistance.2

/-- The function `(x, y) ↦ exa2Fun (y - x)` is translation invariant. -/
theorem isTranslationInvariant_exa2 :
    IsTranslationInvariant (fun p : ℝ × ℝ ↦ exa2Fun (p.2 - p.1)) :=
  exa2_translationInvariant_and_isDistance.1

end Papers.arxiv_2305_13251

end
