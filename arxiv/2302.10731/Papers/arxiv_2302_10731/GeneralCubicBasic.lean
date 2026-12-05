module

/- Source paper attribution (adapted work):
Title: Real roots of real cubics and optimization
Authors: Heinz H. Bauschke, Manish Krishan Lal, Xianfu Wang
Source: arXiv:2302.10731 (v1, staged 230220.tex, Feb 20, 2023), https://arxiv.org/abs/2302.10731v1
Copyright: Copyright (c) 2023 Heinz H. Bauschke, Manish Krishan Lal, Xianfu Wang
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2302_10731.DepressedCubicBasic
public import Papers.arxiv_2302_10731.Facts

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# The General Cubic: Parameters, Inflection Shift, and Monotonicity

This module formalizes the foundational definitions, translation shift `x = z + x₀`
(`x₀ = -b / (3 * a)`), multiplicity preservation, derivatives, unique inflection point, and
Case 1 critical-point monotonicity of Section 3 ("The general cubic") of Bauschke, Krishan Lal,
and Wang, *Real roots of real cubics and optimization* (`arXiv:2302.10731v1`, staged `230220.tex`),
for `Polynomial.cubicPoly a b c d` (`a > 0`).

## Main declarations

* `Papers.arxiv_2302_10731.generalInflection`,
  `Papers.arxiv_2302_10731.generalDepressedP`,
  `Papers.arxiv_2302_10731.generalDepressedQ`,
  `Papers.arxiv_2302_10731.generalDelta`,
  `Papers.arxiv_2302_10731.generalCritNeg`,
  `Papers.arxiv_2302_10731.generalCritPos`,
  `Papers.arxiv_2302_10731.generalTrigRoot`: core parameters and root formulas.
* `Papers.arxiv_2302_10731.generalCubic_eval_add_inflection`,
  `Papers.arxiv_2302_10731.cubicPoly_comp_X_add_inflection`,
  `Papers.arxiv_2302_10731.cubicPoly_rootMultiplicity_eq_depressed`,
  `Papers.arxiv_2302_10731.cubicPoly_roots_eq_map_depressed`,
  `Papers.arxiv_2302_10731.cubicPoly_map_roots_eq_map_depressed`: algebraic and multiplicity-
  preserving translation bridge.
* `Papers.arxiv_2302_10731.deriv_generalCubic`,
  `Papers.arxiv_2302_10731.deriv_deriv_generalCubic`,
  `Papers.arxiv_2302_10731.strictConcaveOn_generalCubic_Iic`,
  `Papers.arxiv_2302_10731.strictConvexOn_generalCubic_Ici`,
  `Papers.arxiv_2302_10731.generalCubic_inflection_unique`: derivatives and unique inflection
  point at `x₀`.
* `Papers.arxiv_2302_10731.generalCubic_crit_monotonicity`: critical points and piecewise
  monotonicity when `3 * a * c < b ^ 2`.

## Source correspondence

* `230220.tex` (`arXiv:2302.10731v1`), Section `\label{sec:gencubic}`
  (lines 1043–1101):
  - Equations `\label{e:gencubic}`, `\label{e:defpq}`.
  - Theorem `\label{t:genroots}` concavity/convexity, unique inflection, and `\label{t:genroots1}`
    critical-point monotonicity claims.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_10731

open Polynomial Real Complex

/-! ### Core parameters and APIs -/

/-- Inflection point `x₀ = -b / (3 * a)` of `a * x ^ 3 + b * x ^ 2 + c * x + d`. -/
noncomputable def generalInflection (a b : ℝ) : ℝ :=
  -b / (3 * a)

/-- Definitional expansion of `generalInflection`. -/
theorem generalInflection_def (a b : ℝ) :
    generalInflection a b = -b / (3 * a) := rfl

/-- Depressed linear coefficient `p = (3 * a * c - b ^ 2) / (3 * a ^ 2)`. -/
noncomputable def generalDepressedP (a b c : ℝ) : ℝ :=
  (3 * a * c - b ^ 2) / (3 * a ^ 2)

/-- Definitional expansion of `generalDepressedP`. -/
theorem generalDepressedP_def (a b c : ℝ) :
    generalDepressedP a b c = (3 * a * c - b ^ 2) / (3 * a ^ 2) := rfl

/-- Depressed constant coefficient
`q = (27 * a ^ 2 * d + 2 * b ^ 3 - 9 * a * b * c) / (27 * a ^ 3)`. -/
noncomputable def generalDepressedQ (a b c d : ℝ) : ℝ :=
  (27 * a ^ 2 * d + 2 * b ^ 3 - 9 * a * b * c) / (27 * a ^ 3)

/-- Definitional expansion of `generalDepressedQ`. -/
theorem generalDepressedQ_def (a b c d : ℝ) :
    generalDepressedQ a b c d = (27 * a ^ 2 * d + 2 * b ^ 3 - 9 * a * b * c) / (27 * a ^ 3) := rfl

/-- General cubic radicand `Δ = (p / 3) ^ 3 + (q / 2) ^ 2`. -/
noncomputable def generalDelta (a b c d : ℝ) : ℝ :=
  (generalDepressedP a b c / 3) ^ 3 + (generalDepressedQ a b c d / 2) ^ 2

/-- Definitional expansion of `generalDelta`. -/
theorem generalDelta_def (a b c d : ℝ) :
    generalDelta a b c d =
      (generalDepressedP a b c / 3) ^ 3 + (generalDepressedQ a b c d / 2) ^ 2 := rfl

/-- Identification of `generalDelta` with `depressedDelta` of the reduced parameters. -/
@[simp, grind =] theorem generalDelta_eq_depressedDelta (a b c d : ℝ) :
    generalDelta a b c d =
      depressedDelta (generalDepressedP a b c) (generalDepressedQ a b c d) := by
  rw [generalDelta_def, depressedDelta_def]

/-- Explicit expanded formula for `generalDelta` in terms of `a, b, c, d`. -/
theorem generalDelta_eq_expanded (a b c d : ℝ) :
    generalDelta a b c d =
      (3 * a * c - b ^ 2) ^ 3 / (9 * a ^ 2) ^ 3 +
        (27 * a ^ 2 * d + 2 * b ^ 3 - 9 * a * b * c) ^ 2 / (54 * a ^ 3) ^ 2 := by
  rw [generalDelta_def, generalDepressedP_def, generalDepressedQ_def]
  ring

/-- Smaller critical point `x₋ = (-b - √(b ^ 2 - 3 * a * c)) / (3 * a)`. -/
noncomputable def generalCritNeg (a b c : ℝ) : ℝ :=
  (-b - √(b ^ 2 - 3 * a * c)) / (3 * a)

/-- Definitional expansion of `generalCritNeg`. -/
theorem generalCritNeg_def (a b c : ℝ) :
    generalCritNeg a b c = (-b - √(b ^ 2 - 3 * a * c)) / (3 * a) := rfl

/-- Larger critical point `x₊ = (-b + √(b ^ 2 - 3 * a * c)) / (3 * a)`. -/
noncomputable def generalCritPos (a b c : ℝ) : ℝ :=
  (-b + √(b ^ 2 - 3 * a * c)) / (3 * a)

/-- Definitional expansion of `generalCritPos`. -/
theorem generalCritPos_def (a b c : ℝ) :
    generalCritPos a b c = (-b + √(b ^ 2 - 3 * a * c)) / (3 * a) := rfl

/-- Trigonometric root `y_k = x₀ + 2 * (-p / 3)^(1/2) * cos ((θ + 2 * k * π) / 3)`
for `k : ℕ`. -/
noncomputable def generalTrigRoot (a b c d : ℝ) (k : ℕ) : ℝ :=
  generalInflection a b +
    depressedTrigRoot (generalDepressedP a b c) (generalDepressedQ a b c d) k

/-- Definitional expansion of `generalTrigRoot`. -/
theorem generalTrigRoot_def (a b c d : ℝ) (k : ℕ) :
    generalTrigRoot a b c d k =
      generalInflection a b +
        depressedTrigRoot (generalDepressedP a b c) (generalDepressedQ a b c d) k := rfl

/-- Explicit cosine formula for `generalTrigRoot`. -/
theorem generalTrigRoot_eq (a b c d : ℝ) (k : ℕ) :
    generalTrigRoot a b c d k =
      generalInflection a b +
        2 * (-generalDepressedP a b c / 3) ^ ((1 : ℝ) / 2) *
          Real.cos
            ((depressedTrigAngle (generalDepressedP a b c) (generalDepressedQ a b c d) +
              2 * k * Real.pi) / 3) := by
  rw [generalTrigRoot_def, depressedTrigRoot_def]

@[simp, grind =] theorem generalTrigRoot_sub_inflection (a b c d : ℝ) (k : ℕ) :
    generalTrigRoot a b c d k - generalInflection a b =
      depressedTrigRoot (generalDepressedP a b c) (generalDepressedQ a b c d) k := by
  rw [generalTrigRoot_def]
  ring

/-! ### Sign equivalences for `p` (`b^2` vs `3*a*c`) and critical-point shifts -/

/-- For `a > 0`, `b ^ 2 > 3 * a * c ↔ p < 0`. -/
theorem generalDepressedP_neg_iff {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    3 * a * c < b ^ 2 ↔ generalDepressedP a b c < 0 := by
  rw [generalDepressedP_def, div_neg_iff]
  have hden : 0 < 3 * a ^ 2 := by positivity
  constructor
  · intro h
    exact Or.inr ⟨by linarith, hden⟩
  · rintro (⟨_, hneg⟩ | ⟨hnum, _⟩)
    · linarith
    · linarith

/-- For `a ≠ 0`, `b ^ 2 = 3 * a * c ↔ p = 0`. -/
theorem generalDepressedP_eq_zero_iff {a : ℝ} (ha : a ≠ 0) (b c : ℝ) :
    b ^ 2 = 3 * a * c ↔ generalDepressedP a b c = 0 := by
  rw [generalDepressedP_def, div_eq_zero_iff]
  have hden : 3 * a ^ 2 ≠ 0 := by positivity
  constructor
  · intro h
    exact Or.inl (by linarith)
  · rintro (hnum | hden0)
    · linarith
    · exact absurd hden0 hden

/-- For `a > 0`, `b ^ 2 < 3 * a * c ↔ p > 0`. -/
theorem generalDepressedP_pos_iff {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    b ^ 2 < 3 * a * c ↔ 0 < generalDepressedP a b c := by
  rw [generalDepressedP_def, div_pos_iff]
  have hden : 0 < 3 * a ^ 2 := by positivity
  constructor
  · intro h
    exact Or.inl ⟨by linarith, hden⟩
  · rintro (⟨hnum, _⟩ | ⟨_, hneg⟩)
    · linarith
    · linarith

/-- When `a > 0` and `b ^ 2 ≥ 3 * a * c`, `√(-p / 3) = √(b ^ 2 - 3 * a * c) / (3 * a)`. -/
theorem sqrt_neg_generalDepressedP_div_three {a : ℝ} (ha : 0 < a) {b c : ℝ}
    (hb : 3 * a * c ≤ b ^ 2) :
    √(-generalDepressedP a b c / 3) = √(b ^ 2 - 3 * a * c) / (3 * a) := by
  have hsq : (√(b ^ 2 - 3 * a * c) / (3 * a)) ^ 2 = -generalDepressedP a b c / 3 := by
    rw [div_pow, Real.sq_sqrt (by linarith), generalDepressedP_def]
    field_simp [ha.ne']
    ring
  rw [← hsq, Real.sqrt_sq]
  positivity

/-- For `a > 0` and `b ^ 2 ≥ 3 * a * c`, `x₀ - √(-p / 3) = x₋`. -/
theorem inflection_sub_sqrt_eq_generalCritNeg {a : ℝ} (ha : 0 < a) {b c : ℝ}
    (hb : 3 * a * c ≤ b ^ 2) :
    generalInflection a b - √(-generalDepressedP a b c / 3) = generalCritNeg a b c := by
  rw [sqrt_neg_generalDepressedP_div_three ha hb, generalInflection_def, generalCritNeg_def]
  ring

/-- For `a > 0` and `b ^ 2 ≥ 3 * a * c`, `x₀ + √(-p / 3) = x₊`. -/
theorem inflection_add_sqrt_eq_generalCritPos {a : ℝ} (ha : 0 < a) {b c : ℝ}
    (hb : 3 * a * c ≤ b ^ 2) :
    generalInflection a b + √(-generalDepressedP a b c / 3) = generalCritPos a b c := by
  rw [sqrt_neg_generalDepressedP_div_three ha hb, generalInflection_def, generalCritPos_def]
  ring

/-! ### Translation bridge -/

/-- Function-level evaluation identity `f(z + x₀) = a * g(z)`. -/
theorem generalCubic_eval_add_inflection {a : ℝ} (ha : a ≠ 0) (b c d z : ℝ) :
    a * (z + generalInflection a b) ^ 3 + b * (z + generalInflection a b) ^ 2 +
        c * (z + generalInflection a b) + d =
      a * Real.depressedCubic (generalDepressedP a b c) (generalDepressedQ a b c d) z := by
  rw [generalInflection_def, Real.depressedCubic_def, generalDepressedP_def, generalDepressedQ_def]
  field_simp [ha]
  ring

/-- Function-level shifted identity `f(x) = a * g(x - x₀)`. -/
theorem generalCubic_eval_eq_depressedCubic {a : ℝ} (ha : a ≠ 0) (b c d x : ℝ) :
    a * x ^ 3 + b * x ^ 2 + c * x + d =
      a * Real.depressedCubic (generalDepressedP a b c) (generalDepressedQ a b c d)
        (x - generalInflection a b) := by
  have h := generalCubic_eval_add_inflection ha b c d (x - generalInflection a b)
  simpa [sub_add_cancel] using h

/-- Polynomial shift identity
`(cubicPoly a b c d).comp (X + C x₀) = C a * cubicPoly 1 0 p q`. -/
theorem cubicPoly_comp_X_add_inflection {a : ℝ} (ha : a ≠ 0) (b c d : ℝ) :
    (cubicPoly a b c d).comp (X + C (generalInflection a b)) =
      C a * cubicPoly (1 : ℝ) 0 (generalDepressedP a b c) (generalDepressedQ a b c d) := by
  apply Polynomial.funext
  intro z
  rw [eval_comp, eval_add, eval_X, eval_C, eval_cubicPoly, evalCubic_apply, eval_mul, eval_C,
    eval_cubicPoly_one_zero]
  exact generalCubic_eval_add_inflection ha b c d z

/-- Inverse polynomial shift identity
`C a * (cubicPoly 1 0 p q).comp (X - C x₀) = cubicPoly a b c d`. -/
theorem C_mul_cubicPoly_one_zero_comp_X_sub_inflection {a : ℝ} (ha : a ≠ 0) (b c d : ℝ) :
    C a * (cubicPoly (1 : ℝ) 0 (generalDepressedP a b c)
        (generalDepressedQ a b c d)).comp (X - C (generalInflection a b)) =
      cubicPoly a b c d := by
  have h := congrArg (fun P : ℝ[X] ↦ P.comp (X - C (generalInflection a b)))
    (cubicPoly_comp_X_add_inflection ha b c d)
  rw [comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X, mul_comp, C_comp] at h
  exact h.symm

/-- Complexified polynomial shift identity under `x = z + x₀`. -/
theorem cubicPoly_map_comp_X_add_inflection {a : ℝ} (ha : a ≠ 0) (b c d : ℝ) :
    ((cubicPoly a b c d).map Complex.ofRealHom).comp
        (X + C ((generalInflection a b : ℝ) : ℂ)) =
      C (a : ℂ) *
        ((cubicPoly (1 : ℝ) 0 (generalDepressedP a b c) (generalDepressedQ a b c d)).map
          (algebraMap ℝ ℂ)) := by
  have h := congrArg (Polynomial.map Complex.ofRealHom)
    (cubicPoly_comp_X_add_inflection ha b c d)
  rw [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_C] at h
  exact h

private lemma comp_X_add_C_comp_X_sub_C {F : Type*} [CommRing F] (P : F[X]) (t : F) :
    (P.comp (X + C t)).comp (X - C t) = P := by
  rw [comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X]

private lemma rootMultiplicity_comp_X_add_C {F : Type*} [Field F] {P : F[X]} (hP : P ≠ 0)
    (t z : F) :
    (P.comp (X + C t)).rootMultiplicity z = P.rootMultiplicity (t + z) := by
  have hPc : P.comp (X + C t) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun Q : F[X] ↦ Q.comp (X - C t)) h0
    rw [comp_X_add_C_comp_X_sub_C, zero_comp] at h1
    exact hP h1
  apply le_antisymm
  · rw [le_rootMultiplicity_iff hP]
    have hdvd : (X - C z) ^ (P.comp (X + C t)).rootMultiplicity z ∣ P.comp (X + C t) :=
      pow_rootMultiplicity_dvd _ _
    rcases hdvd with ⟨Q, hQ⟩
    refine ⟨Q.comp (X - C t), ?_⟩
    have hQ' := congrArg (fun R : F[X] ↦ R.comp (X - C t)) hQ
    rw [comp_X_add_C_comp_X_sub_C, mul_comp, pow_comp, sub_comp, X_comp, C_comp] at hQ'
    have hlin : X - C t - C z = X - C (t + z) := by rw [C_add]; ring
    rwa [hlin] at hQ'
  · rw [le_rootMultiplicity_iff hPc]
    have hdvd : (X - C (t + z)) ^ P.rootMultiplicity (t + z) ∣ P :=
      pow_rootMultiplicity_dvd _ _
    rcases hdvd with ⟨Q, hQ⟩
    refine ⟨Q.comp (X + C t), ?_⟩
    have hQ' := congrArg (fun R : F[X] ↦ R.comp (X + C t)) hQ
    rw [mul_comp, pow_comp, sub_comp, X_comp, C_comp] at hQ'
    have hlin : X + C t - C (t + z) = X - C z := by rw [C_add]; ring
    rwa [hlin] at hQ'

private lemma roots_comp_X_add_C {F : Type*} [Field F] {P : F[X]} (hP : P ≠ 0) (t : F) :
    P.roots = (P.comp (X + C t)).roots.map (fun z ↦ t + z) := by
  classical
  ext w
  rw [count_roots, Multiset.count_map]
  have hfilter : (P.comp (X + C t)).roots.filter (fun z ↦ w = t + z) =
      (P.comp (X + C t)).roots.filter (fun z ↦ w - t = z) := by
    refine Multiset.filter_congr fun z _ ↦ ?_
    exact ⟨fun h ↦ by rw [h]; ring, fun h ↦ by rw [← h]; ring⟩
  rw [hfilter, ← Multiset.count_eq_card_filter_eq, count_roots,
    rootMultiplicity_comp_X_add_C hP t (w - t), add_sub_cancel]

/-- Root equivalence between `cubicPoly a b c d` and `cubicPoly 1 0 p q`. -/
theorem cubicPoly_isRoot_iff_depressed {a : ℝ} (ha : a ≠ 0) (b c d x : ℝ) :
    (cubicPoly a b c d).IsRoot x ↔
      (cubicPoly (1 : ℝ) 0 (generalDepressedP a b c) (generalDepressedQ a b c d)).IsRoot
        (x - generalInflection a b) := by
  rw [IsRoot, IsRoot, eval_cubicPoly, evalCubic_apply, eval_cubicPoly_one_zero,
    generalCubic_eval_eq_depressedCubic ha]
  simp [ha]

/-- Equivalence of zeros `f(x) = 0 ↔ g(x - x₀) = 0`. -/
theorem generalCubic_eq_zero_iff_depressed {a : ℝ} (ha : a ≠ 0) (b c d x : ℝ) :
    a * x ^ 3 + b * x ^ 2 + c * x + d = 0 ↔
      Real.depressedCubic (generalDepressedP a b c) (generalDepressedQ a b c d)
        (x - generalInflection a b) = 0 := by
  rw [generalCubic_eval_eq_depressedCubic ha]
  simp [ha]

/-- Shifted equivalence of zeros `f(x₀ + z) = 0 ↔ g(z) = 0`. -/
theorem generalCubic_add_inflection_eq_zero_iff {a : ℝ} (ha : a ≠ 0) (b c d z : ℝ) :
    a * (generalInflection a b + z) ^ 3 + b * (generalInflection a b + z) ^ 2 +
        c * (generalInflection a b + z) + d = 0 ↔
      Real.depressedCubic (generalDepressedP a b c) (generalDepressedQ a b c d) z = 0 := by
  have h := generalCubic_eq_zero_iff_depressed ha b c d (generalInflection a b + z)
  simpa [add_sub_cancel_left] using h

/-- Image characterization of the real root set under translation by `x₀`. -/
theorem generalCubic_rootSet_eq_image {a : ℝ} (ha : a ≠ 0) (b c d : ℝ) :
    {x : ℝ | a * x ^ 3 + b * x ^ 2 + c * x + d = 0} =
      (fun z ↦ generalInflection a b + z) ''
        {z : ℝ | Real.depressedCubic
          (generalDepressedP a b c) (generalDepressedQ a b c d) z = 0} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · intro hx
    refine ⟨x - generalInflection a b, (generalCubic_eq_zero_iff_depressed ha b c d x).mp hx, ?_⟩
    ring
  · rintro ⟨z, hz, rfl⟩
    exact (generalCubic_add_inflection_eq_zero_iff ha b c d z).mpr hz

/-- Multiplicity preservation under `x = x₀ + z`. -/
theorem cubicPoly_rootMultiplicity_eq_depressed {a : ℝ} (ha : a ≠ 0) (b c d z : ℝ) :
    (cubicPoly a b c d).rootMultiplicity (generalInflection a b + z) =
      (cubicPoly (1 : ℝ) 0 (generalDepressedP a b c)
          (generalDepressedQ a b c d)).rootMultiplicity z := by
  have hf0 : cubicPoly a b c d ≠ 0 := cubicPoly_ne_zero ha b c d
  rw [← rootMultiplicity_comp_X_add_C hf0 (generalInflection a b) z,
    cubicPoly_comp_X_add_inflection ha b c d,
    rootMultiplicity_C_mul ha]

/-- Multiplicity preservation in shifted form `x ↦ x - x₀`. -/
theorem cubicPoly_rootMultiplicity_sub_eq {a : ℝ} (ha : a ≠ 0) (b c d x : ℝ) :
    (cubicPoly a b c d).rootMultiplicity x =
      (cubicPoly (1 : ℝ) 0 (generalDepressedP a b c)
          (generalDepressedQ a b c d)).rootMultiplicity (x - generalInflection a b) := by
  have h := cubicPoly_rootMultiplicity_eq_depressed ha b c d (x - generalInflection a b)
  simpa [add_sub_cancel] using h

/-- Real root multiset preservation under `z ↦ x₀ + z`. -/
theorem cubicPoly_roots_eq_map_depressed {a : ℝ} (ha : a ≠ 0) (b c d : ℝ) :
    (cubicPoly a b c d).roots =
      (cubicPoly (1 : ℝ) 0 (generalDepressedP a b c) (generalDepressedQ a b c d)).roots.map
        (fun z ↦ generalInflection a b + z) := by
  have hf0 : cubicPoly a b c d ≠ 0 := cubicPoly_ne_zero ha b c d
  rw [roots_comp_X_add_C hf0 (generalInflection a b),
    cubicPoly_comp_X_add_inflection ha b c d, roots_C_mul _ ha]

/-- Complex multiplicity preservation under `z ↦ (x₀ : ℂ) + z`. -/
theorem cubicPoly_map_rootMultiplicity_eq_depressed {a : ℝ} (ha : a ≠ 0) (b c d : ℝ)
    (z : ℂ) :
    ((cubicPoly a b c d).map Complex.ofRealHom).rootMultiplicity
        ((generalInflection a b : ℂ) + z) =
      ((cubicPoly (1 : ℝ) 0 (generalDepressedP a b c) (generalDepressedQ a b c d)).map
          (algebraMap ℝ ℂ)).rootMultiplicity z := by
  have hfc0 : (cubicPoly a b c d).map Complex.ofRealHom ≠ 0 :=
    (Polynomial.map_ne_zero_iff Complex.ofRealHom.injective).mpr (cubicPoly_ne_zero ha b c d)
  rw [← rootMultiplicity_comp_X_add_C hfc0 (generalInflection a b : ℂ) z,
    cubicPoly_map_comp_X_add_inflection ha b c d,
    rootMultiplicity_C_mul (Complex.ofReal_ne_zero.mpr ha)]

/-- Complex root multiset preservation under `z ↦ (x₀ : ℂ) + z`. -/
theorem cubicPoly_map_roots_eq_map_depressed {a : ℝ} (ha : a ≠ 0) (b c d : ℝ) :
    ((cubicPoly a b c d).map Complex.ofRealHom).roots =
      ((cubicPoly (1 : ℝ) 0 (generalDepressedP a b c) (generalDepressedQ a b c d)).map
          (algebraMap ℝ ℂ)).roots.map (fun z ↦ (generalInflection a b : ℂ) + z) := by
  have hfc0 : (cubicPoly a b c d).map Complex.ofRealHom ≠ 0 :=
    (Polynomial.map_ne_zero_iff Complex.ofRealHom.injective).mpr (cubicPoly_ne_zero ha b c d)
  rw [roots_comp_X_add_C hfc0 (generalInflection a b : ℂ),
    cubicPoly_map_comp_X_add_inflection ha b c d,
    roots_C_mul _ (Complex.ofReal_ne_zero.mpr ha)]

/-- Derivative polynomial shift identity
`(cubicPoly a b c d).derivative.comp (X + C x₀) = C a * (cubicPoly 1 0 p q).derivative`. -/
theorem cubicPoly_derivative_comp_X_add_inflection {a : ℝ} (ha : a ≠ 0) (b c d : ℝ) :
    (cubicPoly a b c d).derivative.comp (X + C (generalInflection a b)) =
      C a * (cubicPoly (1 : ℝ) 0
        (generalDepressedP a b c) (generalDepressedQ a b c d)).derivative := by
  have h := congrArg Polynomial.derivative (cubicPoly_comp_X_add_inflection ha b c d)
  rw [derivative_comp, derivative_add, derivative_X, derivative_C, add_zero, one_mul,
    derivative_C_mul] at h
  exact h

private lemma cubicPoly_derivative_ne_zero {a : ℝ} (ha : a ≠ 0) (b c d : ℝ) :
    (cubicPoly a b c d).derivative ≠ 0 := by
  rw [derivative_cubicPoly, quadPoly_def]
  intro h0
  have hcoeff := congrArg (fun P : ℝ[X] ↦ P.coeff 2) h0
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, coeff_zero] at hcoeff
  norm_num at hcoeff
  exact ha hcoeff

/-- Derivative root-multiplicity preservation under `z ↦ x₀ + z`. -/
theorem cubicPoly_derivative_rootMultiplicity_eq_depressed {a : ℝ} (ha : a ≠ 0)
    (b c d z : ℝ) :
    (cubicPoly a b c d).derivative.rootMultiplicity (generalInflection a b + z) =
      (cubicPoly (1 : ℝ) 0 (generalDepressedP a b c)
          (generalDepressedQ a b c d)).derivative.rootMultiplicity z := by
  rw [← rootMultiplicity_comp_X_add_C (cubicPoly_derivative_ne_zero ha b c d)
      (generalInflection a b) z,
    cubicPoly_derivative_comp_X_add_inflection ha b c d,
    rootMultiplicity_C_mul ha]

/-- Derivative root multiset preservation under `z ↦ x₀ + z`. -/
theorem cubicPoly_derivative_roots_eq_map_depressed {a : ℝ} (ha : a ≠ 0) (b c d : ℝ) :
    (cubicPoly a b c d).derivative.roots =
      (cubicPoly (1 : ℝ) 0 (generalDepressedP a b c)
          (generalDepressedQ a b c d)).derivative.roots.map
        (fun z ↦ generalInflection a b + z) := by
  rw [roots_comp_X_add_C (cubicPoly_derivative_ne_zero ha b c d) (generalInflection a b),
    cubicPoly_derivative_comp_X_add_inflection ha b c d, roots_C_mul _ ha]

/-! ### Derivatives, convexity/concavity, and unique inflection point -/

/-- Exact first derivative `HasDerivAt` of `x ↦ a * x ^ 3 + b * x ^ 2 + c * x + d`. -/
theorem hasDerivAt_generalCubic (a b c d x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a * t ^ 3 + b * t ^ 2 + c * t + d)
      (3 * a * x ^ 2 + 2 * b * x + c) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ a * t ^ 3 + b * t ^ 2 + c * t + d)
      (a * ((3 : ℕ) * x ^ (3 - 1)) + b * ((2 : ℕ) * x ^ (2 - 1)) + c * 1 + 0) x :=
    ((((hasDerivAt_pow 3 x).const_mul a).add ((hasDerivAt_pow 2 x).const_mul b)).add
      ((hasDerivAt_id x).const_mul c)).add (hasDerivAt_const x d)
  refine hd.congr_deriv ?_
  ring

/-- First derivative formula `f'(x) = 3 * a * x ^ 2 + 2 * b * x + c`. -/
theorem deriv_generalCubic (a b c d x : ℝ) :
    deriv (fun t : ℝ ↦ a * t ^ 3 + b * t ^ 2 + c * t + d) x =
      3 * a * x ^ 2 + 2 * b * x + c :=
  (hasDerivAt_generalCubic a b c d x).deriv

/-- Derivative relation `f'(x) = a * g'(x - x₀)` for `a ≠ 0`. -/
theorem deriv_generalCubic_eq_mul_depressed {a : ℝ} (ha : a ≠ 0) (b c d x : ℝ) :
    deriv (fun t : ℝ ↦ a * t ^ 3 + b * t ^ 2 + c * t + d) x =
      a * deriv (Real.depressedCubic (generalDepressedP a b c) (generalDepressedQ a b c d))
        (x - generalInflection a b) := by
  rw [deriv_generalCubic, deriv_depressedCubic, generalInflection_def, generalDepressedP_def]
  field_simp [ha]
  ring

/-- Exact second derivative `HasDerivAt` of `x ↦ a * x ^ 3 + b * x ^ 2 + c * x + d`. -/
theorem hasDerivAt_deriv_generalCubic (a b c d x : ℝ) :
    HasDerivAt (deriv (fun t : ℝ ↦ a * t ^ 3 + b * t ^ 2 + c * t + d)) (6 * a * x + 2 * b) x := by
  have hfun : deriv (fun t : ℝ ↦ a * t ^ 3 + b * t ^ 2 + c * t + d) =
      fun t : ℝ ↦ 3 * a * t ^ 2 + 2 * b * t + c := by
    funext t
    exact deriv_generalCubic a b c d t
  rw [hfun]
  have hd : HasDerivAt (fun t : ℝ ↦ 3 * a * t ^ 2 + 2 * b * t + c)
      (3 * a * ((2 : ℕ) * x ^ (2 - 1)) + 2 * b * 1 + 0) x :=
    (((hasDerivAt_pow 2 x).const_mul (3 * a)).add ((hasDerivAt_id x).const_mul (2 * b))).add
      (hasDerivAt_const x c)
  refine hd.congr_deriv ?_
  ring

/-- Second derivative formula `f''(x) = 6 * a * x + 2 * b`. -/
theorem deriv_deriv_generalCubic (a b c d x : ℝ) :
    deriv (deriv (fun t : ℝ ↦ a * t ^ 3 + b * t ^ 2 + c * t + d)) x = 6 * a * x + 2 * b :=
  (hasDerivAt_deriv_generalCubic a b c d x).deriv

/-- For `a ≠ 0`, `f''(x) = 0 ↔ x = x₀`. -/
theorem deriv_deriv_generalCubic_eq_zero_iff {a : ℝ} (ha : a ≠ 0) (b c d x : ℝ) :
    deriv (deriv (fun t : ℝ ↦ a * t ^ 3 + b * t ^ 2 + c * t + d)) x = 0 ↔
      x = generalInflection a b := by
  rw [deriv_deriv_generalCubic, generalInflection_def]
  constructor <;> intro h
  · field_simp [ha]
    linarith
  · rw [h]
    field_simp [ha]
    ring

private lemma strictConcaveOn_shift_mul {s t : Set ℝ} {g f : ℝ → ℝ} (a x₀ : ℝ)
    (ha : 0 < a) (hs : Convex ℝ s) (hmap : ∀ x ∈ s, x - x₀ ∈ t)
    (hf : ∀ x, f x = a * g (x - x₀)) (hg : StrictConcaveOn ℝ t g) :
    StrictConcaveOn ℝ s f := by
  refine ⟨hs, ?_⟩
  intro x hx y hy hxy u v hu hv huv
  have hxy' : x - x₀ ≠ y - x₀ := fun h ↦ hxy (by linarith)
  have hlt := hg.2 (hmap x hx) (hmap y hy) hxy' hu hv huv
  have hmul := mul_lt_mul_of_pos_left hlt ha
  have hcomb : u • (x - x₀) + v • (y - x₀) = (u • x + v • y) - x₀ := by
    simp only [smul_eq_mul]
    calc
      u * (x - x₀) + v * (y - x₀) = u * x + v * y - (u + v) * x₀ := by ring
      _ = u * x + v * y - 1 * x₀ := by rw [huv]
      _ = u * x + v * y - x₀ := by ring
  rw [hf x, hf y, hf (u • x + v • y), ← hcomb]
  simp only [smul_eq_mul] at hmul ⊢
  linarith

private lemma strictConvexOn_shift_mul {s t : Set ℝ} {g f : ℝ → ℝ} (a x₀ : ℝ)
    (ha : 0 < a) (hs : Convex ℝ s) (hmap : ∀ x ∈ s, x - x₀ ∈ t)
    (hf : ∀ x, f x = a * g (x - x₀)) (hg : StrictConvexOn ℝ t g) :
    StrictConvexOn ℝ s f := by
  refine ⟨hs, ?_⟩
  intro x hx y hy hxy u v hu hv huv
  have hxy' : x - x₀ ≠ y - x₀ := fun h ↦ hxy (by linarith)
  have hlt := hg.2 (hmap x hx) (hmap y hy) hxy' hu hv huv
  have hmul := mul_lt_mul_of_pos_left hlt ha
  have hcomb : u • (x - x₀) + v • (y - x₀) = (u • x + v • y) - x₀ := by
    simp only [smul_eq_mul]
    calc
      u * (x - x₀) + v * (y - x₀) = u * x + v * y - (u + v) * x₀ := by ring
      _ = u * x + v * y - 1 * x₀ := by rw [huv]
      _ = u * x + v * y - x₀ := by ring
  rw [hf x, hf y, hf (u • x + v • y), ← hcomb]
  simp only [smul_eq_mul] at hmul ⊢
  linarith

/-- For `a > 0`, `f(x) = a * x^3 + b * x^2 + c * x + d` is strictly concave on `(-∞, x₀]`. -/
theorem strictConcaveOn_generalCubic_Iic {a : ℝ} (ha : 0 < a) (b c d : ℝ) :
    StrictConcaveOn ℝ (Set.Iic (generalInflection a b))
      (fun x ↦ a * x ^ 3 + b * x ^ 2 + c * x + d) := by
  refine strictConcaveOn_shift_mul a (generalInflection a b) ha (convex_Iic _) (fun x hx ↦ ?_)
    (generalCubic_eval_eq_depressedCubic ha.ne' b c d)
    (strictConcaveOn_depressedCubic_Iic (generalDepressedP a b c) (generalDepressedQ a b c d))
  exact sub_nonpos.mpr (Set.mem_Iic.mp hx)

/-- For `a > 0`, `f(x) = a * x^3 + b * x^2 + c * x + d` is strictly convex on `[x₀, +∞)`. -/
theorem strictConvexOn_generalCubic_Ici {a : ℝ} (ha : 0 < a) (b c d : ℝ) :
    StrictConvexOn ℝ (Set.Ici (generalInflection a b))
      (fun x ↦ a * x ^ 3 + b * x ^ 2 + c * x + d) := by
  refine strictConvexOn_shift_mul a (generalInflection a b) ha (convex_Ici _) (fun x hx ↦ ?_)
    (generalCubic_eval_eq_depressedCubic ha.ne' b c d)
    (strictConvexOn_depressedCubic_Ici (generalDepressedP a b c) (generalDepressedQ a b c d))
  exact sub_nonneg.mpr (Set.mem_Ici.mp hx)

/-- `x₀ = -b / (3 * a)` is the unique inflection point of `f`. -/
theorem generalCubic_inflection_unique {a : ℝ} (ha : 0 < a) (b c d t : ℝ) :
    (StrictConcaveOn ℝ (Set.Iic t) (fun x ↦ a * x ^ 3 + b * x ^ 2 + c * x + d) ∧
        StrictConvexOn ℝ (Set.Ici t) (fun x ↦ a * x ^ 3 + b * x ^ 2 + c * x + d)) ↔
      t = generalInflection a b := by
  set p := generalDepressedP a b c
  set q := generalDepressedQ a b c d
  set x₀ := generalInflection a b
  have hg : ∀ z : ℝ, Real.depressedCubic p q z =
      a⁻¹ * (a * (z + x₀) ^ 3 + b * (z + x₀) ^ 2 + c * (z + x₀) + d) := by
    intro z
    rw [generalCubic_eval_add_inflection ha.ne' b c d z, inv_mul_cancel_left₀ ha.ne']
  constructor
  · rintro ⟨hconc, hconv⟩
    have hconc_g : StrictConcaveOn ℝ (Set.Iic (t - x₀)) (Real.depressedCubic p q) := by
      refine strictConcaveOn_shift_mul a⁻¹ (-x₀) (inv_pos.mpr ha) (convex_Iic _)
        (fun z hz ↦ ?_) (fun z ↦ ?_) hconc
      · exact Set.mem_Iic.mpr (by linarith [Set.mem_Iic.mp hz])
      · simpa [sub_neg_eq_add, add_comm] using hg z
    have hconv_g : StrictConvexOn ℝ (Set.Ici (t - x₀)) (Real.depressedCubic p q) := by
      refine strictConvexOn_shift_mul a⁻¹ (-x₀) (inv_pos.mpr ha) (convex_Ici _)
        (fun z hz ↦ ?_) (fun z ↦ ?_) hconv
      · exact Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp hz])
      · simpa [sub_neg_eq_add, add_comm] using hg z
    have ht0 : t - x₀ = 0 := (depressedCubic_inflection_unique p q (t - x₀)).mp ⟨hconc_g, hconv_g⟩
    linarith
  · rintro rfl
    exact ⟨strictConcaveOn_generalCubic_Iic ha b c d, strictConvexOn_generalCubic_Ici ha b c d⟩

/-! ### Case 1 critical points and piecewise monotonicity -/

private lemma strictMonoOn_shift_mul {s t : Set ℝ} {g f : ℝ → ℝ} {a x₀ : ℝ}
    (ha : 0 < a) (hmap : ∀ x ∈ s, x - x₀ ∈ t) (hf : ∀ x, f x = a * g (x - x₀))
    (hg : StrictMonoOn g t) :
    StrictMonoOn f s := by
  intro x hx y hy hxy
  rw [hf x, hf y]
  exact mul_lt_mul_of_pos_left (hg (hmap x hx) (hmap y hy) (by linarith)) ha

private lemma strictAntiOn_shift_mul {s t : Set ℝ} {g f : ℝ → ℝ} {a x₀ : ℝ}
    (ha : 0 < a) (hmap : ∀ x ∈ s, x - x₀ ∈ t) (hf : ∀ x, f x = a * g (x - x₀))
    (hg : StrictAntiOn g t) :
    StrictAntiOn f s := by
  intro x hx y hy hxy
  rw [hf x, hf y]
  exact mul_lt_mul_of_pos_left (hg (hmap x hx) (hmap y hy) (by linarith)) ha

/-- Case 1 monotonicity and critical points: when `a > 0` and
`b ^ 2 > 3 * a * c`, `x₋ < x₊` are the two distinct simple roots of `f'`, `f` is strictly
increasing on `(-∞, x₋]`, strictly decreasing on `[x₋, x₊]`, and strictly increasing on
`[x₊, +∞)`. -/
theorem generalCubic_crit_monotonicity {a : ℝ} (ha : 0 < a) {b c : ℝ} (hb : 3 * a * c < b ^ 2)
    (d : ℝ) :
    let f := fun x : ℝ ↦ a * x ^ 3 + b * x ^ 2 + c * x + d
    let xNeg := generalCritNeg a b c
    let xPos := generalCritPos a b c
    xNeg < xPos ∧
      (∀ x : ℝ, deriv f x = 0 ↔ x = xNeg ∨ x = xPos) ∧
      IsSimpleRoot (cubicPoly a b c d).derivative xNeg ∧
      IsSimpleRoot (cubicPoly a b c d).derivative xPos ∧
      StrictMonoOn f (Set.Iic xNeg) ∧
      StrictAntiOn f (Set.Icc xNeg xPos) ∧
      StrictMonoOn f (Set.Ici xPos) := by
  intro f xNeg xPos
  set x₀ := generalInflection a b
  set p := generalDepressedP a b c
  set q := generalDepressedQ a b c d
  have hp : p < 0 := (generalDepressedP_neg_iff ha b c).mp hb
  obtain ⟨hz_lt, hderiv, hmult_neg, hmult_pos, hmono_l, hanti_m, hmono_r⟩ :=
    depressedCubic_neg_p_monotonicity hp q
  have hxNeg_eq : x₀ + (-√(-p / 3)) = xNeg := by
    simpa [sub_eq_add_neg] using inflection_sub_sqrt_eq_generalCritNeg ha hb.le
  have hxPos_eq : x₀ + √(-p / 3) = xPos :=
    inflection_add_sqrt_eq_generalCritPos ha hb.le
  have hx_lt : xNeg < xPos := by linarith
  have hder_iff : ∀ x : ℝ, deriv f x = 0 ↔ x = xNeg ∨ x = xPos := by
    intro x
    rw [show deriv f x = a * deriv (Real.depressedCubic p q) (x - x₀) from
        deriv_generalCubic_eq_mul_depressed ha.ne' b c d x,
      mul_eq_zero, or_iff_right ha.ne', hderiv (x - x₀)]
    constructor <;> rintro (h | h)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hsimple_neg : IsSimpleRoot (cubicPoly a b c d).derivative xNeg := by
    rw [isSimpleRoot_iff, ← hxNeg_eq,
      cubicPoly_derivative_rootMultiplicity_eq_depressed ha.ne' b c d (-√(-p / 3))]
    exact hmult_neg
  have hsimple_pos : IsSimpleRoot (cubicPoly a b c d).derivative xPos := by
    rw [isSimpleRoot_iff, ← hxPos_eq,
      cubicPoly_derivative_rootMultiplicity_eq_depressed ha.ne' b c d (√(-p / 3))]
    exact hmult_pos
  have hf_eq : ∀ x, f x = a * Real.depressedCubic p q (x - x₀) :=
    generalCubic_eval_eq_depressedCubic ha.ne' b c d
  have hm_l : StrictMonoOn f (Set.Iic xNeg) :=
    strictMonoOn_shift_mul ha (fun x hx ↦ Set.mem_Iic.mpr (by linarith [Set.mem_Iic.mp hx]))
      hf_eq hmono_l
  have ha_m : StrictAntiOn f (Set.Icc xNeg xPos) := by
    refine strictAntiOn_shift_mul ha (fun x hx ↦ ?_) hf_eq hanti_m
    rcases Set.mem_Icc.mp hx with ⟨h1, h2⟩
    exact Set.mem_Icc.mpr ⟨by linarith, by linarith⟩
  have hm_r : StrictMonoOn f (Set.Ici xPos) :=
    strictMonoOn_shift_mul ha (fun x hx ↦ Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp hx]))
      hf_eq hmono_r
  exact ⟨hx_lt, hder_iff, hsimple_neg, hsimple_pos, hm_l, ha_m, hm_r⟩

end Papers.arxiv_2302_10731

end
