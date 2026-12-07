module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Kern, Leonard Pleschberger,
   "Parabolic Fractal Geometry of Stable L\'evy Processes with Drift", arXiv:2312.13800,
   https://arxiv.org/abs/2312.13800, DOI: https://doi.org/10.4171/jfg/152. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13800.Basic
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Topology.MetricSpace.Holder

/-!
# Parabolic Hausdorff Dimension Estimates and Hölder Upper Bounds (`arXiv:2312.13800`, Section 7)

This module formalizes Section 7 of Kern–Pleschberger (`arXiv:2312.13800v2`) under standard Lean
axioms: the ambient parabolic Hausdorff dimension caps, constant-function dimension bounds and
equalities, a priori dimension estimates relating `parabolicHausdorffDim` to `dimH`, and the
three-regime parabolic Hausdorff dimension upper bounds for `β`-Hölder continuous functions.

## Main declarations

- `Papers.arxiv_2312_13800.parabolicHausdorffDim_le_div_add_one_of_le_one`,
  `Papers.arxiv_2312_13800.parabolicHausdorffDim_le_add_of_one_le`: sharp ambient parabolic
  Hausdorff dimension caps `d / α + 1` (`0 < α ≤ 1`) and `d + α` (`1 ≤ α`), with `.toReal` forms.
- `Papers.arxiv_2312_13800.lemma_parabolicHausdorffDim_const_le`,
  `Papers.arxiv_2312_13800.cor_parabolicHausdorffDim_const_eq`: upper bound and exact formula for
  the `α`-parabolic Hausdorff dimension of constant-function graphs.
- `Papers.arxiv_2312_13800.parabolicHausdorffDim_graphOn_le_of_le_one`,
  `Papers.arxiv_2312_13800.parabolicHausdorffDim_graphOn_le_of_one_le`,
  `Papers.arxiv_2312_13800.le_parabolicHausdorffDim_graphOn_of_le_one`,
  `Papers.arxiv_2312_13800.le_parabolicHausdorffDim_graphOn_of_one_le`: a priori upper and lower
  estimates for `parabolicHausdorffDim d α (graphOn f T)` in terms of `dimH (graphOn f T)`.
- `Papers.arxiv_2312_13800.parabolicHausdorffDim_graphOn_holder_le_of_le_one`,
  `Papers.arxiv_2312_13800.parabolicHausdorffDim_graphOn_holder_le_of_one_le_inv`,
  `Papers.arxiv_2312_13800.parabolicHausdorffDim_graphOn_holder_le_of_inv_le`: three-regime
  parabolic Hausdorff dimension upper bounds for `HolderOnWith C β f T`, plus `.toReal` forms,
  real-exponent wrappers, and `α = 2` specializations.

## Source correspondence

- `\label{thm:Nullfuntion}` (`main.tex:893-898`):
  `Papers.arxiv_2312_13800.lemma_parabolicHausdorffDim_const_le`,
  `Papers.arxiv_2312_13800.lemma_parabolicHausdorffDim_const_le_toReal`.
- `\label{cor:constant_function}` (`main.tex:979-984`):
  `Papers.arxiv_2312_13800.cor_parabolicHausdorffDim_const_eq_of_le_one`,
  `Papers.arxiv_2312_13800.cor_parabolicHausdorffDim_const_eq`,
  `Papers.arxiv_2312_13800.cor_parabolicHausdorffDim_const_eq_toReal`.
- `\label{thm:estimates_ph_alpha}` (`main.tex:1005-1026`):
  `Papers.arxiv_2312_13800.parabolicHausdorffDim_graphOn_le_of_le_one`,
  `Papers.arxiv_2312_13800.parabolicHausdorffDim_graphOn_le_of_one_le`,
  `Papers.arxiv_2312_13800.toReal_parabolicHausdorffDim_graphOn_le_of_le_one`,
  `Papers.arxiv_2312_13800.toReal_parabolicHausdorffDim_graphOn_le_of_one_le`,
  `Papers.arxiv_2312_13800.le_parabolicHausdorffDim_graphOn_of_le_one`,
  `Papers.arxiv_2312_13800.le_parabolicHausdorffDim_graphOn_of_one_le`,
  `Papers.arxiv_2312_13800.le_toReal_parabolicHausdorffDim_graphOn_of_le_one`,
  `Papers.arxiv_2312_13800.le_toReal_parabolicHausdorffDim_graphOn_of_one_le`,
  `Papers.arxiv_2312_13800.toReal_parabolicHausdorffDim_graphOn_le_of_mul_le`.
- `\label{thm:ph_Upper_bounds}` (`main.tex:1034-1083`):
  `Papers.arxiv_2312_13800.parabolicHausdorffDim_graphOn_holder_le_of_le_one`,
  `Papers.arxiv_2312_13800.parabolicHausdorffDim_graphOn_holder_le_of_one_le_inv`,
  `Papers.arxiv_2312_13800.parabolicHausdorffDim_graphOn_holder_le_of_inv_le`,
  together with `.toReal` forms, `ℝ`-exponent wrappers, and `α = 2` specializations.

## Formalization Notes

In `\label{thm:estimates_ph_alpha}` and
`\label{thm:ph_Upper_bounds}`, the source paper appends `∧ (d + 1)` with the claim that
parabolic Hausdorff dimension cannot exceed the topological dimension `d + 1` of `ℝ^{1+d}`.
That cap is false whenever `α ≠ 1`: the sharp ambient cap for `α`-parabolic Hausdorff dimension
on `ℝ × EuclideanSpace ℝ (Fin d)` is `(d : ℝ) / α + 1` for `0 < α ≤ 1` and `(d : ℝ) + α` for
`1 ≤ α`, both of which strictly exceed `d + 1` for `α ≠ 1` and `d ≥ 1`. See
`Papers.arxiv_2312_13800.ErrataCounterexamples` for explicit counterexamples refuting the
`(d + 1)` cap in `eq:estimates_1`, `eq:estimates_3`, and all three regimes of
`thm:ph_Upper_bounds`.
-/

public section

namespace Papers.arxiv_2312_13800

open MeasureTheory Metric Set
open scoped ENNReal NNReal

/-! ### Ambient Parabolic Hausdorff Dimension Caps -/

/-- Sharp ambient parabolic Hausdorff dimension cap for `0 < α ≤ 1`:
`parabolicHausdorffDim d α A ≤ ENNReal.ofReal ((d : ℝ) / α + 1)`. -/
theorem parabolicHausdorffDim_le_div_add_one_of_le_one {d : ℕ} {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    parabolicHausdorffDim d α A ≤ ENNReal.ofReal ((d : ℝ) / α + 1) := by
  have h1 := parabolicHausdorffDim_le_dimH_add_of_le_one hα0 hα1 A
  have h2 : dimH A ≤ ENNReal.ofReal (1 + (d : ℝ)) := by
    refine (dimH_le_one_add_spacetime d A).trans_eq ?_
    rw [ENNReal.ofReal_add zero_le_one (Nat.cast_nonneg d), ENNReal.ofReal_one,
      ENNReal.ofReal_natCast, Nat.cast_add, Nat.cast_one]
  have h1α : 0 ≤ (1 / α - 1) * d :=
    mul_nonneg (sub_nonneg.2 ((one_le_div hα0).2 hα1)) (Nat.cast_nonneg d)
  refine h1.trans ((add_le_add_left h2 _).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) h1α]
  congr 1
  ring

/-- Real-valued ambient parabolic Hausdorff dimension cap for `0 < α ≤ 1`. -/
theorem toReal_parabolicHausdorffDim_le_div_add_one_of_le_one {d : ℕ} {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    (parabolicHausdorffDim d α A).toReal ≤ (d : ℝ) / α + 1 := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (parabolicHausdorffDim_le_div_add_one_of_le_one hα0 hα1 A)
  rwa [ENNReal.toReal_ofReal (by positivity)] at h

/-- Sharp ambient parabolic Hausdorff dimension cap for `1 ≤ α`:
`parabolicHausdorffDim d α A ≤ ENNReal.ofReal ((d : ℝ) + α)`. -/
theorem parabolicHausdorffDim_le_add_of_one_le {d : ℕ} {α : ℝ} (hα : 1 ≤ α)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    parabolicHausdorffDim d α A ≤ ENNReal.ofReal ((d : ℝ) + α) := by
  have h1 := parabolicHausdorffDim_le_dimH_add_of_one_le hα A
  have h2 : dimH A ≤ ENNReal.ofReal (1 + (d : ℝ)) := by
    refine (dimH_le_one_add_spacetime d A).trans_eq ?_
    rw [ENNReal.ofReal_add zero_le_one (Nat.cast_nonneg d), ENNReal.ofReal_one,
      ENNReal.ofReal_natCast, Nat.cast_add, Nat.cast_one]
  refine h1.trans ((add_le_add_left h2 _).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (sub_nonneg.2 hα)]
  congr 1
  ring

/-- Real-valued ambient parabolic Hausdorff dimension cap for `1 ≤ α`. -/
theorem toReal_parabolicHausdorffDim_le_add_of_one_le {d : ℕ} {α : ℝ} (hα : 1 ≤ α)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    (parabolicHausdorffDim d α A).toReal ≤ (d : ℝ) + α := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (parabolicHausdorffDim_le_add_of_one_le hα A)
  rwa [ENNReal.toReal_ofReal (by positivity)] at h

/-! ### Constant-Function Parabolic Hausdorff Dimension -/

private lemma graphOn_eq_image {d : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin d)) (T : Set ℝ) :
    graphOn f T = (fun t : ℝ ↦ WithLp.toLp 2 (t, f t)) '' T := by
  ext p
  simp only [mem_graphOn_iff, mem_image]
  constructor
  · rintro ⟨ht, hsnd⟩
    refine ⟨p.fst, ht, ?_⟩
    apply WithLp.ofLp_injective 2
    exact Prod.ext rfl hsnd
  · rintro ⟨t, ht, rfl⟩
    exact ⟨ht, rfl⟩

/-- Upper bound for the `α`-parabolic Hausdorff dimension of the graph of a constant function
over any time set `T : Set ℝ`. -/
theorem lemma_parabolicHausdorffDim_const_le {d : ℕ} {α : ℝ} (hα : 0 < α) (T : Set ℝ)
    (C : EuclideanSpace ℝ (Fin d)) :
    parabolicHausdorffDim d α (graphOn (fun _ ↦ C) T) ≤ ENNReal.ofReal (max α 1) * dimH T := by
  rw [graphOn_eq_image]
  exact parabolicHausdorffDim_image_const_le hα T C

/-- Real-valued upper bound for the `α`-parabolic Hausdorff dimension of a constant-function
graph over `T : Set ℝ`. -/
theorem lemma_parabolicHausdorffDim_const_le_toReal {d : ℕ} {α : ℝ} (hα : 0 < α) (T : Set ℝ)
    (C : EuclideanSpace ℝ (Fin d)) :
    (parabolicHausdorffDim d α (graphOn (fun _ ↦ C) T)).toReal ≤ max α 1 * (dimH T).toReal := by
  have htop : ENNReal.ofReal (max α 1) * dimH T ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Real.dimH_lt_top T).ne
  have h := ENNReal.toReal_mono htop (lemma_parabolicHausdorffDim_const_le hα T C)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_max_of_le_right zero_le_one)] at h

/-- Exact formula for the `α`-parabolic Hausdorff dimension of a constant-function graph in the
regime `0 < α ≤ 1`, valid for every ambient dimension `d : ℕ`. -/
theorem cor_parabolicHausdorffDim_const_eq_of_le_one {d : ℕ} {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (T : Set ℝ) (C : EuclideanSpace ℝ (Fin d)) :
    parabolicHausdorffDim d α (graphOn (fun _ ↦ C) T) = dimH T := by
  rw [graphOn_eq_image]
  exact parabolicHausdorffDim_image_const_of_le_one hα0 hα1 T C

/-- Exact formula for the `α`-parabolic Hausdorff dimension of a constant-function graph over any
time set `T : Set ℝ` for `0 < α` and `d ≥ 1` (`[NeZero d]`). -/
theorem cor_parabolicHausdorffDim_const_eq {d : ℕ} [NeZero d] {α : ℝ} (hα : 0 < α)
    (T : Set ℝ) (C : EuclideanSpace ℝ (Fin d)) :
    parabolicHausdorffDim d α (graphOn (fun _ ↦ C) T) = ENNReal.ofReal (max α 1) * dimH T := by
  rw [graphOn_eq_image]
  exact parabolicHausdorffDim_image_const hα T C

/-- Real-valued exact formula for the `α`-parabolic Hausdorff dimension of a constant-function
graph over any time set `T : Set ℝ` for `0 < α` and `d ≥ 1` (`[NeZero d]`). -/
theorem cor_parabolicHausdorffDim_const_eq_toReal {d : ℕ} [NeZero d] {α : ℝ} (hα : 0 < α)
    (T : Set ℝ) (C : EuclideanSpace ℝ (Fin d)) :
    (parabolicHausdorffDim d α (graphOn (fun _ ↦ C) T)).toReal = max α 1 * (dimH T).toReal := by
  rw [cor_parabolicHausdorffDim_const_eq hα T C, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (le_max_of_le_right zero_le_one)]

/-! ### A Priori Estimates Relating `parabolicHausdorffDim` and `dimH` -/

/-- Extended-real a priori upper bound on `parabolicHausdorffDim d α (graphOn f T)` for
`0 < α ≤ 1` in terms of `parabolicHausdorffDim d 1 (graphOn f T)` and the sharp ambient cap
`(d : ℝ) / α + 1`. -/
theorem parabolicHausdorffDim_graphOn_le_of_le_one {d : ℕ} {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (f : ℝ → EuclideanSpace ℝ (Fin d)) (T : Set ℝ) :
    parabolicHausdorffDim d α (graphOn f T) ≤
      min (parabolicHausdorffDim d 1 (graphOn f T) + ENNReal.ofReal ((1 / α - 1) * d))
        (ENNReal.ofReal ((d : ℝ) / α + 1)) := by
  refine le_min ?_ (parabolicHausdorffDim_le_div_add_one_of_le_one hα0 hα1 _)
  rw [parabolicHausdorffDim_one_eq_dimH]
  exact parabolicHausdorffDim_le_dimH_add_of_le_one hα0 hα1 _

/-- Extended-real a priori upper bound on `parabolicHausdorffDim d α (graphOn f T)` for
`1 ≤ α` in terms of `parabolicHausdorffDim d 1 (graphOn f T)` and the sharp ambient cap
`(d : ℝ) + α`. -/
theorem parabolicHausdorffDim_graphOn_le_of_one_le {d : ℕ} {α : ℝ} (hα : 1 ≤ α)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) (T : Set ℝ) :
    parabolicHausdorffDim d α (graphOn f T) ≤
      min (parabolicHausdorffDim d 1 (graphOn f T) + ENNReal.ofReal (α - 1))
        (ENNReal.ofReal ((d : ℝ) + α)) := by
  refine le_min ?_ (parabolicHausdorffDim_le_add_of_one_le hα _)
  rw [parabolicHausdorffDim_one_eq_dimH]
  exact parabolicHausdorffDim_le_dimH_add_of_one_le hα _

/-- Real-valued a priori upper bound on `(parabolicHausdorffDim d α (graphOn f T)).toReal` for
`0 < α ≤ 1` with sharp ambient cap `(d : ℝ) / α + 1`. -/
theorem toReal_parabolicHausdorffDim_graphOn_le_of_le_one {d : ℕ} {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (f : ℝ → EuclideanSpace ℝ (Fin d)) (T : Set ℝ) :
    (parabolicHausdorffDim d α (graphOn f T)).toReal ≤
      min ((parabolicHausdorffDim d 1 (graphOn f T)).toReal + (1 / α - 1) * d)
        ((d : ℝ) / α + 1) := by
  refine le_min ?_ (toReal_parabolicHausdorffDim_le_div_add_one_of_le_one hα0 hα1 _)
  rw [parabolicHausdorffDim_one_eq_dimH]
  linarith [toReal_parabolicHausdorffDim_add_le_dimH_of_le_one hα0 hα1 (graphOn f T)]

/-- Real-valued a priori upper bound on `(parabolicHausdorffDim d α (graphOn f T)).toReal` for
`1 ≤ α` with sharp ambient cap `(d : ℝ) + α`. -/
theorem toReal_parabolicHausdorffDim_graphOn_le_of_one_le {d : ℕ} {α : ℝ} (hα : 1 ≤ α)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) (T : Set ℝ) :
    (parabolicHausdorffDim d α (graphOn f T)).toReal ≤
      min ((parabolicHausdorffDim d 1 (graphOn f T)).toReal + α - 1) ((d : ℝ) + α) := by
  refine le_min ?_ (toReal_parabolicHausdorffDim_le_add_of_one_le hα _)
  rw [parabolicHausdorffDim_one_eq_dimH]
  linarith [toReal_parabolicHausdorffDim_add_le_dimH_of_one_le hα (graphOn f T)]

/-- Extended-real a priori lower bounds on `parabolicHausdorffDim d α (graphOn f T)` for
`0 < α ≤ 1`. -/
theorem le_parabolicHausdorffDim_graphOn_of_le_one {d : ℕ} {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (f : ℝ → EuclideanSpace ℝ (Fin d)) (T : Set ℝ) :
    parabolicHausdorffDim d 1 (graphOn f T) ≤ parabolicHausdorffDim d α (graphOn f T) ∧
      ENNReal.ofReal (1 / α) * parabolicHausdorffDim d 1 (graphOn f T) ≤
        parabolicHausdorffDim d α (graphOn f T) + ENNReal.ofReal (1 / α - 1) := by
  rw [parabolicHausdorffDim_one_eq_dimH]
  refine ⟨dimH_le_parabolicHausdorffDim d α _, ?_⟩
  have h := mul_le_mul_right (dimH_le_of_le_one hα0 hα1 (graphOn f T)) (ENNReal.ofReal (1 / α))
  have h1 : ENNReal.ofReal (1 / α) * (ENNReal.ofReal α * parabolicHausdorffDim d α (graphOn f T) +
      ENNReal.ofReal (1 - α)) =
      parabolicHausdorffDim d α (graphOn f T) + ENNReal.ofReal (1 / α - 1) := by
    rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (one_div_nonneg.2 hα0.le),
      one_div_mul_cancel hα0.ne', ENNReal.ofReal_one, one_mul,
      ← ENNReal.ofReal_mul (one_div_nonneg.2 hα0.le)]
    congr 2
    field_simp [hα0.ne']
  exact h.trans_eq h1

/-- Extended-real a priori lower bounds on `parabolicHausdorffDim d α (graphOn f T)` for
`1 ≤ α` and `[NeZero d]`. -/
theorem le_parabolicHausdorffDim_graphOn_of_one_le {d : ℕ} [NeZero d] {α : ℝ} (hα : 1 ≤ α)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) (T : Set ℝ) :
    parabolicHausdorffDim d 1 (graphOn f T) ≤ parabolicHausdorffDim d α (graphOn f T) ∧
      ENNReal.ofReal α * parabolicHausdorffDim d 1 (graphOn f T) ≤
        parabolicHausdorffDim d α (graphOn f T) + ENNReal.ofReal ((α - 1) * d) := by
  have hα0 : 0 < α := zero_lt_one.trans_le hα
  rw [parabolicHausdorffDim_one_eq_dimH]
  refine ⟨dimH_le_parabolicHausdorffDim d α _, ?_⟩
  have h := mul_le_mul_right (dimH_le_of_one_le hα (graphOn f T)) (ENNReal.ofReal α)
  have h1 : ENNReal.ofReal α * (ENNReal.ofReal (1 / α) * parabolicHausdorffDim d α (graphOn f T) +
      ENNReal.ofReal ((1 - 1 / α) * d)) =
      parabolicHausdorffDim d α (graphOn f T) + ENNReal.ofReal ((α - 1) * d) := by
    rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hα0.le, mul_one_div_cancel hα0.ne',
      ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul hα0.le]
    congr 2
    field_simp [hα0.ne']
  exact h.trans_eq h1

/-- Real-valued a priori lower bound on `(parabolicHausdorffDim d α (graphOn f T)).toReal` for
`0 < α ≤ 1`. -/
theorem le_toReal_parabolicHausdorffDim_graphOn_of_le_one {d : ℕ} {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (f : ℝ → EuclideanSpace ℝ (Fin d)) (T : Set ℝ) :
    max (parabolicHausdorffDim d 1 (graphOn f T)).toReal
        ((1 / α) * (parabolicHausdorffDim d 1 (graphOn f T)).toReal + 1 - 1 / α) ≤
      (parabolicHausdorffDim d α (graphOn f T)).toReal := by
  rw [parabolicHausdorffDim_one_eq_dimH]
  have h := general_upper_bound_hausdorff_le_one hα0 hα1 (graphOn f T)
  refine max_le (h.1.trans (min_le_left _ _)) ?_
  have h1 : (dimH (graphOn f T)).toReal ≤
      α * (parabolicHausdorffDim d α (graphOn f T)).toReal + (1 - α) :=
    h.1.trans (min_le_right _ _)
  have h2 := mul_le_mul_of_nonneg_left h1 (one_div_nonneg.2 hα0.le)
  have h3 : (1 / α) * (α * (parabolicHausdorffDim d α (graphOn f T)).toReal + (1 - α)) =
      (parabolicHausdorffDim d α (graphOn f T)).toReal + (1 / α - 1) := by
    field_simp [hα0.ne']
  linarith [h2, h3]

/-- Real-valued a priori lower bound on `(parabolicHausdorffDim d α (graphOn f T)).toReal` for
`1 ≤ α` and `[NeZero d]`. -/
theorem le_toReal_parabolicHausdorffDim_graphOn_of_one_le {d : ℕ} [NeZero d] {α : ℝ}
    (hα : 1 ≤ α) (f : ℝ → EuclideanSpace ℝ (Fin d)) (T : Set ℝ) :
    max (parabolicHausdorffDim d 1 (graphOn f T)).toReal
        (α * (parabolicHausdorffDim d 1 (graphOn f T)).toReal + (1 - α) * d) ≤
      (parabolicHausdorffDim d α (graphOn f T)).toReal := by
  have hα0 : 0 < α := zero_lt_one.trans_le hα
  rw [parabolicHausdorffDim_one_eq_dimH]
  have h := general_upper_bound_hausdorff_one_le hα (graphOn f T)
  refine max_le (h.1.trans (min_le_left _ _)) ?_
  have h1 : (dimH (graphOn f T)).toReal ≤
      (1 / α) * (parabolicHausdorffDim d α (graphOn f T)).toReal + (1 - 1 / α) * d :=
    h.1.trans (min_le_right _ _)
  have h2 := mul_le_mul_of_nonneg_left h1 hα0.le
  have h3 : α * ((1 / α) * (parabolicHausdorffDim d α (graphOn f T)).toReal + (1 - 1 / α) * d) =
      (parabolicHausdorffDim d α (graphOn f T)).toReal + (α - 1) * d := by
    field_simp [hα0.ne']
  linarith [h2, h3]

/-- Algebraic reduction combining the `α * φ_α ≤ φ_1` improvement with the a priori upper bound
for `0 < α ≤ 1`. -/
theorem toReal_parabolicHausdorffDim_graphOn_le_of_mul_le {d : ℕ} {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (f : ℝ → EuclideanSpace ℝ (Fin d)) (T : Set ℝ)
    (hmul : α * (parabolicHausdorffDim d α (graphOn f T)).toReal ≤
      (parabolicHausdorffDim d 1 (graphOn f T)).toReal) :
    (parabolicHausdorffDim d α (graphOn f T)).toReal ≤
      min ((1 / α) * (parabolicHausdorffDim d 1 (graphOn f T)).toReal)
        (min ((parabolicHausdorffDim d 1 (graphOn f T)).toReal + (1 / α - 1) * d)
          ((d : ℝ) / α + 1)) := by
  refine le_min ?_ (toReal_parabolicHausdorffDim_graphOn_le_of_le_one hα0 hα1 f T)
  calc (parabolicHausdorffDim d α (graphOn f T)).toReal
      = (1 / α) * (α * (parabolicHausdorffDim d α (graphOn f T)).toReal) := by
        field_simp [hα0.ne']
    _ ≤ (1 / α) * (parabolicHausdorffDim d 1 (graphOn f T)).toReal :=
        mul_le_mul_of_nonneg_left hmul (one_div_nonneg.2 hα0.le)

/-! ### Covering Infrastructure for Hölder Continuous Graphs -/

private lemma exists_pos_ofReal_le_est (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ ε₀ > 0, ENNReal.ofReal ε₀ ≤ ε := by
  by_cases htop : ε = ⊤
  · exact ⟨1, zero_lt_one, htop ▸ le_top⟩
  · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, (ENNReal.ofReal_toReal htop).le⟩

private lemma tsum_ofReal_div_two_pow_add_two_est {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) :
    (∑' k : ℕ, ENNReal.ofReal (ε₀ / (2 : ℝ) ^ (k + 2))) = ENNReal.ofReal (ε₀ / 2) := by
  have hterm : ∀ k : ℕ, ENNReal.ofReal (ε₀ / (2 : ℝ) ^ (k + 2)) =
      ENNReal.ofReal (ε₀ / 4) * ((2 : ℝ≥0∞)⁻¹) ^ k := fun k ↦ by
    rw [pow_add, show (2 : ℝ) ^ 2 = 4 by norm_num, div_eq_mul_inv, mul_inv,
      show ε₀ * (((2 : ℝ) ^ k)⁻¹ * 4⁻¹) = (ε₀ / 4) * ((2 : ℝ)⁻¹) ^ k by
        rw [inv_pow]; ring,
      ENNReal.ofReal_mul (div_nonneg hε₀ zero_le_four), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (div_nonneg hε₀ zero_le_four)]
  congr 1; ring

private lemma hausdorffMeasure_eq_zero_of_toReal_lt_est {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {A : Set X} (htop : dimH A ≠ ⊤) {τ : ℝ}
    (hτ : (dimH A).toReal < τ) : μH[τ] A = 0 := by
  have hτ_pos : 0 < τ := ENNReal.toReal_nonneg.trans_lt hτ
  let τ₀ : ℝ≥0 := Real.toNNReal τ
  have hτ₀ : (τ₀ : ℝ) = τ := Real.coe_toNNReal τ hτ_pos.le
  rw [← hτ₀]
  refine hausdorffMeasure_of_dimH_lt ?_
  rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_lt_ofReal_iff (show (0 : ℝ) < (τ₀ : ℝ) from hτ₀.symm ▸ hτ_pos), hτ₀]
  exact hτ

private lemma le_ofReal_add_of_forall_est {v : ℝ≥0∞} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ γ : ℝ, a < γ → v ≤ ENNReal.ofReal γ) : v ≤ ENNReal.ofReal a :=
  ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦
    (h (a + ε) (by linarith [NNReal.coe_pos.2 hε])).trans_eq
      (by rw [ENNReal.ofReal_add ha ε.coe_nonneg, ENNReal.ofReal_coe_nnreal])

private lemma mem_iUnion_Icc_subinterval_est {a L s x : ℝ} (hL : 0 < L) (hs : 0 < s)
    (hx : x ∈ Icc a (a + L)) :
    ∃ m : Fin ⌈L / s⌉₊, x ∈ Icc (a + (m : ℕ) * s) (a + (m : ℕ) * s + s) := by
  have hN : 0 < ⌈L / s⌉₊ := Nat.ceil_pos.2 (div_pos hL hs)
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · refine ⟨⟨⌈L / s⌉₊ - 1, Nat.sub_lt hN zero_lt_one⟩, ?_⟩
    have hm_lt : ((⌈L / s⌉₊ - 1 : ℕ) : ℝ) < L / s := by
      by_contra! hle
      exact absurd (Nat.ceil_le.2 hle) (by omega)
    have hm1 : ((⌈L / s⌉₊ - 1 : ℕ) : ℝ) + 1 = (⌈L / s⌉₊ : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hN
    exact ⟨by linarith [(lt_div_iff₀ hs).1 hm_lt],
      by linarith [(div_le_iff₀ hs).1 ((Nat.le_ceil (L / s)).trans_eq hm1.symm)]⟩
  · have hm_nonneg : 0 ≤ (x - a) / s := div_nonneg (sub_nonneg.2 hx.1) hs.le
    refine ⟨⟨⌊(x - a) / s⌋₊, (Nat.floor_lt hm_nonneg).2
      ((div_lt_div_of_pos_right (by linarith) hs).trans_le (Nat.le_ceil _))⟩,
      by linarith [(le_div_iff₀ hs).1 (Nat.floor_le hm_nonneg)],
      by linarith [(div_lt_iff₀ hs).1 (Nat.lt_floor_add_one ((x - a) / s))]⟩

private lemma parabolicHausdorffMeasure_graphOn_eq_zero_of_scale_cover {d : ℕ}
    {α τ γ K : ℝ} (hτ : 0 < τ) (hK : 0 < K)
    {T : Set ℝ} (hT : μH[τ] T = 0) (f : ℝ → EuclideanSpace ℝ (Fin d))
    (hscale : ∀ δ > 0, ∃ s₀ ∈ Ioc (0 : ℝ) 1, ∀ I : Set ℝ, (T ∩ I).Nonempty → ∀ s : ℝ,
      s ∈ Ioc 0 s₀ → 2 * Metric.diam I ≤ s → Metric.ediam I ≠ ⊤ →
      ∃ (κ : Type) (_ : Fintype κ) (Q : κ → Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))),
        (graphOn f (T ∩ I) ⊆ ⋃ m, Q m) ∧
        (∀ m, (Q m).Nonempty → IsAlphaParabolicCylinder d α (Q m)) ∧
        (∀ m, Metric.ediam (Q m) ≤ ENNReal.ofReal δ) ∧
        (∑ m : κ, ⨆ _ : (Q m).Nonempty, Metric.ediam (Q m) ^ γ ≤
          ENNReal.ofReal (K * s ^ τ))) :
    parabolicHausdorffMeasure d α γ (graphOn f T) = 0 := by
  classical
  refine parabolicHausdorffMeasure_eq_zero_of_forall_cover fun δ hδ ε hε ↦ ?_
  obtain ⟨ε₀, hε₀, hε₀_le⟩ := exists_pos_ofReal_le_est ε hε
  obtain ⟨s₀, hs₀, hbuild⟩ := hscale δ hδ
  let δ' : ℝ := s₀ / 2
  have hδ'_pos : 0 < δ' := half_pos hs₀.1
  have hμ_lt : μH[τ] T < ENNReal.ofReal (ε₀ / (2 * K * (2 : ℝ) ^ τ)) :=
    hT.symm ▸ ENNReal.ofReal_pos.2 (div_pos hε₀ (by positivity))
  rw [Measure.hausdorffMeasure_apply] at hμ_lt
  have hlt' := hμ_lt.trans_le' (le_iSup₂ (ENNReal.ofReal δ') (ENNReal.ofReal_pos.2 hδ'_pos))
  simp only [iInf_lt_iff] at hlt'
  obtain ⟨I, hIcov, hIdiam, hIsum⟩ := hlt'
  let η : ℕ → ℝ := fun k ↦ min s₀ ((ε₀ / ((2 : ℝ) ^ (k + 2) * K)) ^ (1 / τ))
  have hη_pos : ∀ k, 0 < η k := fun k ↦
    lt_min hs₀.1 (Real.rpow_pos_of_pos (div_pos hε₀ (by positivity)) _)
  have hη_bound : ∀ k, K * (η k) ^ τ ≤ ε₀ / (2 : ℝ) ^ (k + 2) := fun k ↦ by
    have hle := min_le_right s₀ ((ε₀ / ((2 : ℝ) ^ (k + 2) * K)) ^ (1 / τ))
    calc K * (η k) ^ τ ≤ K * ((ε₀ / ((2 : ℝ) ^ (k + 2) * K)) ^ (1 / τ)) ^ τ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hη_pos k).le hle hτ.le) hK.le
      _ = ε₀ / (2 : ℝ) ^ (k + 2) := by
          rw [← Real.rpow_mul (div_nonneg hε₀.le (by positivity)), one_div_mul_cancel hτ.ne',
            Real.rpow_one]
          field_simp [hK.ne']
  have hpiece : ∀ k : ℕ, ∃ (κ : Type) (_ : Fintype κ)
      (Q : κ → Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))),
      (graphOn f (T ∩ I k) ⊆ ⋃ m, Q m) ∧
      (∀ m, (Q m).Nonempty → IsAlphaParabolicCylinder d α (Q m)) ∧
      (∀ m, Metric.ediam (Q m) ≤ ENNReal.ofReal δ) ∧
      (∑ m : κ, ⨆ _ : (Q m).Nonempty, Metric.ediam (Q m) ^ γ ≤
        ENNReal.ofReal (K * (2 : ℝ) ^ τ) * (⨆ _ : (I k).Nonempty, Metric.ediam (I k) ^ τ) +
          ENNReal.ofReal (ε₀ / (2 : ℝ) ^ (k + 2))) := fun k ↦ by
    by_cases hTI : (T ∩ I k).Nonempty
    · have hk : (I k).Nonempty := ⟨hTI.some, hTI.some_mem.2⟩
      have htop : Metric.ediam (I k) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hIdiam k)
      let s : ℝ := max (2 * Metric.diam (I k)) (η k)
      have hs_pos : 0 < s := (hη_pos k).trans_le (le_max_right _ _)
      have h2diam : 2 * Metric.diam (I k) ≤ s₀ := by
        have hd : Metric.diam (I k) ≤ s₀ / 2 :=
          ENNReal.toReal_le_of_le_ofReal hδ'_pos.le (hIdiam k)
        linarith
      have hs_le : s ≤ s₀ := max_le h2diam (min_le_left _ _)
      obtain ⟨κ, hfin, Q, hQcov, hQcyl, hQdiam, hQsum⟩ :=
        hbuild (I k) hTI s ⟨hs_pos, hs_le⟩ (le_max_left _ _) htop
      refine ⟨κ, hfin, Q, hQcov, hQcyl, hQdiam, hQsum.trans ?_⟩
      dsimp [s]
      rcases le_or_gt (2 * Metric.diam (I k)) (η k) with hle | hgt
      · rw [max_eq_right hle]
        exact (ENNReal.ofReal_le_ofReal (hη_bound k)).trans le_add_self
      · rw [max_eq_left hgt.le, Real.mul_rpow zero_le_two Metric.diam_nonneg, ← mul_assoc,
          ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_rpow_of_nonneg Metric.diam_nonneg hτ.le,
          Metric.diam, ENNReal.ofReal_toReal htop, iSup_pos hk]
        exact le_self_add
    · have hTI_emp : T ∩ I k = ∅ := not_nonempty_iff_eq_empty.1 hTI
      exact ⟨Empty, inferInstance, Empty.elim, by simp [hTI_emp], fun m ↦ m.elim,
        fun m ↦ m.elim, by simp⟩
  choose κ hfin Q hQcov hQcyl hQdiam hQsum using hpiece
  refine ⟨Σ k : ℕ, κ k, inferInstance, fun p ↦ Q p.1 p.2, ?_,
    fun p ↦ hQcyl p.1 p.2, fun p ↦ hQdiam p.1 p.2, ?_⟩
  · intro p hp
    rw [mem_graphOn_iff] at hp
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hIcov hp.1)
    have hp_sub : p ∈ graphOn f (T ∩ I k) := mem_graphOn_iff.2 ⟨⟨hp.1, hk⟩, hp.2⟩
    obtain ⟨m, hm⟩ := mem_iUnion.1 (hQcov k hp_sub)
    exact mem_iUnion.2 ⟨⟨k, m⟩, hm⟩
  · rw [tsum_sigma']
    have h1 : (∑' k : ℕ, ∑' m : κ k, ⨆ _ : (Q k m).Nonempty, Metric.ediam (Q k m) ^ γ) ≤
        ENNReal.ofReal (K * (2 : ℝ) ^ τ) * (∑' k, ⨆ _ : (I k).Nonempty, Metric.ediam (I k) ^ τ) +
          ∑' k : ℕ, ENNReal.ofReal (ε₀ / (2 : ℝ) ^ (k + 2)) := by
      simp_rw [tsum_fintype]
      refine (tsum_le_tsum hQsum).trans ?_
      rw [tsum_add, ENNReal.tsum_mul_left]
    have h2 : ENNReal.ofReal (K * (2 : ℝ) ^ τ) *
        (∑' k, ⨆ _ : (I k).Nonempty, Metric.ediam (I k) ^ τ) ≤ ENNReal.ofReal (ε₀ / 2) :=
      (mul_le_mul_right hIsum.le _).trans_eq <| by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp [hK.ne']
    refine h1.trans ((add_le_add h2 (tsum_ofReal_div_two_pow_add_two_est hε₀.le).le).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    exact hε₀_le

private lemma holderOnWith_graphOn_box_bounds {d : ℕ} {C β : ℝ≥0} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    {T : Set ℝ} (hf : HolderOnWith C β f T) {I : Set ℝ} (hTI : (T ∩ I).Nonempty)
    (s : ℝ) (hs : 2 * Metric.diam I ≤ s) (htop : Metric.ediam I ≠ ⊤) :
    let t₀ := hTI.some
    let M : ℝ := max (C : ℝ) 1
    let R : ℝ := M * s ^ (β : ℝ)
    ∀ p ∈ graphOn f (T ∩ I),
      p.fst ∈ Icc (t₀ - s / 2) (t₀ - s / 2 + s) ∧
        ∀ j : Fin d, p.snd j ∈ Icc (f t₀ j - R) (f t₀ j - R + 2 * R) := by
  intro t₀ M R p hp
  rw [mem_graphOn_iff] at hp
  rcases hp with ⟨ht, hsnd⟩
  have ht₀ : t₀ ∈ T ∩ I := hTI.some_mem
  have hdist : dist p.fst t₀ ≤ s / 2 :=
    (Metric.dist_le_diam_of_mem' htop ht.2 ht₀.2).trans (by linarith)
  have htab : |p.fst - t₀| ≤ s / 2 := by simpa [Real.dist_eq] using hdist
  have hs0 : 0 ≤ s := le_trans (mul_nonneg zero_le_two Metric.diam_nonneg) hs
  have hdist_le : dist (f p.fst) (f t₀) ≤ M * s ^ (β : ℝ) := by
    have h1 := (holderOnWith_iff_dist_le.1 hf) p.fst ht.1 t₀ ht₀.1
    have h2 : dist p.fst t₀ ^ (β : ℝ) ≤ s ^ (β : ℝ) :=
      Real.rpow_le_rpow dist_nonneg (by linarith [hs0, @dist_nonneg ℝ _ p.fst t₀]) β.2
    exact h1.trans (mul_le_mul (le_max_left _ _) h2 (Real.rpow_nonneg dist_nonneg _)
      (le_trans zero_le_one (le_max_right _ _)))
  refine ⟨⟨by linarith [(abs_le.1 htab).1], by linarith [(abs_le.1 htab).2]⟩, fun j ↦ ?_⟩
  rw [← hsnd]
  have hj : |f p.fst j - f t₀ j| ≤ R := by
    have hnorm : |f p.fst j - f t₀ j| ≤ ‖f p.fst - f t₀‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (f p.fst - f t₀) j
    exact hnorm.trans (dist_eq_norm (f p.fst) (f t₀) ▸ hdist_le)
  exact ⟨by linarith [(abs_le.1 hj).1], by linarith [(abs_le.1 hj).2]⟩

private lemma parabolicHausdorffDim_graphOn_holder_subdiv_le {d : ℕ} {C β : ℝ≥0}
    {f : ℝ → EuclideanSpace ℝ (Fin d)} {T : Set ℝ} (hf : HolderOnWith C β f T)
    {α : ℝ} (hα0 : 0 < α) (hβα : (β : ℝ) ≤ 1 / α) :
    parabolicHausdorffDim d α (graphOn f T) ≤
      ENNReal.ofReal (max α 1 * (dimH T).toReal + d * (max (1 / α) 1 - max α 1 * (β : ℝ))) := by
  let L : ℝ := max α 1
  let U : ℝ := max (1 / α) 1
  have hL1 : 1 ≤ L := le_max_right α 1
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hU_sub : U - L * (β : ℝ) = L * (1 / α - (β : ℝ)) := by
    rcases le_or_gt α 1 with hα1 | hα1
    · have hL_eq : L = 1 := max_eq_right hα1
      have hU_eq : U = 1 / α := max_eq_left ((one_le_div hα0).2 hα1)
      rw [hL_eq, hU_eq]; ring
    · have hL_eq : L = α := max_eq_left hα1.le
      have hU_eq : U = 1 := max_eq_right (div_le_one_of_le₀ hα1.le hα0.le)
      rw [hL_eq, hU_eq]; field_simp [hα0.ne']
  have hU_nonneg : 0 ≤ U - L * (β : ℝ) := by
    rw [hU_sub]
    exact mul_nonneg hL0.le (sub_nonneg.2 hβα)
  have hnonneg : 0 ≤ L * (dimH T).toReal + d * (U - L * (β : ℝ)) := by
    have : 0 ≤ (dimH T).toReal := ENNReal.toReal_nonneg
    positivity
  refine le_ofReal_add_of_forall_est hnonneg fun γ hγ ↦ ?_
  let τ : ℝ := (γ - d * (U - L * (β : ℝ))) / L
  have hτ_gt : (dimH T).toReal < τ := by
    rw [lt_div_iff₀ hL0]
    linarith
  have hτ_pos : 0 < τ := ENNReal.toReal_nonneg.trans_lt hτ_gt
  have hγ_pos : 0 < γ := hnonneg.trans_lt hγ
  have hγ_eq : L * τ + d * (U - L * (β : ℝ)) = γ := by
    dsimp [τ]; field_simp [hL0.ne']; ring
  refine parabolicHausdorffDim_le_ofReal_of_measure_eq_zero hγ_pos.le ?_
  let M : ℝ := max (C : ℝ) 1
  have hM1 : 1 ≤ M := le_max_right _ _
  let K₀ : ℝ := √(1 + d)
  have hK₀_pos : 0 < K₀ := by positivity
  let K : ℝ := (4 * M) ^ d * K₀ ^ γ
  have hK_pos : 0 < K := by positivity
  refine parabolicHausdorffMeasure_graphOn_eq_zero_of_scale_cover hτ_pos hK_pos
    (hausdorffMeasure_eq_zero_of_toReal_lt_est (Real.dimH_lt_top T).ne hτ_gt) f fun δ hδ ↦ ?_
  let s₀ : ℝ := min 1 ((δ / K₀) ^ L)
  have hs₀_pos : 0 < s₀ := lt_min zero_lt_one (Real.rpow_pos_of_pos (div_pos hδ hK₀_pos) L)
  refine ⟨s₀, ⟨hs₀_pos, min_le_left _ _⟩, fun I hTI s hs h2diam htop ↦ ?_⟩
  have hs_mem : s ∈ Ioc 0 1 := ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
  let t₀ : ℝ := hTI.some
  let R : ℝ := M * s ^ (β : ℝ)
  let w : ℝ := s ^ (1 / α)
  have hw_pos : 0 < w := Real.rpow_pos_of_pos hs.1 _
  let N : ℕ := ⌈(2 * R) / w⌉₊
  let κ := Fin d → Fin N
  let x' (m : κ) : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun j : Fin d ↦ f t₀ j - R + (m j : ℕ) * w
  let Q (m : κ) : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :=
    alphaParabolicCylinder d α (t₀ - s / 2) s (x' m)
  have hdiam_le : ∀ m : κ, Metric.diam (Q m) ≤ K₀ * s ^ (1 / L) := fun m ↦ by
    rcases le_or_gt α 1 with hα1 | hα1
    · simpa [L, max_eq_right hα1, K₀] using
        diam_alphaParabolicCylinder_le_of_le_one hα0 hα1 (t₀ - s / 2) hs_mem (x' m)
    · simpa [L, max_eq_left hα1.le, K₀] using
        diam_alphaParabolicCylinder_le_of_one_le hα1.le (t₀ - s / 2) hs_mem (x' m)
  have hKs_le_δ : K₀ * s ^ (1 / L) ≤ δ := by
    have hs_rpow : s ≤ (δ / K₀) ^ L := hs.2.trans (min_le_right _ _)
    calc K₀ * s ^ (1 / L) ≤ K₀ * ((δ / K₀) ^ L) ^ (1 / L) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hs.1.le hs_rpow (one_div_nonneg.2 hL0.le)) hK₀_pos.le
      _ = δ := by
          rw [← Real.rpow_mul (div_pos hδ hK₀_pos).le, mul_one_div_cancel hL0.ne',
            Real.rpow_one, mul_div_cancel₀ _ hK₀_pos.ne']
  refine ⟨κ, inferInstance, Q, ?_, fun m _ ↦
    isAlphaParabolicCylinder_alphaParabolicCylinder hs_mem (x' m), fun m ↦ ?_, ?_⟩
  · intro p hp
    have hbox := holderOnWith_graphOn_box_bounds hf hTI s h2diam htop p hp
    have hR_pos : 0 < R := mul_pos (lt_of_lt_of_le zero_lt_one hM1) (Real.rpow_pos_of_pos hs.1 _)
    choose m hm using fun j : Fin d ↦
      mem_iUnion_Icc_subinterval_est (by linarith : 0 < 2 * R) hw_pos (hbox.2 j)
    refine mem_iUnion.2 ⟨m, ?_⟩
    rw [mem_alphaParabolicCylinder_iff]
    exact ⟨hbox.1, fun j ↦ by simpa [x', w, add_assoc] using hm j⟩
  · rw [← ENNReal.ofReal_toReal (isCompact_alphaParabolicCylinder _ _ _ _ _).isBounded.ediam_ne_top]
    exact ENNReal.ofReal_le_ofReal ((hdiam_le m).trans hKs_le_δ)
  · have h2Rw : 2 * R / w = 2 * M * s ^ ((β : ℝ) - 1 / α) := by
      dsimp [R, w]
      rw [Real.rpow_sub hs.1]
      ring
    have h_ge_one : 1 ≤ 2 * M * s ^ ((β : ℝ) - 1 / α) := by
      have h1 : 1 ≤ s ^ ((β : ℝ) - 1 / α) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs.1 hs_mem.2 (sub_nonpos.2 hβα)
      nlinarith
    have hN_le : (N : ℝ) ≤ 4 * M * s ^ ((β : ℝ) - 1 / α) := by
      dsimp [N]
      rw [h2Rw]
      exact (Nat.ceil_lt_add_one (zero_le_one.trans h_ge_one)).le.trans (by linarith)
    have hcard : (Fintype.card κ : ℝ) ≤ (4 * M) ^ d * s ^ (d * ((β : ℝ) - 1 / α)) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
      calc (N : ℝ) ^ d ≤ (4 * M * s ^ ((β : ℝ) - 1 / α)) ^ d :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hN_le d
        _ = (4 * M) ^ d * (s ^ ((β : ℝ) - 1 / α)) ^ d := mul_pow _ _ _
        _ = (4 * M) ^ d * s ^ (d * ((β : ℝ) - 1 / α)) := by
            rw [← Real.rpow_natCast (s ^ ((β : ℝ) - 1 / α)) d, ← Real.rpow_mul hs.1.le]
            congr 2
            ring
    calc ∑ m : κ, ⨆ _ : (Q m).Nonempty, Metric.ediam (Q m) ^ γ
        ≤ ∑ _m : κ, ENNReal.ofReal ((K₀ * s ^ (1 / L)) ^ γ) :=
          Finset.sum_le_sum fun m _ ↦ iSup_le fun _ ↦ by
            rw [← ENNReal.ofReal_toReal
              (isCompact_alphaParabolicCylinder _ _ _ _ _).isBounded.ediam_ne_top,
              ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hγ_pos.le]
            exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow Metric.diam_nonneg (hdiam_le m)
              hγ_pos.le)
      _ = ENNReal.ofReal ((Fintype.card κ : ℝ) * (K₀ * s ^ (1 / L)) ^ γ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (K * s ^ τ) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hrpow : (K₀ * s ^ (1 / L)) ^ γ = K₀ ^ γ * s ^ (γ / L) := by
            rw [Real.mul_rpow hK₀_pos.le (Real.rpow_nonneg hs.1.le _),
              ← Real.rpow_mul hs.1.le, one_div_mul_eq_div]
          have hexp : (d : ℝ) * ((β : ℝ) - 1 / α) + γ / L = τ := by
            rw [← hγ_eq, hU_sub]
            field_simp [hL0.ne']
            ring
          calc (Fintype.card κ : ℝ) * (K₀ * s ^ (1 / L)) ^ γ
              ≤ ((4 * M) ^ d * s ^ (d * ((β : ℝ) - 1 / α))) * (K₀ ^ γ * s ^ (γ / L)) := by
                rw [hrpow]
                have h4M_pos : 0 < 4 * M := by linarith
                exact mul_le_mul hcard le_rfl
                  (mul_nonneg (Real.rpow_nonneg hK₀_pos.le _) (Real.rpow_nonneg hs.1.le _))
                  (mul_nonneg (pow_nonneg h4M_pos.le d) (Real.rpow_nonneg hs.1.le _))
            _ = K * (s ^ (d * ((β : ℝ) - 1 / α)) * s ^ (γ / L)) := by dsimp [K]; ring
            _ = K * s ^ τ := by rw [← Real.rpow_add hs.1, hexp]

private lemma parabolicHausdorffDim_graphOn_holder_single_le {d : ℕ} {C β : ℝ≥0}
    (hβ0 : 0 < (β : ℝ)) {f : ℝ → EuclideanSpace ℝ (Fin d)} {T : Set ℝ}
    (hf : HolderOnWith C β f T) {α : ℝ} (hα0 : 0 < α) (hαβ : α * (β : ℝ) ≤ 1) :
    parabolicHausdorffDim d α (graphOn f T) ≤
      ENNReal.ofReal ((dimH T).toReal / (min α 1 * (β : ℝ))) := by
  let L : ℝ := max α 1
  let l : ℝ := min α 1
  have hl0 : 0 < l := lt_min hα0 zero_lt_one
  have hlβ0 : 0 < l * (β : ℝ) := mul_pos hl0 hβ0
  have hL_l : α / L = min 1 α := by
    rcases le_or_gt α 1 with hα1 | hα1
    · rw [show L = 1 from max_eq_right hα1, div_one, min_eq_right hα1]
    · rw [show L = α from max_eq_left hα1.le, div_self hα0.ne', min_eq_left hα1.le]
  have hl_eq : (α / L) * (β : ℝ) = l * (β : ℝ) := by
    rw [hL_l, min_comm]
  have hnonneg : 0 ≤ (dimH T).toReal / (l * (β : ℝ)) :=
    div_nonneg ENNReal.toReal_nonneg hlβ0.le
  refine le_ofReal_add_of_forall_est hnonneg fun γ hγ ↦ ?_
  let τ : ℝ := l * (β : ℝ) * γ
  have hτ_gt : (dimH T).toReal < τ := by
    dsimp [τ]
    rwa [div_lt_iff₀' hlβ0] at hγ
  have hτ_pos : 0 < τ := ENNReal.toReal_nonneg.trans_lt hτ_gt
  have hγ_pos : 0 < γ := hnonneg.trans_lt hγ
  refine parabolicHausdorffDim_le_ofReal_of_measure_eq_zero hγ_pos.le ?_
  let M : ℝ := max (C : ℝ) 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have h2M1 : 1 ≤ 2 * M := by linarith
  let K₀ : ℝ := √(1 + d)
  let B : ℝ := K₀ * (2 * M) ^ (α / L)
  have hB_pos : 0 < B := by positivity
  let K : ℝ := B ^ γ
  have hK_pos : 0 < K := by positivity
  refine parabolicHausdorffMeasure_graphOn_eq_zero_of_scale_cover hτ_pos hK_pos
    (hausdorffMeasure_eq_zero_of_toReal_lt_est (Real.dimH_lt_top T).ne hτ_gt) f fun δ hδ ↦ ?_
  let δ₁ : ℝ := (1 / (2 * M) ^ α) ^ (1 / (α * (β : ℝ)))
  let δ₂ : ℝ := (δ / B) ^ (1 / (l * (β : ℝ)))
  have hαβ_pos : 0 < α * (β : ℝ) := mul_pos hα0 hβ0
  have hδ₁_pos : 0 < δ₁ := Real.rpow_pos_of_pos (div_pos zero_lt_one (by positivity)) _
  have hδ₂_pos : 0 < δ₂ := Real.rpow_pos_of_pos (div_pos hδ hB_pos) _
  let s₀ : ℝ := min 1 (min δ₁ δ₂)
  have hs₀_pos : 0 < s₀ := lt_min zero_lt_one (lt_min hδ₁_pos hδ₂_pos)
  refine ⟨s₀, ⟨hs₀_pos, min_le_left _ _⟩, fun I hTI s hs h2diam htop ↦ ?_⟩
  have hs_le1 : s ≤ 1 := hs.2.trans (min_le_left _ _)
  have hs_le_δ₁ : s ≤ δ₁ := hs.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hs_le_δ₂ : s ≤ δ₂ := hs.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  let t₀ : ℝ := hTI.some
  let R : ℝ := M * s ^ (β : ℝ)
  let c : ℝ := (2 * M) ^ α * s ^ (α * (β : ℝ))
  have hc_pos : 0 < c :=
    mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos hs.1 _)
  have hc_le1 : c ≤ 1 := by
    have h1 : s ^ (α * (β : ℝ)) ≤ δ₁ ^ (α * (β : ℝ)) :=
      Real.rpow_le_rpow hs.1.le hs_le_δ₁ hαβ_pos.le
    have h2 : δ₁ ^ (α * (β : ℝ)) = 1 / (2 * M) ^ α := by
      dsimp [δ₁]
      rw [← Real.rpow_mul (div_pos zero_lt_one (by positivity)).le,
        one_div_mul_cancel hαβ_pos.ne', Real.rpow_one]
    rw [h2] at h1
    calc c = (2 * M) ^ α * s ^ (α * (β : ℝ)) := rfl
      _ ≤ (2 * M) ^ α * (1 / (2 * M) ^ α) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 := mul_one_div_cancel (by positivity)
  have hc_mem : c ∈ Ioc 0 1 := ⟨hc_pos, hc_le1⟩
  have hs_le_c : s ≤ c := by
    have hMα : 1 ≤ (2 * M) ^ α := Real.one_le_rpow h2M1 hα0.le
    have hs_pow : s ≤ s ^ (α * (β : ℝ)) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hs.1 hs_le1 hαβ
    calc s ≤ 1 * s ^ (α * (β : ℝ)) := by linarith
      _ ≤ (2 * M) ^ α * s ^ (α * (β : ℝ)) :=
          mul_le_mul_of_nonneg_right hMα (Real.rpow_nonneg hs.1.le _)
  have hc_rpow : c ^ (1 / α) = 2 * R := by
    dsimp [c, R]
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hs.1.le _),
      ← Real.rpow_mul (by positivity), mul_one_div_cancel hα0.ne', Real.rpow_one,
      ← Real.rpow_mul hs.1.le, show α * (β : ℝ) * (1 / α) = (β : ℝ) by
        field_simp [hα0.ne']]
    ring
  let P := alphaParabolicCylinder d α (t₀ - s / 2) c (WithLp.toLp 2 fun j : Fin d ↦ f t₀ j - R)
  have hdiamP : Metric.diam P ≤ B * s ^ (l * (β : ℝ)) := by
    have hcL : c ^ (1 / L) = (2 * M) ^ (α / L) * s ^ (l * (β : ℝ)) := by
      dsimp [c]
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hs.1.le _),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul hs.1.le, mul_one_div,
        show α * (β : ℝ) * (1 / L) = (α / L) * (β : ℝ) by ring, hl_eq]
    have hdiam_c : Metric.diam P ≤ K₀ * c ^ (1 / L) := by
      rcases le_or_gt α 1 with hα1 | hα1
      · simpa [L, max_eq_right hα1, K₀] using
          diam_alphaParabolicCylinder_le_of_le_one hα0 hα1 (t₀ - s / 2) hc_mem _
      · simpa [L, max_eq_left hα1.le, K₀] using
          diam_alphaParabolicCylinder_le_of_one_le hα1.le (t₀ - s / 2) hc_mem _
    exact hdiam_c.trans_eq (by rw [hcL]; dsimp [B]; ring)
  have hBs_le_δ : B * s ^ (l * (β : ℝ)) ≤ δ := by
    have h1 : s ^ (l * (β : ℝ)) ≤ δ₂ ^ (l * (β : ℝ)) :=
      Real.rpow_le_rpow hs.1.le hs_le_δ₂ hlβ0.le
    have h2 : δ₂ ^ (l * (β : ℝ)) = δ / B := by
      dsimp [δ₂]
      rw [← Real.rpow_mul (div_pos hδ hB_pos).le, one_div_mul_cancel hlβ0.ne', Real.rpow_one]
    rw [h2] at h1
    calc B * s ^ (l * (β : ℝ)) ≤ B * (δ / B) := mul_le_mul_of_nonneg_left h1 hB_pos.le
      _ = δ := mul_div_cancel₀ _ hB_pos.ne'
  refine ⟨PUnit, inferInstance, fun _ ↦ P, ?_, fun _ _ ↦
    isAlphaParabolicCylinder_alphaParabolicCylinder hc_mem _, fun _ ↦ ?_, ?_⟩
  · intro p hp
    have hbox := holderOnWith_graphOn_box_bounds hf hTI s h2diam htop p hp
    refine mem_iUnion.2 ⟨PUnit.unit, ?_⟩
    rw [mem_alphaParabolicCylinder_iff]
    refine ⟨⟨hbox.1.1, hbox.1.2.trans (by linarith)⟩, fun j ↦ ?_⟩
    rw [hc_rpow]
    exact hbox.2 j
  · rw [← ENNReal.ofReal_toReal (isCompact_alphaParabolicCylinder _ _ _ _ _).isBounded.ediam_ne_top]
    exact ENNReal.ofReal_le_ofReal (hdiamP.trans hBs_le_δ)
  · rw [Finset.univ_unique, Finset.sum_singleton]
    refine iSup_le fun _ ↦ ?_
    rw [← ENNReal.ofReal_toReal (isCompact_alphaParabolicCylinder _ _ _ _ _).isBounded.ediam_ne_top,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hγ_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    change (Metric.diam P) ^ γ ≤ K * s ^ τ
    calc (Metric.diam P) ^ γ ≤ (B * s ^ (l * (β : ℝ))) ^ γ :=
          Real.rpow_le_rpow Metric.diam_nonneg hdiamP hγ_pos.le
      _ = B ^ γ * (s ^ (l * (β : ℝ))) ^ γ := Real.mul_rpow hB_pos.le (Real.rpow_nonneg hs.1.le _)
      _ = K * s ^ τ := by rw [← Real.rpow_mul hs.1.le]

private lemma parabolicHausdorffDim_graphOn_holder_inv_le {d : ℕ} {C β : ℝ≥0}
    (hβ0 : 0 < (β : ℝ)) (hβ1 : (β : ℝ) ≤ 1) {f : ℝ → EuclideanSpace ℝ (Fin d)} {T : Set ℝ}
    (hf : HolderOnWith C β f T) {α : ℝ} (hinv : 1 / (β : ℝ) ≤ α) :
    parabolicHausdorffDim d α (graphOn f T) ≤ ENNReal.ofReal (α * (dimH T).toReal) := by
  have h1α : 1 ≤ 1 / (β : ℝ) := (one_le_div hβ0).2 hβ1
  have hα1 : 1 ≤ α := h1α.trans hinv
  have hα0 : 0 < α := zero_lt_one.trans_le hα1
  have hinv_le : 1 / α ≤ (β : ℝ) := (one_div_le hα0 hβ0).2 hinv
  have hnonneg : 0 ≤ α * (dimH T).toReal := mul_nonneg hα0.le ENNReal.toReal_nonneg
  refine le_ofReal_add_of_forall_est hnonneg fun γ hγ ↦ ?_
  let τ : ℝ := γ / α
  have hτ_gt : (dimH T).toReal < τ := (lt_div_iff₀' hα0).2 hγ
  have hτ_pos : 0 < τ := ENNReal.toReal_nonneg.trans_lt hτ_gt
  have hγ_pos : 0 < γ := hnonneg.trans_lt hγ
  refine parabolicHausdorffDim_le_ofReal_of_measure_eq_zero hγ_pos.le ?_
  let M : ℝ := max (C : ℝ) 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have h2M1 : 1 ≤ 2 * M := by linarith
  let K₀ : ℝ := √(1 + d)
  let B : ℝ := K₀ * (2 * M)
  have hB_pos : 0 < B := by positivity
  let K : ℝ := B ^ γ
  have hK_pos : 0 < K := by positivity
  refine parabolicHausdorffMeasure_graphOn_eq_zero_of_scale_cover hτ_pos hK_pos
    (hausdorffMeasure_eq_zero_of_toReal_lt_est (Real.dimH_lt_top T).ne hτ_gt) f fun δ hδ ↦ ?_
  let δ₁ : ℝ := 1 / (2 * M) ^ α
  let δ₂ : ℝ := (δ / B) ^ α
  have hδ₁_pos : 0 < δ₁ := div_pos zero_lt_one (by positivity)
  have hδ₂_pos : 0 < δ₂ := Real.rpow_pos_of_pos (div_pos hδ hB_pos) α
  let s₀ : ℝ := min 1 (min δ₁ δ₂)
  have hs₀_pos : 0 < s₀ := lt_min zero_lt_one (lt_min hδ₁_pos hδ₂_pos)
  refine ⟨s₀, ⟨hs₀_pos, min_le_left _ _⟩, fun I hTI s hs h2diam htop ↦ ?_⟩
  have hs_le1 : s ≤ 1 := hs.2.trans (min_le_left _ _)
  have hs_le_δ₁ : s ≤ δ₁ := hs.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hs_le_δ₂ : s ≤ δ₂ := hs.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  let t₀ : ℝ := hTI.some
  let R : ℝ := M * s ^ (β : ℝ)
  let c : ℝ := (2 * M) ^ α * s
  have hc_pos : 0 < c := mul_pos (Real.rpow_pos_of_pos (by linarith) _) hs.1
  have hc_le1 : c ≤ 1 := by
    calc c = (2 * M) ^ α * s := rfl
      _ ≤ (2 * M) ^ α * (1 / (2 * M) ^ α) :=
          mul_le_mul_of_nonneg_left hs_le_δ₁ (by positivity)
      _ = 1 := mul_one_div_cancel (by positivity)
  have hc_mem : c ∈ Ioc 0 1 := ⟨hc_pos, hc_le1⟩
  have hs_le_c : s ≤ c := by
    have hMα : 1 ≤ (2 * M) ^ α := Real.one_le_rpow h2M1 hα0.le
    nlinarith
  have hc_rpow : c ^ (1 / α) = 2 * M * s ^ (1 / α) := by
    dsimp [c]
    rw [Real.mul_rpow (by positivity) hs.1.le, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hα0.ne', Real.rpow_one]
  have h2R_le : 2 * R ≤ c ^ (1 / α) := by
    rw [hc_rpow]
    have hpow : s ^ (β : ℝ) ≤ s ^ (1 / α) := Real.rpow_le_rpow_of_exponent_ge hs.1 hs_le1 hinv_le
    dsimp [R]
    nlinarith
  let P := alphaParabolicCylinder d α (t₀ - s / 2) c (WithLp.toLp 2 fun j : Fin d ↦ f t₀ j - R)
  have hdiamP : Metric.diam P ≤ B * s ^ (1 / α) := by
    have h1 := diam_alphaParabolicCylinder_le_of_one_le hα1 (t₀ - s / 2) hc_mem
      (WithLp.toLp 2 fun j : Fin d ↦ f t₀ j - R)
    rw [hc_rpow] at h1
    exact h1.trans_eq (by dsimp [K₀, B]; ring)
  have hBs_le_δ : B * s ^ (1 / α) ≤ δ := by
    have h1 : s ^ (1 / α) ≤ δ₂ ^ (1 / α) :=
      Real.rpow_le_rpow hs.1.le hs_le_δ₂ (one_div_nonneg.2 hα0.le)
    have h2 : δ₂ ^ (1 / α) = δ / B := by
      dsimp [δ₂]
      rw [← Real.rpow_mul (div_pos hδ hB_pos).le, mul_one_div_cancel hα0.ne', Real.rpow_one]
    rw [h2] at h1
    calc B * s ^ (1 / α) ≤ B * (δ / B) := mul_le_mul_of_nonneg_left h1 hB_pos.le
      _ = δ := mul_div_cancel₀ _ hB_pos.ne'
  refine ⟨PUnit, inferInstance, fun _ ↦ P, ?_, fun _ _ ↦
    isAlphaParabolicCylinder_alphaParabolicCylinder hc_mem _, fun _ ↦ ?_, ?_⟩
  · intro p hp
    have hbox := holderOnWith_graphOn_box_bounds hf hTI s h2diam htop p hp
    refine mem_iUnion.2 ⟨PUnit.unit, ?_⟩
    rw [mem_alphaParabolicCylinder_iff]
    refine ⟨⟨hbox.1.1, hbox.1.2.trans (by linarith)⟩, fun j ↦ ?_⟩
    exact ⟨(hbox.2 j).1, (hbox.2 j).2.trans (by linarith)⟩
  · rw [← ENNReal.ofReal_toReal (isCompact_alphaParabolicCylinder _ _ _ _ _).isBounded.ediam_ne_top]
    exact ENNReal.ofReal_le_ofReal (hdiamP.trans hBs_le_δ)
  · rw [Finset.univ_unique, Finset.sum_singleton]
    refine iSup_le fun _ ↦ ?_
    rw [← ENNReal.ofReal_toReal (isCompact_alphaParabolicCylinder _ _ _ _ _).isBounded.ediam_ne_top,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hγ_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    change (Metric.diam P) ^ γ ≤ K * s ^ τ
    calc (Metric.diam P) ^ γ ≤ (B * s ^ (1 / α)) ^ γ :=
          Real.rpow_le_rpow Metric.diam_nonneg hdiamP hγ_pos.le
      _ = B ^ γ * (s ^ (1 / α)) ^ γ := Real.mul_rpow hB_pos.le (Real.rpow_nonneg hs.1.le _)
      _ = K * s ^ τ := by
          rw [← Real.rpow_mul hs.1.le, one_div_mul_eq_div]

/-! ### Three-Regime Hölder Upper Bounds for Parabolic Hausdorff Dimension -/

/-- Extended-real three-regime Hölder upper bound for `0 < α ≤ 1` (`0 < (β : ℝ) ≤ 1`):
`parabolicHausdorffDim d α (graphOn f T) ≤ min (min (dimH T + ENNReal.ofReal (d * (1 / α - β)))`
`(dimH T / ENNReal.ofReal (α * β))) (ENNReal.ofReal ((d : ℝ) / α + 1))`. -/
theorem parabolicHausdorffDim_graphOn_holder_le_of_le_one {d : ℕ} {C β : ℝ≥0}
    (hβ0 : 0 < (β : ℝ)) (hβ1 : (β : ℝ) ≤ 1) {f : ℝ → EuclideanSpace ℝ (Fin d)} {T : Set ℝ}
    (hf : HolderOnWith C β f T) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    parabolicHausdorffDim d α (graphOn f T) ≤
      min (min (dimH T + ENNReal.ofReal (d * (1 / α - (β : ℝ))))
          (dimH T / ENNReal.ofReal (α * (β : ℝ))))
        (ENNReal.ofReal ((d : ℝ) / α + 1)) := by
  have h1α : 1 ≤ 1 / α := (one_le_div hα0).2 hα1
  have hβα : (β : ℝ) ≤ 1 / α := hβ1.trans h1α
  have hαβ : α * (β : ℝ) ≤ 1 := by nlinarith [β.2]
  have hT_top : dimH T ≠ ⊤ := (Real.dimH_lt_top T).ne
  refine le_min (le_min ?_ ?_) (parabolicHausdorffDim_le_div_add_one_of_le_one hα0 hα1 _)
  · have hsub := parabolicHausdorffDim_graphOn_holder_subdiv_le hf hα0 hβα
    rw [max_eq_right hα1, max_eq_left h1α, one_mul, one_mul,
      ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg (Nat.cast_nonneg d) (sub_nonneg.2 hβα)),
      ENNReal.ofReal_toReal hT_top] at hsub
    exact hsub
  · have hsing := parabolicHausdorffDim_graphOn_holder_single_le hβ0 hf hα0 hαβ
    rw [min_eq_left hα1] at hsing
    refine hsing.trans_eq ?_
    rw [← ENNReal.ofReal_toReal hT_top,
      ← ENNReal.ofReal_div_of_pos (mul_pos hα0 hβ0), ENNReal.ofReal_toReal hT_top]

/-- Real-valued three-regime Hölder upper bound for `0 < α ≤ 1` (`0 < (β : ℝ) ≤ 1`). -/
theorem toReal_parabolicHausdorffDim_graphOn_holder_le_of_le_one {d : ℕ} {C β : ℝ≥0}
    (hβ0 : 0 < (β : ℝ)) (hβ1 : (β : ℝ) ≤ 1) {f : ℝ → EuclideanSpace ℝ (Fin d)} {T : Set ℝ}
    (hf : HolderOnWith C β f T) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (parabolicHausdorffDim d α (graphOn f T)).toReal ≤
      min (min ((dimH T).toReal + d * (1 / α - (β : ℝ))) ((dimH T).toReal / (α * (β : ℝ))))
        ((d : ℝ) / α + 1) := by
  have hT_top : dimH T ≠ ⊤ := (Real.dimH_lt_top T).ne
  have h1 := parabolicHausdorffDim_graphOn_holder_le_of_le_one hβ0 hβ1 hf hα0 hα1
  have hαβ : 0 < α * (β : ℝ) := mul_pos hα0 hβ0
  have hβα : 0 ≤ (d : ℝ) * (1 / α - (β : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg d) (sub_nonneg.2 (hβ1.trans ((one_le_div hα0).2 hα1)))
  refine le_min (le_min ?_ ?_) (toReal_parabolicHausdorffDim_le_div_add_one_of_le_one hα0 hα1 _)
  · have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hT_top, ENNReal.ofReal_ne_top⟩)
      ((h1.trans (min_le_left _ _)).trans (min_le_left _ _))
    rwa [ENNReal.toReal_add hT_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hβα] at h
  · have hdiv_top : dimH T / ENNReal.ofReal (α * (β : ℝ)) ≠ ⊤ :=
      ENNReal.div_ne_top hT_top (ENNReal.ofReal_pos.2 hαβ).ne'
    have h := ENNReal.toReal_mono hdiv_top ((h1.trans (min_le_left _ _)).trans (min_le_right _ _))
    rwa [ENNReal.toReal_div, ENNReal.toReal_ofReal hαβ.le] at h

/-- Extended-real three-regime Hölder upper bound for `1 ≤ α ≤ 1 / β` (`0 < (β : ℝ) ≤ 1`). -/
theorem parabolicHausdorffDim_graphOn_holder_le_of_one_le_inv {d : ℕ} {C β : ℝ≥0}
    (hβ0 : 0 < (β : ℝ)) {f : ℝ → EuclideanSpace ℝ (Fin d)} {T : Set ℝ}
    (hf : HolderOnWith C β f T) {α : ℝ} (hα1 : 1 ≤ α) (hαinv : α ≤ 1 / (β : ℝ)) :
    parabolicHausdorffDim d α (graphOn f T) ≤
      min (min (ENNReal.ofReal α * dimH T + ENNReal.ofReal (d * (1 - α * (β : ℝ))))
          (dimH T / ENNReal.ofReal (β : ℝ)))
        (ENNReal.ofReal ((d : ℝ) + α)) := by
  have hα0 : 0 < α := zero_lt_one.trans_le hα1
  have hαβ : α * (β : ℝ) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hαinv hβ0.le
    rwa [one_div_mul_cancel hβ0.ne'] at h
  have hβα : (β : ℝ) ≤ 1 / α := (le_div_iff₀' hα0).2 hαβ
  have hT_top : dimH T ≠ ⊤ := (Real.dimH_lt_top T).ne
  refine le_min (le_min ?_ ?_) (parabolicHausdorffDim_le_add_of_one_le hα1 _)
  · have hsub := parabolicHausdorffDim_graphOn_holder_subdiv_le hf hα0 hβα
    rw [max_eq_left hα1, max_eq_right (div_le_one_of_le₀ hα1 hα0.le),
      ENNReal.ofReal_add (mul_nonneg hα0.le ENNReal.toReal_nonneg)
        (mul_nonneg (Nat.cast_nonneg d) (sub_nonneg.2 hαβ)),
      ENNReal.ofReal_mul hα0.le, ENNReal.ofReal_toReal hT_top] at hsub
    exact hsub
  · have hsing := parabolicHausdorffDim_graphOn_holder_single_le hβ0 hf hα0 hαβ
    rw [min_eq_right hα1, one_mul] at hsing
    refine hsing.trans_eq ?_
    rw [← ENNReal.ofReal_toReal hT_top, ← ENNReal.ofReal_div_of_pos hβ0,
      ENNReal.ofReal_toReal hT_top]

/-- Real-valued three-regime Hölder upper bound for `1 ≤ α ≤ 1 / β` (`0 < (β : ℝ) ≤ 1`). -/
theorem toReal_parabolicHausdorffDim_graphOn_holder_le_of_one_le_inv {d : ℕ} {C β : ℝ≥0}
    (hβ0 : 0 < (β : ℝ)) {f : ℝ → EuclideanSpace ℝ (Fin d)} {T : Set ℝ}
    (hf : HolderOnWith C β f T) {α : ℝ} (hα1 : 1 ≤ α) (hαinv : α ≤ 1 / (β : ℝ)) :
    (parabolicHausdorffDim d α (graphOn f T)).toReal ≤
      min (min (α * (dimH T).toReal + d * (1 - α * (β : ℝ))) ((dimH T).toReal / (β : ℝ)))
        ((d : ℝ) + α) := by
  have hα0 : 0 < α := zero_lt_one.trans_le hα1
  have hT_top : dimH T ≠ ⊤ := (Real.dimH_lt_top T).ne
  have h1 := parabolicHausdorffDim_graphOn_holder_le_of_one_le_inv hβ0 hf hα1 hαinv
  have hαβ : α * (β : ℝ) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hαinv hβ0.le
    rwa [one_div_mul_cancel hβ0.ne'] at h
  have hmul_top : ENNReal.ofReal α * dimH T ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT_top
  refine le_min (le_min ?_ ?_) (toReal_parabolicHausdorffDim_le_add_of_one_le hα1 _)
  · have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hmul_top, ENNReal.ofReal_ne_top⟩)
      ((h1.trans (min_le_left _ _)).trans (min_le_left _ _))
    rwa [ENNReal.toReal_add hmul_top ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hα0.le,
      ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg d) (sub_nonneg.2 hαβ))] at h
  · have hdiv_top : dimH T / ENNReal.ofReal (β : ℝ) ≠ ⊤ :=
      ENNReal.div_ne_top hT_top (ENNReal.ofReal_pos.2 hβ0).ne'
    have h := ENNReal.toReal_mono hdiv_top ((h1.trans (min_le_left _ _)).trans (min_le_right _ _))
    rwa [ENNReal.toReal_div, ENNReal.toReal_ofReal hβ0.le] at h

/-- Extended-real three-regime Hölder upper bound for `1 / β ≤ α` (`0 < (β : ℝ) ≤ 1`). -/
theorem parabolicHausdorffDim_graphOn_holder_le_of_inv_le {d : ℕ} {C β : ℝ≥0}
    (hβ0 : 0 < (β : ℝ)) (hβ1 : (β : ℝ) ≤ 1) {f : ℝ → EuclideanSpace ℝ (Fin d)} {T : Set ℝ}
    (hf : HolderOnWith C β f T) {α : ℝ} (hinv : 1 / (β : ℝ) ≤ α) :
    parabolicHausdorffDim d α (graphOn f T) ≤
      min (ENNReal.ofReal α * dimH T) (ENNReal.ofReal ((d : ℝ) + α)) := by
  have hα1 : 1 ≤ α := ((one_le_div hβ0).2 hβ1).trans hinv
  have hα0 : 0 < α := zero_lt_one.trans_le hα1
  have hT_top : dimH T ≠ ⊤ := (Real.dimH_lt_top T).ne
  refine le_min ?_ (parabolicHausdorffDim_le_add_of_one_le hα1 _)
  have h := parabolicHausdorffDim_graphOn_holder_inv_le hβ0 hβ1 hf hinv
  rwa [ENNReal.ofReal_mul hα0.le, ENNReal.ofReal_toReal hT_top] at h

/-- Real-valued three-regime Hölder upper bound for `1 / β ≤ α` (`0 < (β : ℝ) ≤ 1`). -/
theorem toReal_parabolicHausdorffDim_graphOn_holder_le_of_inv_le {d : ℕ} {C β : ℝ≥0}
    (hβ0 : 0 < (β : ℝ)) (hβ1 : (β : ℝ) ≤ 1) {f : ℝ → EuclideanSpace ℝ (Fin d)} {T : Set ℝ}
    (hf : HolderOnWith C β f T) {α : ℝ} (hinv : 1 / (β : ℝ) ≤ α) :
    (parabolicHausdorffDim d α (graphOn f T)).toReal ≤ min (α * (dimH T).toReal) ((d : ℝ) + α) := by
  have hα1 : 1 ≤ α := ((one_le_div hβ0).2 hβ1).trans hinv
  have hα0 : 0 < α := zero_lt_one.trans_le hα1
  have hT_top : dimH T ≠ ⊤ := (Real.dimH_lt_top T).ne
  refine le_min ?_ (toReal_parabolicHausdorffDim_le_add_of_one_le hα1 _)
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT_top)
    ((parabolicHausdorffDim_graphOn_holder_le_of_inv_le hβ0 hβ1 hf hinv).trans (min_le_left _ _))
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hα0.le] at h

/-! ### Real-Exponent Wrappers and `α = 2` Specializations -/

/-- Real-exponent wrapper for `toReal_parabolicHausdorffDim_graphOn_holder_le_of_le_one`. -/
theorem toReal_parabolicHausdorffDim_graphOn_holder_le_of_le_one_real {d : ℕ} {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) {f : ℝ → EuclideanSpace ℝ (Fin d)} {T : Set ℝ}
    (hf : ∃ C : ℝ≥0, HolderOnWith C (Real.toNNReal β) f T) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) :
    (parabolicHausdorffDim d α (graphOn f T)).toReal ≤
      min (min ((dimH T).toReal + d * (1 / α - β)) ((dimH T).toReal / (α * β)))
        ((d : ℝ) / α + 1) := by
  obtain ⟨C, hC⟩ := hf
  have hβ_coe : ((Real.toNNReal β : ℝ≥0) : ℝ) = β := Real.coe_toNNReal β hβ0.le
  simpa [hβ_coe] using toReal_parabolicHausdorffDim_graphOn_holder_le_of_le_one
    (hβ_coe.symm ▸ hβ0) (hβ_coe.symm ▸ hβ1) hC hα0 hα1

/-- Real-exponent wrapper for `toReal_parabolicHausdorffDim_graphOn_holder_le_of_one_le_inv`. -/
theorem toReal_parabolicHausdorffDim_graphOn_holder_le_of_one_le_inv_real {d : ℕ} {β : ℝ}
    (hβ0 : 0 < β) {f : ℝ → EuclideanSpace ℝ (Fin d)} {T : Set ℝ}
    (hf : ∃ C : ℝ≥0, HolderOnWith C (Real.toNNReal β) f T) {α : ℝ} (hα1 : 1 ≤ α)
    (hαinv : α ≤ 1 / β) :
    (parabolicHausdorffDim d α (graphOn f T)).toReal ≤
      min (min (α * (dimH T).toReal + d * (1 - α * β)) ((dimH T).toReal / β)) ((d : ℝ) + α) := by
  obtain ⟨C, hC⟩ := hf
  have hβ_coe : ((Real.toNNReal β : ℝ≥0) : ℝ) = β := Real.coe_toNNReal β hβ0.le
  simpa [hβ_coe] using toReal_parabolicHausdorffDim_graphOn_holder_le_of_one_le_inv
    (hβ_coe.symm ▸ hβ0) hC hα1 (hβ_coe.symm ▸ hαinv)

/-- Real-exponent wrapper for `toReal_parabolicHausdorffDim_graphOn_holder_le_of_inv_le`. -/
theorem toReal_parabolicHausdorffDim_graphOn_holder_le_of_inv_le_real {d : ℕ} {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) {f : ℝ → EuclideanSpace ℝ (Fin d)} {T : Set ℝ}
    (hf : ∃ C : ℝ≥0, HolderOnWith C (Real.toNNReal β) f T) {α : ℝ} (hinv : 1 / β ≤ α) :
    (parabolicHausdorffDim d α (graphOn f T)).toReal ≤ min (α * (dimH T).toReal) ((d : ℝ) + α) := by
  obtain ⟨C, hC⟩ := hf
  have hβ_coe : ((Real.toNNReal β : ℝ≥0) : ℝ) = β := Real.coe_toNNReal β hβ0.le
  simpa [hβ_coe] using toReal_parabolicHausdorffDim_graphOn_holder_le_of_inv_le
    (hβ_coe.symm ▸ hβ0) (hβ_coe.symm ▸ hβ1) hC (hβ_coe.symm ▸ hinv)

/-- Specialization at `α = 2` for `β ≤ min ((dimH T).toReal / d) (1 / 2)`:
`(parabolicHausdorffDim d 2 (graphOn f T)).toReal ≤ min (2 * (dimH T).toReal + d * (1 - 2 * β))`
`((d : ℝ) + 2)`. -/
theorem toReal_parabolicHausdorffDim_two_graphOn_holder_le_low {d : ℕ} {C β : ℝ≥0}
    (hβ0 : 0 < (β : ℝ)) {f : ℝ → EuclideanSpace ℝ (Fin d)} {T : Set ℝ}
    (hf : HolderOnWith C β f T) (hβ_le : (β : ℝ) ≤ min ((dimH T).toReal / d) (1 / 2)) :
    (parabolicHausdorffDim d 2 (graphOn f T)).toReal ≤
      min (2 * (dimH T).toReal + d * (1 - 2 * (β : ℝ))) ((d : ℝ) + 2) := by
  have h2inv : (2 : ℝ) ≤ 1 / (β : ℝ) :=
    (le_div_iff₀ hβ0).2 (by linarith [hβ_le.trans (min_le_right _ _)])
  have h := toReal_parabolicHausdorffDim_graphOn_holder_le_of_one_le_inv hβ0 hf one_le_two h2inv
  exact h.trans (min_le_min_right _ (min_le_left _ _))

/-- Specialization at `α = 2` for `(dimH T).toReal / d ≤ β` and `β ≤ 1 / 2` (`[NeZero d]`):
`(parabolicHausdorffDim d 2 (graphOn f T)).toReal ≤ (dimH T).toReal / β`. -/
theorem toReal_parabolicHausdorffDim_two_graphOn_holder_le_mid {d : ℕ} [NeZero d] {C β : ℝ≥0}
    (hβ0 : 0 < (β : ℝ)) {f : ℝ → EuclideanSpace ℝ (Fin d)} {T : Set ℝ}
    (hf : HolderOnWith C β f T) (hβ_ge : (dimH T).toReal / d ≤ (β : ℝ))
    (hβ_le : (β : ℝ) ≤ 1 / 2) :
    (parabolicHausdorffDim d 2 (graphOn f T)).toReal ≤ (dimH T).toReal / (β : ℝ) := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.2 (NeZero.pos d)
  have hdim_le : (dimH T).toReal ≤ (d : ℝ) * (β : ℝ) :=
    ((div_le_iff₀ hd_pos).1 hβ_ge).trans_eq (mul_comm _ _)
  have hbranch : (dimH T).toReal / (β : ℝ) ≤ 2 * (dimH T).toReal + d * (1 - 2 * (β : ℝ)) := by
    rw [div_le_iff₀ hβ0]
    nlinarith [sq_nonneg (2 * (β : ℝ) - 1), hdim_le, hβ_le]
  have h2inv : (2 : ℝ) ≤ 1 / (β : ℝ) := (le_div_iff₀ hβ0).2 (by linarith)
  have h := toReal_parabolicHausdorffDim_graphOn_holder_le_of_one_le_inv hβ0 hf one_le_two h2inv
  rw [min_eq_right hbranch] at h
  exact h.trans (min_le_left _ _)

/-- Specialization at `α = 2` for `1 / 2 ≤ β ≤ 1` (`[NeZero d]`):
`(parabolicHausdorffDim d 2 (graphOn f T)).toReal ≤ 2 * (dimH T).toReal`. -/
theorem toReal_parabolicHausdorffDim_two_graphOn_holder_le_high {d : ℕ} [NeZero d] {C β : ℝ≥0}
    (hβ0 : 0 < (β : ℝ)) (hβ1 : (β : ℝ) ≤ 1) {f : ℝ → EuclideanSpace ℝ (Fin d)} {T : Set ℝ}
    (hf : HolderOnWith C β f T) (hβ_ge : 1 / 2 ≤ (β : ℝ)) :
    (parabolicHausdorffDim d 2 (graphOn f T)).toReal ≤ 2 * (dimH T).toReal := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.pos d
  have hT_le_one : dimH T ≤ 1 :=
    (dimH_mono (subset_univ T)).trans_eq
      (by rw [Real.dimH_univ_eq_finrank, Module.finrank_self, Nat.cast_one])
  have hT1 : (dimH T).toReal ≤ 1 := by
    have h := ENNReal.toReal_mono ENNReal.one_ne_top hT_le_one
    simpa using h
  have hinv2 : 1 / (β : ℝ) ≤ 2 := (div_le_iff₀ hβ0).2 (by linarith)
  have h := toReal_parabolicHausdorffDim_graphOn_holder_le_of_inv_le hβ0 hβ1 hf hinv2
  exact h.trans ((min_eq_left (by linarith)).le)

end Papers.arxiv_2312_13800
