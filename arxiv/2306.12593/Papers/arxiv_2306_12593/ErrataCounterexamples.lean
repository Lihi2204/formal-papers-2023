module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Vander Woude, Peter Dixon, A. Pavan,
   Jamie Radcliffe, N. V. Vinodchandran, "Neighborhood Variants of the KKM Lemma, Lebesgue
   Covering Theorem, and Sperner's Lemma on the Cube", arXiv:2306.12593v1,
   https://arxiv.org/abs/2306.12593v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12593.BrunnMinkowskiLemmas
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic.Linarith

/-!
# Counterexamples and Repairs for Source Discrepancies in `arXiv:2306.12593`

This module formalizes explicit counterexamples witnessing the two genuine mathematical
discrepancies in `arXiv:2306.12593` (`2_proof.tex` and `99_appendix.tex`),
alongside verification of the corresponding corrected arguments:

1. **Missing `Y.Nonempty` hypothesis** (`outer-measure-brunn-minkowsi-bound-l-infty` at
   `2_proof.tex:16-18` and `outer-measure-brunn-minkowsi-bound` at `99_appendix.tex:283-285`):
   - `erratum_empty_set_outer_measure_bound`: for `d = 1`, `Y = (∅ : Set (Fin 1 → ℝ))`, and
     `ε = 1`, all explicitly stated hypotheses hold, yet `volume (Y + Metric.ball 0 ε) = 0`
     while `(volume Y ^ ((d : ℝ)⁻¹) + ENNReal.ofReal (2 * ε)) ^ d = 2`.
   - `erratum_empty_set_outer_measure_bound_general`: for every `d ≥ 1` and `ε > 0`, `Y = ∅`
     gives `volume (Y + Metric.ball 0 ε) = 0` while
     `(volume Y ^ ((d : ℝ)⁻¹) + ENNReal.ofReal (2 * ε)) ^ d = ENNReal.ofReal (2 * ε) ^ d > 0`.
   - `erratum_empty_set_outer_measure_bound_arbitrary_norm`: the analogous `Y = ∅` counterexample
     for an arbitrary norm and Haar measure (`99_appendix.tex:283-285`).
   (The repaired statements with `Y.Nonempty` are `outer_measure_brunn_minkowski_bound_repaired`
   and `outer_measure_brunn_minkowski_bound_linfty_repaired` in `BrunnMinkowskiLemmas.lean`.)

2. **Convex vs. concave error in `brunn-minkowski-bound-lemma`** (`99_appendix.tex:191, 209`):
   - `erratum_convex_endpoints_not_nonneg`: the quadratic `g(x) = x * (x - 1)` is convex on
     `[0, 1]` and nonnegative at `0` and `1`, yet `g (1 / 2) = -1 / 4 < 0`, refuting the claimed
     deduction from convexity and endpoint nonnegativity.
   - `erratum_brunn_minkowski_aux_not_convex`: for `d = 2, α = 1`, the paper's auxiliary function
     `bmAux x = (x ^ (1 / 2 : ℝ) + 1) ^ 2 - x * (1 + 1) ^ 2` fails to be convex on `[0, 1]`
     because `bmAux (1 / 4) = 5 / 4 > 3 / 4 = (3 / 4) * bmAux 0 + (1 / 4) * bmAux 1`.
   - `erratum_brunn_minkowski_aux_concave` and `erratum_brunn_minkowski_aux_nonneg`: once
     "convex" is corrected to "concave", `bmAux` is indeed concave on `[0, 1]`, and concavity
     together with endpoint nonnegativity yields `0 ≤ bmAux x` on `[0, 1]`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2306_12593

open MeasureTheory Set
open scoped ENNReal Pointwise

/-! ### Erratum 1: Missing `Y.Nonempty` Hypothesis in Outer-Measure Bounds -/

/-- **General counterexample to `outer-measure-brunn-minkowsi-bound-l-infty` (`2_proof.tex:16-18`)
without `Y.Nonempty`**: for every `d ≥ 1` and `ε > 0`, taking `Y = (∅ : Set (Fin d → ℝ))`
yields `volume (Y + Metric.ball (0 : Fin d → ℝ) ε) = 0`, whereas the claimed lower bound equals
`ENNReal.ofReal (2 * ε) ^ d > 0` and therefore fails to be `≤ 0`.
(The source implicitly requires `Y.Nonempty`, as assumed by the generalized Brunn–Minkowski
inequality at `99_appendix.tex:271` and repaired in
`outer_measure_brunn_minkowski_bound_linfty_repaired`.) -/
theorem erratum_empty_set_outer_measure_bound_general {d : ℕ} (hd : 1 ≤ d) {ε : ℝ}
    (hε : 0 < ε) :
    let Y : Set (Fin d → ℝ) := ∅
    volume (Y + Metric.ball (0 : Fin d → ℝ) ε) = 0 ∧
      (volume Y ^ ((d : ℝ)⁻¹) + ENNReal.ofReal (2 * ε)) ^ d = ENNReal.ofReal (2 * ε) ^ d ∧
      0 < (volume Y ^ ((d : ℝ)⁻¹) + ENNReal.ofReal (2 * ε)) ^ d ∧
      ¬ ((volume Y ^ ((d : ℝ)⁻¹) + ENNReal.ofReal (2 * ε)) ^ d ≤
        volume (Y + Metric.ball (0 : Fin d → ℝ) ε)) := by
  dsimp only
  have hL : volume ((∅ : Set (Fin d → ℝ)) + Metric.ball (0 : Fin d → ℝ) ε) = 0 := by
    rw [Set.empty_add, measure_empty]
  have hd_pos : (0 : ℝ) < (d : ℝ)⁻¹ := by
    positivity
  have hrpow : (volume (∅ : Set (Fin d → ℝ))) ^ ((d : ℝ)⁻¹) = 0 := by
    rw [measure_empty, ENNReal.zero_rpow_of_pos hd_pos]
  have hR_eq :
      (volume (∅ : Set (Fin d → ℝ)) ^ ((d : ℝ)⁻¹) + ENNReal.ofReal (2 * ε)) ^ d =
        ENNReal.ofReal (2 * ε) ^ d := by
    rw [hrpow, zero_add]
  have h_pos_base : 0 < ENNReal.ofReal (2 * ε) := ENNReal.ofReal_pos.mpr (by linarith)
  have hR_pos :
      0 < (volume (∅ : Set (Fin d → ℝ)) ^ ((d : ℝ)⁻¹) + ENNReal.ofReal (2 * ε)) ^ d := by
    rw [hR_eq]
    exact ENNReal.pow_pos h_pos_base d
  refine ⟨hL, hR_eq, hR_pos, ?_⟩
  rw [hL]
  exact not_le_of_gt hR_pos

/-- **Explicit counterexample (`d = 1`, `Y = ∅`, `ε = 1`) to
`outer-measure-brunn-minkowsi-bound-l-infty` (`2_proof.tex:16-18`) and
`outer-measure-brunn-minkowsi-bound` (`99_appendix.tex:283-285`)**:
all explicitly stated hypotheses (`1 ≤ d` and `0 < ε`) hold, yet
`volume (Y + Metric.ball (0 : Fin 1 → ℝ) ε) = 0` while
`(volume Y ^ ((d : ℝ)⁻¹) + ENNReal.ofReal (2 * ε)) ^ d = 2`. -/
theorem erratum_empty_set_outer_measure_bound :
    let d : ℕ := 1
    let Y : Set (Fin 1 → ℝ) := ∅
    let ε : ℝ := 1
    1 ≤ d ∧ 0 < ε ∧
      volume (Y + Metric.ball (0 : Fin 1 → ℝ) ε) = 0 ∧
      (volume Y ^ ((d : ℝ)⁻¹) + ENNReal.ofReal (2 * ε)) ^ d = 2 ∧
      ¬ ((volume Y ^ ((d : ℝ)⁻¹) + ENNReal.ofReal (2 * ε)) ^ d ≤
        volume (Y + Metric.ball (0 : Fin 1 → ℝ) ε)) := by
  have hgen := erratum_empty_set_outer_measure_bound_general (d := 1) (le_refl 1) zero_lt_one
  obtain ⟨hL, hR_eq, _, hnot⟩ := hgen
  have hval : ENNReal.ofReal (2 * (1 : ℝ)) ^ (1 : ℕ) = 2 := by
    simp
  refine ⟨le_refl 1, zero_lt_one, hL, ?_, hnot⟩
  rw [hR_eq, hval]

/-- **Arbitrary-norm counterexample to `outer-measure-brunn-minkowsi-bound`
(`99_appendix.tex:283-285`) without `Y.Nonempty`**:
in any finite-dimensional real normed space `E` of positive dimension equipped with an additive
Haar measure `μ`, taking `Y = (∅ : Set E)` and any `ε > 0` gives `μ (Y + Metric.ball 0 ε) = 0`
while the claimed lower bound is strictly positive. -/
theorem erratum_empty_set_outer_measure_bound_arbitrary_norm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (hn : Module.finrank ℝ E ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    let Y : Set E := ∅
    let d : ℕ := Module.finrank ℝ E
    μ (Y + Metric.ball (0 : E) ε) = 0 ∧
      0 < (μ Y ^ ((d : ℝ)⁻¹) + ENNReal.ofReal ε * μ (Metric.ball (0 : E) 1) ^ ((d : ℝ)⁻¹)) ^ d ∧
      ¬ ((μ Y ^ ((d : ℝ)⁻¹) + ENNReal.ofReal ε * μ (Metric.ball (0 : E) 1) ^ ((d : ℝ)⁻¹)) ^ d ≤
        μ (Y + Metric.ball (0 : E) ε)) := by
  dsimp only
  set d : ℕ := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < (d : ℝ)⁻¹ := by
    have : 0 < d := Nat.pos_of_ne_zero hn
    positivity
  have hL : μ ((∅ : Set E) + Metric.ball (0 : E) ε) = 0 := by
    rw [Set.empty_add, measure_empty]
  have hμY : μ (∅ : Set E) ^ ((d : ℝ)⁻¹) = 0 := by
    rw [measure_empty, ENNReal.zero_rpow_of_pos hd_pos]
  have hball_pos : 0 < μ (Metric.ball (0 : E) 1) :=
    Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr zero_lt_one)
  have hrpow_pos : 0 < μ (Metric.ball (0 : E) 1) ^ ((d : ℝ)⁻¹) :=
    ENNReal.rpow_pos hball_pos (measure_ball_lt_top : μ (Metric.ball 0 1) < ∞).ne
  have hε_pos : 0 < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  have hR_pos :
      0 < (μ (∅ : Set E) ^ ((d : ℝ)⁻¹) +
        ENNReal.ofReal ε * μ (Metric.ball (0 : E) 1) ^ ((d : ℝ)⁻¹)) ^ d := by
    rw [hμY, zero_add]
    exact ENNReal.pow_pos (ENNReal.mul_pos hε_pos.ne' hrpow_pos.ne') d
  refine ⟨hL, hR_pos, ?_⟩
  rw [hL]
  exact not_le_of_gt hR_pos

/-! ### Erratum 2: Convex vs. Concave Error in `brunn-minkowski-bound-lemma` -/

/-- **Counterexample to the convexity-and-endpoints deduction (`99_appendix.tex:191, 209`)**:
the quadratic `g(x) = x * (x - 1)` is convex on `[0, 1]` and satisfies `0 ≤ g 0` and `0 ≤ g 1`,
yet `g (1 / 2) < 0`. Thus convexity plus endpoint nonnegativity on `[0, 1]` does not imply
nonnegativity on `[0, 1]`. -/
theorem erratum_convex_endpoints_not_nonneg :
    let g : ℝ → ℝ := fun x ↦ x * (x - 1)
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) g ∧ 0 ≤ g 0 ∧ 0 ≤ g 1 ∧ g (1 / 2) < 0 := by
  dsimp only
  have hsq : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ x ^ 2) :=
    (even_two.convexOn_pow).subset (Set.subset_univ _) (convex_Icc 0 1)
  have hlin : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ -x) :=
    (-LinearMap.id : ℝ →ₗ[ℝ] ℝ).convexOn (convex_Icc 0 1)
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ x * (x - 1)) := by
    refine (hsq.add hlin).congr fun x _ ↦ ?_
    dsimp only [Pi.add_apply]
    ring
  refine ⟨hconv, ?_, ?_, ?_⟩ <;> norm_num

/-- Existential form of `erratum_convex_endpoints_not_nonneg`: there exists a convex function on
`[0, 1]` that is nonnegative at both endpoints `0` and `1` and strictly negative at an interior
point of `[0, 1]`. -/
theorem erratum_exists_convex_endpoints_not_nonneg :
    ∃ g : ℝ → ℝ, ConvexOn ℝ (Set.Icc (0 : ℝ) 1) g ∧ 0 ≤ g 0 ∧ 0 ≤ g 1 ∧
      ∃ x ∈ Set.Icc (0 : ℝ) 1, g x < 0 := by
  obtain ⟨hconv, h0, h1, hhalf⟩ := erratum_convex_endpoints_not_nonneg
  exact ⟨fun x ↦ x * (x - 1), hconv, h0, h1, 1 / 2, by constructor <;> norm_num, hhalf⟩

/-- Auxiliary function `f(x) = (x ^ (1 / d) + α) ^ d - x * (1 + α) ^ d` from the proof of
`brunn-minkowski-bound-lemma` (`99_appendix.tex:189`), specialized to `d = 2` and `α = 1`. -/
noncomputable def bmAux (x : ℝ) : ℝ :=
  (x ^ (1 / 2 : ℝ) + 1) ^ 2 - x * (1 + 1) ^ 2

/-- Unfolding identity for `bmAux`. -/
theorem bmAux_def :
    bmAux = fun x : ℝ ↦ (x ^ (1 / 2 : ℝ) + 1) ^ 2 - x * (1 + 1) ^ 2 := by
  funext x
  rw [bmAux]

/-- Pointwise evaluation formula for `bmAux`. -/
@[simp]
theorem bmAux_apply (x : ℝ) :
    bmAux x = (x ^ (1 / 2 : ℝ) + 1) ^ 2 - x * (1 + 1) ^ 2 := by
  rw [bmAux]

/-- Evaluation of `bmAux` at `x = 0`: `bmAux 0 = 1`. -/
theorem bmAux_zero : bmAux 0 = 1 := by
  rw [bmAux_apply, Real.zero_rpow (by norm_num)]
  norm_num

/-- Evaluation of `bmAux` at `x = 1`: `bmAux 1 = 0`. -/
theorem bmAux_one : bmAux 1 = 0 := by
  rw [bmAux_apply, Real.one_rpow]
  norm_num

/-- Evaluation of `bmAux` at `x = 1 / 4`: `bmAux (1 / 4) = 5 / 4`. -/
theorem bmAux_quarter : bmAux (1 / 4) = 5 / 4 := by
  have hsqrt : ((1 / 4 : ℝ) ^ (1 / 2 : ℝ)) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [bmAux_apply, hsqrt]
  norm_num

/-- **Counterexample showing `bmAux` is NOT convex on `[0, 1]` (`99_appendix.tex:191, 209`)**:
the points `0, 1, 1 / 4 ∈ Set.Icc (0 : ℝ) 1` satisfy `(3 / 4) • 0 + (1 / 4) • 1 = 1 / 4`, yet
`bmAux (1 / 4) = 5 / 4 > 3 / 4 = (3 / 4) * bmAux 0 + (1 / 4) * bmAux 1`. -/
theorem erratum_brunn_minkowski_aux_not_convex :
    ¬ ConvexOn ℝ (Set.Icc (0 : ℝ) 1) bmAux := by
  intro hconv
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hineq := hconv.2 h0 h1 (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (3 / 4 : ℝ) + 1 / 4 = 1)
  have hpt : (3 / 4 : ℝ) • (0 : ℝ) + (1 / 4 : ℝ) • (1 : ℝ) = 1 / 4 := by
    simp only [smul_eq_mul]
    norm_num
  rw [hpt, bmAux_quarter, bmAux_zero, bmAux_one] at hineq
  simp only [smul_eq_mul] at hineq
  linarith

/-- **Corrected concavity property (`99_appendix.tex:191, 209`)**:
`bmAux` is concave on `Set.Icc (0 : ℝ) 1` (because for `x ≥ 0`,
`bmAux x = 2 * x ^ (1 / 2 : ℝ) - 3 * x + 1` is the sum of a concave fractional power and an
affine function). -/
theorem erratum_brunn_minkowski_aux_concave :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) bmAux := by
  have hrpow : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) :=
    (Real.concaveOn_rpow (by norm_num) (by norm_num)).subset Set.Icc_subset_Ici_self
      (convex_Icc 0 1)
  have hlin : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) ((-3 : ℝ) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) :=
    ((-3 : ℝ) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).concaveOn (convex_Icc 0 1)
  have hsum : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1)
      (((fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) + (fun x : ℝ ↦ x ^ (1 / 2 : ℝ))) +
        ⇑((-3 : ℝ) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) + fun _ ↦ (1 : ℝ)) :=
    ((hrpow.add hrpow).add hlin).add_const 1
  refine hsum.congr fun x hx ↦ ?_
  have hx0 : 0 ≤ x := hx.1
  have hsq : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]
    norm_num
  simp only [Pi.add_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, bmAux_apply]
  linear_combination -hsq

/-- **Corrected nonnegativity argument (`99_appendix.tex:191, 209`)**:
combining `erratum_brunn_minkowski_aux_concave` with endpoint nonnegativity `0 ≤ bmAux 0` and
`0 ≤ bmAux 1` validly proves `∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ bmAux x`. -/
theorem erratum_brunn_minkowski_aux_nonneg :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ bmAux x := by
  intro x hx
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hconc := erratum_brunn_minkowski_aux_concave.2 h0 h1 (sub_nonneg.mpr hx.2) hx.1
    (sub_add_cancel 1 x)
  have hpt : (1 - x) • (0 : ℝ) + x • (1 : ℝ) = x := by
    simp only [smul_eq_mul]
    ring
  rw [hpt, bmAux_zero, bmAux_one] at hconc
  simp only [smul_eq_mul] at hconc
  linarith [hx.2]

end Papers.arxiv_2306_12593
