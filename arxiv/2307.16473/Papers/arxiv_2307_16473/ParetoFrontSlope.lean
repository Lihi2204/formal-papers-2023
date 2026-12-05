module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Makoto Ohsaki, Saku Aoyagi, Kazuki Hayashi,
   "Multiobjective optimization approach to shape and topology optimization of plane trusses
   with various aspect ratios", arXiv:2307.16473, https://arxiv.org/abs/2307.16473v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Basic
public import PaperLib.Optimization.Multiobjective.ProperEfficiency
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pareto Front Secant Slopes and Aspect-Ratio Weight Brackets

This module formalizes the planar Pareto front slope analysis and weight-ratio estimation method
from Section 4 of `FDM.tex` under standard Lean axioms:

- **Planar objective embedding and aspect-ratio estimation**: `pairToObj` maps `(F_x, F_y)` pairs
  to `Fin 2 → ℝ`, and `aspectRatioFromWeights` computes `r = √(μ_x / μ_y)` from directional
  scalarization weights `(μ_x, μ_y)`.
- **Ordered Pareto fronts and secant slopes**: `IsOrderedParetoFront` models an indexed sequence
  `S : Fin N → ℝ × ℝ` of Pareto-efficient solutions ordered by strictly increasing first
  coordinate `F_x`, yielding strict anti-monotonicity of `F_y` (`strictAnti_snd`) and strict
  negativity of every secant slope `paretoSlope S i < 0` (`paretoSlope_neg`).
- **Discrete convexity and supporting-hyperplane brackets**: `IsDiscreteConvexParetoFront`
  requires nondecreasing secant slopes `β_i ≤ β_{i+1}` along the ordered front. Whenever
  `-β_{i+1} ≤ μ_x / μ_y ≤ -β_i` with `0 < μ_y`, we prove `0 < μ_x`, bracket the aspect ratio
  `aspectRatioFromWeights μ_x μ_y ∈ [√(-β_{i+1}), √(-β_i)]`, prove that `S_i` minimizes the
  linear weighted sum `Multiobjective.weightedObj ![μ_x, μ_y] (fun k ↦ pairToObj (S k))` over
  `Set.univ`, and deduce Pareto efficiency and Geoffrion proper efficiency.
- **Sign-reversal counterexample**: `benchmarkParetoFront` (`![(1, 4), (2, 2), (4, 1)]`)
  witnesses that `β_1 = -2` and `β_2 = -1/2` are both negative so no nonnegative weight ratio
  `μ_x / μ_y ≥ 0` lies between `β_2` and `β_1`, whereas the negated bracket `[1/2, 2]` contains
  `μ_x / μ_y = 1` (`r = 1`), which minimizes the weighted objective at `(2, 2)`.

## Main declarations

- `Papers.arxiv_2307_16473.pairToObj`, `Papers.arxiv_2307_16473.aspectRatioFromWeights`,
  `Papers.arxiv_2307_16473.paretoSlope`.
- `Papers.arxiv_2307_16473.IsOrderedParetoFront`,
  `Papers.arxiv_2307_16473.IsOrderedParetoFront.strictMono_fst`,
  `Papers.arxiv_2307_16473.IsOrderedParetoFront.strictAnti_snd`,
  `Papers.arxiv_2307_16473.paretoSlope_neg`.
- `Papers.arxiv_2307_16473.IsDiscreteConvexParetoFront`,
  `Papers.arxiv_2307_16473.aspectRatioFromWeights_mem_Icc_of_paretoSlope_bracket`,
  `Papers.arxiv_2307_16473.isMinOn_weighted_of_paretoSlope_bracket`,
  `Papers.arxiv_2307_16473.isGeoffrionProperlyEfficient_of_paretoSlope_bracket`.
- `Papers.arxiv_2307_16473.benchmarkParetoFront`,
  `Papers.arxiv_2307_16473.errata_paretoSlope_sign_counterexample`.

## Source correspondence

Formalizes the Pareto front tangent/secant slope weight-estimation procedure in Section 4 of
`FDM.tex`.

## Formalization Notes

In Section 4 of `FDM.tex` (`arXiv:2307.16473`), the text states that
for the `i`th Pareto optimal solution ordered by increasing `F_x`, the weight ratio
`μ_{xi} / μ_{yi}` is chosen from the range between `β_{i+1}` and `β_i` to estimate
`r_i = √(μ_{xi} / μ_{yi})`.
Because Pareto efficiency forces `F_y` to strictly decrease as `F_x` strictly increases, every
secant slope `β_i` is strictly negative, so no nonnegative weight ratio `μ_{xi} / μ_{yi} ≥ 0` can
lie between `β_{i+1}` and `β_i`. The supporting-hyperplane normal condition requires negating the
slopes to `[-β_{i+1}, -β_i]`, as proved in `isMinOn_weighted_of_paretoSlope_bracket` and
demonstrated on `benchmarkParetoFront` in `errata_paretoSlope_sign_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2307_16473

/-! ### Planar objective embedding and aspect-ratio estimation -/

section PlanarObjectiveAndAspectRatio

/-- Embed a planar objective vector `(F_x, F_y) : ℝ × ℝ` into `Fin 2 → ℝ`. -/
def pairToObj (p : ℝ × ℝ) : Fin 2 → ℝ := ![p.1, p.2]

/-- Definitional equality for `pairToObj`. -/
theorem pairToObj_def (p : ℝ × ℝ) : pairToObj p = ![p.1, p.2] := rfl

/-- First coordinate evaluation of `pairToObj`. -/
@[simp, grind =]
theorem pairToObj_zero (p : ℝ × ℝ) : pairToObj p 0 = p.1 := rfl

/-- Second coordinate evaluation of `pairToObj`. -/
@[simp, grind =]
theorem pairToObj_one (p : ℝ × ℝ) : pairToObj p 1 = p.2 := rfl

/-- Characterization of `Multiobjective.StronglyDominates` on embedded planar objectives. -/
theorem stronglyDominates_pairToObj_iff (p q : ℝ × ℝ) :
    Multiobjective.StronglyDominates (pairToObj p) (pairToObj q) ↔ p.1 < q.1 ∧ p.2 < q.2 := by
  rw [Multiobjective.stronglyDominates_fin_two, pairToObj_zero, pairToObj_zero,
    pairToObj_one, pairToObj_one]

/-- Estimated aspect ratio `r = √(μ_x / μ_y)` from directional scalarization weights. -/
noncomputable def aspectRatioFromWeights (μx μy : ℝ) : ℝ := Real.sqrt (μx / μy)

/-- Definitional equality for `aspectRatioFromWeights`. -/
theorem aspectRatioFromWeights_def (μx μy : ℝ) :
    aspectRatioFromWeights μx μy = Real.sqrt (μx / μy) := rfl

/-- Evaluation lemma for `aspectRatioFromWeights`. -/
@[simp, grind =]
theorem aspectRatioFromWeights_apply (μx μy : ℝ) :
    aspectRatioFromWeights μx μy = Real.sqrt (μx / μy) := rfl

/-- Nonnegativity of `aspectRatioFromWeights`. -/
theorem aspectRatioFromWeights_nonneg (μx μy : ℝ) : 0 ≤ aspectRatioFromWeights μx μy :=
  Real.sqrt_nonneg _

/-- Squaring `aspectRatioFromWeights μx μy` recovers `μx / μy` when `0 ≤ μx` and `0 < μy`. -/
theorem aspectRatioFromWeights_sq {μx μy : ℝ} (hx : 0 ≤ μx) (hy : 0 < μy) :
    aspectRatioFromWeights μx μy ^ 2 = μx / μy :=
  Real.sq_sqrt (div_nonneg hx hy.le)

/-- Strict positivity of `aspectRatioFromWeights μx μy` when `0 < μx` and `0 < μy`. -/
theorem aspectRatioFromWeights_pos {μx μy : ℝ} (hx : 0 < μx) (hy : 0 < μy) :
    0 < aspectRatioFromWeights μx μy :=
  Real.sqrt_pos.mpr (div_pos hx hy)

end PlanarObjectiveAndAspectRatio

/-! ### Ordered Pareto fronts and secant slopes -/

section OrderedParetoFront

/-- Secant slope `(F_{y,i} - F_{y,i-1}) / (F_{x,i} - F_{x,i-1})` connecting consecutive points
`S_{i-1}` and `S_i` along an indexed planar front `S : Fin N → ℝ × ℝ`. -/
noncomputable def paretoSlope {N : ℕ} (S : Fin N → ℝ × ℝ) (i : ℕ) (h0 : 0 < i) (hi : i < N) : ℝ :=
  ((S ⟨i, hi⟩).2 - (S ⟨i - 1, by omega⟩).2) / ((S ⟨i, hi⟩).1 - (S ⟨i - 1, by omega⟩).1)

/-- Definitional equality for `paretoSlope`. -/
theorem paretoSlope_def {N : ℕ} (S : Fin N → ℝ × ℝ) (i : ℕ) (h0 : 0 < i) (hi : i < N) :
    paretoSlope S i h0 hi =
      ((S ⟨i, hi⟩).2 - (S ⟨i - 1, by omega⟩).2) /
        ((S ⟨i, hi⟩).1 - (S ⟨i - 1, by omega⟩).1) :=
  rfl

/-- Evaluation lemma for `paretoSlope`. -/
@[simp, grind =]
theorem paretoSlope_apply {N : ℕ} (S : Fin N → ℝ × ℝ) (i : ℕ) (h0 : 0 < i) (hi : i < N) :
    paretoSlope S i h0 hi =
      ((S ⟨i, hi⟩).2 - (S ⟨i - 1, by omega⟩).2) /
        ((S ⟨i, hi⟩).1 - (S ⟨i - 1, by omega⟩).1) :=
  rfl

/-- An indexed planar Pareto front `S : Fin N → ℝ × ℝ` aligned in strictly increasing order of
the first objective `F_x` whose points are all Pareto efficient on `Set.univ`. -/
def IsOrderedParetoFront {N : ℕ} (S : Fin N → ℝ × ℝ) : Prop :=
  (∀ i (hi : i + 1 < N), (S ⟨i, by omega⟩).1 < (S ⟨i + 1, hi⟩).1) ∧
    ∀ k, Multiobjective.IsEfficient (Set.univ : Set (Fin N)) (fun m ↦ pairToObj (S m)) k

/-- Definitional equality for `IsOrderedParetoFront`. -/
theorem isOrderedParetoFront_def {N : ℕ} (S : Fin N → ℝ × ℝ) :
    IsOrderedParetoFront S =
      ((∀ i (hi : i + 1 < N), (S ⟨i, by omega⟩).1 < (S ⟨i + 1, hi⟩).1) ∧
        ∀ k, Multiobjective.IsEfficient (Set.univ : Set (Fin N)) (fun m ↦ pairToObj (S m)) k) :=
  rfl

/-- Logical characterization of `IsOrderedParetoFront`. -/
@[simp, grind =]
theorem isOrderedParetoFront_iff {N : ℕ} {S : Fin N → ℝ × ℝ} :
    IsOrderedParetoFront S ↔
      (∀ i (hi : i + 1 < N), (S ⟨i, by omega⟩).1 < (S ⟨i + 1, hi⟩).1) ∧
        ∀ k, Multiobjective.IsEfficient (Set.univ : Set (Fin N)) (fun m ↦ pairToObj (S m)) k :=
  Iff.rfl

private lemma fst_lt_of_add_pos {N : ℕ} {S : Fin N → ℝ × ℝ}
    (h1 : ∀ i (hi : i + 1 < N), (S ⟨i, by omega⟩).1 < (S ⟨i + 1, hi⟩).1) :
    ∀ d : ℕ, 0 < d → ∀ a : ℕ, (ha : a + d < N) →
      (S ⟨a, by omega⟩).1 < (S ⟨a + d, ha⟩).1 := by
  intro d hd
  induction d with
  | zero => omega
  | succ k ih =>
    intro a ha
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
    · exact h1 a ha
    · have hlt1 : (S ⟨a, by omega⟩).1 < (S ⟨a + k, by omega⟩).1 := ih hk a (by omega)
      have hlt2 : (S ⟨a + k, by omega⟩).1 < (S ⟨a + k + 1, ha⟩).1 := h1 (a + k) ha
      exact hlt1.trans hlt2

/-- Along an ordered Pareto front `S`, the first objective `F_x` is strictly increasing. -/
theorem IsOrderedParetoFront.strictMono_fst {N : ℕ} {S : Fin N → ℝ × ℝ}
    (hS : IsOrderedParetoFront S) {i j : Fin N} (hij : i < j) : (S i).1 < (S j).1 := by
  have hd : 0 < j.1 - i.1 := Nat.sub_pos_of_lt hij
  have ha : i.1 + (j.1 - i.1) < N := by omega
  have hlt : (S ⟨i.1, by omega⟩).1 < (S ⟨i.1 + (j.1 - i.1), ha⟩).1 :=
    fst_lt_of_add_pos hS.1 (j.1 - i.1) hd i.1 ha
  have hi_eq : (⟨i.1, by omega⟩ : Fin N) = i := Fin.ext rfl
  have hj_eq : (⟨i.1 + (j.1 - i.1), ha⟩ : Fin N) = j := Fin.ext (by dsimp; omega)
  rwa [hi_eq, hj_eq] at hlt

/-- Along an ordered Pareto front `S`, the second objective `F_y` is strictly decreasing. -/
theorem IsOrderedParetoFront.strictAnti_snd {N : ℕ} {S : Fin N → ℝ × ℝ}
    (hS : IsOrderedParetoFront S) {i j : Fin N} (hij : i < j) : (S j).2 < (S i).2 := by
  by_contra hle
  push Not at hle
  have hfst : (S i).1 < (S j).1 := hS.strictMono_fst hij
  have hpi : pairToObj (S i) < pairToObj (S j) := by
    refine Pi.lt_def.mpr ⟨fun k ↦ ?_, 0, hfst⟩
    fin_cases k
    · exact hfst.le
    · exact hle
  exact (hS.2 j).not_lt (Set.mem_univ i) hpi

/-- Every point on an ordered Pareto front is weakly Pareto efficient. -/
theorem IsOrderedParetoFront.isWeaklyEfficient {N : ℕ} {S : Fin N → ℝ × ℝ}
    (hS : IsOrderedParetoFront S) (k : Fin N) :
    Multiobjective.IsWeaklyEfficient (Set.univ : Set (Fin N)) (fun m ↦ pairToObj (S m)) k :=
  (hS.2 k).isWeaklyEfficient

/-- Every secant slope `paretoSlope S i h0 hi` along an ordered Pareto front is strictly
negative. -/
theorem paretoSlope_neg {N : ℕ} {S : Fin N → ℝ × ℝ} (hS : IsOrderedParetoFront S)
    (i : ℕ) (h0 : 0 < i) (hi : i < N) : paretoSlope S i h0 hi < 0 := by
  have hij : (⟨i - 1, by omega⟩ : Fin N) < ⟨i, hi⟩ := Fin.mk_lt_mk.mpr (by omega)
  have hdx : 0 < (S ⟨i, hi⟩).1 - (S ⟨i - 1, by omega⟩).1 :=
    sub_pos.mpr (hS.strictMono_fst hij)
  have hdy : (S ⟨i, hi⟩).2 - (S ⟨i - 1, by omega⟩).2 < 0 :=
    sub_neg.mpr (hS.strictAnti_snd hij)
  rw [paretoSlope_apply]
  exact div_neg_of_neg_of_pos hdy hdx

end OrderedParetoFront

/-! ### Discrete convexity and supporting-hyperplane weight brackets -/

section DiscreteConvexityAndSupportingHyperplanes

/-- Discrete convexity of an ordered planar Pareto front: consecutive secant slopes are
nondecreasing (`β_i ≤ β_{i+1}`). -/
def IsDiscreteConvexParetoFront {N : ℕ} (S : Fin N → ℝ × ℝ) : Prop :=
  IsOrderedParetoFront S ∧
    ∀ i (hi0 : 0 < i) (hi1 : i + 1 < N),
      paretoSlope S i hi0 (by omega) ≤ paretoSlope S (i + 1) (by omega) hi1

/-- Definitional equality for `IsDiscreteConvexParetoFront`. -/
theorem isDiscreteConvexParetoFront_def {N : ℕ} (S : Fin N → ℝ × ℝ) :
    IsDiscreteConvexParetoFront S =
      (IsOrderedParetoFront S ∧
        ∀ i (hi0 : 0 < i) (hi1 : i + 1 < N),
          paretoSlope S i hi0 (by omega) ≤ paretoSlope S (i + 1) (by omega) hi1) :=
  rfl

/-- Logical characterization of `IsDiscreteConvexParetoFront`. -/
@[simp, grind =]
theorem isDiscreteConvexParetoFront_iff {N : ℕ} {S : Fin N → ℝ × ℝ} :
    IsDiscreteConvexParetoFront S ↔
      IsOrderedParetoFront S ∧
        ∀ i (hi0 : 0 < i) (hi1 : i + 1 < N),
          paretoSlope S i hi0 (by omega) ≤ paretoSlope S (i + 1) (by omega) hi1 :=
  Iff.rfl

private lemma paretoSlope_congr {N : ℕ} {S : Fin N → ℝ × ℝ} {a b : ℕ} (hab : a = b)
    (ha0 : 0 < a) (haN : a < N) (hb0 : 0 < b) (hbN : b < N) :
    paretoSlope S a ha0 haN = paretoSlope S b hb0 hbN := by
  subst hab
  rfl

private lemma paretoSlope_le_of_add {N : ℕ} {S : Fin N → ℝ × ℝ}
    (hS : IsDiscreteConvexParetoFront S) :
    ∀ d a : ℕ, (ha : 0 < a) → (hb : a + d < N) →
      paretoSlope S a ha (by omega) ≤ paretoSlope S (a + d) (by omega) hb := by
  intro d
  induction d with
  | zero =>
    intro a ha hb
    exact le_rfl
  | succ k ih =>
    intro a ha hb
    have h1 : paretoSlope S a ha (by omega) ≤ paretoSlope S (a + k) (by omega) (by omega) :=
      ih a ha (by omega)
    have h2 : paretoSlope S (a + k) (by omega) (by omega) ≤
        paretoSlope S (a + k + 1) (by omega) hb :=
      hS.2 (a + k) (by omega) hb
    exact h1.trans h2

/-- Monotonicity of secant slopes along a discrete convex Pareto front (`a ≤ b → β_a ≤ β_b`). -/
theorem IsDiscreteConvexParetoFront.paretoSlope_mono {N : ℕ} {S : Fin N → ℝ × ℝ}
    (hS : IsDiscreteConvexParetoFront S) {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) (hb : b < N) :
    paretoSlope S a ha (by omega) ≤ paretoSlope S b (by omega) hb := by
  have hle := paretoSlope_le_of_add hS (b - a) a ha (by omega)
  exact hle.trans_eq (paretoSlope_congr (by omega) (by omega) (by omega) (by omega) hb)

/-- Positivity of `μx` whenever `0 < μy` and `μx / μy` lies above the negated secant slope
`-paretoSlope S (i + 1)` of an ordered Pareto front. -/
theorem pos_fst_of_paretoSlope_bracket {N : ℕ} {S : Fin N → ℝ × ℝ}
    (hS : IsOrderedParetoFront S) {i : ℕ} (hi1 : i + 1 < N) {μx μy : ℝ} (hμy : 0 < μy)
    (hlow : -paretoSlope S (i + 1) (by omega) hi1 ≤ μx / μy) : 0 < μx := by
  have hneg : paretoSlope S (i + 1) (by omega) hi1 < 0 :=
    paretoSlope_neg hS (i + 1) (by omega) hi1
  have hdiv : 0 < μx / μy := lt_of_lt_of_le (neg_pos.mpr hneg) hlow
  rw [← div_mul_cancel₀ μx hμy.ne']
  exact mul_pos hdiv hμy

/-- Aspect-ratio bracket `[√(-β_{i+1}), √(-β_i)]` from the negated secant-slope weight-ratio
bracket `-β_{i+1} ≤ μx / μy ≤ -β_i`. -/
theorem aspectRatioFromWeights_mem_Icc_of_paretoSlope_bracket {N : ℕ} {S : Fin N → ℝ × ℝ}
    {i : ℕ} {hi0 : 0 < i} {hi1 : i + 1 < N} {μx μy : ℝ}
    (hlow : -paretoSlope S (i + 1) (by omega) hi1 ≤ μx / μy)
    (hhigh : μx / μy ≤ -paretoSlope S i hi0 (by omega)) :
    aspectRatioFromWeights μx μy ∈
      Set.Icc (Real.sqrt (-paretoSlope S (i + 1) (by omega) hi1))
        (Real.sqrt (-paretoSlope S i hi0 (by omega))) :=
  ⟨Real.sqrt_le_sqrt hlow, Real.sqrt_le_sqrt hhigh⟩

private lemma weightedObj_pairToObj {N : ℕ} (S : Fin N → ℝ × ℝ) (μx μy : ℝ) (k : Fin N) :
    Multiobjective.weightedObj ![μx, μy] (fun m ↦ pairToObj (S m)) k =
      μx * (S k).1 + μy * (S k).2 := by
  rw [Multiobjective.weightedObj_fin_two]
  simp

private lemma weightedObj_succ_sub {N : ℕ} {S : Fin N → ℝ × ℝ}
    (hS : IsOrderedParetoFront S) (μx μy : ℝ) (hμy : μy ≠ 0) (m : ℕ) (hm : m + 1 < N) :
    Multiobjective.weightedObj ![μx, μy] (fun k ↦ pairToObj (S k)) ⟨m + 1, hm⟩ -
      Multiobjective.weightedObj ![μx, μy] (fun k ↦ pairToObj (S k)) ⟨m, by omega⟩ =
      μy * ((S ⟨m + 1, hm⟩).1 - (S ⟨m, by omega⟩).1) *
        (μx / μy + paretoSlope S (m + 1) (by omega) hm) := by
  rw [weightedObj_pairToObj, weightedObj_pairToObj, paretoSlope_apply]
  have hsub_idx : (⟨(m + 1) - 1, by omega⟩ : Fin N) = ⟨m, by omega⟩ := Fin.ext rfl
  rw [hsub_idx]
  set x0 : ℝ := (S ⟨m, by omega⟩).1
  set x1 : ℝ := (S ⟨m + 1, hm⟩).1
  set y0 : ℝ := (S ⟨m, by omega⟩).2
  set y1 : ℝ := (S ⟨m + 1, hm⟩).2
  have hdx : x1 - x0 ≠ 0 :=
    (sub_pos.mpr (hS.strictMono_fst (Fin.mk_lt_mk.mpr (by omega)))).ne'
  field_simp
  ring

private lemma weightedObj_le_of_le_index {N : ℕ} {S : Fin N → ℝ × ℝ}
    (hS : IsDiscreteConvexParetoFront S) {i : ℕ} (hi0 : 0 < i) (hiN : i < N)
    {μx μy : ℝ} (hμy : 0 < μy) (hhigh : μx / μy ≤ -paretoSlope S i hi0 hiN) :
    ∀ d : ℕ, (hd : d ≤ i) →
      Multiobjective.weightedObj ![μx, μy] (fun k ↦ pairToObj (S k)) ⟨i, hiN⟩ ≤
        Multiobjective.weightedObj ![μx, μy] (fun k ↦ pairToObj (S k)) ⟨i - d, by omega⟩ := by
  intro d
  induction d with
  | zero =>
    intro _
    exact le_rfl
  | succ k ih =>
    intro hk
    have hstep1 :
        Multiobjective.weightedObj ![μx, μy] (fun m ↦ pairToObj (S m)) ⟨i, hiN⟩ ≤
          Multiobjective.weightedObj ![μx, μy] (fun m ↦ pairToObj (S m)) ⟨i - k, by omega⟩ :=
      ih (by omega)
    set r : ℕ := i - (k + 1)
    have hr1 : r + 1 = i - k := by omega
    have hrN : r + 1 < N := by omega
    have hslope : paretoSlope S (r + 1) (by omega) hrN ≤ paretoSlope S i hi0 hiN :=
      hS.paretoSlope_mono (by omega) (by omega) hiN
    have hdx : 0 < (S ⟨r + 1, hrN⟩).1 - (S ⟨r, by omega⟩).1 :=
      sub_pos.mpr (hS.1.strictMono_fst (Fin.mk_lt_mk.mpr (by omega)))
    have hsub := weightedObj_succ_sub hS.1 μx μy hμy.ne' r hrN
    have hnonpos :
        Multiobjective.weightedObj ![μx, μy] (fun m ↦ pairToObj (S m)) ⟨r + 1, hrN⟩ -
          Multiobjective.weightedObj ![μx, μy] (fun m ↦ pairToObj (S m)) ⟨r, by omega⟩ ≤ 0 := by
      rw [hsub]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_pos hμy hdx).le (by linarith)
    have hstep2 :
        Multiobjective.weightedObj ![μx, μy] (fun m ↦ pairToObj (S m)) ⟨i - k, by omega⟩ ≤
          Multiobjective.weightedObj ![μx, μy] (fun m ↦ pairToObj (S m))
            ⟨i - (k + 1), by omega⟩ := by
      have heq : (⟨r + 1, hrN⟩ : Fin N) = ⟨i - k, by omega⟩ := Fin.ext hr1
      rw [← heq]
      exact sub_nonpos.mp hnonpos
    exact hstep1.trans hstep2

private lemma weightedObj_le_of_index_le {N : ℕ} {S : Fin N → ℝ × ℝ}
    (hS : IsDiscreteConvexParetoFront S) {i : ℕ} (hi1 : i + 1 < N)
    {μx μy : ℝ} (hμy : 0 < μy) (hlow : -paretoSlope S (i + 1) (by omega) hi1 ≤ μx / μy) :
    ∀ d : ℕ, (hd : i + d < N) →
      Multiobjective.weightedObj ![μx, μy] (fun k ↦ pairToObj (S k)) ⟨i, by omega⟩ ≤
        Multiobjective.weightedObj ![μx, μy] (fun k ↦ pairToObj (S k)) ⟨i + d, hd⟩ := by
  intro d
  induction d with
  | zero =>
    intro _
    exact le_rfl
  | succ k ih =>
    intro hk
    have hstep1 :
        Multiobjective.weightedObj ![μx, μy] (fun m ↦ pairToObj (S m)) ⟨i, by omega⟩ ≤
          Multiobjective.weightedObj ![μx, μy] (fun m ↦ pairToObj (S m)) ⟨i + k, by omega⟩ :=
      ih (by omega)
    have hslope : paretoSlope S (i + 1) (by omega) hi1 ≤
        paretoSlope S (i + k + 1) (by omega) hk :=
      hS.paretoSlope_mono (by omega) (by omega) hk
    have hdx : 0 < (S ⟨i + k + 1, hk⟩).1 - (S ⟨i + k, by omega⟩).1 :=
      sub_pos.mpr (hS.1.strictMono_fst (Fin.mk_lt_mk.mpr (by omega)))
    have hsub := weightedObj_succ_sub hS.1 μx μy hμy.ne' (i + k) hk
    have hnonneg :
        0 ≤ Multiobjective.weightedObj ![μx, μy] (fun m ↦ pairToObj (S m)) ⟨i + k + 1, hk⟩ -
          Multiobjective.weightedObj ![μx, μy] (fun m ↦ pairToObj (S m)) ⟨i + k, by omega⟩ := by
      rw [hsub]
      exact mul_nonneg (mul_pos hμy hdx).le (by linarith)
    have hstep2 :
        Multiobjective.weightedObj ![μx, μy] (fun m ↦ pairToObj (S m)) ⟨i + k, by omega⟩ ≤
          Multiobjective.weightedObj ![μx, μy] (fun m ↦ pairToObj (S m)) ⟨i + k + 1, hk⟩ :=
      sub_nonneg.mp hnonneg
    exact hstep1.trans hstep2

/-- Supporting-hyperplane weighted-sum optimality: along a discrete convex Pareto front `S`, if
`0 < μy` and `-paretoSlope S (i + 1) ≤ μx / μy ≤ -paretoSlope S i`, then index `i` minimizes
`Multiobjective.weightedObj ![μx, μy] (fun k ↦ pairToObj (S k))` over `Set.univ`. -/
theorem isMinOn_weighted_of_paretoSlope_bracket {N : ℕ} {S : Fin N → ℝ × ℝ}
    (hS : IsDiscreteConvexParetoFront S) {i : ℕ} (hi0 : 0 < i) (hi1 : i + 1 < N)
    {μx μy : ℝ} (hμy : 0 < μy)
    (hlow : -paretoSlope S (i + 1) (by omega) hi1 ≤ μx / μy)
    (hhigh : μx / μy ≤ -paretoSlope S i hi0 (by omega)) :
    IsMinOn (Multiobjective.weightedObj ![μx, μy] (fun k ↦ pairToObj (S k)))
      Set.univ ⟨i, by omega⟩ := by
  intro k _
  rcases le_or_gt k.1 i with hki | hik
  · have hle := weightedObj_le_of_le_index hS hi0 (by omega) hμy hhigh (i - k.1) (by omega)
    have hk_eq : (⟨i - (i - k.1), by omega⟩ : Fin N) = k := Fin.ext (by dsimp; omega)
    rwa [hk_eq] at hle
  · have hle := weightedObj_le_of_index_le hS hi1 hμy hlow (k.1 - i) (by omega)
    have hk_eq : (⟨i + (k.1 - i), by omega⟩ : Fin N) = k := Fin.ext (by dsimp; omega)
    rwa [hk_eq] at hle

/-- Any point on a discrete convex Pareto front admitting weights `(μx, μy)` in its negated
secant-slope bracket with `0 < μy` is Geoffrion properly efficient. -/
theorem isGeoffrionProperlyEfficient_of_paretoSlope_bracket {N : ℕ} {S : Fin N → ℝ × ℝ}
    (hS : IsDiscreteConvexParetoFront S) {i : ℕ} (hi0 : 0 < i) (hi1 : i + 1 < N)
    {μx μy : ℝ} (hμy : 0 < μy)
    (hlow : -paretoSlope S (i + 1) (by omega) hi1 ≤ μx / μy)
    (hhigh : μx / μy ≤ -paretoSlope S i hi0 (by omega)) :
    Multiobjective.IsGeoffrionProperlyEfficient (Set.univ : Set (Fin N))
      (fun k ↦ pairToObj (S k)) ⟨i, by omega⟩ := by
  have hμx : 0 < μx := pos_fst_of_paretoSlope_bracket hS.1 hi1 hμy hlow
  have hw : ∀ r : Fin 2, 0 < (![μx, μy] : Fin 2 → ℝ) r := by
    intro r
    fin_cases r
    · exact hμx
    · exact hμy
  exact Multiobjective.isGeoffrionProperlyEfficient_of_isMinOn_weightedObj (Set.mem_univ _) hw
    (isMinOn_weighted_of_paretoSlope_bracket hS hi0 hi1 hμy hlow hhigh)

/-- Any point on a discrete convex Pareto front admitting weights `(μx, μy)` in its negated
secant-slope bracket with `0 < μy` is Pareto efficient. -/
theorem isEfficient_of_paretoSlope_bracket {N : ℕ} {S : Fin N → ℝ × ℝ}
    (hS : IsDiscreteConvexParetoFront S) {i : ℕ} (hi0 : 0 < i) (hi1 : i + 1 < N)
    {μx μy : ℝ} (hμy : 0 < μy)
    (hlow : -paretoSlope S (i + 1) (by omega) hi1 ≤ μx / μy)
    (hhigh : μx / μy ≤ -paretoSlope S i hi0 (by omega)) :
    Multiobjective.IsEfficient (Set.univ : Set (Fin N))
      (fun k ↦ pairToObj (S k)) ⟨i, by omega⟩ :=
  (isGeoffrionProperlyEfficient_of_paretoSlope_bracket hS hi0 hi1 hμy hlow hhigh).isEfficient

/-- Left-endpoint supporting-hyperplane optimality: along a discrete convex Pareto front `S` with
`1 < N`, if `0 < μy` and `-paretoSlope S 1 ≤ μx / μy`, then index `0` minimizes
`Multiobjective.weightedObj ![μx, μy] (fun k ↦ pairToObj (S k))` over `Set.univ`. -/
theorem isMinOn_weighted_zero_of_paretoSlope {N : ℕ} {S : Fin N → ℝ × ℝ}
    (hS : IsDiscreteConvexParetoFront S) (hN : 1 < N) {μx μy : ℝ} (hμy : 0 < μy)
    (hlow : -paretoSlope S 1 (by omega) hN ≤ μx / μy) :
    IsMinOn (Multiobjective.weightedObj ![μx, μy] (fun k ↦ pairToObj (S k)))
      Set.univ ⟨0, by omega⟩ := by
  intro k _
  have hle := weightedObj_le_of_index_le hS (i := 0) hN hμy hlow k.1 (by omega)
  have hk_eq : (⟨0 + k.1, by omega⟩ : Fin N) = k := Fin.ext (by dsimp; omega)
  rwa [hk_eq] at hle

/-- Right-endpoint supporting-hyperplane optimality: along a discrete convex Pareto front `S` with
`1 < N`, if `0 < μy` and `μx / μy ≤ -paretoSlope S (N - 1)`, then index `N - 1` minimizes
`Multiobjective.weightedObj ![μx, μy] (fun k ↦ pairToObj (S k))` over `Set.univ`. -/
theorem isMinOn_weighted_last_of_paretoSlope {N : ℕ} {S : Fin N → ℝ × ℝ}
    (hS : IsDiscreteConvexParetoFront S) (hN : 1 < N) {μx μy : ℝ} (hμy : 0 < μy)
    (hhigh : μx / μy ≤ -paretoSlope S (N - 1) (by omega) (by omega)) :
    IsMinOn (Multiobjective.weightedObj ![μx, μy] (fun k ↦ pairToObj (S k)))
      Set.univ ⟨N - 1, by omega⟩ := by
  intro k _
  have hle := weightedObj_le_of_le_index hS (i := N - 1) (by omega) (by omega) hμy hhigh
    (N - 1 - k.1) (by omega)
  have hk_eq : (⟨N - 1 - (N - 1 - k.1), by omega⟩ : Fin N) = k := Fin.ext (by dsimp; omega)
  rwa [hk_eq] at hle

end DiscreteConvexityAndSupportingHyperplanes

/-! ### Benchmark Pareto front and sign-reversal counterexample -/

section BenchmarkAndCounterexample

/-- Three-point discrete convex Pareto front `![(1, 4), (2, 2), (4, 1)]` in the `(F_x, F_y)`
objective plane. -/
def benchmarkParetoFront : Fin 3 → ℝ × ℝ := ![(1, 4), (2, 2), (4, 1)]

/-- Definitional equality for `benchmarkParetoFront`. -/
theorem benchmarkParetoFront_def :
    benchmarkParetoFront = ![(1, 4), (2, 2), (4, 1)] := rfl

/-- First secant slope of `benchmarkParetoFront`, connecting `(1, 4)` to `(2, 2)`: `β_1 = -2`. -/
theorem paretoSlope_benchmarkParetoFront_one :
    paretoSlope benchmarkParetoFront 1 (by omega) (by omega) = -2 := by
  norm_num [paretoSlope_apply, benchmarkParetoFront]

/-- Second secant slope of `benchmarkParetoFront`, connecting `(2, 2)` to `(4, 1)`:
`β_2 = -(1 / 2)`. -/
theorem paretoSlope_benchmarkParetoFront_two :
    paretoSlope benchmarkParetoFront 2 (by omega) (by omega) = -(1 / 2) := by
  norm_num [paretoSlope_apply, benchmarkParetoFront]

/-- `benchmarkParetoFront` is an ordered Pareto front. -/
theorem isOrderedParetoFront_benchmarkParetoFront :
    IsOrderedParetoFront benchmarkParetoFront := by
  refine ⟨fun i hi ↦ ?_, fun k ↦ ?_⟩
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      norm_num [benchmarkParetoFront]
  · rw [Multiobjective.isEfficient_iff]
    refine ⟨Set.mem_univ k, fun m _ hlt ↦ ?_⟩
    obtain ⟨hle, idx, hlt_idx⟩ := Pi.lt_def.mp hlt
    have h0 : pairToObj (benchmarkParetoFront m) 0 ≤ pairToObj (benchmarkParetoFront k) 0 :=
      hle 0
    have h1 : pairToObj (benchmarkParetoFront m) 1 ≤ pairToObj (benchmarkParetoFront k) 1 :=
      hle 1
    fin_cases k <;> fin_cases m <;> fin_cases idx
    all_goals norm_num [benchmarkParetoFront] at h0
    all_goals norm_num [benchmarkParetoFront] at h1
    all_goals norm_num [benchmarkParetoFront] at hlt_idx

/-- `benchmarkParetoFront` is a discrete convex Pareto front (`-2 ≤ -(1 / 2)`). -/
theorem isDiscreteConvexParetoFront_benchmarkParetoFront :
    IsDiscreteConvexParetoFront benchmarkParetoFront := by
  refine ⟨isOrderedParetoFront_benchmarkParetoFront, fun i hi0 hi1 ↦ ?_⟩
  have hi_eq : i = 1 := by omega
  subst hi_eq
  rw [paretoSlope_benchmarkParetoFront_one, paretoSlope_benchmarkParetoFront_two]
  norm_num

/-- Counterexample showing that for a discrete convex Pareto front (`benchmarkParetoFront`), both
secant slopes `β_1 = -2` and `β_2 = -(1 / 2)` are strictly negative, so no nonnegative weight
ratio `μx / μy ≥ 0` lies between `β_2` and `β_1`; instead, the negated bracket `[1 / 2, 2]`
contains `μx / μy = 1` (`μx = 1, μy = 1`), giving `aspectRatioFromWeights 1 1 = 1` and minimizing
the linear weighted objective at the middle point `(2, 2)`. -/
theorem errata_paretoSlope_sign_counterexample :
    IsDiscreteConvexParetoFront benchmarkParetoFront ∧
      paretoSlope benchmarkParetoFront 1 (by omega) (by omega) = -2 ∧
      paretoSlope benchmarkParetoFront 2 (by omega) (by omega) = -(1 / 2) ∧
      (∀ μx μy : ℝ, 0 ≤ μx → 0 < μy →
        ¬ (paretoSlope benchmarkParetoFront 1 (by omega) (by omega) ≤ μx / μy ∧
            μx / μy ≤ paretoSlope benchmarkParetoFront 2 (by omega) (by omega)) ∧
        ¬ (paretoSlope benchmarkParetoFront 2 (by omega) (by omega) ≤ μx / μy ∧
            μx / μy ≤ paretoSlope benchmarkParetoFront 1 (by omega) (by omega))) ∧
      (-paretoSlope benchmarkParetoFront 2 (by omega) (by omega) ≤ (1 : ℝ) / 1 ∧
        (1 : ℝ) / 1 ≤ -paretoSlope benchmarkParetoFront 1 (by omega) (by omega)) ∧
      aspectRatioFromWeights 1 1 = 1 ∧
      IsMinOn (Multiobjective.weightedObj (![1, 1] : Fin 2 → ℝ)
        (fun k ↦ pairToObj (benchmarkParetoFront k))) Set.univ ⟨1, by omega⟩ := by
  refine ⟨isDiscreteConvexParetoFront_benchmarkParetoFront,
    paretoSlope_benchmarkParetoFront_one,
    paretoSlope_benchmarkParetoFront_two, ?_, ?_, ?_, ?_⟩
  · intro μx μy hμx hμy
    rw [paretoSlope_benchmarkParetoFront_one, paretoSlope_benchmarkParetoFront_two]
    have hdiv : 0 ≤ μx / μy := div_nonneg hμx hμy.le
    exact ⟨fun ⟨_, h2⟩ ↦ by linarith, fun ⟨h1, _⟩ ↦ by linarith⟩
  · rw [paretoSlope_benchmarkParetoFront_one, paretoSlope_benchmarkParetoFront_two]
    norm_num
  · simp
  · exact isMinOn_weighted_of_paretoSlope_bracket
      isDiscreteConvexParetoFront_benchmarkParetoFront (by omega : 0 < 1) (by omega : 1 + 1 < 3)
      zero_lt_one (by rw [paretoSlope_benchmarkParetoFront_two]; norm_num)
      (by rw [paretoSlope_benchmarkParetoFront_one]; norm_num)

end BenchmarkAndCounterexample

end Papers.arxiv_2307_16473
