module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasis Kratsios, Ruiyang Hong, Haitz
   Sáez de Ocáriz Borde, "Capacity Bounds for Hyperbolic Neural Network Representations of
   Latent Tree Structures", arXiv:2308.09250 (v1), https://arxiv.org/abs/2308.09250. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09250.HyperbolicSpace
public import Papers.arxiv_2308_09250.LatentTree
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Sort

/-!
# Quantitative HNN Pointcloud Memorization and Complexity Bounds

Formalization of the Table 1 capacity bounds and the
pointcloud memorization lemma from Kratsios, Hong,
and Sáez de Ocáriz Borde (`arXiv:2308.09250v1`), together with the `N = 1` Table 1 width
counterexample, built under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_09250.tableDimConst`, `Papers.arxiv_2308_09250.tableDimConst_pos`:
  the positive dimensional constant `C_n` appearing in the Table 1 depth and parameter bounds.
- `Papers.arxiv_2308_09250.tableDepthFactor`, `Papers.arxiv_2308_09250.tableDepthBound`,
  `Papers.arxiv_2308_09250.tableWidthBound`, `Papers.arxiv_2308_09250.tableParamBound`:
  the Table 1 depth, width, and trainable-parameter upper-bound expressions.
- `Papers.arxiv_2308_09250.exists_linear_separator`:
  existence of a linear functional separating any finite pointcloud in `EuclideanVec n`,
  constructed along the polynomial moment curve `t ↦ (1, t, …, t^{n-1})`.
- `Papers.arxiv_2308_09250.memorization_interpolation`:
  exact `N`-point memorization of any map `V → Hyperboloid d` by a 1-hidden-layer ReLU HNN
  satisfying the Table 1 complexity bounds (with width bound for `2 ≤ N` and hidden-width bound
  for all `1 ≤ N`).
- `Papers.arxiv_2308_09250.not_exists_hnn_width_le_table_at_one`,
  `Papers.arxiv_2308_09250.table_log_denom_zero_at_one`:
  counterexamples witnessing that the unguarded Table 1 width formula `n(N - 1) + max d 12` fails at
  `N = 1` when `n = 13, d = 1` and the literal `log 2 / log n` denominator vanishes at `n = 1`.

## Source correspondence

Read against `main.tex` (`arXiv:2308.09250v1`):
- Section 4.2, Table 1:
  `tableDimConst`, `tableDepthFactor`, `tableDepthBound`, `tableWidthBound`, `tableParamBound`.
- Section 5.2, Lemma 5.1 and Section 5.3:
  `exists_linear_separator`, `memorization_interpolation`.

## Formalization Notes

1. In Table 1, the width formula `n(N - 1) + max{d, 12}` omits
   the requirement `N ≥ 2` (or `n ≤ max{d, 12}`). By Definition 2.1,
   every HNN `f : ℝ^n → ℍ^d` has width `max_{i=0,…,I+1} d_i ≥ d_0 = n`, so at `N = 1` and
   `n = 13, d = 1` the table expression evaluates to `12 < 13 ≤ f.width`; see
   `not_exists_hnn_width_le_table_at_one`. For `N = 1`, the hidden-layer width `1` still
   satisfies `≤ tableWidthBound n d 1`, and for `2 ≤ N` the full width satisfies
   `f.width ≤ tableWidthBound n d N`.
2. In Table 1 and Step 2 of Lemma 5.1, the depth and
   parameter estimates use asymptotic `O(⋯)` notation without an explicit multiplicative
   constant; at `N = 1` the unscaled expressions evaluate to `1` and
   `N((11/4) max{n, d} N^2 - 1) d + 1`, whereas every HNN has `I ≥ 1` hidden layers (hence
   depth `I + 1 ≥ 2` and `I + 2 ≥ 3` nonzero hyperbolic bias coordinates). Including the explicit
   factor `2` yields valid upper bounds for all `N, n, d ≥ 1`. In addition, the depth multiplier
   `1 + (log 2 / log n) (⋯)_+` divides by `log 1 = 0` when `n = 1` (`table_log_denom_zero_at_one`);
   `tableDepthFactor` guards `2 ≤ n` and equals `1` for `n ≤ 1`.
-/

@[expose] public section

open Matrix
open scoped InnerProductSpace

namespace Papers.arxiv_2308_09250

/-! ### Table 1 complexity formulas and elementary bounds -/

section TableBounds

/-- Dimensional constant
`C_n = (2 log(5√(2π)) + (3/2) log n - (1/2) log(n + 1)) / (2 log 2)` in the HNN complexity
estimates. -/
noncomputable def tableDimConst (n : ℕ) : ℝ :=
  (2 * Real.log (5 * Real.sqrt (2 * Real.pi)) + (3 / 2 : ℝ) * Real.log n -
    (1 / 2 : ℝ) * Real.log ((n : ℝ) + 1)) / (2 * Real.log 2)

/-- Definitional unfolding of `tableDimConst`. -/
lemma tableDimConst_def (n : ℕ) :
    tableDimConst n =
      (2 * Real.log (5 * Real.sqrt (2 * Real.pi)) + (3 / 2 : ℝ) * Real.log n -
        (1 / 2 : ℝ) * Real.log ((n : ℝ) + 1)) / (2 * Real.log 2) :=
  rfl

/-- Positivity of the dimensional constant `tableDimConst n` for all `0 < n`. -/
theorem tableDimConst_pos {n : ℕ} (hn : 0 < n) : 0 < tableDimConst n := by
  rw [tableDimConst_def]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 0 < 2 * Real.log 2 := by positivity
  have hpi4 : (2 : ℝ) ^ 2 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have hsqrt2 : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := Real.le_sqrt_of_sq_le hpi4
  have h5sqrt : (2 : ℝ) < 5 * Real.sqrt (2 * Real.pi) := by linarith
  have hlog5 : Real.log 2 < Real.log (5 * Real.sqrt (2 * Real.pi)) :=
    Real.log_lt_log (by norm_num) h5sqrt
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlogn1 : Real.log ((n : ℝ) + 1) ≤ Real.log 2 + Real.log (n : ℝ) := by
    rw [← Real.log_mul (by norm_num) hn_pos.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  have hnum :
      0 < 2 * Real.log (5 * Real.sqrt (2 * Real.pi)) + (3 / 2 : ℝ) * Real.log (n : ℝ) -
        (1 / 2 : ℝ) * Real.log ((n : ℝ) + 1) := by
    linarith
  exact div_pos hnum hden

/-- Logarithmic aspect-ratio depth multiplier:
`1 + (log 2 / log n) * max 0 (C_n + log(N^2 * aspectRatio V) / log 2)` for `2 ≤ n`, guarded to
`1` when `n ≤ 1` so `log(n) = log(1) = 0` does not appear in the denominator. -/
noncomputable def tableDepthFactor (n N : ℕ) (V : Finset (EuclideanVec n)) : ℝ :=
  if 2 ≤ n then
    1 + (Real.log 2 / Real.log n) *
      max 0 (tableDimConst n + Real.log ((N : ℝ) ^ 2 * aspectRatio V) / Real.log 2)
  else
    1

/-- Definitional unfolding of `tableDepthFactor`. -/
lemma tableDepthFactor_def (n N : ℕ) (V : Finset (EuclideanVec n)) :
    tableDepthFactor n N V =
      if 2 ≤ n then
        1 + (Real.log 2 / Real.log n) *
          max 0 (tableDimConst n + Real.log ((N : ℝ) ^ 2 * aspectRatio V) / Real.log 2)
      else
        1 :=
  rfl

/-- Unfolding of `tableDepthFactor` when `2 ≤ n` (where `0 < log n`). -/
theorem tableDepthFactor_of_two_le {n N : ℕ} (hn : 2 ≤ n) (V : Finset (EuclideanVec n)) :
    tableDepthFactor n N V =
      1 + (Real.log 2 / Real.log n) *
        max 0 (tableDimConst n + Real.log ((N : ℝ) ^ 2 * aspectRatio V) / Real.log 2) := by
  simp [tableDepthFactor_def, hn]

/-- Guarded value of `tableDepthFactor` at `n = 1` (avoiding `log 1 = 0` in the denominator). -/
@[simp, grind =]
theorem tableDepthFactor_one (N : ℕ) (V : Finset (EuclideanVec 1)) :
    tableDepthFactor 1 N V = 1 := by
  simp [tableDepthFactor_def]

/-- `tableDepthFactor n N V` is always at least `1`. -/
theorem one_le_tableDepthFactor (n N : ℕ) (V : Finset (EuclideanVec n)) :
    1 ≤ tableDepthFactor n N V := by
  rw [tableDepthFactor_def]
  split_ifs with hn
  · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
    have hquot : 0 < Real.log 2 / Real.log (n : ℝ) := div_pos hlog2 hlogn
    exact le_add_of_nonneg_right (mul_nonneg hquot.le (le_max_left 0 _))
  · exact le_rfl

/-- Witness that at ambient dimension `n = 1` (permitted by `n ∈ ℕ_+` in Theorem 4.2,
Corollary 4.1, and Lemma 5.1), the literal complexity-table denominator `log n` vanishes while the
guarded multiplier evaluates cleanly to `tableDepthFactor 1 N V = 1`. -/
theorem table_log_denom_zero_at_one (N : ℕ) (V : Finset (EuclideanVec 1)) :
    Real.log ((1 : ℕ) : ℝ) = 0 ∧ tableDepthFactor 1 N V = 1 :=
  ⟨by simp, tableDepthFactor_one N V⟩

/-- Complexity-table depth upper-bound expression
`N * (1 + √(N log N) * tableDepthFactor n N V)`. -/
noncomputable def tableDepthBound (n N : ℕ) (V : Finset (EuclideanVec n)) : ℝ :=
  (N : ℝ) * (1 + Real.sqrt ((N : ℝ) * Real.log N) * tableDepthFactor n N V)

/-- Definitional unfolding of `tableDepthBound`. -/
lemma tableDepthBound_def (n N : ℕ) (V : Finset (EuclideanVec n)) :
    tableDepthBound n N V =
      (N : ℝ) * (1 + Real.sqrt ((N : ℝ) * Real.log N) * tableDepthFactor n N V) :=
  rfl

/-- `tableDepthBound n N V` is always nonnegative. -/
theorem tableDepthBound_nonneg (n N : ℕ) (V : Finset (EuclideanVec n)) :
    0 ≤ tableDepthBound n N V := by
  rw [tableDepthBound_def]
  have hfac : 0 ≤ tableDepthFactor n N V :=
    zero_le_one.trans (one_le_tableDepthFactor n N V)
  have hinner : 0 ≤ 1 + Real.sqrt ((N : ℝ) * Real.log N) * tableDepthFactor n N V := by
    nlinarith [Real.sqrt_nonneg ((N : ℝ) * Real.log N)]
  exact mul_nonneg (Nat.cast_nonneg N) hinner

/-- For any pointcloud `V`, `(N : ℝ) ≤ tableDepthBound n N V`. -/
theorem le_tableDepthBound (n N : ℕ) (V : Finset (EuclideanVec n)) :
    (N : ℝ) ≤ tableDepthBound n N V := by
  rw [tableDepthBound_def]
  have hfac : 0 ≤ tableDepthFactor n N V :=
    zero_le_one.trans (one_le_tableDepthFactor n N V)
  have hinner : 1 ≤ 1 + Real.sqrt ((N : ℝ) * Real.log N) * tableDepthFactor n N V := by
    nlinarith [Real.sqrt_nonneg ((N : ℝ) * Real.log N)]
  exact le_mul_of_one_le_right (Nat.cast_nonneg N) hinner

/-- Complexity-table width upper-bound expression `n * (N - 1) + max d 12`. -/
def tableWidthBound (n d N : ℕ) : ℕ :=
  n * (N - 1) + max d 12

/-- Definitional unfolding of `tableWidthBound`. -/
lemma tableWidthBound_def (n d N : ℕ) :
    tableWidthBound n d N = n * (N - 1) + max d 12 :=
  rfl

/-- Complexity-table trainable-parameter upper-bound expression. -/
noncomputable def tableParamBound (n d N : ℕ) (V : Finset (EuclideanVec n)) : ℝ :=
  (N : ℝ) * ((11 / 4 : ℝ) * (max n d : ℝ) * (N : ℝ) ^ 2 - 1) *
    ((d : ℝ) + Real.sqrt ((N : ℝ) * Real.log N) * tableDepthFactor n N V *
      (max d 12 : ℝ) * (1 + (max d 12 : ℝ))) +
    tableDepthBound n N V

/-- Definitional unfolding of `tableParamBound`. -/
lemma tableParamBound_def (n d N : ℕ) (V : Finset (EuclideanVec n)) :
    tableParamBound n d N V =
      (N : ℝ) * ((11 / 4 : ℝ) * (max n d : ℝ) * (N : ℝ) ^ 2 - 1) *
        ((d : ℝ) + Real.sqrt ((N : ℝ) * Real.log N) * tableDepthFactor n N V *
          (max d 12 : ℝ) * (1 + (max d 12 : ℝ))) +
        tableDepthBound n N V :=
  rfl

private lemma two_le_two_mul_tableDepthBound {n N : ℕ} (hN : 0 < N)
    (V : Finset (EuclideanVec n)) :
    (2 : ℝ) ≤ 2 * tableDepthBound n N V := by
  have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith [le_tableDepthBound n N V]

private lemma add_three_le_two_mul_tableParamBound_one {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (V : Finset (EuclideanVec n)) :
    (d : ℝ) + 3 ≤ 2 * tableParamBound n d 1 V := by
  rw [tableParamBound_def]
  have hdepth : (1 : ℝ) ≤ tableDepthBound n 1 V := by
    simpa using le_tableDepthBound n 1 V
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set M : ℝ := max (n : ℝ) (d : ℝ)
  have hM1 : 1 ≤ M := hn1.trans (le_max_left _ _)
  have hdM : (d : ℝ) ≤ M := le_max_right _ _
  have hMd : (d : ℝ) ≤ M * (d : ℝ) := by nlinarith
  have hmain :
      (d : ℝ) + 3 ≤
        2 * (((1 : ℕ) : ℝ) * ((11 / 4 : ℝ) * M * ((1 : ℕ) : ℝ) ^ 2 - 1) * ((d : ℝ) + 0) +
          tableDepthBound n 1 V) := by
    nlinarith
  simpa [M] using hmain

private lemma linear_bound_le_two_mul_tableParamBound {n d N : ℕ} (hn : 0 < n) (hd : 0 < d)
    (hN : 2 ≤ N) (V : Finset (EuclideanVec n)) :
    ((n + d + 1 : ℕ) : ℝ) * ((N - 1 : ℕ) : ℝ) + (d : ℝ) + 3 ≤
      2 * tableParamBound n d N V := by
  rw [tableParamBound_def]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set M : ℝ := max (n : ℝ) (d : ℝ)
  have hnM : (n : ℝ) ≤ M := le_max_left _ _
  have hdM : (d : ℝ) ≤ M := le_max_right _ _
  have hM1 : 1 ≤ M := hn1.trans hnM
  have hfac : 0 ≤ tableDepthFactor n N V :=
    zero_le_one.trans (one_le_tableDepthFactor n N V)
  have hsqrt : 0 ≤ Real.sqrt ((N : ℝ) * Real.log N) := Real.sqrt_nonneg _
  have hm12 : (0 : ℝ) ≤ max (d : ℝ) 12 := by positivity
  have hextra :
      0 ≤ Real.sqrt ((N : ℝ) * Real.log N) * tableDepthFactor n N V *
        max (d : ℝ) 12 * (1 + max (d : ℝ) 12) := by
    positivity
  have hdepth : 0 ≤ tableDepthBound n N V := tableDepthBound_nonneg n N V
  have hNsq : (4 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hcoef : 10 * M ≤ (11 / 4 : ℝ) * M * (N : ℝ) ^ 2 - 1 := by nlinarith
  have hNd : 0 ≤ (N : ℝ) * (d : ℝ) := by positivity
  have hprod1 :
      10 * M * ((N : ℝ) * (d : ℝ)) ≤
        ((11 / 4 : ℝ) * M * (N : ℝ) ^ 2 - 1) * ((N : ℝ) * (d : ℝ)) :=
    mul_le_mul_of_nonneg_right hcoef hNd
  have hprod2 :
      (N : ℝ) * ((11 / 4 : ℝ) * M * (N : ℝ) ^ 2 - 1) * (d : ℝ) ≤
        (N : ℝ) * ((11 / 4 : ℝ) * M * (N : ℝ) ^ 2 - 1) *
          ((d : ℝ) + Real.sqrt ((N : ℝ) * Real.log N) * tableDepthFactor n N V *
            max (d : ℝ) 12 * (1 + max (d : ℝ) 12)) := by
    have hnonneg : 0 ≤ (N : ℝ) * ((11 / 4 : ℝ) * M * (N : ℝ) ^ 2 - 1) := by nlinarith
    nlinarith
  have hNsub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hcast : ((n + d + 1 : ℕ) : ℝ) = (n : ℝ) + (d : ℝ) + 1 := by
    push_cast
    ring
  have hMNd1 : M * ((N : ℝ) - 1) ≤ M * (N : ℝ) * (d : ℝ) := by nlinarith
  have hMNd2 : (d : ℝ) ≤ M * (N : ℝ) * (d : ℝ) := by nlinarith
  have hMNd3 : 1 ≤ M * (N : ℝ) * (d : ℝ) := by nlinarith
  have h3M : (n : ℝ) + (d : ℝ) + 1 ≤ 3 * M := by linarith
  have hmul3 : ((n : ℝ) + (d : ℝ) + 1) * ((N : ℝ) - 1) ≤ 3 * M * ((N : ℝ) - 1) :=
    mul_le_mul_of_nonneg_right h3M (by linarith)
  rw [hNsub, hcast]
  linarith

end TableBounds

/-! ### Moment-curve linear separator for finite pointclouds -/

section LinearSeparator

private def momentVec (n : ℕ) (t : ℝ) : EuclideanVec n :=
  WithLp.toLp 2 (fun i : Fin n => t ^ (i : ℕ))

private lemma inner_euclideanVec_eq {n : ℕ} (u x : EuclideanVec n) :
    ⟪u, x⟫_ℝ = ∑ i : Fin n, u i * x i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact mul_comm (x i) (u i)

private noncomputable def diffPoly {n : ℕ} (x y : EuclideanVec n) : Polynomial ℝ :=
  ∑ i : Fin n, Polynomial.C (x i - y i) * Polynomial.X ^ (i : ℕ)

private lemma eval_diffPoly {n : ℕ} (x y : EuclideanVec n) (t : ℝ) :
    (diffPoly x y).eval t = ⟪momentVec n t, x⟫_ℝ - ⟪momentVec n t, y⟫_ℝ := by
  rw [diffPoly, ← Polynomial.coe_evalRingHom t, map_sum, inner_euclideanVec_eq,
    inner_euclideanVec_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, momentVec]
  change (x i - y i) * t ^ (i : ℕ) = t ^ (i : ℕ) * x i - t ^ (i : ℕ) * y i
  ring

private lemma diffPoly_ne_zero {n : ℕ} {x y : EuclideanVec n} (hxy : x ≠ y) :
    diffPoly x y ≠ 0 := by
  have hex : ∃ i : Fin n, x i ≠ y i := by
    by_contra h
    push Not at h
    exact hxy (WithLp.equiv 2 (Fin n → ℝ) |>.injective (funext h))
  obtain ⟨i₀, hi₀⟩ := hex
  intro hzero
  have hcoeff0 : (diffPoly x y).coeff (i₀ : ℕ) = 0 := by rw [hzero, Polynomial.coeff_zero]
  have hcoeff1 : (diffPoly x y).coeff (i₀ : ℕ) = x i₀ - y i₀ := by
    rw [diffPoly, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    rw [Finset.sum_eq_single i₀]
    · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one]
    · intro i _ hii₀
      have hne : (i₀ : ℕ) ≠ (i : ℕ) := Fin.val_injective.ne hii₀.symm
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne, ↓reduceIte, mul_zero]
    · intro hi0_mem
      exact False.elim (hi0_mem (Finset.mem_univ i₀))
  exact hi₀ (sub_eq_zero.mp (hcoeff1.symm.trans hcoeff0))

/-- For any positive dimension `n` and finite pointcloud `V : Finset (EuclideanVec n)`, there
exists `u : EuclideanVec n` such that `x ↦ ⟪u, x⟫_ℝ` is injective on `V`. -/
theorem exists_linear_separator {n : ℕ} (hn : 0 < n) (V : Finset (EuclideanVec n)) :
    ∃ u : EuclideanVec n, ∀ x ∈ V, ∀ y ∈ V, ⟪u, x⟫_ℝ = ⟪u, y⟫_ℝ → x = y := by
  classical
  let badPairs : Finset (EuclideanVec n × EuclideanVec n) :=
    (V ×ˢ V).filter (fun p => p.1 ≠ p.2)
  let badT : Finset ℝ := badPairs.biUnion (fun p => (diffPoly p.1 p.2).roots.toFinset)
  have hdeg : ∀ p : EuclideanVec n × EuclideanVec n, (diffPoly p.1 p.2).natDegree ≤ n - 1 := by
    intro p
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hcard_bad : badT.card ≤ badPairs.card * (n - 1) := by
    calc
      badT.card ≤ ∑ p ∈ badPairs, (diffPoly p.1 p.2).roots.toFinset.card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ badPairs, (n - 1) := by
        refine Finset.sum_le_sum fun p _ => ?_
        exact (Multiset.toFinset_card_le _).trans
          ((Polynomial.card_roots' (diffPoly p.1 p.2)).trans (hdeg p))
      _ = badPairs.card * (n - 1) := Finset.sum_const_nat fun _ _ => rfl
  let candidates : Finset ℝ :=
    (Finset.range (badPairs.card * (n - 1) + 1)).image (Nat.cast : ℕ → ℝ)
  have hcard_cand : badT.card < candidates.card := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    omega
  obtain ⟨t, _, ht⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_cand
  refine ⟨momentVec n t, fun x hx y hy hinner => ?_⟩
  by_contra hxy
  have hpair : (x, y) ∈ badPairs :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩
  have hPne : diffPoly x y ≠ 0 := diffPoly_ne_zero hxy
  have hroot : (diffPoly x y).IsRoot t := by
    rw [Polynomial.IsRoot.def, eval_diffPoly, hinner, sub_self]
  have hmem : t ∈ (diffPoly x y).roots.toFinset :=
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPne).mpr hroot)
  exact ht (Finset.mem_biUnion.mpr ⟨(x, y), hpair, hmem⟩)

end LinearSeparator

/-! ### One-dimensional piecewise-linear ReLU interpolation and sorted pointclouds -/

section ReLUInterpolation1D

private noncomputable def secantSlope {N d : ℕ} (t : Fin N → ℝ) (y : Fin N → (Fin d → ℝ))
    (k : ℕ) (j : Fin d) : ℝ :=
  if h : k + 1 < N then
    (t ⟨k + 1, h⟩ - t ⟨k, by omega⟩)⁻¹ * (y ⟨k + 1, h⟩ j - y ⟨k, by omega⟩ j)
  else 0

private noncomputable def hiddenWeight1D {N d : ℕ} (t : Fin N → ℝ) (y : Fin N → (Fin d → ℝ))
    (k : ℕ) (j : Fin d) : ℝ :=
  if k = 0 then secantSlope t y 0 j
  else secantSlope t y k j - secantSlope t y (k - 1) j

private lemma hiddenWeight1D_succ {N d : ℕ} (t : Fin N → ℝ) (y : Fin N → (Fin d → ℝ))
    (r : ℕ) (j : Fin d) :
    hiddenWeight1D t y (r + 1) j = secantSlope t y (r + 1) j - secantSlope t y r j := by
  simp [hiddenWeight1D]

private lemma sum_hiddenWeight1D {N d : ℕ} (t : Fin N → ℝ) (y : Fin N → (Fin d → ℝ)) :
    ∀ (r : ℕ) (j : Fin d),
      (∑ k : Fin (r + 1), hiddenWeight1D t y k.val j) = secantSlope t y r j
  | 0, j => by
    rw [Fin.sum_univ_one]
    simp [hiddenWeight1D]
  | r + 1, j => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [sum_hiddenWeight1D t y r j, hiddenWeight1D_succ]
    ring

private lemma sum_ite_le_eq_sum_fin {M : ℕ} (m : ℕ) (hm : m < M) (g : ℕ → ℝ) :
    (∑ k : Fin M, if k.val ≤ m then g k.val else 0) = ∑ k : Fin (m + 1), g k.val := by
  classical
  rw [← Finset.sum_filter]
  refine Finset.sum_bij
    (fun (k : Fin M) hk => ⟨k.val, Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
    (fun b _ => ⟨⟨b.val, Nat.lt_of_lt_of_le b.isLt hm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp b.isLt⟩, Fin.ext rfl⟩)
    (fun _ _ => rfl)

private lemma reluInterp1D_eval {N d : ℕ} (hN : 2 ≤ N) (t : Fin N → ℝ)
    (ht : ∀ {a b : Fin N}, a < b → t a < t b) (y : Fin N → (Fin d → ℝ)) :
    ∀ (m : ℕ) (hm : m < N) (j : Fin d),
      y ⟨0, by omega⟩ j +
        (∑ k : Fin (N - 1),
          hiddenWeight1D t y k.val j * relu (t ⟨m, hm⟩ - t ⟨k.val, by omega⟩)) =
        y ⟨m, hm⟩ j
  | 0, hm, j => by
    have hzero :
        (∑ k : Fin (N - 1),
          hiddenWeight1D t y k.val j * relu (t ⟨0, hm⟩ - t ⟨k.val, by omega⟩)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hle : t ⟨0, hm⟩ ≤ t ⟨k.val, by omega⟩ := by
        rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
        · simp [hk0]
        · exact (ht (Fin.mk_lt_mk.mpr hkpos)).le
      rw [relu_of_nonpos (sub_nonpos.mpr hle), mul_zero]
    rw [hzero, add_zero]
  | m + 1, hm', j => by
    have hm : m < N := by omega
    have hm_sub : m < N - 1 := by omega
    have ih := reluInterp1D_eval hN t ht y m hm j
    have hstep :
        ∀ k : Fin (N - 1),
          hiddenWeight1D t y k.val j * relu (t ⟨m + 1, hm'⟩ - t ⟨k.val, by omega⟩) =
            hiddenWeight1D t y k.val j * relu (t ⟨m, hm⟩ - t ⟨k.val, by omega⟩) +
              (if k.val ≤ m then
                hiddenWeight1D t y k.val j * (t ⟨m + 1, hm'⟩ - t ⟨m, hm⟩) else 0) := by
      intro k
      by_cases hkm : k.val ≤ m
      · have htk_le : t ⟨k.val, by omega⟩ ≤ t ⟨m, hm⟩ := by
          rcases lt_or_eq_of_le hkm with hlt | heq
          · exact (ht (Fin.mk_lt_mk.mpr hlt)).le
          · simp [heq]
        have htm_lt : t ⟨m, hm⟩ < t ⟨m + 1, hm'⟩ := ht (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
        rw [relu_of_nonneg (sub_nonneg.mpr (htk_le.trans htm_lt.le)),
          relu_of_nonneg (sub_nonneg.mpr htk_le)]
        simp only [hkm, ↓reduceIte]
        ring
      · have hmk : m + 1 ≤ k.val := by omega
        have htk_ge : t ⟨m + 1, hm'⟩ ≤ t ⟨k.val, by omega⟩ := by
          rcases lt_or_eq_of_le hmk with hlt | heq
          · exact (ht (Fin.mk_lt_mk.mpr hlt)).le
          · simp [heq]
        have htm_lt : t ⟨m, hm⟩ < t ⟨m + 1, hm'⟩ := ht (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
        rw [relu_of_nonpos (sub_nonpos.mpr htk_ge),
          relu_of_nonpos (sub_nonpos.mpr (htm_lt.le.trans htk_ge))]
        simp only [hkm, ↓reduceIte]
        ring
    simp_rw [hstep, Finset.sum_add_distrib]
    have hsum_ite :
        (∑ k : Fin (N - 1),
          if k.val ≤ m then hiddenWeight1D t y k.val j * (t ⟨m + 1, hm'⟩ - t ⟨m, hm⟩) else 0) =
          (∑ k : Fin (m + 1), hiddenWeight1D t y k.val j) *
            (t ⟨m + 1, hm'⟩ - t ⟨m, hm⟩) := by
      rw [sum_ite_le_eq_sum_fin m hm_sub
        (fun idx => hiddenWeight1D t y idx j * (t ⟨m + 1, hm'⟩ - t ⟨m, hm⟩)),
        ← Finset.sum_mul]
    have hslope := sum_hiddenWeight1D t y m j
    have hdt_ne : t ⟨m + 1, hm'⟩ - t ⟨m, hm⟩ ≠ 0 :=
      sub_ne_zero.mpr (ht (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))).ne'
    have hsec :
        secantSlope t y m j * (t ⟨m + 1, hm'⟩ - t ⟨m, hm⟩) =
          y ⟨m + 1, hm'⟩ j - y ⟨m, hm⟩ j := by
      dsimp only [secantSlope]
      split_ifs
      field_simp [hdt_ne]
    rw [hslope, hsec] at hsum_ite
    linarith [ih, hsum_ite]

private lemma exists_sorted_pointcloud {N n : ℕ} (V : Finset (EuclideanVec n))
    (hV : V.card = N) (u : EuclideanVec n)
    (hu : ∀ x ∈ V, ∀ y ∈ V, ⟪u, x⟫_ℝ = ⟪u, y⟫_ℝ → x = y) :
    ∃ (t : Fin N → ℝ) (v : Fin N → EuclideanVec n),
      (∀ {a b : Fin N}, a < b → t a < t b) ∧
      (∀ k : Fin N, v k ∈ V) ∧
      (∀ k : Fin N, ⟪u, v k⟫_ℝ = t k) ∧
      (∀ x ∈ V, ∃ m : Fin N, v m = x) := by
  classical
  let φ : EuclideanVec n → ℝ := fun x => ⟪u, x⟫_ℝ
  let T : Finset ℝ := V.image φ
  have hinj : Set.InjOn φ V := fun x hx y hy hxy => hu x hx y hy hxy
  have hTcard : T.card = N := (Finset.card_image_of_injOn hinj).trans hV
  let L : List ℝ := T.sort (· ≤ ·)
  have hLlen : L.length = N := (Finset.length_sort (r := (· ≤ ·))).trans hTcard
  let t : Fin N → ℝ := fun k => L[k.val]'(hLlen ▸ k.isLt)
  have ht : ∀ {a b : Fin N}, a < b → t a < t b := by
    intro a b hab
    have hpair : L.Pairwise (· ≤ ·) := Finset.pairwise_sort T (· ≤ ·)
    have hnodup : L.Nodup := Finset.sort_nodup T (· ≤ ·)
    have hle : t a ≤ t b :=
      (List.pairwise_iff_getElem.mp hpair) a.val b.val (hLlen ▸ a.isLt) (hLlen ▸ b.isLt) hab
    have hne : t a ≠ t b := by
      intro heq
      have hinjL := (List.nodup_iff_injective_getElem.mp hnodup)
        (a₁ := ⟨a.val, hLlen ▸ a.isLt⟩) (a₂ := ⟨b.val, hLlen ▸ b.isLt⟩) heq
      exact hab.ne (Fin.ext (Fin.mk.inj hinjL))
    exact lt_of_le_of_ne hle hne
  have hv_ex : ∀ k : Fin N, ∃ x ∈ V, φ x = t k := by
    intro k
    have hmemL : t k ∈ L := List.getElem_mem (hLlen ▸ k.isLt)
    have hmemT : t k ∈ T := (Finset.mem_sort (r := (· ≤ ·))).mp hmemL
    exact Finset.mem_image.mp hmemT
  choose v hv_mem hv_eq using hv_ex
  refine ⟨t, v, ht, hv_mem, hv_eq, fun x hx => ?_⟩
  have hmemT : φ x ∈ T := Finset.mem_image_of_mem φ hx
  have hmemL : φ x ∈ L := (Finset.mem_sort (r := (· ≤ ·))).mpr hmemT
  obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hmemL
  refine ⟨⟨i, hLlen ▸ hi⟩, ?_⟩
  exact hu (v ⟨i, hLlen ▸ hi⟩) (hv_mem _) x hx ((hv_eq _).trans hi_eq)

end ReLUInterpolation1D

/-! ### Main memorization theorem and Table 1 width counterexample -/

section MainMemorization

@[reducible]
private def twoLayerWidth (n m d : ℕ) : Fin 3 → ℕ
  | ⟨0, _⟩ => n
  | ⟨1, _⟩ => m
  | ⟨2, _⟩ => d

@[reducible]
private def twoLayerSpec (n m d : ℕ) : TauCeti.Neuromanifold.MLPSpec ℝ 2 where
  width := twoLayerWidth n m d
  activation := fun _ => relu

@[reducible]
private def twoLayerParams {n m d : ℕ}
    (W0 : Matrix (Fin m) (Fin n) ℝ) (b0 : Fin m → ℝ)
    (W1 : Matrix (Fin d) (Fin m) ℝ) (b1 : Fin d → ℝ) :
    (twoLayerSpec n m d).Parameters
  | ⟨0, _⟩ => (W0, b0)
  | ⟨1, _⟩ => (W1, b1)

private lemma twoLayerSpec_realize {n m d : ℕ}
    (W0 : Matrix (Fin m) (Fin n) ℝ) (b0 : Fin m → ℝ)
    (W1 : Matrix (Fin d) (Fin m) ℝ) (b1 : Fin d → ℝ)
    (x : Fin n → ℝ) (j : Fin d) :
    (twoLayerSpec n m d).realize (twoLayerParams W0 b0 W1 b1) x j =
      (W1 *ᵥ (fun k : Fin m => relu ((W0 *ᵥ x) k + b0 k))) j + b1 j := by
  rw [TauCeti.Neuromanifold.MLPSpec.realize_succ]
  have hpre :
      (twoLayerSpec n m d).evalPrefix (twoLayerParams W0 b0 W1 b1) x (Fin.last 1).castSucc =
        fun k : Fin m => relu ((W0 *ᵥ x) k + b0 k) := by
    change (twoLayerSpec n m d).evalPrefix (twoLayerParams W0 b0 W1 b1) x (Fin.succ 0) = _
    simp only [TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ, Fin.castSucc_zero,
      TauCeti.Neuromanifold.MLPSpec.evalPrefix_zero]
    rw [(twoLayerSpec n m d).layerActivation_of_lt 0 (by decide)]
    rfl
  rw [hpre]
  rfl

private lemma twoLayerSpec_width_pos {n m d : ℕ} (hn : 0 < n) (hm : 0 < m) (hd : 0 < d) :
    ∀ i : Fin 3, 0 < (twoLayerSpec n m d).width i := by
  intro i
  fin_cases i
  · exact hn
  · exact hm
  · exact hd

private lemma memorization_interpolation_one {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (V : Finset (EuclideanVec n)) (hV : V.card = 1)
    (fStar : EuclideanVec n → Hyperboloid d) :
    ∃ f : HNN n d,
      (∀ v ∈ V, f.eval v = fStar v) ∧
      (f.depth : ℝ) ≤ 2 * tableDepthBound n 1 V ∧
      (∀ i : Fin f.numHidden, f.layerWidth i.castSucc.succ ≤ tableWidthBound n d 1) ∧
      (2 ≤ 1 → f.width ≤ tableWidthBound n d 1) ∧
      (f.paramCount : ℝ) ≤ 2 * tableParamBound n d 1 V := by
  obtain ⟨v₀, rfl⟩ := Finset.card_eq_one.mp hV
  let bOut : Fin d → ℝ := fun j => piTangent d (logMap (originPoint d) (fStar v₀)) j
  let θ := twoLayerParams (0 : Matrix (Fin 1) (Fin n) ℝ) 0 (0 : Matrix (Fin d) (Fin 1) ℝ) bOut
  refine ⟨HNN.ofReLUMLP Nat.one_pos (twoLayerSpec n 1 d) rfl rfl
    (twoLayerSpec_width_pos hn Nat.one_pos hd) θ, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_singleton.mp hx]
    refine HNN.ofReLUMLP_eval_eq_of_realize_eq Nat.one_pos (twoLayerSpec n 1 d)
      (fun _ => rfl) rfl rfl (twoLayerSpec_width_pos hn Nat.one_pos hd) θ ?_
    funext j
    change (twoLayerSpec n 1 d).realize θ v₀.ofLp j = bOut j
    rw [twoLayerSpec_realize, Matrix.zero_mulVec, Pi.zero_apply, zero_add]
  · rw [HNN.ofReLUMLP_depth]
    exact_mod_cast two_le_two_mul_tableDepthBound Nat.one_pos {v₀}
  · intro i
    fin_cases i
    change 1 ≤ tableWidthBound n d 1
    rw [tableWidthBound_def]
    omega
  · intro h2
    omega
  · rw [HNN.ofReLUMLP_paramCount]
    have h0m : matZeroNorm (θ 0).1 = 0 := matZeroNorm_zero 1 n
    have h0v : vecZeroNorm (WithLp.toLp 2 (θ 0).2) = 0 := vecZeroNorm_zero 1
    have h1m : matZeroNorm (θ 1).1 = 0 := matZeroNorm_zero d 1
    have h1v : vecZeroNorm (WithLp.toLp 2 (θ 1).2) ≤ d := vecZeroNorm_le _
    have hsum :
        (∑ i : Fin 2, (matZeroNorm (θ i).1 + vecZeroNorm (WithLp.toLp 2 (θ i).2))) + (1 + 2) ≤
          d + 3 := by
      rw [Fin.sum_univ_two]
      omega
    have hcast :
        (((∑ i : Fin 2, (matZeroNorm (θ i).1 + vecZeroNorm (WithLp.toLp 2 (θ i).2))) +
            (1 + 2) : ℕ) : ℝ) ≤
          (d : ℝ) + 3 := by
      exact_mod_cast hsum
    exact hcast.trans (add_three_le_two_mul_tableParamBound_one hn hd {v₀})

private lemma memorization_interpolation_two_le {N n d : ℕ} (hN : 2 ≤ N) (hn : 0 < n)
    (hd : 0 < d) (V : Finset (EuclideanVec n)) (hV : V.card = N)
    (fStar : EuclideanVec n → Hyperboloid d) :
    ∃ f : HNN n d,
      (∀ v ∈ V, f.eval v = fStar v) ∧
      (f.depth : ℝ) ≤ 2 * tableDepthBound n N V ∧
      (∀ i : Fin f.numHidden, f.layerWidth i.castSucc.succ ≤ tableWidthBound n d N) ∧
      (2 ≤ N → f.width ≤ tableWidthBound n d N) ∧
      (f.paramCount : ℝ) ≤ 2 * tableParamBound n d N V := by
  obtain ⟨u, hu⟩ := exists_linear_separator hn V
  obtain ⟨t, v, ht, _, hv_eq, hv_cover⟩ := exists_sorted_pointcloud V hV u hu
  let M : ℕ := N - 1
  have hM : 0 < M := by omega
  let y : Fin N → (Fin d → ℝ) := fun m j =>
    piTangent d (logMap (originPoint d) (fStar (v m))) j
  let W0 : Matrix (Fin M) (Fin n) ℝ := Matrix.of fun _ i => u i
  let b0 : Fin M → ℝ := fun k => -t ⟨k.val, by omega⟩
  let W1 : Matrix (Fin d) (Fin M) ℝ := Matrix.of fun j k => hiddenWeight1D t y k.val j
  let b1 : Fin d → ℝ := y ⟨0, by omega⟩
  let θ := twoLayerParams W0 b0 W1 b1
  refine ⟨HNN.ofReLUMLP Nat.one_pos (twoLayerSpec n M d) rfl rfl
    (twoLayerSpec_width_pos hn hM hd) θ, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨m, rfl⟩ := hv_cover x hx
    refine HNN.ofReLUMLP_eval_eq_of_realize_eq Nat.one_pos (twoLayerSpec n M d)
      (fun _ => rfl) rfl rfl (twoLayerSpec_width_pos hn hM hd) θ ?_
    funext j
    change (twoLayerSpec n M d).realize θ (v m).ofLp j = y m j
    rw [twoLayerSpec_realize]
    have hrow : ∀ k : Fin M, (W0 *ᵥ (v m).ofLp) k + b0 k = t m - t ⟨k.val, by omega⟩ := by
      intro k
      rw [Matrix.mulVec_apply]
      have hdot : W0.row k ⬝ᵥ (v m).ofLp = t m := by
        rw [← hv_eq m, inner_euclideanVec_eq]
        rfl
      rw [hdot]
      rfl
    simp_rw [hrow]
    rw [Matrix.mulVec_apply, add_comm]
    have hdot1 : W1.row j ⬝ᵥ (fun k : Fin M => relu (t m - t ⟨k.val, by omega⟩)) =
        ∑ k : Fin M, hiddenWeight1D t y k.val j * relu (t m - t ⟨k.val, by omega⟩) := rfl
    rw [hdot1]
    exact reluInterp1D_eval hN t ht y m.val m.isLt j
  · rw [HNN.ofReLUMLP_depth]
    exact_mod_cast two_le_two_mul_tableDepthBound (by omega) V
  · intro i
    fin_cases i
    change M ≤ tableWidthBound n d N
    rw [tableWidthBound_def]
    have hMn : M ≤ n * (N - 1) := Nat.le_mul_of_pos_left M hn
    omega
  · intro _
    rw [HNN.ofReLUMLP_width, tableWidthBound_def]
    refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · change n ≤ n * (N - 1) + max d 12
      have hN1 : 1 ≤ N - 1 := by omega
      have hnle : n ≤ n * (N - 1) := Nat.le_mul_of_pos_right n hN1
      omega
    · change M ≤ n * (N - 1) + max d 12
      have hMn : M ≤ n * (N - 1) := Nat.le_mul_of_pos_left M hn
      omega
    · change d ≤ n * (N - 1) + max d 12
      have hdle : d ≤ max d 12 := le_max_left d 12
      omega
  · rw [HNN.ofReLUMLP_paramCount]
    have h0m : matZeroNorm (θ 0).1 ≤ M * n := matZeroNorm_le W0
    have h0v : vecZeroNorm (WithLp.toLp 2 (θ 0).2) ≤ M := vecZeroNorm_le _
    have h1m : matZeroNorm (θ 1).1 ≤ d * M := matZeroNorm_le W1
    have h1v : vecZeroNorm (WithLp.toLp 2 (θ 1).2) ≤ d := vecZeroNorm_le _
    have hsum :
        (∑ i : Fin 2, (matZeroNorm (θ i).1 + vecZeroNorm (WithLp.toLp 2 (θ i).2))) + (1 + 2) ≤
          (n + d + 1) * (N - 1) + d + 3 := by
      rw [Fin.sum_univ_two]
      have hmul : M * n + M + d * M = (n + d + 1) * (N - 1) := by
        dsimp [M]
        ring
      omega
    have hcast :
        (((∑ i : Fin 2, (matZeroNorm (θ i).1 + vecZeroNorm (WithLp.toLp 2 (θ i).2))) +
            (1 + 2) : ℕ) : ℝ) ≤
          ((n + d + 1 : ℕ) : ℝ) * ((N - 1 : ℕ) : ℝ) + (d : ℝ) + 3 := by
      exact_mod_cast hsum
    exact hcast.trans (linear_bound_le_two_mul_tableParamBound hn hd hN V)

/-- Quantitative pointcloud memorization for hyperbolic neural networks: any map
`fStar : EuclideanVec n → Hyperboloid d` on an `N`-point cloud `V` (`0 < N`) is exactly
interpolated on `V` by a `1`-hidden-layer `ReLU` HNN satisfying the complexity-table depth,
hidden-width, width (for `2 ≤ N`), and trainable-parameter bounds. -/
theorem memorization_interpolation {N n d : ℕ} (hN : 0 < N) (hn : 0 < n) (hd : 0 < d)
    (V : Finset (EuclideanVec n)) (hV : V.card = N)
    (fStar : EuclideanVec n → Hyperboloid d) :
    ∃ f : HNN n d,
      (∀ v ∈ V, f.eval v = fStar v) ∧
      (f.depth : ℝ) ≤ 2 * tableDepthBound n N V ∧
      (∀ i : Fin f.numHidden, f.layerWidth i.castSucc.succ ≤ tableWidthBound n d N) ∧
      (2 ≤ N → f.width ≤ tableWidthBound n d N) ∧
      (f.paramCount : ℝ) ≤ 2 * tableParamBound n d N V := by
  rcases Nat.eq_or_lt_of_le hN with rfl | h1N
  · exact memorization_interpolation_one hn hd V hV fStar
  · exact memorization_interpolation_two_le h1N hn hd V hV fStar

/-- Counterexample to the unguarded complexity-table width bound at `N = 1`: when `n = 13` and
`d = 1`, `tableWidthBound 13 1 1 = 12`, whereas every HNN `f : HNN 13 1` has `13 ≤ f.width`. -/
theorem not_exists_hnn_width_le_table_at_one :
    ¬ ∃ f : HNN 13 1, f.width ≤ tableWidthBound 13 1 1 := by
  rintro ⟨f, hf⟩
  have h13 : 13 ≤ f.width := HNN.width_ge_input f
  have h12 : tableWidthBound 13 1 1 = 12 := rfl
  omega

end MainMemorization

end Papers.arxiv_2308_09250
