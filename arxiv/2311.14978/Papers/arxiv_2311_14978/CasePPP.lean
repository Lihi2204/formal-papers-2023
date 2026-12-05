module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Schweiger, "On Moebius maps which are
   characterised by the configuration ot their dual maps", arXiv:2311.14978 (v1),
   https://arxiv.org/abs/2311.14978. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2311_14978.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 1: Piecewise Fractional Linear Maps of Type `(+, +, +)`

Formalization of Section 1 (`lines 90-159`) of Fritz Schweiger, *On Moebius maps which are
characterised by the configuration of their dual maps* (`arXiv:2311.14978`, 2023).

## Main declarations
- `pppTwoBranchM1`, `pppTwoBranchM2`, `pppTwoBranchDensity`, `casePPP_twoBranch_invariant`:
  two-branch map `V_l(x) = l*x / (1 + (2l - 1)*x)`, `V_β(x) = 1 / (2 - x)` and its invariant
  density `h(x) = 1 / ((1 - l + (2l - 1)*x) * (1 - x))`.
- `casePPP_Vbeta_iterate`, `pppOneStepSeries`, `casePPP_oneStep_series_invariant`: `n`-th iterate
  `V_β^n(x) = (n - (n - 1)*x) / (n + 1 - n*x)` and the 1-step extension infinite-series density.
- `pppThreeM1`, `pppThreeM2`, `pppThreeM3`, `casePPP_hasSigns`: three-branch family of type
  `(+, +, +)` on the partition `0 < 1/2 < 2/3 < 1`.
- `casePPP_lemma2_fixedPoints`, `casePPP_lemma3_eta_neg1`, `casePPP_lemma3_eta_half`,
  `casePPP_lemma4_greater_fixedPoint`: Lemmas 2, 3, and 4 characterizing the fixed points of
  `V_l*`, `V_μ*`, and `V_ν*`.
- `casePPP_lemma5_sharp`, `casePPP_lemma5_counterexample`: sharp classification for Lemma 5 and
  explicit counterexample at `(l, m, v, η) = (1/2, 1/2, 3, -1)` where `l = m` but `v ≠ 1`.
- `casePPP_theorem1_naturalDual`, `casePPP_theorem1_oneStep`: Theorem 1 (natural-dual case
  `ξ = η` vs. 1-step extension case `ξ ≠ η` with `v = 1`).

## Source correspondence
- Compiled `main.tex` (`arXiv:2311.14978`), Section 1 (lines 90-159):
  Lemmas 2-5 and Theorem 1.

## Formalization Notes
- In Lemma 5 (`line 133`) and Theorem 1 (`line 154`), the source states `l = m → v = 1` (and
  `ξ ≠ η → l = m ∧ v = 1`) under the hypotheses `V_m*(η) = V_l*(η)` and `V_m*(ξ) = V_{ll}*(η)`.
  When `η = -1`, both equations reduce identically to `l = m` for any `v ≥ 1` (for example,
  `l = m = 1/2`, `v = 3`, `η = -1` gives `ξ = 0 ≠ -1 = η` with `v = 3 ≠ 1`). Adding `v = 1`
  (equivalently, `η = (v - 3)/2` at `η = -1`) restores the 1-step extension conclusion.
-/

@[expose] public section

namespace Papers.arxiv_2311_14978

/-- First branch matrix `M_l = [[1, 2l - 1], [0, l]]` of the two-branch `(+, +)` map. -/
def pppTwoBranchM1 (l : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mobiusMatrix 1 (2 * l - 1) 0 l

/-- Second branch matrix `M_β = [[2, -1], [1, 0]]` corresponding to `V_β(x) = 1 / (2 - x)`. -/
def pppTwoBranchM2 : Matrix (Fin 2) (Fin 2) ℝ :=
  mobiusMatrix 2 (-1) 1 0

/-- Invariant density `h(x) = 1 / ((1 - l + (2l - 1)*x) * (1 - x))` of the two-branch `(+, +)`
map (`line 92`). -/
noncomputable def pppTwoBranchDensity (l x : ℝ) : ℝ :=
  1 / ((1 - l + (2 * l - 1) * x) * (1 - x))

/-- Unfolding lemma for `pppTwoBranchDensity`. -/
theorem pppTwoBranchDensity_def (l x : ℝ) :
    pppTwoBranchDensity l x = 1 / ((1 - l + (2 * l - 1) * x) * (1 - x)) := rfl

/-- Verification that `pppTwoBranchDensity l` is an invariant density on `(0, 1)` for the
two-branch map `(V_l, V_β)` when `0 < l < 1` (`line 92`). -/
theorem casePPP_twoBranch_invariant {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    IsInvariantDensityTwoM (pppTwoBranchM1 l) pppTwoBranchM2
      (pppTwoBranchDensity l) (Set.Ioo 0 1) := by
  intro x hx
  rcases hx with ⟨hx0, hx1⟩
  have hd1 : 1 + (2 * l - 1) * x ≠ 0 := by nlinarith
  have hd2 : 2 - x ≠ 0 := by linarith
  have ha : 1 - l + (2 * l - 1) * x ≠ 0 := by nlinarith
  have hb : 1 + (l - 1) * x ≠ 0 := by nlinarith
  have hc : 1 - x ≠ 0 := by linarith
  simp only [pppTwoBranchM1, pppTwoBranchM2, pppTwoBranchDensity,
    mobiusEval_matrix, mobiusJacobian_matrix]
  have h1a : 1 - l + (2 * l - 1) * ((0 + l * x) / (1 + (2 * l - 1) * x)) =
      (1 - l + (2 * l - 1) * x) / (1 + (2 * l - 1) * x) := by
    rw [mul_div_assoc', add_div' _ _ _ hd1]
    congr 1; ring
  have h1b : 1 - (0 + l * x) / (1 + (2 * l - 1) * x) =
      (1 + (l - 1) * x) / (1 + (2 * l - 1) * x) := by
    rw [sub_div' hd1]
    congr 1; ring
  have h2eq : 2 + (-1 : ℝ) * x = 2 - x := by ring
  have h2a : 1 - l + (2 * l - 1) * ((1 + 0 * x) / (2 + (-1) * x)) =
      (1 + (l - 1) * x) / (2 - x) := by
    rw [h2eq, mul_div_assoc', add_div' _ _ _ hd2]
    congr 1; ring
  have h2b : 1 - (1 + 0 * x) / (2 + (-1) * x) = (1 - x) / (2 - x) := by
    rw [h2eq, sub_div' hd2]
    congr 1; ring
  have hdet1 : |1 * l - (2 * l - 1) * 0| = l := by
    have : 1 * l - (2 * l - 1) * 0 = l := by ring
    rw [this, abs_of_pos hl0]
  have hdet2 : |(2 : ℝ) * 0 - (-1) * 1| = 1 := by norm_num
  rw [h1a, h1b, h2a, h2b, hdet1, hdet2, h2eq]
  have hsq1 : (1 + (2 * l - 1) * x) ^ 2 ≠ 0 := pow_ne_zero 2 hd1
  have hsq2 : (2 - x) ^ 2 ≠ 0 := pow_ne_zero 2 hd2
  have ht1 : 1 / ((1 - l + (2 * l - 1) * x) / (1 + (2 * l - 1) * x) *
      ((1 + (l - 1) * x) / (1 + (2 * l - 1) * x))) *
      (l / (1 + (2 * l - 1) * x) ^ 2) =
      l / ((1 - l + (2 * l - 1) * x) * (1 + (l - 1) * x)) := by
    rw [div_mul_div_comm]
    congr 1
    · ring
    · rw [div_mul_div_comm, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hd1 hd1)]
      ring
  have ht2 : 1 / ((1 + (l - 1) * x) / (2 - x) * ((1 - x) / (2 - x))) *
      (1 / (2 - x) ^ 2) =
      1 / ((1 + (l - 1) * x) * (1 - x)) := by
    field_simp [hd2, hb, hc]
  rw [ht1, ht2, div_add_div _ _ (mul_ne_zero ha hb) (mul_ne_zero hb hc)]
  refine (div_eq_div_iff (mul_ne_zero (mul_ne_zero ha hb) (mul_ne_zero hb hc))
    (mul_ne_zero ha hc)).mpr ?_
  ring

/-- Matrix power `M_β^n` for `V_β(x) = 1 / (2 - x)` (`line 158`). -/
def pppVbetaPowMatrix (n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mobiusMatrix ((n : ℝ) + 1) (-(n : ℝ)) (n : ℝ) (-((n : ℝ) - 1))

/-- Explicit iterate formula `V_β^n(x) = (n - (n - 1)*x) / (n + 1 - n*x)` for `x < 1`
(`line 158`). -/
theorem casePPP_Vbeta_iterate (n : ℕ) {x : ℝ} (hx : x < 1) :
    (mobiusEval pppTwoBranchM2)^[n] x =
      ((n : ℝ) - ((n : ℝ) - 1) * x) / ((n : ℝ) + 1 - (n : ℝ) * x) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    have hden : (n : ℝ) + 1 - (n : ℝ) * x ≠ 0 := by
      have : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    simp only [pppTwoBranchM2, mobiusEval_matrix]
    have hsub : 2 + (-1 : ℝ) * (((n : ℝ) - ((n : ℝ) - 1) * x) / ((n : ℝ) + 1 - (n : ℝ) * x)) =
        (((n + 1 : ℕ) : ℝ) + 1 - ((n + 1 : ℕ) : ℝ) * x) / ((n : ℝ) + 1 - (n : ℝ) * x) := by
      have hneg : 2 + (-1 : ℝ) * (((n : ℝ) - ((n : ℝ) - 1) * x) / ((n : ℝ) + 1 - (n : ℝ) * x)) =
          2 - (((n : ℝ) - ((n : ℝ) - 1) * x) / ((n : ℝ) + 1 - (n : ℝ) * x)) := by ring
      rw [hneg, sub_div' hden]
      congr 1
      push_cast
      ring
    have hnum0 :
        (1 : ℝ) + 0 * (((n : ℝ) - ((n : ℝ) - 1) * x) / ((n : ℝ) + 1 - (n : ℝ) * x)) = 1 := by
      ring
    rw [hsub, hnum0, one_div_div]
    congr 1
    push_cast
    ring

/-- The `n`-th term `h(V_β^n x) * ω_β^n(x)` in the 1-step extension series (`lines 94-95`):
`h(V_β^n x) * ω_β^n(x) = (1 / (1 - x)) * (1 / ((n - 1)*l + 1 - ((n - 2)*l + 1)*x))`. -/
theorem casePPP_oneStep_term (n : ℕ) {l x : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (hx0 : 0 < x) (hx1 : x < 1) :
    pppTwoBranchDensity l (mobiusEval (pppVbetaPowMatrix n) x) *
        mobiusJacobian (pppVbetaPowMatrix n) x =
      (1 / (1 - x)) *
        (1 / (((n : ℝ) - 1) * l + 1 - (((n : ℝ) - 2) * l + 1) * x)) := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hden : (n : ℝ) + 1 + -(n : ℝ) * x ≠ 0 := by nlinarith
  have hdet : ((n : ℝ) + 1) * -((n : ℝ) - 1) - -(n : ℝ) * (n : ℝ) = 1 := by ring
  have hlin1 : 1 - l + (2 * l - 1) * (((n : ℝ) + -((n : ℝ) - 1) * x) /
      ((n : ℝ) + 1 + -(n : ℝ) * x)) =
      (((n : ℝ) - 1) * l + 1 - (((n : ℝ) - 2) * l + 1) * x) /
        ((n : ℝ) + 1 + -(n : ℝ) * x) := by
    rw [mul_div_assoc', add_div' _ _ _ hden]
    congr 1; ring
  have hlin2 : 1 - (((n : ℝ) + -((n : ℝ) - 1) * x) / ((n : ℝ) + 1 + -(n : ℝ) * x)) =
      (1 - x) / ((n : ℝ) + 1 + -(n : ℝ) * x) := by
    rw [sub_div' hden]
    congr 1; ring
  have ha' : ((n : ℝ) - 1) * l + 1 - (((n : ℝ) - 2) * l + 1) * x ≠ 0 := by
    have hpos : 0 < (1 - l) * (1 - x) + (n : ℝ) * l * (1 - x) + l * x := by
      have : 0 < (1 - l) * (1 - x) := mul_pos (sub_pos.mpr hl1) (sub_pos.mpr hx1)
      have : 0 ≤ (n : ℝ) * l * (1 - x) := by positivity
      have : 0 < l * x := mul_pos hl0 hx0
      linarith
    have heq : ((n : ℝ) - 1) * l + 1 - (((n : ℝ) - 2) * l + 1) * x =
        (1 - l) * (1 - x) + (n : ℝ) * l * (1 - x) + l * x := by ring
    rw [heq]; exact hpos.ne'
  have hc' : 1 - x ≠ 0 := by linarith
  have hsq : ((n : ℝ) + 1 + -(n : ℝ) * x) ^ 2 ≠ 0 := pow_ne_zero 2 hden
  simp only [pppTwoBranchDensity, pppVbetaPowMatrix, mobiusEval_matrix, mobiusJacobian_matrix]
  rw [hlin1, hlin2, hdet]
  have habs1 : |(1 : ℝ)| = 1 := abs_one
  have hdenom_eq :
      (((n : ℝ) - 1) * l + 1 - (((n : ℝ) - 2) * l + 1) * x) / ((n : ℝ) + 1 + -(n : ℝ) * x) *
        ((1 - x) / ((n : ℝ) + 1 + -(n : ℝ) * x)) *
        ((n : ℝ) + 1 + -(n : ℝ) * x) ^ 2 =
      (1 - x) * (((n : ℝ) - 1) * l + 1 - (((n : ℝ) - 2) * l + 1) * x) := by
    rw [div_mul_div_comm, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hden hden)]
    ring
  rw [habs1, div_mul_div_comm, hdenom_eq, one_mul, one_div_mul_one_div]

/-- Helper: positivity of the denominator `(n - 1)*l + 1 - ((n - 2)*l + 1)*x` for `0 < l < 1` and
`0 < x < 1`. -/
private lemma ppp_series_denom_pos (n : ℕ) {l x : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (hx0 : 0 < x) (hx1 : x < 1) :
    0 < ((n : ℝ) - 1) * l + 1 - (((n : ℝ) - 2) * l + 1) * x := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hrew : ((n : ℝ) - 1) * l + 1 - (((n : ℝ) - 2) * l + 1) * x =
      (1 - l) * (1 - x) + (n : ℝ) * l * (1 - x) + l * x := by ring
  rw [hrew]
  have h1 : 0 < (1 - l) * (1 - x) := mul_pos (sub_pos.mpr hl1) (sub_pos.mpr hx1)
  have h2 : 0 ≤ (n : ℝ) * l * (1 - x) := by positivity
  have h3 : 0 < l * x := mul_pos hl0 hx0
  linarith

/-- Single term `(-1)^n / ((n - 1)*l + 1 - ((n - 2)*l + 1)*x)` of the alternating series in
Section 1 (`lines 94-95`, `155-156`). -/
noncomputable def pppOneStepTerm (l x : ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n / (((n : ℝ) - 1) * l + 1 - (((n : ℝ) - 2) * l + 1) * x)

/-- Explicit infinite-series density `g(x) = (1 / (1 - x)) * ∑_{n=0}^∞ (-1)^n /
((n - 1)*l + 1 - ((n - 2)*l + 1)*x)` for the 1-step extension in case `(+, +, +)`
(`lines 94-95`, `155-156`), represented via paired consecutive terms so the `tsum` is
unconditionally summable and coincides with the limit of partial sums. -/
noncomputable def pppOneStepSeries (l x : ℝ) : ℝ :=
  (1 / (1 - x)) * ∑' m : ℕ, (pppOneStepTerm l x (2 * m) + pppOneStepTerm l x (2 * m + 1))

/-- Unfolding lemma for `pppOneStepSeries`. -/
theorem pppOneStepSeries_def (l x : ℝ) :
    pppOneStepSeries l x =
      (1 / (1 - x)) *
        ∑' m : ℕ, (pppOneStepTerm l x (2 * m) + pppOneStepTerm l x (2 * m + 1)) := rfl

/-- Unconditional summability of the paired terms `pppOneStepTerm l x (2 * m) +
pppOneStepTerm l x (2 * m + 1)` and convergence of the partial sums
`∑ n ∈ Finset.range N, pppOneStepTerm l x n` to the paired sum for `0 < l < 1` and `x ∈ (0, 1)`. -/
theorem casePPP_oneStep_series_summable {l x : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (hx0 : 0 < x) (hx1 : x < 1) :
    Summable (fun m : ℕ ↦ pppOneStepTerm l x (2 * m) + pppOneStepTerm l x (2 * m + 1)) ∧
    Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, pppOneStepTerm l x n)
      Filter.atTop
      (nhds (∑' m : ℕ, (pppOneStepTerm l x (2 * m) + pppOneStepTerm l x (2 * m + 1)))) := by
  let a : ℕ → ℝ := fun n ↦ 1 / (((n : ℝ) - 1) * l + 1 - (((n : ℝ) - 2) * l + 1) * x)
  have ha_nonneg : ∀ n : ℕ, 0 ≤ a n := fun n ↦
    le_of_lt (one_div_pos.mpr (ppp_series_denom_pos n hl0 hl1 hx0 hx1))
  have ha_anti : Antitone a := by
    intro m n hmn
    dsimp only [a]
    refine one_div_le_one_div_of_le (ppp_series_denom_pos m hl0 hl1 hx0 hx1) ?_
    have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    have : 0 ≤ ((n : ℝ) - (m : ℝ)) * (l * (1 - x)) := by
      have : 0 ≤ (n : ℝ) - (m : ℝ) := sub_nonneg.mpr hmn'
      have : 0 ≤ l * (1 - x) := by nlinarith
      positivity
    linarith
  have hpair_eq : ∀ m : ℕ,
      pppOneStepTerm l x (2 * m) + pppOneStepTerm l x (2 * m + 1) = a (2 * m) - a (2 * m + 1) := by
    intro m
    simp only [pppOneStepTerm, a]
    have hp1 : (-1 : ℝ) ^ (2 * m) = 1 := Even.neg_one_pow (even_two_mul m)
    have hp2 : (-1 : ℝ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
    rw [hp1, hp2]
    ring
  have hpair_nonneg : ∀ m : ℕ,
      0 ≤ pppOneStepTerm l x (2 * m) + pppOneStepTerm l x (2 * m + 1) := by
    intro m
    rw [hpair_eq]
    exact sub_nonneg.mpr (ha_anti (by omega))
  have hpair_sum : Summable
      (fun m : ℕ ↦ pppOneStepTerm l x (2 * m) + pppOneStepTerm l x (2 * m + 1)) := by
    refine summable_of_sum_range_le (c := a 0) hpair_nonneg (fun N ↦ ?_)
    have hle : ∑ m ∈ Finset.range N, (pppOneStepTerm l x (2 * m) + pppOneStepTerm l x (2 * m + 1)) ≤
        ∑ k ∈ Finset.range (2 * N), (a k - a (k + 1)) := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, hpair_eq N,
          show 2 * (N + 1) = (2 * N + 1) + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ]
        have hstep : 0 ≤ a (2 * N + 1) - a (2 * N + 1 + 1) :=
          sub_nonneg.mpr (ha_anti (by omega))
        linarith
    have htele : ∑ k ∈ Finset.range (2 * N), (a k - a (k + 1)) = a 0 - a (2 * N) :=
      Finset.sum_range_sub' a (2 * N)
    linarith [ha_nonneg (2 * N)]
  refine ⟨hpair_sum, ?_⟩
  have ha_lim : Filter.Tendsto a Filter.atTop (nhds 0) := by
    have hconst : Filter.Tendsto (fun _ : ℕ ↦ (1 - l) * (1 - x) + l * x)
        Filter.atTop (nhds ((1 - l) * (1 - x) + l * x)) := tendsto_const_nhds
    have hslope : 0 < l * (1 - x) := mul_pos hl0 (sub_pos.mpr hx1)
    have hlin : Filter.Tendsto
        (fun n : ℕ ↦ ((1 - l) * (1 - x) + l * x) + (l * (1 - x)) * (n : ℝ))
        Filter.atTop Filter.atTop :=
      hconst.add_atTop (Filter.Tendsto.const_mul_atTop hslope tendsto_natCast_atTop_atTop)
    have heq : (fun n : ℕ ↦ 1 / (((n : ℝ) - 1) * l + 1 - (((n : ℝ) - 2) * l + 1) * x)) =
        (fun n : ℕ ↦ 1 / (((1 - l) * (1 - x) + l * x) + (l * (1 - x)) * (n : ℝ))) := by
      ext n; congr 1; ring
    dsimp only [a]
    rw [heq]
    exact tendsto_const_nhds.div_atTop hlin
  rcases ha_anti.tendsto_alternating_series_of_tendsto_zero ha_lim with ⟨S_lim, hS⟩
  have hS_term : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, pppOneStepTerm l x n)
      Filter.atTop (nhds S_lim) := by
    simpa only [pppOneStepTerm, a, mul_one_div] using hS
  have hS_even : Filter.Tendsto
      (fun M : ℕ ↦ ∑ m ∈ Finset.range M,
        (pppOneStepTerm l x (2 * m) + pppOneStepTerm l x (2 * m + 1)))
      Filter.atTop (nhds S_lim) := by
    have hsub := hS_term.comp
      (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩ :
        Filter.Tendsto (fun M : ℕ ↦ 2 * M) Filter.atTop Filter.atTop)
    have heq : (fun M : ℕ ↦ ∑ m ∈ Finset.range M,
        (pppOneStepTerm l x (2 * m) + pppOneStepTerm l x (2 * m + 1))) =
        (fun M : ℕ ↦ ∑ n ∈ Finset.range (2 * M), pppOneStepTerm l x n) := by
      ext M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, ih, show 2 * (M + 1) = (2 * M + 1) + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ]
        ring
    rw [heq]
    exact hsub
  have hS_tsum := hpair_sum.hasSum.tendsto_sum_nat
  have hlim_eq : (∑' m : ℕ, (pppOneStepTerm l x (2 * m) + pppOneStepTerm l x (2 * m + 1))) =
      S_lim := tendsto_nhds_unique hS_tsum hS_even
  rwa [hlim_eq]

/-- Functional equation `h(x) = g(x) + g(V_β x) * ω_β(x)` satisfied by `pppOneStepSeries`
(`line 78`). -/
theorem casePPP_oneStep_series_rel {l x : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (hx0 : 0 < x) (hx1 : x < 1) :
    pppTwoBranchDensity l x =
      pppOneStepSeries l x +
        pppOneStepSeries l (mobiusEval pppTwoBranchM2 x) * mobiusJacobian pppTwoBranchM2 x := by
  have hd2 : 2 - x ≠ 0 := by linarith
  have hx1' : 1 - x ≠ 0 := by linarith
  have hVb_pos : 0 < 1 / (2 - x) := div_pos zero_lt_one (by linarith)
  have hVb_lt1 : 1 / (2 - x) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hs0 := (casePPP_oneStep_series_summable hl0 hl1 hx0 hx1).1
  have hs1 := (casePPP_oneStep_series_summable hl0 hl1 hVb_pos hVb_lt1).1
  have hshift_single : ∀ k : ℕ,
      (1 / (1 - 1 / (2 - x))) * pppOneStepTerm l (1 / (2 - x)) k *
        (|(2 : ℝ) * 0 - (-1) * 1| / (2 + (-1) * x) ^ 2) =
      -((1 / (1 - x)) * pppOneStepTerm l x (k + 1)) := by
    intro k
    have h1sub : 1 - 1 / (2 - x) = (1 - x) / (2 - x) := by
      rw [sub_div' hd2]; congr 1; ring
    have hden_k : ((k : ℝ) - 1) * l + 1 - (((k : ℝ) - 2) * l + 1) * (1 / (2 - x)) =
        ((((k + 1 : ℕ) : ℝ) - 1) * l + 1 - ((((k + 1 : ℕ) : ℝ) - 2) * l + 1) * x) / (2 - x) := by
      rw [mul_div_assoc', sub_div' hd2]
      congr 1; push_cast; ring
    have habs : |(2 : ℝ) * 0 - (-1) * 1| = 1 := by norm_num
    have h2eq : (2 : ℝ) + (-1) * x = 2 - x := by ring
    have ha_ne : (((k + 1 : ℕ) : ℝ) - 1) * l + 1 - ((((k + 1 : ℕ) : ℝ) - 2) * l + 1) * x ≠ 0 :=
      (ppp_series_denom_pos (k + 1) hl0 hl1 hx0 hx1).ne'
    have hsq : (2 - x) ^ 2 ≠ 0 := pow_ne_zero 2 hd2
    simp only [pppOneStepTerm]
    rw [h1sub, hden_k, habs, h2eq, one_div_div, div_div_eq_mul_div, pow_succ,
      div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, ← neg_div]
    refine (div_eq_div_iff
      (mul_ne_zero (mul_ne_zero hx1' ha_ne) (mul_ne_zero (pow_ne_zero 1 hd2) hd2))
      (mul_ne_zero hx1' ha_ne)).mpr ?_
    ring
  simp only [pppOneStepSeries, pppTwoBranchM2, mobiusEval_matrix, mobiusJacobian_matrix]
  have h1eq : ((1 : ℝ) + 0 * x) / (2 + (-1) * x) = 1 / (2 - x) := by
    have : (2 : ℝ) + (-1) * x = 2 - x := by ring
    rw [this]; ring
  rw [h1eq, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_right]
  have hshift_pair : (fun m : ℕ ↦
      (1 / (1 - 1 / (2 - x))) *
        (pppOneStepTerm l (1 / (2 - x)) (2 * m) + pppOneStepTerm l (1 / (2 - x)) (2 * m + 1)) *
        (|(2 : ℝ) * 0 - (-1) * 1| / (2 + (-1) * x) ^ 2)) =
      (fun m : ℕ ↦
        -((1 / (1 - x)) * pppOneStepTerm l x (2 * m + 1) +
          (1 / (1 - x)) * pppOneStepTerm l x (2 * m + 2))) := by
    ext m
    calc
      (1 / (1 - 1 / (2 - x))) *
          (pppOneStepTerm l (1 / (2 - x)) (2 * m) + pppOneStepTerm l (1 / (2 - x)) (2 * m + 1)) *
          (|(2 : ℝ) * 0 - (-1) * 1| / (2 + (-1) * x) ^ 2)
          = (1 / (1 - 1 / (2 - x))) * pppOneStepTerm l (1 / (2 - x)) (2 * m) *
              (|(2 : ℝ) * 0 - (-1) * 1| / (2 + (-1) * x) ^ 2) +
            (1 / (1 - 1 / (2 - x))) * pppOneStepTerm l (1 / (2 - x)) (2 * m + 1) *
              (|(2 : ℝ) * 0 - (-1) * 1| / (2 + (-1) * x) ^ 2) := by ring
      _ = -((1 / (1 - x)) * pppOneStepTerm l x (2 * m + 1)) +
            -((1 / (1 - x)) * pppOneStepTerm l x (2 * m + 2)) := by
          rw [hshift_single (2 * m), hshift_single (2 * m + 1)]
      _ = -((1 / (1 - x)) * pppOneStepTerm l x (2 * m + 1) +
            (1 / (1 - x)) * pppOneStepTerm l x (2 * m + 2)) := by ring
  rw [hshift_pair, tsum_neg]
  have hs0_mul : Summable (fun m : ℕ ↦
      (1 / (1 - x)) * (pppOneStepTerm l x (2 * m) + pppOneStepTerm l x (2 * m + 1))) :=
    hs0.mul_left _
  have hregrp : ∀ M : ℕ,
      (∑ m ∈ Finset.range M,
          (1 / (1 - x)) * (pppOneStepTerm l x (2 * m) + pppOneStepTerm l x (2 * m + 1))) +
        -(∑ m ∈ Finset.range M,
          ((1 / (1 - x)) * pppOneStepTerm l x (2 * m + 1) +
            (1 / (1 - x)) * pppOneStepTerm l x (2 * m + 2))) =
      (1 / (1 - x)) * pppOneStepTerm l x 0 - (1 / (1 - x)) * pppOneStepTerm l x (2 * M) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, show 2 * (M + 1) = 2 * M + 2 by omega]
      linarith
  have hs1_neg : Summable (fun m : ℕ ↦
      ((1 / (1 - x)) * pppOneStepTerm l x (2 * m + 1) +
        (1 / (1 - x)) * pppOneStepTerm l x (2 * m + 2))) := by
    have hneg_sum : Summable (fun m : ℕ ↦
        -((1 / (1 - x)) * pppOneStepTerm l x (2 * m + 1) +
          (1 / (1 - x)) * pppOneStepTerm l x (2 * m + 2))) := by
      rw [← hshift_pair]
      exact (hs1.mul_left (1 / (1 - 1 / (2 - x)))).mul_right
        (|(2 : ℝ) * 0 - (-1) * 1| / (2 + (-1) * x) ^ 2)
    exact summable_neg_iff.mp hneg_sum
  have ht_lhs : Filter.Tendsto (fun M : ℕ ↦
      (∑ m ∈ Finset.range M,
          (1 / (1 - x)) * (pppOneStepTerm l x (2 * m) + pppOneStepTerm l x (2 * m + 1))) +
        -(∑ m ∈ Finset.range M,
          ((1 / (1 - x)) * pppOneStepTerm l x (2 * m + 1) +
            (1 / (1 - x)) * pppOneStepTerm l x (2 * m + 2))))
      Filter.atTop
      (nhds ((∑' m : ℕ,
          (1 / (1 - x)) * (pppOneStepTerm l x (2 * m) + pppOneStepTerm l x (2 * m + 1))) +
        -(∑' m : ℕ,
          ((1 / (1 - x)) * pppOneStepTerm l x (2 * m + 1) +
            (1 / (1 - x)) * pppOneStepTerm l x (2 * m + 2))))) :=
    hs0_mul.hasSum.tendsto_sum_nat.add hs1_neg.hasSum.tendsto_sum_nat.neg
  have ht_tail : Filter.Tendsto (fun M : ℕ ↦ (1 / (1 - x)) * pppOneStepTerm l x (2 * M))
      Filter.atTop (nhds 0) := by
    have hconst : Filter.Tendsto (fun _ : ℕ ↦ (1 - l) * (1 - x) + l * x)
        Filter.atTop (nhds ((1 - l) * (1 - x) + l * x)) := tendsto_const_nhds
    have hslope : 0 < l * (1 - x) := mul_pos hl0 (sub_pos.mpr hx1)
    have h2m : Filter.Tendsto (fun M : ℕ ↦ ((2 * M : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp
        (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)
    have hlin : Filter.Tendsto
        (fun M : ℕ ↦ ((1 - l) * (1 - x) + l * x) + (l * (1 - x)) * ((2 * M : ℕ) : ℝ))
        Filter.atTop Filter.atTop :=
      hconst.add_atTop (Filter.Tendsto.const_mul_atTop hslope h2m)
    have hnorm : Filter.Tendsto (fun M : ℕ ↦ ‖pppOneStepTerm l x (2 * M)‖)
        Filter.atTop (nhds 0) := by
      have heq_n : (fun M : ℕ ↦ ‖pppOneStepTerm l x (2 * M)‖) =
          (fun M : ℕ ↦
            1 / ((((2 * M : ℕ) : ℝ) - 1) * l + 1 - ((((2 * M : ℕ) : ℝ) - 2) * l + 1) * x)) := by
        ext M
        simp only [pppOneStepTerm, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow]
        rw [abs_of_pos (ppp_series_denom_pos (2 * M) hl0 hl1 hx0 hx1)]
      rw [heq_n]
      have h0 : Filter.Tendsto
          (fun M : ℕ ↦ 1 / (((1 - l) * (1 - x) + l * x) + (l * (1 - x)) * ((2 * M : ℕ) : ℝ)))
          Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hlin
      have heq : (fun M : ℕ ↦
          1 / ((((2 * M : ℕ) : ℝ) - 1) * l + 1 - ((((2 * M : ℕ) : ℝ) - 2) * l + 1) * x)) =
          (fun M : ℕ ↦
            1 / (((1 - l) * (1 - x) + l * x) + (l * (1 - x)) * ((2 * M : ℕ) : ℝ))) := by
        ext M; congr 1; ring
      simpa only [heq] using h0
    have ht0 : Filter.Tendsto (fun M : ℕ ↦ pppOneStepTerm l x (2 * M)) Filter.atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
    simpa using ht0.const_mul (1 / (1 - x))
  have ht_rhs : Filter.Tendsto (fun M : ℕ ↦
      (1 / (1 - x)) * pppOneStepTerm l x 0 - (1 / (1 - x)) * pppOneStepTerm l x (2 * M))
      Filter.atTop (nhds ((1 / (1 - x)) * pppOneStepTerm l x 0)) := by
    simpa using tendsto_const_nhds.sub ht_tail
  have ht_lhs' : Filter.Tendsto (fun M : ℕ ↦
      (∑ m ∈ Finset.range M,
          (1 / (1 - x)) * (pppOneStepTerm l x (2 * m) + pppOneStepTerm l x (2 * m + 1))) +
        -(∑ m ∈ Finset.range M,
          ((1 / (1 - x)) * pppOneStepTerm l x (2 * m + 1) +
            (1 / (1 - x)) * pppOneStepTerm l x (2 * m + 2))))
      Filter.atTop (nhds ((1 / (1 - x)) * pppOneStepTerm l x 0)) := by
    simpa only [hregrp] using ht_rhs
  have hsum_eq := tendsto_nhds_unique ht_lhs ht_lhs'
  have hzero : (1 / (1 - x)) * pppOneStepTerm l x 0 = pppTwoBranchDensity l x := by
    rw [pppTwoBranchDensity_def, pppOneStepTerm]
    have ha0 : (((0 : ℕ) : ℝ) - 1) * l + 1 - ((((0 : ℕ) : ℝ) - 2) * l + 1) * x =
        1 - l + (2 * l - 1) * x := by push_cast; ring
    rw [ha0, pow_zero, div_mul_div_comm, one_mul, mul_comm (1 - x)]
  linarith [hsum_eq, hzero]

/-- Invariance of `pppOneStepSeries l` for the 1-step extension of the `(+, +)` two-branch map
when `0 < l < 1` (`lines 94-95`, `155-156`). -/
theorem casePPP_oneStep_series_invariant {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    IsInvariantDensityThree
      (mobiusEval (pppTwoBranchM1 l))
      (mobiusEval pppTwoBranchM2 ∘ mobiusEval (pppTwoBranchM1 l))
      (mobiusEval pppTwoBranchM2 ∘ mobiusEval pppTwoBranchM2)
      (mobiusJacobian (pppTwoBranchM1 l))
      (fun x ↦ mobiusJacobian pppTwoBranchM2 (mobiusEval (pppTwoBranchM1 l) x) *
        mobiusJacobian (pppTwoBranchM1 l) x)
      (fun x ↦ mobiusJacobian pppTwoBranchM2 (mobiusEval pppTwoBranchM2 x) *
        mobiusJacobian pppTwoBranchM2 x)
      (pppOneStepSeries l) (Set.Ioo 0 1) := by
  intro x hx
  rcases hx with ⟨hx0, hx1⟩
  have hVl_mem : mobiusEval (pppTwoBranchM1 l) x ∈ Set.Ioo (0 : ℝ) 1 := by
    simp only [pppTwoBranchM1, mobiusEval_matrix, zero_add, Set.mem_Ioo]
    have hd : 0 < 1 + (2 * l - 1) * x := by nlinarith
    refine ⟨div_pos (by positivity) hd, ?_⟩
    rw [div_lt_one hd]
    nlinarith
  have hVb_mem : mobiusEval pppTwoBranchM2 x ∈ Set.Ioo (0 : ℝ) 1 := by
    simp only [pppTwoBranchM2, mobiusEval_matrix, zero_mul, add_zero, Set.mem_Ioo]
    have hd : 0 < 2 + (-1 : ℝ) * x := by linarith
    refine ⟨div_pos zero_lt_one hd, ?_⟩
    rw [div_lt_one hd]
    linarith
  have h_inv := casePPP_twoBranch_invariant hl0 hl1 x ⟨hx0, hx1⟩
  have hrel_x := casePPP_oneStep_series_rel hl0 hl1 hx0 hx1
  have hrel_Vl := casePPP_oneStep_series_rel hl0 hl1 hVl_mem.1 hVl_mem.2
  have hrel_Vb := casePPP_oneStep_series_rel hl0 hl1 hVb_mem.1 hVb_mem.2
  set V_l := mobiusEval (pppTwoBranchM1 l)
  set V_b := mobiusEval pppTwoBranchM2
  set ω_l := mobiusJacobian (pppTwoBranchM1 l)
  set ω_b := mobiusJacobian pppTwoBranchM2
  set h := pppTwoBranchDensity l
  set g := pppOneStepSeries l
  have h1 : h (V_l x) * ω_l x =
      g (V_l x) * ω_l x + g (V_b (V_l x)) * (ω_b (V_l x) * ω_l x) := by
    rw [hrel_Vl]; ring
  have h2 : h (V_b x) * ω_b x =
      g (V_b x) * ω_b x + g (V_b (V_b x)) * (ω_b (V_b x) * ω_b x) := by
    rw [hrel_Vb]; ring
  have hsum : h (V_l x) * ω_l x + h (V_b x) * ω_b x = h x := h_inv
  rw [h1, h2, hrel_x] at hsum
  dsimp only [Function.comp_apply]
  linarith

/-- First branch matrix `M_l = [[1, 2l - 1], [0, l]]` of the three-branch `(+, +, +)` family
(`line 97`). -/
def pppThreeM1 (l : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mobiusMatrix 1 (2 * l - 1) 0 l

/-- Second branch matrix `M_m = [[2, 3m - 2], [1, 2m - 1]]` of the three-branch `(+, +, +)` family
(`line 97`). -/
def pppThreeM2 (m : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mobiusMatrix 2 (3 * m - 2) 1 (2 * m - 1)

/-- Third branch matrix `M_v = [[3, v - 3], [2, v - 2]]` of the three-branch `(+, +, +)` family
(`line 97`). -/
def pppThreeM3 (v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mobiusMatrix 3 (v - 3) 2 (v - 2)

/-- Sign verification: for `0 < l`, `0 < m`, `0 < v`, the three-branch system has type
`(+, +, +)`. -/
theorem casePPP_hasSigns {l m v : ℝ} (hl : 0 < l) (hm : 0 < m) (hv : 0 < v) :
    HasThreeBranchSigns (pppThreeM1 l) (pppThreeM2 m) (pppThreeM3 v) .pos .pos .pos := by
  refine ⟨?_, ?_, ?_⟩
  · simp [pppThreeM1]; linarith
  · simp [pppThreeM2]; linarith
  · simp [pppThreeM3]; linarith

/-- Fixed point `ξ = (2l - 1) / (1 - l)` of `V_l*` when `l ≠ 1` (`line 102`). -/
noncomputable def pppXi (l : ℝ) : ℝ :=
  (2 * l - 1) / (1 - l)

/-- **Lemma 2** (`arXiv:2311.14978`, Section 1, lines 102-106):
(1) For `l ≠ 1`, the unique real fixed point of `V_l*` is `ξ = (2l - 1) / (1 - l)` (whereas for
`l = 1`, `V_l*(y) = y + 1` has no real fixed point, corresponding to `ξ = ∞`).
(2) The real fixed points `η` of `V_v*` (for `3 + 2η ≠ 0`) are `η = -1` and `η = (v - 3) / 2`. -/
theorem casePPP_lemma2_fixedPoints (l v : ℝ) :
    (∀ y : ℝ, l ≠ 1 → (dualEval (pppThreeM1 l) y = y ↔ y = pppXi l)) ∧
    (∀ y : ℝ, dualEval (pppThreeM1 1) y ≠ y) ∧
    (∀ η : ℝ, 3 + 2 * η ≠ 0 →
      (dualEval (pppThreeM3 v) η = η ↔ η = -1 ∨ η = (v - 3) / 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y hl1
    have h1l : 1 - l ≠ 0 := sub_ne_zero.mpr hl1.symm
    simp only [pppThreeM1, dualEval_matrix, pppXi, zero_mul, add_zero, div_one]
    constructor
    · intro hfix
      refine eq_div_of_mul_eq h1l ?_
      linarith
    · intro hy
      rw [hy, mul_div_assoc', add_div' _ _ _ h1l]
      congr 1; ring
  · intro y
    simp [pppThreeM1, dualEval_matrix]
    norm_num
  · intro η hden
    simp only [pppThreeM3, dualEval_matrix, div_eq_iff hden]
    constructor
    · intro hquad
      have hfac : (η + 1) * (2 * η - (v - 3)) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · left; linarith
      · right; linarith
    · rintro (rfl | rfl) <;> ring

/-- **Lemma 3, Part 1** (`arXiv:2311.14978`, Section 1, line 108):
If `V_m*(-1) = V_l*(-1)`, then `l = m`. -/
theorem casePPP_lemma3_eta_neg1 {l m : ℝ}
    (heq : dualEval (pppThreeM2 m) (-1) = dualEval (pppThreeM1 l) (-1)) :
    l = m := by
  simp only [pppThreeM2, pppThreeM1, dualEval_matrix] at heq
  linarith

/-- **Lemma 3, Part 2** (`arXiv:2311.14978`, Section 1, line 109):
If `V_m*((v - 3)/2) = V_l*((v - 3)/2)` with `v + 1 ≠ 0`, then `4 * m * v = l * (v + 1)^2`. -/
theorem casePPP_lemma3_eta_half {l m v : ℝ} (hv1 : v + 1 ≠ 0)
    (heq : dualEval (pppThreeM2 m) ((v - 3) / 2) = dualEval (pppThreeM1 l) ((v - 3) / 2)) :
    4 * m * v = l * (v + 1) ^ 2 := by
  have hden : 2 + 1 * ((v - 3) / 2) ≠ 0 := by
    intro h0
    have hmul : (2 + 1 * ((v - 3) / 2)) * 2 = 0 := by rw [h0]; ring
    have heq2 : (2 + 1 * ((v - 3) / 2)) * 2 = v + 1 := by ring
    exact hv1 (heq2.symm.trans hmul)
  simp only [pppThreeM2, pppThreeM1, dualEval_matrix, zero_mul, add_zero, div_one,
    div_eq_iff hden] at heq
  have hlin : (2 * m * v - v - 1) * 2 = (l * v + l - 2) * (v + 1) := by linarith
  linarith

/-- Greater fixed point `θ = (2m - 3 + √(4m^2 + 1)) / 2` of `V_m*` (`line 124`). -/
noncomputable def pppGreaterFixedPoint (m : ℝ) : ℝ :=
  (2 * m - 3 + Real.sqrt (4 * m ^ 2 + 1)) / 2

/-- **Lemma 4** (`arXiv:2311.14978`, Section 1, lines 120-132):
For `0 < l < 1` and `0 < m`, the greater fixed point `θ` of `V_m*` equals `ξ = (2l - 1)/(1 - l)`
if and only if `l^2 * m + l = m`. -/
theorem casePPP_lemma4_greater_fixedPoint {l m : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (hm : 0 < m) :
    pppGreaterFixedPoint m = pppXi l ↔ l ^ 2 * m + l = m := by
  have h1l : 0 < 1 - l := sub_pos.mpr hl1
  have hpos_rad : 0 ≤ 4 * m ^ 2 + 1 := by positivity
  simp only [pppGreaterFixedPoint, pppXi]
  rw [div_eq_div_iff (by norm_num) h1l.ne']
  have hrearr : (2 * m - 3 + Real.sqrt (4 * m ^ 2 + 1)) * (1 - l) = (2 * l - 1) * 2 ↔
      2 * l * m + l - 2 * m + 1 = (1 - l) * Real.sqrt (4 * m ^ 2 + 1) := by
    constructor <;> intro h <;> linarith
  rw [hrearr]
  constructor
  · intro hsqrt
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) hsqrt
    rw [mul_pow, Real.sq_sqrt hpos_rad] at hsq
    have hfac : 4 * (l ^ 2 * m + l - m) = 0 := by linear_combination hsq
    linarith
  · intro hrel
    have hlhs_pos : 0 ≤ 2 * l * m + l - 2 * m + 1 := by
      have h1l2 : 0 < 1 - l ^ 2 := by nlinarith
      have hval : (2 * l * m + l - 2 * m + 1) * (1 - l ^ 2) = (1 - l) * (1 + l ^ 2) := by
        have : m * (1 - l ^ 2) = l := by linarith
        calc
          (2 * l * m + l - 2 * m + 1) * (1 - l ^ 2)
              = 2 * (l - 1) * (m * (1 - l ^ 2)) + (l + 1) * (1 - l ^ 2) := by ring
          _ = 2 * (l - 1) * l + (l + 1) * (1 - l ^ 2) := by rw [this]
          _ = (1 - l) * (1 + l ^ 2) := by ring
      have hrhs_pos : 0 < (1 - l) * (1 + l ^ 2) := by positivity
      nlinarith
    have hrhs_pos : 0 ≤ (1 - l) * Real.sqrt (4 * m ^ 2 + 1) := by positivity
    have hsq_eq : (2 * l * m + l - 2 * m + 1) ^ 2 =
        ((1 - l) * Real.sqrt (4 * m ^ 2 + 1)) ^ 2 := by
      calc
        (2 * l * m + l - 2 * m + 1) ^ 2
            = (1 - l) ^ 2 * (4 * m ^ 2 + 1) + 4 * (l ^ 2 * m + l - m) := by ring
        _ = ((1 - l) * Real.sqrt (4 * m ^ 2 + 1)) ^ 2 := by
            rw [hrel, mul_pow, Real.sq_sqrt hpos_rad]; ring
    nlinarith [sq_nonneg ((2 * l * m + l - 2 * m + 1) - (1 - l) * Real.sqrt (4 * m ^ 2 + 1))]

/-- Sharp form of **Lemma 5** (`arXiv:2311.14978`, Section 1, lines 133-149):
Suppose `0 < l < 1`, `0 < m`, `1 ≤ v`, `η = -1 ∨ η = (v - 3) / 2`, `V_m*(η) = V_l*(η)`, and
`V_m*(ξ) = V_{ll}*(η)`.
- If `η = -1`, then `l = m` (with `v ≥ 1` free).
- If `η = (v - 3) / 2` and `l < m`, then `m - l = l^2 * m`, `v = (1 + l) / (1 - l)`, `ξ = η`,
  `S` admits the natural dual `ψ(t) = (2l - 1 + (l*m + m - 4l + 1)*t) / (1 - l + (2l - 1)*t)`
  satisfying `ψ(0) = ψ(1) = ξ`, and `g(x) = 1 / (1 + ξ * x)^2` is an invariant density
  on `(0, 1)`. -/
theorem casePPP_lemma5_sharp {l m v η : ℝ}
    (hl0 : 0 < l) (hl1 : l < 1) (hm : 0 < m) (hv : 1 ≤ v)
    (hcond1 : dualEval (pppThreeM2 m) η = dualEval (pppThreeM1 l) η)
    (hcond2 : dualEval (pppThreeM2 m) (pppXi l) =
      dualEval (pppThreeM1 l) (dualEval (pppThreeM1 l) η)) :
    (η = -1 → l = m) ∧
    (η = (v - 3) / 2 → l < m →
      m - l = l ^ 2 * m ∧
      v = (1 + l) / (1 - l) ∧
      pppXi l = η ∧
      IsNaturalDualThree (pppThreeM1 l) (pppThreeM2 m) (pppThreeM3 v)
        (1 - l) (2 * l - 1) (l * m + m - 4 * l + 1) ∧
      IsInvariantDensityThreeM (pppThreeM1 l) (pppThreeM2 m) (pppThreeM3 v)
        (fun x ↦ 1 / (1 + pppXi l * x) ^ 2) (Set.Ioo 0 1)) := by
  have h1l : 1 - l ≠ 0 := sub_ne_zero.mpr (ne_of_lt hl1).symm
  constructor
  · intro hη
    subst hη
    exact casePPP_lemma3_eta_neg1 hcond1
  · intro hη hlm
    have hv1 : v + 1 ≠ 0 := by linarith
    have h4mv : 4 * m * v = l * (v + 1) ^ 2 := by
      rw [hη] at hcond1
      exact casePPP_lemma3_eta_half hv1 hcond1
    have hcond2' := hcond2
    simp only [pppThreeM2, pppThreeM1, dualEval_matrix, zero_mul, add_zero, div_one,
      pppXi] at hcond2'
    have hVμξ : (3 * m - 2 + (2 * m - 1) * ((2 * l - 1) / (1 - l))) /
        (2 + 1 * ((2 * l - 1) / (1 - l))) = l * m + m - 1 := by
      have hnum : 3 * m - 2 + (2 * m - 1) * ((2 * l - 1) / (1 - l)) =
          (l * m + m - 1) / (1 - l) := by
        rw [mul_div_assoc', add_div' _ _ _ h1l]
        congr 1; ring
      have hden' : 2 + 1 * ((2 * l - 1) / (1 - l)) = 1 / (1 - l) := by
        rw [one_mul, add_div' _ _ _ h1l]
        congr 1; ring
      rw [hnum, hden', div_div_div_cancel_right₀ h1l, div_one]
    rw [hVμξ] at hcond2'
    have hv_expr : v = (2 * l * m + 2 * m - l ^ 2 - 2 * l) / l ^ 2 := by
      rw [hη] at hcond2'
      have hl2 : l ^ 2 ≠ 0 := pow_ne_zero 2 hl0.ne'
      refine (eq_div_iff hl2).mpr ?_
      linarith
    have hquad_v : (l * v - (2 * m - l)) ^ 2 = 4 * (m ^ 2 - l * m) := by
      linear_combination -l * h4mv
    have hdiff_pos : 0 < l * v - (2 * m - l) := by
      have h1 : (l * v - (2 * m - l)) * l = 2 * (m - l) := by
        have : v * l ^ 2 = 2 * l * m + 2 * m - l ^ 2 - 2 * l :=
          (eq_div_iff (pow_ne_zero 2 hl0.ne')).mp hv_expr
        nlinarith
      have : 0 < 2 * (m - l) := by linarith
      nlinarith
    have hml2 : m - l = l ^ 2 * m := by
      have h1 : (l * v - (2 * m - l)) * l = 2 * (m - l) := by
        have : v * l ^ 2 = 2 * l * m + 2 * m - l ^ 2 - 2 * l :=
          (eq_div_iff (pow_ne_zero 2 hl0.ne')).mp hv_expr
        nlinarith
      have h2 : ((l * v - (2 * m - l)) * l) ^ 2 = (2 * (m - l)) ^ 2 := congrArg (· ^ 2) h1
      rw [mul_pow, hquad_v] at h2
      have hfac : 4 * (m - l) * (m - l - l ^ 2 * m) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with ha | hb
      · exfalso; linarith
      · linarith
    have hv_l : v = (1 + l) / (1 - l) := by
      refine (eq_div_iff h1l).mpr ?_
      have : v * l ^ 2 = 2 * l * m + 2 * m - l ^ 2 - 2 * l :=
        (eq_div_iff (pow_ne_zero 2 hl0.ne')).mp hv_expr
      have hl2 : l ^ 2 ≠ 0 := pow_ne_zero 2 hl0.ne'
      have hstep : (v * (1 - l) - (1 + l)) * l ^ 2 = 0 := by
        calc
          (v * (1 - l) - (1 + l)) * l ^ 2
              = (v * l ^ 2) * (1 - l) - (1 + l) * l ^ 2 := by ring
          _ = (2 * l * m + 2 * m - l ^ 2 - 2 * l) * (1 - l) - (1 + l) * l ^ 2 := by rw [this]
          _ = 2 * (m - l - l ^ 2 * m) := by ring
          _ = 0 := by rw [hml2]; ring
      rcases mul_eq_zero.mp hstep with hzero | hl2_zero
      · linarith
      · exact absurd hl2_zero hl2
    have hξ_eq_η : pppXi l = η := by
      rw [hη, hv_l]
      simp only [pppXi]
      have hnum : (1 + l) / (1 - l) - 3 = (4 * l - 2) / (1 - l) := by
        rw [div_sub' h1l]; congr 1; ring
      rw [hnum, div_div]
      refine (div_eq_div_iff h1l (mul_ne_zero h1l (by norm_num))).mpr ?_
      ring
    have hψ_const : ∀ t : ℝ, 1 - l + (2 * l - 1) * t ≠ 0 →
        (2 * l - 1 + (l * m + m - 4 * l + 1) * t) / (1 - l + (2 * l - 1) * t) = pppXi l := by
      intro t ht
      simp only [pppXi]
      refine (div_eq_div_iff ht h1l).mpr ?_
      calc
        (2 * l - 1 + (l * m + m - 4 * l + 1) * t) * (1 - l)
            = (2 * l - 1) * (1 - l + (2 * l - 1) * t) + t * (m - l - l ^ 2 * m) := by ring
        _ = (2 * l - 1) * (1 - l + (2 * l - 1) * t) := by rw [hml2]; ring
    have hfix1 : dualEval (pppThreeM1 l) (pppXi l) = pppXi l :=
      ((casePPP_lemma2_fixedPoints l v).1 (pppXi l) (ne_of_lt hl1)).mpr rfl
    have hfix2 : dualEval (pppThreeM2 m) (pppXi l) = pppXi l := by
      have h1 : dualEval (pppThreeM2 m) (pppXi l) = dualEval (pppThreeM1 l) (pppXi l) := by
        simpa only [hξ_eq_η] using hcond1
      exact h1.trans hfix1
    have hfix3 : dualEval (pppThreeM3 v) (pppXi l) = pppXi l := by
      rw [hξ_eq_η, hη]
      exact ((casePPP_lemma2_fixedPoints l v).2.2 ((v - 3) / 2) (by linarith)).mpr (Or.inr rfl)
    refine ⟨hml2, hv_l, hξ_eq_η, ?_, ?_⟩
    · clear hcond1 hcond2 hcond2' hVμξ hv_expr hquad_v hdiff_pos h4mv hv1 hη hξ_eq_η
      refine ⟨?_, ?_⟩
      · intro t ht
        rcases ht with ⟨ht0, ht1⟩
        nlinarith
      · intro x hx
        rcases hx with ⟨hx0, hx1⟩
        have hxden : 1 - l + (2 * l - 1) * x ≠ 0 := by nlinarith
        have hx1den : 1 - l + (2 * l - 1) * mobiusEval (pppThreeM1 l) x ≠ 0 := by
          simp only [pppThreeM1, mobiusEval_matrix]
          have hd : 1 + (2 * l - 1) * x ≠ 0 := by nlinarith
          rw [mul_div_assoc', add_div' _ _ _ hd]
          apply div_ne_zero _ hd
          have : (1 - l) * (1 + (2 * l - 1) * x) + (2 * l - 1) * (0 + l * x) =
              1 - l + (2 * l - 1) * x := by ring
          rw [this]
          nlinarith
        have hx2den : 1 - l + (2 * l - 1) * mobiusEval (pppThreeM2 m) x ≠ 0 := by
          simp only [pppThreeM2, mobiusEval_matrix]
          have hd : 2 + (3 * m - 2) * x ≠ 0 := by nlinarith
          rw [mul_div_assoc', add_div' _ _ _ hd]
          apply div_ne_zero _ hd
          have hpos :
              0 < (1 - l) * (2 + (3 * m - 2) * x) + (2 * l - 1) * (1 + (2 * m - 1) * x) := by
            have hrew : (1 - l) * (2 + (3 * m - 2) * x) + (2 * l - 1) * (1 + (2 * m - 1) * x) =
                (1 - x) + (l * m + m) * x := by ring
            rw [hrew]
            rcases eq_or_lt_of_le hx0 with rfl | hxpos
            · norm_num
            · have : 0 ≤ 1 - x := sub_nonneg.mpr hx1
              have : 0 < (l * m + m) * x := mul_pos (by positivity) hxpos
              linarith
          exact hpos.ne'
        have hx3den : 1 - l + (2 * l - 1) * mobiusEval (pppThreeM3 v) x ≠ 0 := by
          simp only [pppThreeM3, mobiusEval_matrix]
          have hd : 3 + (v - 3) * x ≠ 0 := by nlinarith
          rw [mul_div_assoc', add_div' _ _ _ hd]
          apply div_ne_zero _ hd
          have hpos : 0 < (1 - l) * (3 + (v - 3) * x) + (2 * l - 1) * (2 + (v - 2) * x) := by
            have hrew : (1 - l) * (3 + (v - 3) * x) + (2 * l - 1) * (2 + (v - 2) * x) =
                (1 + l) + (l * v - l - 1) * x := by ring
            rw [hrew, hv_l]
            have hmul_pos : 0 < ((1 + l) + (l * ((1 + l) / (1 - l)) - l - 1) * x) * (1 - l) := by
              have hsimp : ((1 + l) + (l * ((1 + l) / (1 - l)) - l - 1) * x) * (1 - l) =
                  (1 - l ^ 2) * (1 - x) + l * (1 + l) * x := by
                calc
                  ((1 + l) + (l * ((1 + l) / (1 - l)) - l - 1) * x) * (1 - l)
                      = (1 + l) * (1 - l) +
                          (l * (((1 + l) / (1 - l)) * (1 - l)) - (l + 1) * (1 - l)) * x := by ring
                  _ = (1 + l) * (1 - l) + (l * (1 + l) - (l + 1) * (1 - l)) * x := by
                        rw [div_mul_cancel₀ _ h1l]
                  _ = (1 - l ^ 2) * (1 - x) + l * (1 + l) * x := by ring
              rw [hsimp]
              have : 0 ≤ (1 - l ^ 2) * (1 - x) := by nlinarith
              have : 0 ≤ l * (1 + l) * x := by positivity
              nlinarith
            exact pos_of_mul_pos_left hmul_pos (by linarith)
          exact hpos.ne'
        dsimp only
        refine ⟨?_, ?_, ?_⟩
        · rw [hψ_const _ hx1den, hψ_const _ hxden, hfix1]
        · rw [hψ_const _ hx2den, hψ_const _ hxden, hfix2]
        · rw [hψ_const _ hx3den, hψ_const _ hxden, hfix3]
    · clear hcond1 hcond2 hcond2' hVμξ hv_expr hquad_v hdiff_pos h4mv hv1 hη hξ_eq_η hψ_const
      refine naturalDualThree_single_pole_invariant
        (pppThreeM1 l) (pppThreeM2 m) (pppThreeM3 v) hfix1 hfix2 hfix3 ?_ ?_ ?_ ?_ ?_
      · simp [pppThreeM1, pppXi]
      · simp only [pppThreeM2, mobiusMatrix_zero_zero, mobiusMatrix_one_zero, pppXi]
        rw [one_mul, add_div' _ _ _ h1l]
        have : 2 * (1 - l) + (2 * l - 1) = 1 := by ring
        rw [this]
        exact div_ne_zero one_ne_zero h1l
      · simp only [pppThreeM3, mobiusMatrix_zero_zero, mobiusMatrix_one_zero, pppXi]
        rw [mul_div_assoc', add_div' _ _ _ h1l]
        have : 3 * (1 - l) + 2 * (2 * l - 1) = 1 + l := by ring
        rw [this]
        exact div_ne_zero (by linarith) h1l
      · simp only [pppThreeM1, pppThreeM2, pppThreeM3, mobiusMatrix_det,
          mobiusMatrix_zero_zero, mobiusMatrix_one_zero, pppXi]
        have hd1 : 1 * l - (2 * l - 1) * 0 = l := by ring
        have hd2 : 2 * (2 * m - 1) - (3 * m - 2) * 1 = m := by ring
        have hd3 : 3 * (v - 2) - (v - 3) * 2 = v := by ring
        rw [hd1, hd2, hd3, abs_of_pos hl0, abs_of_pos hm, abs_of_pos (by linarith)]
        have hden1 : 1 + 0 * ((2 * l - 1) / (1 - l)) = 1 := by ring
        have hden2 : 2 + 1 * ((2 * l - 1) / (1 - l)) = 1 / (1 - l) := by
          rw [one_mul, add_div' _ _ _ h1l]; congr 1; ring
        have hden3 : 3 + 2 * ((2 * l - 1) / (1 - l)) = (1 + l) / (1 - l) := by
          rw [mul_div_assoc', add_div' _ _ _ h1l]; congr 1; ring
        rw [hden1, hden2, hden3, one_pow, div_pow, div_div_eq_mul_div,
          div_pow, div_div_eq_mul_div, div_one]
        have hl1_pos : 1 + l ≠ 0 := by linarith
        have hm_sub : m = l / (1 - l ^ 2) := by
          have h1l2 : 1 - l ^ 2 ≠ 0 := by nlinarith
          exact (eq_div_iff h1l2).mpr (by linarith)
        rw [hm_sub, hv_l]
        have h1l2 : 1 - l ^ 2 = (1 - l) * (1 + l) := by ring
        rw [h1l2]
        field_simp [h1l, hl1_pos]
        ring
      · intro x hx
        rcases hx with ⟨hx0, hx1⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [pppThreeM1, mobiusMatrix_zero_zero, mobiusMatrix_zero_one]; nlinarith
        · simp only [pppThreeM2, mobiusMatrix_zero_zero, mobiusMatrix_zero_one]; nlinarith
        · simp only [pppThreeM3, mobiusMatrix_zero_zero, mobiusMatrix_zero_one]; nlinarith
        · simp only [pppXi]
          rw [div_mul_eq_mul_div, add_div' _ _ _ h1l]
          apply div_ne_zero _ h1l
          have : 1 * (1 - l) + (2 * l - 1) * x = (1 - l) * (1 - x) + l * x := by ring
          rw [this]
          nlinarith

/-- Explicit counterexample to the unguarded implication `l = m → v = 1` (and `ξ ≠ η → v = 1`) in
Lemma 5 (`line 133`) and Theorem 1 (`line 154`): at `l = m = 1/2`, `v = 3`, `η = -1`, all
standing and local hypotheses hold and `ξ = 0 ≠ -1 = η`, yet `v = 3 ≠ 1`. -/
theorem casePPP_lemma5_counterexample :
    let l : ℝ := 1 / 2
    let m : ℝ := 1 / 2
    let v : ℝ := 3
    let η : ℝ := -1
    (0 < l ∧ l ≤ 1 ∧ 0 < m ∧ 1 ≤ v) ∧
    dualEval (pppThreeM3 v) η = η ∧
    dualEval (pppThreeM2 m) η = dualEval (pppThreeM1 l) η ∧
    dualEval (pppThreeM2 m) (pppXi l) = dualEval (pppThreeM1 l) (dualEval (pppThreeM1 l) η) ∧
    pppXi l ≠ η ∧
    l = m ∧
    v ≠ 1 := by
  dsimp only
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, rfl, by norm_num⟩
  · simp [pppThreeM3, dualEval_matrix]; norm_num
  · simp [pppThreeM2, pppThreeM1, dualEval_matrix]; norm_num
  · simp [pppThreeM2, pppThreeM1, dualEval_matrix, pppXi]; norm_num
  · simp [pppXi]

/-- **Theorem 1, Part 1** (`arXiv:2311.14978`, Section 1, lines 150-153):
When `0 < l < 1`, `0 < m`, `1 ≤ v`, `η ∈ {-1, (v - 3)/2}`, `V_m*(η) = V_l*(η)`,
`V_m*(ξ) = V_{ll}*(η)`, and `ξ = η`, the three-branch map `S` has a natural dual and
`g(x) = 1 / (1 + ξ * x)^2` is an invariant density of `S` on `(0, 1)`. -/
theorem casePPP_theorem1_naturalDual {l m v η : ℝ}
    (hl0 : 0 < l) (hl1 : l < 1) (hm : 0 < m) (hv : 1 ≤ v)
    (hη_fp : η = -1 ∨ η = (v - 3) / 2)
    (hcond1 : dualEval (pppThreeM2 m) η = dualEval (pppThreeM1 l) η)
    (hcond2 : dualEval (pppThreeM2 m) (pppXi l) =
      dualEval (pppThreeM1 l) (dualEval (pppThreeM1 l) η))
    (hξ_eq : pppXi l = η) :
    IsNaturalDualThree (pppThreeM1 l) (pppThreeM2 m) (pppThreeM3 v)
      (1 - l) (2 * l - 1) (l * m + m - 4 * l + 1) ∧
    IsInvariantDensityThreeM (pppThreeM1 l) (pppThreeM2 m) (pppThreeM3 v)
      (fun x ↦ 1 / (1 + pppXi l * x) ^ 2) (Set.Ioo 0 1) := by
  have h1l : 0 < 1 - l := sub_pos.mpr hl1
  have hη_not_neg1 : η ≠ -1 := by
    intro hneg1
    rw [← hξ_eq, pppXi, div_eq_iff h1l.ne'] at hneg1
    linarith
  have hη_half : η = (v - 3) / 2 := hη_fp.resolve_left hη_not_neg1
  have hv_gt1 : 1 < v := by
    have : -1 < pppXi l := by
      simp only [pppXi]
      rw [lt_div_iff₀ h1l]
      linarith
    linarith
  have h4mv : 4 * m * v = l * (v + 1) ^ 2 := by
    rw [hη_half] at hcond1
    exact casePPP_lemma3_eta_half (by linarith) hcond1
  have hlm : l < m := by
    have hdiff : 4 * (m - l) * v = l * (v - 1) ^ 2 := by linarith
    have hrhs : 0 < l * (v - 1) ^ 2 := by
      have : v - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hv_gt1)
      positivity
    nlinarith
  have hsharp := (casePPP_lemma5_sharp hl0 hl1 hm hv hcond1 hcond2).2 hη_half hlm
  exact ⟨hsharp.2.2.2.1, hsharp.2.2.2.2⟩

/-- **Theorem 1, Part 2** (`arXiv:2311.14978`, Section 1, lines 154-156, with explicit `v = 1`
hypothesis as documented in `README.md#formalization-notes`): When `0 < l < 1`, `0 < m`, `v = 1`,
`η = -1`, and
`V_m*(η) = V_l*(η)`, we have `l = m`, `S` coincides on `(0, 1)` with the 1-step extension of
`(V_l, V_β)`, and `pppOneStepSeries l` is an invariant density of `S` on `(0, 1)`. -/
theorem casePPP_theorem1_oneStep {l m : ℝ}
    (hl0 : 0 < l) (hl1 : l < 1)
    (hcond1 : dualEval (pppThreeM2 m) (-1) = dualEval (pppThreeM1 l) (-1)) :
    l = m ∧
    IsInvariantDensityThreeM (pppThreeM1 l) (pppThreeM2 m) (pppThreeM3 1)
      (pppOneStepSeries l) (Set.Ioo 0 1) := by
  have hlm : l = m := casePPP_lemma3_eta_neg1 hcond1
  refine ⟨hlm, ?_⟩
  subst hlm
  have hinv := casePPP_oneStep_series_invariant hl0 hl1
  intro x hx
  rcases hx with ⟨hx0, hx1⟩
  have hstep := hinv x ⟨hx0, hx1⟩
  have hd1 : 1 + (2 * l - 1) * x ≠ 0 := by nlinarith
  have hd2 : 2 - x ≠ 0 := by linarith
  have hb1 : mobiusEval (pppThreeM1 l) x = mobiusEval (pppTwoBranchM1 l) x := rfl
  have hb2 : mobiusEval (pppThreeM2 l) x =
      (mobiusEval pppTwoBranchM2 ∘ mobiusEval (pppTwoBranchM1 l)) x := by
    dsimp only [Function.comp_apply]
    simp only [pppThreeM2, pppTwoBranchM2, pppTwoBranchM1, mobiusEval_matrix]
    have hsub : 2 + (-1 : ℝ) * ((0 + l * x) / (1 + (2 * l - 1) * x)) =
        (2 + (3 * l - 2) * x) / (1 + (2 * l - 1) * x) := by
      have : 2 + (-1 : ℝ) * ((0 + l * x) / (1 + (2 * l - 1) * x)) =
          2 - ((0 + l * x) / (1 + (2 * l - 1) * x)) := by ring
      rw [this, sub_div' hd1]
      congr 1; ring
    have hnum0 : (1 : ℝ) + 0 * ((0 + l * x) / (1 + (2 * l - 1) * x)) = 1 := by ring
    rw [hsub, hnum0, one_div_div]
  have hb3 : mobiusEval (pppThreeM3 1) x =
      (mobiusEval pppTwoBranchM2 ∘ mobiusEval pppTwoBranchM2) x := by
    dsimp only [Function.comp_apply]
    simp only [pppThreeM3, pppTwoBranchM2, mobiusEval_matrix]
    have h2eq : (2 : ℝ) + (-1) * x = 2 - x := by ring
    have hsub : 2 + (-1 : ℝ) * ((1 + 0 * x) / (2 + (-1) * x)) = (3 - 2 * x) / (2 - x) := by
      have : 2 + (-1 : ℝ) * ((1 + 0 * x) / (2 + (-1) * x)) = 2 - ((1 + 0 * x) / (2 - x)) := by
        rw [h2eq]; ring
      rw [this, sub_div' hd2]
      congr 1; ring
    have hnum0 : (1 : ℝ) + 0 * ((1 + 0 * x) / (2 + (-1) * x)) = 1 := by ring
    rw [hsub, hnum0, one_div_div]
    congr 1 <;> ring
  have hw1 : mobiusJacobian (pppThreeM1 l) x = mobiusJacobian (pppTwoBranchM1 l) x := rfl
  have hw2 : mobiusJacobian (pppThreeM2 l) x =
      mobiusJacobian pppTwoBranchM2 (mobiusEval (pppTwoBranchM1 l) x) *
        mobiusJacobian (pppTwoBranchM1 l) x := by
    have hmul : pppThreeM2 l = pppTwoBranchM2 * pppTwoBranchM1 l := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [pppThreeM2, pppTwoBranchM2, pppTwoBranchM1, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    have hd1' : pppTwoBranchM1 l 0 0 + pppTwoBranchM1 l 0 1 * x ≠ 0 := by
      simpa [pppTwoBranchM1] using hd1
    rw [hmul]
    exact mobiusJacobian_mul pppTwoBranchM2 (pppTwoBranchM1 l) hd1'
  have hw3 : mobiusJacobian (pppThreeM3 1) x =
      mobiusJacobian pppTwoBranchM2 (mobiusEval pppTwoBranchM2 x) *
        mobiusJacobian pppTwoBranchM2 x := by
    have hmul : pppThreeM3 1 = pppTwoBranchM2 * pppTwoBranchM2 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [pppThreeM3, pppTwoBranchM2, Matrix.mul_apply, Fin.sum_univ_two] <;>
        norm_num
    have hd2' : pppTwoBranchM2 0 0 + pppTwoBranchM2 0 1 * x ≠ 0 := by
      have : (2 : ℝ) + (-1) * x ≠ 0 := by linarith
      simpa [pppTwoBranchM2] using this
    rw [hmul]
    exact mobiusJacobian_mul pppTwoBranchM2 pppTwoBranchM2 hd2'
  rw [hb1, hb2, hb3, hw1, hw2, hw3]
  exact hstep

end Papers.arxiv_2311_14978
