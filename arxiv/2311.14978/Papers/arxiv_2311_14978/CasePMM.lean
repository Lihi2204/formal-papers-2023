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

public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2311_14978.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Section 2: Piecewise Fractional Linear Maps of Type `(+, -, -)`

Formalization of Section 2 (`lines 160-219`) of Fritz Schweiger, *On Moebius maps which are
characterised by the configuration of their dual maps* (`arXiv:2311.14978`, 2023).

## Main declarations
- `pmmTwoBranchM1`, `pmmTwoBranchM2`, `pmmTwoBranchDensity`, `casePMM_twoBranch_invariant`:
  two-branch map `V_α(x) = x / (1 + x)`, `V_ν(x) = (1 + (ν - 1)*x) / (1 + (2ν - 1)*x)` (`ν > 0`)
  and its invariant density `h(x) = 1 / (x * (1 + (ν - 1)*x))`.
- `casePMM_Valpha_iterate`, `pmmSeriesTerm`, `pmmPairedTerm`, `pmmOneStepSeries`,
  `casePMM_oneStep_series_summable`, `casePMM_oneStep_series_tendsto`,
  `casePMM_oneStep_series_invariant`: `n`-th iterate `V_α^n(x) = x / (1 + n*x)` and the 1-step
  extension alternating infinite-series density.
- `pmmThreeM1`, `pmmThreeM2`, `pmmThreeM3`, `casePMM_hasSigns`, `casePMM_dualBranches`:
  three-branch family of type `(+, -, -)` on the partition `0 < 1/3 < 1/2 < 1` and its duals.
- `casePMM_lemma6_fixedPoint`, `casePMM_lemma7_mu_eq_nu_iff`, `casePMM_lemma8_eta_eq_xi`:
  Lemmas 6, 7, and 8 characterizing the fixed point `ξ = (3l - 1)/(1 - l)`, the equivalence
  `m = v ↔ l = 1`, and the coincidence `η = ξ` (with `4m^2 - 4mv + m^2*v - mv^2 = v`) for `l < 1`.
- `casePMM_theorem2_naturalDual`, `casePMM_theorem2_oneStep`: Theorem 2 (natural-dual case
  `l < 1` / `ξ = η` vs. 1-step extension case `l = 1` / `ξ ≠ η` with `v = m`).

## Source correspondence
- Compiled `main.tex` (`arXiv:2311.14978`), Section 2
  (lines 160-219): Lemmas 6-8 and Theorem 2.
-/

@[expose] public section

namespace Papers.arxiv_2311_14978

/-- First branch matrix `M_α = [[1, 1], [0, 1]]` corresponding to `V_α(x) = x / (1 + x)`
(`line 162`). -/
def pmmTwoBranchM1 : Matrix (Fin 2) (Fin 2) ℝ :=
  mobiusMatrix 1 1 0 1

/-- Second branch matrix `M_ν = [[1, 2ν - 1], [1, ν - 1]]` corresponding to
`V_ν(x) = (1 + (ν - 1)*x) / (1 + (2ν - 1)*x)` (`line 162`). -/
def pmmTwoBranchM2 (v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mobiusMatrix 1 (2 * v - 1) 1 (v - 1)

/-- Invariant density `h(x) = 1 / (x * (1 + (ν - 1)*x))` of the two-branch `(+, -)` map
(`line 162`). -/
noncomputable def pmmTwoBranchDensity (v x : ℝ) : ℝ :=
  1 / (x * (1 + (v - 1) * x))

/-- Unfolding lemma for `pmmTwoBranchDensity`. -/
theorem pmmTwoBranchDensity_def (v x : ℝ) :
    pmmTwoBranchDensity v x = 1 / (x * (1 + (v - 1) * x)) := rfl

/-- Verification that `pmmTwoBranchDensity v` is an invariant density on `(0, 1)` for the
two-branch map `(V_α, V_ν)` when `0 < v` (`line 162`). -/
theorem casePMM_twoBranch_invariant {v : ℝ} (hv : 0 < v) :
    IsInvariantDensityTwoM pmmTwoBranchM1 (pmmTwoBranchM2 v)
      (pmmTwoBranchDensity v) (Set.Ioo 0 1) := by
  intro x hx
  rcases hx with ⟨hx0, hx1⟩
  have hd1 : 1 + x ≠ 0 := by linarith
  have hd2 : 1 + (2 * v - 1) * x ≠ 0 := by nlinarith
  have ha : 1 + (v - 1) * x ≠ 0 := by nlinarith
  have hb : 1 + v * x ≠ 0 := by nlinarith
  have hx0_ne : x ≠ 0 := hx0.ne'
  simp only [pmmTwoBranchM1, pmmTwoBranchM2, pmmTwoBranchDensity,
    mobiusEval_matrix, mobiusJacobian_matrix, zero_add, one_mul]
  have h1a : 1 + (v - 1) * (x / (1 + x)) = (1 + v * x) / (1 + x) := by
    rw [mul_div_assoc', add_div' _ _ _ hd1]
    congr 1; ring
  have h2a : 1 + (v - 1) * ((1 + (v - 1) * x) / (1 + (2 * v - 1) * x)) =
      (v * (1 + v * x)) / (1 + (2 * v - 1) * x) := by
    rw [mul_div_assoc', add_div' _ _ _ hd2]
    congr 1; ring
  have hdet1 : |(1 : ℝ) - 0| = 1 := by norm_num
  have hdet2 : |(v - 1) - (2 * v - 1) * 1| = v := by
    have : (v - 1) - (2 * v - 1) * 1 = -v := by ring
    rw [this, abs_neg, abs_of_pos hv]
  rw [h1a, h2a, hdet1, hdet2]
  have hsq1 : (1 + x) ^ 2 ≠ 0 := pow_ne_zero 2 hd1
  have hsq2 : (1 + (2 * v - 1) * x) ^ 2 ≠ 0 := pow_ne_zero 2 hd2
  have ht1 : 1 / (x / (1 + x) * ((1 + v * x) / (1 + x))) * (1 / (1 + x) ^ 2) =
      1 / (x * (1 + v * x)) := by
    field_simp [hx0_ne, hd1, hb]
  have ht2 : 1 / ((1 + (v - 1) * x) / (1 + (2 * v - 1) * x) *
      (v * (1 + v * x) / (1 + (2 * v - 1) * x))) *
      (v / (1 + (2 * v - 1) * x) ^ 2) =
      1 / ((1 + (v - 1) * x) * (1 + v * x)) := by
    field_simp [hv.ne', hd2, ha, hb]
    have hd2' : 1 + x * (v * 2 - 1) ≠ 0 := by nlinarith
    exact div_self hd2'
  rw [ht1, ht2, div_add_div _ _ (mul_ne_zero hx0_ne hb) (mul_ne_zero ha hb)]
  refine (div_eq_div_iff (mul_ne_zero (mul_ne_zero hx0_ne hb) (mul_ne_zero ha hb))
    (mul_ne_zero hx0_ne ha)).mpr ?_
  ring

/-- Matrix power `M_α^n = [[1, n], [0, 1]]` for `V_α(x) = x / (1 + x)`. -/
def pmmValphaPowMatrix (n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mobiusMatrix 1 (n : ℝ) 0 1

/-- Explicit iterate formula `V_α^n(x) = x / (1 + n * x)` for `0 ≤ x`. -/
theorem casePMM_Valpha_iterate (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (mobiusEval pmmTwoBranchM1)^[n] x = x / (1 + (n : ℝ) * x) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hden : 1 + (n : ℝ) * x ≠ 0 := by nlinarith
    simp only [pmmTwoBranchM1, mobiusEval_matrix, zero_add, one_mul]
    have hadd : 1 + x / (1 + (n : ℝ) * x) =
        (1 + ((n + 1 : ℕ) : ℝ) * x) / (1 + (n : ℝ) * x) := by
      rw [add_div' _ _ _ hden]
      congr 1
      push_cast
      ring
    rw [hadd, div_div_div_cancel_right₀ hden]

/-- The `n`-th term `h(V_α^n x) * ω_α^n(x)` in the 1-step extension series (`line 164`):
`h(V_α^n x) * ω_α^n(x) = (1 / x) * (1 / (1 + (n + v - 1) * x))`. -/
theorem casePMM_oneStep_term (n : ℕ) {v x : ℝ} (hv : 0 < v) (hx0 : 0 < x) (hx1 : x < 1) :
    pmmTwoBranchDensity v (mobiusEval (pmmValphaPowMatrix n) x) *
        mobiusJacobian (pmmValphaPowMatrix n) x =
      (1 / x) * (1 / (1 + ((n : ℝ) + v - 1) * x)) := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hden : 1 + (n : ℝ) * x ≠ 0 := by nlinarith
  have hdet : |(1 : ℝ) - (n : ℝ) * 0| = 1 := by norm_num
  have hlin : 1 + (v - 1) * (x / (1 + (n : ℝ) * x)) =
      (1 + ((n : ℝ) + v - 1) * x) / (1 + (n : ℝ) * x) := by
    rw [mul_div_assoc', add_div' _ _ _ hden]
    congr 1; ring
  have hterm_ne : 1 + ((n : ℝ) + v - 1) * x ≠ 0 := by
    have hrew : 1 + ((n : ℝ) + v - 1) * x = (1 - x) + ((n : ℝ) + v) * x := by ring
    have : 0 < ((n : ℝ) + v) * x := by positivity
    linarith
  simp only [pmmTwoBranchDensity, pmmValphaPowMatrix, mobiusEval_matrix,
    mobiusJacobian_matrix, zero_add, one_mul]
  rw [hlin, hdet]
  field_simp [hx0.ne', hden, hterm_ne]

/-- The `n`-th signed term `(-1)^n / (1 + (n + v - 1) * x)` of the alternating 1-step extension
series (`line 164`). -/
noncomputable def pmmSeriesTerm (v x : ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n / (1 + ((n : ℝ) + v - 1) * x)

/-- Consecutive pair `pmmSeriesTerm v x (2 * k) + pmmSeriesTerm v x (2 * k + 1)` grouping
adjacent terms of the alternating series so that it converges unconditionally. -/
noncomputable def pmmPairedTerm (v x : ℝ) (k : ℕ) : ℝ :=
  pmmSeriesTerm v x (2 * k) + pmmSeriesTerm v x (2 * k + 1)

/-- Explicit alternating infinite-series density
`g(x) = (1 / x) * ∑_{n=0}^∞ (-1)^n / (1 + (n + v - 1) * x)`
for the 1-step extension in case `(+, -, -)` (`lines 164`, `215-216`), defined via its
unconditionally summable consecutive-pair grouping `∑' k : ℕ, pmmPairedTerm v x k`. -/
noncomputable def pmmOneStepSeries (v x : ℝ) : ℝ :=
  (1 / x) * ∑' k : ℕ, pmmPairedTerm v x k

/-- Unfolding lemma for `pmmOneStepSeries`. -/
theorem pmmOneStepSeries_def (v x : ℝ) :
    pmmOneStepSeries v x = (1 / x) * ∑' k : ℕ, pmmPairedTerm v x k := rfl

private lemma pmm_denom_pos {v x : ℝ} (hv : 0 < v) (hx0 : 0 < x) (hx1 : x < 1) (n : ℕ) :
    0 < 1 + ((n : ℝ) + v - 1) * x := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hrew : 1 + ((n : ℝ) + v - 1) * x = (1 - x) + ((n : ℝ) + v) * x := by ring
  rw [hrew]
  have : 0 < ((n : ℝ) + v) * x := by positivity
  linarith

private lemma pmm_inv_denom_antitone {v x : ℝ} (hv : 0 < v) (hx0 : 0 < x) (hx1 : x < 1) :
    Antitone (fun n : ℕ ↦ 1 / (1 + ((n : ℝ) + v - 1) * x)) := by
  intro m n hmn
  refine one_div_le_one_div_of_le (pmm_denom_pos hv hx0 hx1 m) ?_
  have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
  nlinarith

private lemma pmm_inv_denom_tendsto_zero {v x : ℝ} (hx0 : 0 < x) :
    Filter.Tendsto (fun n : ℕ ↦ 1 / (1 + ((n : ℝ) + v - 1) * x)) Filter.atTop (nhds 0) := by
  have hlin : Filter.Tendsto (fun n : ℕ ↦ x * (n : ℝ) + ((1 - x) + v * x))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_add
      (Filter.Tendsto.const_mul_atTop hx0 tendsto_natCast_atTop_atTop) tendsto_const_nhds
  have hfun : (fun n : ℕ ↦ 1 / (1 + ((n : ℝ) + v - 1) * x)) =
      (fun n : ℕ ↦ 1 / (x * (n : ℝ) + ((1 - x) + v * x))) := by
    ext n; congr 1; ring
  rw [hfun]
  exact tendsto_const_nhds.div_atTop hlin

private lemma pmm_tendsto_two_mul_nat :
    Filter.Tendsto (fun K : ℕ ↦ 2 * K) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  exact ⟨b, fun K hK ↦ by omega⟩

private lemma pmm_pairedTerm_eq_sub (v x : ℝ) (k : ℕ) :
    pmmPairedTerm v x k =
      1 / (1 + (((2 * k : ℕ) : ℝ) + v - 1) * x) -
        1 / (1 + (((2 * k + 1 : ℕ) : ℝ) + v - 1) * x) := by
  simp only [pmmPairedTerm, pmmSeriesTerm]
  have heven : (-1 : ℝ) ^ (2 * k) = 1 := Even.neg_one_pow (even_two_mul k)
  have hodd : (-1 : ℝ) ^ (2 * k + 1) = -1 := Odd.neg_one_pow ⟨k, rfl⟩
  rw [heven, hodd, neg_div, ← sub_eq_add_neg]

private lemma pmm_pairedTerm_nonneg {v x : ℝ} (hv : 0 < v) (hx0 : 0 < x) (hx1 : x < 1) (k : ℕ) :
    0 ≤ pmmPairedTerm v x k := by
  rw [pmm_pairedTerm_eq_sub]
  have hle : 2 * k ≤ 2 * k + 1 := Nat.le_succ (2 * k)
  linarith [pmm_inv_denom_antitone hv hx0 hx1 hle]

private lemma pmm_sum_range_two_mul (f : ℕ → ℝ) (K : ℕ) :
    ∑ n ∈ Finset.range (2 * K), f n = ∑ k ∈ Finset.range K, (f (2 * k) + f (2 * k + 1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h2 : 2 * (K + 1) = 2 * K + 1 + 1 := by ring
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

/-- Conditional convergence of the alternating partial sums
`∑_{n < N} (-1)^n / (1 + (n + v - 1) * x)` to `∑' k : ℕ, pmmPairedTerm v x k`, together with
unconditional summability of the paired series (`line 164`). -/
theorem casePMM_oneStep_series_tendsto {v x : ℝ} (hv : 0 < v) (hx0 : 0 < x) (hx1 : x < 1) :
    Summable (pmmPairedTerm v x) ∧
    Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, pmmSeriesTerm v x n)
      Filter.atTop (nhds (∑' k : ℕ, pmmPairedTerm v x k)) := by
  let a : ℕ → ℝ := fun n ↦ 1 / (1 + ((n : ℝ) + v - 1) * x)
  have ha_anti : Antitone a := pmm_inv_denom_antitone hv hx0 hx1
  have ha_lim : Filter.Tendsto a Filter.atTop (nhds 0) := pmm_inv_denom_tendsto_zero hx0
  rcases ha_anti.tendsto_alternating_series_of_tendsto_zero ha_lim with ⟨L, hL⟩
  have hL' : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, pmmSeriesTerm v x n)
      Filter.atTop (nhds L) := by
    have hfun : (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * a n) =
        (fun N : ℕ ↦ ∑ n ∈ Finset.range N, pmmSeriesTerm v x n) := by
      ext N
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp [a, pmmSeriesTerm, div_eq_mul_inv]
    rwa [← hfun]
  have h2K : Filter.Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, pmmPairedTerm v x k)
      Filter.atTop (nhds L) := by
    have hcomp := hL'.comp pmm_tendsto_two_mul_nat
    have heq : (fun K : ℕ ↦ ∑ k ∈ Finset.range K, pmmPairedTerm v x k) =
        (fun K : ℕ ↦ ∑ n ∈ Finset.range (2 * K), pmmSeriesTerm v x n) := by
      ext K
      exact (pmm_sum_range_two_mul (pmmSeriesTerm v x) K).symm
    rwa [heq]
  have hhasSum : HasSum (pmmPairedTerm v x) L :=
    (hasSum_iff_tendsto_nat_of_nonneg (pmm_pairedTerm_nonneg hv hx0 hx1) L).mpr h2K
  rw [← hhasSum.tsum_eq] at hL'
  exact ⟨hhasSum.summable, hL'⟩

/-- Unconditional summability of the paired alternating series defining `pmmOneStepSeries v x` for
`0 < v` and `x ∈ (0, 1)`. -/
theorem casePMM_oneStep_series_summable {v x : ℝ} (hv : 0 < v) (hx0 : 0 < x) (hx1 : x < 1) :
    Summable (pmmPairedTerm v x) :=
  (casePMM_oneStep_series_tendsto hv hx0 hx1).1

/-- Strict positivity `0 < pmmOneStepSeries v x` on `(0, 1)` for `0 < v`. -/
theorem casePMM_oneStep_series_pos {v x : ℝ} (hv : 0 < v) (hx0 : 0 < x) (hx1 : x < 1) :
    0 < pmmOneStepSeries v x := by
  rw [pmmOneStepSeries_def]
  have hs := casePMM_oneStep_series_summable hv hx0 hx1
  have h0_pos : 0 < pmmPairedTerm v x 0 := by
    rw [pmm_pairedTerm_eq_sub]
    have hd0 : 0 < 1 + (((2 * 0 : ℕ) : ℝ) + v - 1) * x := pmm_denom_pos hv hx0 hx1 0
    have hd1 : 0 < 1 + (((2 * 0 + 1 : ℕ) : ℝ) + v - 1) * x := pmm_denom_pos hv hx0 hx1 1
    rw [sub_pos]
    refine one_div_lt_one_div_of_lt hd0 ?_
    push_cast
    linarith
  have hsum_pos : 0 < ∑' k : ℕ, pmmPairedTerm v x k :=
    hs.tsum_pos (pmm_pairedTerm_nonneg hv hx0 hx1) 0 h0_pos
  exact mul_pos (div_pos zero_lt_one hx0) hsum_pos

/-- Functional equation `h(x) = g(x) + g(V_α x) * ω_α(x)` satisfied by `pmmOneStepSeries`
(`line 78`). -/
theorem casePMM_oneStep_series_rel {v x : ℝ} (hv : 0 < v) (hx0 : 0 < x) (hx1 : x < 1) :
    pmmTwoBranchDensity v x =
      pmmOneStepSeries v x +
        pmmOneStepSeries v (mobiusEval pmmTwoBranchM1 x) * mobiusJacobian pmmTwoBranchM1 x := by
  have hd1 : 1 + x ≠ 0 := by linarith
  have hVa_pos : 0 < x / (1 + x) := div_pos hx0 (by linarith)
  have hVa_lt1 : x / (1 + x) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hs0 := casePMM_oneStep_series_summable hv hx0 hx1
  have hs1 := casePMM_oneStep_series_summable hv hVa_pos hVa_lt1
  let a : ℕ → ℝ := fun n ↦ 1 / (1 + ((n : ℝ) + v - 1) * x)
  have hterm_shift : ∀ n : ℕ,
      (1 / (x / (1 + x))) *
        (1 / (1 + ((n : ℝ) + v - 1) * (x / (1 + x)))) *
        (|(1 : ℝ) - 0| / (1 + x) ^ 2) =
      (1 / x) * a (n + 1) := by
    intro n
    dsimp only [a]
    have hden_n : 1 + ((n : ℝ) + v - 1) * (x / (1 + x)) =
        (1 + (((n + 1 : ℕ) : ℝ) + v - 1) * x) / (1 + x) := by
      rw [mul_div_assoc', add_div' _ _ _ hd1]
      congr 1; push_cast; ring
    have habs : |(1 : ℝ) - 0| = 1 := by norm_num
    have ha_ne : 1 + (((n + 1 : ℕ) : ℝ) + v - 1) * x ≠ 0 :=
      (pmm_denom_pos hv hx0 hx1 (n + 1)).ne'
    rw [hden_n, habs, one_div_div, one_div_div]
    field_simp [hx0.ne', hd1, ha_ne]
  have hpair0 : ∀ k : ℕ, (1 / x) * pmmPairedTerm v x k =
      (1 / x) * a (2 * k) - (1 / x) * a (2 * k + 1) := by
    intro k
    rw [pmm_pairedTerm_eq_sub]
    dsimp only [a]
    ring
  have hpair1 : ∀ k : ℕ,
      (1 / (x / (1 + x))) * pmmPairedTerm v (x / (1 + x)) k *
        (|(1 : ℝ) - 0| / (1 + x) ^ 2) =
      (1 / x) * a (2 * k + 1) - (1 / x) * a (2 * k + 2) := by
    intro k
    rw [pmm_pairedTerm_eq_sub, mul_sub (1 / (x / (1 + x))),
      sub_mul _ _ (|(1 : ℝ) - 0| / (1 + x) ^ 2)]
    have h1 := hterm_shift (2 * k)
    have h2 := hterm_shift (2 * k + 1)
    have h2k1 : (2 * k + 1 : ℕ) = 2 * k + 1 := rfl
    have h2k2 : (2 * k + 1 + 1 : ℕ) = 2 * k + 2 := rfl
    rw [h1, h2, h2k1, h2k2]
  simp only [pmmOneStepSeries, pmmTwoBranchM1, mobiusEval_matrix, mobiusJacobian_matrix,
    zero_add, one_mul]
  rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_right]
  have hs0' : Summable (fun k : ℕ ↦ (1 / x) * pmmPairedTerm v x k) := hs0.mul_left _
  have hs1' : Summable (fun k : ℕ ↦
      (1 / (x / (1 + x))) * pmmPairedTerm v (x / (1 + x)) k *
        (|(1 : ℝ) - 0| / (1 + x) ^ 2)) :=
    (hs1.mul_left _).mul_right _
  rw [← hs0'.tsum_add hs1']
  have htel_term : (fun k : ℕ ↦
      (1 / x) * pmmPairedTerm v x k +
        (1 / (x / (1 + x))) * pmmPairedTerm v (x / (1 + x)) k *
          (|(1 : ℝ) - 0| / (1 + x) ^ 2)) =
      (fun k : ℕ ↦ (1 / x) * a (2 * k) - (1 / x) * a (2 * k + 2)) := by
    ext k
    rw [hpair0 k, hpair1 k]
    ring
  rw [htel_term]
  have hnonneg : ∀ k : ℕ, 0 ≤ (1 / x) * a (2 * k) - (1 / x) * a (2 * k + 2) := by
    intro k
    have hle : a (2 * k + 2) ≤ a (2 * k) :=
      pmm_inv_denom_antitone hv hx0 hx1 (by omega)
    have hx_inv : 0 ≤ 1 / x := by positivity
    nlinarith
  have hpartial : ∀ K : ℕ,
      ∑ k ∈ Finset.range K, ((1 / x) * a (2 * k) - (1 / x) * a (2 * k + 2)) =
        (1 / x) * a 0 - (1 / x) * a (2 * K) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      have h2 : 2 * (K + 1) = 2 * K + 2 := by ring
      rw [h2]
      ring
  have hlim_a2K : Filter.Tendsto (fun K : ℕ ↦ (1 / x) * a (2 * K)) Filter.atTop (nhds 0) := by
    have hcomp := (pmm_inv_denom_tendsto_zero (v := v) hx0).comp pmm_tendsto_two_mul_nat
    simpa [a] using hcomp.const_mul (1 / x)
  have htelesum : Filter.Tendsto
      (fun K : ℕ ↦ ∑ k ∈ Finset.range K, ((1 / x) * a (2 * k) - (1 / x) * a (2 * k + 2)))
      Filter.atTop (nhds ((1 / x) * a 0)) := by
    have heq : (fun K : ℕ ↦ ∑ k ∈ Finset.range K, ((1 / x) * a (2 * k) - (1 / x) * a (2 * k + 2))) =
        (fun K : ℕ ↦ (1 / x) * a 0 - (1 / x) * a (2 * K)) := funext hpartial
    rw [heq]
    simpa using tendsto_const_nhds.sub hlim_a2K
  have hhasSum : HasSum (fun k : ℕ ↦ (1 / x) * a (2 * k) - (1 / x) * a (2 * k + 2))
      ((1 / x) * a 0) :=
    (hasSum_iff_tendsto_nat_of_nonneg hnonneg ((1 / x) * a 0)).mpr htelesum
  rw [hhasSum.tsum_eq]
  simp [pmmTwoBranchDensity_def, a, mul_comm]

/-- Invariance of `pmmOneStepSeries v` for the 1-step extension of the `(+, -)` two-branch map
when `0 < v` (`line 164`). -/
theorem casePMM_oneStep_series_invariant {v : ℝ} (hv : 0 < v) :
    IsInvariantDensityThree
      (mobiusEval (pmmTwoBranchM2 v))
      (mobiusEval pmmTwoBranchM1 ∘ mobiusEval pmmTwoBranchM1)
      (mobiusEval pmmTwoBranchM1 ∘ mobiusEval (pmmTwoBranchM2 v))
      (mobiusJacobian (pmmTwoBranchM2 v))
      (fun x ↦ mobiusJacobian pmmTwoBranchM1 (mobiusEval pmmTwoBranchM1 x) *
        mobiusJacobian pmmTwoBranchM1 x)
      (fun x ↦ mobiusJacobian pmmTwoBranchM1 (mobiusEval (pmmTwoBranchM2 v) x) *
        mobiusJacobian (pmmTwoBranchM2 v) x)
      (pmmOneStepSeries v) (Set.Ioo 0 1) := by
  intro x hx
  rcases hx with ⟨hx0, hx1⟩
  have hVa_mem : mobiusEval pmmTwoBranchM1 x ∈ Set.Ioo (0 : ℝ) 1 := by
    simp only [pmmTwoBranchM1, mobiusEval_matrix, zero_add, one_mul, Set.mem_Ioo]
    refine ⟨div_pos hx0 (by linarith), ?_⟩
    rw [div_lt_one (by linarith)]
    linarith
  have hVv_mem : mobiusEval (pmmTwoBranchM2 v) x ∈ Set.Ioo (0 : ℝ) 1 := by
    simp only [pmmTwoBranchM2, mobiusEval_matrix, Set.mem_Ioo]
    have hd : 0 < 1 + (2 * v - 1) * x := by nlinarith
    have hn : 0 < 1 + (v - 1) * x := by nlinarith
    refine ⟨div_pos hn hd, ?_⟩
    rw [div_lt_one hd]
    nlinarith
  have h_inv := casePMM_twoBranch_invariant hv x ⟨hx0, hx1⟩
  have hrel_x := casePMM_oneStep_series_rel hv hx0 hx1
  have hrel_Va := casePMM_oneStep_series_rel hv hVa_mem.1 hVa_mem.2
  have hrel_Vv := casePMM_oneStep_series_rel hv hVv_mem.1 hVv_mem.2
  set V_a := mobiusEval pmmTwoBranchM1
  set V_v := mobiusEval (pmmTwoBranchM2 v)
  set ω_a := mobiusJacobian pmmTwoBranchM1
  set ω_v := mobiusJacobian (pmmTwoBranchM2 v)
  set h := pmmTwoBranchDensity v
  set g := pmmOneStepSeries v
  have h1 : h (V_a x) * ω_a x =
      g (V_a x) * ω_a x + g (V_a (V_a x)) * (ω_a (V_a x) * ω_a x) := by
    rw [hrel_Va]; ring
  have h2 : h (V_v x) * ω_v x =
      g (V_v x) * ω_v x + g (V_a (V_v x)) * (ω_a (V_v x) * ω_v x) := by
    rw [hrel_Vv]; ring
  have hsum : h (V_a x) * ω_a x + h (V_v x) * ω_v x = h x := h_inv
  rw [h1, h2, hrel_x] at hsum
  dsimp only [Function.comp_apply]
  linarith

/-- First branch matrix `M_l = [[1, 3l - 1], [0, l]]` of the three-branch `(+, -, -)` family
(`line 166`). -/
def pmmThreeM1 (l : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mobiusMatrix 1 (3 * l - 1) 0 l

/-- Second branch matrix `M_m = [[2, 3m - 2], [1, m - 1]]` of the three-branch `(+, -, -)` family
(`line 166`). -/
def pmmThreeM2 (m : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mobiusMatrix 2 (3 * m - 2) 1 (m - 1)

/-- Third branch matrix `M_v = [[1, 2v - 1], [1, v - 1]]` of the three-branch `(+, -, -)` family
(`line 166`). -/
def pmmThreeM3 (v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mobiusMatrix 1 (2 * v - 1) 1 (v - 1)

/-- Sign verification: for `0 < l`, `0 < m`, `0 < v`, the three-branch system has type
`(+, -, -)` (`line 160`). -/
theorem casePMM_hasSigns {l m v : ℝ} (hl : 0 < l) (hm : 0 < m) (hv : 0 < v) :
    HasThreeBranchSigns (pmmThreeM1 l) (pmmThreeM2 m) (pmmThreeM3 v) .pos .neg .neg := by
  refine ⟨?_, ?_, ?_⟩
  · change 0 < (pmmThreeM1 l).det
    rw [pmmThreeM1, mobiusMatrix_det]
    linarith
  · change (pmmThreeM2 m).det < 0
    rw [pmmThreeM2, mobiusMatrix_det]
    linarith
  · change (pmmThreeM3 v).det < 0
    rw [pmmThreeM3, mobiusMatrix_det]
    linarith

/-- Explicit formulas for the dual branches `V_l*`, `V_m*`, `V_v*`, and `V_{vv}*`
(`lines 168`, `180`). -/
theorem casePMM_dualBranches (l m v y : ℝ) :
    dualEval (pmmThreeM1 l) y = 3 * l - 1 + l * y ∧
    dualEval (pmmThreeM2 m) y = (3 * m - 2 + (m - 1) * y) / (2 + y) ∧
    dualEval (pmmThreeM3 v) y = (2 * v - 1 + (v - 1) * y) / (1 + y) ∧
    (v ≠ 0 → 1 + y ≠ 0 → 2 + y ≠ 0 →
      dualEval (pmmThreeM3 v) (dualEval (pmmThreeM3 v) y) =
        (2 * v - 1 + v * y) / (2 + y)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [pmmThreeM1, dualEval_matrix]
  · simp [pmmThreeM2, dualEval_matrix]
  · simp [pmmThreeM3, dualEval_matrix]
  · intro hv0 hy1 hy2
    simp only [pmmThreeM3, dualEval_matrix, one_mul]
    have hden : 1 + (2 * v - 1 + (v - 1) * y) / (1 + y) =
        (v * (2 + y)) / (1 + y) := by
      rw [add_div' _ _ _ hy1]
      congr 1; ring
    have hnum : 2 * v - 1 + (v - 1) * ((2 * v - 1 + (v - 1) * y) / (1 + y)) =
        (v * (2 * v - 1 + v * y)) / (1 + y) := by
      rw [mul_div_assoc', add_div' _ _ _ hy1]
      congr 1; ring
    rw [hnum, hden, div_div_div_cancel_right₀ hy1]
    exact mul_div_mul_left _ _ hv0

/-- Fixed point `ξ = (3l - 1) / (1 - l)` of `V_l*` when `l ≠ 1` (`line 169`). -/
noncomputable def pmmXi (l : ℝ) : ℝ :=
  (3 * l - 1) / (1 - l)

/-- **Lemma 6** (`arXiv:2311.14978`, Section 2, lines 169-172):
For `l ≠ 1`, the unique real fixed point of `V_l*` is `ξ = (3l - 1) / (1 - l)`, whereas for
`l = 1`, `V_l*(y) = y + 2` has no real fixed point (corresponding to `ξ = ∞`). -/
theorem casePMM_lemma6_fixedPoint (l : ℝ) :
    (∀ y : ℝ, l ≠ 1 → (dualEval (pmmThreeM1 l) y = y ↔ y = pmmXi l)) ∧
    (∀ y : ℝ, dualEval (pmmThreeM1 1) y ≠ y) := by
  constructor
  · intro y hl1
    have h1l : 1 - l ≠ 0 := sub_ne_zero.mpr hl1.symm
    simp only [pmmThreeM1, dualEval_matrix, zero_mul, add_zero, div_one, pmmXi]
    constructor
    · intro hfix
      refine (eq_div_iff h1l).mpr ?_
      linarith
    · intro hy
      rw [hy]
      field_simp [h1l]
      ring
  · intro y
    simp [pmmThreeM1, dualEval_matrix]
    norm_num

/-- **Lemma 7** (`arXiv:2311.14978`, Section 2, lines 173-188):
For `0 < l ≤ 1`, `0 < m`, and `0 < v`, under the dual configuration conditions
`η = V_m*(ξ) = V_v*(ξ)` and `V_m*(η) = V_{vv}*(η)` (with the `ξ = ∞` limit `V_m*(∞) = V_v*(∞)`,
i.e., `m - 1 = v - 1`, at `l = 1`), the equality `m = v` is equivalent to `l = 1`. -/
theorem casePMM_lemma7_mu_eq_nu_iff {l m v : ℝ}
    (hl0 : 0 < l) (hl1 : l ≤ 1) (hm : 0 < m) (hv : 0 < v)
    (hdual : if l < 1 then
        let ξ := pmmXi l
        let η := dualEval (pmmThreeM2 m) ξ
        dualEval (pmmThreeM2 m) ξ = dualEval (pmmThreeM3 v) ξ ∧
        dualEval (pmmThreeM2 m) η = dualEval (pmmThreeM3 v) (dualEval (pmmThreeM3 v) η)
      else
        m - 1 = v - 1) :
    m = v ↔ l = 1 := by
  constructor
  · intro hmv
    by_contra hnl1
    have hlt1 : l < 1 := lt_of_le_of_ne hl1 hnl1
    split_ifs at hdual
    rcases hdual with ⟨hcond1, _⟩
    have h1l : 0 < 1 - l := sub_pos.mpr hlt1
    have h2ξ : 2 + pmmXi l ≠ 0 := by
      simp only [pmmXi]
      rw [add_div' _ _ _ h1l.ne']
      have : 2 * (1 - l) + (3 * l - 1) = 1 + l := by ring
      rw [this]
      exact div_ne_zero (by linarith) h1l.ne'
    have h1ξ : 1 + pmmXi l ≠ 0 := by
      simp only [pmmXi]
      rw [add_div' _ _ _ h1l.ne']
      have : 1 * (1 - l) + (3 * l - 1) = 2 * l := by ring
      rw [this]
      exact div_ne_zero (by linarith) h1l.ne'
    simp only [pmmThreeM2, pmmThreeM3, dualEval_matrix, one_mul] at hcond1
    rw [div_eq_div_iff h2ξ h1ξ] at hcond1
    subst hmv
    have hzero : m * (1 + pmmXi l) = 0 := by linarith
    rcases mul_eq_zero.mp hzero with hm0 | h1ξ0
    · linarith
    · exact h1ξ h1ξ0
  · intro hl1_eq
    have hnot_lt : ¬ l < 1 := by linarith
    split_ifs at hdual
    linarith

/-- **Lemma 8** (`arXiv:2311.14978`, Section 2, lines 189-208):
Suppose `0 < l < 1`, `0 < m`, `0 < v`, `η = V_m*(ξ) = V_v*(ξ)`, and `V_m*(η) = V_{vv}*(η)` (with
`2 + η ≠ 0`). Then `η = ξ` (and `4*m^2 - 4*m*v + m^2*v - m*v^2 = v`). -/
theorem casePMM_lemma8_eta_eq_xi {l m v η : ℝ}
    (hl0 : 0 < l) (hl1 : l < 1) (hm : 0 < m) (hv : 0 < v)
    (hη_def : η = dualEval (pmmThreeM2 m) (pmmXi l))
    (hcond1 : dualEval (pmmThreeM2 m) (pmmXi l) = dualEval (pmmThreeM3 v) (pmmXi l))
    (hcond2 : dualEval (pmmThreeM2 m) η =
      dualEval (pmmThreeM3 v) (dualEval (pmmThreeM3 v) η))
    (hη2 : η + 2 ≠ 0) :
    η = pmmXi l ∧ 4 * m ^ 2 - 4 * m * v + m ^ 2 * v - m * v ^ 2 = v := by
  have h1l : 0 < 1 - l := sub_pos.mpr hl1
  set ξ := pmmXi l
  have hξ2_pos : 0 < ξ + 2 := by
    simp only [ξ, pmmXi]
    rw [div_add' _ _ _ h1l.ne']
    have : (3 * l - 1) + 2 * (1 - l) = 1 + l := by ring
    rw [this]
    exact div_pos (by linarith) h1l
  have hξ1_pos : 0 < ξ + 1 := by
    simp only [ξ, pmmXi]
    rw [div_add' _ _ _ h1l.ne']
    have : (3 * l - 1) + 1 * (1 - l) = 2 * l := by ring
    rw [this]
    exact div_pos (by linarith) h1l
  have h2ξ : 2 + ξ ≠ 0 := by linarith
  have h1ξ : 1 + ξ ≠ 0 := by linarith
  have hcond1' : (3 * m - 2 + (m - 1) * ξ) / (2 + ξ) =
      (2 * v - 1 + (v - 1) * ξ) / (1 + ξ) := by
    simpa [pmmThreeM2, pmmThreeM3, dualEval_matrix] using hcond1
  rw [div_eq_div_iff h2ξ h1ξ] at hcond1'
  have hquad_ξ : (m - v) * (ξ + 2) ^ 2 = m := by linarith
  have hmv_pos : 0 < m - v := by
    have hsq_pos : 0 < (ξ + 2) ^ 2 := sq_pos_of_pos hξ2_pos
    nlinarith
  have hη1 : 1 + η ≠ 0 := by
    intro hneg1
    have hVv : η = (2 * v - 1 + (v - 1) * ξ) / (1 + ξ) := by
      rw [hη_def, hcond1]
      simp [pmmThreeM3, dualEval_matrix]
    rw [hVv] at hneg1
    have hmul := congrArg (· * (1 + ξ)) hneg1
    field_simp [h1ξ] at hmul
    have : v * (ξ + 2) = 0 := by linarith
    nlinarith
  have h2η : 2 + η ≠ 0 := by
    intro h0
    apply hη2
    linarith
  have hvv_eq := (casePMM_dualBranches l m v η).2.2.2 hv.ne' hη1 h2η
  rw [hvv_eq] at hcond2
  have hcond2' : (3 * m - 2 + (m - 1) * η) / (2 + η) =
      (2 * v - 1 + v * η) / (2 + η) := by
    simpa [pmmThreeM2, dualEval_matrix] using hcond2
  rw [div_eq_div_iff h2η h2η] at hcond2'
  have hcancel := mul_right_cancel₀ h2η hcond2'
  have hlin_η : (v - m + 1) * η = 3 * m - 2 * v - 1 := by linarith
  have hVv_η : η * (1 + ξ) = 2 * v - 1 + (v - 1) * ξ := by
    have hVv : η = (2 * v - 1 + (v - 1) * ξ) / (1 + ξ) := by
      rw [hη_def, hcond1]
      simp [pmmThreeM3, dualEval_matrix]
    exact (eq_div_iff h1ξ).mp hVv
  have hlin_ξ : (m - v) * (v + 2) * (ξ + 2) = 2 * m - v := by
    have hstep : ((v - m + 1) * η) * (1 + ξ) = (3 * m - 2 * v - 1) * (1 + ξ) :=
      congrArg (· * (1 + ξ)) hlin_η
    have hrew : ((v - m + 1) * η) * (1 + ξ) = (v - m + 1) * (η * (1 + ξ)) := by ring
    rw [hrew, hVv_η] at hstep
    linarith
  have hsq_id : (m - v) * (v + 2) ^ 2 * ((m - v) * (ξ + 2) ^ 2) =
      ((m - v) * (v + 2) * (ξ + 2)) ^ 2 := by ring
  rw [hquad_ξ, hlin_ξ] at hsq_id
  have hpoly_v : v * (4 * m ^ 2 - 4 * m * v + m ^ 2 * v - m * v ^ 2 - v) = 0 := by linarith
  have hpoly : 4 * m ^ 2 - 4 * m * v + m ^ 2 * v - m * v ^ 2 = v := by
    rcases mul_eq_zero.mp hpoly_v with hv0 | h0
    · linarith
    · linarith
  have hvm1 : v - m + 1 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hlin_η
    linarith
  have hη_eq : η = ξ := by
    have h1 : (v - m + 1) * (m - v) * (v + 2) * (η - ξ) = 0 := by
      calc
        (v - m + 1) * (m - v) * (v + 2) * (η - ξ)
            = ((v - m + 1) * η) * ((m - v) * (v + 2)) -
                (v - m + 1) * ((m - v) * (v + 2) * (ξ + 2)) +
                2 * (v - m + 1) * ((m - v) * (v + 2)) := by ring
        _ = (3 * m - 2 * v - 1) * ((m - v) * (v + 2)) -
              (v - m + 1) * (2 * m - v) +
              2 * (v - m + 1) * ((m - v) * (v + 2)) := by rw [hlin_η, hlin_ξ]
        _ = 4 * m ^ 2 - 4 * m * v + m ^ 2 * v - m * v ^ 2 - v := by ring
        _ = 0 := by linarith
    have hfac_ne : (v - m + 1) * (m - v) * (v + 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hvm1 hmv_pos.ne') (by linarith)
    rcases mul_eq_zero.mp h1 with hzero | hdiff
    · exact absurd hzero hfac_ne
    · linarith
  exact ⟨hη_eq, hpoly⟩

private lemma pmm_convex_pos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < a * (1 - t) + b * t := by
  by_cases ht : t = 0
  · subst ht; linarith
  · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
    have h1 : 0 ≤ a * (1 - t) := mul_nonneg ha.le (sub_nonneg.mpr ht1)
    have h2 : 0 < b * t := mul_pos hb ht_pos
    linarith

/-- **Theorem 2, Part 1** (`arXiv:2311.14978`, Section 2, lines 210-213):
When `0 < l < 1`, `0 < m`, `0 < v`, `η = V_m*(ξ) = V_v*(ξ)`, and `V_m*(η) = V_{vv}*(η)` (so
`ξ = η` by Lemma 8), the three-branch map `S` has a natural dual with constant conjugacy
`ψ(t) ≡ ξ` and `g(x) = 1 / (1 + ξ * x)^2` is an invariant density of `S` on `(0, 1)`. -/
theorem casePMM_theorem2_naturalDual {l m v η : ℝ}
    (hl0 : 0 < l) (hl1 : l < 1) (hm : 0 < m) (hv : 0 < v)
    (hη_def : η = dualEval (pmmThreeM2 m) (pmmXi l))
    (hcond1 : dualEval (pmmThreeM2 m) (pmmXi l) = dualEval (pmmThreeM3 v) (pmmXi l))
    (hcond2 : dualEval (pmmThreeM2 m) η =
      dualEval (pmmThreeM3 v) (dualEval (pmmThreeM3 v) η))
    (hη2 : η + 2 ≠ 0) :
    pmmXi l = η ∧
    IsNaturalDualThree (pmmThreeM1 l) (pmmThreeM2 m) (pmmThreeM3 v)
      ((1 - l) ^ 2) ((1 - l) * (3 * l - 1)) ((3 * l - 1) ^ 2) ∧
    IsInvariantDensityThreeM (pmmThreeM1 l) (pmmThreeM2 m) (pmmThreeM3 v)
      (fun x ↦ 1 / (1 + pmmXi l * x) ^ 2) (Set.Ioo 0 1) := by
  have h1l : 0 < 1 - l := sub_pos.mpr hl1
  have hlem8 := casePMM_lemma8_eta_eq_xi hl0 hl1 hm hv hη_def hcond1 hcond2 hη2
  have hξ_eq_η : pmmXi l = η := hlem8.1.symm
  have hfix1 : dualEval (pmmThreeM1 l) (pmmXi l) = pmmXi l :=
    ((casePMM_lemma6_fixedPoint l).1 (pmmXi l) hl1.ne).mpr rfl
  have hfix2 : dualEval (pmmThreeM2 m) (pmmXi l) = pmmXi l :=
    hη_def.symm.trans hξ_eq_η.symm
  have hfix3 : dualEval (pmmThreeM3 v) (pmmXi l) = pmmXi l :=
    hcond1.symm.trans hfix2
  have hψ_const : ∀ t : ℝ, (1 - l) + (3 * l - 1) * t ≠ 0 →
      ((1 - l) * (3 * l - 1) + (3 * l - 1) ^ 2 * t) /
        ((1 - l) ^ 2 + (1 - l) * (3 * l - 1) * t) = pmmXi l := by
    intro t ht
    simp only [pmmXi]
    have hden : (1 - l) ^ 2 + (1 - l) * (3 * l - 1) * t =
        (1 - l) * ((1 - l) + (3 * l - 1) * t) := by ring
    have hnum : (1 - l) * (3 * l - 1) + (3 * l - 1) ^ 2 * t =
        (3 * l - 1) * ((1 - l) + (3 * l - 1) * t) := by ring
    rw [hnum, hden]
    exact mul_div_mul_right _ _ ht
  refine ⟨hξ_eq_η, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro t ht
      rcases ht with ⟨ht0, ht1⟩
      have hlin : 0 < (1 - l) + (3 * l - 1) * t := by
        have : (1 - l) + (3 * l - 1) * t = (1 - l) * (1 - t) + 2 * l * t := by ring
        rw [this]
        exact pmm_convex_pos h1l (by linarith) ht0 ht1
      have hfac : (1 - l) ^ 2 + (1 - l) * (3 * l - 1) * t =
          (1 - l) * ((1 - l) + (3 * l - 1) * t) := by ring
      rw [hfac]
      exact mul_ne_zero h1l.ne' hlin.ne'
    · intro x hx
      rcases hx with ⟨hx0, hx1⟩
      have hx_lin : (1 - l) + (3 * l - 1) * x ≠ 0 := by
        have : (1 - l) + (3 * l - 1) * x = (1 - l) * (1 - x) + 2 * l * x := by ring
        rw [this]
        exact (pmm_convex_pos h1l (by linarith) hx0 hx1).ne'
      have hx1_lin : (1 - l) + (3 * l - 1) * mobiusEval (pmmThreeM1 l) x ≠ 0 := by
        simp only [pmmThreeM1, mobiusEval_matrix, zero_add]
        have hd : 1 + (3 * l - 1) * x ≠ 0 := by nlinarith
        rw [mul_div_assoc', add_div' _ _ _ hd]
        apply div_ne_zero _ hd
        have : (1 - l) * (1 + (3 * l - 1) * x) + (3 * l - 1) * (l * x) =
            (1 - l) * (1 - x) + 2 * l * x := by ring
        rw [this]
        exact (pmm_convex_pos h1l (by linarith) hx0 hx1).ne'
      have hx2_lin : (1 - l) + (3 * l - 1) * mobiusEval (pmmThreeM2 m) x ≠ 0 := by
        simp only [pmmThreeM2, mobiusEval_matrix]
        have hd : 2 + (3 * m - 2) * x ≠ 0 := by nlinarith
        rw [mul_div_assoc', add_div' _ _ _ hd]
        apply div_ne_zero _ hd
        have hrew : (1 - l) * (2 + (3 * m - 2) * x) +
            (3 * l - 1) * (1 + (m - 1) * x) =
            (1 + l) * (1 - x) + 2 * m * x := by ring
        rw [hrew]
        exact (pmm_convex_pos (by linarith) (by linarith) hx0 hx1).ne'
      have hx3_lin : (1 - l) + (3 * l - 1) * mobiusEval (pmmThreeM3 v) x ≠ 0 := by
        simp only [pmmThreeM3, mobiusEval_matrix]
        have hd : 1 + (2 * v - 1) * x ≠ 0 := by nlinarith
        rw [mul_div_assoc', add_div' _ _ _ hd]
        apply div_ne_zero _ hd
        have hrew : (1 - l) * (1 + (2 * v - 1) * x) +
            (3 * l - 1) * (1 + (v - 1) * x) =
            2 * l * (1 - x) + v * (1 + l) * x := by ring
        rw [hrew]
        have hvl : 0 < v * (1 + l) := mul_pos hv (by linarith)
        exact (pmm_convex_pos (by linarith) hvl hx0 hx1).ne'
      dsimp only
      refine ⟨?_, ?_, ?_⟩
      · rw [hψ_const _ hx1_lin, hψ_const _ hx_lin, hfix1]
      · rw [hψ_const _ hx2_lin, hψ_const _ hx_lin, hfix2]
      · rw [hψ_const _ hx3_lin, hψ_const _ hx_lin, hfix3]
  · refine naturalDualThree_single_pole_invariant
      (pmmThreeM1 l) (pmmThreeM2 m) (pmmThreeM3 v) hfix1 hfix2 hfix3 ?_ ?_ ?_ ?_ ?_
    · simp [pmmThreeM1]
    · simp only [pmmThreeM2, mobiusMatrix_zero_zero, mobiusMatrix_one_zero, pmmXi]
      rw [one_mul, add_div' _ _ _ h1l.ne']
      have : 2 * (1 - l) + (3 * l - 1) = 1 + l := by ring
      rw [this]
      exact div_ne_zero (by linarith) h1l.ne'
    · simp only [pmmThreeM3, mobiusMatrix_zero_zero, mobiusMatrix_one_zero, pmmXi]
      rw [one_mul, add_div' _ _ _ h1l.ne']
      have : 1 * (1 - l) + (3 * l - 1) = 2 * l := by ring
      rw [this]
      exact div_ne_zero (by linarith) h1l.ne'
    · have hm_rel : m * (1 - l) = l * (1 + l) := by
        have hfix2' := hfix2
        simp only [pmmThreeM2, dualEval_matrix, one_mul, pmmXi] at hfix2'
        have h2ξ : 2 + (3 * l - 1) / (1 - l) ≠ 0 := by
          rw [add_div' _ _ _ h1l.ne']
          have : 2 * (1 - l) + (3 * l - 1) = 1 + l := by ring
          rw [this]
          exact div_ne_zero (by linarith) h1l.ne'
        rw [div_eq_iff h2ξ] at hfix2'
        have hmul := congrArg (· * (1 - l)) hfix2'
        field_simp [h1l.ne'] at hmul
        linarith
      have hv_rel : v * (1 - l ^ 2) = 4 * l ^ 2 := by
        have hfix3' := hfix3
        simp only [pmmThreeM3, dualEval_matrix, one_mul, pmmXi] at hfix3'
        have h1ξ : 1 + (3 * l - 1) / (1 - l) ≠ 0 := by
          rw [add_div' _ _ _ h1l.ne']
          have : 1 * (1 - l) + (3 * l - 1) = 2 * l := by ring
          rw [this]
          exact div_ne_zero (by linarith) h1l.ne'
        rw [div_eq_iff h1ξ] at hfix3'
        have hmul := congrArg (· * (1 - l)) hfix3'
        field_simp [h1l.ne'] at hmul
        linarith
      simp only [pmmThreeM1, pmmThreeM2, pmmThreeM3, mobiusMatrix_det,
        mobiusMatrix_zero_zero, mobiusMatrix_one_zero, pmmXi]
      have hd1 : 1 * l - (3 * l - 1) * 0 = l := by ring
      have hd2 : 2 * (m - 1) - (3 * m - 2) * 1 = -m := by ring
      have hd3 : 1 * (v - 1) - (2 * v - 1) * 1 = -v := by ring
      rw [hd1, hd2, hd3, abs_of_pos hl0, abs_neg, abs_of_pos hm, abs_neg, abs_of_pos hv]
      have hden1 : 1 + 0 * ((3 * l - 1) / (1 - l)) = 1 := by ring
      have hden2 : 2 + 1 * ((3 * l - 1) / (1 - l)) = (1 + l) / (1 - l) := by
        rw [one_mul, add_div' _ _ _ h1l.ne']; congr 1; ring
      have hden3 : 1 + 1 * ((3 * l - 1) / (1 - l)) = 2 * l / (1 - l) := by
        rw [one_mul, add_div' _ _ _ h1l.ne']; congr 1; ring
      rw [hden1, hden2, hden3, one_pow, div_one, div_pow, div_div_eq_mul_div,
        div_pow, div_div_eq_mul_div]
      have hl1_ne : 1 + l ≠ 0 := by linarith
      have hl2_ne : (2 * l) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
      have h1l2_ne : 1 - l ^ 2 ≠ 0 := by nlinarith
      have hm_eq : m = l * (1 + l) / (1 - l) := by
        refine (eq_div_iff h1l.ne').mpr ?_
        linarith
      have hv_eq : v = 4 * l ^ 2 / (1 - l ^ 2) := by
        refine (eq_div_iff h1l2_ne).mpr ?_
        linarith
      rw [hm_eq, hv_eq]
      field_simp [h1l.ne', hl1_ne, hl2_ne, h1l2_ne]
      ring
    · intro x hx
      rcases hx with ⟨hx0, hx1⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [pmmThreeM1, mobiusMatrix_zero_zero, mobiusMatrix_zero_one]; nlinarith
      · simp only [pmmThreeM2, mobiusMatrix_zero_zero, mobiusMatrix_zero_one]; nlinarith
      · simp only [pmmThreeM3, mobiusMatrix_zero_zero, mobiusMatrix_zero_one]; nlinarith
      · simp only [pmmXi]
        rw [div_mul_eq_mul_div, add_div' _ _ _ h1l.ne']
        apply div_ne_zero _ h1l.ne'
        have : 1 * (1 - l) + (3 * l - 1) * x = (1 - l) * (1 - x) + 2 * l * x := by ring
        rw [this]
        nlinarith

/-- **Theorem 2, Part 2** (`arXiv:2311.14978`, Section 2, lines 214-216):
At `l = 1` (the `ξ ≠ η` / `ξ = ∞` regime), the dual condition `V_m*(∞) = V_v*(∞)` (`m - 1 = v - 1`)
forces `v = m`, `S` coincides on `(0, 1)` with the 1-step extension of `(V_α, V_v)`, and
`pmmOneStepSeries v` is an invariant density of `S` on `(0, 1)`. -/
theorem casePMM_theorem2_oneStep {m v : ℝ}
    (hv : 0 < v)
    (hinf : m - 1 = v - 1) :
    v = m ∧
    dualEval (pmmThreeM2 m) (m - 1) =
      dualEval (pmmThreeM3 v) (dualEval (pmmThreeM3 v) (m - 1)) ∧
    IsInvariantDensityThreeM (pmmThreeM1 1) (pmmThreeM2 m) (pmmThreeM3 v)
      (pmmOneStepSeries v) (Set.Ioo 0 1) := by
  have hvm : v = m := by linarith
  refine ⟨hvm, ?_, ?_⟩
  · subst hvm
    have h1 : 1 + (v - 1) ≠ 0 := by linarith
    have h2 : 2 + (v - 1) ≠ 0 := by linarith
    rw [(casePMM_dualBranches 1 v v (v - 1)).2.2.2 hv.ne' h1 h2]
    simp only [pmmThreeM2, dualEval_matrix, one_mul]
    congr 1; ring
  · subst hvm
    have hinv := casePMM_oneStep_series_invariant hv
    intro x hx
    rcases hx with ⟨hx0, hx1⟩
    have hstep := hinv x ⟨hx0, hx1⟩
    have hd1 : 1 + x ≠ 0 := by linarith
    have hd3 : 1 + (2 * v - 1) * x ≠ 0 := by nlinarith
    have hb1 : mobiusEval (pmmThreeM1 1) x =
        (mobiusEval pmmTwoBranchM1 ∘ mobiusEval pmmTwoBranchM1) x := by
      dsimp only [Function.comp_apply]
      simp only [pmmThreeM1, pmmTwoBranchM1, mobiusEval_matrix, zero_add, one_mul]
      have hadd : 1 + x / (1 + x) = (1 + 2 * x) / (1 + x) := by
        rw [add_div' _ _ _ hd1]; congr 1; ring
      rw [hadd, div_div_div_cancel_right₀ hd1]
      congr 1; ring
    have hb2 : mobiusEval (pmmThreeM2 v) x =
        (mobiusEval pmmTwoBranchM1 ∘ mobiusEval (pmmTwoBranchM2 v)) x := by
      dsimp only [Function.comp_apply]
      simp only [pmmThreeM2, pmmTwoBranchM1, pmmTwoBranchM2, mobiusEval_matrix, zero_add, one_mul]
      have hadd : 1 + (1 + (v - 1) * x) / (1 + (2 * v - 1) * x) =
          (2 + (3 * v - 2) * x) / (1 + (2 * v - 1) * x) := by
        rw [add_div' _ _ _ hd3]; congr 1; ring
      rw [hadd, div_div_div_cancel_right₀ hd3]
    have hb3 : mobiusEval (pmmThreeM3 v) x = mobiusEval (pmmTwoBranchM2 v) x := rfl
    have hw1 : mobiusJacobian (pmmThreeM1 1) x =
        mobiusJacobian pmmTwoBranchM1 (mobiusEval pmmTwoBranchM1 x) *
          mobiusJacobian pmmTwoBranchM1 x := by
      have hmul : pmmThreeM1 1 = pmmTwoBranchM1 * pmmTwoBranchM1 := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [pmmThreeM1, pmmTwoBranchM1, Matrix.mul_apply, Fin.sum_univ_two]
        norm_num
      rw [hmul]
      exact mobiusJacobian_mul pmmTwoBranchM1 pmmTwoBranchM1 (by simpa [pmmTwoBranchM1] using hd1)
    have hw2 : mobiusJacobian (pmmThreeM2 v) x =
        mobiusJacobian pmmTwoBranchM1 (mobiusEval (pmmTwoBranchM2 v) x) *
          mobiusJacobian (pmmTwoBranchM2 v) x := by
      have hmul : pmmThreeM2 v = pmmTwoBranchM1 * pmmTwoBranchM2 v := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [pmmThreeM2, pmmTwoBranchM1, pmmTwoBranchM2,
            Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      rw [hmul]
      exact mobiusJacobian_mul pmmTwoBranchM1 (pmmTwoBranchM2 v)
        (by simpa [pmmTwoBranchM2] using hd3)
    have hw3 : mobiusJacobian (pmmThreeM3 v) x = mobiusJacobian (pmmTwoBranchM2 v) x := rfl
    rw [hb1, hb2, hb3, hw1, hw2, hw3]
    linarith

end Papers.arxiv_2311_14978
