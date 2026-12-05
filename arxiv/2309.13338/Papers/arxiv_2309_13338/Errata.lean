module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, Benjamin Ward, "Liminf
   approximation sets for abstract rationals", arXiv:2309.13338,
   https://arxiv.org/abs/2309.13338, DOI: https://doi.org/10.1007/s00209-025-03841-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Topology.Instances.CantorSet
public import Papers.arxiv_2309_13338.ComplexApprox
public import Papers.arxiv_2309_13338.RealApprox

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Compiling Counterexamples for Source Discrepancies in `arxiv-2309.13338`

Formal counterexamples demonstrating each statement discrepancy identified in
`liminf_approximation.tex`, paired with repaired statements in the
companion modules of `Papers.arxiv_2309_13338`.

## Main declarations

- **Erratum 1 (`liminf` vs `limsup` in `α_S`)**:
  `Papers.arxiv_2309_13338.erratum_liminf_vs_limsup_counterexample` — explicit strictly
  increasing sequence `S j = 2 ^ (8 ^ (j / 2) * (if j % 2 = 0 then 1 else 2))` with `β q = q` on
  `[0, 1]` where `2 ≤ growthRatio (β ∘ S) j`,
  `Filter.liminf (cumLogRatio (β ∘ S)) Filter.atTop = 3 / 7 < 5 / 7 = Filter.limsup ...`, and
  `dimH` of both `liminfApproxSet` and `eventuallyLiminfApproxSet` is strictly less than the
  source's `liminf`-based formula.
- **Erratum 2 (empty `liminfApproxSet` under abstract rationals with `h_S > τ > 1`)**:
  `Papers.arxiv_2309_13338.erratum_empty_liminfApproxSet_abstract_rationals` — explicit abstract
  rational system on compact 1-Ahlfors-regular `[0, 1]` with constant `growthRatio = 2`,
  `cumLogRatio → 1`, `1 < τ < 2`, positive claimed dimension `liminfDimFormula δ τ 1 > 0`, yet
  `liminfApproxSet = ∅` (so `dimH = 0`).
- **Erratum 3 (`\label{vol_arg}` missing scale horizon `r_0`)**:
  `Papers.arxiv_2309_13338.erratum_volArg_missing_scale_horizon` — explicit maximal
  `(1 / 2)`-separated set `{0, 1 / 2, 1}` on `[0, 1]` with open-ball Ahlfors `(1, 2)`-regular
  restricted Lebesgue measure up to `r₀ = 1`, where at `r = 100 > 1 / 2` the claimed lower bound
  in `\label{vol_arg}` fails (`3 < 25`).
- **Erratum 4 (`\label{real_corollary2}` writing `W_n^S(τ)` instead of `\widehat{W}_n^S(τ)`)**:
  `Papers.arxiv_2309_13338.erratum_realCorollary2_nonEventual_empty` — explicit shifted rational
  system (`θ = 1 / 2`, `τ = 3`, `S 0 = 2`, `S (j + 1) = 3 ^ (5 ^ j)`) with `growthRatio → 5`,
  `cumLogRatio → 1 / 4`, positive claimed dimension `1 / 16`, yet both `liminfApproxSet = ∅` and
  `realLiminfApproxSet = ∅` (also formalizing Remark 1.7).
- **Erratum 5 (`p`-adic weighted exponent guard `h_S > τ_i + 1 > 0` vs `h_S > τ_i > 1`)**:
  `Papers.arxiv_2309_13338.erratum_padic_exponent_condition_counterexample` — on `ℤ_[2]` with
  `k_j = 3 ^ j` (`h_S = 3`, `α_S = 1 / 2`) and `τ = 1 / 2` (satisfying `3 > 1 / 2 + 1 > 0`), the
  claimed dimension formula evaluates to `5 / 2 > 1 ≥ dimH (Set.univ : Set ℤ_[2])`.
- **Erratum 6 (complex Diophantine approximation — norm, maximality, and exponent guard)**:
  - `Papers.arxiv_2309_13338.erratum_complex_squared_norm_not_maximal`
    (`β(a + bi) = a^2 + b^2` fails maximality at `q = 2` and `z = 1 / 4`),
  - `Papers.arxiv_2309_13338.erratum_complex_euclidean_not_weak_maximal` (even with Euclidean norm
    `β(q) = ‖q‖`, `P(10 + i)` fails even weak maximality at `z = (-1 / 2, -1 / 10)`),
  - `Papers.arxiv_2309_13338.erratum_complex_exponent_formula_negative` (`h_S > τ > 1` permits
    `τ = 3 / 2` at `h_S = 2, α_S = 1`, making `(2 / (τ + 1)) * (1 - α_S * τ) = -2 / 5 < 0`).
- **Erratum 7 (missing-digit `P(k)` fails strict maximality `< b⁻ᵏ`)**:
  `Papers.arxiv_2309_13338.erratum_missingDigits_not_strictly_maximal` — on the middle-third
  Cantor set `cantorSet`, `P(1) = {0, 2 / 3}` fails strict maximality at `x = 1`
  (`dist p 1 ≥ 1 / 3`).
- **Erratum 8 (missing completeness/compactness hypothesis)**:
  `Papers.arxiv_2309_13338.erratum_missing_completeness_counterexample` — a nonempty totally
  bounded open-ball Ahlfors `(1, 2)`-regular metric space `F ⊂ [0, 1]` with an abstract rational
  system and `0 ∈ liminfApproxSet`, `growthRatio = 2`, `cumLogRatio → 1`, `τ = 3 / 2`, positive
  formula value `1 / 3`, yet `dimH (eventuallyLiminfApproxSet ...) = 0`.

## Source correspondence

- `liminf_approximation.tex`: Section 1.1 (line 192), Section 1.3
  (`\label{main}`, Remark 1.7), Section 2.1, Section 2.2 (lines 438–447), Section 2.3 (lines
  503–519),
  Section 2.4 (lines 573–576), Section 3.1, Sections 3.2–3.3.

## Formalization Notes

This module provides compiling Lean 4 counterexamples for all eight statement discrepancies
documented in `README.md#formalization-notes`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2309_13338

/-! ### Zorn Maximal Separated Extension Helper -/

section ZornHelper

/-- Zorn extension of any `ρ`-separated subset of a pseudometric space to a maximal `ρ`-separated
subset, deduced from `Metric.exists_superset_maximal_isSeparatedBy`. -/
private lemma exists_isMaximalSeparatedSet_superset {X : Type*} [PseudoMetricSpace X]
    {ρ : ℝ} (hρ : 0 < ρ) {A : Set X} (hA : Metric.IsSeparatedBy ρ A) :
    ∃ P : Set X, A ⊆ P ∧ IsMaximalSeparatedSet ρ P := by
  obtain ⟨P, hAP, -, hP_sep, hcov⟩ :=
    Metric.exists_superset_maximal_isSeparatedBy (C := Set.univ) hρ (Set.subset_univ A) hA
  refine ⟨P, hAP, hP_sep, fun x ↦ ?_⟩
  obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ x))
  exact ⟨p, hp, by rw [dist_comm]; exact Metric.mem_ball.mp hxp⟩

end ZornHelper

/-! ### Erratum 1: `liminf` vs `limsup` in `α_S` -/

section Erratum1

/-- Alternating-ratio exponent sequence `a_j = 8 ^ (j / 2) * (if j % 2 = 0 then 1 else 2)`. -/
def erratum1Exp (j : ℕ) : ℕ :=
  8 ^ (j / 2) * if j % 2 = 0 then 1 else 2

/-- Strictly increasing denominator sequence `S j = 2 ^ (erratum1Exp j)` whose consecutive growth
ratios alternate between `2` and `4`. -/
def erratum1Seq (j : ℕ) : ℕ :=
  2 ^ erratum1Exp j

theorem erratum1Exp_def (j : ℕ) :
    erratum1Exp j = 8 ^ (j / 2) * if j % 2 = 0 then 1 else 2 := rfl

theorem erratum1Seq_def (j : ℕ) :
    erratum1Seq j = 2 ^ erratum1Exp j := rfl

private lemma erratum1Exp_even (m : ℕ) : erratum1Exp (2 * m) = 8 ^ m := by
  simp [erratum1Exp_def]

private lemma erratum1Exp_odd (m : ℕ) : erratum1Exp (2 * m + 1) = 2 * 8 ^ m := by
  rw [erratum1Exp_def, show (2 * m + 1) / 2 = m by omega,
    ite_eq_right (by omega : (2 * m + 1) % 2 ≠ 0), mul_comm]

private lemma erratum1Exp_strictMono : StrictMono erratum1Exp := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul, erratum1Exp_even, erratum1Exp_odd]
    have hpos : 0 < 8 ^ m := by positivity
    omega
  · rw [erratum1Exp_odd, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, erratum1Exp_even, pow_succ]
    have hpos : 0 < 8 ^ m := by positivity
    omega

private lemma erratum1Seq_strictMono : StrictMono erratum1Seq :=
  fun _ _ h ↦ Nat.pow_lt_pow_right (by norm_num) (erratum1Exp_strictMono h)

private lemma log_erratum1Seq (j : ℕ) :
    Real.log ((erratum1Seq j : ℕ) : ℝ) = (erratum1Exp j : ℝ) * Real.log 2 := by
  rw [erratum1Seq_def, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]

private lemma sum_erratum1Exp_even (m : ℕ) :
    7 * (∑ i ∈ Finset.range (2 * m), erratum1Exp i) = 3 * (8 ^ m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      erratum1Exp_even, erratum1Exp_odd]
    have h1 : 1 ≤ 8 ^ m := Nat.one_le_pow m 8 (by norm_num)
    have h2 : 1 ≤ 8 ^ (m + 1) := Nat.one_le_pow (m + 1) 8 (by norm_num)
    rw [pow_succ]
    omega

private lemma sum_erratum1Exp_even_real (m : ℕ) :
    (∑ i ∈ Finset.range (2 * m), (erratum1Exp i : ℝ)) = 3 / 7 * ((8 : ℝ) ^ m - 1) := by
  have h1 : 1 ≤ 8 ^ m := Nat.one_le_pow m 8 (by norm_num)
  have hcast := congrArg (Nat.cast (R := ℝ)) (sum_erratum1Exp_even m)
  push_cast [Nat.cast_sub h1] at hcast
  linarith

private lemma cumLogRatio_erratum1_even (m : ℕ) :
    cumLogRatio (fun j ↦ (erratum1Seq j : ℝ)) (2 * m) = 3 / 7 * (1 - ((8 : ℝ)⁻¹) ^ m) := by
  rw [cumLogRatio_def]
  simp_rw [log_erratum1Seq]
  rw [← Finset.sum_mul, mul_div_mul_right _ _ (Real.log_pos one_lt_two).ne',
    erratum1Exp_even, sum_erratum1Exp_even_real, Nat.cast_pow, Nat.cast_ofNat, inv_pow]
  have h8 : (8 : ℝ) ^ m ≠ 0 := by positivity
  field_simp [h8]

private lemma cumLogRatio_erratum1_odd (m : ℕ) :
    cumLogRatio (fun j ↦ (erratum1Seq j : ℝ)) (2 * m + 1) = 5 / 7 - 3 / 14 * ((8 : ℝ)⁻¹) ^ m := by
  rw [cumLogRatio_def, Finset.sum_range_succ]
  simp_rw [log_erratum1Seq]
  rw [← Finset.sum_mul, ← add_mul, mul_div_mul_right _ _ (Real.log_pos one_lt_two).ne',
    erratum1Exp_even, erratum1Exp_odd, sum_erratum1Exp_even_real]
  push_cast
  rw [inv_pow]
  have h8 : (8 : ℝ) ^ m ≠ 0 := by positivity
  field_simp [h8]
  ring

private lemma growthRatio_erratum1 (j : ℕ) :
    2 ≤ growthRatio (fun k ↦ (erratum1Seq k : ℝ)) j := by
  rw [growthRatio_def, log_erratum1Seq, log_erratum1Seq,
    mul_div_mul_right _ _ (Real.log_pos one_lt_two).ne']
  rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul, erratum1Exp_even, erratum1Exp_odd]
    push_cast
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (8 : ℝ) ^ m)]
  · rw [erratum1Exp_odd, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, erratum1Exp_even, pow_succ]
    push_cast
    have h8 : (0 : ℝ) < (8 : ℝ) ^ m := by positivity
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (8 : ℝ) ^ m)]; linarith

private lemma cumLogRatio_erratum1_bounds (j : ℕ) :
    0 ≤ cumLogRatio (fun k ↦ (erratum1Seq k : ℝ)) j ∧
      cumLogRatio (fun k ↦ (erratum1Seq k : ℝ)) j ≤ 1 := by
  rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul, cumLogRatio_erratum1_even]
    have hnn : (0 : ℝ) ≤ ((8 : ℝ)⁻¹) ^ m := by positivity
    have hle : ((8 : ℝ)⁻¹) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    constructor <;> linarith
  · rw [cumLogRatio_erratum1_odd]
    have hnn : (0 : ℝ) ≤ ((8 : ℝ)⁻¹) ^ m := by positivity
    have hle : ((8 : ℝ)⁻¹) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    constructor <;> linarith

private lemma tendsto_cumLogRatio_erratum1_parity :
    Tendsto (fun m : ℕ ↦ cumLogRatio (fun j ↦ (erratum1Seq j : ℝ)) (2 * m)) atTop (𝓝 (3 / 7)) ∧
      Tendsto (fun m : ℕ ↦ cumLogRatio (fun j ↦ (erratum1Seq j : ℝ)) (2 * m + 1))
        atTop (𝓝 (5 / 7)) := by
  have hinv_zero : Tendsto (fun m : ℕ ↦ ((8 : ℝ)⁻¹) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · have h1 : Tendsto (fun m : ℕ ↦ (3 / 7 : ℝ) * ((1 : ℝ) - ((8 : ℝ)⁻¹) ^ m)) atTop
        (𝓝 ((3 / 7 : ℝ) * (1 - 0))) :=
      (tendsto_const_nhds.sub hinv_zero).const_mul (3 / 7 : ℝ)
    rw [sub_zero, mul_one] at h1
    exact h1.congr fun m ↦ (cumLogRatio_erratum1_even m).symm
  · have h1 : Tendsto (fun m : ℕ ↦ (5 / 7 : ℝ) - (3 / 14 : ℝ) * ((8 : ℝ)⁻¹) ^ m) atTop
        (𝓝 ((5 / 7 : ℝ) - (3 / 14 : ℝ) * 0)) :=
      tendsto_const_nhds.sub (hinv_zero.const_mul (3 / 14 : ℝ))
    rw [mul_zero, sub_zero] at h1
    exact h1.congr fun m ↦ (cumLogRatio_erratum1_odd m).symm

private lemma liminf_cumLogRatio_erratum1 :
    Filter.liminf (cumLogRatio (fun j ↦ (erratum1Seq j : ℝ))) atTop = 3 / 7 := by
  set u : ℕ → ℝ := cumLogRatio (fun j ↦ (erratum1Seq j : ℝ))
  obtain ⟨heven, hodd⟩ := tendsto_cumLogRatio_erratum1_parity
  have hbdd_below : Filter.IsBoundedUnder (· ≥ ·) atTop u :=
    ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun j ↦
      (cumLogRatio_erratum1_bounds j).1)⟩
  have hcob_below : Filter.IsCoboundedUnder (· ≥ ·) atTop u :=
    Filter.isCoboundedUnder_ge_of_eventually_le atTop (Filter.Eventually.of_forall fun j ↦
      (cumLogRatio_erratum1_bounds j).2)
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hfreq : ∃ᶠ j in atTop, u j ≤ 3 / 7 + ε := by
      rw [Filter.frequently_atTop]
      intro N
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
        ((tendsto_order.mp heven).2 (3 / 7 + ε) (by linarith))
      exact ⟨2 * max N M, by omega, (hM (max N M) (le_max_right N M)).le⟩
    exact Filter.liminf_le_of_frequently_le hfreq hbdd_below
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    suffices 3 / 7 - ε ≤ Filter.liminf u atTop by linarith
    refine Filter.le_liminf_of_le hcob_below ?_
    obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp
      ((tendsto_order.mp heven).1 (3 / 7 - ε) (by linarith))
    obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.mp
      ((tendsto_order.mp hodd).1 (3 / 7 - ε) (by linarith))
    refine Filter.eventually_atTop.mpr ⟨2 * max M₁ M₂ + 1, fun j hj ↦ ?_⟩
    rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [← two_mul]; exact (hM₁ m (by omega)).le
    · exact (hM₂ m (by omega)).le

private lemma limsup_cumLogRatio_erratum1 :
    Filter.limsup (cumLogRatio (fun j ↦ (erratum1Seq j : ℝ))) atTop = 5 / 7 := by
  set u : ℕ → ℝ := cumLogRatio (fun j ↦ (erratum1Seq j : ℝ))
  obtain ⟨heven, hodd⟩ := tendsto_cumLogRatio_erratum1_parity
  have hbdd_above : Filter.IsBoundedUnder (· ≤ ·) atTop u :=
    ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun j ↦
      (cumLogRatio_erratum1_bounds j).2)⟩
  have hcob_above : Filter.IsCoboundedUnder (· ≤ ·) atTop u :=
    Filter.isCoboundedUnder_le_of_eventually_le atTop (Filter.Eventually.of_forall fun j ↦
      (cumLogRatio_erratum1_bounds j).1)
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    refine Filter.limsup_le_of_le hcob_above ?_
    obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp
      ((tendsto_order.mp heven).2 (5 / 7 + ε) (by linarith))
    obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.mp
      ((tendsto_order.mp hodd).2 (5 / 7 + ε) (by linarith))
    refine Filter.eventually_atTop.mpr ⟨2 * max M₁ M₂ + 1, fun j hj ↦ ?_⟩
    rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [← two_mul]; exact (hM₁ m (by omega)).le
    · exact (hM₂ m (by omega)).le
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    suffices 5 / 7 - ε ≤ Filter.limsup u atTop by linarith
    have hfreq : ∃ᶠ j in atTop, 5 / 7 - ε ≤ u j := by
      rw [Filter.frequently_atTop]
      intro N
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
        ((tendsto_order.mp hodd).1 (5 / 7 - ε) (by linarith))
      exact ⟨2 * max N M + 1, by omega, (hM (max N M) (le_max_right N M)).le⟩
    exact Filter.le_limsup_of_frequently_le hfreq hbdd_above

/-- **Counterexample to Erratum 1**: on `Unit → Set.Icc (0 : ℝ) 1` with rational grids
`unitIntervalRatGrid q` (`β(q) = q`), `S j = 2 ^ (8 ^ (j / 2) * (if j % 2 = 0 then 1 else 2))`,
and `τ = fun _ ↦ 3 / 2`, we have `IsAbstractRationalSystem β (P ())`, `StrictMono (β ∘ S)`,
`2 ≤ growthRatio (β ∘ S) j`, `Filter.liminf (cumLogRatio (β ∘ S)) atTop = 3 / 7 < 5 / 7 =
Filter.limsup (cumLogRatio (β ∘ S)) atTop`, and the Hausdorff dimensions of both `liminfApproxSet`
and `eventuallyLiminfApproxSet` are at most `ENNReal.ofReal (3 / 7)`, strictly below the
`liminf`-based dimension formula value `ENNReal.ofReal (11 / 21)`. -/
theorem erratum_liminf_vs_limsup_counterexample :
    let β : ℕ+ → ℝ := fun q ↦ ((q : ℕ) : ℝ)
    let P : Unit → ℕ+ → Set (Set.Icc (0 : ℝ) 1) := fun _ q ↦ unitIntervalRatGrid q
    let S : ℕ → ℕ+ := fun j ↦ ⟨erratum1Seq j, Nat.pow_pos (by norm_num)⟩
    let δ : Unit → ℝ := fun _ ↦ 1
    let τ : Unit → ℝ := fun _ ↦ 3 / 2
    IsAbstractRationalSystem β (P ()) ∧
    StrictMono (β ∘ S) ∧
    (∀ j, 2 ≤ growthRatio (β ∘ S) j) ∧
    Filter.liminf (cumLogRatio (β ∘ S)) atTop = 3 / 7 ∧
    Filter.limsup (cumLogRatio (β ∘ S)) atTop = 5 / 7 ∧
    dimH (liminfApproxSet β P S τ) ≤ dimH (eventuallyLiminfApproxSet β P S τ) ∧
    dimH (eventuallyLiminfApproxSet β P S τ) ≤ ENNReal.ofReal (3 / 7) ∧
    ENNReal.ofReal (3 / 7) <
      ENNReal.ofReal (liminfDimFormula δ τ (Filter.liminf (cumLogRatio (β ∘ S)) atTop)) := by
  intro β P S δ τ
  have hβS : β ∘ S = fun j ↦ (erratum1Seq j : ℝ) := rfl
  have hsys : IsAbstractRationalSystem β (P ()) :=
    ⟨fun q ↦ Nat.cast_pos.mpr q.pos, fun q ↦ isMaximalSeparatedSet_unitIntervalRatGrid q.pos⟩
  have hmono : StrictMono (β ∘ S) := by
    rw [hβS]
    exact fun i j hij ↦ Nat.cast_lt.mpr (erratum1Seq_strictMono hij)
  have hgrow : ∀ j, 2 ≤ growthRatio (β ∘ S) j := fun j ↦ by
    rw [hβS]; exact growthRatio_erratum1 j
  have hliminf : Filter.liminf (cumLogRatio (β ∘ S)) atTop = 3 / 7 := by
    rw [hβS]; exact liminf_cumLogRatio_erratum1
  have hlimsup : Filter.limsup (cumLogRatio (β ∘ S)) atTop = 5 / 7 := by
    rw [hβS]; exact limsup_cumLogRatio_erratum1
  have hβ_one : ∀ᶠ j in atTop, 1 < β (S j) := Filter.Eventually.of_forall fun j ↦ by
    change (1 : ℝ) < (erratum1Seq j : ℝ)
    have hge : 1 ≤ erratum1Exp j := by
      rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [← two_mul, erratum1Exp_even]; exact Nat.one_le_pow m 8 (by norm_num)
      · rw [erratum1Exp_odd]; have := Nat.one_le_pow m 8 (by norm_num); omega
    have h2 : 2 ≤ erratum1Seq j := by
      rw [erratum1Seq_def]
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ erratum1Exp j := Nat.pow_le_pow_right (by norm_num) hge
    have h2' : (2 : ℝ) ≤ (erratum1Seq j : ℝ) := by exact_mod_cast h2
    linarith
  have hdim_le : dimH (eventuallyLiminfApproxSet β P S τ) ≤ ENNReal.ofReal (3 / 7) := by
    have hup := dimH_eventuallyLiminfApproxSet_le
      (F := fun _ : Unit ↦ Set.Icc (0 : ℝ) 1)
      (fun _ ↦ totallyBounded_univ_Icc)
      (μ := fun _ ↦ (volume : Measure unitInterval)) (δ := δ) (C := fun _ ↦ 2) (r₀ := fun _ ↦ 1)
      (fun _ ↦ isOpenBallAhlforsRegularWith_unitInterval)
      (β := β) (P := P) (S := S) (τ := τ) (h := 2)
      (fun j ↦ hsys.beta_pos (S j)) hβ_one
      (Filter.Eventually.of_forall fun j _ ↦ hsys.isSeparatedBy (S j))
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
      (fun h' hh' _ ↦ Filter.Eventually.of_forall fun j ↦ hh'.le.trans (hgrow j))
    have hform : liminfDimFormula δ τ (Filter.limsup (cumLogRatio (β ∘ S)) atTop) = 3 / 7 := by
      rw [hlimsup, liminfDimFormula_unique]; norm_num [δ, τ]
    rwa [hform] at hup
  have hlt : ENNReal.ofReal (3 / 7) <
      ENNReal.ofReal (liminfDimFormula δ τ (Filter.liminf (cumLogRatio (β ∘ S)) atTop)) := by
    rw [hliminf, liminfDimFormula_unique]
    refine (ENNReal.ofReal_lt_ofReal_iff ?_).mpr ?_ <;> norm_num [δ, τ]
  exact ⟨hsys, hmono, hgrow, hliminf, hlimsup,
    dimH_mono (liminfApproxSet_subset_eventuallyLiminfApproxSet β P S τ), hdim_le, hlt⟩

end Erratum1

/-! ### Erratum 2: Empty `liminfApproxSet` for Abstract Rationals -/

section Erratum2

private def erratum2P0 : Set (Set.Icc (0 : ℝ) 1) :=
  {x | ∃ k : Fin 4, (x : ℝ) = (2 * (k : ℝ) + 1) / 8}

private noncomputable def erratum2P1Pt : Fin 13 → ℝ
  | 0 => 0
  | 1 => 1 / 8 - 127 / 2048
  | 2 => 1 / 8 + 127 / 2048
  | 3 => 1 / 4
  | 4 => 3 / 8 - 127 / 2048
  | 5 => 3 / 8 + 127 / 2048
  | 6 => 1 / 2
  | 7 => 5 / 8 - 127 / 2048
  | 8 => 5 / 8 + 127 / 2048
  | 9 => 3 / 4
  | 10 => 7 / 8 - 127 / 2048
  | 11 => 7 / 8 + 127 / 2048
  | 12 => 1

private def erratum2P1 : Set (Set.Icc (0 : ℝ) 1) :=
  {x | ∃ i : Fin 13, (x : ℝ) = erratum2P1Pt i}

private noncomputable def erratum2FlankPt (k : Fin 4) (s : Fin 4) : ℝ :=
  let p0 : ℝ := (2 * (k : ℝ) + 1) / 8
  match s with
  | 0 => p0 - 130 / 2048
  | 1 => p0 - 117 / 2048
  | 2 => p0 + 117 / 2048
  | 3 => p0 + 130 / 2048

private def erratum2Flanks : Set (Set.Icc (0 : ℝ) 1) :=
  {x | ∃ (k : Fin 4) (s : Fin 4), (x : ℝ) = erratum2FlankPt k s}

private lemma isMaximalSeparatedSet_erratum2P0 :
    IsMaximalSeparatedSet ((4 : ℝ)⁻¹) erratum2P0 := by
  refine ⟨?_, ?_⟩
  · rintro x ⟨k₁, hk₁⟩ y ⟨k₂, hk₂⟩ hne
    have hk_ne : k₁ ≠ k₂ := fun h ↦ hne (Subtype.ext (by rw [hk₁, hk₂, h]))
    rw [Subtype.dist_eq, Real.dist_eq, hk₁, hk₂]
    fin_cases k₁ <;> fin_cases k₂ <;> first | exact (hk_ne rfl).elim | norm_num
  · intro x
    have hx0 : (0 : ℝ) ≤ x.1 := x.2.1
    have hx1 : (x : ℝ) ≤ 1 := x.2.2
    by_cases h1 : (x : ℝ) < 1 / 4
    · refine ⟨⟨1 / 8, by norm_num, by norm_num⟩, ⟨0, by norm_num⟩, ?_⟩
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt]; constructor <;> linarith
    · by_cases h2 : (x : ℝ) < 1 / 2
      · refine ⟨⟨3 / 8, by norm_num, by norm_num⟩, ⟨1, by norm_num⟩, ?_⟩
        rw [Subtype.dist_eq, Real.dist_eq, abs_lt]; constructor <;> linarith
      · by_cases h3 : (x : ℝ) < 3 / 4
        · refine ⟨⟨5 / 8, by norm_num, by norm_num⟩, ⟨2, by norm_num⟩, ?_⟩
          rw [Subtype.dist_eq, Real.dist_eq, abs_lt]; constructor <;> linarith
        · refine ⟨⟨7 / 8, by norm_num, by norm_num⟩, ⟨3, by norm_num⟩, ?_⟩
          rw [Subtype.dist_eq, Real.dist_eq, abs_lt]; constructor <;> linarith

private lemma erratum2P1Pt_mem_Icc (i : Fin 13) : erratum2P1Pt i ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases i <;> simp only [erratum2P1Pt, Set.mem_Icc] <;> norm_num

private lemma erratum2P1Pt_step (i : Fin 12) :
    (16 : ℝ)⁻¹ ≤ erratum2P1Pt i.succ - erratum2P1Pt i.castSucc ∧
      erratum2P1Pt i.succ - erratum2P1Pt i.castSucc < 2 * (16 : ℝ)⁻¹ := by
  fin_cases i <;> simp only [erratum2P1Pt] <;> norm_num

private lemma erratum2P1Pt_strictMono : StrictMono erratum2P1Pt :=
  Fin.strictMono_iff_lt_succ.mpr fun i ↦ by linarith [(erratum2P1Pt_step i).1]

private lemma isMaximalSeparatedSet_erratum2P1 :
    IsMaximalSeparatedSet ((16 : ℝ)⁻¹) erratum2P1 := by
  refine ⟨?_, ?_⟩
  · rintro x ⟨i, hi⟩ y ⟨j, hj⟩ hne
    have hij_ne : i ≠ j := fun h ↦ hne (Subtype.ext (by rw [hi, hj, h]))
    rw [Subtype.dist_eq, Real.dist_eq, hi, hj]
    rcases lt_or_gt_of_ne hij_ne with hlt | hgt
    · let i' : Fin 12 := ⟨i.1, by omega⟩
      have hle : erratum2P1Pt i'.succ ≤ erratum2P1Pt j :=
        erratum2P1Pt_strictMono.monotone (show i'.succ ≤ j by change i.1 + 1 ≤ j.1; omega)
      have hstep := (erratum2P1Pt_step i').1
      rw [show i'.castSucc = i from Fin.ext rfl] at hstep
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    · let j' : Fin 12 := ⟨j.1, by omega⟩
      have hle : erratum2P1Pt j'.succ ≤ erratum2P1Pt i :=
        erratum2P1Pt_strictMono.monotone (show j'.succ ≤ i by change j.1 + 1 ≤ i.1; omega)
      have hstep := (erratum2P1Pt_step j').1
      rw [show j'.castSucc = j from Fin.ext rfl] at hstep
      rw [abs_of_nonneg (by linarith)]; linarith
  · intro x
    have hex : ∃ i : Fin 12,
        erratum2P1Pt i.castSucc ≤ (x : ℝ) ∧ (x : ℝ) ≤ erratum2P1Pt i.succ := by
      have hx0 : erratum2P1Pt 0 ≤ (x : ℝ) := by simpa [erratum2P1Pt] using x.2.1
      have hx1 : (x : ℝ) ≤ erratum2P1Pt 12 := by simpa [erratum2P1Pt] using x.2.2
      by_contra hnot
      push Not at hnot
      have hind : ∀ n : ℕ, (hn : n ≤ 12) → erratum2P1Pt ⟨n, by omega⟩ ≤ (x : ℝ) := by
        intro n hn
        induction n with
        | zero => exact hx0
        | succ n ih => exact (hnot ⟨n, by omega⟩ (ih (by omega))).le
      exact not_lt.mpr hx1 (hnot ⟨11, by omega⟩ (hind 11 (by omega)))
    obtain ⟨i, hlo, hhi⟩ := hex
    have hgap := (erratum2P1Pt_step i).2
    by_cases hmid : (x : ℝ) - erratum2P1Pt i.castSucc < (16 : ℝ)⁻¹
    · refine ⟨⟨erratum2P1Pt i.castSucc, erratum2P1Pt_mem_Icc _⟩, ⟨i.castSucc, rfl⟩, ?_⟩
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]; exact hmid
    · refine ⟨⟨erratum2P1Pt i.succ, erratum2P1Pt_mem_Icc _⟩, ⟨i.succ, rfl⟩, ?_⟩
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith)]; linarith

private lemma erratum2FlankPt_mem_Icc (k : Fin 4) (s : Fin 4) :
    erratum2FlankPt k s ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases k <;> fin_cases s <;> simp only [erratum2FlankPt, Set.mem_Icc] <;> norm_num

private lemma isSeparatedBy_erratum2Flanks :
    Metric.IsSeparatedBy ((256 : ℝ)⁻¹) erratum2Flanks := by
  rintro x ⟨k₁, s₁, hx⟩ y ⟨k₂, s₂, hy⟩ hne
  rw [Subtype.dist_eq, Real.dist_eq, hx, hy]
  by_cases hk : k₁ = k₂
  · subst hk
    have hs : s₁ ≠ s₂ := fun h ↦ hne (Subtype.ext (by rw [hx, hy, h]))
    fin_cases s₁ <;> fin_cases s₂ <;> first
      | exact (hs rfl).elim
      | (simp only [erratum2FlankPt]; ring_nf; norm_num)
  · have hk_sep : (1 / 4 : ℝ) ≤ |(2 * (k₁ : ℝ) + 1) / 8 - (2 * (k₂ : ℝ) + 1) / 8| := by
      fin_cases k₁ <;> fin_cases k₂ <;> first | exact (hk rfl).elim | norm_num
    have h1 : |erratum2FlankPt k₁ s₁ - (2 * (k₁ : ℝ) + 1) / 8| ≤ 130 / 2048 := by
      fin_cases s₁ <;> simp only [erratum2FlankPt] <;> ring_nf <;> norm_num
    have h2 : |erratum2FlankPt k₂ s₂ - (2 * (k₂ : ℝ) + 1) / 8| ≤ 130 / 2048 := by
      fin_cases s₂ <;> simp only [erratum2FlankPt] <;> ring_nf <;> norm_num
    have htri : |(2 * (k₁ : ℝ) + 1) / 8 - (2 * (k₂ : ℝ) + 1) / 8| ≤
        |erratum2FlankPt k₁ s₁ - erratum2FlankPt k₂ s₂| +
          |erratum2FlankPt k₁ s₁ - (2 * (k₁ : ℝ) + 1) / 8| +
          |erratum2FlankPt k₂ s₂ - (2 * (k₂ : ℝ) + 1) / 8| := by
      have h := abs_add_three ((2 * (k₁ : ℝ) + 1) / 8 - erratum2FlankPt k₁ s₁)
        (erratum2FlankPt k₁ s₁ - erratum2FlankPt k₂ s₂)
        (erratum2FlankPt k₂ s₂ - (2 * (k₂ : ℝ) + 1) / 8)
      rw [show ((2 * (k₁ : ℝ) + 1) / 8 - erratum2FlankPt k₁ s₁) +
          (erratum2FlankPt k₁ s₁ - erratum2FlankPt k₂ s₂) +
          (erratum2FlankPt k₂ s₂ - (2 * (k₂ : ℝ) + 1) / 8) =
          (2 * (k₁ : ℝ) + 1) / 8 - (2 * (k₂ : ℝ) + 1) / 8 by ring,
        abs_sub_comm ((2 * (k₁ : ℝ) + 1) / 8) (erratum2FlankPt k₁ s₁)] at h
      linarith
    linarith

private lemma erratum2_overlap_in_window {x : ℝ} {k : Fin 4} {i : Fin 13}
    (h0 : |x - (2 * (k : ℝ) + 1) / 8| < 129 / 2048)
    (h1 : |x - erratum2P1Pt i| < (129 / 2048 : ℝ) ^ 2) :
    ((2 * (k : ℝ) + 1) / 8 - 129 / 2048 < x ∧ x < (2 * (k : ℝ) + 1) / 8 - 118 / 2048) ∨
      ((2 * (k : ℝ) + 1) / 8 + 118 / 2048 < x ∧ x < (2 * (k : ℝ) + 1) / 8 + 129 / 2048) := by
  have h1' : |x - erratum2P1Pt i| < 9 / 2048 := h1.trans (by norm_num)
  rw [abs_lt] at h0 h1'
  fin_cases k <;> fin_cases i <;> simp only [erratum2P1Pt] at h1' <;>
    (try (left; constructor <;> norm_num at h0 h1' ⊢ <;> linarith)) <;>
    (right; constructor <;> norm_num at h0 h1' ⊢ <;> linarith)

/-- **Counterexample to Erratum 2**: there exists an abstract rational system on the compact
open-ball Ahlfors `(1, 2)`-regular space `Unit → Set.Icc (0 : ℝ) 1` with `β(j) = 4 ^ (2 ^ j)`
(`growthRatio = 2` identically, `cumLogRatio → 1`) and `τ ∈ (1, 2)` such that
`0 < liminfDimFormula δ τ 1`, yet `liminfApproxSet = ∅` (so `dimH = 0`). -/
theorem erratum_empty_liminfApproxSet_abstract_rationals :
    ∃ (β : ℕ → ℝ) (P : Unit → ℕ → Set (Set.Icc (0 : ℝ) 1)) (τ : Unit → ℝ),
      IsAbstractRationalSystem β (P ()) ∧
      StrictMono β ∧
      (∀ j, growthRatio β j = 2) ∧
      Tendsto (cumLogRatio β) atTop (𝓝 1) ∧
      (1 < τ () ∧ τ () < 2) ∧
      0 < liminfDimFormula (fun _ : Unit ↦ (1 : ℝ)) τ 1 ∧
      liminfApproxSet β P id τ = ∅ ∧
      dimH (liminfApproxSet β P id τ) <
        ENNReal.ofReal (liminfDimFormula (fun _ : Unit ↦ (1 : ℝ)) τ 1) := by
  obtain ⟨P2, hFlanks_sub, hP2_max⟩ :=
    exists_isMaximalSeparatedSet_superset (by norm_num : (0 : ℝ) < (256 : ℝ)⁻¹)
      isSeparatedBy_erratum2Flanks
  let β : ℕ → ℝ := fun j ↦ (4 : ℝ) ^ (2 ^ j)
  let P0 : ℕ → Set (Set.Icc (0 : ℝ) 1) := fun j ↦
    match j with
    | 0 => erratum2P0
    | 1 => erratum2P1
    | 2 => P2
    | j + 3 => unitIntervalRatGrid (4 ^ (2 ^ (j + 3)))
  let P : Unit → ℕ → Set (Set.Icc (0 : ℝ) 1) := fun _ ↦ P0
  let r0 : ℝ := 129 / 2048
  let t : ℝ := -Real.log r0 / Real.log 4
  let τ : Unit → ℝ := fun _ ↦ t
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hr0_pos : 0 < r0 := by norm_num [r0]
  have ht_gt : 1 < t := by
    dsimp only [t]
    rw [lt_div_iff₀ hlog4_pos, one_mul, lt_neg]
    have hlt : Real.log r0 < Real.log (4⁻¹) := Real.log_lt_log hr0_pos (by norm_num [r0])
    rwa [Real.log_inv] at hlt
  have ht_lt : t < 2 := by
    dsimp only [t]
    rw [div_lt_iff₀ hlog4_pos, neg_lt]
    have hlt : Real.log ((4 : ℝ) ^ (-2 : ℤ)) < Real.log r0 :=
      Real.log_lt_log (by positivity) (by norm_num [r0])
    rw [Real.log_zpow] at hlt; push_cast at hlt; linarith
  have h4_rpow : (4 : ℝ) ^ (-t) = r0 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4),
      show Real.log 4 * (-t) = Real.log r0 by dsimp only [t]; field_simp [hlog4_pos.ne'],
      Real.exp_log hr0_pos]
  have hβ_rpow : ∀ j : ℕ, (β j) ^ (-t) = r0 ^ (2 ^ j) := fun j ↦ by
    dsimp only [β]
    rw [← Real.rpow_natCast (4 : ℝ) (2 ^ j), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4),
      mul_comm ((2 ^ j : ℕ) : ℝ) (-t), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4),
      h4_rpow, Real.rpow_natCast]
  have hsys : IsAbstractRationalSystem β (P ()) := by
    refine ⟨fun j ↦ by dsimp only [β]; positivity, fun j ↦ ?_⟩
    match j with
    | 0 => simpa [β, P, P0] using isMaximalSeparatedSet_erratum2P0
    | 1 => simpa [β, P, P0, show (4 : ℝ) ^ (2 ^ 1) = 16 by norm_num] using
        isMaximalSeparatedSet_erratum2P1
    | 2 => simpa [β, P, P0, show (4 : ℝ) ^ (2 ^ 2) = 256 by norm_num] using hP2_max
    | j + 3 =>
      have hcast : ((4 ^ (2 ^ (j + 3)) : ℕ) : ℝ) = β (j + 3) := by dsimp only [β]; push_cast; rfl
      rw [← hcast]
      exact isMaximalSeparatedSet_unitIntervalRatGrid (Nat.one_le_pow _ 4 (by norm_num))
  have hmono : StrictMono β := fun i j hij ↦
    pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 4) (Nat.pow_lt_pow_right (by norm_num) hij)
  have hgrow : ∀ j, growthRatio β j = 2 := fun j ↦ by
    rw [growthRatio_def]
    dsimp only [β]
    rw [Real.log_pow, Real.log_pow, pow_succ', Nat.cast_mul, Nat.cast_ofNat,
      mul_div_mul_right _ _ hlog4_pos.ne']
    have h2 : ((2 ^ j : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [h2]
  have hcum : Tendsto (cumLogRatio β) atTop (𝓝 1) := by
    have h := tendsto_cumLogRatio_of_tendsto_growthRatio (b := β) (k := 2) (by norm_num)
      (Filter.Eventually.of_forall fun j ↦
        one_lt_pow₀ (by norm_num : (1 : ℝ) < 4) (by positivity : 2 ^ j ≠ 0))
      (tendsto_const_nhds.congr fun j ↦ (hgrow j).symm)
    simpa only [show (1 : ℝ) / (2 - 1) = 1 by norm_num] using h
  have hform_pos : 0 < liminfDimFormula (fun _ : Unit ↦ (1 : ℝ)) τ 1 := by
    rw [liminfDimFormula_unique]
    exact mul_pos (div_pos zero_lt_one (zero_lt_one.trans ht_gt)) (by linarith)
  have hempty : liminfApproxSet β P id τ = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    rw [mem_liminfApproxSet_iff] at hx
    obtain ⟨p0, ⟨k, hk⟩, hdist0⟩ := mem_coordLayer_iff.mp ((mem_prodLayer_iff.mp (hx 0)) ())
    obtain ⟨p1, ⟨i, hi⟩, hdist1⟩ := mem_coordLayer_iff.mp ((mem_prodLayer_iff.mp (hx 1)) ())
    obtain ⟨p2, hp2, hdist2⟩ := mem_coordLayer_iff.mp ((mem_prodLayer_iff.mp (hx 2)) ())
    change dist (x ()) p0 < (β 0) ^ (-t) at hdist0
    change dist (x ()) p1 < (β 1) ^ (-t) at hdist1
    change dist (x ()) p2 < (β 2) ^ (-t) at hdist2
    rw [hβ_rpow 0, pow_zero, pow_one, Subtype.dist_eq, Real.dist_eq, hk] at hdist0
    rw [hβ_rpow 1, pow_one, Subtype.dist_eq, Real.dist_eq, hi] at hdist1
    rw [hβ_rpow 2, show 2 ^ 2 = 4 by norm_num, Subtype.dist_eq, Real.dist_eq] at hdist2
    have hr2 : r0 ^ 4 < 1 / 2048 := by norm_num [r0]
    have hdist2' : |(x () : ℝ) - (p2 : ℝ)| < 1 / 2048 := hdist2.trans hr2
    rw [abs_lt] at hdist2'
    have hp2_not_in : ∀ (a b : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1),
        (⟨a, ha⟩ : Set.Icc (0 : ℝ) 1) ∈ erratum2Flanks →
        (⟨b, hb⟩ : Set.Icc (0 : ℝ) 1) ∈ erratum2Flanks →
        b - a = 13 / 2048 → ¬ (a < (p2 : ℝ) ∧ (p2 : ℝ) < b) := by
      intro a b ha hb haF hbF hdiff ⟨hpa, hpb⟩
      have hne_a : p2 ≠ ⟨a, ha⟩ := fun h ↦ by rw [h] at hpa; exact lt_irrefl _ hpa
      have hne_b : p2 ≠ ⟨b, hb⟩ := fun h ↦ by rw [h] at hpb; exact lt_irrefl _ hpb
      have hsep_a : (256 : ℝ)⁻¹ ≤ dist p2 ⟨a, ha⟩ := hP2_max.1 hp2 (hFlanks_sub haF) hne_a
      have hsep_b : (256 : ℝ)⁻¹ ≤ dist p2 ⟨b, hb⟩ := hP2_max.1 hp2 (hFlanks_sub hbF) hne_b
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (by linarith)] at hsep_a
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)] at hsep_b
      linarith
    rcases erratum2_overlap_in_window hdist0 hdist1 with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · apply hp2_not_in _ _ (erratum2FlankPt_mem_Icc k 0) (erratum2FlankPt_mem_Icc k 1)
        ⟨k, 0, rfl⟩ ⟨k, 1, rfl⟩ (by simp only [erratum2FlankPt]; ring)
      simp only [erratum2FlankPt]; constructor <;> linarith
    · apply hp2_not_in _ _ (erratum2FlankPt_mem_Icc k 2) (erratum2FlankPt_mem_Icc k 3)
        ⟨k, 2, rfl⟩ ⟨k, 3, rfl⟩ (by simp only [erratum2FlankPt]; ring)
      simp only [erratum2FlankPt]; constructor <;> linarith
  refine ⟨β, P, τ, hsys, hmono, hgrow, hcum, ⟨ht_gt, ht_lt⟩, hform_pos, hempty, ?_⟩
  rw [hempty, dimH_empty]
  exact ENNReal.ofReal_pos.mpr hform_pos

end Erratum2

/-! ### Erratum 3: Omitted Scale Horizon `r_0` in Volume-Counting Lower Bound -/

section Erratum3

/-- **Counterexample to Erratum 3**: on `unitInterval` (`Set.Icc (0 : ℝ) 1`) with open-ball Ahlfors
`(1, 2)`-regular canonical measure `(volume : Measure unitInterval)` (`c₁ = 1 / 2`, `c₂ = 2`,
`δ = 1`, `r₀ = 1`), the set `P = unitIntervalRatGrid 2 = {0, 1 / 2, 1}` is maximal
`(1 / 2)`-separated (`β = 2`), yet at `x = 1 / 2` and `r = 100 > (2 : ℝ)⁻¹` the count
`#(P ∩ B(x, r)) ≤ 3` violates the unrestricted volume-counting lower bound
`(c₁ / c₂) * 2 ^ (-δ) * (r * β) ^ δ = 25`. -/
theorem erratum_volArg_missing_scale_horizon :
    let P : Set (Set.Icc (0 : ℝ) 1) := unitIntervalRatGrid 2
    let x : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    let r : ℝ := 100
    IsOpenBallAhlforsRegularWith (volume : Measure unitInterval) 1 2 1 ∧
    IsMaximalSeparatedSet ((2 : ℝ)⁻¹) P ∧
    (2 : ℝ)⁻¹ < r ∧
    ((P ∩ Metric.ball x r).ncard : ℝ) <
      ((2 : ℝ)⁻¹ / 2) * (2 : ℝ) ^ (-(1 : ℝ)) * (r * 2) ^ (1 : ℝ) := by
  intro P x r
  have hmax : IsMaximalSeparatedSet ((2 : ℝ)⁻¹) P := by
    simpa only [Nat.cast_ofNat] using
      isMaximalSeparatedSet_unitIntervalRatGrid (q := 2) (by norm_num)
  have hsub : P ∩ Metric.ball x r ⊆
      ({⟨0, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩,
        ⟨1, by norm_num, by norm_num⟩} : Set (Set.Icc (0 : ℝ) 1)) := by
    rintro ⟨y, hy0, hy1⟩ ⟨hyP, _⟩
    obtain ⟨p, hp⟩ := mem_unitIntervalRatGrid_iff.mp hyP
    change y = (p : ℝ) / (2 : ℕ) at hp
    have hp_ge : (0 : ℤ) ≤ p := by
      have : (0 : ℝ) ≤ (p : ℝ) := by norm_num at hp; linarith
      exact_mod_cast this
    have hp_le : p ≤ 2 := by
      have : (p : ℝ) ≤ 2 := by norm_num at hp; linarith
      exact_mod_cast this
    have hcases : p = 0 ∨ p = 1 ∨ p = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · left; exact Subtype.ext (by norm_num [hp])
    · right; left; exact Subtype.ext (by norm_num [hp])
    · right; right; exact Subtype.ext (by norm_num [hp])
  have hcard_le : (P ∩ Metric.ball x r).ncard ≤ 3 := by
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    have h3 : ({⟨0, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩,
        ⟨1, by norm_num, by norm_num⟩} : Set (Set.Icc (0 : ℝ) 1)).ncard ≤ 3 := by
      calc _ ≤ ({⟨1 / 2, by norm_num, by norm_num⟩,
            ⟨1, by norm_num, by norm_num⟩} : Set (Set.Icc (0 : ℝ) 1)).ncard + 1 :=
            Set.ncard_insert_le _ _
        _ ≤ ({⟨1, by norm_num, by norm_num⟩} : Set (Set.Icc (0 : ℝ) 1)).ncard + 1 + 1 := by
            gcongr; exact Set.ncard_insert_le _ _
        _ = 3 := by simp
    exact hle.trans h3
  have hcard_real : ((P ∩ Metric.ball x r).ncard : ℝ) ≤ 3 := by exact_mod_cast hcard_le
  refine ⟨isOpenBallAhlforsRegularWith_unitInterval, hmax, by norm_num [r], ?_⟩
  have hrhs : ((2 : ℝ)⁻¹ / 2) * (2 : ℝ) ^ (-(1 : ℝ)) * (r * 2) ^ (1 : ℝ) = 25 := by
    dsimp only [r]; rw [Real.rpow_neg_one, Real.rpow_one]; norm_num
  linarith

end Erratum3

/-! ### Erratum 4: Typo `W_n^S(τ)` Instead of `\widehat{W}_n^S(τ)` -/

section Erratum4

/-- Denominator sequence `S 0 = 2`, `S (j + 1) = 3 ^ (5 ^ j)` with asymptotic growth ratio `5`. -/
def erratum4Seq : ℕ → ℕ
  | 0 => 2
  | j + 1 => 3 ^ (5 ^ j)

/-- Positivity `1 ≤ erratum4Seq j` for all `j : ℕ`. -/
theorem erratum4Seq_pos (j : ℕ) : 1 ≤ erratum4Seq j := by
  match j with
  | 0 => simp [erratum4Seq]
  | j + 1 => simp only [erratum4Seq]; exact Nat.one_le_pow _ 3 (by norm_num)

private lemma erratum4Seq_strictMono : StrictMono erratum4Seq := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  match j with
  | 0 => simp [erratum4Seq]
  | j + 1 =>
    simp only [erratum4Seq]
    exact Nat.pow_lt_pow_right (by norm_num)
      (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self j))

/-- **Counterexample to Erratum 4**: with `S 0 = 2`, `S (j + 1) = 3 ^ (5 ^ j)`, constant shift
`θ = 1 / 2`, and abstract-rational exponent `τ = 4` (inhomogeneous real exponent `3`), we have
`growthRatio (β ∘ S) → 5` and `cumLogRatio (β ∘ S) → 1 / 4`, the dimension formula equals
`1 / 16 > 0`, yet both non-eventual sets `liminfApproxSet` and `realLiminfApproxSet` (`W_1^S(3)`)
are empty (`dimH = 0`) because levels `q₀ = 2` and `q₁ = 3` are disjoint. -/
theorem erratum_realCorollary2_nonEventual_empty :
    let β : ℕ+ → ℝ := fun q ↦ ((q : ℕ) : ℝ)
    let P : Unit → ℕ+ → Set (Set.Icc (0 : ℝ) 1) := fun _ q ↦ halfShiftedRatGrid q
    let S : ℕ → ℕ+ := fun j ↦ ⟨erratum4Seq j, erratum4Seq_pos j⟩
    let δ : Unit → ℝ := fun _ ↦ 1
    let τ : Unit → ℝ := fun _ ↦ 4
    IsAbstractRationalSystem β (P ()) ∧
    StrictMono (β ∘ S) ∧
    Tendsto (growthRatio (β ∘ S)) atTop (𝓝 5) ∧
    Tendsto (cumLogRatio (β ∘ S)) atTop (𝓝 (1 / 4)) ∧
    liminfDimFormula δ τ (1 / 4) = 1 / 16 ∧
    liminfApproxSet β P S τ = ∅ ∧
    dimH (liminfApproxSet β P S τ) < ENNReal.ofReal (liminfDimFormula δ τ (1 / 4)) ∧
    realLiminfApproxSet erratum4Seq (fun _ _ ↦ (1 / 2 : ℝ)) (fun _ : Unit ↦ (3 : ℝ)) = ∅ ∧
    dimH (realLiminfApproxSet erratum4Seq (fun _ _ ↦ (1 / 2 : ℝ)) (fun _ : Unit ↦ (3 : ℝ))) <
      ENNReal.ofReal (liminfDimFormula δ τ (1 / 4)) := by
  intro β P S δ τ
  have hsys : IsAbstractRationalSystem β (P ()) :=
    ⟨fun q ↦ Nat.cast_pos.mpr q.pos, fun q ↦ isMaximalSeparatedSet_halfShiftedRatGrid q.pos⟩
  have hmono : StrictMono (β ∘ S) :=
    fun i j hij ↦ Nat.cast_lt.mpr (erratum4Seq_strictMono hij)
  have hgrow_eq : ∀ j ≥ 1, growthRatio (β ∘ S) j = 5 := fun j hj ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [growthRatio_def]
    change Real.log (((3 ^ (5 ^ (m + 1)) : ℕ) : ℝ)) / Real.log (((3 ^ (5 ^ m) : ℕ) : ℝ)) = 5
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.log_pow,
      pow_succ', Nat.cast_mul, Nat.cast_ofNat,
      mul_div_mul_right _ _ (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne']
    have h5 : ((5 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [h5]
  have hgrow_tend : Tendsto (growthRatio (β ∘ S)) atTop (𝓝 5) :=
    tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun j hj ↦ (hgrow_eq j hj).symm⟩)
  have hβ_one : ∀ᶠ j in atTop, 1 < (β ∘ S) j := Filter.Eventually.of_forall fun j ↦ by
    have h2 : 2 ≤ erratum4Seq j := by
      match j with
      | 0 => simp [erratum4Seq]
      | j + 1 =>
        simp only [erratum4Seq]
        calc 2 ≤ 3 ^ 1 := by norm_num
          _ ≤ 3 ^ (5 ^ j) := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_pow j 5 (by norm_num))
    change (1 : ℝ) < (erratum4Seq j : ℝ)
    have h2' : (2 : ℝ) ≤ (erratum4Seq j : ℝ) := by exact_mod_cast h2
    linarith
  have hcum_tend : Tendsto (cumLogRatio (β ∘ S)) atTop (𝓝 (1 / 4)) := by
    simpa only [show (5 : ℝ) - 1 = 4 by norm_num] using
      tendsto_cumLogRatio_of_tendsto_growthRatio (by norm_num : (1 : ℝ) < 5) hβ_one hgrow_tend
  have hform : liminfDimFormula δ τ (1 / 4) = 1 / 16 := by
    rw [liminfDimFormula_unique]; norm_num [δ, τ]
  have hgap : ∀ (x : ℝ) (a b : ℤ),
      |x - ((a : ℝ) + 1 / 2) / 2| < (16 : ℝ)⁻¹ →
      |x - ((b : ℝ) + 1 / 2) / 3| < (81 : ℝ)⁻¹ → False := fun x a b hdist0 hdist1 ↦ by
    have hsep : (12 : ℝ)⁻¹ ≤ |((a : ℝ) + 1 / 2) / 2 - ((b : ℝ) + 1 / 2) / 3| := by
      have hrew : ((a : ℝ) + 1 / 2) / 2 - ((b : ℝ) + 1 / 2) / 3 =
          ((6 * a - 4 * b + 1 : ℤ) : ℝ) / 12 := by push_cast; ring
      have habs : (1 : ℝ) ≤ |((6 * a - 4 * b + 1 : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs (by omega : (6 * a - 4 * b + 1 : ℤ) ≠ 0)
      rw [hrew, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12), inv_eq_one_div]
      exact div_le_div_of_nonneg_right habs (by norm_num)
    have htri : |((a : ℝ) + 1 / 2) / 2 - ((b : ℝ) + 1 / 2) / 3| ≤
        |x - ((a : ℝ) + 1 / 2) / 2| + |x - ((b : ℝ) + 1 / 2) / 3| := by
      have h := abs_add_le (((a : ℝ) + 1 / 2) / 2 - x) (x - ((b : ℝ) + 1 / 2) / 3)
      rw [show (((a : ℝ) + 1 / 2) / 2 - x) + (x - ((b : ℝ) + 1 / 2) / 3) =
          ((a : ℝ) + 1 / 2) / 2 - ((b : ℝ) + 1 / 2) / 3 by ring,
        abs_sub_comm (((a : ℝ) + 1 / 2) / 2) x] at h
      exact h
    linarith
  have hempty : liminfApproxSet β P S τ = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    rw [mem_liminfApproxSet_iff] at hx
    obtain ⟨p0, hp0_mem, hdist0⟩ := mem_coordLayer_iff.mp ((mem_prodLayer_iff.mp (hx 0)) ())
    obtain ⟨p1, hp1_mem, hdist1⟩ := mem_coordLayer_iff.mp ((mem_prodLayer_iff.mp (hx 1)) ())
    obtain ⟨a, ha⟩ := mem_halfShiftedRatGrid_iff.mp hp0_mem
    obtain ⟨b, hb⟩ := mem_halfShiftedRatGrid_iff.mp hp1_mem
    have hβ0 : (β (S 0)) ^ (-τ ()) = (16 : ℝ)⁻¹ := by
      have hval : β (S 0) = 2 := by simp [β, S, erratum4Seq]
      rw [hval]; dsimp only [τ]
      rw [Real.rpow_neg (by norm_num), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]; norm_num
    have hβ1 : (β (S 1)) ^ (-τ ()) = (81 : ℝ)⁻¹ := by
      have hval : β (S 1) = 3 := by simp [β, S, erratum4Seq]
      rw [hval]; dsimp only [τ]
      rw [Real.rpow_neg (by norm_num), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]; norm_num
    rw [hβ0, Subtype.dist_eq, Real.dist_eq, ha] at hdist0
    rw [hβ1, Subtype.dist_eq, Real.dist_eq, hb] at hdist1
    exact hgap (x () : ℝ) a b hdist0 hdist1
  have hreal_empty :
      realLiminfApproxSet erratum4Seq (fun _ _ ↦ (1 / 2 : ℝ)) (fun _ : Unit ↦ (3 : ℝ)) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    rw [mem_realLiminfApproxSet_iff] at hx
    have hx0 := hx 0 ()
    have hx1 := hx 1 ()
    simp only [erratum4Seq, Nat.cast_ofNat, pow_zero, pow_one] at hx0 hx1
    rw [Real.rpow_neg (by norm_num), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast] at hx0 hx1
    rw [Real.distToInt_def] at hx0 hx1
    let a : ℤ := round ((2 : ℝ) * (x () : ℝ) - 1 / 2)
    let b : ℤ := round ((3 : ℝ) * (x () : ℝ) - 1 / 2)
    have hd0 : |(x () : ℝ) - ((a : ℝ) + 1 / 2) / 2| < (16 : ℝ)⁻¹ := by
      have hrew : (x () : ℝ) - ((a : ℝ) + 1 / 2) / 2 =
          ((2 : ℝ) * (x () : ℝ) - 1 / 2 - (a : ℝ)) / 2 := by ring
      rw [hrew, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have hd1 : |(x () : ℝ) - ((b : ℝ) + 1 / 2) / 3| < (81 : ℝ)⁻¹ := by
      have hrew : (x () : ℝ) - ((b : ℝ) + 1 / 2) / 3 =
          ((3 : ℝ) * (x () : ℝ) - 1 / 2 - (b : ℝ)) / 3 := by ring
      rw [hrew, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith
    exact hgap (x () : ℝ) a b hd0 hd1
  refine ⟨hsys, hmono, hgrow_tend, hcum_tend, hform, hempty, ?_, hreal_empty, ?_⟩
  · rw [hempty, dimH_empty, hform]; exact ENNReal.ofReal_pos.mpr (by norm_num)
  · rw [hreal_empty, dimH_empty, hform]; exact ENNReal.ofReal_pos.mpr (by norm_num)

end Erratum4

/-! ### Erratum 5: `p`-Adic Weighted Exponent Condition `h_S > τ_i + 1 > 0` (lines 438–447) -/

section Erratum5

private lemma dimH_univ_padicInt_two_le_one :
    dimH (Set.univ : Set ℤ_[2]) ≤ 1 := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  borelize ℤ_[2]
  have hcov : ∀ m : ℕ, (Set.univ : Set ℤ_[2]) ⊆
      ⋃ r : Fin (2 ^ m), Metric.closedBall ((r.1 : ℕ) : ℤ_[2]) ((2 : ℝ) ^ (-(m : ℤ))) := by
    intro m x _
    refine Set.mem_iUnion.mpr ⟨⟨x.appr m, x.appr_lt m⟩, Metric.mem_closedBall.mpr ?_⟩
    rw [dist_eq_norm]
    exact (PadicInt.norm_le_pow_iff_mem_span_pow (p := 2) _ m).mpr (PadicInt.appr_spec m x)
  have hediam : ∀ (m : ℕ) (r : Fin (2 ^ m)),
      Metric.ediam (Metric.closedBall ((r.1 : ℕ) : ℤ_[2]) ((2 : ℝ) ^ (-(m : ℤ)))) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℤ))) := by
    intro m r
    refine Metric.ediam_le_of_forall_dist_le fun x hx y hy ↦ ?_
    rw [Metric.mem_closedBall] at hx hy
    rw [dist_comm] at hy
    exact (IsUltrametricDist.dist_triangle_max x ((r.1 : ℕ) : ℤ_[2]) y).trans (max_le hx hy)
  have hrad_tend : Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℤ)))) atTop (𝓝 0) := by
    have ht : Tendsto (fun m : ℕ ↦ ((2 : ℝ)⁻¹) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hcongr : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (-(m : ℤ))) atTop (𝓝 0) :=
      ht.congr fun m ↦ by rw [zpow_neg, zpow_natCast, inv_pow]
    have hcomp := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hcongr
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using hcomp
  have hle := Dynamics.dimH_le_of_forall_ediam_le_tsum (X := ℤ_[2])
    (ι := fun m ↦ Fin (2 ^ m)) (S := (Set.univ : Set ℤ_[2]))
    (d := 1) zero_le_one hrad_tend
    (fun m r ↦ Metric.closedBall ((r.1 : ℕ) : ℤ_[2]) ((2 : ℝ) ^ (-(m : ℤ))))
    (M := 1) ENNReal.one_ne_top hediam hcov fun m ↦ by
      rw [tsum_fintype]
      calc ∑ r : Fin (2 ^ m),
            Metric.ediam (Metric.closedBall ((r.1 : ℕ) : ℤ_[2]) ((2 : ℝ) ^ (-(m : ℤ)))) ^ (1 : ℝ)
          ≤ ∑ _r : Fin (2 ^ m), (ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℤ)))) ^ (1 : ℝ) :=
            Finset.sum_le_sum fun r _ ↦ ENNReal.rpow_le_rpow (hediam m r) zero_le_one
        _ = ((2 ^ m : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℤ))) := by
            simp only [ENNReal.rpow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
        _ = ENNReal.ofReal (((2 ^ m : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℤ))) := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        _ = ENNReal.ofReal 1 := by
            congr 1; rw [Nat.cast_pow, Nat.cast_ofNat, zpow_neg, zpow_natCast]
            exact mul_inv_cancel₀ (by positivity)
        _ = 1 := ENNReal.ofReal_one
  simpa only [ENNReal.ofReal_one] using hle

/-- **Counterexample to Erratum 5**: for `p = 2`, `S j = 2 ^ (3 ^ j)`, and `β q = q`, we have
`growthRatio (β ∘ S) j = 3` and `cumLogRatio (β ∘ S) → 1 / 2`. The exponent `τ = 1 / 2` satisfies
`0 < τ + 1 < 3`, yet the weighted `p`-adic dimension formula `(1 / τ) * (1 - α_S * (τ - 1))`
evaluates to `5 / 2`, strictly exceeding `dimH (Set.univ : Set ℤ_[2]) ≤ 1` and hence strictly
exceeding `dimH W` for all `W ⊆ ℤ_[2]`. -/
theorem erratum_padic_exponent_condition_counterexample :
    let β : ℕ → ℝ := fun q ↦ (q : ℝ)
    let S : ℕ → ℕ := fun j ↦ 2 ^ (3 ^ j)
    let τ : Unit → ℝ := fun _ ↦ 1 / 2
    let δ : Unit → ℝ := fun _ ↦ 1
    (∀ j, growthRatio (β ∘ S) j = 3) ∧
    Tendsto (cumLogRatio (β ∘ S)) atTop (𝓝 (1 / 2)) ∧
    (0 < τ () + 1 ∧ τ () + 1 < 3) ∧
    liminfDimFormula δ τ (1 / 2) = 5 / 2 ∧
    ∀ W : Set ℤ_[2], dimH W < ENNReal.ofReal (liminfDimFormula δ τ (1 / 2)) := by
  intro β S τ δ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hgrow : ∀ j, growthRatio (β ∘ S) j = 3 := fun j ↦ by
    rw [growthRatio_def]
    dsimp only [Function.comp_apply, β, S]
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.log_pow,
      pow_succ', Nat.cast_mul, Nat.cast_ofNat, mul_div_mul_right _ _ hlog2.ne']
    have h3 : ((3 ^ j : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [h3]
  have hcum : Tendsto (cumLogRatio (β ∘ S)) atTop (𝓝 (1 / 2)) := by
    have h1 : ∀ᶠ j in atTop, 1 < (β ∘ S) j := Filter.Eventually.of_forall fun j ↦ by
      dsimp only [Function.comp_apply, β, S]
      rw [Nat.cast_pow, Nat.cast_ofNat]
      exact one_lt_pow₀ one_lt_two (by positivity : 3 ^ j ≠ 0)
    simpa only [show (3 : ℝ) - 1 = 2 by norm_num] using
      tendsto_cumLogRatio_of_tendsto_growthRatio (by norm_num : (1 : ℝ) < 3) h1
        (tendsto_const_nhds.congr fun j ↦ (hgrow j).symm)
  have hform : liminfDimFormula δ τ (1 / 2) = 5 / 2 := by
    rw [liminfDimFormula_unique]; norm_num [δ, τ]
  refine ⟨hgrow, hcum, ⟨by norm_num [τ], by norm_num [τ]⟩, hform, fun W ↦ ?_⟩
  rw [hform]
  calc dimH W ≤ dimH (Set.univ : Set ℤ_[2]) := dimH_mono (Set.subset_univ W)
    _ ≤ 1 := dimH_univ_padicInt_two_le_one
    _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
    _ < ENNReal.ofReal (5 / 2) := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

end Erratum5

/-! ### Erratum 6: Complex Diophantine Approximation -/

section Erratum6

/-- **Counterexample to Erratum 6a**: using the squared norm `β(a + b i) = a ^ 2 + b ^ 2`, at
`q = 2 ∈ GaussianInt` (`β(2) = 4`), the set `gaussianRatSet 2` is not maximal `(1 / 4)`-separated
(at `z = 1 / 4`, every point of `gaussianRatSet 2` has distance at least `1 / 4`). -/
theorem erratum_complex_squared_norm_not_maximal :
    let q : GaussianInt := 2
    let β_sq : ℝ := ((q.re : ℝ) ^ 2 + (q.im : ℝ) ^ 2)
    β_sq = 4 ∧ ¬ IsMaximalSeparatedSet β_sq⁻¹ (gaussianRatSet q) := by
  intro q β_sq
  have hβ : β_sq = 4 := by
    dsimp only [β_sq, q]
    change ((2 : ℤ) : ℝ) ^ 2 + ((0 : ℤ) : ℝ) ^ 2 = 4
    norm_num
  refine ⟨hβ, fun hmax ↦ ?_⟩
  rw [hβ] at hmax
  let z : complexUnitSquare := ⟨(1 / 4 : ℂ), mem_complexUnitSquare_iff.mpr (by
    simp only [Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im, Complex.one_im,
      zero_div]
    norm_num)⟩
  obtain ⟨w, ⟨p, hp⟩, hdist⟩ := hmax.2 z
  rw [Subtype.dist_eq, Complex.dist_eq, hp] at hdist
  have hq : (q : ℂ) = 2 := by
    dsimp only [q]; rw [GaussianInt.toComplex_def]; norm_num
  rw [hq] at hdist
  have hre : |(p.re : ℝ) / 2 - 1 / 4| ≤ ‖(p : ℂ) / 2 - (1 / 4 : ℂ)‖ := by
    have h := Complex.abs_re_le_norm ((p : ℂ) / 2 - (1 / 4 : ℂ))
    simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re, ← GaussianInt.intCast_re] at h
    exact h
  have hge : (4 : ℝ)⁻¹ ≤ |(p.re : ℝ) / 2 - 1 / 4| := by
    have hrew : (p.re : ℝ) / 2 - 1 / 4 = ((2 * p.re - 1 : ℤ) : ℝ) / 4 := by push_cast; ring
    have habs : (1 : ℝ) ≤ |((2 * p.re - 1 : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs (by omega : (2 * p.re - 1 : ℤ) ≠ 0)
    rw [hrew, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), inv_eq_one_div]
    exact div_le_div_of_nonneg_right habs (by norm_num)
  linarith

/-- **Counterexample to Erratum 6b**: even with the Euclidean norm `β(q) = ‖(q : ℂ)‖`, the
truncated Gaussian lattice `gaussianRatSet q` fails even weak maximality
`IsWeakMaximalSeparatedSet ‖q‖⁻¹ (gaussianRatSet q)`: at `q = 10 + i` and
`z = (-1 / 2) + (-1 / 10) * i ∈ complexUnitSquare`, every `w ∈ gaussianRatSet q` satisfies
`dist w z > ‖(q : ℂ)‖⁻¹`. -/
theorem erratum_complex_euclidean_not_weak_maximal :
    let q : GaussianInt := ⟨10, 1⟩
    ¬ IsWeakMaximalSeparatedSet (‖(q : ℂ)‖)⁻¹ (gaussianRatSet q) := by
  intro q hweak
  let z : complexUnitSquare := ⟨(-1 / 2 : ℝ) + (-1 / 10 : ℝ) * Complex.I,
    mem_complexUnitSquare_iff.mpr (by
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
        Complex.mul_im, zero_add]
      norm_num)⟩
  obtain ⟨w, ⟨p, hp⟩, hdist⟩ := hweak.2 z
  have hq_normSq : Complex.normSq (q : ℂ) = 101 := by
    rw [GaussianInt.toComplex_def', Complex.normSq_apply]
    simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.intCast_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
      zero_add]
    norm_num
  have hq_norm_pos : 0 < ‖(q : ℂ)‖ := by
    rw [Complex.norm_def, hq_normSq]; positivity
  have hq_ne : (q : ℂ) ≠ 0 := norm_ne_zero_iff.mp hq_norm_pos.ne'
  have hprod_le : ‖(p : ℂ) - (q : ℂ) * (z : ℂ)‖ ≤ 1 := by
    rw [Subtype.dist_eq, Complex.dist_eq, hp] at hdist
    have hmul : ‖(q : ℂ)‖ * ‖(p : ℂ) / (q : ℂ) - (z : ℂ)‖ ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left hdist hq_norm_pos.le
      rwa [mul_inv_cancel₀ hq_norm_pos.ne'] at h1
    rwa [← norm_mul, mul_sub, mul_div_cancel₀ _ hq_ne] at hmul
  have hsq_le : Complex.normSq ((p : ℂ) - (q : ℂ) * (z : ℂ)) ≤ 1 := by
    rw [← Complex.sq_norm]
    nlinarith [norm_nonneg ((p : ℂ) - (q : ℂ) * (z : ℂ))]
  have hre_diff : ((p : ℂ) - (q : ℂ) * (z : ℂ)).re = (p.re : ℝ) + 49 / 10 := by
    dsimp only [q, z]
    rw [GaussianInt.toComplex_def, GaussianInt.toComplex_def']
    simp only [Complex.sub_re, Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.intCast_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_im, Complex.mul_im, zero_add]
    norm_num
  have him_diff : ((p : ℂ) - (q : ℂ) * (z : ℂ)).im = (p.im : ℝ) + 3 / 2 := by
    dsimp only [q, z]
    rw [GaussianInt.toComplex_def, GaussianInt.toComplex_def']
    simp only [Complex.sub_im, Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.I_im,
      mul_one, Complex.intCast_re, Complex.I_re, mul_zero, add_zero, Complex.ofReal_im,
      Complex.ofReal_re, Complex.add_re, Complex.mul_re, sub_zero, zero_add]
    norm_num
  rw [Complex.normSq_apply, hre_diff, him_diff] at hsq_le
  have hu_bound : ((p.re : ℝ) + 49 / 10) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg ((p.im : ℝ) + 3 / 2)]
  have hv_bound : ((p.im : ℝ) + 3 / 2) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg ((p.re : ℝ) + 49 / 10)]
  have hv_int : p.im = -2 ∨ p.im = -1 := by
    have hlo : (-3 : ℤ) < p.im := by exact_mod_cast (show (-3 : ℝ) < (p.im : ℝ) by nlinarith)
    have hhi : p.im < (0 : ℤ) := by exact_mod_cast (show (p.im : ℝ) < (0 : ℝ) by nlinarith)
    omega
  have hu_int : p.re = -5 := by
    have hlo : (-6 : ℤ) < p.re := by exact_mod_cast (show (-6 : ℝ) < (p.re : ℝ) by nlinarith)
    have hhi : p.re < (-3 : ℤ) := by exact_mod_cast (show (p.re : ℝ) < (-3 : ℝ) by nlinarith)
    have hcases : p.re = -5 ∨ p.re = -4 := by omega
    rcases hcases with h5 | h4
    · exact h5
    · rw [h4] at hsq_le
      rcases hv_int with hv | hv <;> rw [hv] at hsq_le <;> norm_num at hsq_le
  have hw_re : -1 / 2 ≤ ((p : ℂ) / (q : ℂ)).re := by
    rw [← hp]; exact (mem_complexUnitSquare_iff.mp w.2).1
  have hdiv_re : ((p : ℂ) / (q : ℂ)).re = (10 * (p.re : ℝ) + (p.im : ℝ)) / 101 := by
    rw [Complex.div_re, hq_normSq, GaussianInt.toComplex_def, GaussianInt.toComplex_def']
    simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.intCast_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
      zero_add]
    ring
  rw [hdiv_re, hu_int] at hw_re
  rcases hv_int with hv | hv <;> rw [hv] at hw_re <;> norm_num at hw_re

/-- **Counterexample to Erratum 6c**: under the complex exponent guard `1 < τ < h_S` with
`q_j = 2 ^ (2 ^ j) ∈ GaussianInt` (`growthRatio = 2`, `cumLogRatio → 1`) and `τ = 3 / 2 ∈ (1, 2)`,
the complex dimension formula `(2 / (τ + 1)) * (1 - α_S * τ)` equals `-2 / 5 < 0`. -/
theorem erratum_complex_exponent_formula_negative :
    let S : ℕ → GaussianInt := fun j ↦ ((2 ^ (2 ^ j) : ℕ) : GaussianInt)
    let β : GaussianInt → ℝ := fun q ↦ ‖(q : ℂ)‖
    let τ : ℝ := 3 / 2
    StrictMono (β ∘ S) ∧
    (∀ j, growthRatio (β ∘ S) j = 2) ∧
    Tendsto (cumLogRatio (β ∘ S)) atTop (𝓝 1) ∧
    (1 < τ ∧ τ < 2) ∧
    (2 / (τ + 1)) * (1 - 1 * τ) = -2 / 5 ∧
    (2 / (τ + 1)) * (1 - 1 * τ) < 0 := by
  intro S β τ
  have hβS : ∀ j, (β ∘ S) j = (2 : ℝ) ^ (2 ^ j) := fun j ↦ by
    dsimp only [Function.comp_apply, β, S]
    have hcoe : (((2 ^ (2 ^ j) : ℕ) : GaussianInt) : ℂ) = ((2 ^ (2 ^ j) : ℕ) : ℂ) :=
      map_natCast GaussianInt.toComplex (2 ^ (2 ^ j))
    rw [hcoe, Complex.norm_natCast, Nat.cast_pow, Nat.cast_ofNat]
  have hmono : StrictMono (β ∘ S) := fun i j hij ↦ by
    rw [hβS, hβS]
    exact pow_lt_pow_right₀ one_lt_two (Nat.pow_lt_pow_right (by norm_num) hij)
  have hgrow : ∀ j, growthRatio (β ∘ S) j = 2 := fun j ↦ by
    rw [growthRatio_def, hβS, hβS, Real.log_pow, Real.log_pow, pow_succ', Nat.cast_mul,
      Nat.cast_ofNat, mul_div_mul_right _ _ (Real.log_pos one_lt_two).ne']
    have h2 : ((2 ^ j : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [h2]
  have hcum : Tendsto (cumLogRatio (β ∘ S)) atTop (𝓝 1) := by
    have h1 : ∀ᶠ j in atTop, 1 < (β ∘ S) j := Filter.Eventually.of_forall fun j ↦ by
      rw [hβS]; exact one_lt_pow₀ one_lt_two (by positivity : 2 ^ j ≠ 0)
    simpa only [show (1 : ℝ) / (2 - 1) = 1 by norm_num] using
      tendsto_cumLogRatio_of_tendsto_growthRatio one_lt_two h1
        (tendsto_const_nhds.congr fun j ↦ (hgrow j).symm)
  exact ⟨hmono, hgrow, hcum, ⟨by norm_num [τ], by norm_num [τ]⟩, by norm_num [τ], by norm_num [τ]⟩

end Erratum6

/-! ### Erratum 7: Missing-Digit `P(k)` Fails Strict Maximality `< b⁻ᵏ` -/

section Erratum7

private lemma one_mem_preCantorSet (n : ℕ) : (1 : ℝ) ∈ preCantorSet n := by
  induction n with
  | zero => simp [preCantorSet]
  | succ n ih => exact Or.inr ⟨1, ih, by norm_num⟩

private lemma one_mem_cantorSet : (1 : ℝ) ∈ cantorSet :=
  Set.mem_iInter.mpr one_mem_preCantorSet

private lemma two_thirds_mem_cantorSet : (2 / 3 : ℝ) ∈ cantorSet := by
  rw [cantorSet_eq_union_halves]
  exact Or.inr ⟨0, zero_mem_cantorSet, by norm_num⟩

/-- **Counterexample to Erratum 7**: on the middle-third Cantor set `cantorSet`, the level-`1`
iterated-image set `P(1) = {0, 2 / 3}` (seed `z = 0`) is weakly maximal `(1 / 3)`-separated
(`dist p x ≤ 1 / 3`), yet fails strict maximality `IsMaximalSeparatedSet (3⁻¹) P(1)` at `x = 1`. -/
theorem erratum_missingDigits_not_strictly_maximal :
    let P1 : Set cantorSet := {x | (x : ℝ) = 0 ∨ (x : ℝ) = 2 / 3}
    IsWeakMaximalSeparatedSet ((3 : ℝ)⁻¹) P1 ∧ ¬ IsMaximalSeparatedSet ((3 : ℝ)⁻¹) P1 := by
  intro P1
  have hsep : Metric.IsSeparatedBy ((3 : ℝ)⁻¹) P1 := by
    rintro p₁ (hp₁ | hp₁) p₂ (hp₂ | hp₂) hne
    · exact (hne (Subtype.ext (hp₁.trans hp₂.symm))).elim
    · rw [Subtype.dist_eq, Real.dist_eq, hp₁, hp₂]; norm_num
    · rw [Subtype.dist_eq, Real.dist_eq, hp₁, hp₂]; norm_num
    · exact (hne (Subtype.ext (hp₁.trans hp₂.symm))).elim
  have hweak : IsWeakMaximalSeparatedSet ((3 : ℝ)⁻¹) P1 := by
    refine ⟨hsep, fun x ↦ ?_⟩
    have hx : (x : ℝ) ∈ (· / 3) '' cantorSet ∪ (fun t ↦ (2 + t) / 3) '' cantorSet := by
      rw [← cantorSet_eq_union_halves]; exact x.2
    rcases hx with ⟨y, hy, hxy⟩ | ⟨y, hy, hxy⟩
    · have hyI : y ∈ Set.Icc (0 : ℝ) 1 := cantorSet_subset_unitInterval hy
      refine ⟨⟨0, zero_mem_cantorSet⟩, Or.inl rfl, ?_⟩
      rw [Subtype.dist_eq, Real.dist_eq, ← hxy, zero_sub, abs_neg,
        abs_of_nonneg (div_nonneg hyI.1 (by norm_num))]
      linarith [hyI.2]
    · have hyI : y ∈ Set.Icc (0 : ℝ) 1 := cantorSet_subset_unitInterval hy
      refine ⟨⟨2 / 3, two_thirds_mem_cantorSet⟩, Or.inr rfl, ?_⟩
      rw [Subtype.dist_eq, Real.dist_eq, ← hxy,
        show (2 / 3 : ℝ) - (2 + y) / 3 = -(y / 3) by ring, abs_neg,
        abs_of_nonneg (div_nonneg hyI.1 (by norm_num))]
      linarith [hyI.2]
  have hnot : ¬ IsMaximalSeparatedSet ((3 : ℝ)⁻¹) P1 := fun hmax ↦ by
    obtain ⟨p, hp | hp, hdist⟩ := hmax.2 ⟨1, one_mem_cantorSet⟩ <;>
      rw [Subtype.dist_eq, Real.dist_eq, hp] at hdist <;> norm_num at hdist
  exact ⟨hweak, hnot⟩

end Erratum7

/-! ### Erratum 8: Missing Completeness / Compactness Hypothesis -/

section Erratum8

/-- Denominator sequence `S j = 2 ^ (2 ^ j)` (as `ℕ+`) used in Erratum 8. -/
def erratum8Seq (j : ℕ) : ℕ+ :=
  ⟨2 ^ (2 ^ j), Nat.pow_pos (by norm_num)⟩

theorem erratum8Seq_def (j : ℕ) :
    erratum8Seq j = ⟨2 ^ (2 ^ j), Nat.pow_pos (by norm_num)⟩ := rfl

private lemma erratum8_growthRatio (j : ℕ) :
    growthRatio (fun k ↦ ((erratum8Seq k : ℕ) : ℝ)) j = 2 := by
  rw [growthRatio_def]
  simp only [erratum8Seq, PNat.mk_coe, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, pow_succ',
    Nat.cast_mul]
  rw [mul_div_mul_right _ _ (Real.log_pos one_lt_two).ne']
  have h2 : ((2 ^ j : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [h2]

private lemma erratum8_cumLogRatio :
    Tendsto (cumLogRatio (fun k ↦ ((erratum8Seq k : ℕ) : ℝ))) atTop (𝓝 1) := by
  have h1 : ∀ᶠ j in atTop, 1 < ((erratum8Seq j : ℕ) : ℝ) := Filter.Eventually.of_forall fun j ↦ by
    simp only [erratum8Seq, PNat.mk_coe, Nat.cast_pow, Nat.cast_ofNat]
    exact one_lt_pow₀ one_lt_two (by positivity : 2 ^ j ≠ 0)
  simpa only [show (1 : ℝ) / (2 - 1) = 1 by norm_num] using
    tendsto_cumLogRatio_of_tendsto_growthRatio one_lt_two h1
      (tendsto_const_nhds.congr fun j ↦ (erratum8_growthRatio j).symm)

private lemma punctured_Icc_regular_and_totallyBounded {B : Set (Set.Icc (0 : ℝ) 1)}
    (hvol_B : volume (Subtype.val '' B) = 0) :
    let F : Type := {x : Set.Icc (0 : ℝ) 1 // x ∉ B}
    let emb : F → ℝ := fun x ↦ (x.1 : ℝ)
    TotallyBounded (Set.univ : Set F) ∧
      IsOpenBallAhlforsRegularWith ((volume : Measure ℝ).comap emb) 1 2 1 := by
  intro F emb
  have hemb_inj : Function.Injective emb := fun x y h ↦ Subtype.ext (Subtype.ext h)
  have hrange_eq : Set.range emb = Set.Icc (0 : ℝ) 1 \ (Subtype.val '' B) := by
    ext y
    simp only [Set.mem_range, emb, Set.mem_sdiff, Set.mem_image, Subtype.exists]
    refine ⟨fun ⟨⟨⟨z, hz⟩, hzB⟩, h⟩ ↦ h ▸ ⟨hz, fun ⟨_, _, hwB, hwy⟩ ↦ hzB (by
        convert hwB using 1; exact Subtype.ext hwy.symm)⟩,
      fun ⟨hy, hnotB⟩ ↦ ⟨⟨⟨y, hy⟩, fun hB ↦ hnotB ⟨y, hy, hB, rfl⟩⟩, rfl⟩⟩
  have hrange_nm : NullMeasurableSet (Set.range emb) volume := by
    rw [hrange_eq]
    exact measurableSet_Icc.nullMeasurableSet.diff (NullMeasurableSet.of_null hvol_B)
  have hemb_nm : ∀ s : Set F, MeasurableSet s → NullMeasurableSet (emb '' s) volume := by
    intro s hs
    have hmeas_top : MeasurableSpace.comap emb (inferInstance : MeasurableSpace ℝ) =
        (inferInstance : MeasurableSpace F) := by
      rw [(inferInstance : BorelSpace F).measurable_eq,
        (inferInstance : BorelSpace ℝ).measurable_eq]
      have hind : Topology.IsInducing emb :=
        (Isometry.of_dist_eq (f := emb) fun _ _ ↦ rfl).isUniformInducing.isInducing
      rw [hind.eq_induced]; exact (borel_comap (f := emb)).symm
    obtain ⟨t, ht, rfl⟩ : @MeasurableSet F (MeasurableSpace.comap emb inferInstance) s := by
      rwa [hmeas_top]
    rw [Set.image_preimage_eq_inter_range]; exact ht.nullMeasurableSet.inter hrange_nm
  refine ⟨?_, ?_⟩
  · rw [Metric.totallyBounded_iff]
    intro ε hε
    obtain ⟨t, ht_fin, hcov⟩ :=
      Metric.totallyBounded_iff.mp totallyBounded_univ_Icc (ε / 2) (half_pos hε)
    classical
    let pick : t → Set F := fun y ↦
      if h : ∃ z : F, dist z.1 y.1 < ε / 2 then {Classical.choose h} else ∅
    have _ : Finite t := ht_fin.to_subtype
    refine ⟨⋃ y : t, pick y, Set.finite_iUnion fun y ↦ by dsimp only [pick]; split_ifs <;> simp, ?_⟩
    intro x _
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ x.1))
    have hne : ∃ z : F, dist z.1 y < ε / 2 := ⟨x, Metric.mem_ball.mp hxy⟩
    refine Set.mem_iUnion₂.mpr
      ⟨Classical.choose hne, Set.mem_iUnion.mpr ⟨⟨y, hy⟩, by simp [pick, hne]⟩,
        Metric.mem_ball.mpr ?_⟩
    have hz : dist y (Classical.choose hne).1 < ε / 2 := by
      rw [dist_comm]; exact Classical.choose_spec hne
    rw [Subtype.dist_eq]
    linarith [Metric.mem_ball.mp hxy, dist_triangle x.1 y (Classical.choose hne).1]
  · rw [isOpenBallAhlforsRegularWith_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, fun x r hr hr1 ↦ ?_⟩
    rw [Measure.comap_apply₀ emb volume hemb_inj hemb_nm
      Metric.isOpen_ball.measurableSet.nullMeasurableSet, Real.rpow_one]
    have hball_eq : emb '' Metric.ball x r =
        (Set.Ioo (emb x - r) (emb x + r) ∩ Set.Icc 0 1) \ (Subtype.val '' B) := by
      ext y
      simp only [Set.mem_image, Metric.mem_ball, emb, Set.mem_sdiff, Set.mem_inter_iff,
        Set.mem_Ioo, Set.mem_Icc, Subtype.exists]
      refine ⟨fun ⟨⟨⟨z, hz⟩, hzB⟩, hdist, h⟩ ↦ ?_, fun ⟨⟨⟨h1, h2⟩, hy⟩, hnotB⟩ ↦ ?_⟩
      · subst h
        rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, abs_sub_lt_iff] at hdist
        exact ⟨⟨⟨by linarith, by linarith⟩, hz⟩,
          fun ⟨_, _, hwB, hwy⟩ ↦ hzB (by convert hwB using 1; exact Subtype.ext hwy.symm)⟩
      · refine ⟨⟨⟨y, hy⟩, fun hB ↦ hnotB ⟨y, hy, hB, rfl⟩⟩, ?_, rfl⟩
        rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, abs_sub_lt_iff]
        exact ⟨by linarith, by linarith⟩
    rw [hball_eq, measure_sdiff_null hvol_B]
    have hlow := isOpenBallAhlforsRegularWith_unitInterval.le_measure_ball x.1 hr hr1
    have hup := isOpenBallAhlforsRegularWith_unitInterval.measure_ball_le x.1 hr hr1
    rw [unitInterval.volume_apply, val_image_ball_Icc, Real.rpow_one] at hlow hup
    exact ⟨hlow, hup⟩

/-- **Counterexample to Erratum 8**: omitting `CompleteSpace` / `CompactSpace` breaks both the
non-eventual and eventual Hausdorff dimension formulas. Removing the Lebesgue-null non-rational
part of `eventuallyLiminfApproxSet` from `[0, 1]` yields a nonempty totally bounded open-ball
Ahlfors `(1, 2)`-regular metric space `F` with an abstract rational system, constant
`growthRatio = 2`, `cumLogRatio → 1`, `τ = 3 / 2 ∈ (1, 2)`, nonempty `liminfApproxSet`, and
positive formula value `1 / 3`, yet `dimH (eventuallyLiminfApproxSet ...) = 0`. -/
theorem erratum_missing_completeness_counterexample :
    ∃ (F : Type) (_ : MetricSpace F) (_ : MeasurableSpace F) (_ : BorelSpace F)
      (μ : Measure F) (P : Unit → ℕ+ → Set F),
      Nonempty F ∧
      TotallyBounded (Set.univ : Set F) ∧
      IsOpenBallAhlforsRegularWith μ 1 2 1 ∧
      IsAbstractRationalSystem (fun q : ℕ+ ↦ ((q : ℕ) : ℝ)) (P ()) ∧
      (∀ j, growthRatio (fun k ↦ ((erratum8Seq k : ℕ) : ℝ)) j = 2) ∧
      Tendsto (cumLogRatio (fun k ↦ ((erratum8Seq k : ℕ) : ℝ))) atTop (𝓝 1) ∧
      (liminfApproxSet (fun q : ℕ+ ↦ ((q : ℕ) : ℝ)) P erratum8Seq (fun _ ↦ 3 / 2)).Nonempty ∧
      liminfDimFormula (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ 3 / 2) 1 = 1 / 3 ∧
      dimH (eventuallyLiminfApproxSet (fun q : ℕ+ ↦ ((q : ℕ) : ℝ)) P erratum8Seq
        (fun _ ↦ 3 / 2)) = 0 ∧
      dimH (eventuallyLiminfApproxSet (fun q : ℕ+ ↦ ((q : ℕ) : ℝ)) P erratum8Seq
        (fun _ ↦ 3 / 2)) <
        ENNReal.ofReal (liminfDimFormula (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ 3 / 2) 1) := by
  let β : ℕ+ → ℝ := fun q ↦ ((q : ℕ) : ℝ)
  let P0 : Unit → ℕ+ → Set (Set.Icc (0 : ℝ) 1) := fun _ q ↦ unitIntervalRatGrid q
  let τ : Unit → ℝ := fun _ ↦ 3 / 2
  let E_pi : Set (Unit → Set.Icc (0 : ℝ) 1) := eventuallyLiminfApproxSet β P0 erratum8Seq τ
  let E : Set (Set.Icc (0 : ℝ) 1) := (fun x : Unit → Set.Icc (0 : ℝ) 1 ↦ x ()) '' E_pi
  let Q_all : Set (Set.Icc (0 : ℝ) 1) := ⋃ q : ℕ+, unitIntervalRatGrid q
  let B : Set (Set.Icc (0 : ℝ) 1) := E \ Q_all
  let F : Type := {x : Set.Icc (0 : ℝ) 1 // x ∉ B}
  have hsys0 : IsAbstractRationalSystem β (P0 ()) :=
    ⟨fun q ↦ Nat.cast_pos.mpr q.pos, fun q ↦ isMaximalSeparatedSet_unitIntervalRatGrid q.pos⟩
  have hdim_Epi : dimH E_pi ≤ ENNReal.ofReal (1 / 3) := by
    have hup := dimH_eventuallyLiminfApproxSet_le
      (F := fun _ : Unit ↦ Set.Icc (0 : ℝ) 1)
      (fun _ ↦ totallyBounded_univ_Icc)
      (μ := fun _ ↦ (volume : Measure unitInterval)) (δ := fun _ ↦ 1) (C := fun _ ↦ 2)
      (r₀ := fun _ ↦ 1) (fun _ ↦ isOpenBallAhlforsRegularWith_unitInterval)
      (β := β) (P := P0) (S := erratum8Seq) (τ := τ) (h := 2)
      (fun j ↦ hsys0.beta_pos (erratum8Seq j))
      (Filter.Eventually.of_forall fun j ↦ by
        simp only [β, erratum8Seq, PNat.mk_coe, Nat.cast_pow, Nat.cast_ofNat]
        exact one_lt_pow₀ one_lt_two (by positivity : 2 ^ j ≠ 0))
      (Filter.Eventually.of_forall fun j _ ↦ hsys0.isSeparatedBy (erratum8Seq j))
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
      (fun h' hh' _ ↦ Filter.Eventually.of_forall fun j ↦
        hh'.le.trans (erratum8_growthRatio j).ge)
    have hlim : Filter.limsup (cumLogRatio (β ∘ erratum8Seq)) atTop = 1 :=
      erratum8_cumLogRatio.limsup_eq
    have hform : liminfDimFormula (fun _ : Unit ↦ (1 : ℝ)) τ 1 = 1 / 3 := by
      rw [liminfDimFormula_unique]; norm_num [τ]
    rwa [hlim, hform] at hup
  have hval_lip : LipschitzWith 1 (fun x : Unit → Set.Icc (0 : ℝ) 1 ↦ (x () : ℝ)) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul, ← Subtype.dist_eq]
      exact dist_le_pi_dist x y ()
  have hdim_valE : dimH (Subtype.val '' E) ≤ ENNReal.ofReal (1 / 3) := by
    have heq : Subtype.val '' E = (fun x : Unit → Set.Icc (0 : ℝ) 1 ↦ (x () : ℝ)) '' E_pi := by
      ext y; simp [E]
    rw [heq]
    exact (hval_lip.dimH_image_le E_pi).trans hdim_Epi
  have hvol_E : volume (Subtype.val '' E) = 0 := by
    have hlt : dimH (Subtype.val '' E) < ((1 : ℝ≥0) : ℝ≥0∞) := by
      refine hdim_valE.trans_lt ?_
      rw [ENNReal.coe_one, ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
    have hH1 : μH[((1 : ℝ≥0) : ℝ)] (Subtype.val '' E) = 0 := hausdorffMeasure_of_dimH_lt hlt
    simpa only [NNReal.coe_one, hausdorffMeasure_real] using hH1
  have hvol_B : volume (Subtype.val '' B) = 0 :=
    measure_mono_null (Set.image_mono Set.sdiff_subset) hvol_E
  obtain ⟨hTB, hμ_reg⟩ := punctured_Icc_regular_and_totallyBounded hvol_B
  have hQ_notB : ∀ (q : ℕ+) (p : Set.Icc (0 : ℝ) 1), p ∈ unitIntervalRatGrid q → p ∉ B :=
    fun q p hp hB ↦ hB.2 (Set.mem_iUnion.mpr ⟨q, hp⟩)
  let P : Unit → ℕ+ → Set F := fun _ q ↦ {x : F | x.1 ∈ unitIntervalRatGrid q}
  have hsys : IsAbstractRationalSystem β (P ()) :=
    ⟨fun q ↦ hsys0.beta_pos q, fun q ↦
      ⟨fun _ hx _ hy hne ↦ hsys0.isSeparatedBy q hx hy fun h ↦ hne (Subtype.ext h),
        fun x ↦ let ⟨p, hp, hd⟩ := (hsys0.isMaximalSeparatedSet q).2 x.1
          ⟨⟨p, hQ_notB q p hp⟩, hp, hd⟩⟩⟩
  let x0 : F := ⟨⟨0, le_rfl, zero_le_one⟩,
    hQ_notB 1 ⟨0, le_rfl, zero_le_one⟩ (mem_unitIntervalRatGrid_iff.mpr ⟨0, by simp⟩)⟩
  have hne_liminf : (liminfApproxSet β P erratum8Seq τ).Nonempty :=
    ⟨fun _ ↦ x0, mem_liminfApproxSet_iff.mpr fun j ↦ mem_prodLayer_iff.mpr fun _ ↦
      mem_coordLayer_iff.mpr ⟨x0, mem_unitIntervalRatGrid_iff.mpr ⟨0, by simp [x0]⟩, by
        rw [dist_self]; exact Real.rpow_pos_of_pos (hsys.beta_pos (erratum8Seq j)) _⟩⟩
  have hsub_countable : eventuallyLiminfApproxSet β P erratum8Seq τ ⊆
      {x : Unit → F | (x ()).1 ∈ Q_all} := fun x hx ↦ by
    have hmem_Epi : (fun u : Unit ↦ (x u).1) ∈ E_pi :=
      (mem_eventuallyLiminfApproxSet_iff.mp hx).mono fun j hj ↦ mem_prodLayer_iff.mpr fun i ↦
        let ⟨p, hp, hd⟩ := mem_coordLayer_iff.mp ((mem_prodLayer_iff.mp hj) i)
        mem_coordLayer_iff.mpr ⟨p.1, hp, hd⟩
    by_contra hnotQ; exact (x ()).2 ⟨⟨fun u ↦ (x u).1, hmem_Epi, rfl⟩, hnotQ⟩
  have hQ_count : Q_all.Countable := Set.countable_iUnion fun q ↦
    (finite_of_isSeparatedBy_totallyBounded (hsys0.isSeparatedBy q)
      (inv_pos.mpr (hsys0.beta_pos q)) totallyBounded_univ_Icc).countable
  have hdim_zero : dimH (eventuallyLiminfApproxSet β P erratum8Seq τ) = 0 :=
    dimH_countable ((hQ_count.preimage fun x y h ↦
      funext fun u ↦ Subtype.ext (by cases u; exact h)).mono hsub_countable)
  have hform : liminfDimFormula (fun _ : Unit ↦ (1 : ℝ)) τ 1 = 1 / 3 := by
    rw [liminfDimFormula_unique]; norm_num [τ]
  refine ⟨F, inferInstance, inferInstance, inferInstance,
    (volume : Measure ℝ).comap (fun x : F ↦ (x.1 : ℝ)), P, ⟨x0⟩, hTB, hμ_reg, hsys,
    erratum8_growthRatio, erratum8_cumLogRatio, hne_liminf, hform, hdim_zero, ?_⟩
  rw [hdim_zero, hform]; exact ENNReal.ofReal_pos.mpr (by norm_num)

end Erratum8

end Papers.arxiv_2309_13338
