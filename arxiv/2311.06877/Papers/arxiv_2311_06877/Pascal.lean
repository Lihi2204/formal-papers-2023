module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng-Yan Guo, Ze-Yu Tao, Ze-Chun Hu, "A
   study on the negative binomial distribution motivated by Chv\'atal's theorem",
   arXiv:2311.06877, https://arxiv.org/abs/2311.06877. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zheng-Yan Guo, Ze-Yu Tao, and Ze-Chun Hu,
"A study on the negative binomial distribution motivated by Chvátal's theorem",
arXiv:2311.06877 (v1), https://arxiv.org/abs/2311.06877.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2311.06877/README.md.
-/

public import TauCeti.Probability.Distributions.NegativeBinomial.Basic

import TauCeti.Probability.Distributions.NegativeBinomial.Transforms

/-!
# The Pascal Distribution and Binomial-Coefficient Representations

This module formalizes the generalized binomial-coefficient representations for the probability
mass function and cumulative mean-tail probability of the negative binomial distribution, together
with the explicit definition and properties of the Pascal distribution $B^*(r, p)$ supported on
$\{r, r + 1, \dots\}$ and its translation relation $NB(r, p) + r = B^*(r, p)$.

## Main declarations

- `Papers.arxiv_2311_06877.negativeBinomialMeasure_real_singleton_eq_choose_neg`: negative binomial
  point mass expressed via `Ring.choose (-r) l`.
- `Papers.arxiv_2311_06877.negativeBinomialMeasure_real_singleton_eq_choose_add_sub_one`: negative
  binomial point mass expressed via `Ring.choose (r + l - 1) l`.
- `Papers.arxiv_2311_06877.negativeBinomialMeasure_real_le_eq_sum_choose`: finite generalized
  binomial-coefficient sum formula for the cumulative probability at the mean `r(1 - p) / p`.
- `Papers.arxiv_2311_06877.pascalWeightReal`: real probability mass weight of the Pascal
  distribution $B^*(r, p)$ at $j \in \mathbb{N}$, with
  `Papers.arxiv_2311_06877.pascalWeightReal_def`,
  `Papers.arxiv_2311_06877.pascalWeightReal_zero_left`,
  `Papers.arxiv_2311_06877.pascalWeightReal_of_lt`,
  `Papers.arxiv_2311_06877.pascalWeightReal_of_le`, and
  `Papers.arxiv_2311_06877.pascalWeightReal_add`.
- `Papers.arxiv_2311_06877.pascalWeight`: extended nonnegative real Pascal weight, with
  `Papers.arxiv_2311_06877.pascalWeight_def`.
- `Papers.arxiv_2311_06877.pascalMeasure`: explicit Pascal probability measure on $\mathbb{N}$ for
  integer shape $r > 0$ and success probability $0 < p \le 1$, with
  `Papers.arxiv_2311_06877.pascalMeasure_def`,
  `Papers.arxiv_2311_06877.pascalMeasure_eq_zero_of_invalid`,
  `Papers.arxiv_2311_06877.pascalMeasure_singleton`,
  `Papers.arxiv_2311_06877.pascalMeasure_real_singleton`, and
  `Papers.arxiv_2311_06877.pascalMeasure_eq_dirac_of_eq_one`.
- `Papers.arxiv_2311_06877.map_add_negativeBinomialMeasure_eq_pascalMeasure`: pushforward of
  `negativeBinomialMeasure r p` along `(· + r)` equals `pascalMeasure r p`.
- `Papers.arxiv_2311_06877.isProbabilityMeasure_pascalMeasure`: `pascalMeasure r p` is a
  probability measure for $0 < r$ and $0 < p \le 1$.
- `Papers.arxiv_2311_06877.hasLaw_pascalMeasure_of_hasLaw_negativeBinomialMeasure`: if $X$ has law
  `negativeBinomialMeasure r p`, then $X + r$ has law `pascalMeasure r p`.
- `Papers.arxiv_2311_06877.integral_id_map_cast_pascalMeasure` and
  `Papers.arxiv_2311_06877.integral_of_hasLaw_pascalMeasure`: the expectation of $B^*(r, p)$ is
  $r / p$.
- `Papers.arxiv_2311_06877.negativeBinomialMeasure_real_add_le_eq` and
  `Papers.arxiv_2311_06877.negativeBinomialMeasure_real_le_mean_eq_pascalMeasure_real_le_mean`:
  equivalence of the cumulative probabilities at the mean for $NB(r, p)$, $NB(r, p) + r$, and
  $B^*(r, p)$.

## Source correspondence

- `arXiv:2311.06877v1`, Section 1, lines 84–94 (Pascal distribution $B^*(r, p)$ and expectation
  $r / p$): `pascalWeightReal`, `pascalWeight`, `pascalMeasure`,
  `integral_id_map_cast_pascalMeasure`, `integral_of_hasLaw_pascalMeasure`.
- `arXiv:2311.06877v1`, Section 1, equation `(1.2)` (`\label{1.1-b}`, lines 102–106):
  `negativeBinomialMeasure_real_singleton_eq_choose_neg`,
  `negativeBinomialMeasure_real_singleton_eq_choose_add_sub_one`.
- `arXiv:2311.06877v1`, Section 1, Remark 1.2 (lines 118–124):
  `map_add_negativeBinomialMeasure_eq_pascalMeasure`,
  `hasLaw_pascalMeasure_of_hasLaw_negativeBinomialMeasure`,
  `negativeBinomialMeasure_real_add_le_eq`,
  `negativeBinomialMeasure_real_le_mean_eq_pascalMeasure_real_le_mean`.
- `arXiv:2311.06877v1`, Section 2, equation `(2.14)` (`\label{2.15}`, lines 335–337):
  `negativeBinomialMeasure_real_le_eq_sum_choose`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2311_06877

/-! ### Negative binomial binomial-coefficient representations -/

/-- For positive real shape `r` and success probability `0 < p ≤ 1`, the point mass of the
negative binomial distribution at `l` equals `Ring.choose (-r) l * p ^ r * (-(1 - p)) ^ l`. -/
theorem negativeBinomialMeasure_real_singleton_eq_choose_neg {r p : ℝ} (hr : 0 < r) (hp : 0 < p)
    (hp1 : p ≤ 1) (l : ℕ) :
    (negativeBinomialMeasure r p).real {l} =
      Ring.choose (-r) l * p ^ r * (-(1 - p)) ^ l := by
  rw [negativeBinomialMeasure_real_singleton hr.le hp hp1,
    negativeBinomialWeightReal_eq_coeff hr.le, Real.rpow_eq_pow, Ring.choose_neg']
  have hsign : (Int.negOnePow l • Ring.multichoose r l : ℝ) =
      ((-1 : ℝ) ^ l) * Ring.multichoose r l := by
    rw [Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast]
  rw [hsign, neg_eq_neg_one_mul (1 - p), mul_pow]
  have hsq : ((-1 : ℝ) ^ l) * ((-1 : ℝ) ^ l) = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    Ring.multichoose r l * p ^ r * (1 - p) ^ l
      = ((-1 : ℝ) ^ l * (-1 : ℝ) ^ l) * (Ring.multichoose r l * p ^ r * (1 - p) ^ l) := by
          rw [hsq, one_mul]
    _ = (-1 : ℝ) ^ l * Ring.multichoose r l * p ^ r * ((-1 : ℝ) ^ l * (1 - p) ^ l) := by ring

/-- For positive real shape `r` and success probability `0 < p ≤ 1`, the point mass of the
negative binomial distribution at `l` equals `Ring.choose (r + l - 1) l * p ^ r * (1 - p) ^ l`. -/
theorem negativeBinomialMeasure_real_singleton_eq_choose_add_sub_one {r p : ℝ} (hr : 0 < r)
    (hp : 0 < p) (hp1 : p ≤ 1) (l : ℕ) :
    (negativeBinomialMeasure r p).real {l} =
      Ring.choose (r + (l : ℝ) - 1) l * p ^ r * (1 - p) ^ l := by
  rw [negativeBinomialMeasure_real_singleton hr.le hp hp1,
    negativeBinomialWeightReal_eq_coeff hr.le, Real.rpow_eq_pow, Ring.multichoose_eq]

/-- For positive real shape `r` and success probability `0 < p ≤ 1`, the probability that a
negative binomial random variable is at most its mean `r * (1 - p) / p` equals the finite sum of
`Ring.choose (k + r - 1) k * p ^ r * (1 - p) ^ k` for `0 ≤ k ≤ ⌊r * (1 - p) / p⌋₊`. -/
theorem negativeBinomialMeasure_real_le_eq_sum_choose {r p : ℝ} (hr : 0 < r) (hp : 0 < p)
    (hp1 : p ≤ 1) :
    (negativeBinomialMeasure r p).real {k : ℕ | (k : ℝ) ≤ r * (1 - p) / p} =
      ∑ k ∈ Finset.range (⌊r * (1 - p) / p⌋₊ + 1),
        Ring.choose ((k : ℝ) + r - 1) k * p ^ r * (1 - p) ^ k := by
  let _ := isProbabilityMeasure_negativeBinomialMeasure hr.le hp hp1
  have hmean_nonneg : 0 ≤ r * (1 - p) / p :=
    div_nonneg (mul_nonneg hr.le (sub_nonneg.mpr hp1)) hp.le
  have hset : {k : ℕ | (k : ℝ) ≤ r * (1 - p) / p} =
      (Finset.range (⌊r * (1 - p) / p⌋₊ + 1) : Set ℕ) := by
    ext k
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff,
      Nat.le_floor_iff hmean_nonneg]
  rw [hset, ← sum_measureReal_singleton]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [negativeBinomialMeasure_real_singleton_eq_choose_add_sub_one hr hp hp1, add_comm r (k : ℝ)]

/-! ### Explicit Pascal distribution $B^*(r, p)$ -/

/-- The real probability mass weight of the Pascal distribution with integer shape `r` and success
probability `p` at trial count `j`, equal to `((j - 1).choose (r - 1)) * (1 - p) ^ (j - r) * p ^ r`
for `0 < r ≤ j` and `0` otherwise. -/
noncomputable def pascalWeightReal (r : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  if 0 < r ∧ r ≤ j then ((j - 1).choose (r - 1) : ℝ) * (1 - p) ^ (j - r) * p ^ r else 0

/-- Defining equation for `pascalWeightReal`. -/
theorem pascalWeightReal_def (r : ℕ) (p : ℝ) (j : ℕ) :
    pascalWeightReal r p j =
      if 0 < r ∧ r ≤ j then ((j - 1).choose (r - 1) : ℝ) * (1 - p) ^ (j - r) * p ^ r else 0 :=
  (rfl)

/-- At shape parameter zero, every real Pascal weight is zero. -/
@[simp, grind =]
theorem pascalWeightReal_zero_left (p : ℝ) (j : ℕ) : pascalWeightReal 0 p j = 0 := by
  simp [pascalWeightReal]

/-- Below the threshold `r`, the real Pascal weight vanishes. -/
@[simp, grind =]
theorem pascalWeightReal_of_lt {r j : ℕ} (p : ℝ) (h : j < r) : pascalWeightReal r p j = 0 := by
  rw [pascalWeightReal, ite_eq_right]
  omega

/-- For positive integer shape `r` and `r ≤ j`, the real Pascal weight takes its binomial-mass
form. -/
theorem pascalWeightReal_of_le {r j : ℕ} (p : ℝ) (hr : 0 < r) (hrj : r ≤ j) :
    pascalWeightReal r p j = ((j - 1).choose (r - 1) : ℝ) * (1 - p) ^ (j - r) * p ^ r := by
  rw [pascalWeightReal, ite_eq_left ⟨hr, hrj⟩]

/-- Evaluating the real Pascal weight at `k + r` for positive `r` gives the shifted binomial mass
`((k + r - 1).choose (r - 1)) * (1 - p) ^ k * p ^ r`. -/
theorem pascalWeightReal_add (r : ℕ) (p : ℝ) (k : ℕ) (hr : 0 < r) :
    pascalWeightReal r p (k + r) =
      ((k + r - 1).choose (r - 1) : ℝ) * (1 - p) ^ k * p ^ r := by
  rw [pascalWeightReal_of_le p hr (Nat.le_add_left r k), Nat.add_sub_cancel]

private lemma pascalWeightReal_nonneg {r : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (j : ℕ) :
    0 ≤ pascalWeightReal r p j := by
  rw [pascalWeightReal]
  split_ifs with h
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr hp1) _))
      (pow_nonneg hp _)
  · exact le_rfl

/-- The `ℝ≥0∞`-valued probability mass weight of the Pascal distribution at `j`. -/
noncomputable def pascalWeight (r : ℕ) (p : ℝ) (j : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (pascalWeightReal r p j)

/-- Defining equation for `pascalWeight`. -/
theorem pascalWeight_def (r : ℕ) (p : ℝ) (j : ℕ) :
    pascalWeight r p j = ENNReal.ofReal (pascalWeightReal r p j) :=
  (rfl)

/-- The Pascal distribution $B^*(r, p)$ on `ℕ` with positive integer shape `r` and success
probability `0 < p ≤ 1`, defined explicitly as the weighted sum of Dirac masses supported on
`{r, r + 1, …}` and totalized to the zero measure outside `0 < r ∧ 0 < p ∧ p ≤ 1`. -/
noncomputable def pascalMeasure (r : ℕ) (p : ℝ) : Measure ℕ :=
  if 0 < r ∧ 0 < p ∧ p ≤ 1 then
    Measure.sum (fun j ↦ pascalWeight r p j • Measure.dirac j)
  else 0

/-- Defining equation for `pascalMeasure`. -/
theorem pascalMeasure_def (r : ℕ) (p : ℝ) :
    pascalMeasure r p =
      if 0 < r ∧ 0 < p ∧ p ≤ 1 then
        Measure.sum (fun j ↦ pascalWeight r p j • Measure.dirac j)
      else 0 :=
  (rfl)

/-- Outside the valid parameter range `0 < r ∧ 0 < p ∧ p ≤ 1`, `pascalMeasure r p` is the zero
measure. -/
@[simp]
theorem pascalMeasure_eq_zero_of_invalid {r : ℕ} {p : ℝ} (h : ¬ (0 < r ∧ 0 < p ∧ p ≤ 1)) :
    pascalMeasure r p = 0 := by
  rw [pascalMeasure, ite_eq_right h]

/-- In the valid parameter range, the singleton mass of `pascalMeasure r p` at `j` is
`pascalWeight r p j`. -/
@[simp]
theorem pascalMeasure_singleton {r : ℕ} {p : ℝ} (hr : 0 < r) (hp : 0 < p) (hp1 : p ≤ 1) (j : ℕ) :
    pascalMeasure r p {j} = pascalWeight r p j := by
  rw [pascalMeasure, ite_eq_left ⟨hr, hp, hp1⟩]
  exact Measure.sum_smul_dirac_singleton

/-- In the valid parameter range, the real singleton mass of `pascalMeasure r p` at `j` is
`pascalWeightReal r p j`. -/
@[simp]
theorem pascalMeasure_real_singleton {r : ℕ} {p : ℝ} (hr : 0 < r) (hp : 0 < p) (hp1 : p ≤ 1)
    (j : ℕ) : (pascalMeasure r p).real {j} = pascalWeightReal r p j := by
  rw [measureReal_def, pascalMeasure_singleton hr hp hp1, pascalWeight,
    ENNReal.toReal_ofReal (pascalWeightReal_nonneg hp.le hp1 j)]

/-- At unit success probability `p = 1`, the Pascal distribution with positive integer shape `r` is
the Dirac measure at `r`. -/
@[simp]
theorem pascalMeasure_eq_dirac_of_eq_one {r : ℕ} (hr : 0 < r) :
    pascalMeasure r 1 = Measure.dirac r := by
  rw [pascalMeasure, ite_eq_left ⟨hr, zero_lt_one, le_rfl⟩,
    ← Measure.sum_smul_dirac (Measure.dirac r)]
  congr 1
  funext j
  by_cases hj : j = r
  · subst hj
    simp [pascalWeight, pascalWeightReal_of_le 1 hr le_rfl]
  · have hdirac : (Measure.dirac r : Measure ℕ) {j} = 0 := by simp [hj]
    rw [hdirac]
    by_cases hlt : j < r
    · simp [pascalWeight, pascalWeightReal_of_lt 1 hlt]
    · have hrj : r < j := lt_of_le_of_ne (Nat.not_lt.mp hlt) (Ne.symm hj)
      have hsub : j - r ≠ 0 := Nat.sub_ne_zero_of_lt hrj
      simp [pascalWeight, pascalWeightReal_of_le 1 hr hrj.le, zero_pow hsub]

/-! ### Translation relation with the negative binomial distribution and expectation -/

/-- Shifting a negative binomial law with positive integer shape `r` and success probability
`0 < p ≤ 1` by `r` yields the Pascal distribution `pascalMeasure r p`. -/
theorem map_add_negativeBinomialMeasure_eq_pascalMeasure {r : ℕ} {p : ℝ} (hr : 0 < r) (hp : 0 < p)
    (hp1 : p ≤ 1) :
    (negativeBinomialMeasure (r : ℝ) p).map (· + r) = pascalMeasure r p := by
  have hrR : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  let _ : IsProbabilityMeasure (negativeBinomialMeasure (r : ℝ) p) :=
    isProbabilityMeasure_negativeBinomialMeasure hrR.le hp hp1
  refine Measure.ext_of_singleton fun j ↦ ?_
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton j),
    pascalMeasure_singleton hr hp hp1]
  by_cases hlt : j < r
  · have hpre : (fun k : ℕ ↦ k + r) ⁻¹' {j} = ∅ := by
      ext k
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      omega
    rw [hpre, measure_empty, pascalWeight, pascalWeightReal_of_lt p hlt, ENNReal.ofReal_zero]
  · have hrj : r ≤ j := Nat.not_lt.mp hlt
    have hpre : (fun k : ℕ ↦ k + r) ⁻¹' {j} = {j - r} := by
      ext k
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      omega
    rw [hpre, ← ENNReal.ofReal_toReal (measure_ne_top (negativeBinomialMeasure (r : ℝ) p) _),
      ← measureReal_def,
      negativeBinomialMeasure_real_singleton_eq_choose_add_sub_one hrR hp hp1 (j - r),
      pascalWeight]
    congr 1
    have hcast : (r : ℝ) + ((j - r : ℕ) : ℝ) - 1 = ((j - 1 : ℕ) : ℝ) := by
      have hj1 : 1 ≤ j := le_trans hr hrj
      rw [Nat.cast_sub hrj, Nat.cast_sub hj1]
      ring
    have hchoose : (j - 1).choose (j - r) = (j - 1).choose (r - 1) := by
      have hsub : j - 1 - (r - 1) = j - r := by omega
      rw [← hsub]
      exact Nat.choose_symm (by omega)
    rw [hcast, Ring.choose_natCast, hchoose, Real.rpow_natCast, pascalWeightReal_of_le p hr hrj]
    ring

/-- For positive integer shape `r` and success probability `0 < p ≤ 1`, `pascalMeasure r p` is a
probability measure. -/
theorem isProbabilityMeasure_pascalMeasure {r : ℕ} {p : ℝ} (hr : 0 < r) (hp : 0 < p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (pascalMeasure r p) := by
  rw [← map_add_negativeBinomialMeasure_eq_pascalMeasure hr hp hp1]
  let _ : IsProbabilityMeasure (negativeBinomialMeasure (r : ℝ) p) :=
    isProbabilityMeasure_negativeBinomialMeasure (Nat.cast_nonneg r) hp hp1
  infer_instance

/-- If a natural-valued random variable `X` has negative binomial law with positive integer shape
`r` and success probability `0 < p ≤ 1`, then `X + r` has Pascal law `pascalMeasure r p`. -/
theorem hasLaw_pascalMeasure_of_hasLaw_negativeBinomialMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {r : ℕ} {p : ℝ}
    (hX : HasLaw X (negativeBinomialMeasure (r : ℝ) p) P) (hr : 0 < r) (hp : 0 < p) (hp1 : p ≤ 1) :
    HasLaw (fun ω ↦ X ω + r) (pascalMeasure r p) P where
  aemeasurable := hX.aemeasurable.add_const r
  map_eq := by
    have hcomp : (fun ω ↦ X ω + r) = (fun k : ℕ ↦ k + r) ∘ X := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hX.aemeasurable, hX.map_eq,
      map_add_negativeBinomialMeasure_eq_pascalMeasure hr hp hp1]

/-- The mean of the real cast of `pascalMeasure r p` for positive integer shape `r` and success
probability `0 < p ≤ 1` is `r / p`. -/
theorem integral_id_map_cast_pascalMeasure {r : ℕ} {p : ℝ} (hr : 0 < r) (hp : 0 < p) (hp1 : p ≤ 1) :
    ∫ x, x ∂((pascalMeasure r p).map (Nat.cast : ℕ → ℝ)) = (r : ℝ) / p := by
  let μ := (negativeBinomialMeasure (r : ℝ) p).map (Nat.cast : ℕ → ℝ)
  let _ : IsProbabilityMeasure (negativeBinomialMeasure (r : ℝ) p) :=
    isProbabilityMeasure_negativeBinomialMeasure (Nat.cast_nonneg r) hp hp1
  let _ : IsProbabilityMeasure μ := inferInstance
  have hint : Integrable (fun x : ℝ ↦ x) μ :=
    (memLp_id_map_cast_negativeBinomialMeasure 1).integrable le_rfl
  rw [← map_add_negativeBinomialMeasure_eq_pascalMeasure hr hp hp1,
    Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp : ((Nat.cast : ℕ → ℝ) ∘ fun k : ℕ ↦ k + r) =
      (fun x : ℝ ↦ x + (r : ℝ)) ∘ (Nat.cast : ℕ → ℝ) := by
    funext k
    simp
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  change ∫ x, x + (r : ℝ) ∂μ = (r : ℝ) / p
  rw [integral_add hint (integrable_const (r : ℝ)), integral_const, probReal_univ, one_smul,
    integral_id_map_cast_negativeBinomialMeasure (Nat.cast_nonneg r) hp hp1]
  field_simp [hp.ne']
  ring

/-- A natural-valued random variable `Y` with Pascal law `pascalMeasure r p` (`0 < r`, `0 < p ≤ 1`)
has expectation `r / p`. -/
theorem integral_of_hasLaw_pascalMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℕ} {r : ℕ} {p : ℝ} (hY : HasLaw Y (pascalMeasure r p) P) (hr : 0 < r) (hp : 0 < p)
    (hp1 : p ≤ 1) :
    ∫ ω, (Y ω : ℝ) ∂P = (r : ℝ) / p := by
  have hYcast : HasLaw (fun ω ↦ (Y ω : ℝ)) ((pascalMeasure r p).map (Nat.cast : ℕ → ℝ)) P :=
    (hasLaw_map (by fun_prop : AEMeasurable (Nat.cast : ℕ → ℝ) (pascalMeasure r p))).fun_comp hY
  rw [hYcast.integral_eq, integral_id_map_cast_pascalMeasure hr hp hp1]

/-- For positive success probability `p`, the negative binomial event `{k | k ≤ r(1 - p) / p}`
coincides in real measure with the shifted event `{k | k + r ≤ r / p}`. -/
theorem negativeBinomialMeasure_real_add_le_eq {r : ℕ} {p : ℝ} (hp : 0 < p) :
    (negativeBinomialMeasure (r : ℝ) p).real {k : ℕ | (k : ℝ) ≤ (r : ℝ) * (1 - p) / p} =
      (negativeBinomialMeasure (r : ℝ) p).real {k : ℕ | ((k + r : ℕ) : ℝ) ≤ (r : ℝ) / p} := by
  congr 1
  ext k
  have hdiff : (r : ℝ) * (1 - p) / p = (r : ℝ) / p - (r : ℝ) := by
    field_simp [hp.ne']
  simp only [Set.mem_ofPred_eq, Nat.cast_add, hdiff]
  exact le_sub_iff_add_le

/-- For positive integer shape `r` and success probability `0 < p ≤ 1`, the probability that a
negative binomial random variable is at most its mean `r(1 - p) / p` equals the probability that a
Pascal random variable with parameters `(r, p)` is at most its mean `r / p`. -/
theorem negativeBinomialMeasure_real_le_mean_eq_pascalMeasure_real_le_mean {r : ℕ} {p : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hp1 : p ≤ 1) :
    (negativeBinomialMeasure (r : ℝ) p).real {k : ℕ | (k : ℝ) ≤ (r : ℝ) * (1 - p) / p} =
      (pascalMeasure r p).real {j : ℕ | (j : ℝ) ≤ (r : ℝ) / p} := by
  rw [negativeBinomialMeasure_real_add_le_eq hp,
    ← map_add_negativeBinomialMeasure_eq_pascalMeasure hr hp hp1,
    map_measureReal_apply (by fun_prop) .of_discrete]
  rfl

end Papers.arxiv_2311_06877

end
