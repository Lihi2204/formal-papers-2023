module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Robust Domination in
   Random Graphs", arXiv:2301.05386, https://arxiv.org/abs/2301.05386. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Appendix Estimates, Domination Threshold Scale, and Binary Entropy

This module formalizes the concentration, monotonicity, and elementary analytic estimates from the
appendix and preliminary sections of Ghurumuruhan Ganesan, *Robust Domination in Random Graphs*
(`arXiv:2301.05386`):

- **Two-sided multiplicative Chernoff bounds**: symmetric deviation bounds for finite sums of
  mutually independent `[0, 1]`-valued and `{0, 1}`-valued random variables, as well as for
  binomial random variables `HasLaw W Bin(n, p) P`.
- **Domination threshold scale `uFun` and binary entropy `binEnt`**: definitions, basic properties,
  the scaling identity `(1 - y) ^ (c * uFun n x y) = (n * x) ^ (-c)`, symmetry, and the `log 2`
  upper bound for `binEnt`.
- **Monotonicity of the diagonal scale `x ↦ uFun n x x`**: strict antitone behavior on
  `(lam / n, 1)` for `4 ≤ n` and `exp 1 < lam`.
- **Elementary logarithm and binomial bounds**: upper and lower estimates for `-log (1 - p)`,
  `-(1 - u) * log (1 - u) ≤ u`, and `n.choose k ≤ (n * exp 1 / k) ^ k`.

## Main declarations

- `Papers.arxiv_2301_05386.measureReal_abs_sum_sub_ge_le`,
  `Papers.arxiv_2301_05386.measureReal_abs_sum_sub_ge_le_of_bernoulli`,
  `Papers.arxiv_2301_05386.measureReal_abs_sub_mul_ge_le_of_hasLaw_binomial`: two-sided
  multiplicative Chernoff inequalities.
- `Papers.arxiv_2301_05386.uFun`, `Papers.arxiv_2301_05386.uFun_def`,
  `Papers.arxiv_2301_05386.uFun_nonneg`, `Papers.arxiv_2301_05386.uFun_pos`,
  `Papers.arxiv_2301_05386.one_sub_rpow_mul_uFun`: domination threshold scale `uFun`.
- `Papers.arxiv_2301_05386.binEnt`, `Papers.arxiv_2301_05386.binEnt_def`,
  `Papers.arxiv_2301_05386.binEnt_zero`, `Papers.arxiv_2301_05386.binEnt_one`,
  `Papers.arxiv_2301_05386.binEnt_symm`, `Papers.arxiv_2301_05386.binEnt_le_log_two`: binary
  entropy function in nats.
- `Papers.arxiv_2301_05386.strictAntiOn_uFun_diag`,
  `Papers.arxiv_2301_05386.uFun_diag_antitone`: monotonicity of `x ↦ uFun n x x`.
- `Papers.arxiv_2301_05386.le_neg_log_one_sub`,
  `Papers.arxiv_2301_05386.neg_log_one_sub_le_div`,
  `Papers.arxiv_2301_05386.neg_log_one_sub_le_two_mul`,
  `Papers.arxiv_2301_05386.choose_le_mul_exp_div_pow`,
  `Papers.arxiv_2301_05386.one_sub_mul_log_one_sub_le`: elementary logarithm and binomial bounds.

## Source correspondence

- `rob_dom_rev2.tex`:
  - Appendix, Standard Deviation Estimate (Eq. (A.1)):
    `measureReal_abs_sum_sub_ge_le`, `measureReal_abs_sum_sub_ge_le_of_bernoulli`,
    `measureReal_abs_sub_mul_ge_le_of_hasLaw_binomial`.
  - Section 2, definition of `u_n(x, y)` (Eq. (2.1)):
    `uFun`, `uFun_def`, `uFun_nonneg`, `uFun_pos`, `one_sub_rpow_mul_uFun`.
  - Appendix, Monotonicity of `u_n(x)` and binary entropy `H(x)` (Eq. (A.2)):
    `binEnt`, `binEnt_def`, `binEnt_symm`, `binEnt_le_log_two`, `strictAntiOn_uFun_diag`,
    `uFun_diag_antitone`.
  - Sections 2–3 and Appendix, elementary logarithm and binomial estimates:
    `le_neg_log_one_sub`, `neg_log_one_sub_le_div`, `neg_log_one_sub_le_two_mul`,
    `choose_le_mul_exp_div_pow`, `one_sub_mul_log_one_sub_le`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Real Set
open scoped ProbabilityTheory unitInterval

namespace Papers.arxiv_2301_05386

/-! ### Elementary logarithm and binomial bounds -/

section ElementaryBounds

/-- For `p < 1`, we have `p ≤ -Real.log (1 - p)`. -/
theorem le_neg_log_one_sub {p : ℝ} (hp : p < 1) : p ≤ -Real.log (1 - p) := by
  have hlog : Real.log (1 - p) ≤ (1 - p) - 1 := Real.log_le_sub_one_of_pos (sub_pos.mpr hp)
  linarith

/-- For `0 ≤ p < 1`, we have `-Real.log (1 - p) ≤ p / (1 - p)`. -/
theorem neg_log_one_sub_le_div {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    -Real.log (1 - p) ≤ p / (1 - p) := by
  let f : ℝ → ℝ := fun t ↦ t / (1 - t) + Real.log (1 - t)
  have hf_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt f (t / (1 - t) ^ 2) t := by
    intro t ht
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) t := by
      simpa using (hasDerivAt_id' t).const_sub 1
    have hquot : HasDerivAt (fun y : ℝ ↦ y / (1 - y)) (1 / (1 - t) ^ 2) t := by
      have hdiv := (hasDerivAt_id' t).div hsub h1t.ne'
      convert hdiv using 1
      field_simp [h1t.ne']
      ring
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) (-1 / (1 - t)) t := by
      have h := hsub.log h1t.ne'
      convert h using 1
    have hsum := hquot.add hlog
    convert hsum using 1
    field_simp [h1t.ne']
    ring
  have hf_cont : ContinuousOn f (Set.Ico (0 : ℝ) 1) := fun t ht ↦
    (hf_deriv t ht).continuousAt.continuousWithinAt
  have hf_mono : StrictMonoOn f (Set.Ico (0 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) hf_cont ?_
    rw [interior_Ico]
    intro t ht
    rw [(hf_deriv t ⟨ht.1.le, ht.2⟩).deriv]
    exact div_pos ht.1 (sq_pos_of_pos (sub_pos.mpr ht.2))
  have hle : f 0 ≤ f p := hf_mono.monotoneOn ⟨le_rfl, zero_lt_one⟩ ⟨hp0, hp1⟩ hp0
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at hle
  dsimp only [f] at hle
  linarith

/-- For `0 ≤ p ≤ 1 / 2`, we have `-Real.log (1 - p) ≤ 2 * p`. -/
theorem neg_log_one_sub_le_two_mul {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    -Real.log (1 - p) ≤ 2 * p := by
  refine (neg_log_one_sub_le_div hp0 (by linarith)).trans ?_
  have hdiv : p / (1 - p) ≤ p / (1 / 2) :=
    div_le_div_of_nonneg_left hp0 (by positivity) (by linarith)
  linarith

/-- For `0 ≤ u < 1`, we have `-(1 - u) * Real.log (1 - u) ≤ u`. -/
theorem one_sub_mul_log_one_sub_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    -(1 - u) * Real.log (1 - u) ≤ u := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hmul : (1 - u) * (-Real.log (1 - u)) ≤ (1 - u) * (u / (1 - u)) :=
    mul_le_mul_of_nonneg_left (neg_log_one_sub_le_div hu0 hu1) h1u.le
  have hcancel : (1 - u) * (u / (1 - u)) = u := by
    field_simp [h1u.ne']
  linarith

/-- Upper bound `(n.choose k : ℝ) ≤ ((n : ℝ) * Real.exp 1 / (k : ℝ)) ^ k` for `1 ≤ k`. -/
theorem choose_le_mul_exp_div_pow (n k : ℕ) (hk : 1 ≤ k) :
    (n.choose k : ℝ) ≤ ((n : ℝ) * Real.exp 1 / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h1 : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := Nat.choose_le_pow_div k n
  have h2 : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
    Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
  have hexp : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    simp [← Real.exp_nat_mul]
  rw [hexp] at h2
  have hprod : ((n : ℝ) ^ k / (k : ℝ) ^ k) * ((k : ℝ) ^ k / (k.factorial : ℝ)) ≤
      ((n : ℝ) ^ k / (k : ℝ) ^ k) * (Real.exp 1) ^ k :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have hleft : (n : ℝ) ^ k / (k.factorial : ℝ) =
      ((n : ℝ) ^ k / (k : ℝ) ^ k) * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by
    field_simp [hk_pos.ne']
  have hright : ((n : ℝ) ^ k / (k : ℝ) ^ k) * (Real.exp 1) ^ k =
      ((n : ℝ) * Real.exp 1 / (k : ℝ)) ^ k := by
    rw [div_pow, mul_pow]
    ring
  linarith

end ElementaryBounds

/-! ### Two-sided multiplicative Chernoff bounds -/

section Chernoff

private lemma measureReal_abs_sub_ge_le_of_bounds {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {m η : ℝ} (hm : 0 ≤ m)
    (h_up : P.real {ω | (1 + η) * m ≤ Y ω} ≤ Real.exp (-m * η ^ 2 / 3))
    (h_lo : P.real {ω | Y ω ≤ (1 - η) * m} ≤ Real.exp (-m * η ^ 2 / 2)) :
    P.real {ω | η * m ≤ |Y ω - m|} ≤ 2 * Real.exp (-η ^ 2 / 4 * m) := by
  have hsub : {ω | η * m ≤ |Y ω - m|} ⊆
      {ω | (1 + η) * m ≤ Y ω} ∪ {ω | Y ω ≤ (1 - η) * m} := by
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    rcases le_abs.mp hω with hpos | hneg
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hmeas : P.real {ω | η * m ≤ |Y ω - m|} ≤
      P.real {ω | (1 + η) * m ≤ Y ω} + P.real {ω | Y ω ≤ (1 - η) * m} :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have hprod : 0 ≤ m * η ^ 2 := mul_nonneg hm (sq_nonneg η)
  have hexp_up : Real.exp (-m * η ^ 2 / 3) ≤ Real.exp (-η ^ 2 / 4 * m) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : -m * η ^ 2 / 3 = -(1 / 3 : ℝ) * (m * η ^ 2) := by ring
    have h2 : -η ^ 2 / 4 * m = -(1 / 4 : ℝ) * (m * η ^ 2) := by ring
    linarith
  have hexp_lo : Real.exp (-m * η ^ 2 / 2) ≤ Real.exp (-η ^ 2 / 4 * m) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : -m * η ^ 2 / 2 = -(1 / 2 : ℝ) * (m * η ^ 2) := by ring
    have h2 : -η ^ 2 / 4 * m = -(1 / 4 : ℝ) * (m * η ^ 2) := by ring
    linarith
  linarith

/-- Two-sided multiplicative Chernoff bound for finite sums of mutually independent `[0, 1]`-valued
random variables with relative tolerance `η ∈ [0, 1]`. -/
theorem measureReal_abs_sum_sub_ge_le
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ι → Ω → ℝ}
    (h_indep : ProbabilityTheory.iIndepFun X μ) {s : Finset ι}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    μ.real {ω | η * (∑ i ∈ s, μ[X i]) ≤ |(∑ i ∈ s, X i ω) - ∑ i ∈ s, μ[X i]|} ≤
      2 * Real.exp (-η ^ 2 / 4 * ∑ i ∈ s, μ[X i]) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hm : 0 ≤ ∑ i ∈ s, μ[X i] :=
    Finset.sum_nonneg fun i hi ↦ integral_nonneg_of_ae ((h01 i hi).mono fun _ hω ↦ hω.1)
  exact measureReal_abs_sub_ge_le_of_bounds hm
    (h_indep.measureReal_sum_ge_one_add_mul_le_exp_div_three hX h01 hη0 hη1)
    (h_indep.measureReal_sum_le_one_sub_mul_le_exp hX h01 hη0)

/-- Two-sided multiplicative Chernoff bound for finite sums of mutually independent `{0, 1}`-valued
Bernoulli random variables with relative tolerance `0 < η < 1 / 2`. -/
theorem measureReal_abs_sum_sub_ge_le_of_bernoulli
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ι → Ω → ℝ}
    (h_indep : ProbabilityTheory.iIndepFun X μ) {s : Finset ι}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω = 0 ∨ X i ω = 1)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    μ.real {ω | η * (∑ i ∈ s, μ[X i]) ≤ |(∑ i ∈ s, X i ω) - ∑ i ∈ s, μ[X i]|} ≤
      2 * Real.exp (-η ^ 2 / 4 * ∑ i ∈ s, μ[X i]) := by
  have hIcc : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1 := fun i hi ↦
    (h01 i hi).mono fun _ hω ↦ by
      rcases hω with h0 | h1
      · simp [h0]
      · simp [h1]
  exact measureReal_abs_sum_sub_ge_le h_indep hX hIcc hη0.le (by linarith)

/-- Two-sided multiplicative Chernoff bound for a binomial random variable `W` with law `Bin(n, p)`
and relative tolerance `η ∈ [0, 1]`. -/
theorem measureReal_abs_sub_mul_ge_le_of_hasLaw_binomial
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : Ω → ℕ} {n : ℕ} {p : unitInterval}
    (hW : ProbabilityTheory.HasLaw W Bin(n, p) P) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    P.real {ω | η * ((p : ℝ) * n) ≤ |(W ω : ℝ) - (p : ℝ) * n|} ≤
      2 * Real.exp (-η ^ 2 / 4 * ((p : ℝ) * n)) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hm : 0 ≤ (p : ℝ) * n := mul_nonneg (unitInterval.nonneg p) (Nat.cast_nonneg n)
  exact measureReal_abs_sub_ge_le_of_bounds hm
    (ProbabilityTheory.measureReal_ge_one_add_mul_le_exp_div_three_of_hasLaw_binomial
      hW hη0 hη1)
    (ProbabilityTheory.measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial hW hη0)

end Chernoff

/-! ### Domination threshold scale and binary entropy -/

section ScaleAndEntropy

/-- Domination threshold scale `uFun n x y = Real.log (n * x) / |Real.log (1 - y)|`. -/
noncomputable def uFun (n : ℕ) (x y : ℝ) : ℝ :=
  Real.log ((n : ℝ) * x) / |Real.log (1 - y)|

/-- Definitional unfolding of `uFun`. -/
theorem uFun_def (n : ℕ) (x y : ℝ) :
    uFun n x y = Real.log ((n : ℝ) * x) / |Real.log (1 - y)| := by
  rfl

/-- `uFun n x y` is nonnegative whenever `1 ≤ (n : ℝ) * x`. -/
theorem uFun_nonneg {n : ℕ} {x y : ℝ} (hnx : 1 ≤ (n : ℝ) * x) : 0 ≤ uFun n x y := by
  rw [uFun_def]
  exact div_nonneg (Real.log_nonneg hnx) (abs_nonneg _)

/-- `uFun n x y` is strictly positive whenever `1 < (n : ℝ) * x` and `0 < y < 1`. -/
theorem uFun_pos {n : ℕ} {x y : ℝ} (hnx : 1 < (n : ℝ) * x) (hy0 : 0 < y) (hy1 : y < 1) :
    0 < uFun n x y := by
  rw [uFun_def]
  have hnum : 0 < Real.log ((n : ℝ) * x) := Real.log_pos hnx
  have hlog_neg : Real.log (1 - y) < 0 := Real.log_neg (sub_pos.mpr hy1) (by linarith)
  exact div_pos hnum (abs_pos.mpr hlog_neg.ne)

/-- Scaling identity `(1 - y) ^ (c * uFun n x y) = ((n : ℝ) * x) ^ (-c)` for `0 < c`,
`1 ≤ (n : ℝ) * x`, and `0 < y < 1`. -/
theorem one_sub_rpow_mul_uFun {n : ℕ} {c x y : ℝ} (hc : 0 < c) (hnx : 1 ≤ (n : ℝ) * x)
    (hy0 : 0 < y) (hy1 : y < 1) :
    (1 - y) ^ (c * uFun n x y) = ((n : ℝ) * x) ^ (-c) := by
  have h1y : 0 < 1 - y := sub_pos.mpr hy1
  have hnx_pos : 0 < (n : ℝ) * x := by linarith
  have hlog_neg : Real.log (1 - y) < 0 := Real.log_neg h1y (by linarith)
  have habs : |Real.log (1 - y)| = -Real.log (1 - y) := abs_of_neg hlog_neg
  rw [uFun_def, habs, Real.rpow_def_of_pos h1y, Real.rpow_def_of_pos hnx_pos]
  congr 1
  field_simp [hlog_neg.ne]

/-- Binary entropy function in nats: `binEnt x = -x * Real.log x - (1 - x) * Real.log (1 - x)`. -/
noncomputable def binEnt (x : ℝ) : ℝ :=
  -x * Real.log x - (1 - x) * Real.log (1 - x)

/-- Definitional unfolding of `binEnt`. -/
theorem binEnt_def (x : ℝ) :
    binEnt x = -x * Real.log x - (1 - x) * Real.log (1 - x) := by
  rfl

/-- `binEnt` vanishes at `0`. -/
@[simp, grind =]
theorem binEnt_zero : binEnt 0 = 0 := by
  simp [binEnt_def]

/-- `binEnt` vanishes at `1`. -/
@[simp, grind =]
theorem binEnt_one : binEnt 1 = 0 := by
  simp [binEnt_def]

/-- Symmetry of `binEnt` around `1 / 2`: `binEnt (1 - x) = binEnt x`. -/
theorem binEnt_symm (x : ℝ) : binEnt (1 - x) = binEnt x := by
  simp only [binEnt_def, sub_sub_cancel]
  ring

/-- `binEnt x ≤ Real.log 2` for `x ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem binEnt_le_log_two {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : binEnt x ≤ Real.log 2 := by
  have hx0 : 0 < x := hx.1
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hlog1 : Real.log ((2 * x)⁻¹) ≤ (2 * x)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr (by positivity))
  have hlog2 : Real.log ((2 * (1 - x))⁻¹) ≤ (2 * (1 - x))⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr (by positivity))
  rw [Real.log_inv, Real.log_mul two_ne_zero hx0.ne'] at hlog1
  rw [Real.log_inv, Real.log_mul two_ne_zero h1x.ne'] at hlog2
  have hm1 : x * -(Real.log 2 + Real.log x) ≤ x * ((2 * x)⁻¹ - 1) :=
    mul_le_mul_of_nonneg_left hlog1 hx0.le
  have hm2 : (1 - x) * -(Real.log 2 + Real.log (1 - x)) ≤
      (1 - x) * ((2 * (1 - x))⁻¹ - 1) :=
    mul_le_mul_of_nonneg_left hlog2 h1x.le
  have hcancel1 : x * ((2 * x)⁻¹ - 1) = 1 / 2 - x := by
    field_simp [hx0.ne']
  have hcancel2 : (1 - x) * ((2 * (1 - x))⁻¹ - 1) = 1 / 2 - (1 - x) := by
    field_simp [h1x.ne']
  rw [binEnt_def]
  linarith

end ScaleAndEntropy

/-! ### Monotonicity of `x ↦ uFun n x x` -/

section DiagonalMonotonicity

private lemma hasDerivAt_binEnt {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt binEnt (Real.log (1 - t) - Real.log t) t := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have h_left : HasDerivAt (fun y : ℝ ↦ -y * Real.log y) (-Real.log t - 1) t := by
    have hneg : HasDerivAt (fun y : ℝ ↦ -y) (-1) t := by
      simpa using (hasDerivAt_id' t).const_mul (-1 : ℝ)
    have hmul := hneg.mul ((hasDerivAt_id' t).log ht0.ne')
    convert hmul using 1
    field_simp [ht0.ne']
    ring
  have h_right : HasDerivAt (fun y : ℝ ↦ (1 - y) * Real.log (1 - y))
      (-Real.log (1 - t) - 1) t := by
    have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) t := by
      simpa using (hasDerivAt_id' t).const_sub 1
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) (-1 / (1 - t)) t := by
      have h := hsub.log h1t.ne'
      have hval : (-1 : ℝ) / (1 - t) = -1 / (1 - t) := by ring
      rwa [hval] at h
    have hmul := hsub.mul hlog
    have hval : -1 * Real.log (1 - t) + (1 - t) * (-1 / (1 - t)) =
        -Real.log (1 - t) - 1 := by
      field_simp [h1t.ne']
      ring
    rwa [hval] at hmul
  have hdiff := h_left.sub h_right
  have hval : -Real.log t - 1 - (-Real.log (1 - t) - 1) = Real.log (1 - t) - Real.log t := by
    ring
  rw [hval] at hdiff
  exact hdiff.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ (binEnt_def y).symm)

private lemma binEnt_sub_mul_log_neg {n : ℕ} (hn : 4 ≤ n) {lam x : ℝ} (hlam : Real.exp 1 < lam)
    (hx : x ∈ Set.Ioo (lam / (n : ℝ)) 1) :
    binEnt x - x * Real.log (n : ℝ) < 0 := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1_lt_e : (1 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have h1_lt_lam : 1 < lam := h1_lt_e.trans hlam
  have hlam0 : 0 < lam := zero_lt_one.trans h1_lt_lam
  have hlow_pos : 0 < lam / (n : ℝ) := div_pos hlam0 hn0
  let g : ℝ → ℝ := fun t ↦ binEnt t - t * Real.log (n : ℝ)
  have hg_cont : ContinuousOn g (Set.Ico (lam / (n : ℝ)) 1) := fun t ht ↦ by
    have ht0 : 0 < t := hlow_pos.trans_le ht.1
    have ht1 : t < 1 := ht.2
    exact ((hasDerivAt_binEnt ht0 ht1).continuousAt.sub
      (continuousAt_id.mul continuousAt_const)).continuousWithinAt
  have hg_deriv_neg : ∀ t ∈ interior (Set.Ico (lam / (n : ℝ)) 1), deriv g t < 0 := by
    rw [interior_Ico]
    intro t ht
    have ht0 : 0 < t := hlow_pos.trans ht.1
    have ht1 : t < 1 := ht.2
    have hlin : HasDerivAt (fun y : ℝ ↦ y * Real.log (n : ℝ)) (Real.log (n : ℝ)) t := by
      simpa using (hasDerivAt_id' t).mul_const (Real.log (n : ℝ))
    have hderiv : HasDerivAt g (Real.log (1 - t) - Real.log t - Real.log (n : ℝ)) t :=
      (hasDerivAt_binEnt ht0 ht1).sub hlin
    rw [hderiv.deriv]
    have hnt_gt : 1 < (n : ℝ) * t := by
      have h1_lt : 1 / (n : ℝ) < t := (div_lt_div_of_pos_right h1_lt_lam hn0).trans ht.1
      have hmul := (div_lt_iff₀ hn0).mp h1_lt
      linarith
    have hlog_lt : Real.log (1 - t) < Real.log ((n : ℝ) * t) :=
      Real.log_lt_log (sub_pos.mpr ht1) (by linarith)
    rw [Real.log_mul hn0.ne' ht0.ne'] at hlog_lt
    linarith
  have hg_anti : StrictAntiOn g (Set.Ico (lam / (n : ℝ)) 1) :=
    strictAntiOn_of_deriv_neg (convex_Ico _ _) hg_cont hg_deriv_neg
  have hx_lt : g x < g (lam / (n : ℝ)) :=
    hg_anti ⟨le_rfl, hx.1.trans hx.2⟩ ⟨hx.1.le, hx.2⟩ hx.1
  have hu1 : lam / (n : ℝ) < 1 := hx.1.trans hx.2
  have hlog_u : Real.log (lam / (n : ℝ)) + Real.log (n : ℝ) = Real.log lam := by
    rw [← Real.log_mul hlow_pos.ne' hn0.ne', div_mul_cancel₀ lam hn0.ne']
  have hgu_eq : g (lam / (n : ℝ)) =
      -(lam / (n : ℝ)) * Real.log lam - (1 - lam / (n : ℝ)) * Real.log (1 - lam / (n : ℝ)) := by
    dsimp only [g]
    rw [binEnt_def, ← hlog_u]
    ring
  have hlog_lam : 1 < Real.log lam := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hlam
  have hle : g (lam / (n : ℝ)) ≤ (lam / (n : ℝ)) * (1 - Real.log lam) := by
    rw [hgu_eq]
    have hsub := one_sub_mul_log_one_sub_le hlow_pos.le hu1
    linarith
  have hneg : (lam / (n : ℝ)) * (1 - Real.log lam) < 0 :=
    mul_neg_of_pos_of_neg hlow_pos (sub_neg.mpr hlog_lam)
  exact hx_lt.trans (hle.trans_lt hneg)

/-- Strict antitone monotonicity of `x ↦ uFun n x x` on `Set.Ioo (lam / (n : ℝ)) 1` for `4 ≤ n`
and `Real.exp 1 < lam`. -/
theorem strictAntiOn_uFun_diag {n : ℕ} (hn : 4 ≤ n) {lam : ℝ} (hlam : Real.exp 1 < lam) :
    StrictAntiOn (fun x : ℝ ↦ uFun n x x) (Set.Ioo (lam / (n : ℝ)) 1) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1_lt_lam : 1 < lam :=
    (by linarith [Real.add_one_lt_exp one_ne_zero] : (1 : ℝ) < Real.exp 1).trans hlam
  have hlam0 : 0 < lam := zero_lt_one.trans h1_lt_lam
  have hlow_pos : 0 < lam / (n : ℝ) := div_pos hlam0 hn0
  have hu_deriv : ∀ x ∈ Set.Ioo (lam / (n : ℝ)) 1,
      ∃ d : ℝ, HasDerivAt (fun y : ℝ ↦ uFun n y y) d x ∧ d < 0 := by
    intro x hx
    have hx0 : 0 < x := hlow_pos.trans hx.1
    have hx1 : x < 1 := hx.2
    have h1x : 0 < 1 - x := sub_pos.mpr hx1
    have hlog_neg : Real.log (1 - x) < 0 := Real.log_neg h1x (by linarith)
    have hden_ne : -Real.log (1 - x) ≠ 0 := by linarith
    have hnum : HasDerivAt (fun y : ℝ ↦ Real.log ((n : ℝ) * y)) (1 / x) x := by
      have h := ((hasDerivAt_id' x).const_mul (n : ℝ)).log (mul_pos hn0 hx0).ne'
      have hval : (n : ℝ) * 1 / ((n : ℝ) * x) = 1 / x := by field_simp [hn0.ne', hx0.ne']
      rwa [hval] at h
    have hden : HasDerivAt (fun y : ℝ ↦ -Real.log (1 - y)) (1 / (1 - x)) x := by
      have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
        simpa using (hasDerivAt_id' x).const_sub 1
      have hlog := (hsub.log h1x.ne').neg
      have hval : -((-1 : ℝ) / (1 - x)) = 1 / (1 - x) := by ring
      rwa [hval] at hlog
    have hdiv := hnum.div hden hden_ne
    have hev : ((fun y : ℝ ↦ Real.log ((n : ℝ) * y)) / fun y : ℝ ↦ -Real.log (1 - y)) =ᶠ[nhds x]
        fun y : ℝ ↦ uFun n y y := by
      filter_upwards [isOpen_Ioo.eventually_mem (⟨hx0, hx1⟩ : x ∈ Set.Ioo 0 1)] with y hy
      have hy_neg : Real.log (1 - y) < 0 := Real.log_neg (sub_pos.mpr hy.2) (by linarith [hy.1])
      dsimp only [Pi.div_apply]
      rw [uFun_def, abs_of_neg hy_neg]
    have hderiv_u := hdiv.congr_of_eventuallyEq hev.symm
    have hderiv_eq :
        ((1 / x) * (-Real.log (1 - x)) - Real.log ((n : ℝ) * x) * (1 / (1 - x))) /
            (-Real.log (1 - x)) ^ 2 =
          (binEnt x - x * Real.log (n : ℝ)) /
            (x * (1 - x) * (-Real.log (1 - x)) ^ 2) := by
      rw [binEnt_def, Real.log_mul hn0.ne' hx0.ne']
      field_simp [hx0.ne', h1x.ne', hden_ne]
      ring
    refine ⟨_, hderiv_u, ?_⟩
    rw [hderiv_eq]
    exact div_neg_of_neg_of_pos (binEnt_sub_mul_log_neg hn hlam hx) (by positivity)
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) ?_ ?_
  · intro x hx
    rcases hu_deriv x hx with ⟨_, hdx, _⟩
    exact hdx.continuousAt.continuousWithinAt
  · rw [interior_Ioo]
    intro x hx
    rcases hu_deriv x hx with ⟨_, hdx, hneg⟩
    rwa [hdx.deriv]

/-- Antitone inequality for `x ↦ uFun n x x` on `(lam / (n : ℝ), 1)` when `4 ≤ n` and
`Real.exp 1 < lam`. -/
theorem uFun_diag_antitone {n : ℕ} (hn : 4 ≤ n) {lam : ℝ} (hlam : Real.exp 1 < lam)
    {x y : ℝ} (hx : lam / (n : ℝ) < x) (hxy : x ≤ y) (hy : y < 1) :
    uFun n y y ≤ uFun n x x :=
  (strictAntiOn_uFun_diag hn hlam).antitoneOn ⟨hx, hxy.trans_lt hy⟩ ⟨hx.trans_le hxy, hy⟩ hxy

end DiagonalMonotonicity

end Papers.arxiv_2301_05386
