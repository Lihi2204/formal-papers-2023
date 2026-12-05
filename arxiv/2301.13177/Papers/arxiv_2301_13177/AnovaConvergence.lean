module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumar Harsha, Michael Gnewuch, Marcin Wnuk,
   "Infinite-Variate $L^2$-Approximation with Nested Subspace Sampling", arXiv:2301.13177,
   https://arxiv.org/abs/2301.13177, DOI: https://doi.org/10.1007/978-3-031-59762-6_16. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13177.AnovaRates

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Sum
import all Papers.arxiv_2301_13177.CostAndComplexity

/-!
# Polynomial Convergence Rates in Infinite-Variate ANOVA Spaces (`th:ANOVA_rate`)

This module completes Section 3 (`sec:ANOVA`) of Harsha, Gnewuch, and Wnuk (`arXiv:2301.13177`)
by establishing the two-sided polynomial convergence rate bounds for infinite-variate
$L^2$-approximation in ANOVA spaces under the nested subspace sampling (NSS) cost model
(`th:ANOVA_rate`), together with a concrete counterexample for `lem:M_eps_k` item 3 when
$\lambda_1 > 1$, under standard Lean axioms:

- Strict positivity and null convergence of $n$-th minimal errors $e(n, H_{\boldsymbol{\gamma}})$
  for `infAnovaSolOp`;
- General translation from $\varepsilon$-polynomial NSS cost bounds on
  $\mathcal{A}_{\mathrm{opt}}$ to lower bounds on the convergence rate $r_\infty$;
- Lower bound (`anova_convRate_lower`):
  $\min\{ d_{\boldsymbol{\lambda}}^{\mathrm{low}} / 2,\,
  d_{\boldsymbol{\gamma}}^{\mathrm{low}} / (2(1 + s)) \} \le r_\infty$;
- Upper bound (`anova_convRate_upper`):
  $r_\infty \le \min\{ d_{\boldsymbol{\lambda}}^{\mathrm{low}} / 2,\,
  d_{\boldsymbol{\gamma}}^{\mathrm{up}} / (2(1 + s)) \}$;
- Explicit infinite-dimensional ANOVA RKHS `(Bool × ℕ, anovaCeMeasure, AnovaCeRKHS)` with
  $\lambda_j = 100 j^{-2}$ (`anovaCe_standing_hypotheses`) refuting the literal unshifted claim in
  `lem:M_eps_k` item 3 when $\lambda_1 > 1$ (`lem_M_eps_k_item3_literal_false`).

## Main declarations

- `Papers.«arxiv-2301.13177».pos_nthMinError_infAnovaSolOp`,
  `tendsto_nthMinError_infAnovaSolOp`.
- `Papers.«arxiv-2301.13177».convRateInf_ge_of_anovaOpt_cost_le`.
- `Papers.«arxiv-2301.13177».anova_convRate_lower`, `anova_convRate_upper`,
  `anova_convRate_bounds`.
- `Papers.«arxiv-2301.13177».anovaCeMeasure`, `AnovaCeRKHS`, `anovaCe_hk`, `anovaCe_isAnova`,
  `anovaCeWeights`, `anovaCe_standing_hypotheses`, `lem_M_eps_k_item3_literal_false`.

## Source correspondence

- `HGW_L2_Approx_MCQMC2022_rev1.tex`, Section 3 (Lemma 5, item 3 and Theorem 2).
- Note on Lemma 5, item 3: when $\lambda_1 > 1$, the condition $k \in [m_\varepsilon]$ does not
  force $\overline{M}(\varepsilon, k)$ to be nonempty, refuting the literal unshifted lower bound
  (`lem_M_eps_k_item3_literal_false`). The sharp $+1$-shifted and $\lambda_1 \le 1$ repaired
  bounds appear in `AnovaRates.lean`.
-/

public noncomputable section

open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace
open Filter MeasureTheory

namespace Papers.arxiv_2301_13177

/-! ### Private Arithmetic and Complexity Helpers -/

section Helpers

private lemma toPNat'_val {n : ℕ} (hn : 0 < n) : (n.toPNat' : ℕ) = n := by
  rw [Nat.toPNat'_coe]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hn h

private lemma exists_real_between_of_ennreal_lt {a b : ℝ≥0∞} (hab : a < b) :
    ∃ x : ℝ, a < ENNReal.ofReal x ∧ ENNReal.ofReal x < b := by
  obtain ⟨y, hy1, hy2⟩ := exists_between (lt_min hab
    (ENNReal.lt_add_right (ne_top_of_lt (lt_of_lt_of_le hab le_top)) one_ne_zero))
  have hy_ne : y ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hy2 (min_le_right _ _))
  exact ⟨y.toReal, (ENNReal.ofReal_toReal hy_ne).symm ▸ hy1,
    (ENNReal.ofReal_toReal hy_ne).symm ▸ hy2.trans_le (min_le_left _ _)⟩

private lemma pos_of_lt_ofReal {a : ℝ≥0∞} {x : ℝ} (h : a < ENNReal.ofReal x) : 0 < x := by
  by_contra! hle
  rw [ENNReal.ofReal_of_nonpos hle] at h
  exact not_lt_of_ge zero_le h

private lemma sum_Icc_rpow_ge {s : ℝ} (hs : 0 < s) {m : ℕ} (hm : 1 ≤ m) :
    (2 : ℝ) ^ (-(1 + s)) * (m : ℝ) ^ (1 + s) ≤ ∑ k ∈ Finset.Icc 1 m, (k : ℝ) ^ s := by
  let a : ℕ := (m + 1) / 2
  have ha1 : 1 ≤ a := by dsimp only [a]; omega
  have ham : a ≤ m := by dsimp only [a]; omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hsub : Finset.Icc a m ⊆ Finset.Icc 1 m := Finset.Icc_subset_Icc ha1 le_rfl
  have hcard : (m : ℝ) / 2 ≤ ((Finset.Icc a m).card : ℝ) := by
    have hnat : m ≤ 2 * (Finset.Icc a m).card := by
      rw [Nat.card_Icc]; dsimp only [a]; omega
    have hreal : (m : ℝ) ≤ 2 * ((Finset.Icc a m).card : ℝ) := by exact_mod_cast hnat
    linarith
  have hterm : ∀ k ∈ Finset.Icc a m, ((m : ℝ) / 2) ^ s ≤ (k : ℝ) ^ s := fun k hk ↦ by
    have hka : a ≤ k := (Finset.mem_Icc.mp hk).1
    have hnat : m ≤ 2 * k := by dsimp only [a] at hka; omega
    have hreal : (m : ℝ) / 2 ≤ (k : ℝ) := by
      have h' : (m : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hnat
      linarith
    exact Real.rpow_le_rpow (by positivity) hreal hs.le
  have h_eq : (2 : ℝ) ^ (-(1 + s)) * (m : ℝ) ^ (1 + s) = ((m : ℝ) / 2) * ((m : ℝ) / 2) ^ s := by
    have hm2 : (0 : ℝ) < (m : ℝ) / 2 := by positivity
    calc (2 : ℝ) ^ (-(1 + s)) * (m : ℝ) ^ (1 + s)
      _ = ((m : ℝ) / 2) ^ (1 + s) := by
          rw [Real.div_rpow hm_pos.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two,
            mul_comm]
      _ = ((m : ℝ) / 2) ^ (1 : ℝ) * ((m : ℝ) / 2) ^ s := Real.rpow_add hm2 1 s
      _ = ((m : ℝ) / 2) * ((m : ℝ) / 2) ^ s := by rw [Real.rpow_one]
  calc (2 : ℝ) ^ (-(1 + s)) * (m : ℝ) ^ (1 + s)
    _ = ((m : ℝ) / 2) * ((m : ℝ) / 2) ^ s := h_eq
    _ ≤ ((Finset.Icc a m).card : ℝ) * ((m : ℝ) / 2) ^ s :=
        mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg (by positivity) _)
    _ = ∑ _k ∈ Finset.Icc a m, ((m : ℝ) / 2) ^ s := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.Icc a m, (k : ℝ) ^ s := Finset.sum_le_sum hterm
    _ ≤ ∑ k ∈ Finset.Icc 1 m, (k : ℝ) ^ s :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          fun _ _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _

end Helpers

/-! ### Minimal Error Positivity, Null Convergence, and Complexity-to-Rate Duality -/

section MinErrorAndDuality

variable {D : Type*} [MeasurableSpace D] {ρ : Measure D}
  {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [CompleteSpace H₁] [RKHS ℝ H₁ D ℝ]

/-- Every $n$-th minimal error $e(n, H_{\boldsymbol{\gamma}}^{\mathrm{A}})$ of
`infAnovaSolOp` is strictly positive whenever $\gamma_1 > 0$. -/
theorem pos_nthMinError_infAnovaSolOp [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) (ha : IsAnovaKernel ρ H₁) {w : ProductWeights}
    (hw1 : 0 < w.γ 1)
    (hbdd : BddAbove (Set.range fun u : ActiveSubsets w ↦
      weightSubset w u.1 * univEigval hk 1 ^ u.1.card))
    (hx₀ : Nonempty (DomainX H₁ w)) {cost : ℕ → ℝ} (hcost : CostFn cost) (n : ℕ) :
    0 < nthMinError (infAnovaSolOp hk ha hbdd) cost n := by
  have hle := sqrt_weight_mul_univKerNthMinError_le_nthMinError hk hw1
    (fun hx₀' g ↦ infAnovaSolOp_compIncl hk ha hbdd hx₀' ⟨{1}, by simp [hw1]⟩ g) hx₀ hcost n
  rw [univKerNthMinError_eq hk n] at hle
  have hpos : 0 < Real.sqrt (w.γ 1) * Real.sqrt (univEigval hk ⟨n + 1, Nat.succ_pos n⟩) :=
    mul_pos (Real.sqrt_pos.mpr hw1) (Real.sqrt_pos.mpr (univEigval_pos hk _))
  exact hpos.trans_le hle

/-- The $n$-th minimal errors $e(n, H_{\boldsymbol{\gamma}}^{\mathrm{A}})$ tend to $0$ as
$n \to \infty$ under Assumption 2. -/
theorem tendsto_nthMinError_infAnovaSolOp [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) (ha : IsAnovaKernel ρ H₁) {w : ProductWeights}
    (hw : IsAssump2 hk w) (hx₀ : Nonempty (DomainX H₁ w)) (cost : ℕ → ℝ) :
    Tendsto (fun n : ℕ+ ↦
        nthMinError (infAnovaSolOp hk ha (hw.bddAbove_weightSubset_eigval hk)) cost n)
      atTop (nhds 0) := by
  let S := infAnovaSolOp hk ha (hw.bddAbove_weightSubset_eigval hk)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let A := anovaOptLinAlgo hk hw hx₀ (ε / 2) (half_pos hε)
  have herr : worstCaseError S A.eval ≤ ε / 2 :=
    anovaOptLinAlgo_worstCaseError_le hk ha hw hx₀ (half_pos hε)
  let N : ℕ+ := ⟨Nat.ceil (nssCost cost A) + 1, Nat.succ_pos _⟩
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  have hle_cost : nssCost cost A ≤ (n : ℝ) := by
    have h1 : nssCost cost A ≤ (Nat.ceil (nssCost cost A) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (nssCost cost A) : ℝ) ≤ (N : ℝ) := by
      change (Nat.ceil (nssCost cost A) : ℝ) ≤ (Nat.ceil (nssCost cost A) + 1 : ℕ)
      exact_mod_cast Nat.le_succ _
    have h3 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact h1.trans (h2.trans h3)
  have hle : nthMinError S cost n ≤ ε / 2 :=
    (nthMinError_le_of_cost_le S cost A hle_cost).trans herr
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (nthMinError_nonneg S cost n)]
  linarith

/-- Any $\varepsilon$-complexity bound $\mathrm{cost}(\mathcal{A}_{\mathrm{opt}}(\varepsilon))
\le C \varepsilon^{-2/r}$ on $(0, 1)$ yields the polynomial convergence rate lower bound
$r / 2 \le r_\infty$. -/
theorem convRateInf_ge_of_anovaOpt_cost_le [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) (ha : IsAnovaKernel ρ H₁) {w : ProductWeights}
    (hw1 : 0 < w.γ 1) (hw : IsAssump2 hk w) (hx₀ : Nonempty (DomainX H₁ w))
    {cost : ℕ → ℝ} (hcost : CostFn cost) {r C : ℝ} (hr : 0 < r) (hC : 0 < C)
    (hbound : ∀ ε : ℝ, ∀ hε : 0 < ε, ε < 1 →
      nssCost cost (anovaOptLinAlgo hk hw hx₀ ε hε) ≤ C * ε ^ (-2 / r)) :
    ENNReal.ofReal (r / 2) ≤
      convRateInf (infAnovaSolOp hk ha (hw.bddAbove_weightSubset_eigval hk)) cost := by
  let S := infAnovaSolOp hk ha (hw.bddAbove_weightSubset_eigval hk)
  have hcomp : ∀ ε : ℝ, 0 < ε → ε < 1 → epsComplexity S cost ε ≤ C * ε ^ (-(2 / r)) :=
    fun ε hε hε1 ↦
      (epsComplexity_le_of_error_le S hcost (anovaOptLinAlgo hk hw hx₀ ε hε)
        (anovaOptLinAlgo_worstCaseError_le hk ha hw hx₀ hε)).trans
        (by simpa only [neg_div] using hbound ε hε hε1)
  have htract : tractExpInf S cost ≤ ENNReal.ofReal (2 / r) :=
    sInf_le ⟨2 / r, C, by positivity, hC, rfl, hcomp⟩
  have hdual := convRateInf_eq_inv_tractExpInf S hcost
    (fun n ↦ pos_nthMinError_infAnovaSolOp hk ha hw1 (hw.bddAbove_weightSubset_eigval hk) hx₀ hcost
      n)
    (fun ε hε ↦ ⟨anovaOptLinAlgo hk hw hx₀ ε hε, anovaOptLinAlgo_worstCaseError_le hk ha hw hx₀ hε⟩)
  rw [hdual, show r / 2 = (2 / r)⁻¹ by field_simp, ENNReal.ofReal_inv_of_pos (by positivity)]
  exact ENNReal.inv_le_inv.mpr htract

end MinErrorAndDuality

/-! ### Optimal ANOVA Convergence Rates (`th:ANOVA_rate`) -/

section AnovaConvergenceRates

variable {D : Type*} [MeasurableSpace D] {ρ : Measure D}
  {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [CompleteSpace H₁] [RKHS ℝ H₁ D ℝ]

/-- Theorem `th:ANOVA_rate` (lower bound): for monotone positive null product weights
$\boldsymbol{\gamma}$ with $d_{\boldsymbol{\gamma}}^{\mathrm{low}} > 1$,
$d_{\boldsymbol{\lambda}}^{\mathrm{low}} > 1$, and $\$(k) \asymp k^s$ ($s > 0$),
$\min\{ d_{\boldsymbol{\lambda}}^{\mathrm{low}} / 2,\,
d_{\boldsymbol{\gamma}}^{\mathrm{low}} / (2(1 + s)) \} \le r_\infty$. -/
theorem anova_convRate_lower [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (ha : IsAnovaKernel ρ H₁) {w : ProductWeights} (hw_mono : IsMonotonePosNullSeq w.γ)
    (hw_low : 1 < lowerDecayRate w.γ) (hlam_low : 1 < lowerDecayRate (univEigval hk))
    {cost : ℕ → ℝ} (hcost : CostFn cost) {s : ℝ} (hs : 0 < s)
    (hcost_asymp : CostAsympPow cost s) :
    min (lowerDecayRate (univEigval hk) / 2)
        (lowerDecayRate w.γ / ENNReal.ofReal (2 * (1 + s))) ≤
      convRateInf (infAnovaSolOp hk ha
        ((isAssump2_of_pos_lowerDecayRate hk
          (lt_trans zero_lt_one hw_low)).bddAbove_weightSubset_eigval hk))
        cost := by
  let hw := isAssump2_of_pos_lowerDecayRate hk (lt_trans zero_lt_one hw_low)
  let hx₀ := nonempty_domainX_of_one_lt_lowerDecayRate hk hw_low
  let S := infAnovaSolOp hk ha (hw.bddAbove_weightSubset_eigval hk)
  have hcost_le : AsympLe (fun k : ℕ+ ↦ cost k) (fun k : ℕ+ ↦ (k : ℝ) ^ s) :=
    ((asympEq_def _ _).mp hcost_asymp).1
  by_contra! hlt
  obtain ⟨y, hy_gt, hy_lt⟩ := exists_real_between_of_ennreal_lt hlt
  have hy_pos : 0 < y := pos_of_lt_ofReal hy_gt
  let r : ℝ := 2 * y
  have hr_pos : 0 < r := by positivity
  have h2y_eq : ENNReal.ofReal r = 2 * ENNReal.ofReal y := by
    dsimp only [r]
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  have hr_lam : ENNReal.ofReal r < lowerDecayRate (univEigval hk) := by
    rw [h2y_eq, mul_comm]
    exact (ENNReal.lt_div_iff_mul_lt (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)).mp
      (lt_of_lt_of_le hy_lt (min_le_left _ _))
  have hr_gam : ENNReal.ofReal r < lowerDecayRate w.γ / ENNReal.ofReal (1 + s) := by
    have hs1_pos : 0 < 1 + s := by linarith
    have h2s_eq : ENNReal.ofReal (2 * (1 + s)) = 2 * ENNReal.ofReal (1 + s) := by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    have hy_gam : ENNReal.ofReal y * (2 * ENNReal.ofReal (1 + s)) < lowerDecayRate w.γ := by
      rw [← h2s_eq]
      exact (ENNReal.lt_div_iff_mul_lt
        (Or.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne')
        (Or.inl ENNReal.ofReal_ne_top)).mp (lt_of_lt_of_le hy_lt (min_le_right _ _))
    refine (ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.ofReal_pos.mpr hs1_pos).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mpr ?_
    rw [h2y_eq]
    simpa only [mul_comm (2 : ℝ≥0∞) (ENNReal.ofReal y), mul_assoc] using hy_gam
  obtain ⟨C, hC, hbound⟩ := cost_anovaOpt_le_of_cost_le hk hw_mono hw hx₀ hw_low hlam_low hs
    hcost_le hr_pos (lt_min hr_lam hr_gam)
  have hrate_ge := convRateInf_ge_of_anovaOpt_cost_le hk ha (hw_mono.pos 1) hw hx₀ hcost hr_pos hC
    hbound
  rw [show r / 2 = y by dsimp only [r]; ring] at hrate_ge
  exact not_lt_of_ge hrate_ge hy_gt

private lemma convRateInf_le_of_upperDecayRate_lt [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) (ha : IsAnovaKernel ρ H₁) {w : ProductWeights}
    (hw_mono : IsMonotonePosNullSeq w.γ) (hw_low : 1 < lowerDecayRate w.γ)
    {cost : ℕ → ℝ} (hcost : CostFn cost) {s : ℝ} (hs : 0 < s) (hcost_ge : CostGePow cost s)
    {p₁ : ℝ} (hp₁ : upperDecayRate w.γ < ENNReal.ofReal p₁) :
    convRateInf (infAnovaSolOp hk ha
        ((isAssump2_of_pos_lowerDecayRate hk
          (lt_trans zero_lt_one hw_low)).bddAbove_weightSubset_eigval hk))
        cost ≤
      ENNReal.ofReal (p₁ / (2 * (1 + s))) := by
  let hw := isAssump2_of_pos_lowerDecayRate hk (lt_trans zero_lt_one hw_low)
  let hx₀ := nonempty_domainX_of_one_lt_lowerDecayRate hk hw_low
  let S := infAnovaSolOp hk ha (hw.bddAbove_weightSubset_eigval hk)
  have hp₁_pos : 0 < p₁ := pos_of_lt_ofReal hp₁
  have hlam1_pos : 0 < univEigval hk 1 := univEigval_pos hk 1
  obtain ⟨c_γ, hc_γ, hge_γ⟩ := (asympGe_def _ _).mp (asympGe_of_upperDecayRate_lt w.γ_nonneg hp₁)
  obtain ⟨c_s, hc_s, hge_cost⟩ := (asympGe_def _ _).mp hcost_ge
  let C_k : ℝ := c_γ * univEigval hk 1
  have hC_k_pos : 0 < C_k := mul_pos hc_γ hlam1_pos
  let A₀ : ℝ := (C_k / 2) ^ (1 / p₁)
  have hA₀_pos : 0 < A₀ := Real.rpow_pos_of_pos (by positivity) _
  let ε₀ : ℝ := (A₀ / 2) ^ (p₁ / 2)
  have hε₀_pos : 0 < ε₀ := Real.rpow_pos_of_pos (by positivity) _
  let c_low : ℝ := c_s * (2 : ℝ) ^ (-(1 + s)) * (A₀ / 2) ^ (1 + s)
  have hc_low_pos : 0 < c_low := by positivity
  have hcomp_ge : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      c_low * ε ^ (-(2 * (1 + s) / p₁)) ≤ epsComplexity S cost ε := by
    intro ε hε hε_le
    have hpow_le : ε ^ (2 / p₁) ≤ A₀ / 2 := by
      have h1 := Real.rpow_le_rpow hε.le hε_le (by positivity : (0 : ℝ) ≤ 2 / p₁)
      dsimp only [ε₀] at h1
      rwa [← Real.rpow_mul (by positivity), show p₁ / 2 * (2 / p₁) = 1 by field_simp,
        Real.rpow_one] at h1
    have h2_le_x : 2 ≤ A₀ * ε ^ (-2 / p₁) := by
      have hpos_rpow : 0 < ε ^ (2 / p₁) := Real.rpow_pos_of_pos hε _
      have hdiv : 2 ≤ (A₀ / 2) * (ε ^ (2 / p₁))⁻¹ * 2 := by
        have hmul := mul_le_mul_of_nonneg_left
          ((one_le_div hpos_rpow).mpr (by linarith : ε ^ (2 / p₁) ≤ A₀ / 2)) zero_le_two
        linarith [(by field_simp : (A₀ / 2) / ε ^ (2 / p₁) * 2 =
          (A₀ / 2) * (ε ^ (2 / p₁))⁻¹ * 2)]
      calc (2 : ℝ) ≤ (A₀ / 2) * (ε ^ (2 / p₁))⁻¹ * 2 := hdiv
        _ = A₀ * ε ^ (-2 / p₁) := by
            rw [← Real.rpow_neg hε.le, show -(2 / p₁) = -2 / p₁ by ring]; ring
    let K₀ : ℕ := Nat.floor (A₀ * ε ^ (-2 / p₁))
    have hK₀_ge2 : 2 ≤ K₀ := Nat.le_floor (by norm_num; exact h2_le_x)
    have hK₀_ge1 : 1 ≤ K₀ := le_trans (by norm_num) hK₀_ge2
    have hK₀_le : (K₀ : ℝ) ≤ A₀ * ε ^ (-2 / p₁) := Nat.floor_le (by positivity)
    have hK₀_ge_half : (A₀ / 2) * ε ^ (-2 / p₁) ≤ (K₀ : ℝ) := by
      have hflt := Nat.sub_one_lt_floor (A₀ * ε ^ (-2 / p₁))
      change A₀ * ε ^ (-2 / p₁) - 1 < (K₀ : ℝ) at hflt
      linarith
    have hk_active : ∀ k ∈ Finset.Icc 1 K₀,
        ε ^ 2 < w.γ k.toPNat' * univEigval hk 1 := fun k hk_mem ↦ by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_mem).1
      have hkK : k ≤ K₀ := (Finset.mem_Icc.mp hk_mem).2
      let kp : ℕ+ := k.toPNat'
      have hkp_coe : (kp : ℕ) = k := toPNat'_val hk1
      have hkp_pos : (0 : ℝ) < (kp : ℝ) := by exact_mod_cast kp.pos
      have hkp_le : (kp : ℝ) ≤ A₀ * ε ^ (-2 / p₁) :=
        (by exact_mod_cast (hkp_coe ▸ hkK : (kp : ℕ) ≤ K₀) : (kp : ℝ) ≤ (K₀ : ℝ)).trans hK₀_le
      have hp1_le : (kp : ℝ) ^ p₁ ≤ (C_k / 2) * ε ^ (-2 : ℝ) := by
        have hpow := Real.rpow_le_rpow hkp_pos.le hkp_le hp₁_pos.le
        rw [Real.mul_rpow hA₀_pos.le (Real.rpow_nonneg hε.le _)] at hpow
        dsimp only [A₀] at hpow
        rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ C_k / 2), one_div_mul_cancel hp₁_pos.ne',
          Real.rpow_one, ← Real.rpow_mul hε.le,
          show (-2 / p₁) * p₁ = -2 by field_simp] at hpow
        exact hpow
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hp1_le (by positivity : 0 ≤ 2 * ε ^ 2))
        (Real.rpow_nonneg hkp_pos.le (-p₁))
      have hlhs : 2 * ε ^ 2 * (kp : ℝ) ^ p₁ * (kp : ℝ) ^ (-p₁) = 2 * ε ^ 2 := by
        rw [mul_assoc (2 * ε ^ 2), ← Real.rpow_add hkp_pos, add_neg_cancel, Real.rpow_zero, mul_one]
      have hrhs : 2 * ε ^ 2 * ((C_k / 2) * ε ^ (-2 : ℝ)) * (kp : ℝ) ^ (-p₁) =
          C_k * (kp : ℝ) ^ (-p₁) := by
        calc 2 * ε ^ 2 * ((C_k / 2) * ε ^ (-2 : ℝ)) * (kp : ℝ) ^ (-p₁)
          _ = C_k * (ε ^ (2 : ℕ) * ε ^ (-2 : ℝ)) * (kp : ℝ) ^ (-p₁) := by ring
          _ = C_k * (ε ^ ((2 : ℕ) : ℝ) * ε ^ (-2 : ℝ)) * (kp : ℝ) ^ (-p₁) := by
              rw [Real.rpow_natCast]
          _ = C_k * (kp : ℝ) ^ (-p₁) := by
              rw [← Real.rpow_add hε]; norm_num
      rw [hlhs, hrhs] at hmul
      have hgam_le : C_k * (kp : ℝ) ^ (-p₁) ≤ w.γ kp * univEigval hk 1 := by
        dsimp only [C_k]
        rw [mul_comm c_γ (univEigval hk 1), mul_assoc, mul_comm (univEigval hk 1)]
        exact mul_le_mul_of_nonneg_right (hge_γ kp) hlam1_pos.le
      exact lt_of_lt_of_le (by linarith [sq_pos_of_pos hε]) (hmul.trans hgam_le)
    have hK₀_le_max : K₀ ≤ maxOptLevel hk hw ε hε := by
      let Kp : ℕ+ := K₀.toPNat'
      have hKp_coe : (Kp : ℕ) = K₀ := toPNat'_val hK₀_ge1
      let p : (u : ActiveSubsets w) × (u.1 → ℕ+) :=
        ⟨⟨{Kp}, by simp [hw_mono.pos Kp]⟩, fun _ ↦ 1⟩
      have hp_mem : p ∈ anovaOptFinset hk hw ε hε := by
        rw [mem_anovaOptFinset_iff]
        simpa [p, weightSubset_singleton, prodEigval_def] using
          hk_active K₀ (Finset.mem_Icc.mpr ⟨hK₀_ge1, le_rfl⟩)
      simpa [p, finsetMax_singleton, hKp_coe] using finsetMax_le_maxOptLevel hk hw hε hp_mem
    have hcard_ge1 : ∀ k ∈ Finset.Icc 1 K₀,
        1 ≤ ((anovaOptLevelFinset hk hw ε hε k.toPNat').card : ℝ) := fun k hk_mem ↦ by
      let kp : ℕ+ := k.toPNat'
      let p : (u : ActiveSubsets w) × (u.1 → ℕ+) :=
        ⟨⟨{kp}, by simp [hw_mono.pos kp]⟩, fun _ ↦ 1⟩
      have hp_mem : p ∈ anovaOptLevelFinset hk hw ε hε kp := by
        rw [mem_anovaOptLevelFinset_iff, mem_anovaOptFinset_iff]
        refine ⟨?_, Finset.mem_singleton_self kp, fun i hi ↦ (Finset.mem_singleton.mp hi).le⟩
        simpa [p, weightSubset_singleton, prodEigval_def] using hk_active k hk_mem
      exact_mod_cast Finset.card_pos.mpr ⟨p, hp_mem⟩
    have hsum_le_comp : ∑ k ∈ Finset.Icc 1 K₀, c_s * (k : ℝ) ^ s ≤ epsComplexity S cost ε := by
      have hterm_le : ∀ k ∈ Finset.Icc 1 K₀,
          c_s * (k : ℝ) ^ s ≤
            ((anovaOptLevelFinset hk hw ε hε k.toPNat').card : ℝ) * cost k := fun k hk_mem ↦ by
        have hk1 := (Finset.mem_Icc.mp hk_mem).1
        have h1 : c_s * (k : ℝ) ^ s ≤ cost k := by
          simpa [toPNat'_val hk1] using hge_cost k.toPNat'
        have h2 : cost k ≤ ((anovaOptLevelFinset hk hw ε hε k.toPNat').card : ℝ) * cost k :=
          le_mul_of_one_le_left (zero_le_one.trans (hcost.2 k)) (hcard_ge1 k hk_mem)
        exact h1.trans h2
      have hsub_sum : ∑ k ∈ Finset.Icc 1 K₀,
            ((anovaOptLevelFinset hk hw ε hε k.toPNat').card : ℝ) * cost k ≤
          ∑ k ∈ Finset.Icc 1 (maxOptLevel hk hw ε hε),
            ((anovaOptLevelFinset hk hw ε hε k.toPNat').card : ℝ) * cost k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hK₀_le_max)
          fun k _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (hcost.2 k))
      rw [epsComplexity_eq_anovaOpt_cost hk ha hw hx₀ hcost hε]
      exact (Finset.sum_le_sum hterm_le).trans
        (hsub_sum.trans
          (anovaOptLinAlgo_cost_ge_sum_levels hk hw hx₀ (zero_le_one.trans (hcost.2 0)) hε))
    have hK₀_rpow : (A₀ / 2) ^ (1 + s) * ε ^ (-(2 * (1 + s) / p₁)) ≤ (K₀ : ℝ) ^ (1 + s) := by
      have h1 := Real.rpow_le_rpow (by positivity) hK₀_ge_half (by positivity : 0 ≤ 1 + s)
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hε.le _), ← Real.rpow_mul hε.le] at h1
      exact h1.trans_eq' (by congr 2; ring)
    calc c_low * ε ^ (-(2 * (1 + s) / p₁))
      _ = c_s * ((2 : ℝ) ^ (-(1 + s)) * ((A₀ / 2) ^ (1 + s) * ε ^ (-(2 * (1 + s) / p₁)))) := by
          dsimp only [c_low]; ring
      _ ≤ c_s * ((2 : ℝ) ^ (-(1 + s)) * (K₀ : ℝ) ^ (1 + s)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK₀_rpow (by positivity)) hc_s.le
      _ ≤ c_s * ∑ k ∈ Finset.Icc 1 K₀, (k : ℝ) ^ s :=
          mul_le_mul_of_nonneg_left (sum_Icc_rpow_ge hs hK₀_ge1) hc_s.le
      _ = ∑ k ∈ Finset.Icc 1 K₀, c_s * (k : ℝ) ^ s := by rw [Finset.mul_sum]
      _ ≤ epsComplexity S cost ε := hsum_le_comp
  have htract_ge : ENNReal.ofReal (2 * (1 + s) / p₁) ≤ tractExpInf S cost := by
    refine le_sInf ?_
    rintro a ⟨α, C, hα_nn, hC, rfl, hcomp⟩
    rw [ENNReal.ofReal_le_ofReal_iff hα_nn]
    by_contra! hlt_α
    let δ : ℝ := 2 * (1 + s) / p₁ - α
    have hδ_pos : 0 < δ := sub_pos.mpr hlt_α
    let ε : ℝ := min (min (1 / 2) ε₀) ((c_low / (2 * C)) ^ (1 / δ))
    have hε_pos : 0 < ε :=
      lt_min (lt_min (by norm_num) hε₀_pos) (Real.rpow_pos_of_pos (by positivity) _)
    have hε_lt1 : ε < 1 := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by norm_num)
    have hε_le0 : ε ≤ ε₀ := (min_le_left _ _).trans (min_le_right _ _)
    have hε_pow : ε ^ δ ≤ c_low / (2 * C) := by
      have h1 := Real.rpow_le_rpow hε_pos.le (min_le_right _ _) hδ_pos.le
      rwa [← Real.rpow_mul (by positivity : 0 ≤ c_low / (2 * C)),
        one_div_mul_cancel hδ_pos.ne', Real.rpow_one] at h1
    have hε_exp : ε ^ δ * ε ^ (-(2 * (1 + s) / p₁)) = ε ^ (-α) := by
      rw [← Real.rpow_add hε_pos]
      congr 1
      dsimp only [δ]
      ring
    have h2C_le : 2 * (C * ε ^ (-α)) ≤ c_low * ε ^ (-(2 * (1 + s) / p₁)) := by
      calc 2 * (C * ε ^ (-α))
        _ = (2 * C) * (ε ^ δ * ε ^ (-(2 * (1 + s) / p₁))) := by rw [hε_exp]; ring
        _ = (2 * C * ε ^ δ) * ε ^ (-(2 * (1 + s) / p₁)) := by ring
        _ ≤ c_low * ε ^ (-(2 * (1 + s) / p₁)) :=
            mul_le_mul_of_nonneg_right
              ((mul_le_mul_of_nonneg_left hε_pow (by positivity)).trans_eq
                (mul_div_cancel₀ c_low (by positivity : (2 * C) ≠ 0)))
              (Real.rpow_nonneg hε_pos.le _)
    have hcomp_ε := hcomp ε hε_pos hε_lt1
    have hlow_ε := hcomp_ge ε hε_pos hε_le0
    have hpos_rhs : 0 < C * ε ^ (-α) := mul_pos hC (Real.rpow_pos_of_pos hε_pos _)
    linarith
  have hdual := convRateInf_eq_inv_tractExpInf S hcost
    (fun n ↦ pos_nthMinError_infAnovaSolOp hk ha (hw_mono.pos 1)
      (hw.bddAbove_weightSubset_eigval hk) hx₀ hcost n)
    (fun ε hε ↦ ⟨anovaOptLinAlgo hk hw hx₀ ε hε, anovaOptLinAlgo_worstCaseError_le hk ha hw hx₀ hε⟩)
  rw [hdual, show p₁ / (2 * (1 + s)) = (2 * (1 + s) / p₁)⁻¹ by field_simp,
    ENNReal.ofReal_inv_of_pos (by positivity)]
  exact ENNReal.inv_le_inv.mpr htract_ge

/-- Theorem `th:ANOVA_rate` (upper bound): for monotone positive null product weights
$\boldsymbol{\gamma}$ with $d_{\boldsymbol{\gamma}}^{\mathrm{low}} > 1$ and cost lower bound
$\$(k) \gtrsim k^s$ ($s > 0$), $r_\infty \le \min\{ d_{\boldsymbol{\lambda}}^{\mathrm{low}} / 2,\,
d_{\boldsymbol{\gamma}}^{\mathrm{up}} / (2(1 + s)) \}$. -/
theorem anova_convRate_upper [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (ha : IsAnovaKernel ρ H₁) {w : ProductWeights} (hw_mono : IsMonotonePosNullSeq w.γ)
    (hw_low : 1 < lowerDecayRate w.γ) {cost : ℕ → ℝ} (hcost : CostFn cost)
    {s : ℝ} (hs : 0 < s) (hcost_ge : CostGePow cost s) :
    convRateInf (infAnovaSolOp hk ha
        ((isAssump2_of_pos_lowerDecayRate hk
          (lt_trans zero_lt_one hw_low)).bddAbove_weightSubset_eigval hk))
        cost ≤
      min (lowerDecayRate (univEigval hk) / 2)
        (upperDecayRate w.γ / ENNReal.ofReal (2 * (1 + s))) := by
  let hw := isAssump2_of_pos_lowerDecayRate hk (lt_trans zero_lt_one hw_low)
  let hx₀ := nonempty_domainX_of_one_lt_lowerDecayRate hk hw_low
  let S := infAnovaSolOp hk ha (hw.bddAbove_weightSubset_eigval hk)
  refine le_min ?_ ?_
  · refine convRateInf_le_univ hk (hw_mono.pos 1) (fun hx₀' g ↦ ?_) hx₀ hcost
    exact infAnovaSolOp_compIncl hk ha (hw.bddAbove_weightSubset_eigval hk) hx₀'
      ⟨{1}, by simp [hw_mono.pos 1]⟩ g
  · rcases eq_or_lt_of_le (le_top : upperDecayRate w.γ ≤ ⊤) with htop | hup_lt_top
    · rw [htop, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
      exact le_top
    · have hup_gt1 : 1 < upperDecayRate w.γ :=
        lt_of_lt_of_le hw_low (lowerDecayRate_le_upperDecayRate hw_mono)
      let up : ℝ := (upperDecayRate w.γ).toReal
      have hup_eq : ENNReal.ofReal up = upperDecayRate w.γ := ENNReal.ofReal_toReal hup_lt_top.ne
      have hup_real_gt1 : 1 < up := by
        have h1 : (1 : ℝ≥0∞) < ENNReal.ofReal up := hup_eq.symm ▸ hup_gt1
        rwa [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one] at h1
      rw [show upperDecayRate w.γ / ENNReal.ofReal (2 * (1 + s)) =
          ENNReal.ofReal (up / (2 * (1 + s))) by
        rw [← hup_eq, ← ENNReal.ofReal_div_of_pos (by positivity)]]
      refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
      rcases eq_or_ne b ⊤ with rfl | hb_top
      · exact le_top
      · have hb_pos : 0 < b.toReal := by
          have hb' : (0 : ℝ≥0∞) < ENNReal.ofReal b.toReal :=
            lt_of_le_of_lt zero_le (by simpa [ENNReal.ofReal_toReal hb_top] using hb)
          exact pos_of_lt_ofReal hb'
        have hb_lt : up / (2 * (1 + s)) < b.toReal :=
          (ENNReal.ofReal_lt_ofReal_iff hb_pos).mp
            (by simpa [ENNReal.ofReal_toReal hb_top] using hb)
        have h2s_pos : 0 < 2 * (1 + s) := by positivity
        have hmul : up < 2 * (1 + s) * b.toReal := by
          have h := mul_lt_mul_of_pos_right hb_lt h2s_pos
          rwa [div_mul_cancel₀ _ h2s_pos.ne', mul_comm b.toReal (2 * (1 + s))] at h
        let p₁ : ℝ := (up + 2 * (1 + s) * b.toReal) / 2
        have hp₁_gt : up < p₁ := by dsimp only [p₁]; linarith
        have hp₁_pos : 0 < p₁ := (zero_lt_one.trans hup_real_gt1).trans hp₁_gt
        have hp₁_enn : upperDecayRate w.γ < ENNReal.ofReal p₁ :=
          hup_eq ▸ (ENNReal.ofReal_lt_ofReal_iff hp₁_pos).mpr hp₁_gt
        exact (convRateInf_le_of_upperDecayRate_lt hk ha hw_mono hw_low hcost hs hcost_ge
          hp₁_enn).trans ((ENNReal.ofReal_le_ofReal ((div_le_iff₀ h2s_pos).mpr
            (by dsimp only [p₁]; linarith))).trans_eq (ENNReal.ofReal_toReal hb_top))

/-- Theorem `th:ANOVA_rate` (two-sided convergence rate bounds): combined lower and upper bounds
on $r_\infty$ in ANOVA spaces under the NSS cost model. -/
theorem anova_convRate_bounds [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (ha : IsAnovaKernel ρ H₁) {w : ProductWeights} (hw_mono : IsMonotonePosNullSeq w.γ)
    (hw_low : 1 < lowerDecayRate w.γ) (hlam_low : 1 < lowerDecayRate (univEigval hk))
    {cost : ℕ → ℝ} (hcost : CostFn cost) {s : ℝ} (hs : 0 < s)
    (hcost_asymp : CostAsympPow cost s) :
    min (lowerDecayRate (univEigval hk) / 2)
          (lowerDecayRate w.γ / ENNReal.ofReal (2 * (1 + s))) ≤
        convRateInf (infAnovaSolOp hk ha
          ((isAssump2_of_pos_lowerDecayRate hk
            (lt_trans zero_lt_one hw_low)).bddAbove_weightSubset_eigval hk))
          cost ∧
      convRateInf (infAnovaSolOp hk ha
          ((isAssump2_of_pos_lowerDecayRate hk
            (lt_trans zero_lt_one hw_low)).bddAbove_weightSubset_eigval hk))
          cost ≤
        min (lowerDecayRate (univEigval hk) / 2)
          (upperDecayRate w.γ / ENNReal.ofReal (2 * (1 + s))) :=
  ⟨anova_convRate_lower hk ha hw_mono hw_low hlam_low hcost hs hcost_asymp,
    anova_convRate_upper hk ha hw_mono hw_low hcost hs hcost_asymp.costGePow⟩

end AnovaConvergenceRates

/-! ### Counterexample for Literal Unshifted `lem:M_eps_k` Item 3 when $\lambda_1 > 1$ -/

section AnovaCounterexample

private lemma summable_boolNat_of_pair {f : Bool × ℕ → ℝ}
    (ht : Summable fun n : ℕ ↦ f (true, n)) (hf : Summable fun n : ℕ ↦ f (false, n)) :
    Summable f := by
  let f₁ : Bool × ℕ → ℝ := fun x ↦ if x.1 then f x else 0
  let f₂ : Bool × ℕ → ℝ := fun x ↦ if x.1 then 0 else f x
  have hinj1 : Function.Injective fun n : ℕ ↦ (true, n) := fun _ _ h ↦ by simpa using h
  have hinj2 : Function.Injective fun n : ℕ ↦ (false, n) := fun _ _ h ↦ by simpa using h
  have h1 : Summable f₁ :=
    (hinj1.summable_iff fun x hx ↦ by
      rcases x with ⟨_ | _, n⟩
      · simp [f₁]
      · exact absurd ⟨n, rfl⟩ hx).mp (ht.congr fun n ↦ by simp [f₁])
  have h2 : Summable f₂ :=
    (hinj2.summable_iff fun x hx ↦ by
      rcases x with ⟨_ | _, n⟩
      · exact absurd ⟨n, rfl⟩ hx
      · simp [f₂]).mp (hf.congr fun n ↦ by simp [f₂])
  exact (h1.add h2).congr fun x ↦ by rcases x with ⟨_ | _, n⟩ <;> simp [f₁, f₂]

private lemma summable_boolNat_pair {f : Bool × ℕ → ℝ} (h : Summable f) :
    Summable (fun n : ℕ ↦ f (true, n)) ∧ Summable (fun n : ℕ ↦ f (false, n)) :=
  ⟨h.comp_injective fun _ _ h' ↦ by simpa using h',
   h.comp_injective fun _ _ h' ↦ by simpa using h'⟩

private lemma tsum_boolNat_eq {f : Bool × ℕ → ℝ} (h : Summable f) :
    ∑' x : Bool × ℕ, f x = (∑' n : ℕ, f (true, n)) + ∑' n : ℕ, f (false, n) := by
  let f₁ : Bool × ℕ → ℝ := fun x ↦ if x.1 then f x else 0
  let f₂ : Bool × ℕ → ℝ := fun x ↦ if x.1 then 0 else f x
  have hinj1 : Function.Injective fun n : ℕ ↦ (true, n) := fun _ _ h' ↦ by simpa using h'
  have hinj2 : Function.Injective fun n : ℕ ↦ (false, n) := fun _ _ h' ↦ by simpa using h'
  obtain ⟨ht, hf⟩ := summable_boolNat_pair h
  have h1 : Summable f₁ :=
    (hinj1.summable_iff fun x hx ↦ by
      rcases x with ⟨_ | _, n⟩
      · simp [f₁]
      · exact absurd ⟨n, rfl⟩ hx).mp (ht.congr fun n ↦ by simp [f₁])
  have h2 : Summable f₂ :=
    (hinj2.summable_iff fun x hx ↦ by
      rcases x with ⟨_ | _, n⟩
      · exact absurd ⟨n, rfl⟩ hx
      · simp [f₂]).mp (hf.congr fun n ↦ by simp [f₂])
  have heq : f = fun x ↦ f₁ x + f₂ x := by
    ext x; rcases x with ⟨_ | _, n⟩ <;> simp [f₁, f₂]
  conv_lhs => rw [heq, h1.tsum_add h2]
  have ht1 : ∑' x : Bool × ℕ, f₁ x = ∑' n : ℕ, f (true, n) :=
    (hinj1.tsum_eq fun x hx ↦ by
      rcases x with ⟨_ | _, n⟩
      · simp [Function.mem_support, f₁] at hx
      · exact ⟨n, rfl⟩).symm.trans (tsum_congr fun n ↦ by simp [f₁])
  have ht2 : ∑' x : Bool × ℕ, f₂ x = ∑' n : ℕ, f (false, n) :=
    (hinj2.tsum_eq fun x hx ↦ by
      rcases x with ⟨_ | _, n⟩
      · exact ⟨n, rfl⟩
      · simp [Function.mem_support, f₂] at hx).symm.trans (tsum_congr fun n ↦ by simp [f₂])
  rw [ht1, ht2]

/-- Probability weights on `Bool × ℕ`: $w(b, n) = \frac{1}{2} \cdot 2^{-(n+1)}$. -/
def anovaCeWeight (x : Bool × ℕ) : ℝ :=
  (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (x.2 + 1)

theorem anovaCeWeight_pos (x : Bool × ℕ) : 0 < anovaCeWeight x := by
  dsimp only [anovaCeWeight]; positivity

theorem summable_anovaCeWeight : Summable anovaCeWeight := by
  have h1 : Summable fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _).comp_injective
      Nat.succ_injective
  exact summable_boolNat_of_pair h1 h1

theorem tsum_anovaCeWeight : ∑' x : Bool × ℕ, anovaCeWeight x = 1 := by
  rw [tsum_boolNat_eq summable_anovaCeWeight]
  have h1 : ∑' n : ℕ, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) = 1 / 2 := by
    simp_rw [pow_succ', ← mul_assoc]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  change (∑' n : ℕ, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) +
      (∑' n : ℕ, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) = 1
  rw [h1]; norm_num

/-- Discrete probability measure $\rho_{\mathrm{A}}$ on `Bool × ℕ` with weights
`anovaCeWeight`. -/
def anovaCeMeasure : Measure (Bool × ℕ) :=
  Measure.sum fun x : Bool × ℕ ↦ ENNReal.ofReal (anovaCeWeight x) • Measure.dirac x

theorem anovaCeMeasure_apply_singleton (x : Bool × ℕ) :
    anovaCeMeasure {x} = ENNReal.ofReal (anovaCeWeight x) := by
  rw [anovaCeMeasure, Measure.sum_apply _ (MeasurableSet.singleton x)]
  have hterm (y : Bool × ℕ) : (ENNReal.ofReal (anovaCeWeight y) • Measure.dirac y) {x} =
      if y = x then ENNReal.ofReal (anovaCeWeight x) else 0 := by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply y {x}]
    split_ifs with h <;> simp_all
  simp_rw [hterm, tsum_ite_eq]

instance isProbabilityMeasure_anovaCeMeasure : IsProbabilityMeasure anovaCeMeasure where
  measure_univ := by
    rw [anovaCeMeasure, Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun x ↦ (anovaCeWeight_pos x).le)
      summable_anovaCeWeight, tsum_anovaCeWeight, ENNReal.ofReal_one]

theorem integral_anovaCeMeasure (g : Bool × ℕ → ℝ) :
    ∫ x : Bool × ℕ, g x ∂anovaCeMeasure = ∑' x : Bool × ℕ, anovaCeWeight x * g x := by
  have heq := integral_sum_dirac (X := Bool × ℕ) (E := ℝ) (x := id)
    (c := fun x ↦ ENNReal.ofReal (anovaCeWeight x)) (fun _ ↦ ENNReal.ofReal_ne_top) (f := g)
  rw [anovaCeMeasure]
  exact heq.trans (tsum_congr fun x ↦ by simp [(anovaCeWeight_pos x).le])

/-- Concrete ANOVA Hilbert space isomorphic to $\ell^2(\mathbb{N}^+)$ for the `lem:M_eps_k`
item 3 counterexample. -/
@[ext]
structure AnovaCeRKHS where
  /-- Underlying $\ell^2(\mathbb{N}^+)$ sequence. -/
  toLp : lp (fun _ : ℕ+ ↦ ℝ) 2

instance : Zero AnovaCeRKHS := ⟨⟨0⟩⟩
instance : Add AnovaCeRKHS := ⟨fun a b ↦ ⟨a.toLp + b.toLp⟩⟩
instance : Neg AnovaCeRKHS := ⟨fun a ↦ ⟨-a.toLp⟩⟩
instance : Sub AnovaCeRKHS := ⟨fun a b ↦ ⟨a.toLp - b.toLp⟩⟩
instance : SMul ℕ AnovaCeRKHS := ⟨fun n a ↦ ⟨n • a.toLp⟩⟩
instance : SMul ℤ AnovaCeRKHS := ⟨fun z a ↦ ⟨z • a.toLp⟩⟩
instance : SMul ℝ AnovaCeRKHS := ⟨fun r a ↦ ⟨r • a.toLp⟩⟩
instance : Norm AnovaCeRKHS := ⟨fun a ↦ ‖a.toLp‖⟩
instance : Dist AnovaCeRKHS := ⟨fun a b ↦ dist a.toLp b.toLp⟩
instance : Inner ℝ AnovaCeRKHS := ⟨fun a b ↦ ⟪a.toLp, b.toLp⟫⟩

instance : AddCommGroup AnovaCeRKHS where
  add_assoc a b c := AnovaCeRKHS.ext (add_assoc a.toLp b.toLp c.toLp)
  zero_add a := AnovaCeRKHS.ext (zero_add a.toLp)
  add_zero a := AnovaCeRKHS.ext (add_zero a.toLp)
  neg_add_cancel a := AnovaCeRKHS.ext (neg_add_cancel a.toLp)
  add_comm a b := AnovaCeRKHS.ext (add_comm a.toLp b.toLp)
  nsmul n a := ⟨n • a.toLp⟩
  nsmul_zero a := AnovaCeRKHS.ext (zero_smul ℕ a.toLp)
  nsmul_succ n a := AnovaCeRKHS.ext (succ_nsmul a.toLp n)
  zsmul z a := ⟨z • a.toLp⟩
  zsmul_zero' a := AnovaCeRKHS.ext (zero_smul ℤ a.toLp)
  zsmul_succ' n a := AnovaCeRKHS.ext (SubNegMonoid.zsmul_succ' n a.toLp)
  zsmul_neg' n a := AnovaCeRKHS.ext (SubNegMonoid.zsmul_neg' n a.toLp)

instance : MetricSpace AnovaCeRKHS where
  dist_self a := dist_self a.toLp
  dist_comm a b := dist_comm a.toLp b.toLp
  dist_triangle a b c := dist_triangle a.toLp b.toLp c.toLp
  eq_of_dist_eq_zero h := AnovaCeRKHS.ext (eq_of_dist_eq_zero h)

instance : NormedAddCommGroup AnovaCeRKHS where
  dist_eq a b := dist_eq_norm_neg_add a.toLp b.toLp

instance : NormedSpace ℝ AnovaCeRKHS where
  one_smul a := AnovaCeRKHS.ext (one_smul ℝ a.toLp)
  mul_smul r s a := AnovaCeRKHS.ext (mul_smul r s a.toLp)
  smul_zero r := AnovaCeRKHS.ext (smul_zero r)
  smul_add r a b := AnovaCeRKHS.ext (smul_add r a.toLp b.toLp)
  add_smul r s a := AnovaCeRKHS.ext (add_smul r s a.toLp)
  zero_smul a := AnovaCeRKHS.ext (zero_smul ℝ a.toLp)
  norm_smul_le r a := norm_smul_le r a.toLp

instance : InnerProductSpace ℝ AnovaCeRKHS where
  norm_sq_eq_re_inner a := norm_sq_eq_re_inner a.toLp
  conj_inner_symm a b := by
    rw [starRingEnd_apply, star_trivial]; exact real_inner_comm a.toLp b.toLp
  add_left a b c := inner_add_left a.toLp b.toLp c.toLp
  smul_left a b r := inner_smul_left a.toLp b.toLp r

@[simp] theorem norm_anovaCeRKHS (a : AnovaCeRKHS) : ‖a‖ = ‖a.toLp‖ := rfl
@[simp] theorem inner_anovaCeRKHS (a b : AnovaCeRKHS) : ⟪a, b⟫ = ⟪a.toLp, b.toLp⟫ := rfl

instance : CompleteSpace AnovaCeRKHS := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu' : CauchySeq (fun n ↦ (u n).toLp) :=
    Metric.cauchySeq_iff.mpr fun ε hε ↦ Metric.cauchySeq_iff.mp hu ε hε
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hu'
  exact ⟨⟨L⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ Metric.tendsto_atTop.mp hL ε hε⟩

/-- Kernel amplitude coefficient $10 \sqrt{2^{n+1}} / (n + 1)$ at index $n \in \mathbb{N}$ for
`AnovaCeRKHS`. -/
def anovaCeCoeff (n : ℕ) : ℝ :=
  10 * Real.sqrt ((2 : ℝ) ^ (n + 1)) / ((n : ℝ) + 1)

private lemma anovaCeCoeff_pos (n : ℕ) : 0 < anovaCeCoeff n := by
  dsimp only [anovaCeCoeff]; positivity

private lemma anovaCeCoeff_sq (n : ℕ) :
    (1 / 2 : ℝ) ^ (n + 1) * anovaCeCoeff n ^ 2 = 100 * ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
  have hc : anovaCeCoeff n ^ 2 = 100 * (2 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 2 := by
    dsimp only [anovaCeCoeff]
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    norm_num
  have h1 : (1 / 2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ (n + 1)) = 1 := by
    rw [← mul_pow]; norm_num
  have h2 : ((n : ℝ) + 1) ^ 2 = (((n + 1 : ℕ) : ℝ) ^ (2 : ℝ)) := by
    push_cast; norm_cast
  calc (1 / 2 : ℝ) ^ (n + 1) * anovaCeCoeff n ^ 2
      = (1 / 2 : ℝ) ^ (n + 1) * (100 * (2 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 2) := by rw [hc]
    _ = 100 * ((1 / 2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1)) / ((n : ℝ) + 1) ^ 2 := by ring
    _ = 100 / ((n + 1 : ℕ) : ℝ) ^ (2 : ℝ) := by rw [h1, h2]; ring
    _ = 100 * ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
        rw [Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv]

/-- Feature vector $k(\cdot, x) \in \mathrm{AnovaCeRKHS}$ for $x \in \mathrm{Bool} \times
\mathbb{N}$. -/
def anovaCeKerVec (x : Bool × ℕ) : AnovaCeRKHS :=
  ⟨lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 x.2.succPNat
    ((if x.1 then (1 : ℝ) else -1) * anovaCeCoeff x.2)⟩

private lemma anovaCe_inner_single_left (k : ℕ+) (r : ℝ) (x : lp (fun _ : ℕ+ ↦ ℝ) 2) :
    ⟪lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 k r, x⟫ = r * x k := by
  rw [lp.inner_single_left (𝕜 := ℝ) (G := fun _ : ℕ+ ↦ ℝ) k r x,
    RCLike.inner_apply, conj_trivial, mul_comm]

private lemma anovaCeKerVec_inner_eq_zero_imp {a : AnovaCeRKHS}
    (h : ∀ x : Bool × ℕ, ⟪anovaCeKerVec x, a⟫ = 0) : a = 0 := by
  refine AnovaCeRKHS.ext (lp.ext (funext fun k ↦ ?_))
  change a.toLp k = 0
  let n : ℕ := (k : ℕ) - 1
  have hn : n.succPNat = k :=
    PNat.eq (by change n + 1 = (k : ℕ); dsimp only [n]; have := k.pos; omega)
  have h0 := h (true, n)
  change ⟪lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 n.succPNat (1 * anovaCeCoeff n), a.toLp⟫ = 0 at h0
  rw [anovaCe_inner_single_left, hn, one_mul] at h0
  exact (mul_eq_zero.mp h0).resolve_left (anovaCeCoeff_pos n).ne'

instance : RKHS ℝ AnovaCeRKHS (Bool × ℕ) ℝ where
  coeCLM := ContinuousLinearMap.pi fun x : Bool × ℕ ↦ innerSL ℝ (anovaCeKerVec x)
  coeCLM_injective a b hab := by
    rw [← sub_eq_zero]
    refine anovaCeKerVec_inner_eq_zero_imp fun x ↦ ?_
    have hx := congrFun hab x
    simp only [ContinuousLinearMap.pi_apply, innerSL_apply_apply] at hx
    rw [inner_sub_right, hx, sub_self]

theorem anovaCe_apply (a : AnovaCeRKHS) (x : Bool × ℕ) :
    a x = (if x.1 then (1 : ℝ) else -1) * anovaCeCoeff x.2 * a.toLp x.2.succPNat := by
  change (ContinuousLinearMap.pi fun y : Bool × ℕ ↦ innerSL ℝ (anovaCeKerVec y)) a x = _
  simp only [ContinuousLinearMap.pi_apply, innerSL_apply_apply, inner_anovaCeRKHS]
  change ⟪lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 x.2.succPNat
    ((if x.1 then (1 : ℝ) else -1) * anovaCeCoeff x.2), a.toLp⟫ = _
  exact anovaCe_inner_single_left _ _ _

private lemma anovaCe_kerFun_eq (x : Bool × ℕ) :
    RKHS.kerFun AnovaCeRKHS x (1 : ℝ) = anovaCeKerVec x :=
  ext_inner_right ℝ fun a ↦ by
    rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one, anovaCe_apply]
    change _ = ⟪lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 x.2.succPNat
      ((if x.1 then (1 : ℝ) else -1) * anovaCeCoeff x.2), a.toLp⟫
    exact (anovaCe_inner_single_left _ _ _).symm

private lemma anovaCe_diag_eq (x : Bool × ℕ) :
    anovaCeWeight x * univKernel AnovaCeRKHS x x =
      (1 / 2 : ℝ) * 100 * ((x.2 + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
  rw [univKernel_def, scalarKernel_eq_inner, anovaCe_kerFun_eq x, real_inner_self_eq_norm_sq,
    norm_anovaCeRKHS]
  change anovaCeWeight x * ‖lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 x.2.succPNat
      ((if x.1 then (1 : ℝ) else -1) * anovaCeCoeff x.2)‖ ^ 2 = _
  rw [lp.norm_single (by norm_num), Real.norm_eq_abs, sq_abs, mul_pow]
  have hsgn : (if x.1 then (1 : ℝ) else -1) ^ 2 = 1 := by cases x.1 <;> norm_num
  rw [hsgn, one_mul, anovaCeWeight, mul_assoc, anovaCeCoeff_sq x.2]
  ring

private lemma summable_nat_inv_sq :
    Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
  have h1 : Summable fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℝ))⁻¹ :=
    Real.summable_nat_rpow_inv.mpr one_lt_two
  refine ((summable_nat_add_iff 1).mpr h1).congr fun n ↦ ?_
  rw [Real.rpow_neg (Nat.cast_nonneg _)]

/-- Minimal univariate kernel assumptions hold for `(anovaCeMeasure, AnovaCeRKHS)`. -/
theorem anovaCe_hk : IsUnivariateKernel anovaCeMeasure AnovaCeRKHS where
  disjoint_const c := by
    rintro ⟨f, hf⟩
    have ht := hf (true, 0); have hfl := hf (false, 0)
    rw [anovaCe_apply] at ht hfl
    simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul] at ht hfl
    linarith
  measurable_eval f := measurable_of_countable _
  integrable_diag := by
    have hsum_nat : Summable fun n : ℕ ↦
        (1 / 2 : ℝ) * 100 * ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) :=
      summable_nat_inv_sq.mul_left _
    have hsum : Summable fun x : Bool × ℕ ↦ anovaCeWeight x * univKernel AnovaCeRKHS x x := by
      simp_rw [anovaCe_diag_eq]
      exact summable_boolNat_of_pair hsum_nat hsum_nat
    have hsum' : Summable fun x : Bool × ℕ ↦
        (ENNReal.ofReal (anovaCeWeight x)).toReal * ‖univKernel AnovaCeRKHS x x‖ := by
      refine hsum.congr fun x ↦ ?_
      rw [ENNReal.toReal_ofReal (anovaCeWeight_pos x).le, Real.norm_eq_abs, abs_of_nonneg (by
        rw [univKernel_def]; exact scalarKernel_diag_nonneg (H := AnovaCeRKHS) x)]
    exact integrable_sum_dirac (x := id) (c := fun x ↦ ENNReal.ofReal (anovaCeWeight x))
      (fun _ ↦ ENNReal.ofReal_ne_top) hsum'
  ker_solOp_eq_bot f hf := by
    obtain ⟨s, hs, hfs⟩ := Filter.eventually_iff_exists_mem.mp hf
    refine RKHS.ext fun x ↦ ?_
    rw [RKHS.coe_zero, Pi.zero_apply]; by_contra hne
    have hmeas0 := measure_mono_null (Set.singleton_subset_iff.mpr fun hxs ↦ hne (hfs x hxs))
      (ae_iff.mp hs)
    rw [anovaCeMeasure_apply_singleton] at hmeas0
    exact (ENNReal.ofReal_pos.mpr (anovaCeWeight_pos x)).ne' hmeas0
  infinite_dim hfin := by
    let b : Fin (Module.finrank ℝ AnovaCeRKHS + 1) → AnovaCeRKHS :=
      fun i ↦ ⟨lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 i.1.succPNat (1 : ℝ)⟩
    have hb_orth : Orthonormal ℝ b := by
      refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · change ‖lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 i.1.succPNat (1 : ℝ)‖ = 1
        rw [lp.norm_single (by norm_num), Real.norm_eq_abs, abs_one]
      · have hne : i.1.succPNat ≠ j.1.succPNat := fun heq ↦ hij (Fin.ext (by
          have := congrArg (fun k : ℕ+ ↦ (k : ℕ)) heq
          simp only [Nat.succPNat_coe] at this; omega))
        change ⟪lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 i.1.succPNat (1 : ℝ),
            lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 j.1.succPNat (1 : ℝ)⟫ = 0
        rw [anovaCe_inner_single_left, lp.coeFn_single, Pi.single_eq_of_ne hne, mul_zero]
    have hcard := hb_orth.linearIndependent.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard; omega

private lemma summable_anovaCe_sq (f : AnovaCeRKHS) :
    Summable fun x : Bool × ℕ ↦ anovaCeWeight x * f x ^ 2 := by
  have hle : ∀ x : Bool × ℕ,
      anovaCeWeight x * f x ^ 2 ≤
        ((1 / 2 : ℝ) * 100 * ‖f‖ ^ 2) * ((x.2 + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := fun x ↦ by
    have hfk : |f.toLp x.2.succPNat| ≤ ‖f‖ := by
      simpa only [norm_anovaCeRKHS, Real.norm_eq_abs] using
        lp.norm_apply_le_norm (p := (2 : ℝ≥0∞)) (by norm_num) f.toLp x.2.succPNat
    have hfk2 : f.toLp x.2.succPNat ^ 2 ≤ ‖f‖ ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hfk 2
    rw [anovaCe_apply, mul_pow, mul_pow]
    have hsgn : (if x.1 then (1 : ℝ) else -1) ^ 2 = 1 := by cases x.1 <;> norm_num
    rw [hsgn, one_mul, anovaCeWeight, mul_assoc, ← mul_assoc ((1 / 2 : ℝ) ^ (x.2 + 1)),
      anovaCeCoeff_sq x.2]
    calc (1 / 2 : ℝ) * (100 * ((x.2 + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * f.toLp x.2.succPNat ^ 2)
        ≤ (1 / 2 : ℝ) * (100 * ((x.2 + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * ‖f‖ ^ 2) := by
          gcongr
      _ = ((1 / 2 : ℝ) * 100 * ‖f‖ ^ 2) * ((x.2 + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by ring
  have hsum_nat : Summable fun n : ℕ ↦
      ((1 / 2 : ℝ) * 100 * ‖f‖ ^ 2) * ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) :=
    summable_nat_inv_sq.mul_left _
  exact (summable_boolNat_of_pair hsum_nat hsum_nat).of_nonneg_of_le
    (fun x ↦ mul_nonneg (anovaCeWeight_pos x).le (sq_nonneg _)) hle

/-- `(anovaCeMeasure, AnovaCeRKHS)` satisfies the ANOVA condition `def:ANOVA_kern`. -/
theorem anovaCe_isAnova : IsAnovaKernel anovaCeMeasure AnovaCeRKHS := by
  refine (anovaKernel_iff_forall_integral_zero anovaCe_hk).mpr fun f ↦ ?_
  rw [integral_anovaCeMeasure]
  have hsum : Summable fun x : Bool × ℕ ↦ anovaCeWeight x * f x := by
    have hbound : Summable fun x : Bool × ℕ ↦
        (1 / 2 : ℝ) * (anovaCeWeight x + anovaCeWeight x * f x ^ 2) :=
      (summable_anovaCeWeight.add (summable_anovaCe_sq f)).mul_left (1 / 2)
    refine hbound.of_norm_bounded fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (anovaCeWeight_pos x)]
    have h2 : 2 * |f x| ≤ 1 + f x ^ 2 := by
      nlinarith [sq_nonneg (1 - |f x|), sq_abs (f x)]
    have h3 := mul_le_mul_of_nonneg_left h2 (anovaCeWeight_pos x).le
    linarith
  rw [tsum_boolNat_eq hsum]
  have hpair : ∀ n : ℕ,
      anovaCeWeight (true, n) * f (true, n) + anovaCeWeight (false, n) * f (false, n) = 0 := by
    intro n
    rw [anovaCe_apply, anovaCe_apply]
    simp only [anovaCeWeight, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]
    ring
  rw [← (summable_boolNat_pair hsum).1.tsum_add (summable_boolNat_pair hsum).2]
  simp [hpair]

private lemma norm_univKerSolOp_anovaCe_sq (f : AnovaCeRKHS) :
    ‖univKerSolOp anovaCe_hk f‖ ^ 2 =
      ∑' k : ℕ+, 100 * (k : ℝ) ^ (-2 : ℝ) * f.toLp k ^ 2 := by
  rw [norm_univKerSolOp_sq_eq_integral, integral_anovaCeMeasure,
    tsum_boolNat_eq (summable_anovaCe_sq f)]
  have hsum := summable_boolNat_pair (summable_anovaCe_sq f)
  rw [← hsum.1.tsum_add hsum.2]
  have hterm : ∀ n : ℕ,
      anovaCeWeight (true, n) * f (true, n) ^ 2 + anovaCeWeight (false, n) * f (false, n) ^ 2 =
        100 * ((n.succPNat : ℕ+) : ℝ) ^ (-2 : ℝ) * f.toLp n.succPNat ^ 2 := fun n ↦ by
    rw [anovaCe_apply, anovaCe_apply]
    simp only [anovaCeWeight, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul,
      Nat.succPNat_coe]
    have hcoeff := anovaCeCoeff_sq n
    calc (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) * (anovaCeCoeff n * f.toLp n.succPNat) ^ 2 +
          (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) * (-(anovaCeCoeff n) * f.toLp n.succPNat) ^ 2
        = ((1 / 2 : ℝ) ^ (n + 1) * anovaCeCoeff n ^ 2) * f.toLp n.succPNat ^ 2 := by ring
      _ = 100 * ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * f.toLp n.succPNat ^ 2 := by rw [hcoeff]
  simp_rw [hterm]
  exact Equiv.pnatEquivNat.symm.tsum_eq
    fun k : ℕ+ ↦ 100 * (k : ℝ) ^ (-2 : ℝ) * f.toLp k ^ 2

/-- Exact univariate eigenvalues of $W_1$ on `AnovaCeRKHS`: $\lambda_k = 100 k^{-2}$. -/
theorem univEigval_anovaCeHk (k : ℕ+) :
    univEigval anovaCe_hk k = 100 * (k : ℝ) ^ (-2 : ℝ) := by
  let n : ℕ := (k : ℕ) - 1
  have hk_eq : (⟨n + 1, Nat.succ_pos n⟩ : ℕ+) = k :=
    Subtype.ext (by change n + 1 = (k : ℕ); dsimp only [n]; have := k.pos; omega)
  have hsqrt : Real.sqrt (univEigval anovaCe_hk k) = 10 / (k : ℝ) := by
    conv_lhs => rw [← hk_eq, ← univKerNthMinError_eq anovaCe_hk n]
    apply le_antisymm
    · let b : Fin n → AnovaCeRKHS :=
        fun i ↦ ⟨lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 i.1.succPNat (1 : ℝ)⟩
      let A : UnivKerLinAlgo anovaCeMeasure AnovaCeRKHS :=
        { n := n
          η := b
          g := fun i ↦ univKerSolOp anovaCe_hk (b i) }
      have hmin : univKerNthMinError anovaCe_hk n ≤
          worstCaseError (univKerSolOp anovaCe_hk) A.eval :=
        csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact worstCaseError_nonneg _ _⟩ ⟨A, le_rfl, rfl⟩
      refine hmin.trans (worstCaseError_le_of_bound _ _ (by positivity) fun f ↦ ?_)
      let s : AnovaCeRKHS := ∑ i : Fin n, ⟪b i, f⟫ • b i
      let r : AnovaCeRKHS := f - s
      have hb_orth : Orthonormal ℝ b := by
        refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
        · change ‖lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 i.1.succPNat (1 : ℝ)‖ = 1
          rw [lp.norm_single (by norm_num), Real.norm_eq_abs, abs_one]
        · have hne : i.1.succPNat ≠ j.1.succPNat := fun heq ↦ hij (Fin.ext (by
            have := congrArg (fun m : ℕ+ ↦ (m : ℕ)) heq
            simp only [Nat.succPNat_coe] at this; omega))
          change ⟪lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 i.1.succPNat (1 : ℝ),
              lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 j.1.succPNat (1 : ℝ)⟫ = 0
          rw [anovaCe_inner_single_left, lp.coeFn_single, Pi.single_eq_of_ne hne, mul_zero]
      have hdiff : univKerSolOp anovaCe_hk f - A.eval f = univKerSolOp anovaCe_hk r := by
        rw [map_sub, sub_right_inj, UnivKerLinAlgo.eval_apply, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [A, map_smul]
      have hr_orth : ∀ i : Fin n, ⟪b i, r⟫ = 0 := fun i ↦ by
        change ⟪b i, f - ∑ j : Fin n, ⟪b j, f⟫ • b j⟫ = 0
        rw [inner_sub_right, inner_sum, Finset.sum_eq_single i]
        · rw [inner_smul_right, real_inner_self_eq_norm_sq, hb_orth.1 i, one_pow, mul_one,
            sub_self]
        · intro j _ hji; rw [inner_smul_right, hb_orth.2 hji.symm, mul_zero]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      have hr_norm_le : ‖r‖ ≤ ‖f‖ := by
        refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        have hsr : ⟪s, r⟫ = 0 := by
          dsimp only [s]; rw [sum_inner]
          exact Finset.sum_eq_zero fun i _ ↦ by
            rw [inner_smul_left, RCLike.conj_to_real, hr_orth i, mul_zero]
        have hf_sq : ‖f‖ ^ 2 = ‖s‖ ^ 2 + ‖r‖ ^ 2 := by
          rw [show f = s + r from (add_sub_cancel _ _).symm, norm_add_sq_real, hsr, mul_zero,
            add_zero]
        linarith [sq_nonneg ‖s‖]
      have hr_toLp_le (m : ℕ+) (hm : (m : ℕ) ≤ n) : r.toLp m = 0 := by
        have hm1 : 1 ≤ (m : ℕ) := m.pos
        let i : Fin n := ⟨(m : ℕ) - 1, by omega⟩
        have hi_eq : i.1.succPNat = m :=
          PNat.eq (by change (m : ℕ) - 1 + 1 = (m : ℕ); omega)
        have h0 := hr_orth i
        rw [inner_anovaCeRKHS] at h0
        have h0' : ⟪lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 i.1.succPNat (1 : ℝ), r.toLp⟫ = 0 := h0
        rwa [hi_eq, anovaCe_inner_single_left, one_mul] at h0'
      rw [hdiff]
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [norm_univKerSolOp_anovaCe_sq r]
      have hterm : ∀ m : ℕ+,
          100 * (m : ℝ) ^ (-2 : ℝ) * r.toLp m ^ 2 ≤
            (100 * (k : ℝ) ^ (-2 : ℝ)) * r.toLp m ^ 2 := fun m ↦ by
        by_cases hmn : (m : ℕ) ≤ n
        · simp [hr_toLp_le m hmn]
        · have hkm : k ≤ m := by
            change (k : ℕ) ≤ (m : ℕ); dsimp only [n] at hmn; have := k.pos; omega
          have hm_le := Real.rpow_le_rpow_of_nonpos (by exact_mod_cast k.pos : (0 : ℝ) < (k : ℝ))
            (by exact_mod_cast hkm : (k : ℝ) ≤ (m : ℝ)) (by norm_num : (-2 : ℝ) ≤ 0)
          gcongr
      have hsum_r : Summable fun m : ℕ+ ↦ r.toLp m ^ 2 := by
        have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
          (lp.memℓp r.toLp).summable hp
      have hsum_lhs : Summable fun m : ℕ+ ↦ 100 * (m : ℝ) ^ (-2 : ℝ) * r.toLp m ^ 2 :=
        (hsum_r.mul_left (100 * (k : ℝ) ^ (-2 : ℝ))).of_nonneg_of_le
          (fun _ ↦ by positivity) hterm
      have hr_tsum : ∑' m : ℕ+, r.toLp m ^ 2 = ‖r‖ ^ 2 := by
        have hlp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) r.toLp
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at hlp
        rw [norm_anovaCeRKHS]
        exact hlp.symm
      calc ∑' m : ℕ+, 100 * (m : ℝ) ^ (-2 : ℝ) * r.toLp m ^ 2
          ≤ ∑' m : ℕ+, (100 * (k : ℝ) ^ (-2 : ℝ)) * r.toLp m ^ 2 :=
            hsum_lhs.tsum_le_tsum hterm (hsum_r.mul_left _)
        _ = (100 * (k : ℝ) ^ (-2 : ℝ)) * ‖r‖ ^ 2 := by rw [tsum_mul_left, hr_tsum]
        _ ≤ (100 * (k : ℝ) ^ (-2 : ℝ)) * ‖f‖ ^ 2 := by
            gcongr
        _ = (10 / (k : ℝ) * ‖f‖) ^ 2 := by
            have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast k.pos
            rw [Real.rpow_neg hkpos.le, Real.rpow_two]; field_simp; ring
    · have heval0 : ({ n := 0, η := Fin.elim0, g := Fin.elim0 } :
          UnivKerLinAlgo anovaCeMeasure AnovaCeRKHS).eval = 0 := by
        ext f; simp
      refine le_csInf ⟨‖univKerSolOp anovaCe_hk‖, { n := 0, η := Fin.elim0, g := Fin.elim0 },
          Nat.zero_le n, by rw [worstCaseError_def, heval0, sub_zero]⟩ ?_
      rintro _ ⟨A, hAn, rfl⟩
      let b : Fin (n + 1) → AnovaCeRKHS :=
        fun i ↦ ⟨lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 i.1.succPNat (1 : ℝ)⟩
      have hb_orth : Orthonormal ℝ b := by
        refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
        · change ‖lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 i.1.succPNat (1 : ℝ)‖ = 1
          rw [lp.norm_single (by norm_num), Real.norm_eq_abs, abs_one]
        · have hne : i.1.succPNat ≠ j.1.succPNat := fun heq ↦ hij (Fin.ext (by
            have := congrArg (fun m : ℕ+ ↦ (m : ℕ)) heq
            simp only [Nat.succPNat_coe] at this; omega))
          change ⟪lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 i.1.succPNat (1 : ℝ),
              lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 j.1.succPNat (1 : ℝ)⟫ = 0
          rw [anovaCe_inner_single_left, lp.coeFn_single, Pi.single_eq_of_ne hne, mul_zero]
      let L : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin A.n → ℝ) :=
        { toFun := fun c j ↦ ⟪A.η j, ∑ i : Fin (n + 1), c i • b i⟫
          map_add' := fun c₁ c₂ ↦ by ext j; simp [Finset.sum_add_distrib, add_smul, inner_add_right]
          map_smul' := fun r c ↦ by
            ext j; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            simp_rw [mul_smul, ← Finset.smul_sum, inner_smul_right] }
      have hker_ne : LinearMap.ker L ≠ ⊥ := by
        intro hbot
        have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
        simp only [Module.finrank_fin_fun] at hle
        omega
      obtain ⟨c₀, hc₀_mem, hc₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      let sqSum : ℝ := ∑ i : Fin (n + 1), c₀ i ^ 2
      have hsq_pos : 0 < sqSum := by
        have hne0 : ∃ i : Fin (n + 1), c₀ i ≠ 0 := by
          by_contra! hall; exact hc₀_ne (funext hall)
        obtain ⟨i₀, hi₀⟩ := hne0
        exact lt_of_lt_of_le (sq_pos_iff.mpr hi₀)
          (Finset.single_le_sum (fun i _ ↦ sq_nonneg (c₀ i)) (Finset.mem_univ i₀))
      let c : Fin (n + 1) → ℝ := (Real.sqrt sqSum)⁻¹ • c₀
      have hc_sq : ∑ i : Fin (n + 1), c i ^ 2 = 1 := by
        calc ∑ i : Fin (n + 1), ((Real.sqrt sqSum)⁻¹ * c₀ i) ^ 2
            = ((Real.sqrt sqSum) ^ 2)⁻¹ * ∑ i : Fin (n + 1), c₀ i ^ 2 := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
          _ = sqSum⁻¹ * sqSum := by rw [Real.sq_sqrt hsq_pos.le]
          _ = 1 := inv_mul_cancel₀ hsq_pos.ne'
      let f : AnovaCeRKHS := ∑ i : Fin (n + 1), c i • b i
      have hf_norm : ‖f‖ = 1 := by
        refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp ?_
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        have horth : ∀ i : Fin (n + 1), ⟪c i • b i, f⟫ = c i ^ 2 := fun i ↦ by
          rw [inner_sum, Finset.sum_eq_single i]
          · rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
              real_inner_self_eq_norm_sq, hb_orth.1 i, one_pow, mul_one, sq]
          · intro j _ hji; rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
              hb_orth.2 hji.symm, mul_zero, mul_zero]
          · intro hnot; exact (hnot (Finset.mem_univ i)).elim
        rw [Finset.sum_congr rfl fun i _ ↦ horth i, hc_sq]
      have hA_eval : A.eval f = 0 := by
        have hker_c : L c = 0 := by
          change L ((Real.sqrt sqSum)⁻¹ • c₀) = 0
          rw [map_smul, LinearMap.mem_ker.mp hc₀_mem, smul_zero]
        rw [UnivKerLinAlgo.eval_apply]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hj : ⟪A.η j, f⟫ = 0 := congrFun hker_c j
        rw [hj, zero_smul]
      have hf_toLp : ∀ m : ℕ+, f.toLp m =
          if hm : (m : ℕ) ≤ n + 1 then c ⟨(m : ℕ) - 1, by omega⟩ else 0 := fun m ↦ by
        have hsum_lp : f.toLp = ∑ i : Fin (n + 1), c i • (b i).toLp := by
          change (∑ i : Fin (n + 1), c i • b i).toLp = _
          induction Finset.univ (α := Fin (n + 1)) using Finset.induction with
          | empty => rfl
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            exact congrArg₂ (· + ·) rfl ih
        rw [hsum_lp, lp.coeFn_sum, Finset.sum_apply]
        dsimp only [b]
        simp_rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_single, Pi.single_apply]
        split_ifs with hm
        · rw [Finset.sum_eq_single ⟨(m : ℕ) - 1, by omega⟩]
          · have h1 : (⟨(m : ℕ) - 1, by omega⟩ : Fin (n + 1)).1.succPNat = m :=
              PNat.eq (by change (m : ℕ) - 1 + 1 = (m : ℕ); have := m.pos; omega)
            simp [h1]
          · intro i _ hi
            have hne : m ≠ i.1.succPNat := fun heq ↦ hi (Fin.ext (by
              have := congrArg (fun p : ℕ+ ↦ (p : ℕ)) heq
              rw [Nat.succPNat_coe] at this; have := m.pos; dsimp only; omega))
            simp [hne]
          · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        · refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hne : m ≠ i.1.succPNat := fun heq ↦ hm (by
            have := congrArg (fun p : ℕ+ ↦ (p : ℕ)) heq
            rw [Nat.succPNat_coe] at this; have := i.isLt; omega)
          simp [hne]
      have hS_sq : (10 / (k : ℝ)) ^ 2 ≤ ‖univKerSolOp anovaCe_hk f - A.eval f‖ ^ 2 := by
        rw [hA_eval, sub_zero, norm_univKerSolOp_anovaCe_sq f]
        let S₀ : Finset ℕ+ := Finset.univ.image fun i : Fin (n + 1) ↦ i.1.succPNat
        have hinj : Function.Injective (fun i : Fin (n + 1) ↦ i.1.succPNat) := fun a b h ↦
          Fin.ext (by
            have := congrArg (fun p : ℕ+ ↦ (p : ℕ)) h
            simpa [Nat.succPNat_coe] using this)
        have hsum_f : Summable fun m : ℕ+ ↦ 100 * (m : ℝ) ^ (-2 : ℝ) * f.toLp m ^ 2 := by
          refine summable_of_ne_finset_zero (s := S₀) fun m hm ↦ ?_
          have hnot : ¬ (m : ℕ) ≤ n + 1 := fun hle ↦ hm (Finset.mem_image.mpr
            ⟨⟨(m : ℕ) - 1, by omega⟩, Finset.mem_univ _, PNat.eq (by
              dsimp only; rw [Nat.succPNat_coe]; have := m.pos; omega)⟩)
          simp [hf_toLp m, hnot]
        rw [tsum_eq_sum (s := S₀) fun m hm ↦ by
          have hnot : ¬ (m : ℕ) ≤ n + 1 := fun hle ↦ hm (Finset.mem_image.mpr
            ⟨⟨(m : ℕ) - 1, by omega⟩, Finset.mem_univ _, PNat.eq (by
              dsimp only; rw [Nat.succPNat_coe]; have := m.pos; omega)⟩)
          simp [hf_toLp m, hnot]]
        rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]
        have hterm_ge : ∀ i : Fin (n + 1),
            100 * (k : ℝ) ^ (-2 : ℝ) * c i ^ 2 ≤
              100 * (i.1.succPNat : ℝ) ^ (-2 : ℝ) * f.toLp i.1.succPNat ^ 2 := fun i ↦ by
          have hi_le : i.1.succPNat ≤ k := by
            change (i.1.succPNat : ℕ) ≤ (k : ℕ)
            dsimp only [n]; rw [Nat.succPNat_coe]; have := k.pos; omega
          have hi_f : f.toLp i.1.succPNat = c i := by
            have hle : (i.1.succPNat : ℕ) ≤ n + 1 := by
              rw [Nat.succPNat_coe]; have := i.isLt; omega
            rw [hf_toLp]
            split_ifs
            congr 1
          rw [hi_f]
          have hpow := Real.rpow_le_rpow_of_nonpos
            (by exact_mod_cast i.1.succPNat.pos : (0 : ℝ) < (i.1.succPNat : ℝ))
            (by exact_mod_cast hi_le : (i.1.succPNat : ℝ) ≤ (k : ℝ)) (by norm_num : (-2 : ℝ) ≤ 0)
          gcongr
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast k.pos
        calc (10 / (k : ℝ)) ^ 2
            = (100 * (k : ℝ) ^ (-2 : ℝ)) * ∑ i : Fin (n + 1), c i ^ 2 := by
              rw [hc_sq, mul_one, Real.rpow_neg hkpos.le, Real.rpow_two]; field_simp; norm_num
          _ = ∑ i : Fin (n + 1), 100 * (k : ℝ) ^ (-2 : ℝ) * c i ^ 2 := by
              rw [Finset.mul_sum]
          _ ≤ ∑ i : Fin (n + 1), 100 * (i.1.succPNat : ℝ) ^ (-2 : ℝ) * f.toLp i.1.succPNat ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ hterm_ge i
      calc 10 / (k : ℝ) ≤ ‖univKerSolOp anovaCe_hk f - A.eval f‖ :=
            (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hS_sq
        _ ≤ worstCaseError (univKerSolOp anovaCe_hk) A.eval * ‖f‖ :=
            norm_sub_le_worstCaseError _ _ f
        _ = worstCaseError (univKerSolOp anovaCe_hk) A.eval := by rw [hf_norm, mul_one]
  have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hsqrt
  rw [Real.sq_sqrt (univEigval_pos anovaCe_hk k).le, div_pow] at hsq
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast k.pos
  rw [hsq, Real.rpow_neg hkpos.le, Real.rpow_two]; field_simp; norm_num

/-- Lower and upper polynomial decay rates of `univEigval anovaCe_hk` both equal $2$. -/
theorem anovaCeEigval_decayRates :
    lowerDecayRate (univEigval anovaCe_hk) = ENNReal.ofReal 2 ∧
      upperDecayRate (univEigval anovaCe_hk) = ENNReal.ofReal 2 := by
  refine polylog_decay_rates (α := 2) (c₁ := 100) (c₂ := 100) (β₁ := 0) (β₂ := 0) (by norm_num)
    (fun k ↦ univEigval_pos anovaCe_hk k) ?_
  refine Filter.eventually_atTop.mpr ⟨1, fun k _ ↦ ?_⟩
  simp [univEigval_anovaCeHk]

/-- Product weights $\gamma_j = j^{-2}$ for the `lem:M_eps_k` item 3 counterexample. -/
def anovaCeWeights : ProductWeights where
  γ j := (j : ℝ) ^ (-2 : ℝ)
  γ_antitone i j hij := Real.rpow_le_rpow_of_nonpos (by exact_mod_cast i.pos)
    (by exact_mod_cast hij) (by norm_num)
  γ_one_le := by norm_num
  γ_nonneg j := Real.rpow_nonneg (Nat.cast_nonneg _) _

@[simp] theorem anovaCeWeights_apply (j : ℕ+) : anovaCeWeights.γ j = (j : ℝ) ^ (-2 : ℝ) := by
  unfold anovaCeWeights; rfl

theorem anovaCeWeights_pos (j : ℕ+) : 0 < anovaCeWeights.γ j := by
  rw [anovaCeWeights_apply]; exact Real.rpow_pos_of_pos (by exact_mod_cast j.pos) _

theorem anovaCeWeights_isMonotonePosNullSeq : IsMonotonePosNullSeq anovaCeWeights.γ := by
  refine (isMonotonePosNullSeq_def _).mpr ⟨(isPosNullSeq_def _).mpr ⟨anovaCeWeights_pos, ?_⟩,
    anovaCeWeights.γ_antitone⟩
  have hcast : Tendsto (fun j : ℕ+ ↦ (j : ℝ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨⟨Nat.ceil b + 1, Nat.succ_pos _⟩, fun j hj ↦ ?_⟩
    have hj_nat : Nat.ceil b + 1 ≤ (j : ℕ) := hj
    exact (Nat.le_ceil b).trans (by exact_mod_cast le_trans (by omega) hj_nat)
  exact ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp hcast).congr
    fun j ↦ (anovaCeWeights_apply j).symm

/-- Lower and upper polynomial decay rates of `anovaCeWeights` both equal $2$. -/
theorem anovaCeWeights_decayRates :
    lowerDecayRate anovaCeWeights.γ = ENNReal.ofReal 2 ∧
      upperDecayRate anovaCeWeights.γ = ENNReal.ofReal 2 := by
  refine polylog_decay_rates (α := 2) (c₁ := 1) (c₂ := 1) (β₁ := 0) (β₂ := 0) zero_lt_one
    anovaCeWeights_pos ?_
  refine Filter.eventually_atTop.mpr ⟨1, fun k _ ↦ ?_⟩
  simp

/-- Non-vacuity check: `(Bool × ℕ, anovaCeMeasure, AnovaCeRKHS, anovaCeWeights)` satisfies all
standing Section 2 and Section 3 ANOVA hypotheses jointly (with $\lambda_1 = 100 > 1$). -/
theorem anovaCe_standing_hypotheses :
    IsProbabilityMeasure anovaCeMeasure ∧
      IsUnivariateKernel anovaCeMeasure AnovaCeRKHS ∧
      IsAnovaKernel anovaCeMeasure AnovaCeRKHS ∧
      IsMonotonePosNullSeq anovaCeWeights.γ ∧
      1 < lowerDecayRate anovaCeWeights.γ ∧
      upperDecayRate anovaCeWeights.γ < ⊤ ∧
      1 < lowerDecayRate (univEigval anovaCe_hk) ∧
      upperDecayRate (univEigval anovaCe_hk) < ⊤ ∧
      IsAssump2 anovaCe_hk anovaCeWeights :=
  ⟨isProbabilityMeasure_anovaCeMeasure, anovaCe_hk, anovaCe_isAnova,
    anovaCeWeights_isMonotonePosNullSeq,
    by rw [anovaCeWeights_decayRates.1, ← ENNReal.ofReal_one]
       exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_two).mpr one_lt_two,
    by rw [anovaCeWeights_decayRates.2]; exact ENNReal.ofReal_lt_top,
    by rw [anovaCeEigval_decayRates.1, ← ENNReal.ofReal_one]
       exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_two).mpr one_lt_two,
    by rw [anovaCeEigval_decayRates.2]; exact ENNReal.ofReal_lt_top,
    isAssump2_of_pos_lowerDecayRate anovaCe_hk
      (by rw [anovaCeWeights_decayRates.1]; exact ENNReal.ofReal_pos.mpr zero_lt_two)⟩

/-- Counterexample to the literal unshifted lower bound of Lemma 5, item 3: on the
standing-hypothesis ANOVA space `(Bool × ℕ, anovaCeMeasure, AnovaCeRKHS, anovaCeWeights)`
($\lambda_j = 100 j^{-2}$, $\gamma_j = j^{-2}$), taking
$q_1 = 3 > 2 = d_{\boldsymbol{\lambda}}^{\mathrm{up}}$ refutes the literal unshifted claim at
$k = 15$ and $\varepsilon = \sqrt{200/225} \in (0, 1)$, where $k \le m_\varepsilon$ yet
$\overline{M}(\varepsilon, k) = \emptyset$. -/
theorem lem_M_eps_k_item3_literal_false :
    let hw := anovaCe_standing_hypotheses.2.2.2.2.2.2.2.2
    ¬ (∃ c₁ : ℝ, 0 < c₁ ∧ ∀ ε : ℝ, ∀ hε : 0 < ε, ε < 1 → ∀ k : ℕ+,
        (k : ℕ) ≤ maxOptLevel anovaCe_hk hw ε hε →
          c₁ * anovaCeWeights.γ k ^ (1 / (3 : ℝ)) * ε ^ (-2 / (3 : ℝ)) ≤
            ((anovaOptBarFinset anovaCe_hk anovaCeWeights ε hε k).card : ℝ)) := by
  intro hw ⟨c₁, hc₁, hbound⟩
  let ε : ℝ := Real.sqrt (200 / 225)
  have hε : 0 < ε := Real.sqrt_pos.mpr (by norm_num)
  have hε1 : ε < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hε_sq : ε ^ 2 = 200 / 225 := Real.sq_sqrt (by norm_num)
  let u : Finset ℕ+ := {1, 15}
  have h1_15 : (1 : ℕ+) ≠ 15 := by decide
  let ua : ActiveSubsets anovaCeWeights := ⟨u, by
    rw [weightSubset_def, Finset.prod_pair h1_15]
    exact mul_pos (anovaCeWeights_pos 1) (anovaCeWeights_pos 15)⟩
  let p : (v : ActiveSubsets anovaCeWeights) × (v.1 → ℕ+) := ⟨ua, fun _ ↦ 1⟩
  have hp_mem : p ∈ anovaOptFinset anovaCe_hk hw ε hε := by
    rw [mem_anovaOptFinset_iff]
    change ε ^ 2 < weightSubset anovaCeWeights u * prodEigval (univEigval anovaCe_hk) u (fun _ ↦ 1)
    rw [weightSubset_def, Finset.prod_pair h1_15, prodEigval_def, Finset.prod_const,
      Finset.card_univ, Fintype.card_coe, Finset.card_pair h1_15, anovaCeWeights_apply,
      anovaCeWeights_apply, univEigval_anovaCeHk 1, hε_sq]
    norm_num
  have h15_le : ((15 : ℕ+) : ℕ) ≤ maxOptLevel anovaCe_hk hw ε hε := by
    have hmax := finsetMax_le_maxOptLevel anovaCe_hk hw hε hp_mem
    have hfin : finsetMax p.1.1 = 15 := by
      refine le_antisymm ?_ (le_finsetMax (Finset.mem_insert_of_mem (Finset.mem_singleton_self 15)))
      refine Finset.sup_le fun i hi ↦ ?_
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · norm_num
      · rw [Finset.mem_singleton.mp hi']; norm_num
    simpa [hfin] using hmax
  have hbar_empty : anovaOptBarFinset anovaCe_hk anovaCeWeights ε hε 15 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro j hj
    rw [mem_anovaOptBarFinset_iff, anovaCeWeights_apply, univEigval_anovaCeHk j, hε_sq] at hj
    have hj_le : (j : ℝ) ^ (-2 : ℝ) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1)
        (by exact_mod_cast j.pos : (1 : ℝ) ≤ (j : ℝ)) (by norm_num : (-2 : ℝ) ≤ 0)
    have hprod_le : ((15 : ℕ+) : ℝ) ^ (-2 : ℝ) * (100 * (j : ℝ) ^ (-2 : ℝ)) ≤ 100 / 225 := by
      have h15 : ((15 : ℕ+) : ℝ) ^ (-2 : ℝ) = 1 / 225 := by norm_num
      rw [h15]; nlinarith
    linarith
  have hle := hbound ε hε hε1 15 h15_le
  rw [hbar_empty, Finset.card_empty, Nat.cast_zero] at hle
  have hpos_lhs : 0 < c₁ * anovaCeWeights.γ 15 ^ (1 / (3 : ℝ)) * ε ^ (-2 / (3 : ℝ)) :=
    mul_pos (mul_pos hc₁ (Real.rpow_pos_of_pos (anovaCeWeights_pos 15) _))
      (Real.rpow_pos_of_pos hε _)
  linarith

end AnovaCounterexample

end Papers.arxiv_2301_13177
