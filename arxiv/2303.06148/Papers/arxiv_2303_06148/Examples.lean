module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrius Grigutis, "Probabilistic Overview
   of Probabilities of Default for Low Default Portfolios by K. Pluto and D. Tasche",
   arXiv:2303.06148 (v1), https://arxiv.org/abs/2303.06148v1, DOI:
   https://doi.org/10.17721/1812-5409.2023/2.7. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_06148/README.md.
-/

public import Papers.arxiv_2303_06148.BetaBinomialEquiv

/-!
# Method of Conservatism and Numerical Examples for Low Default Portfolios

Formalizes the method of conservatism (Section 2.2), Clopper–Pearson and Pluto–Tasche upper
confidence bounds (`\eqref{p_est_no_syst}`, `\eqref{p_est_syst}`), monotonicity of the
Clopper–Pearson upper bound with respect to defaults and obligors, and the worked portfolio
examples and upper-bound reversal phenomenon in Section 5 of Andrius
Grigutis, *Probabilistic Overview of Probabilities of Default for Low Default Portfolios by
K. Pluto and D. Tasche* (`arXiv:2303.06148v1`).

## Main declarations

- `Papers.arxiv_2303_06148.conservatismTotalObligors`,
  `Papers.arxiv_2303_06148.conservatismCumDefaults`,
  `Papers.arxiv_2303_06148.conservatism_antitone_obligors`,
  `Papers.arxiv_2303_06148.conservatism_antitone_defaults`,
  `Papers.arxiv_2303_06148.conservatism_cumDefaults_lt_total`:
  cumulative obligor and expected-default counts under the method of conservatism (`Section 2.2`).
- `Papers.arxiv_2303_06148.clopperPearsonUpperBound`,
  `Papers.arxiv_2303_06148.plutoTascheUpperBound`,
  `Papers.arxiv_2303_06148.plutoTascheUpperBound_lt_iff_mixInvCDF_gt`,
  `Papers.arxiv_2303_06148.clopperPearsonUpperBound_mono_defaults`,
  `Papers.arxiv_2303_06148.clopperPearsonUpperBound_anti_obligors`:
  upper confidence bounds `\eqref{p_est_no_syst}` and `\eqref{p_est_syst}`, quantile-ordering
  equivalence, and monotonicity of `clopperPearsonUpperBound` in `k` and `n`.
- `Papers.arxiv_2303_06148.example1Obligors`, `Papers.arxiv_2303_06148.example1Defaults`,
  `Papers.arxiv_2303_06148.example1_suffix_params`,
  `Papers.arxiv_2303_06148.example1_table1_γ_half_bounds`:
  Example 1 suffix parameters and Table 1 bounds at $\gamma = 0.5$.
- `Papers.arxiv_2303_06148.example2Obligors`, `Papers.arxiv_2303_06148.example2Defaults`,
  `Papers.arxiv_2303_06148.example2_suffix_params`,
  `Papers.arxiv_2303_06148.example2_table4_reversal`:
  Example 2 suffix parameters and the Table 4 upper-bound reversal
  between rating grades $C$ and $D$ at $\gamma = 0.5$.

## Source correspondence

`elsarticle-template-harv.tex` (`arXiv:2303.06148v1`):
- Section 2.1 (`\eqref{p_est_no_syst}`) and Section 2.2 (`\eqref{p_est_syst}`):
  `clopperPearsonUpperBound`, `plutoTascheUpperBound`.
- Section 2.2: `conservatismTotalObligors`, `conservatismCumDefaults`,
  `conservatism_antitone_obligors`, `conservatism_antitone_defaults`,
  `conservatism_cumDefaults_lt_total`.
- Section 5 (`\label{sec:examples}`, Example 1 `\label{old_example}`, Table 1, Example 2
  `\label{new_example}`, Table 4, line 751): `example1Obligors`, `example1Defaults`,
  `example1_suffix_params`, `example1_table1_γ_half_bounds`, `example2Obligors`,
  `example2Defaults`, `example2_suffix_params`, `example2_table4_reversal`,
  `plutoTascheUpperBound_lt_iff_mixInvCDF_gt`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace Papers.arxiv_2303_06148

/-! ### Method of Conservatism -/

/-- Cumulative number of obligors $\sum_{m \ge j} n_m$ in rating classes at least as risky as
`j` under the method of conservatism (`Section 2.2`). -/
def conservatismTotalObligors {l : ℕ} (n : Fin l → ℕ) (j : Fin l) : ℕ :=
  ∑ m ∈ Finset.univ.filter (fun m : Fin l ↦ j ≤ m), n m

/-- Definitional unfolding of `conservatismTotalObligors`. -/
theorem conservatismTotalObligors_def {l : ℕ} (n : Fin l → ℕ) (j : Fin l) :
    conservatismTotalObligors n j =
      ∑ m ∈ Finset.univ.filter (fun m : Fin l ↦ j ≤ m), n m := by rfl

/-- Pointwise evaluation of `conservatismTotalObligors`. -/
@[simp, grind =]
theorem conservatismTotalObligors_apply {l : ℕ} (n : Fin l → ℕ) (j : Fin l) :
    conservatismTotalObligors n j =
      ∑ m ∈ Finset.univ.filter (fun m : Fin l ↦ j ≤ m), n m := by rfl

/-- Cumulative number of expected defaults $\sum_{m \ge j} k_m$ in rating classes at least as
risky as `j` under the method of conservatism (`Section 2.2`). -/
def conservatismCumDefaults {l : ℕ} (k : Fin l → ℕ) (j : Fin l) : ℕ :=
  ∑ m ∈ Finset.univ.filter (fun m : Fin l ↦ j ≤ m), k m

/-- Definitional unfolding of `conservatismCumDefaults`. -/
theorem conservatismCumDefaults_def {l : ℕ} (k : Fin l → ℕ) (j : Fin l) :
    conservatismCumDefaults k j =
      ∑ m ∈ Finset.univ.filter (fun m : Fin l ↦ j ≤ m), k m := by rfl

/-- Pointwise evaluation of `conservatismCumDefaults`. -/
@[simp, grind =]
theorem conservatismCumDefaults_apply {l : ℕ} (k : Fin l → ℕ) (j : Fin l) :
    conservatismCumDefaults k j =
      ∑ m ∈ Finset.univ.filter (fun m : Fin l ↦ j ≤ m), k m := by rfl

/-- At the lowest-risk class `0`, `conservatismTotalObligors` sums over the entire portfolio
(`Section 2.2`). -/
theorem conservatismTotalObligors_zero {l : ℕ} (hl : 0 < l) (n : Fin l → ℕ) :
    conservatismTotalObligors n ⟨0, hl⟩ = ∑ m, n m := by
  have h : (Finset.univ.filter fun m : Fin l ↦ (⟨0, hl⟩ : Fin l) ≤ m) = Finset.univ := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Fin.le_iff_val_le_val.mpr (Nat.zero_le m.val)
  rw [conservatismTotalObligors_apply, h]

/-- At the lowest-risk class `0`, `conservatismCumDefaults` sums over the entire portfolio
(`Section 2.2`). -/
theorem conservatismCumDefaults_zero {l : ℕ} (hl : 0 < l) (k : Fin l → ℕ) :
    conservatismCumDefaults k ⟨0, hl⟩ = ∑ m, k m := by
  have h : (Finset.univ.filter fun m : Fin l ↦ (⟨0, hl⟩ : Fin l) ≤ m) = Finset.univ := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Fin.le_iff_val_le_val.mpr (Nat.zero_le m.val)
  rw [conservatismCumDefaults_apply, h]

/-- The cumulative obligor count `conservatismTotalObligors n` is antitone in the risk-class
index: higher-risk rating classes pool fewer obligors (`Section 2.2`). -/
theorem conservatism_antitone_obligors {l : ℕ} (n : Fin l → ℕ) :
    Antitone (conservatismTotalObligors n) := by
  intro i j hij
  simp only [conservatismTotalObligors_apply]
  exact Finset.sum_le_sum_of_subset fun m hm ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ m, le_trans hij (Finset.mem_filter.mp hm).2⟩

/-- The cumulative expected-default count `conservatismCumDefaults k` is antitone in the
risk-class index (`Section 2.2`). -/
theorem conservatism_antitone_defaults {l : ℕ} (k : Fin l → ℕ) :
    Antitone (conservatismCumDefaults k) := by
  intro i j hij
  simp only [conservatismCumDefaults_apply]
  exact Finset.sum_le_sum_of_subset fun m hm ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ m, le_trans hij (Finset.mem_filter.mp hm).2⟩

/-- If every rating class at least as risky as `j` satisfies `k m ≤ n m` and at least one such
class has `k m₀ < n m₀` (in particular when `k j < n j`), then the pooled default count is
strictly smaller than the pooled obligor count (`Section 2.2`). -/
theorem conservatism_cumDefaults_lt_total {l : ℕ} {n k : Fin l → ℕ} {j : Fin l}
    (hle : ∀ m, j ≤ m → k m ≤ n m) (hlt : ∃ m₀, j ≤ m₀ ∧ k m₀ < n m₀) :
    conservatismCumDefaults k j < conservatismTotalObligors n j := by
  simp only [conservatismCumDefaults_apply, conservatismTotalObligors_apply]
  obtain ⟨m₀, hjm₀, hm₀⟩ := hlt
  exact Finset.sum_lt_sum (fun m hm ↦ hle m (Finset.mem_filter.mp hm).2)
    ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_univ m₀, hjm₀⟩, hm₀⟩

/-! ### Clopper–Pearson and Pluto–Tasche Upper Bounds -/

/-- Clopper–Pearson upper confidence bound
$1 - \mathcal{B}^{-1}_{n - k,\, k + 1}(1 - \gamma)$ for the default probability under
independent obligors (`\eqref{p_est_no_syst}`). -/
noncomputable def clopperPearsonUpperBound (n k : ℕ) (γ : ℝ) : ℝ :=
  1 - TauCeti.inverseRegularizedIncompleteBeta ((n : ℝ) - (k : ℝ)) ((k : ℝ) + 1) (1 - γ)

/-- Definitional unfolding of `clopperPearsonUpperBound`. -/
theorem clopperPearsonUpperBound_def (n k : ℕ) (γ : ℝ) :
    clopperPearsonUpperBound n k γ =
      1 - TauCeti.inverseRegularizedIncompleteBeta ((n : ℝ) - (k : ℝ)) ((k : ℝ) + 1) (1 - γ) := by
  rfl

/-- Pointwise evaluation of `clopperPearsonUpperBound`. -/
@[simp, grind =]
theorem clopperPearsonUpperBound_apply (n k : ℕ) (γ : ℝ) :
    clopperPearsonUpperBound n k γ =
      1 - TauCeti.inverseRegularizedIncompleteBeta ((n : ℝ) - (k : ℝ)) ((k : ℝ) + 1) (1 - γ) := by
  rfl

/-- Pluto–Tasche upper confidence bound
$1 - \Phi\left(\sqrt{1 - \varrho}\, F^{-1}_{n - k,\, k + 1,\, \varrho}(1 - \gamma)\right)$
for the default probability under a single Gaussian systematic risk factor (`\eqref{p_est_syst}`).
-/
noncomputable def plutoTascheUpperBound (n k : ℕ) (ρ γ : ℝ) : ℝ :=
  1 - stdNormCDF
    (√(1 - ρ) * plutoTascheMixInvCDF ((n : ℝ) - (k : ℝ)) ((k : ℝ) + 1) ρ (1 - γ))

/-- Definitional unfolding of `plutoTascheUpperBound`. -/
theorem plutoTascheUpperBound_def (n k : ℕ) (ρ γ : ℝ) :
    plutoTascheUpperBound n k ρ γ =
      1 - stdNormCDF
        (√(1 - ρ) * plutoTascheMixInvCDF ((n : ℝ) - (k : ℝ)) ((k : ℝ) + 1) ρ (1 - γ)) := by
  rfl

/-- Pointwise evaluation of `plutoTascheUpperBound`. -/
@[simp, grind =]
theorem plutoTascheUpperBound_apply (n k : ℕ) (ρ γ : ℝ) :
    plutoTascheUpperBound n k ρ γ =
      1 - stdNormCDF
        (√(1 - ρ) * plutoTascheMixInvCDF ((n : ℝ) - (k : ℝ)) ((k : ℝ) + 1) ρ (1 - γ)) := by
  rfl

/-- Comparison equivalence for Pluto–Tasche upper confidence bounds (`Section 5`, line 751):
for $\varrho < 1$,
$p_{n_1, k_1} < p_{n_2, k_2} \iff
F^{-1}_{n_2 - k_2,\, k_2 + 1,\, \varrho}(1 - \gamma) <
F^{-1}_{n_1 - k_1,\, k_1 + 1,\, \varrho}(1 - \gamma)$. -/
theorem plutoTascheUpperBound_lt_iff_mixInvCDF_gt
    (n₁ k₁ n₂ k₂ : ℕ) {ρ γ : ℝ} (hρ1 : ρ < 1) :
    plutoTascheUpperBound n₁ k₁ ρ γ < plutoTascheUpperBound n₂ k₂ ρ γ ↔
      plutoTascheMixInvCDF ((n₂ : ℝ) - (k₂ : ℝ)) ((k₂ : ℝ) + 1) ρ (1 - γ) <
        plutoTascheMixInvCDF ((n₁ : ℝ) - (k₁ : ℝ)) ((k₁ : ℝ) + 1) ρ (1 - γ) := by
  have hsqrt : 0 < √(1 - ρ) := Real.sqrt_pos.mpr (sub_pos.mpr hρ1)
  simp only [plutoTascheUpperBound_apply, sub_lt_sub_iff_left,
    strictMono_stdNormCDF.lt_iff_lt, mul_lt_mul_iff_right₀ hsqrt]

/-- Binomial–beta cumulative distribution identity
$\mathcal{B}_{n - k,\, k + 1}(1 - p) = \mathcal{B}in_{n, p}(k)$ for $k < n$ and $p \in [0, 1]$
(`Proposition 1`). -/
theorem regularizedIncompleteBeta_eq_binomCDF {n k : ℕ} (hk : k < n)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    TauCeti.regularizedIncompleteBeta ((n : ℝ) - (k : ℝ)) ((k : ℝ) + 1) (1 - p) =
      binomCDF n k p := by
  rcases hp0.eq_or_lt with rfl | hp0'
  · have ha : 0 < (n : ℝ) - (k : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hk)
    have hb : 0 < (k : ℝ) + 1 := by positivity
    rw [sub_zero, TauCeti.regularizedIncompleteBeta_eq_one_of_one_le ha.le hb le_rfl]
    symm
    rw [binomCDF_apply, Finset.sum_eq_single 0]
    · simp [binomPMF_apply]
    · intro i _ hi
      simp [binomPMF_apply, zero_pow hi]
    · simp
  · rcases hp1.eq_or_lt with rfl | hp1'
    · have ha : (n : ℝ) - (k : ℝ) ≠ 0 := (sub_pos.mpr (Nat.cast_lt.mpr hk)).ne'
      rw [sub_self, TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos ha _ le_rfl]
      symm
      rw [binomCDF_apply, Finset.sum_eq_zero]
      intro i hi
      rw [Finset.mem_range] at hi
      simp [binomPMF_apply, zero_pow (by omega : n - i ≠ 0)]
    · exact (binomCDF_eq_regularizedIncompleteBeta hk ⟨hp0', hp1'⟩).2

/-- Galois equivalence $p \le 1 - \mathcal{B}^{-1}_{n - k, k + 1}(1 - \gamma) \iff
1 - \gamma \le \mathcal{B}in_{n, p}(k)$ for $k < n$ and $\gamma, p \in (0, 1)$. -/
theorem le_clopperPearsonUpperBound_iff {n k : ℕ} (hk : k < n)
    {γ p : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    p ≤ clopperPearsonUpperBound n k γ ↔ 1 - γ ≤ binomCDF n k p := by
  have ha : 0 < (n : ℝ) - (k : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hk)
  have hb : 0 < (k : ℝ) + 1 := by positivity
  rw [clopperPearsonUpperBound_apply, le_sub_comm,
    TauCeti.inverseRegularizedIncompleteBeta_le_iff ha hb (sub_pos.mpr hγ1) (sub_lt_self 1 hγ0),
    regularizedIncompleteBeta_eq_binomCDF hk hp0.le hp1.le]

/-- Strict Galois equivalence $1 - \mathcal{B}^{-1}_{n - k, k + 1}(1 - \gamma) < p \iff
\mathcal{B}in_{n, p}(k) < 1 - \gamma$ for $k < n$ and $\gamma, p \in (0, 1)$. -/
theorem clopperPearsonUpperBound_lt_iff {n k : ℕ} (hk : k < n)
    {γ p : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    clopperPearsonUpperBound n k γ < p ↔ binomCDF n k p < 1 - γ := by
  rw [← not_le, ← not_le, le_clopperPearsonUpperBound_iff hk hγ0 hγ1 hp0 hp1]

/-- Strict Galois equivalence $p < 1 - \mathcal{B}^{-1}_{n - k, k + 1}(1 - \gamma) \iff
1 - \gamma < \mathcal{B}in_{n, p}(k)$ for $k < n$ and $\gamma, p \in (0, 1)$. -/
theorem lt_clopperPearsonUpperBound_iff {n k : ℕ} (hk : k < n)
    {γ p : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    p < clopperPearsonUpperBound n k γ ↔ 1 - γ < binomCDF n k p := by
  have ha : 0 < (n : ℝ) - (k : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hk)
  have hb : 0 < (k : ℝ) + 1 := by positivity
  have hu0 : 0 < 1 - γ := sub_pos.mpr hγ1
  have hu1 : 1 - γ < 1 := sub_lt_self 1 hγ0
  rw [clopperPearsonUpperBound_apply, lt_sub_comm,
    ← regularizedIncompleteBeta_eq_binomCDF hk hp0.le hp1.le]
  set x := TauCeti.inverseRegularizedIncompleteBeta ((n : ℝ) - (k : ℝ)) ((k : ℝ) + 1) (1 - γ)
  have hx := TauCeti.inverseRegularizedIncompleteBeta_mem_Ioo ha hb hu0 hu1
  have hinv := TauCeti.regularizedIncompleteBeta_inverse ha hb hu0 hu1
  constructor
  · intro hlt
    rw [← hinv]
    exact TauCeti.strictMonoOn_regularizedIncompleteBeta ha hb
      ⟨hx.1.le, hx.2.le⟩ ⟨sub_nonneg.mpr hp1.le, sub_le_self 1 hp0.le⟩ hlt
  · intro hlt
    by_contra hle
    push Not at hle
    have hmon := TauCeti.regularizedIncompleteBeta_monotone ((n : ℝ) - (k : ℝ)) ((k : ℝ) + 1) hle
    rw [hinv] at hmon
    linarith

private lemma regularizedIncompleteBeta_step_lt {a b x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx0 : 0 < x) (hx1 : x < 1) :
    TauCeti.regularizedIncompleteBeta (a + 1) b x <
      TauCeti.regularizedIncompleteBeta a (b + 1) x := by
  have hL := TauCeti.regularizedIncompleteBeta_add_one_left ha hb hx0.le hx1.le
  have hR := TauCeti.regularizedIncompleteBeta_add_one_right ha hb hx0.le hx1.le
  have hbeta : 0 < ProbabilityTheory.beta a b := ProbabilityTheory.beta_pos ha hb
  have hnum : 0 < x ^ a * (1 - x) ^ b :=
    mul_pos (Real.rpow_pos_of_pos hx0 a) (Real.rpow_pos_of_pos (sub_pos.mpr hx1) b)
  have hpos1 : 0 < x ^ a * (1 - x) ^ b / (a * ProbabilityTheory.beta a b) :=
    div_pos hnum (mul_pos ha hbeta)
  have hpos2 : 0 < x ^ a * (1 - x) ^ b / (b * ProbabilityTheory.beta a b) :=
    div_pos hnum (mul_pos hb hbeta)
  linarith

/-- For fixed `n` and `γ ∈ (0, 1)`, `clopperPearsonUpperBound n k γ` is strictly increasing in
`k < n` (`Section 2.1`, via `TauCeti.regularizedIncompleteBeta_add_one_left` and
`regularizedIncompleteBeta_add_one_right`). -/
theorem clopperPearsonUpperBound_strictMono_defaults {n k₁ k₂ : ℕ}
    (hk₁₂ : k₁ < k₂) (hk₂ : k₂ < n) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    clopperPearsonUpperBound n k₁ γ < clopperPearsonUpperBound n k₂ γ := by
  have hstep : ∀ k, k + 1 < n →
      clopperPearsonUpperBound n k γ < clopperPearsonUpperBound n (k + 1) γ := by
    intro k hk
    have ha : 0 < (n : ℝ) - ((k : ℝ) + 1) := by
      have : ((k + 1 : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hk
      push_cast at this; linarith
    have hb : 0 < (k : ℝ) + 1 := by positivity
    have hu0 : 0 < 1 - γ := sub_pos.mpr hγ1
    have hu1 : 1 - γ < 1 := sub_lt_self 1 hγ0
    set x₁ := TauCeti.inverseRegularizedIncompleteBeta ((n : ℝ) - (k : ℝ)) ((k : ℝ) + 1) (1 - γ)
    set x₂ := TauCeti.inverseRegularizedIncompleteBeta
      ((n : ℝ) - ((k + 1 : ℕ) : ℝ)) (((k + 1 : ℕ) : ℝ) + 1) (1 - γ)
    have ha1 : (n : ℝ) - ((k : ℝ) + 1) + 1 = (n : ℝ) - (k : ℝ) := by ring
    have hb1 : (k : ℝ) + 1 + 1 = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    have hsub : (n : ℝ) - ((k + 1 : ℕ) : ℝ) = (n : ℝ) - ((k : ℝ) + 1) := by push_cast; ring
    have hx₁_mem : x₁ ∈ Ioo (0 : ℝ) 1 :=
      TauCeti.inverseRegularizedIncompleteBeta_mem_Ioo (by linarith) hb hu0 hu1
    have hx₂_mem : x₂ ∈ Ioo (0 : ℝ) 1 :=
      TauCeti.inverseRegularizedIncompleteBeta_mem_Ioo (by linarith) (by linarith) hu0 hu1
    have hx₁_eq :
        TauCeti.regularizedIncompleteBeta ((n : ℝ) - ((k : ℝ) + 1) + 1) ((k : ℝ) + 1) x₁ =
          1 - γ := by
      rw [ha1]; exact TauCeti.regularizedIncompleteBeta_inverse (by linarith) hb hu0 hu1
    have hx₂_eq :
        TauCeti.regularizedIncompleteBeta ((n : ℝ) - ((k : ℝ) + 1)) ((k : ℝ) + 1 + 1) x₂ =
          1 - γ := by
      rw [← hsub, hb1]
      exact TauCeti.regularizedIncompleteBeta_inverse (by linarith) (by linarith) hu0 hu1
    have hlt_beta :
        TauCeti.regularizedIncompleteBeta ((n : ℝ) - ((k : ℝ) + 1)) ((k : ℝ) + 1 + 1) x₂ <
          TauCeti.regularizedIncompleteBeta ((n : ℝ) - ((k : ℝ) + 1)) ((k : ℝ) + 1 + 1) x₁ := by
      rw [hx₂_eq, ← hx₁_eq]
      exact regularizedIncompleteBeta_step_lt ha hb hx₁_mem.1 hx₁_mem.2
    have hx₂₁ : x₂ < x₁ := by
      by_contra hle
      push Not at hle
      have := TauCeti.strictMonoOn_regularizedIncompleteBeta ha (by linarith : 0 < (k : ℝ) + 1 + 1)
        |>.monotoneOn ⟨hx₁_mem.1.le, hx₁_mem.2.le⟩ ⟨hx₂_mem.1.le, hx₂_mem.2.le⟩ hle
      linarith
    simp only [clopperPearsonUpperBound_apply]
    linarith
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hk₁₂
  induction d with
  | zero => exact hstep k₁ hk₂
  | succ d ih =>
    have heq : k₁ + (d + 1) + 1 = (k₁ + d + 1) + 1 := by ring
    rw [heq] at hk₂ ⊢
    exact lt_trans (ih (by omega) (by omega)) (hstep (k₁ + d + 1) hk₂)

/-- For fixed `n` and `γ ∈ (0, 1)`, `clopperPearsonUpperBound n k γ` is monotone in `k < n`
(`Section 2.1`). -/
theorem clopperPearsonUpperBound_mono_defaults {n k₁ k₂ : ℕ}
    (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ < n) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    clopperPearsonUpperBound n k₁ γ ≤ clopperPearsonUpperBound n k₂ γ := by
  rcases hk₁₂.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (clopperPearsonUpperBound_strictMono_defaults hlt hk₂ hγ0 hγ1).le

/-- For fixed `k` and `γ ∈ (0, 1)`, `clopperPearsonUpperBound n k γ` is strictly decreasing in
`n > k` (`Section 2.1`, via `TauCeti.regularizedIncompleteBeta_add_one_left`). -/
theorem clopperPearsonUpperBound_strictAnti_obligors {k n₁ n₂ : ℕ}
    (hk : k < n₁) (hn₁₂ : n₁ < n₂) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    clopperPearsonUpperBound n₂ k γ < clopperPearsonUpperBound n₁ k γ := by
  have hstep : ∀ n, k < n →
      clopperPearsonUpperBound (n + 1) k γ < clopperPearsonUpperBound n k γ := by
    intro n hn
    have ha : 0 < (n : ℝ) - (k : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hn)
    have hb : 0 < (k : ℝ) + 1 := by positivity
    have hu0 : 0 < 1 - γ := sub_pos.mpr hγ1
    have hu1 : 1 - γ < 1 := sub_lt_self 1 hγ0
    set x₁ := TauCeti.inverseRegularizedIncompleteBeta ((n : ℝ) - (k : ℝ)) ((k : ℝ) + 1) (1 - γ)
    set x₂ := TauCeti.inverseRegularizedIncompleteBeta
      (((n + 1 : ℕ) : ℝ) - (k : ℝ)) ((k : ℝ) + 1) (1 - γ)
    have ha1 : ((n + 1 : ℕ) : ℝ) - (k : ℝ) = (n : ℝ) - (k : ℝ) + 1 := by push_cast; ring
    have hx₁_mem : x₁ ∈ Ioo (0 : ℝ) 1 :=
      TauCeti.inverseRegularizedIncompleteBeta_mem_Ioo ha hb hu0 hu1
    have hx₂_mem : x₂ ∈ Ioo (0 : ℝ) 1 :=
      TauCeti.inverseRegularizedIncompleteBeta_mem_Ioo (by linarith) hb hu0 hu1
    have hx₁_eq : TauCeti.regularizedIncompleteBeta ((n : ℝ) - (k : ℝ)) ((k : ℝ) + 1) x₁ = 1 - γ :=
      TauCeti.regularizedIncompleteBeta_inverse ha hb hu0 hu1
    have hx₂_eq : TauCeti.regularizedIncompleteBeta ((n : ℝ) - (k : ℝ) + 1) ((k : ℝ) + 1) x₂ =
        1 - γ := by
      rw [← ha1]; exact TauCeti.regularizedIncompleteBeta_inverse (by linarith) hb hu0 hu1
    have hL := TauCeti.regularizedIncompleteBeta_add_one_left ha hb hx₂_mem.1.le hx₂_mem.2.le
    have hbeta : 0 < ProbabilityTheory.beta ((n : ℝ) - (k : ℝ)) ((k : ℝ) + 1) :=
      ProbabilityTheory.beta_pos ha hb
    have hnum : 0 < x₂ ^ ((n : ℝ) - (k : ℝ)) * (1 - x₂) ^ ((k : ℝ) + 1) :=
      mul_pos (Real.rpow_pos_of_pos hx₂_mem.1 _)
        (Real.rpow_pos_of_pos (sub_pos.mpr hx₂_mem.2) _)
    have hpos : 0 < x₂ ^ ((n : ℝ) - (k : ℝ)) * (1 - x₂) ^ ((k : ℝ) + 1) /
        (((n : ℝ) - (k : ℝ)) * ProbabilityTheory.beta ((n : ℝ) - (k : ℝ)) ((k : ℝ) + 1)) :=
      div_pos hnum (mul_pos ha hbeta)
    have hlt_beta : TauCeti.regularizedIncompleteBeta ((n : ℝ) - (k : ℝ)) ((k : ℝ) + 1) x₁ <
        TauCeti.regularizedIncompleteBeta ((n : ℝ) - (k : ℝ)) ((k : ℝ) + 1) x₂ := by
      linarith
    have hx₁₂ : x₁ < x₂ := by
      by_contra hle
      push Not at hle
      have := TauCeti.strictMonoOn_regularizedIncompleteBeta ha hb
        |>.monotoneOn ⟨hx₂_mem.1.le, hx₂_mem.2.le⟩ ⟨hx₁_mem.1.le, hx₁_mem.2.le⟩ hle
      linarith
    simp only [clopperPearsonUpperBound_apply]
    linarith
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hn₁₂
  induction d with
  | zero => exact hstep n₁ hk
  | succ d ih =>
    have heq : n₁ + (d + 1) + 1 = (n₁ + d + 1) + 1 := by ring
    rw [heq]
    exact lt_trans (hstep (n₁ + d + 1) (by omega)) (ih (by omega))

/-- For fixed `k` and `γ ∈ (0, 1)`, `clopperPearsonUpperBound n k γ` is antitone in `n > k`
(`Section 2.1`). -/
theorem clopperPearsonUpperBound_anti_obligors {k n₁ n₂ : ℕ}
    (hk : k < n₁) (hn₁₂ : n₁ ≤ n₂) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    clopperPearsonUpperBound n₂ k γ ≤ clopperPearsonUpperBound n₁ k γ := by
  rcases hn₁₂.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (clopperPearsonUpperBound_strictAnti_obligors hk hlt hγ0 hγ1).le

/-! ### Exact Rational Reduction for `binomCDF` -/

private def fastPowAux (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | fuel + 1, e + 1 =>
    let half := fastPowAux b fuel ((e + 1) / 2)
    if (e + 1) % 2 = 0 then half * half else b * (half * half)

private def fastPow (b e : ℕ) : ℕ :=
  fastPowAux b e e

private lemma fastPowAux_eq (b fuel e : ℕ) (h : e ≤ fuel) :
    fastPowAux b fuel e = b ^ e := by
  induction fuel generalizing e with
  | zero =>
    have he : e = 0 := by omega
    subst he
    simp [fastPowAux]
  | succ fuel ih =>
    cases e with
    | zero => simp [fastPowAux]
    | succ e =>
      rw [fastPowAux]
      have hlt : (e + 1) / 2 ≤ fuel := by omega
      rw [ih _ hlt]
      have hdiv : 2 * ((e + 1) / 2) + (e + 1) % 2 = e + 1 := Nat.div_add_mod (e + 1) 2
      split_ifs with hmod
      · rw [← sq, ← pow_mul]
        congr 1
        omega
      · rw [← sq, ← pow_mul, ← pow_succ']
        congr 1
        omega

private lemma fastPow_eq (b e : ℕ) : fastPow b e = b ^ e :=
  fastPowAux_eq b e e le_rfl

private def fastChoose (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => fastChoose n k * (n - k) / (k + 1)

private lemma fastChoose_eq (n k : ℕ) : fastChoose n k = n.choose k := by
  induction k with
  | zero => simp [fastChoose]
  | succ k ih =>
    rw [fastChoose, ih, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos k)]

private def binomCDFNum (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, b => fastPow (b - a) n
  | k + 1, a, b =>
    binomCDFNum n k a b +
      fastChoose n (k + 1) * fastPow a (k + 1) * fastPow (b - a) (n - (k + 1))

private lemma binomCDF_rat_eq {n k a b : ℕ} (hk : k ≤ n) (ha : a ≤ b) (hb : 0 < b) :
    binomCDF n k ((a : ℝ) / (b : ℝ)) =
      (binomCDFNum n k a b : ℝ) / ((fastPow b n : ℕ) : ℝ) := by
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hsub : 1 - (a : ℝ) / (b : ℝ) = ((b - a : ℕ) : ℝ) / (b : ℝ) := by
    rw [Nat.cast_sub ha]
    field_simp [hb0]
  induction k with
  | zero =>
    rw [binomCDF_zero, binomCDFNum, fastPow_eq, fastPow_eq,
      hsub, div_pow, Nat.cast_pow, Nat.cast_pow]
  | succ k ih =>
    rw [binomCDF_apply, Finset.sum_range_succ, ← binomCDF_apply, ih (by omega),
      binomCDFNum, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
      fastChoose_eq, fastPow_eq, fastPow_eq, fastPow_eq, binomPMF_apply,
      hsub, div_pow, div_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow]
    have hpow : (b : ℝ) ^ (k + 1) * (b : ℝ) ^ (n - (k + 1)) = (b : ℝ) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hk]
    field_simp [hb0]
    rw [mul_assoc (binomCDFNum n k a b : ℝ), hpow]
    ring

private lemma fastPow_pos {b : ℕ} (hb : 0 < b) (e : ℕ) : 0 < fastPow b e := by
  rw [fastPow_eq]; exact Nat.pow_pos hb

private lemma half_le_binomCDF_rat {n k a b : ℕ} (hk : k ≤ n) (ha : a ≤ b) (hb : 0 < b)
    (h : fastPow b n ≤ 2 * binomCDFNum n k a b) :
    (1 : ℝ) / 2 ≤ binomCDF n k ((a : ℝ) / (b : ℝ)) := by
  have hpos : (0 : ℝ) < (fastPow b n : ℝ) := Nat.cast_pos.mpr (fastPow_pos hb _)
  rw [binomCDF_rat_eq hk ha hb, div_le_div_iff₀ (by norm_num) hpos]
  have h' : ((fastPow b n : ℕ) : ℝ) ≤ (2 : ℝ) * (binomCDFNum n k a b : ℝ) := by
    exact_mod_cast h
  linarith

private lemma half_lt_binomCDF_rat {n k a b : ℕ} (hk : k ≤ n) (ha : a ≤ b) (hb : 0 < b)
    (h : fastPow b n < 2 * binomCDFNum n k a b) :
    (1 : ℝ) / 2 < binomCDF n k ((a : ℝ) / (b : ℝ)) := by
  have hpos : (0 : ℝ) < (fastPow b n : ℝ) := Nat.cast_pos.mpr (fastPow_pos hb _)
  rw [binomCDF_rat_eq hk ha hb, div_lt_div_iff₀ (by norm_num) hpos]
  have h' : ((fastPow b n : ℕ) : ℝ) < (2 : ℝ) * (binomCDFNum n k a b : ℝ) := by
    exact_mod_cast h
  linarith

private lemma binomCDF_rat_lt_half {n k a b : ℕ} (hk : k ≤ n) (ha : a ≤ b) (hb : 0 < b)
    (h : 2 * binomCDFNum n k a b < fastPow b n) :
    binomCDF n k ((a : ℝ) / (b : ℝ)) < (1 : ℝ) / 2 := by
  have hpos : (0 : ℝ) < (fastPow b n : ℝ) := Nat.cast_pos.mpr (fastPow_pos hb _)
  rw [binomCDF_rat_eq hk ha hb, div_lt_div_iff₀ hpos (by norm_num)]
  have h' : (2 : ℝ) * (binomCDFNum n k a b : ℝ) < ((fastPow b n : ℕ) : ℝ) := by
    exact_mod_cast h
  linarith

/-! ### Section 5, Example 1 and Table 1 -/

/-- Obligor counts $(100, 400, 300)$ across risk classes $A, B, C$ in Example 1. -/
def example1Obligors : Fin 3 → ℕ := ![100, 400, 300]

/-- Definitional unfolding of `example1Obligors`. -/
theorem example1Obligors_def : example1Obligors = ![100, 400, 300] := by rfl

/-- Expected default upper counts $(0, 2, 1)$ across risk classes $A, B, C$ in Example 1. -/
def example1Defaults : Fin 3 → ℕ := ![0, 2, 1]

/-- Definitional unfolding of `example1Defaults`. -/
theorem example1Defaults_def : example1Defaults = ![0, 2, 1] := by rfl

/-- Method-of-conservatism suffix parameters $(800, 3)$, $(700, 3)$, and $(300, 1)$ for classes
$A, B, C$ in Example 1 (`Section 5`, lines 627–628). -/
theorem example1_suffix_params :
    (conservatismTotalObligors example1Obligors 0,
      conservatismCumDefaults example1Defaults 0) = (800, 3) ∧
    (conservatismTotalObligors example1Obligors 1,
      conservatismCumDefaults example1Defaults 1) = (700, 3) ∧
    (conservatismTotalObligors example1Obligors 2,
      conservatismCumDefaults example1Defaults 2) = (300, 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- Table 1 binomial CDF enclosures at $\gamma = 0.5$ (`Section 5`, `Table 1`):
- $(800, 3)$: $1/2 \le \mathcal{B}in_{800, 0.0045}(3)$ and
  $\mathcal{B}in_{800, 0.0046}(3) < 1/2$ (so $1 - \mathcal{B}^{-1}_{797, 4}(0.5) \approx 0.4588\%$,
  rounding to $0.46\%$);
- $(700, 3)$: $1/2 \le \mathcal{B}in_{700, 0.0052}(3)$ and
  $\mathcal{B}in_{700, 0.0053}(3) < 1/2$ (rounding to $0.52\%$);
- $(300, 1)$: $1/2 \le \mathcal{B}in_{300, 0.0055}(1)$ and
  $\mathcal{B}in_{300, 0.0056}(1) < 1/2$ (rounding to $0.56\%$). -/
theorem example1_table1_γ_half_bounds :
    (1 / 2 ≤ binomCDF 800 3 (45 / 10000) ∧ binomCDF 800 3 (46 / 10000) < 1 / 2) ∧
    (1 / 2 ≤ binomCDF 700 3 (52 / 10000) ∧ binomCDF 700 3 (53 / 10000) < 1 / 2) ∧
    (1 / 2 ≤ binomCDF 300 1 (55 / 10000) ∧ binomCDF 300 1 (56 / 10000) < 1 / 2) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have h : (45 : ℝ) / 10000 = (9 : ℝ) / 2000 := by norm_num
    rw [h]; exact half_le_binomCDF_rat (by decide) (by decide) (by decide) (by decide)
  · have h : (46 : ℝ) / 10000 = (23 : ℝ) / 5000 := by norm_num
    rw [h]; exact binomCDF_rat_lt_half (by decide) (by decide) (by decide) (by decide)
  · have h : (52 : ℝ) / 10000 = (13 : ℝ) / 2500 := by norm_num
    rw [h]; exact half_le_binomCDF_rat (by decide) (by decide) (by decide) (by decide)
  · exact binomCDF_rat_lt_half (by decide) (by decide) (by decide) (by decide)
  · have h : (55 : ℝ) / 10000 = (11 : ℝ) / 2000 := by norm_num
    rw [h]; exact half_le_binomCDF_rat (by decide) (by decide) (by decide) (by decide)
  · have h : (56 : ℝ) / 10000 = (7 : ℝ) / 1250 := by norm_num
    rw [h]; exact binomCDF_rat_lt_half (by decide) (by decide) (by decide) (by decide)

/-- Clopper–Pearson upper-bound brackets for Table 1 at $\gamma = 0.5$ (`Section 5`, `Table 1`):
$0.45\% \le p_A < 0.46\%$, $0.52\% \le p_B < 0.53\%$, and $0.55\% \le p_C < 0.56\%$. -/
theorem example1_table1_clopperPearson_half :
    (45 / 10000 ≤ clopperPearsonUpperBound 800 3 (1 / 2) ∧
      clopperPearsonUpperBound 800 3 (1 / 2) < 46 / 10000) ∧
    (52 / 10000 ≤ clopperPearsonUpperBound 700 3 (1 / 2) ∧
      clopperPearsonUpperBound 700 3 (1 / 2) < 53 / 10000) ∧
    (55 / 10000 ≤ clopperPearsonUpperBound 300 1 (1 / 2) ∧
      clopperPearsonUpperBound 300 1 (1 / 2) < 56 / 10000) := by
  obtain ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩, ⟨h3a, h3b⟩⟩ := example1_table1_γ_half_bounds
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (le_clopperPearsonUpperBound_iff (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).mpr (by linarith)
  · exact (clopperPearsonUpperBound_lt_iff (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).mpr (by linarith)
  · exact (le_clopperPearsonUpperBound_iff (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).mpr (by linarith)
  · exact (clopperPearsonUpperBound_lt_iff (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).mpr (by linarith)
  · exact (le_clopperPearsonUpperBound_iff (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).mpr (by linarith)
  · exact (clopperPearsonUpperBound_lt_iff (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).mpr (by linarith)

/-! ### Section 5, Example 2 and Table 4 Upper-Bound Reversal -/

/-- Obligor counts $(400, 700, 250, 150)$ across risk classes $A, B, C, D$ in Example 2. -/
def example2Obligors : Fin 4 → ℕ := ![400, 700, 250, 150]

/-- Definitional unfolding of `example2Obligors`. -/
theorem example2Obligors_def : example2Obligors = ![400, 700, 250, 150] := by rfl

/-- Expected default upper counts $(2, 1, 3, 1)$ across risk classes $A, B, C, D$ in Example 2. -/
def example2Defaults : Fin 4 → ℕ := ![2, 1, 3, 1]

/-- Definitional unfolding of `example2Defaults`. -/
theorem example2Defaults_def : example2Defaults = ![2, 1, 3, 1] := by rfl

/-- Method-of-conservatism suffix parameters $(1500, 7)$, $(1100, 5)$, $(400, 4)$, and $(150, 1)$
for classes $A, B, C, D$ in Example 2 (`Section 5`, `Table 4`). -/
theorem example2_suffix_params :
    (conservatismTotalObligors example2Obligors 0,
      conservatismCumDefaults example2Defaults 0) = (1500, 7) ∧
    (conservatismTotalObligors example2Obligors 1,
      conservatismCumDefaults example2Defaults 1) = (1100, 5) ∧
    (conservatismTotalObligors example2Obligors 2,
      conservatismCumDefaults example2Defaults 2) = (400, 4) ∧
    (conservatismTotalObligors example2Obligors 3,
      conservatismCumDefaults example2Defaults 3) = (150, 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- Upper-bound reversal in Example 2 (`Section 5`, `Table 4`, lines 709–710): at $\gamma = 0.5$,
the Clopper–Pearson upper bound for the riskier grade $D$ ($n = 150, k = 1$, giving
$\approx 1.12\%$) is strictly smaller than the upper bound for the lower-risk grade $C$
($n = 400, k = 4$, giving $\approx 1.17\%$), separated by $1.15\% = 115 / 10000$. -/
theorem example2_table4_reversal :
    (1 / 2 < binomCDF 400 4 (115 / 10000) ∧ binomCDF 150 1 (115 / 10000) < 1 / 2) ∧
    clopperPearsonUpperBound 150 1 (1 / 2) < 115 / 10000 ∧
    115 / 10000 < clopperPearsonUpperBound 400 4 (1 / 2) ∧
    clopperPearsonUpperBound 150 1 (1 / 2) < clopperPearsonUpperBound 400 4 (1 / 2) := by
  have h400 : 1 / 2 < binomCDF 400 4 (115 / 10000) := by
    have h : (115 : ℝ) / 10000 = (23 : ℝ) / 2000 := by norm_num
    rw [h]; exact half_lt_binomCDF_rat (by decide) (by decide) (by decide) (by decide)
  have h150 : binomCDF 150 1 (115 / 10000) < 1 / 2 := by
    have h : (115 : ℝ) / 10000 = (23 : ℝ) / 2000 := by norm_num
    rw [h]; exact binomCDF_rat_lt_half (by decide) (by decide) (by decide) (by decide)
  have hb150 : clopperPearsonUpperBound 150 1 (1 / 2) < 115 / 10000 :=
    (clopperPearsonUpperBound_lt_iff (by decide : 1 < 150) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).mpr (by linarith)
  have hb400 : 115 / 10000 < clopperPearsonUpperBound 400 4 (1 / 2) :=
    (lt_clopperPearsonUpperBound_iff (by decide : 4 < 400) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).mpr (by linarith)
  exact ⟨⟨h400, h150⟩, hb150, hb400, lt_trans hb150 hb400⟩

end Papers.arxiv_2303_06148
