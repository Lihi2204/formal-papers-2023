module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Wang, Shuang Chen, Lianyong Qian,
   "Bell-INGARCH Model", arXiv:2311.11352, https://arxiv.org/abs/2311.11352. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.TimeSeries.Autocovariance
public import Papers.arxiv_2311_11352.Defs
public import Papers.arxiv_2311_11352.MeanLinearStationary
public import Papers.arxiv_2311_11352.StationaryProcess

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral

/-!
# Unconditional Moments, Variance Decomposition, Cross-Covariance, and Yule–Walker Equations

Formalizes all four parts of the main theorem of Section 3 of Ying Wang, Shuang Chen, and
Lianyong Qian, *Bell-INGARCH Model* (`arXiv:2311.11352v1`, `main.tex`, lines 148–201):
1. Unconditional expectation `E[X_t] = E[Z_t] = E[λ_t e^{λ_t}]`, the repaired stationary mean
   `α₀ / (1 - ∑ α_i - ∑ β_j)` under the mean-linear recursion `IsMeanLinearBellIngarch`, double-
   exponential moment blowup under `IsLinearBellIngarch` whenever `α₀ > 0` and some `α_i > 0`, and
   non-vacuous stationary disproofs of the printed closed-form expression (`main.tex`, line 154).
2. Unconditional variance via the law of total variance
   `Var(X_t) = E[λ_t(1 + λ_t)e^{λ_t}] + Var(λ_t e^{λ_t}]`, together with explicit disproofs
   of the printed second equality `= E[λ_t](1 + E[λ_t])e^{E[λ_t]} + Var(λ_t)e^{Var(λ_t)}`
   (`main.tex`, line 161) both on `twoStateBellPathMeasure` and on stationary linear
   Bell-INGARCH$(1, 1)$ processes (`meanLinearPairPathMeasure`).
3. Cross-covariance identity `cov(X_t, Z_{t-k}) = cov(Z_t, Z_{t-k})` for `k ≥ 0` and
   `cov(X_t, Z_{t-k}) = cov(X_t, X_{t-k})` for `k < 0` (`main.tex`, lines 166–169, 181–201).
4. Autocovariance identity `γ_X(k) = cov(Z_t, X_{t-k})` (`k ≥ 1`) and the partitioned Yule–Walker
   recursion for `γ_X(k)`, together with non-vacuous stationary disproofs of the printed full-sum
   formula (`main.tex`, lines 171–178).

## Main declarations

- **Part (1) — Unconditional expectation and parameter-linear moment blowup**:
  `IsCondBell.integral_natCast_eq_integral_condMeanBell`,
  `IsMeanLinearBellIngarch.integral_natCast_eq`, `printedBellMeanFormula`,
  `not_printedBellMeanFormula_meanLinear`, `not_printedBellMeanFormula_meanLinear_witness`,
  `IsLinearBellIngarch.not_integrable_of_pos`, `IsLinearBellIngarch.not_isWeaklyStationary_of_pos`,
  `exists_stationary_paramLinear_zero_alpha`.
- **Part (2) — Unconditional variance**:
  `IsCondBell.variance_natCast_eq`, `printedBellVarFormula`,
  `not_printedBellVarFormula_twoStateBellProcess`, `not_printedBellVarFormula_meanLinear`,
  `not_printedBellVarFormula_meanLinear_witness`.
- **Part (3) — Cross-covariance `cov(X_t, Z_{t-k})`**:
  `IsCondBell.cov_natCast_condMeanBell_of_nonneg`, `IsCondBell.cov_natCast_condMeanBell_of_neg`,
  `IsCondBell.cov_natCast_condMeanBell`.
- **Part (4) — Autocovariance Yule–Walker recursion**:
  `IsCondBell.cov_condMeanBell_natCast_eq_autocov`, `IsMeanLinearBellIngarch.autocov_yuleWalker`,
  `printedYuleWalkerRHS`, `not_printedYuleWalker_meanLinear`,
  `not_printedYuleWalker_meanLinear_witness`.

## Source correspondence

Corresponds to Section 3, Theorem (`main.tex`, lines 148–201):
- Part (1) (`main.tex`, lines 150–156): `IsCondBell.integral_natCast_eq_integral_condMeanBell`,
  `IsMeanLinearBellIngarch.integral_natCast_eq`, `printedBellMeanFormula`,
  `not_printedBellMeanFormula_meanLinear`, `not_printedBellMeanFormula_meanLinear_witness`,
  `IsLinearBellIngarch.not_integrable_of_pos`, `IsLinearBellIngarch.not_isWeaklyStationary_of_pos`,
  `exists_stationary_paramLinear_zero_alpha`.
- Part (2) (`main.tex`, lines 157–163): `IsCondBell.variance_natCast_eq`, `printedBellVarFormula`,
  `not_printedBellVarFormula_twoStateBellProcess`, `not_printedBellVarFormula_meanLinear`,
  `not_printedBellVarFormula_meanLinear_witness`.
- Part (3) and proof (`main.tex`, lines 164–170, 181–201):
  `IsCondBell.cov_natCast_condMeanBell_of_nonneg`, `IsCondBell.cov_natCast_condMeanBell_of_neg`,
  `IsCondBell.cov_natCast_condMeanBell`.
- Part (4) (`main.tex`, lines 171–178): `IsCondBell.cov_condMeanBell_natCast_eq_autocov`,
  `IsMeanLinearBellIngarch.autocov_yuleWalker`, `printedYuleWalkerRHS`,
  `not_printedYuleWalker_meanLinear`, `not_printedYuleWalker_meanLinear_witness`.

## Formalization notes

Documents and disproves discrepancies in the Section 3 Theorem of `arXiv:2311.11352v1`
(`main.tex`, lines 154, 161, 175): see `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2311_11352

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Nat ProbabilityTheory

private lemma integrable_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact h1.add h2

private lemma integral_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add h1 (integrable_finset_sum_fun s h2), ih h2]

/-! ### Part (1): Unconditional expectation -/

section UnconditionalMean

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
variable {ℱ : Filtration ℤ mΩ} {X : ℤ → Ω → ℕ} {lam : ℤ → Ω → ℝ≥0} {μ : Measure[mΩ] Ω}

/-- Tower identity for the unconditional expectation of a conditional Bell count process:
`E[X_t] = E[Z_t] = E[lam_t * exp(lam_t)]`. -/
theorem IsCondBell.integral_natCast_eq_integral_condMeanBell (h : IsCondBell ℱ X lam μ)
    [IsProbabilityMeasure μ] {t : ℤ} (hX : Integrable (fun ω ↦ (X t ω : ℝ)) μ) :
    ∫ ω, (X t ω : ℝ) ∂μ = ∫ ω, condMeanBell lam t ω ∂μ := by
  rw [← integral_condExp (ℱ.le (t - 1)), integral_congr_ae (h.condExp_natCast_eq hX)]

/-- Exact stationary unconditional expectation under the mean-linear Bell-INGARCH$(p, q)$ recursion
`Z_t = α₀ + ∑_{i=1}^p α_i X_{t-i} + ∑_{j=1}^q β_j Z_{t-j}` when `∑ α_i + ∑ β_j < 1`:
`E[X_t] = α₀ / (1 - (∑ α_i + ∑ β_j))`. -/
theorem IsMeanLinearBellIngarch.integral_natCast_eq {p q : ℕ} {α₀ : ℝ≥0} {α : Fin p → ℝ≥0}
    {β : Fin q → ℝ≥0} (h : IsMeanLinearBellIngarch p q α₀ α β ℱ X lam μ)
    [IsProbabilityMeasure μ] (t : ℤ)
    (hX_int : ∀ s : ℤ, Integrable (fun ω ↦ (X s ω : ℝ)) μ)
    (hX_stat : ∀ s : ℤ, ∫ ω, (X s ω : ℝ) ∂μ = ∫ ω, (X t ω : ℝ) ∂μ)
    (hsum : ∑ i : Fin p, (α i : ℝ) + ∑ j : Fin q, (β j : ℝ) < 1) :
    ∫ ω, (X t ω : ℝ) ∂μ =
      (α₀ : ℝ) / (1 - (∑ i : Fin p, (α i : ℝ) + ∑ j : Fin q, (β j : ℝ))) := by
  set m₀ : ℝ := ∫ ω, (X t ω : ℝ) ∂μ
  have hZ_int (s : ℤ) : Integrable (condMeanBell lam s) μ :=
    (h.isCondBell.integrable_natCast_iff s).mp (hX_int s)
  have hZ_eq (s : ℤ) : ∫ ω, condMeanBell lam s ω ∂μ = m₀ :=
    (h.isCondBell.integral_natCast_eq_integral_condMeanBell (hX_int s)).symm.trans (hX_stat s)
  have hrec := integral_congr_ae (h.condMeanBell_ae_eq t)
  rw [hZ_eq t] at hrec
  have hint_a : Integrable (fun _ : Ω ↦ (α₀ : ℝ)) μ := integrable_const _
  have hint_x : Integrable (fun ω ↦ ∑ i : Fin p, (α i : ℝ) * (X (t - (i.1 + 1)) ω : ℝ)) μ :=
    integrable_finset_sum_fun Finset.univ fun i _ ↦ (hX_int _).const_mul _
  have hint_ax :
      Integrable (fun ω ↦ (α₀ : ℝ) + ∑ i : Fin p, (α i : ℝ) * (X (t - (i.1 + 1)) ω : ℝ)) μ :=
    hint_a.add hint_x
  have hint_z :
      Integrable (fun ω ↦ ∑ j : Fin q, (β j : ℝ) * condMeanBell lam (t - (j.1 + 1)) ω) μ :=
    integrable_finset_sum_fun Finset.univ fun j _ ↦ (hZ_int _).const_mul _
  rw [integral_add hint_ax hint_z, integral_add hint_a hint_x,
    integral_const, probReal_univ, one_smul,
    integral_finset_sum_fun Finset.univ fun i _ ↦ (hX_int _).const_mul _,
    integral_finset_sum_fun Finset.univ fun j _ ↦ (hZ_int _).const_mul _] at hrec
  simp_rw [integral_const_mul, hX_stat, hZ_eq, ← Finset.sum_mul] at hrec
  have hden : 1 - (∑ i : Fin p, (α i : ℝ) + ∑ j : Fin q, (β j : ℝ)) ≠ 0 := by linarith
  rw [eq_div_iff hden]
  linarith

end UnconditionalMean

/-- Closed-form expression for the unconditional mean printed in Section 3, Theorem (1) of
`arXiv:2311.11352v1` (`main.tex`, line 154). -/
def printedBellMeanFormula {p q : ℕ} (α₀ : ℝ) (α : Fin p → ℝ) (β : Fin q → ℝ) : ℝ :=
  let u : ℝ :=
    ((1 - ∑ j : Fin q, β j) * Real.log α₀ + ∑ i : Fin p, α i * (α₀ - Real.log α₀)) /
      ∑ i : Fin p, α i
  u * Real.exp u

/-- Counterexample to the printed formula `printedBellMeanFormula` under `IsMeanLinearBellIngarch`:
for `(p, q) = (1, 1)` and `(α₀, α₁, β₁) = (1, 1/2, 0)` (satisfying `α₀ > 0, α₁ ≥ 0, β₁ ≥ 0,
α₁ + β₁ < 1`), `printedBellMeanFormula` evaluates to `exp 1`, whereas every stationary
mean-linear Bell-INGARCH$(1, 1)$ process has unconditional mean `2 ≠ exp 1`. -/
theorem not_printedBellMeanFormula_meanLinear {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℤ mΩ} {X : ℤ → Ω → ℕ} {lam : ℤ → Ω → ℝ≥0} {μ : Measure[mΩ] Ω}
    [IsProbabilityMeasure μ]
    (h : IsMeanLinearBellIngarch 1 1 1 (fun _ ↦ (1 / 2 : ℝ≥0)) (fun _ ↦ 0) ℱ X lam μ)
    (t : ℤ) (hX_int : ∀ s : ℤ, Integrable (fun ω ↦ (X s ω : ℝ)) μ)
    (hX_stat : ∀ s : ℤ, ∫ ω, (X s ω : ℝ) ∂μ = ∫ ω, (X t ω : ℝ) ∂μ) :
    ∫ ω, (X t ω : ℝ) ∂μ = 2 ∧
      ∫ ω, (X t ω : ℝ) ∂μ ≠
        printedBellMeanFormula 1 (fun _ : Fin 1 ↦ 1 / 2) (fun _ : Fin 1 ↦ 0) := by
  have hmean := h.integral_natCast_eq t hX_int hX_stat (by norm_num)
  norm_num at hmean
  have hprint :
      printedBellMeanFormula 1 (fun _ : Fin 1 ↦ 1 / 2) (fun _ : Fin 1 ↦ 0) = Real.exp 1 := by
    simp [printedBellMeanFormula]
  have hexp_gt : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  exact ⟨hmean, by linarith⟩

/-- Unconditional non-vacuity witness for `not_printedBellMeanFormula_meanLinear` instantiated on
the stationary realization `meanLinearPairPathMeasure 1 (1 / 2) 0`. -/
theorem not_printedBellMeanFormula_meanLinear_witness :
    let hsum : ((1 / 2 : ℝ≥0) : ℝ) + ((0 : ℝ≥0) : ℝ) ≤ 1 / 2 := by norm_num
    let νZ := meanLinearPairPathMeasure 1 (1 / 2) 0 hsum
    (∫ ω, ((ω 0).1 : ℝ) ∂νZ = 2) ∧
      (∫ ω, ((ω 0).1 : ℝ) ∂νZ ≠
        printedBellMeanFormula 1 (fun _ : Fin 1 ↦ 1 / 2) (fun _ : Fin 1 ↦ 0)) := by
  intro hsum νZ
  have hstat := isWeaklyStationary_meanLinearPairCount 1 (1 / 2) 0 hsum
  exact not_printedBellMeanFormula_meanLinear
    (isMeanLinearBellIngarch_meanLinearPairProcess zero_lt_one hsum) 0
    (fun s ↦ (hstat.memLp s).integrable one_le_two) (fun s ↦ hstat.integral_eq s)

private lemma nat_factorial_le_exp_sq (z : ℕ) : (z ! : ℝ) ≤ Real.exp ((z : ℝ) ^ 2) := by
  have hpow : (z ! : ℝ) ≤ (1 + (z : ℝ)) ^ z := by
    induction z with
    | zero => simp
    | succ n ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ']
      have h1 : (n : ℝ) + 1 ≤ 1 + ((n : ℝ) + 1) := by linarith
      have h2 : (1 + (n : ℝ)) ^ n ≤ (1 + ((n : ℝ) + 1)) ^ n :=
        pow_le_pow_left₀ (by positivity) (by linarith) n
      exact mul_le_mul h1 (ih.trans h2) (by positivity) (by positivity)
  have hexp : 1 + (z : ℝ) ≤ Real.exp (z : ℝ) := by linarith [Real.add_one_le_exp (z : ℝ)]
  calc
    (z ! : ℝ) ≤ (1 + (z : ℝ)) ^ z := hpow
    _ ≤ (Real.exp (z : ℝ)) ^ z := pow_le_pow_left₀ (by positivity) hexp z
    _ = Real.exp ((z : ℝ) ^ 2) := by rw [← Real.exp_nat_mul, sq]

private lemma cube_div_twentySeven_le_exp {u : ℝ} (hu : 0 ≤ u) :
    u ^ 3 / 27 ≤ Real.exp u := by
  have h1 : u / 3 ≤ Real.exp (u / 3) := by linarith [Real.add_one_le_exp (u / 3)]
  have h2 : (u / 3) ^ 3 ≤ (Real.exp (u / 3)) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
  have h3 : (Real.exp (u / 3)) ^ 3 = Real.exp u := by rw [← Real.exp_nat_mul]; ring_nf
  linarith [show (u / 3) ^ 3 = u ^ 3 / 27 by ring]

private lemma lintegral_exp_mul_bellMeasure (θ : ℝ≥0) (c : ℝ) :
    ∫⁻ z : ℕ, ENNReal.ofReal (Real.exp (c * (z : ℝ))) ∂bellMeasure θ =
      ENNReal.ofReal (Real.exp (Real.exp (Real.exp c * (θ : ℝ)) - Real.exp (θ : ℝ))) := by
  have hpow (z : ℕ) : Real.exp (c * (z : ℝ)) = (Real.exp c) ^ z := by
    rw [mul_comm c (z : ℝ), Real.exp_nat_mul]
  simp_rw [hpow]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_pow_bellMeasure θ (Real.exp c))
    (Eventually.of_forall fun _ ↦ by positivity),
    integral_countable (integrable_pow_bellMeasure θ (Real.exp c))]
  simp_rw [smul_eq_mul]
  rw [(hasSum_bellMeasure_mul_pow θ (Real.exp c)).tsum_eq]

private lemma exp_mul_sub_exp_mono {c : ℝ} (hc : 0 < c) {u₁ u₂ : ℝ}
    (hu₁ : 0 ≤ u₁) (h12 : u₁ ≤ u₂) :
    Real.exp (Real.exp c * u₁) - Real.exp u₁ ≤ Real.exp (Real.exp c * u₂) - Real.exp u₂ := by
  have hfac (u : ℝ) :
      Real.exp (Real.exp c * u) - Real.exp u =
        Real.exp u * (Real.exp ((Real.exp c - 1) * u) - 1) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
  rw [hfac u₁, hfac u₂]
  have hec : 0 < Real.exp c - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hc)
  have hf2_nn : 0 ≤ Real.exp ((Real.exp c - 1) * u₁) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hf2_le : Real.exp ((Real.exp c - 1) * u₁) - 1 ≤ Real.exp ((Real.exp c - 1) * u₂) - 1 :=
    sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h12 hec.le)) 1
  exact mul_le_mul (Real.exp_le_exp.mpr h12) hf2_le hf2_nn (Real.exp_pos u₂).le

private lemma lintegral_double_exp_bellMeasure_eq_top {θ : ℝ≥0} (hθ : 0 < θ) {c : ℝ} (hc : 0 < c) :
    ∫⁻ z : ℕ, ENNReal.ofReal
      (Real.exp (Real.exp (Real.exp c * (c * (z : ℝ))) - Real.exp (c * (z : ℝ))))
      ∂bellMeasure θ = ⊤ := by
  let g : ℕ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal
    (Real.exp (Real.exp (Real.exp c * (c * (z : ℝ))) - Real.exp (c * (z : ℝ))))
  have hθr : 0 < (θ : ℝ) := NNReal.coe_pos.mpr hθ
  set r : ℝ := (Real.exp c - 1) * c
  have hr_pos : 0 < r := mul_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hc)) hc
  set κc : ℝ := c ^ 3 * r / 27
  have hκ_pos : 0 < κc := by dsimp [κc]; positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((1 + |Real.log (θ : ℝ)| + Real.exp (θ : ℝ)) / κc + 1)
  have hterm_ge_one {z : ℕ} (hz : N₀ ≤ z) : (1 : ℝ≥0∞) ≤ g z * bellMeasure θ {z} := by
    have hz_ge1 : (1 : ℝ) ≤ (z : ℝ) := by
      have hN1 : (1 : ℝ) < (N₀ : ℝ) := by
        have hnn : 0 ≤ (1 + |Real.log (θ : ℝ)| + Real.exp (θ : ℝ)) / κc := by positivity
        linarith
      exact hN1.le.trans (Nat.cast_le.mpr hz)
    have hz_ge_thr : 1 + |Real.log (θ : ℝ)| + Real.exp (θ : ℝ) ≤ κc * (z : ℝ) := by
      have h1 : (1 + |Real.log (θ : ℝ)| + Real.exp (θ : ℝ)) / κc < (z : ℝ) := by
        linarith [show (N₀ : ℝ) ≤ (z : ℝ) from Nat.cast_le.mpr hz]
      have h2 := (div_lt_iff₀ hκ_pos).mp h1
      nlinarith
    have hinner_ge : κc * (z : ℝ) ^ 3 ≤
        Real.exp (Real.exp c * (c * (z : ℝ))) - Real.exp (c * (z : ℝ)) := by
      have hfac : Real.exp (Real.exp c * (c * (z : ℝ))) - Real.exp (c * (z : ℝ)) =
          Real.exp (c * (z : ℝ)) * (Real.exp (r * (z : ℝ)) - 1) := by
        dsimp [r]; rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
      rw [hfac]
      have he1 : (c * (z : ℝ)) ^ 3 / 27 ≤ Real.exp (c * (z : ℝ)) :=
        cube_div_twentySeven_le_exp (by positivity)
      have he2 : r * (z : ℝ) ≤ Real.exp (r * (z : ℝ)) - 1 := by
        linarith [Real.add_one_le_exp (r * (z : ℝ))]
      have hprod : ((c * (z : ℝ)) ^ 3 / 27) * (r * (z : ℝ)) ≤
          Real.exp (c * (z : ℝ)) * (Real.exp (r * (z : ℝ)) - 1) :=
        mul_le_mul he1 he2 (by positivity) (Real.exp_pos _).le
      have hz4 : κc * (z : ℝ) ^ 3 ≤ ((c * (z : ℝ)) ^ 3 / 27) * (r * (z : ℝ)) := by
        have hid : ((c * (z : ℝ)) ^ 3 / 27) * (r * (z : ℝ)) - κc * (z : ℝ) ^ 3 =
            κc * (z : ℝ) ^ 3 * ((z : ℝ) - 1) := by dsimp [κc]; ring
        have hnn : 0 ≤ κc * (z : ℝ) ^ 3 * ((z : ℝ) - 1) :=
          mul_nonneg (by positivity) (by linarith)
        linarith
      exact hz4.trans hprod
    have hpmf_ge :
        Real.exp ((z : ℝ) * Real.log (θ : ℝ) + (1 - Real.exp (θ : ℝ)) - (z : ℝ) ^ 2) ≤
          (bellMeasure θ).real {z} := by
      rw [bellMeasure_real_singleton]
      have hbell1 : (1 : ℝ) ≤ (z.bell : ℝ) := by exact_mod_cast nat_bell_pos z
      have hθpow : (θ : ℝ) ^ z = Real.exp ((z : ℝ) * Real.log (θ : ℝ)) := by
        rw [← Real.exp_log hθr, ← Real.exp_nat_mul, Real.exp_log hθr]
      have hfac_pos : 0 < (z ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos z)
      rw [hθpow, le_div_iff₀ hfac_pos]
      calc
        Real.exp ((z : ℝ) * Real.log (θ : ℝ) + (1 - Real.exp (θ : ℝ)) - (z : ℝ) ^ 2) * (z ! : ℝ)
          ≤ Real.exp ((z : ℝ) * Real.log (θ : ℝ) + (1 - Real.exp (θ : ℝ)) - (z : ℝ) ^ 2) *
              Real.exp ((z : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (nat_factorial_le_exp_sq z) (Real.exp_pos _).le
        _ = Real.exp ((z : ℝ) * Real.log (θ : ℝ)) * Real.exp (1 - Real.exp (θ : ℝ)) * 1 := by
            rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp ((z : ℝ) * Real.log (θ : ℝ)) *
              Real.exp (1 - Real.exp (θ : ℝ)) * (z.bell : ℝ) :=
            mul_le_mul_of_nonneg_left hbell1 (by positivity)
    have hprod_real : 1 ≤
        Real.exp (Real.exp (Real.exp c * (c * (z : ℝ))) - Real.exp (c * (z : ℝ))) *
          (bellMeasure θ).real {z} := by
      have hexp_sum : 0 ≤ κc * (z : ℝ) ^ 3 +
          ((z : ℝ) * Real.log (θ : ℝ) + (1 - Real.exp (θ : ℝ)) - (z : ℝ) ^ 2) := by
        have hz2_ge_z : (z : ℝ) ≤ (z : ℝ) ^ 2 := by nlinarith
        have hz2_ge1 : 1 ≤ (z : ℝ) ^ 2 := by nlinarith
        have hmul := mul_le_mul_of_nonneg_right hz_ge_thr (sq_nonneg (z : ℝ))
        have habs : -|Real.log (θ : ℝ)| ≤ Real.log (θ : ℝ) := neg_abs_le _
        have hlog : -(|Real.log (θ : ℝ)| * (z : ℝ) ^ 2) ≤ (z : ℝ) * Real.log (θ : ℝ) := by
          have h1 : |Real.log (θ : ℝ)| * (z : ℝ) ≤ |Real.log (θ : ℝ)| * (z : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hz2_ge_z (abs_nonneg _)
          have h2 : -(|Real.log (θ : ℝ)| * (z : ℝ)) ≤ (z : ℝ) * Real.log (θ : ℝ) := by
            nlinarith
          linarith
        nlinarith [Real.exp_pos (θ : ℝ)]
      calc
        (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
        _ ≤ Real.exp (κc * (z : ℝ) ^ 3 +
              ((z : ℝ) * Real.log (θ : ℝ) + (1 - Real.exp (θ : ℝ)) - (z : ℝ) ^ 2)) :=
            Real.exp_le_exp.mpr hexp_sum
        _ = Real.exp (κc * (z : ℝ) ^ 3) *
              Real.exp ((z : ℝ) * Real.log (θ : ℝ) + (1 - Real.exp (θ : ℝ)) - (z : ℝ) ^ 2) :=
            Real.exp_add _ _
        _ ≤ Real.exp (Real.exp (Real.exp c * (c * (z : ℝ))) - Real.exp (c * (z : ℝ))) *
              (bellMeasure θ).real {z} :=
            mul_le_mul (Real.exp_le_exp.mpr hinner_ge) hpmf_ge (Real.exp_pos _).le
              (Real.exp_pos _).le
    rw [← ofReal_measureReal (measure_ne_top (bellMeasure θ) {z})]
    dsimp only [g]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hprod_real
  by_contra hne_top
  obtain ⟨M, hM⟩ := exists_nat_gt (∫⁻ z : ℕ, g z ∂bellMeasure θ).toReal
  have hM_le : (M : ℝ≥0∞) ≤ ∫⁻ z : ℕ, g z ∂bellMeasure θ := by
    rw [lintegral_countable']
    calc
      (M : ℝ≥0∞) = ∑ _z ∈ Finset.Ico N₀ (N₀ + M), (1 : ℝ≥0∞) := by simp
      _ ≤ ∑ z ∈ Finset.Ico N₀ (N₀ + M), g z * bellMeasure θ {z} :=
          Finset.sum_le_sum fun z hz ↦ hterm_ge_one (Finset.mem_Ico.mp hz).1
      _ ≤ ∑' z : ℕ, g z * bellMeasure θ {z} := sum_le_tsum _
  have hM_real : (M : ℝ) ≤ (∫⁻ z : ℕ, g z ∂bellMeasure θ).toReal := by
    simpa using ENNReal.toReal_mono hne_top hM_le
  linarith

/-- Double-exponential moment blowup under the parameter-linear Bell-INGARCH$(p, q)$ recursion
`lam_t = α₀ + ∑_{i=1}^p α_i X_{t-i} + ∑_{j=1}^q β_j lam_{t-j}`: on any probability space, if
`0 < α₀` and at least one lagged-count coefficient `α i` is strictly positive, it is impossible for
every count `X s` (`s : ℤ`) to have finite expectation. -/
theorem IsLinearBellIngarch.not_integrable_of_pos {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℤ mΩ} {X : ℤ → Ω → ℕ} {lam : ℤ → Ω → ℝ≥0} {μ : Measure[mΩ] Ω}
    [IsProbabilityMeasure μ] {p q : ℕ} {α₀ : ℝ≥0} {α : Fin p → ℝ≥0} {β : Fin q → ℝ≥0}
    (h : IsLinearBellIngarch p q α₀ α β ℱ X lam μ) (hα₀ : 0 < α₀)
    (hα : ∃ i : Fin p, 0 < α i) :
    ¬ ∀ s : ℤ, Integrable (fun ω ↦ (X s ω : ℝ)) μ := by
  intro hX_int
  obtain ⟨i, hi⟩ := hα
  let d : ℤ := (i.1 : ℤ) + 1
  let c : ℝ := (α i : ℝ)
  have hc : 0 < c := NNReal.coe_pos.mpr hi
  have ha₀ : 0 < (α₀ : ℝ) := NNReal.coe_pos.mpr hα₀
  have hZ0_int : Integrable (condMeanBell lam 0) μ :=
    (h.isCondBell.integrable_natCast_iff 0).mp (hX_int 0)
  have hZ0_lt_top : ∫⁻ ω, ENNReal.ofReal (condMeanBell lam 0 ω) ∂μ < ⊤ := by
    have heq (ω : Ω) : ENNReal.ofReal (condMeanBell lam 0 ω) = ‖condMeanBell lam 0 ω‖ₑ :=
      (Real.eNorm_eq_ofReal (condMeanBell_nonneg lam 0 ω)).symm
    simp_rw [heq]
    exact hZ0_int.hasFiniteIntegral
  have hstep0_ae : ∀ᵐ ω ∂μ,
      ENNReal.ofReal (α₀ : ℝ) * ENNReal.ofReal (Real.exp (c * (X (-d) ω : ℝ))) ≤
        ENNReal.ofReal (condMeanBell lam 0 ω) := by
    filter_upwards [h.lam_ae_eq 0] with ω hω
    rw [← ENNReal.ofReal_mul ha₀.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hterm : α i * (X (0 - (i.1 + 1)) ω : ℝ≥0) ≤
        ∑ k : Fin p, α k * (X (0 - (k.1 + 1)) ω : ℝ≥0) :=
      Finset.single_le_sum (f := fun k : Fin p ↦ α k * (X (0 - (k.1 + 1)) ω : ℝ≥0))
        (fun _ _ ↦ zero_le) (Finset.mem_univ i)
    have hlam_ge_a : (α₀ : ℝ) ≤ (lam 0 ω : ℝ) := by
      have hnn : α₀ ≤ lam 0 ω := by rw [hω]; exact le_add_of_le_left le_self_add
      exact_mod_cast hnn
    have hlam_ge_c : c * (X (-d) ω : ℝ) ≤ (lam 0 ω : ℝ) := by
      have hidx : (0 : ℤ) - ((i.1 : ℤ) + 1) = -d := by dsimp [d]; ring
      have hnn : α i * (X (0 - (i.1 + 1)) ω : ℝ≥0) ≤ lam 0 ω := by
        rw [hω]; exact le_add_of_le_left (le_add_of_nonneg_of_le zero_le hterm)
      have hr : (α i : ℝ) * (X (0 - ((i.1 : ℤ) + 1)) ω : ℝ) ≤ (lam 0 ω : ℝ) := by
        exact_mod_cast hnn
      simpa only [c, hidx] using hr
    rw [condMeanBell_apply]
    exact mul_le_mul hlam_ge_a (Real.exp_le_exp.mpr hlam_ge_c) (Real.exp_pos _).le
      (lam 0 ω).coe_nonneg
  have hL1_lt_top :
      ENNReal.ofReal (α₀ : ℝ) *
          (∫⁻ ω, ENNReal.ofReal (Real.exp (c * (X (-d) ω : ℝ))) ∂μ) < ⊤ := by
    have hm : Measurable (fun ω ↦ ENNReal.ofReal (Real.exp (c * (X (-d) ω : ℝ)))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul (Measurable.of_discrete.comp (h.isCondBell.measurable_X (-d)))))
    rw [← lintegral_const_mul (ENNReal.ofReal (α₀ : ℝ)) hm]
    exact lt_of_le_of_lt (lintegral_mono_ae hstep0_ae) hZ0_lt_top
  have hstep1_eq :
      ∫⁻ ω, ENNReal.ofReal (Real.exp (c * (X (-d) ω : ℝ))) ∂μ =
        ∫⁻ ω, ENNReal.ofReal
          (Real.exp (Real.exp (Real.exp c * (lam (-d) ω : ℝ)) - Real.exp (lam (-d) ω : ℝ))) ∂μ := by
    rw [h.isCondBell.lintegral_comp_eq (-d)
      (fun z : ℕ ↦ ENNReal.ofReal (Real.exp (c * (z : ℝ))))]
    exact lintegral_congr fun ω ↦ lintegral_exp_mul_bellMeasure (lam (-d) ω) c
  have hstep1_ge :
      ∫⁻ ω, ENNReal.ofReal
          (Real.exp (Real.exp (Real.exp c * (c * (X (-2 * d) ω : ℝ))) -
            Real.exp (c * (X (-2 * d) ω : ℝ)))) ∂μ ≤
        ∫⁻ ω, ENNReal.ofReal
          (Real.exp (Real.exp (Real.exp c * (lam (-d) ω : ℝ)) -
            Real.exp (lam (-d) ω : ℝ))) ∂μ := by
    refine lintegral_mono_ae ?_
    filter_upwards [h.lam_ae_eq (-d)] with ω hω
    have hterm : α i * (X (-d - (i.1 + 1)) ω : ℝ≥0) ≤
        ∑ k : Fin p, α k * (X (-d - (k.1 + 1)) ω : ℝ≥0) :=
      Finset.single_le_sum (f := fun k : Fin p ↦ α k * (X (-d - (k.1 + 1)) ω : ℝ≥0))
        (fun _ _ ↦ zero_le) (Finset.mem_univ i)
    have hlam_ge_c : c * (X (-2 * d) ω : ℝ) ≤ (lam (-d) ω : ℝ) := by
      have hidx : -d - ((i.1 : ℤ) + 1) = -2 * d := by dsimp [d]; ring
      have hnn : α i * (X (-d - (i.1 + 1)) ω : ℝ≥0) ≤ lam (-d) ω := by
        rw [hω]; exact le_add_of_le_left (le_add_of_nonneg_of_le zero_le hterm)
      have hr : (α i : ℝ) * (X (-d - ((i.1 : ℤ) + 1)) ω : ℝ) ≤ (lam (-d) ω : ℝ) := by
        exact_mod_cast hnn
      simpa only [c, hidx] using hr
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (exp_mul_sub_exp_mono hc (by positivity) hlam_ge_c))
  have hstep2_top :
      ∫⁻ ω, ENNReal.ofReal
        (Real.exp (Real.exp (Real.exp c * (c * (X (-2 * d) ω : ℝ))) -
          Real.exp (c * (X (-2 * d) ω : ℝ)))) ∂μ = ⊤ := by
    rw [h.isCondBell.lintegral_comp_eq (-2 * d) (fun z : ℕ ↦
      ENNReal.ofReal (Real.exp (Real.exp (Real.exp c * (c * (z : ℝ))) - Real.exp (c * (z : ℝ)))))]
    have hae_top :
        (fun ω ↦ ∫⁻ z : ℕ, ENNReal.ofReal
          (Real.exp (Real.exp (Real.exp c * (c * (z : ℝ))) - Real.exp (c * (z : ℝ))))
          ∂bellMeasure (lam (-2 * d) ω)) =ᵐ[μ] fun _ : Ω ↦ (⊤ : ℝ≥0∞) := by
      filter_upwards [h.isCondBell.lam_pos (-2 * d)] with ω hω
      exact lintegral_double_exp_bellMeasure_eq_top hω hc
    rw [lintegral_congr_ae hae_top, lintegral_const, measure_univ, mul_one]
  rw [hstep1_eq] at hL1_lt_top
  have htop_le : ENNReal.ofReal (α₀ : ℝ) * ⊤ ≤
      ENNReal.ofReal (α₀ : ℝ) * ∫⁻ ω, ENNReal.ofReal
        (Real.exp (Real.exp (Real.exp c * (lam (-d) ω : ℝ)) -
          Real.exp (lam (-d) ω : ℝ))) ∂μ := by
    gcongr
    rw [← hstep2_top]
    exact hstep1_ge
  rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha₀).ne'] at htop_le
  exact not_top_lt (lt_of_le_of_lt htop_le hL1_lt_top)

/-- Corollary of `IsLinearBellIngarch.not_integrable_of_pos`: no weakly stationary parameter-linear
Bell-INGARCH$(p, q)$ process exists on a probability space when `0 < α₀` and some `0 < α i`. -/
theorem IsLinearBellIngarch.not_isWeaklyStationary_of_pos {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℤ mΩ} {X : ℤ → Ω → ℕ} {lam : ℤ → Ω → ℝ≥0} {μ : Measure[mΩ] Ω}
    [IsProbabilityMeasure μ] {p q : ℕ} {α₀ : ℝ≥0} {α : Fin p → ℝ≥0} {β : Fin q → ℝ≥0}
    (h : IsLinearBellIngarch p q α₀ α β ℱ X lam μ) (hα₀ : 0 < α₀)
    (hα : ∃ i : Fin p, 0 < α i) :
    ¬ IsWeaklyStationary (fun s ω ↦ (X s ω : ℝ)) μ :=
  fun hstat ↦ h.not_integrable_of_pos hα₀ hα fun s ↦ (hstat.memLp s).integrable one_le_two

/-- Non-vacuity witness for stationary parameter-linear `IsLinearBellIngarch` when `α = 0`:
for `(p, q) = (1, 1)` with `α₀ = 1`, `α = 0`, and `β₁ = 1 / 2` (`∑ α_i + ∑ β_j = 1 / 2 < 1`),
`twoStateBellPathMeasure 2 2` is a weakly stationary `IsLinearBellIngarch` process with
unconditional mean `2 * exp 2`. At `α = 0`, the denominator `∑ i, α i` of the formula printed
in Section 3, Theorem (1) (`main.tex`, line 154) vanishes, so that formula is undefined on
this stationary parameter-linear regime (while for `∃ i, 0 < α i`,
`IsLinearBellIngarch.not_isWeaklyStationary_of_pos` shows no weakly stationary parameter-linear
process exists). -/
theorem exists_stationary_paramLinear_zero_alpha :
    let νZ := twoStateBellPathMeasure 2 2
    let lam : ℤ → (ℤ → ℕ) → ℝ≥0 := fun _ _ ↦ 2
    IsLinearBellIngarch 1 1 1 (fun _ ↦ 0) (fun _ ↦ (1 / 2 : ℝ≥0))
        (Filtration.piLE (X := fun _ : ℤ ↦ ℕ)) (fun t ω ↦ ω t) lam νZ ∧
      IsWeaklyStationary (fun t (ω : ℤ → ℕ) ↦ (ω t : ℝ)) νZ ∧
      ∫ ω, (ω 0 : ℝ) ∂νZ = 2 * Real.exp 2 := by
  intro νZ lam
  have hgen := isGeneralBellIngarch_twoStateBellProcess
    (by positivity : (0 : ℝ≥0) < 2) (by positivity : (0 : ℝ≥0) < 2) le_rfl 1
  have hlam_eq : (fun (t : ℤ) (ω : ℤ → ℕ) ↦ twoStateIntensity 2 2 (ω (t - 1))) = lam := by
    ext t ω; simp [lam, twoStateIntensity_apply]
  have hlin : IsLinearBellIngarch 1 1 1 (fun _ ↦ 0) (fun _ ↦ (1 / 2 : ℝ≥0))
      (Filtration.piLE (X := fun _ : ℤ ↦ ℕ)) (fun t ω ↦ ω t) lam νZ := by
    rw [isLinearBellIngarch_iff]
    exact ⟨hlam_eq ▸ hgen.isCondBell, fun _ ↦ Eventually.of_forall fun _ ↦ by norm_num [lam]⟩
  have hmean : ∫ ω, (ω 0 : ℝ) ∂νZ = 2 * Real.exp 2 := by
    have hm : ∫ x : ℕ, (x : ℝ) ∂νZ.map (fun ω ↦ ω 0) = ∫ ω, (ω 0 : ℝ) ∂νZ :=
      integral_map (measurable_pi_apply 0).aemeasurable Measurable.of_discrete.aestronglyMeasurable
    rw [map_eval_twoStateBellPathMeasure 2 2 0, integral_natCast_twoStateBellInvariant] at hm
    rw [← hm]
    norm_num
    ring
  exact ⟨hlin, isWeaklyStationary_twoStateBellProcess 2 2, hmean⟩

/-! ### Part (2): Unconditional variance via the law of total variance -/

section UnconditionalVariance

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
variable {ℱ : Filtration ℤ mΩ} {X : ℤ → Ω → ℕ} {lam : ℤ → Ω → ℝ≥0} {μ : Measure[mΩ] Ω}

/-- Law of total variance decomposition for a conditional Bell process `X_t ∈ L²(μ)`:
`Var(X_t) = E[lam_t * (1 + lam_t) * exp(lam_t)] + Var(lam_t * exp(lam_t))`. -/
theorem IsCondBell.variance_natCast_eq (h : IsCondBell ℱ X lam μ) [IsProbabilityMeasure μ]
    {t : ℤ} (hX : MemLp (fun ω ↦ (X t ω : ℝ)) 2 μ) :
    Var[fun ω ↦ (X t ω : ℝ); μ] =
      (∫ ω, condVarBell lam t ω ∂μ) + Var[condMeanBell lam t; μ] := by
  have htot := integral_condVar_add_variance_condExp (ℱ.le (t - 1)) hX
  rw [← htot, integral_congr_ae (h.condVar_natCast_eq hX),
    variance_congr (h.condExp_natCast_eq (hX.integrable one_le_two))]

end UnconditionalVariance

/-- Unconditional variance expression printed on the second line of Section 3, Theorem (2) of
`arXiv:2311.11352v1` (`main.tex`, line 161):
`E[λ_t](1 + E[λ_t]) exp(E[λ_t]) + Var(λ_t) exp(Var(λ_t))`. -/
def printedBellVarFormula (meanLam varLam : ℝ) : ℝ :=
  meanLam * (1 + meanLam) * Real.exp meanLam + varLam * Real.exp varLam

private lemma integral_comp_twoStateIntensity_invariant (θ₀ θ₁ : ℝ≥0) (ψ : ℝ≥0 → ℝ) :
    ∫ x : ℕ, ψ (twoStateIntensity θ₀ θ₁ x) ∂twoStateBellInvariant θ₀ θ₁ =
      twoStateWeightZero θ₀ θ₁ * ψ θ₀ + (1 - twoStateWeightZero θ₀ θ₁) * ψ θ₁ := by
  have hsplit (x : ℕ) :
      ψ (twoStateIntensity θ₀ θ₁ x) =
        ψ θ₁ + Set.indicator ({0} : Set ℕ) (fun _ ↦ ψ θ₀ - ψ θ₁) x := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp [twoStateIntensity_apply]
    · simp [twoStateIntensity_apply, hx]
  have h0_real : (twoStateBellInvariant θ₀ θ₁).real {0} = twoStateWeightZero θ₀ θ₁ := by
    have hp0 : (bellMeasure θ₀).real {0} = Real.exp (1 - Real.exp (θ₀ : ℝ)) := by simp
    have hp1 : (bellMeasure θ₁).real {0} = Real.exp (1 - Real.exp (θ₁ : ℝ)) := by simp
    have hden_pos : 0 < 1 - (bellMeasure θ₀).real {0} + (bellMeasure θ₁).real {0} := by
      rw [hp0, hp1]
      have hle : Real.exp (1 - Real.exp (θ₀ : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [Real.one_le_exp θ₀.coe_nonneg])
      linarith [Real.exp_pos (1 - Real.exp (θ₁ : ℝ))]
    have hnonneg_sum :
        0 ≤ twoStateWeightZero θ₀ θ₁ * (bellMeasure θ₀).real {0} +
          (1 - twoStateWeightZero θ₀ θ₁) * (bellMeasure θ₁).real {0} :=
      add_nonneg (mul_nonneg (twoStateWeightZero_pos θ₀ θ₁).le measureReal_nonneg)
        (mul_nonneg (sub_nonneg.mpr (twoStateWeightZero_le_one θ₀ θ₁)) measureReal_nonneg)
    rw [measureReal_def, twoStateBellInvariant_def, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul,
      ← ofReal_measureReal (measure_ne_top (bellMeasure θ₀) {0}),
      ← ofReal_measureReal (measure_ne_top (bellMeasure θ₁) {0}),
      ← ENNReal.ofReal_mul (twoStateWeightZero_pos θ₀ θ₁).le,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr (twoStateWeightZero_le_one θ₀ θ₁)),
      ← ENNReal.ofReal_add (mul_nonneg (twoStateWeightZero_pos θ₀ θ₁).le measureReal_nonneg)
        (mul_nonneg (sub_nonneg.mpr (twoStateWeightZero_le_one θ₀ θ₁)) measureReal_nonneg),
      ENNReal.toReal_ofReal hnonneg_sum]
    rw [twoStateWeightZero_def]
    field_simp [hden_pos.ne']
    ring
  simp_rw [hsplit]
  rw [integral_add (integrable_const _)
      ((integrable_const _).indicator (measurableSet_singleton 0)),
    integral_const, probReal_univ, one_smul,
    integral_indicator_const _ (measurableSet_singleton 0), h0_real, smul_eq_mul]
  ring

private lemma integral_comp_lam_zero_twoStateBellProcess (θ₀ θ₁ : ℝ≥0) (ψ : ℝ≥0 → ℝ) :
    ∫ ω : ℤ → ℕ, ψ (twoStateIntensity θ₀ θ₁ (ω (-1))) ∂twoStateBellPathMeasure θ₀ θ₁ =
      twoStateWeightZero θ₀ θ₁ * ψ θ₀ + (1 - twoStateWeightZero θ₀ θ₁) * ψ θ₁ := by
  have hmap :
      ∫ x : ℕ, ψ (twoStateIntensity θ₀ θ₁ x)
          ∂(twoStateBellPathMeasure θ₀ θ₁).map (fun ω : ℤ → ℕ ↦ ω (-1)) =
        ∫ ω : ℤ → ℕ, ψ (twoStateIntensity θ₀ θ₁ (ω (-1))) ∂twoStateBellPathMeasure θ₀ θ₁ :=
    integral_map (measurable_pi_apply (-1)).aemeasurable Measurable.of_discrete.aestronglyMeasurable
  rw [map_eval_twoStateBellPathMeasure θ₀ θ₁ (-1),
    integral_comp_twoStateIntensity_invariant] at hmap
  exact hmap.symm

private lemma integral_comp_lam_zero_one_two (ψ : ℝ≥0 → ℝ) :
    ∫ ω : ℤ → ℕ, ψ (twoStateIntensity 1 2 (ω (0 - 1))) ∂twoStateBellPathMeasure 1 2 =
      twoStateWeightZero 1 2 * ψ 1 + (1 - twoStateWeightZero 1 2) * ψ 2 := by
  have h01 : (0 - 1 : ℤ) = -1 := by norm_num
  simp_rw [h01]
  exact integral_comp_lam_zero_twoStateBellProcess 1 2 ψ

/-- Disproof of the second printed variance identity
`Var(X_t) = printedBellVarFormula E[λ_t] Var(λ_t)` (`main.tex`, line 161) on the stationary
non-i.i.d. Bell-INGARCH process `twoStateBellPathMeasure 1 2` at `t = 0`: the true variance
`Var(X_0)` strictly exceeds `printedBellVarFormula E[λ_0] Var(λ_0)`. -/
theorem not_printedBellVarFormula_twoStateBellProcess :
    let νZ := twoStateBellPathMeasure 1 2
    let lam : ℤ → (ℤ → ℕ) → ℝ≥0 := fun t ω ↦ twoStateIntensity 1 2 (ω (t - 1))
    printedBellVarFormula (∫ ω, (lam 0 ω : ℝ) ∂νZ) (Var[fun ω ↦ (lam 0 ω : ℝ); νZ]) <
      Var[fun ω : ℤ → ℕ ↦ (ω 0 : ℝ); νZ] := by
  intro νZ lam
  have hspec := isGeneralBellIngarch_twoStateBellProcess
    (by positivity : (0 : ℝ≥0) < 1) (by positivity : (0 : ℝ≥0) < 2) le_rfl 1
  have hX0 : MemLp (fun ω : ℤ → ℕ ↦ (ω 0 : ℝ)) 2 νZ :=
    memLp_coord_twoStateBellPathMeasure 1 2 0 2
  have hvar_true := hspec.isCondBell.variance_natCast_eq hX0
  set w : ℝ := twoStateWeightZero 1 2
  have hw_pos : 0 < w := twoStateWeightZero_pos 1 2
  have hw_lt_one : w < 1 := by
    have hle := twoStateWeightZero_le_one 1 2
    have hp0_lt : (bellMeasure 1).real {0} < 1 := by
      rw [bellMeasure_real_singleton]
      simp only [NNReal.coe_one, one_pow, one_mul, Nat.bell_zero, Nat.cast_one, mul_one,
        Nat.factorial_zero, div_one, Real.exp_lt_one_iff, sub_lt_zero]
      exact Real.one_lt_exp_iff.mpr zero_lt_one
    have hp1_pos : 0 < (bellMeasure 2).real {0} :=
      bellMeasure_real_singleton_pos (by positivity) 0
    have hden_pos : 0 < 1 - (bellMeasure 1).real {0} + (bellMeasure 2).real {0} := by linarith
    dsimp only [w]
    rw [twoStateWeightZero_def, div_lt_one hden_pos]
    linarith
  have hw1_pos : 0 < 1 - w := sub_pos.mpr hw_lt_one
  have hlam_bound (ω : ℤ → ℕ) : ‖(lam 0 ω : ℝ)‖ ≤ 2 := by
    dsimp only [lam]
    rw [twoStateIntensity_apply, Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
    split_ifs <;> norm_num
  have hlam_meas : Measurable (fun ω : ℤ → ℕ ↦ (lam 0 ω : ℝ)) :=
    measurable_coe_nnreal_real.comp
      (Measurable.of_discrete.comp (measurable_pi_apply (0 - 1 : ℤ)))
  have hlam_memLp : MemLp (fun ω : ℤ → ℕ ↦ (lam 0 ω : ℝ)) 2 νZ :=
    MemLp.of_bound hlam_meas.aestronglyMeasurable 2 (Eventually.of_forall hlam_bound)
  have hZ_bound (ω : ℤ → ℕ) : ‖condMeanBell lam 0 ω‖ ≤ 2 * Real.exp 2 := by
    rw [condMeanBell_apply, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    dsimp only [lam]
    rw [twoStateIntensity_apply]
    split_ifs
    · simp only [NNReal.coe_one, one_mul]
      exact (Real.exp_le_exp.mpr (by norm_num)).trans
        (le_mul_of_one_le_left (Real.exp_pos 2).le (by norm_num))
    · norm_num
  have hZ_memLp : MemLp (condMeanBell lam 0) 2 νZ :=
    MemLp.of_bound
      ((hspec.isCondBell.stronglyMeasurable_condMeanBell 0).mono
        (Filtration.le _ _)).aestronglyMeasurable (2 * Real.exp 2)
      (Eventually.of_forall hZ_bound)
  have hlam_mean : ∫ ω, (lam 0 ω : ℝ) ∂νZ = 2 - w := by
    have hi := integral_comp_lam_zero_one_two (fun θ : ℝ≥0 ↦ (θ : ℝ))
    dsimp only [lam, w] at hi ⊢
    rw [hi]
    norm_num
    ring
  have hlam_sq : ∫ ω, (lam 0 ω : ℝ) ^ 2 ∂νZ = 4 - 3 * w := by
    have hi := integral_comp_lam_zero_one_two (fun θ : ℝ≥0 ↦ (θ : ℝ) ^ 2)
    dsimp only [lam, w] at hi ⊢
    rw [hi]
    norm_num
    ring
  have hlam_var : Var[fun ω ↦ (lam 0 ω : ℝ); νZ] = w * (1 - w) := by
    rw [variance_eq_sub hlam_memLp]
    simp only [Pi.pow_apply]
    rw [hlam_sq, hlam_mean]
    ring
  have hcondVar_mean :
      ∫ ω, condVarBell lam 0 ω ∂νZ = w * (2 * Real.exp 1) + (1 - w) * (6 * Real.exp 2) := by
    have hi := integral_comp_lam_zero_one_two
      (fun θ : ℝ≥0 ↦ (θ : ℝ) * (1 + (θ : ℝ)) * Real.exp (θ : ℝ))
    simp only [condVarBell_apply]
    dsimp only [lam, w] at hi ⊢
    rw [hi]
    norm_num
  have hZ_mean : ∫ ω, condMeanBell lam 0 ω ∂νZ = w * Real.exp 1 + (1 - w) * (2 * Real.exp 2) := by
    have hi := integral_comp_lam_zero_one_two (fun θ : ℝ≥0 ↦ (θ : ℝ) * Real.exp (θ : ℝ))
    simp only [condMeanBell_apply]
    dsimp only [lam, w] at hi ⊢
    rw [hi]
    norm_num
  have hZ_sq :
      ∫ ω, condMeanBell lam 0 ω ^ 2 ∂νZ =
        w * Real.exp 1 ^ 2 + (1 - w) * (2 * Real.exp 2) ^ 2 := by
    have hi := integral_comp_lam_zero_one_two (fun θ : ℝ≥0 ↦ ((θ : ℝ) * Real.exp (θ : ℝ)) ^ 2)
    simp only [condMeanBell_apply]
    dsimp only [lam, w] at hi ⊢
    rw [hi]
    norm_num
  have hZ_var : Var[condMeanBell lam 0; νZ] = w * (1 - w) * (2 * Real.exp 2 - Real.exp 1) ^ 2 := by
    rw [variance_eq_sub hZ_memLp]
    simp only [Pi.pow_apply]
    rw [hZ_sq, hZ_mean]
    ring
  have hexp1_lo : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
  have hexp1_hi : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hexp2_eq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  have hw_lt_half : w < 1 / 2 := by
    have hp0_eq : (bellMeasure 1).real {0} = Real.exp (1 - Real.exp 1) := by simp
    have hp1_eq : (bellMeasure 2).real {0} = Real.exp (1 - Real.exp 2) := by simp
    have hp0_lt : (bellMeasure 1).real {0} < 1 / 2 := by
      rw [hp0_eq]
      have h1 : Real.exp (1 - Real.exp 1) < Real.exp (-1) := Real.exp_lt_exp.mpr (by linarith)
      rw [Real.exp_neg] at h1
      have h2 : (Real.exp 1)⁻¹ < 1 / 2 := by
        rw [inv_lt_comm₀ (by positivity) (by norm_num)]
        linarith
      linarith
    have hp1_lt : (bellMeasure 2).real {0} < 1 / 2 := by
      rw [hp1_eq]
      have h1 : Real.exp (1 - Real.exp 2) < Real.exp (-1) :=
        Real.exp_lt_exp.mpr (by rw [hexp2_eq]; nlinarith)
      rw [Real.exp_neg] at h1
      have h2 : (Real.exp 1)⁻¹ < 1 / 2 := by
        rw [inv_lt_comm₀ (by positivity) (by norm_num)]
        linarith
      linarith
    have hp1_nonneg : 0 ≤ (bellMeasure 2).real {0} := measureReal_nonneg
    have hden_pos : 0 < 1 - (bellMeasure 1).real {0} + (bellMeasure 2).real {0} := by linarith
    dsimp only [w]
    rw [twoStateWeightZero_def, div_lt_div_iff₀ hden_pos (by norm_num)]
    linarith
  have hexp_var_lt : Real.exp (w * (1 - w)) < Real.exp 1 :=
    Real.exp_lt_exp.mpr (by nlinarith)
  have hterm1_lt :
      (2 - w) * (1 + (2 - w)) * Real.exp (2 - w) <
        w * (2 * Real.exp 1) + (1 - w) * (6 * Real.exp 2) := by
    have hpoly : (2 - w) * (1 + (2 - w)) < 6 * (1 - w) * (1 + w) := by
      have hid : 6 * (1 - w) * (1 + w) - (2 - w) * (1 + (2 - w)) = w * (5 - 7 * w) := by ring
      nlinarith
    have hstep1 :
        (2 - w) * (1 + (2 - w)) * Real.exp (2 - w) <
          6 * (1 - w) * ((1 + w) * Real.exp (2 - w)) := by
      have hmul := mul_lt_mul_of_pos_right hpoly (Real.exp_pos (2 - w))
      linarith
    have hstep2 : (1 + w) * Real.exp (2 - w) ≤ Real.exp 2 := by
      calc (1 + w) * Real.exp (2 - w)
          ≤ Real.exp w * Real.exp (2 - w) :=
            mul_le_mul_of_nonneg_right (add_comm 1 w ▸ Real.add_one_le_exp w) (Real.exp_pos _).le
        _ = Real.exp (w + (2 - w)) := (Real.exp_add w (2 - w)).symm
        _ = Real.exp 2 := by ring_nf
    have hstep3 :
        6 * (1 - w) * ((1 + w) * Real.exp (2 - w)) ≤ (1 - w) * (6 * Real.exp 2) := by
      have hmul := mul_le_mul_of_nonneg_left hstep2 (by linarith : 0 ≤ 6 * (1 - w))
      linarith
    have hstep4 : 0 < w * (2 * Real.exp 1) := by positivity
    linarith
  have hterm2_lt :
      w * (1 - w) * Real.exp (w * (1 - w)) <
        w * (1 - w) * (2 * Real.exp 2 - Real.exp 1) ^ 2 := by
    have hsq_gt : Real.exp 1 < (2 * Real.exp 2 - Real.exp 1) ^ 2 := by
      rw [hexp2_eq]
      nlinarith
    exact mul_lt_mul_of_pos_left (hexp_var_lt.trans hsq_gt) (mul_pos hw_pos hw1_pos)
  rw [hvar_true, printedBellVarFormula, hlam_mean, hlam_var, hcondVar_mean, hZ_var]
  linarith

private lemma convexOn_condVar_map :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun u : ℝ ↦ u * (1 + u) * Real.exp u) := by
  refine convexOn_of_deriv2_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) (by fun_prop) ?_
  intro x hx
  rw [interior_Ici, Set.mem_Ioi] at hx
  have hd1 : deriv (fun u : ℝ ↦ u * (1 + u) * Real.exp u) =
      fun u : ℝ ↦ (u ^ 2 + 3 * u + 1) * Real.exp u := by
    ext u
    have hp : HasDerivAt (fun v : ℝ ↦ v * (1 + v)) (1 * (1 + u) + u * 1) u := by
      convert (hasDerivAt_id u).mul ((hasDerivAt_id u).const_add (1 : ℝ)) using 1
      · ext v; simp
      · simp
    have h1 : HasDerivAt (fun v : ℝ ↦ v * (1 + v) * Real.exp v)
        ((u ^ 2 + 3 * u + 1) * Real.exp u) u := by
      convert hp.mul (Real.hasDerivAt_exp u) using 1
      ring
    exact h1.deriv
  have hd2 : deriv (deriv (fun u : ℝ ↦ u * (1 + u) * Real.exp u)) x =
      (x ^ 2 + 5 * x + 4) * Real.exp x := by
    rw [hd1]
    have hp2 : HasDerivAt (fun v : ℝ ↦ v ^ 2 + 3 * v + 1) (2 * x + 3) x := by
      convert (((hasDerivAt_id x).pow 2).add ((hasDerivAt_id x).const_mul 3)).add_const
        (1 : ℝ) using 1
      · ext v; simp
      · simp
    have h2 : HasDerivAt (fun v : ℝ ↦ (v ^ 2 + 3 * v + 1) * Real.exp v)
        ((x ^ 2 + 5 * x + 4) * Real.exp x) x := by
      convert hp2.mul (Real.hasDerivAt_exp x) using 1
      ring
    exact h2.deriv
  rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, hd2]
  positivity

private lemma mul_exp_diff_mul_ge {a b : ℝ} (ha : 1 / 2 ≤ a) (hb : 1 / 2 ≤ b) :
    (3 / 2 : ℝ) * Real.exp (1 / 2) * (b - a) ^ 2 ≤
      (b * Real.exp b - a * Real.exp a) * (b - a) := by
  have hmono {x y : ℝ} (hx : 1 / 2 ≤ x) (hxy : x ≤ y) :
      (3 / 2 : ℝ) * Real.exp (1 / 2) * (y - x) ≤ y * Real.exp y - x * Real.exp x := by
    have hsplit : y * Real.exp y - x * Real.exp x =
        (y - x) * Real.exp y + x * Real.exp x * (Real.exp (y - x) - 1) := by
      rw [mul_sub, mul_one, mul_assoc, ← Real.exp_add]
      ring_nf
    rw [hsplit]
    have hy_ge : 1 / 2 ≤ y := hx.trans hxy
    have h1 : (y - x) * Real.exp (1 / 2) ≤ (y - x) * Real.exp y :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hy_ge) (sub_nonneg.mpr hxy)
    have h2 : (1 / 2 : ℝ) * Real.exp (1 / 2) * (y - x) ≤
        x * Real.exp x * (Real.exp (y - x) - 1) := by
      have he_sub : y - x ≤ Real.exp (y - x) - 1 := by linarith [Real.add_one_le_exp (y - x)]
      have hxe : (1 / 2 : ℝ) * Real.exp (1 / 2) ≤ x * Real.exp x :=
        mul_le_mul hx (Real.exp_le_exp.mpr hx) (Real.exp_pos _).le (by linarith)
      calc
        (1 / 2 : ℝ) * Real.exp (1 / 2) * (y - x)
          ≤ (x * Real.exp x) * (y - x) := mul_le_mul_of_nonneg_right hxe (sub_nonneg.mpr hxy)
        _ ≤ x * Real.exp x * (Real.exp (y - x) - 1) :=
            mul_le_mul_of_nonneg_left he_sub (by positivity)
    linarith
  rcases le_total a b with hab | hba
  · have hm := mul_le_mul_of_nonneg_right (hmono ha hab) (sub_nonneg.mpr hab)
    linarith [show (3 / 2 : ℝ) * Real.exp (1 / 2) * (b - a) * (b - a) =
      (3 / 2 : ℝ) * Real.exp (1 / 2) * (b - a) ^ 2 by ring]
  · have hm := mul_le_mul_of_nonneg_right (hmono hb hba) (sub_nonneg.mpr hba)
    have heq1 : (a * Real.exp a - b * Real.exp b) * (a - b) =
        (b * Real.exp b - a * Real.exp a) * (b - a) := by ring
    have heq2 : (3 / 2 : ℝ) * Real.exp (1 / 2) * (a - b) * (a - b) =
        (3 / 2 : ℝ) * Real.exp (1 / 2) * (b - a) ^ 2 := by ring
    linarith

/-- Disproof of `printedBellVarFormula` (`main.tex`, line 161) across every second-order stationary
mean-linear Bell-INGARCH$(1, 1)$ process with `(α₀, α₁, β₁) = (1, 1/2, 0)`: at every time `t : ℤ`,
`printedBellVarFormula E[λ_t] Var(λ_t) < Var(X_t)`. -/
theorem not_printedBellVarFormula_meanLinear {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℤ mΩ} {X : ℤ → Ω → ℕ} {lam : ℤ → Ω → ℝ≥0} {μ : Measure[mΩ] Ω}
    [IsProbabilityMeasure μ]
    (h : IsMeanLinearBellIngarch 1 1 1 (fun _ ↦ (1 / 2 : ℝ≥0)) (fun _ ↦ 0) ℱ X lam μ)
    (hX_stat : IsWeaklyStationary (fun s ω ↦ (X s ω : ℝ)) μ)
    (hZ_stat : IsWeaklyStationary (condMeanBell lam) μ) (t : ℤ) :
    printedBellVarFormula (∫ ω, (lam t ω : ℝ) ∂μ) (Var[fun ω ↦ (lam t ω : ℝ); μ]) <
      Var[fun ω ↦ (X t ω : ℝ); μ] := by
  have hX_mean_eq (s : ℤ) : ∫ ω, (X s ω : ℝ) ∂μ = 2 := by
    have hm := (not_printedBellMeanFormula_meanLinear h s
      (fun u ↦ (hX_stat.memLp u).integrable one_le_two)
      (fun u ↦ (hX_stat.integral_eq u).trans (hX_stat.integral_eq s).symm)).1
    exact hm
  have hZ_mean_eq (s : ℤ) : ∫ ω, condMeanBell lam s ω ∂μ = 2 :=
    (h.isCondBell.integral_natCast_eq_integral_condMeanBell
      ((hX_stat.memLp s).integrable one_le_two)).symm.trans (hX_mean_eq s)
  have hZ_rec (s : ℤ) :
      condMeanBell lam s =ᵐ[μ] fun ω ↦ 1 + (1 / 2 : ℝ) * (X (s - 1) ω : ℝ) := by
    filter_upwards [h.condMeanBell_ae_eq s] with ω hω
    simpa using hω
  have hlam_le_Z (ω : Ω) : (lam t ω : ℝ) ≤ condMeanBell lam t ω := by
    rw [condMeanBell_apply]
    exact le_mul_of_one_le_right (lam t ω).coe_nonneg (Real.one_le_exp (lam t ω).coe_nonneg)
  have hlam_meas : Measurable[mΩ] (fun ω ↦ (lam t ω : ℝ)) :=
    measurable_coe_nnreal_real.comp (h.isCondBell.measurable_lam t)
  have hlam_memLp : MemLp (fun ω ↦ (lam t ω : ℝ)) 2 μ := by
    refine (hZ_stat.memLp t).mono' hlam_meas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (lam t ω).coe_nonneg]
    exact hlam_le_Z ω
  have hcondVar_int (s : ℤ) : Integrable (condVarBell lam s) μ := by
    have hdom : Integrable (fun ω ↦ condMeanBell lam s ω + (condMeanBell lam s ω) ^ 2) μ :=
      ((hZ_stat.memLp s).integrable one_le_two).add (hZ_stat.memLp s).integrable_sq
    refine hdom.mono'
      (((h.isCondBell.stronglyMeasurable_condVarBell s).mono (ℱ.le (s - 1))).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (condVarBell_nonneg lam s ω), condVarBell_apply]
    have hl : (lam s ω : ℝ) ≤ condMeanBell lam s ω := by
      rw [condMeanBell_apply]
      exact le_mul_of_one_le_right (lam s ω).coe_nonneg (Real.one_le_exp (lam s ω).coe_nonneg)
    have heq : (lam s ω : ℝ) * (1 + (lam s ω : ℝ)) * Real.exp (lam s ω : ℝ) =
        (1 + (lam s ω : ℝ)) * condMeanBell lam s ω := by rw [condMeanBell_apply]; ring
    rw [heq]
    nlinarith [condMeanBell_nonneg lam s ω]
  have hZ_var_ge : (1 / 2 : ℝ) ≤ Var[condMeanBell lam t; μ] := by
    have hv1 : Var[condMeanBell lam t; μ] =
        (1 / 4 : ℝ) * Var[fun ω ↦ (X (t - 1) ω : ℝ); μ] := by
      have hm_half : AEStronglyMeasurable (fun ω ↦ (1 / 2 : ℝ) * (X (t - 1) ω : ℝ)) μ :=
        ((hX_stat.memLp (t - 1)).const_mul (1 / 2 : ℝ)).aestronglyMeasurable
      rw [variance_congr (hZ_rec t), variance_const_add hm_half 1, variance_const_mul]
      ring
    have hvX := h.isCondBell.variance_natCast_eq (hX_stat.memLp (t - 1))
    have hcv_ge : 2 ≤ ∫ ω, condVarBell lam (t - 1) ω ∂μ := by
      rw [← hZ_mean_eq (t - 1)]
      refine integral_mono ((hZ_stat.memLp (t - 1)).integrable one_le_two) (hcondVar_int (t - 1))
        fun ω ↦ ?_
      rw [condVarBell_apply, condMeanBell_apply]
      have hsq_exp : 0 ≤ (lam (t - 1) ω : ℝ) ^ 2 * Real.exp (lam (t - 1) ω : ℝ) := by positivity
      linarith
    have hvZ_nn : 0 ≤ Var[condMeanBell lam (t - 1); μ] := variance_nonneg _ _
    linarith
  have hterm1_le :
      (∫ ω, (lam t ω : ℝ) ∂μ) * (1 + ∫ ω, (lam t ω : ℝ) ∂μ) * Real.exp (∫ ω, (lam t ω : ℝ) ∂μ) ≤
        ∫ ω, condVarBell lam t ω ∂μ := by
    have hcomp : condVarBell lam t =
        (fun u : ℝ ↦ u * (1 + u) * Real.exp u) ∘ fun ω ↦ (lam t ω : ℝ) := by
      ext ω; simp [condVarBell_apply]
    rw [hcomp]
    exact convexOn_condVar_map.map_integral_le (by fun_prop) isClosed_Ici
      (Eventually.of_forall fun ω ↦ (lam t ω).coe_nonneg)
      (hlam_memLp.integrable one_le_two) (hcomp ▸ hcondVar_int t)
  have hlam_ge_half : ∀ᵐ ω ∂μ, (1 / 2 : ℝ) ≤ (lam t ω : ℝ) := by
    filter_upwards [hZ_rec t] with ω hω
    have hZ1 : 1 ≤ condMeanBell lam t ω := by
      rw [hω]; linarith [Nat.cast_nonneg (α := ℝ) (X (t - 1) ω)]
    by_contra hlt_not
    have hlt : (lam t ω : ℝ) < 1 / 2 := not_le.mp hlt_not
    have hexp_half_lt : Real.exp (1 / 2 : ℝ) < 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < 2 ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
        linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hlt1 : condMeanBell lam t ω < 1 := by
      rw [condMeanBell_apply]
      have he : Real.exp (lam t ω : ℝ) < 2 := (Real.exp_lt_exp.mpr hlt).trans hexp_half_lt
      nlinarith [(lam t ω).coe_nonneg, Real.exp_pos (lam t ω : ℝ)]
    linarith
  set mL : ℝ := ∫ ω, (lam t ω : ℝ) ∂μ
  set vL : ℝ := Var[fun ω ↦ (lam t ω : ℝ); μ]
  have hmL_ge : 1 / 2 ≤ mL := by
    have hc : ∫ _ : Ω, (1 / 2 : ℝ) ∂μ = 1 / 2 := by simp
    rw [← hc]
    exact integral_mono_ae (integrable_const _) (hlam_memLp.integrable one_le_two) hlam_ge_half
  have hvL_nn : 0 ≤ vL := variance_nonneg _ _
  have hvL_le_one : vL ≤ 1 := by
    have hsq_le : ∀ᵐ ω ∂μ, ((lam t ω : ℝ) - 1 / 2) ^ 2 ≤ (1 / 2 : ℝ) * condMeanBell lam t ω := by
      filter_upwards [hlam_ge_half] with ω hω
      set u : ℝ := (lam t ω : ℝ)
      have hu2 : (1 + u / 2) ^ 2 ≤ Real.exp u := by
        have h1 : 1 + u / 2 ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
        calc
          (1 + u / 2) ^ 2 ≤ (Real.exp (u / 2)) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
          _ = Real.exp u := by rw [← Real.exp_nat_mul]; ring_nf
      have hpoly : (u - 1 / 2) ^ 2 ≤ (1 / 2 : ℝ) * u * (1 + u / 2) ^ 2 := by
        have hid : (1 / 2 : ℝ) * u * (1 + u / 2) ^ 2 - (u - 1 / 2) ^ 2 =
            (1 / 8 : ℝ) * (u * (u - 2) ^ 2 + 8 * u - 2) := by ring
        have hnn : 0 ≤ u * (u - 2) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
        linarith
      rw [condMeanBell_apply]
      exact hpoly.trans (by
        have hm := mul_le_mul_of_nonneg_left hu2 (show 0 ≤ (1 / 2 : ℝ) * u by linarith)
        linarith)
    have hsub_mem : MemLp (fun ω ↦ (lam t ω : ℝ) - 1 / 2) 2 μ :=
      hlam_memLp.sub (memLp_const (1 / 2 : ℝ))
    have hv_eq : Var[fun ω ↦ (lam t ω : ℝ) - 1 / 2; μ] = vL :=
      variance_sub_const hlam_meas.aestronglyMeasurable (1 / 2 : ℝ)
    have hv_le_sq : vL ≤ ∫ ω, ((lam t ω : ℝ) - 1 / 2) ^ 2 ∂μ := by
      rw [← hv_eq, variance_eq_sub hsub_mem]
      simp only [Pi.pow_apply]
      linarith [sq_nonneg (∫ ω, ((lam t ω : ℝ) - 1 / 2) ∂μ)]
    have hint_le : ∫ ω, ((lam t ω : ℝ) - 1 / 2) ^ 2 ∂μ ≤
        ∫ ω, (1 / 2 : ℝ) * condMeanBell lam t ω ∂μ :=
      integral_mono_ae hsub_mem.integrable_sq
        (((hZ_stat.memLp t).integrable one_le_two).const_mul _) hsq_le
    rw [integral_const_mul, hZ_mean_eq t] at hint_le
    linarith
  have hvar_ratio : (9 / 4 : ℝ) * Real.exp 1 * vL ≤ Var[condMeanBell lam t; μ] := by
    let c0 : ℝ := (3 / 2 : ℝ) * Real.exp (1 / 2)
    have hc0_sq : c0 ^ 2 = (9 / 4 : ℝ) * Real.exp 1 := by
      dsimp only [c0]
      rw [mul_pow, ← Real.exp_nat_mul]
      norm_num
    have hcov_ge : c0 * vL ≤ cov[condMeanBell lam t, fun ω ↦ (lam t ω : ℝ); μ] := by
      have hp_int : Integrable
          (fun ω ↦ (condMeanBell lam t ω - mL * Real.exp mL) * ((lam t ω : ℝ) - mL)) μ :=
        ((hZ_stat.memLp t).sub (memLp_const _)).integrable_mul
          (hlam_memLp.sub (memLp_const _))
      have hp_ge : ∀ᵐ ω ∂μ, c0 * ((lam t ω : ℝ) - mL) ^ 2 ≤
          (condMeanBell lam t ω - mL * Real.exp mL) * ((lam t ω : ℝ) - mL) := by
        filter_upwards [hlam_ge_half] with ω hω
        rw [condMeanBell_apply]
        exact mul_exp_diff_mul_ge hmL_ge hω
      have hint_ge :
          ∫ ω, c0 * ((lam t ω : ℝ) - mL) ^ 2 ∂μ ≤
            ∫ ω, (condMeanBell lam t ω - mL * Real.exp mL) * ((lam t ω : ℝ) - mL) ∂μ :=
        integral_mono_ae ((hlam_memLp.sub (memLp_const mL)).integrable_sq.const_mul c0)
          hp_int hp_ge
      have hlhs : ∫ ω, c0 * ((lam t ω : ℝ) - mL) ^ 2 ∂μ = c0 * vL := by
        rw [integral_const_mul, ← variance_eq_integral hlam_meas.aemeasurable]
      have hrhs :
          ∫ ω, (condMeanBell lam t ω - mL * Real.exp mL) * ((lam t ω : ℝ) - mL) ∂μ =
            cov[condMeanBell lam t, fun ω ↦ (lam t ω : ℝ); μ] := by
        have h1 : cov[fun ω ↦ condMeanBell lam t ω - mL * Real.exp mL,
            fun ω ↦ (lam t ω : ℝ) - mL; μ] =
              cov[condMeanBell lam t, fun ω ↦ (lam t ω : ℝ); μ] := by
          rw [covariance_sub_const_left ((hZ_stat.memLp t).integrable one_le_two),
            covariance_sub_const_right (hlam_memLp.integrable one_le_two)]
        have hcs := covariance_eq_sub
          (X := fun ω ↦ condMeanBell lam t ω - mL * Real.exp mL)
          (Y := fun ω ↦ (lam t ω : ℝ) - mL)
          ((hZ_stat.memLp t).sub (memLp_const _)) (hlam_memLp.sub (memLp_const _))
        rw [← h1, hcs]
        have hm2 : ∫ ω, ((lam t ω : ℝ) - mL) ∂μ = 0 := by
          rw [integral_sub (hlam_memLp.integrable one_le_two) (integrable_const mL),
            integral_const, probReal_univ, one_smul]
          dsimp [mL]; ring
        rw [hm2, mul_zero, sub_zero]
        rfl
      linarith
    have hv_diff_nn :
        0 ≤ Var[fun ω ↦ condMeanBell lam t ω - c0 * (lam t ω : ℝ); μ] := variance_nonneg _ _
    rw [variance_fun_sub (hZ_stat.memLp t) (hlam_memLp.const_mul c0),
      covariance_const_mul_right, variance_const_mul, hc0_sq] at hv_diff_nn
    have hmul_cov : c0 ^ 2 * vL ≤ c0 * cov[condMeanBell lam t, fun ω ↦ (lam t ω : ℝ); μ] := by
      have hc0_nn : 0 ≤ c0 := by dsimp [c0]; positivity
      have hm := mul_le_mul_of_nonneg_left hcov_ge hc0_nn
      linarith [show c0 * (c0 * vL) = c0 ^ 2 * vL by ring]
    rw [hc0_sq] at hmul_cov
    linarith
  have hterm2_lt : vL * Real.exp vL < Var[condMeanBell lam t; μ] := by
    have hexp_le : vL * Real.exp vL ≤ Real.exp 1 * vL := by
      have he : Real.exp vL ≤ Real.exp 1 := Real.exp_le_exp.mpr hvL_le_one
      have hm := mul_le_mul_of_nonneg_left he hvL_nn
      linarith
    linarith
  rw [h.isCondBell.variance_natCast_eq (hX_stat.memLp t), printedBellVarFormula]
  linarith

/-- Unconditional concrete non-vacuity witness for `not_printedBellVarFormula_meanLinear` on
`meanLinearPairPathMeasure 1 (1 / 2) 0`. -/
theorem not_printedBellVarFormula_meanLinear_witness :
    let hsum : ((1 / 2 : ℝ≥0) : ℝ) + ((0 : ℝ≥0) : ℝ) ≤ 1 / 2 := by norm_num
    let νZ := meanLinearPairPathMeasure 1 (1 / 2) 0 hsum
    let lam := meanLinearPairIntensity 1 (1 / 2) 0
    printedBellVarFormula (∫ ω, (lam 0 ω : ℝ) ∂νZ) (Var[fun ω ↦ (lam 0 ω : ℝ); νZ]) <
      Var[fun ω ↦ ((ω 0).1 : ℝ); νZ] := by
  intro hsum νZ lam
  exact not_printedBellVarFormula_meanLinear
    (isMeanLinearBellIngarch_meanLinearPairProcess zero_lt_one hsum)
    (isWeaklyStationary_meanLinearPairCount 1 (1 / 2) 0 hsum)
    (isWeaklyStationary_meanLinearPairCondMean 1 (1 / 2) 0 hsum) 0

/-! ### Part (3): Cross-covariance `cov(X_t, Z_{t-k})` -/

section CrossCovariance

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
variable {ℱ : Filtration ℤ mΩ} {X : ℤ → Ω → ℕ} {lam : ℤ → Ω → ℝ≥0} {μ : Measure[mΩ] Ω}

/-- Cross-covariance identity for nonnegative lags `0 ≤ k`:
`cov(X_t, Z_{t-k}) = cov(Z_t, Z_{t-k})`. -/
theorem IsCondBell.cov_natCast_condMeanBell_of_nonneg (h : IsCondBell ℱ X lam μ)
    [IsProbabilityMeasure μ] {t k : ℤ} (hk : 0 ≤ k)
    (hX_t : MemLp (fun ω ↦ (X t ω : ℝ)) 2 μ)
    (hZ_t : MemLp (condMeanBell lam t) 2 μ)
    (hZ_lag : MemLp (condMeanBell lam (t - k)) 2 μ) :
    cov[fun ω ↦ (X t ω : ℝ), condMeanBell lam (t - k); μ] =
      cov[condMeanBell lam t, condMeanBell lam (t - k); μ] := by
  have hZ_meas : StronglyMeasurable[ℱ (t - 1)] (condMeanBell lam (t - k)) :=
    (h.stronglyMeasurable_condMeanBell (t - k)).mono (ℱ.mono (by omega))
  have hpull := condExp_mul_of_stronglyMeasurable_left hZ_meas
    (hZ_lag.integrable_mul hX_t) (hX_t.integrable one_le_two)
  have hprod_eq :
      ∫ ω, ((fun ω' ↦ (X t ω' : ℝ)) * condMeanBell lam (t - k)) ω ∂μ =
        ∫ ω, (condMeanBell lam t * condMeanBell lam (t - k)) ω ∂μ := by
    have hcomm1 :
        ∫ ω, ((fun ω' ↦ (X t ω' : ℝ)) * condMeanBell lam (t - k)) ω ∂μ =
          ∫ ω, (condMeanBell lam (t - k) * fun ω' ↦ (X t ω' : ℝ)) ω ∂μ :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ mul_comm _ _)
    rw [hcomm1, ← integral_condExp (ℱ.le (t - 1)), integral_congr_ae hpull]
    refine integral_congr_ae ?_
    filter_upwards [h.condExp_natCast_eq (hX_t.integrable one_le_two)] with ω hω
    simp [Pi.mul_apply, hω, mul_comm]
  rw [covariance_eq_sub hX_t hZ_lag, covariance_eq_sub hZ_t hZ_lag,
    h.integral_natCast_eq_integral_condMeanBell (hX_t.integrable one_le_two), hprod_eq]

/-- Cross-covariance identity for negative lags `k < 0`:
`cov(X_t, Z_{t-k}) = cov(X_t, X_{t-k})`. -/
theorem IsCondBell.cov_natCast_condMeanBell_of_neg (h : IsCondBell ℱ X lam μ)
    [IsProbabilityMeasure μ] {t k : ℤ} (hk : k < 0)
    (hX_t : MemLp (fun ω ↦ (X t ω : ℝ)) 2 μ)
    (hX_lag : MemLp (fun ω ↦ (X (t - k) ω : ℝ)) 2 μ)
    (hZ_lag : MemLp (condMeanBell lam (t - k)) 2 μ) :
    cov[fun ω ↦ (X t ω : ℝ), condMeanBell lam (t - k); μ] =
      cov[fun ω ↦ (X t ω : ℝ), fun ω ↦ (X (t - k) ω : ℝ); μ] := by
  have hX_meas : StronglyMeasurable[ℱ (t - k - 1)] (fun ω ↦ (X t ω : ℝ)) :=
    ((Measurable.of_discrete.comp (h.adapted t)).stronglyMeasurable).mono (ℱ.mono (by omega))
  have hpull := condExp_mul_of_stronglyMeasurable_left hX_meas
    (hX_t.integrable_mul hX_lag) (hX_lag.integrable one_le_two)
  have hprod_eq :
      ∫ ω, ((fun ω' ↦ (X t ω' : ℝ)) * fun ω' ↦ (X (t - k) ω' : ℝ)) ω ∂μ =
        ∫ ω, ((fun ω' ↦ (X t ω' : ℝ)) * condMeanBell lam (t - k)) ω ∂μ := by
    rw [← integral_condExp (ℱ.le (t - k - 1)), integral_congr_ae hpull]
    refine integral_congr_ae ?_
    filter_upwards [h.condExp_natCast_eq (hX_lag.integrable one_le_two)] with ω hω
    simp [Pi.mul_apply, hω]
  rw [covariance_eq_sub hX_t hZ_lag, covariance_eq_sub hX_t hX_lag,
    h.integral_natCast_eq_integral_condMeanBell (hX_lag.integrable one_le_two), hprod_eq]

/-- Complete piecewise cross-covariance formula of Section 3, Theorem (3) (`main.tex`,
lines 166–169) for every lag `k : ℤ`:
`cov(X_t, Z_{t-k}) = cov(Z_t, Z_{t-k})` for `0 ≤ k` and `cov(X_t, X_{t-k})` for `k < 0`. -/
theorem IsCondBell.cov_natCast_condMeanBell (h : IsCondBell ℱ X lam μ)
    [IsProbabilityMeasure μ] (t k : ℤ)
    (hX_t : MemLp (fun ω ↦ (X t ω : ℝ)) 2 μ)
    (hX_lag : MemLp (fun ω ↦ (X (t - k) ω : ℝ)) 2 μ)
    (hZ_t : MemLp (condMeanBell lam t) 2 μ)
    (hZ_lag : MemLp (condMeanBell lam (t - k)) 2 μ) :
    cov[fun ω ↦ (X t ω : ℝ), condMeanBell lam (t - k); μ] =
      if 0 ≤ k then cov[condMeanBell lam t, condMeanBell lam (t - k); μ]
      else cov[fun ω ↦ (X t ω : ℝ), fun ω ↦ (X (t - k) ω : ℝ); μ] := by
  split_ifs with hk
  · exact h.cov_natCast_condMeanBell_of_nonneg hk hX_t hZ_t hZ_lag
  · exact h.cov_natCast_condMeanBell_of_neg (not_le.mp hk) hX_t hX_lag hZ_lag

/-! ### Part (4): Autocovariance Yule–Walker recursion -/

/-- Lag-`k` (`1 ≤ k`) cross-covariance identity `cov(Z_t, X_{t-k}) = cov(X_t, X_{t-k})`. -/
theorem IsCondBell.cov_condMeanBell_natCast_eq_autocov (h : IsCondBell ℱ X lam μ)
    [IsProbabilityMeasure μ] (t : ℤ) {k : ℕ} (hk : 1 ≤ k)
    (hX_t : MemLp (fun ω ↦ (X t ω : ℝ)) 2 μ)
    (hX_lag : MemLp (fun ω ↦ (X (t - (k : ℤ)) ω : ℝ)) 2 μ)
    (hZ_t : MemLp (condMeanBell lam t) 2 μ) :
    cov[condMeanBell lam t, fun ω ↦ (X (t - (k : ℤ)) ω : ℝ); μ] =
      cov[fun ω ↦ (X t ω : ℝ), fun ω ↦ (X (t - (k : ℤ)) ω : ℝ); μ] := by
  have hneg : (-(k : ℤ)) < 0 := by omega
  have ht_sub : (t - (k : ℤ)) - (-(k : ℤ)) = t := by omega
  have hX_back : MemLp (fun ω ↦ (X ((t - (k : ℤ)) - (-(k : ℤ))) ω : ℝ)) 2 μ := by
    simpa only [ht_sub] using hX_t
  have hZ_back : MemLp (condMeanBell lam ((t - (k : ℤ)) - (-(k : ℤ)))) 2 μ := by
    simpa only [ht_sub] using hZ_t
  rw [covariance_comm]
  have hstep := h.cov_natCast_condMeanBell_of_neg (t := t - (k : ℤ)) (k := -(k : ℤ)) hneg
    hX_lag hX_back hZ_back
  simp only [ht_sub] at hstep
  exact hstep.trans (covariance_comm _ _)

private lemma covariance_congr_left_ae {f₁ f₂ g : Ω → ℝ} (hf : f₁ =ᵐ[μ] f₂) :
    cov[f₁, g; μ] = cov[f₂, g; μ] := by
  simp only [covariance]
  have hint : ∫ ω, f₁ ω ∂μ = ∫ ω, f₂ ω ∂μ := integral_congr_ae hf
  rw [hint]
  refine integral_congr_ae ?_
  filter_upwards [hf] with ω hω
  rw [hω]

/-- Repaired Yule–Walker autocovariance recursion of Section 3, Theorem (4) (`main.tex`,
lines 174–178) for every lag `k ≥ 1` under `IsMeanLinearBellIngarch` and joint second-order
stationarity of `(X, Z)`:
`γ_X(k) = ∑_{i=1}^p α_i γ_X(|k - i|) + ∑_{j=1}^{min(k-1, q)} β_j γ_X(k - j)
         + ∑_{j = min(k-1, q) + 1}^q β_j γ_Z(j - k)`. -/
theorem IsMeanLinearBellIngarch.autocov_yuleWalker {p q : ℕ} {α₀ : ℝ≥0} {α : Fin p → ℝ≥0}
    {β : Fin q → ℝ≥0} (h : IsMeanLinearBellIngarch p q α₀ α β ℱ X lam μ)
    [IsProbabilityMeasure μ]
    (hX_stat : IsWeaklyStationary (fun s ω ↦ (X s ω : ℝ)) μ)
    (hZ_stat : IsWeaklyStationary (condMeanBell lam) μ)
    {k : ℕ} (hk : 1 ≤ k) :
    autocovariance (fun s ω ↦ (X s ω : ℝ)) μ (k : ℤ) =
      (∑ i : Fin p, (α i : ℝ) *
          autocovariance (fun s ω ↦ (X s ω : ℝ)) μ (|(k : ℤ) - ((i.1 : ℤ) + 1)|)) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.1 + 1 ≤ k - 1),
          (β j : ℝ) * autocovariance (fun s ω ↦ (X s ω : ℝ)) μ (((k - (j.1 + 1) : ℕ) : ℤ))) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ ¬ (j.1 + 1 ≤ k - 1)),
          (β j : ℝ) * autocovariance (condMeanBell lam) μ ((((j.1 + 1) - k : ℕ) : ℤ))) := by
  let Xr : ℤ → Ω → ℝ := fun s ω ↦ (X s ω : ℝ)
  let Z : ℤ → Ω → ℝ := condMeanBell lam
  have hlag_eq : autocovariance Xr μ (k : ℤ) = cov[Z 0, Xr (0 - (k : ℤ)); μ] := by
    rw [← hX_stat.cov_sub_eq_autocovariance 0 (k : ℤ)]
    exact (h.isCondBell.cov_condMeanBell_natCast_eq_autocov 0 hk
      (hX_stat.memLp 0) (hX_stat.memLp _) (hZ_stat.memLp 0)).symm
  have hrec : Z 0 =ᵐ[μ] fun ω ↦ (α₀ : ℝ) +
      ((∑ i : Fin p, (α i : ℝ) * Xr (0 - ((i.1 : ℤ) + 1)) ω) +
        (∑ j : Fin q, (β j : ℝ) * Z (0 - ((j.1 : ℤ) + 1)) ω)) := by
    filter_upwards [h.condMeanBell_ae_eq 0] with ω hω
    dsimp only [Xr, Z]
    linarith
  have hX_lag_mem : MemLp (Xr (0 - (k : ℤ))) 2 μ := hX_stat.memLp _
  have hsumX_mem : MemLp (fun ω ↦ ∑ i : Fin p, (α i : ℝ) * Xr (0 - ((i.1 : ℤ) + 1)) ω) 2 μ := by
    have hm := memLp_finsetSum' (f := fun (i : Fin p) ω ↦ (α i : ℝ) * Xr (0 - ((i.1 : ℤ) + 1)) ω)
      Finset.univ fun i _ ↦ (hX_stat.memLp _).const_mul (α i : ℝ)
    convert hm using 1
    ext ω
    simp
  have hsumZ_mem : MemLp (fun ω ↦ ∑ j : Fin q, (β j : ℝ) * Z (0 - ((j.1 : ℤ) + 1)) ω) 2 μ := by
    have hm := memLp_finsetSum' (f := fun (j : Fin q) ω ↦ (β j : ℝ) * Z (0 - ((j.1 : ℤ) + 1)) ω)
      Finset.univ fun j _ ↦ (hZ_stat.memLp _).const_mul (β j : ℝ)
    convert hm using 1
    ext ω
    simp
  have hsum_int :
      Integrable (fun ω ↦ (∑ i : Fin p, (α i : ℝ) * Xr (0 - ((i.1 : ℤ) + 1)) ω) +
        (∑ j : Fin q, (β j : ℝ) * Z (0 - ((j.1 : ℤ) + 1)) ω)) μ :=
    (hsumX_mem.add hsumZ_mem).integrable one_le_two
  have hcov_expand :
      cov[Z 0, Xr (0 - (k : ℤ)); μ] =
        (∑ i : Fin p, (α i : ℝ) * cov[Xr (0 - ((i.1 : ℤ) + 1)), Xr (0 - (k : ℤ)); μ]) +
          (∑ j : Fin q, (β j : ℝ) * cov[Z (0 - ((j.1 : ℤ) + 1)), Xr (0 - (k : ℤ)); μ]) := by
    rw [covariance_congr_left_ae hrec, covariance_const_add_left hsum_int]
    change cov[(fun ω ↦ ∑ i : Fin p, (α i : ℝ) * Xr (0 - ((i.1 : ℤ) + 1)) ω) +
      (fun ω ↦ ∑ j : Fin q, (β j : ℝ) * Z (0 - ((j.1 : ℤ) + 1)) ω), Xr (0 - (k : ℤ)); μ] = _
    rw [covariance_add_left hsumX_mem hsumZ_mem hX_lag_mem,
      covariance_fun_sum_left (fun i ↦ (hX_stat.memLp _).const_mul _) hX_lag_mem,
      covariance_fun_sum_left (fun j ↦ (hZ_stat.memLp _).const_mul _) hX_lag_mem]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [covariance_const_mul_left]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [covariance_const_mul_left]
  have htermX (i : Fin p) :
      cov[Xr (0 - ((i.1 : ℤ) + 1)), Xr (0 - (k : ℤ)); μ] =
        autocovariance Xr μ (|(k : ℤ) - ((i.1 : ℤ) + 1)|) := by
    rw [hX_stat.cov_eq_autocovariance]
    have hdiff : (0 - ((i.1 : ℤ) + 1)) - (0 - (k : ℤ)) = (k : ℤ) - ((i.1 : ℤ) + 1) := by ring
    rw [hdiff]
    rcases lt_trichotomy ((k : ℤ) - ((i.1 : ℤ) + 1)) 0 with hneg | hzero | hpos
    · rw [abs_of_neg hneg, hX_stat.autocovariance_neg]
    · rw [hzero, abs_zero]
    · rw [abs_of_pos hpos]
  have htermZ_lt (j : Fin q) (hj : j.1 + 1 ≤ k - 1) :
      cov[Z (0 - ((j.1 : ℤ) + 1)), Xr (0 - (k : ℤ)); μ] =
        autocovariance Xr μ (((k - (j.1 + 1) : ℕ) : ℤ)) := by
    have hk_sub : 1 ≤ k - (j.1 + 1) := by omega
    have hshift : (0 - (k : ℤ)) = (0 - ((j.1 : ℤ) + 1)) - (((k - (j.1 + 1) : ℕ) : ℤ)) := by
      have : ((k - (j.1 + 1) : ℕ) : ℤ) = (k : ℤ) - ((j.1 : ℤ) + 1) := by omega
      omega
    rw [hshift, h.isCondBell.cov_condMeanBell_natCast_eq_autocov _ hk_sub
      (hX_stat.memLp _) (hX_stat.memLp _) (hZ_stat.memLp _),
      hX_stat.cov_sub_eq_autocovariance]
  have htermZ_ge (j : Fin q) (hj : ¬ (j.1 + 1 ≤ k - 1)) :
      cov[Z (0 - ((j.1 : ℤ) + 1)), Xr (0 - (k : ℤ)); μ] =
        autocovariance Z μ ((((j.1 + 1) - k : ℕ) : ℤ)) := by
    have hnonneg : (0 : ℤ) ≤ (((j.1 + 1) - k : ℕ) : ℤ) := Nat.cast_nonneg _
    have hshift : (0 - ((j.1 : ℤ) + 1)) = (0 - (k : ℤ)) - ((((j.1 + 1) - k : ℕ) : ℤ)) := by
      have : (((j.1 + 1) - k : ℕ) : ℤ) = ((j.1 : ℤ) + 1) - (k : ℤ) := by omega
      omega
    rw [covariance_comm, hshift,
      h.isCondBell.cov_natCast_condMeanBell_of_nonneg hnonneg
        (hX_stat.memLp _) (hZ_stat.memLp _) (hZ_stat.memLp _),
      hZ_stat.cov_sub_eq_autocovariance]
  rw [hlag_eq, hcov_expand, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j : Fin q ↦ j.1 + 1 ≤ k - 1), ← add_assoc]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ by rw [htermX i]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [htermZ_lt j (Finset.mem_filter.mp hj).2]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [htermZ_ge j (Finset.mem_filter.mp hj).2]

/-- Right-hand side of the autocovariance formula printed in Section 3, Theorem (4) of
`arXiv:2311.11352v1` (`main.tex`, line 175), with the third sum starting at `j = 1` instead of
`j = min(k - 1, q) + 1`. -/
def printedYuleWalkerRHS {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ}
    (α : Fin p → ℝ≥0) (β : Fin q → ℝ≥0)
    (X : ℤ → Ω → ℕ) (lam : ℤ → Ω → ℝ≥0) (μ : Measure Ω) (k : ℕ) : ℝ :=
  (∑ i : Fin p, (α i : ℝ) *
      autocovariance (fun s ω ↦ (X s ω : ℝ)) μ (|(k : ℤ) - ((i.1 : ℤ) + 1)|)) +
    (∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.1 + 1 ≤ k - 1),
      (β j : ℝ) * autocovariance (fun s ω ↦ (X s ω : ℝ)) μ (((k - (j.1 + 1) : ℕ) : ℤ))) +
    (∑ j : Fin q,
      (β j : ℝ) * autocovariance (condMeanBell lam) μ ((j.1 : ℤ) + 1 - (k : ℤ)))

/-- Disproof of the unshifted lower summation limit `j = 1` in Section 3, Theorem (4) (`main.tex`,
line 175) across every second-order stationary mean-linear Bell-INGARCH$(1, 1)$ process with
`(α₀, α₁, β₁) = (1, 1/4, 1/4)` at lag `k = 2`: `cov(Z_t, X_{t-2})` is strictly less than
`printedYuleWalkerRHS` because `γ_Z(-1) = (1 / 2) Var(Z_0) ≥ 1 / 16 > 0` is double-counted. -/
theorem not_printedYuleWalker_meanLinear
    (h : IsMeanLinearBellIngarch 1 1 1 (fun _ ↦ (1 / 4 : ℝ≥0)) (fun _ ↦ (1 / 4 : ℝ≥0))
      ℱ X lam μ)
    [IsProbabilityMeasure μ]
    (hX_stat : IsWeaklyStationary (fun s ω ↦ (X s ω : ℝ)) μ)
    (hZ_stat : IsWeaklyStationary (condMeanBell lam) μ) (t : ℤ) :
    cov[condMeanBell lam t, fun ω ↦ (X (t - 2) ω : ℝ); μ] <
      printedYuleWalkerRHS (fun _ : Fin 1 ↦ (1 / 4 : ℝ≥0)) (fun _ : Fin 1 ↦ (1 / 4 : ℝ≥0))
        X lam μ 2 := by
  let Xr : ℤ → Ω → ℝ := fun s ω ↦ (X s ω : ℝ)
  let Z : ℤ → Ω → ℝ := condMeanBell lam
  have hcov_eq : cov[Z t, Xr (t - 2); μ] =
      autocovariance (fun s ω ↦ (X s ω : ℝ)) μ ((2 : ℕ) : ℤ) := by
    change cov[condMeanBell lam t, fun ω ↦ (X (t - ((2 : ℕ) : ℤ)) ω : ℝ); μ] = _
    rw [h.isCondBell.cov_condMeanBell_natCast_eq_autocov t (k := 2) (by decide)
      (hX_stat.memLp t) (hX_stat.memLp (t - ((2 : ℕ) : ℤ))) (hZ_stat.memLp t),
      hX_stat.cov_sub_eq_autocovariance t ((2 : ℕ) : ℤ)]
  have hyw := h.autocov_yuleWalker hX_stat hZ_stat (k := 2) (by decide)
  have hfilt_empty : Finset.univ.filter (fun j : Fin 1 ↦ ¬ (j.1 + 1 ≤ 2 - 1)) = ∅ := by
    ext j; fin_cases j; simp
  rw [hfilt_empty, Finset.sum_empty, add_zero] at hyw
  have hdiff : printedYuleWalkerRHS (fun _ : Fin 1 ↦ (1 / 4 : ℝ≥0))
        (fun _ : Fin 1 ↦ (1 / 4 : ℝ≥0)) X lam μ 2 - cov[Z t, Xr (t - 2); μ] =
      (1 / 4 : ℝ) * autocovariance Z μ (-1) := by
    rw [hcov_eq, printedYuleWalkerRHS, hyw]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.val_zero, CharP.cast_eq_zero,
      zero_add, Finset.sum_singleton, NNReal.coe_ofNat, NNReal.coe_div, NNReal.coe_one]
    have harg : (1 : ℤ) - ((2 : ℕ) : ℤ) = -1 := by norm_num
    rw [harg]
    dsimp only [Z]
    ring
  have hZ_rec (s : ℤ) :
      Z s =ᵐ[μ] fun ω ↦ 1 + ((1 / 4 : ℝ) * Xr (s - 1) ω + (1 / 4 : ℝ) * Z (s - 1) ω) := by
    filter_upwards [h.condMeanBell_ae_eq s] with ω hω
    dsimp only [Xr, Z]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.val_zero, CharP.cast_eq_zero,
      zero_add, Finset.sum_singleton, NNReal.coe_one, NNReal.coe_div, NNReal.coe_ofNat] at hω
    linarith
  have hX_mean : ∫ ω, Xr (-1) ω ∂μ = 2 := by
    have hm := h.integral_natCast_eq (-1)
      (fun u ↦ (hX_stat.memLp u).integrable one_le_two)
      (fun u ↦ (hX_stat.integral_eq u).trans (hX_stat.integral_eq (-1)).symm) (by norm_num)
    norm_num at hm
    exact hm
  have hZ_mean : ∫ ω, Z (-1) ω ∂μ = 2 :=
    (h.isCondBell.integral_natCast_eq_integral_condMeanBell
      ((hX_stat.memLp (-1)).integrable one_le_two)).symm.trans hX_mean
  have hcondVar_int : Integrable (condVarBell lam (-1)) μ := by
    have hdom : Integrable (fun ω ↦ Z (-1) ω + (Z (-1) ω) ^ 2) μ :=
      ((hZ_stat.memLp (-1)).integrable one_le_two).add (hZ_stat.memLp (-1)).integrable_sq
    refine hdom.mono'
      (((h.isCondBell.stronglyMeasurable_condVarBell (-1)).mono
        (ℱ.le (-1 - 1))).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (condVarBell_nonneg lam (-1) ω), condVarBell_apply]
    have hl : (lam (-1) ω : ℝ) ≤ Z (-1) ω := by
      dsimp only [Z]
      rw [condMeanBell_apply]
      exact le_mul_of_one_le_right (lam (-1) ω).coe_nonneg (Real.one_le_exp (lam (-1) ω).coe_nonneg)
    have heq : (lam (-1) ω : ℝ) * (1 + (lam (-1) ω : ℝ)) * Real.exp (lam (-1) ω : ℝ) =
        (1 + (lam (-1) ω : ℝ)) * Z (-1) ω := by dsimp [Z]; rw [condMeanBell_apply]; ring
    rw [heq]
    nlinarith [condMeanBell_nonneg lam (-1) ω]
  have hvX_ge : 2 ≤ Var[Xr (-1); μ] := by
    rw [h.isCondBell.variance_natCast_eq (hX_stat.memLp (-1))]
    have hcv_ge : 2 ≤ ∫ ω, condVarBell lam (-1) ω ∂μ := by
      rw [← hZ_mean]
      refine integral_mono ((hZ_stat.memLp (-1)).integrable one_le_two) hcondVar_int fun ω ↦ ?_
      dsimp only [Z]
      rw [condVarBell_apply, condMeanBell_apply]
      have hsq_exp : 0 ≤ (lam (-1) ω : ℝ) ^ 2 * Real.exp (lam (-1) ω : ℝ) := by positivity
      linarith
    linarith [variance_nonneg (Z (-1)) μ]
  have hcov_XZ (s : ℤ) : cov[Xr s, Z s; μ] = Var[Z s; μ] := by
    have hc := h.isCondBell.cov_natCast_condMeanBell_of_nonneg (t := s) (k := 0) le_rfl
      (hX_stat.memLp s) (hZ_stat.memLp s) (by simpa using hZ_stat.memLp s)
    simpa only [sub_zero, covariance_self (hZ_stat.memLp s).aemeasurable] using hc
  have hvZ0_ge : (1 / 8 : ℝ) ≤ Var[Z 0; μ] := by
    have hv := variance_congr (hZ_rec 0)
    simp only [zero_sub] at hv
    have hsum_m : MemLp (fun ω ↦ (1 / 4 : ℝ) * Xr (-1) ω + (1 / 4 : ℝ) * Z (-1) ω) 2 μ :=
      ((hX_stat.memLp (-1)).const_mul _).add ((hZ_stat.memLp (-1)).const_mul _)
    rw [variance_const_add hsum_m.aestronglyMeasurable 1,
      variance_fun_add ((hX_stat.memLp (-1)).const_mul _) ((hZ_stat.memLp (-1)).const_mul _),
      variance_const_mul, variance_const_mul, covariance_const_mul_left,
      covariance_const_mul_right, hcov_XZ (-1)] at hv
    have hvZ_nn : 0 ≤ Var[Z (-1); μ] := variance_nonneg _ _
    linarith
  have hautocov_Z : autocovariance Z μ (-1) = (1 / 2 : ℝ) * Var[Z 0; μ] := by
    rw [show (-1 : ℤ) = -(1 : ℤ) by rfl, hZ_stat.autocovariance_neg 1]
    have hc1 : autocovariance Z μ 1 = cov[Z 1, Z 0; μ] := by
      rw [← hZ_stat.cov_sub_eq_autocovariance 1 1, sub_self]
    rw [hc1, covariance_congr_left_ae (hZ_rec 1)]
    simp only [sub_self]
    have hsum_int : Integrable (fun ω ↦ (1 / 4 : ℝ) * Xr 0 ω + (1 / 4 : ℝ) * Z 0 ω) μ :=
      (((hX_stat.memLp 0).const_mul _).add ((hZ_stat.memLp 0).const_mul _)).integrable one_le_two
    rw [covariance_const_add_left hsum_int]
    change cov[(fun ω ↦ (1 / 4 : ℝ) * Xr 0 ω) + (fun ω ↦ (1 / 4 : ℝ) * Z 0 ω), Z 0; μ] = _
    rw [covariance_add_left ((hX_stat.memLp 0).const_mul _) ((hZ_stat.memLp 0).const_mul _)
      (hZ_stat.memLp 0), covariance_const_mul_left, covariance_const_mul_left,
      hcov_XZ 0, covariance_self (hZ_stat.memLp 0).aemeasurable]
    ring
  linarith

/-- Unconditional concrete non-vacuity witness for `not_printedYuleWalker_meanLinear` on
`meanLinearPairPathMeasure 1 (1 / 4) (1 / 4)`. -/
theorem not_printedYuleWalker_meanLinear_witness :
    let hsum : ((1 / 4 : ℝ≥0) : ℝ) + ((1 / 4 : ℝ≥0) : ℝ) ≤ 1 / 2 := by norm_num
    let νZ := meanLinearPairPathMeasure 1 (1 / 4) (1 / 4) hsum
    let lam := meanLinearPairIntensity 1 (1 / 4) (1 / 4)
    cov[condMeanBell lam 0, fun ω ↦ ((ω (0 - 2)).1 : ℝ); νZ] <
      printedYuleWalkerRHS (fun _ : Fin 1 ↦ (1 / 4 : ℝ≥0)) (fun _ : Fin 1 ↦ (1 / 4 : ℝ≥0))
        (fun t ω ↦ (ω t).1) lam νZ 2 := by
  intro hsum νZ lam
  exact not_printedYuleWalker_meanLinear
    (isMeanLinearBellIngarch_meanLinearPairProcess zero_lt_one hsum)
    (isWeaklyStationary_meanLinearPairCount 1 (1 / 4) (1 / 4) hsum)
    (isWeaklyStationary_meanLinearPairCondMean 1 (1 / 4) (1 / 4) hsum) 0

end CrossCovariance

end Papers.arxiv_2311_11352
