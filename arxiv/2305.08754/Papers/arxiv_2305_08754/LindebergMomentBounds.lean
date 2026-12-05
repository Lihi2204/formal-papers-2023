module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dang Qua Nguyen, Taejoon Kim, "On the Stability of Approximate Message Passing with Independent
Measurement Ensembles", arXiv:2305.08754 (v4), https://arxiv.org/abs/2305.08754. Original paper
copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2305_08754/README.md. -/

public import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
public import Mathlib.Analysis.Asymptotics.Defs

import PaperLib.Probability.Moments.HilbertRosenthal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Lindeberg–Feller Moment Conditions and Scaled Entry Decay

This module formalizes the sufficient $(2+2\alpha)$-moment conditions for the triangular-array
Lindeberg–Feller Central Limit Theorem, the $o(n^{-2})$ higher-moment decay of $n^{-1/2}$-scaled
random variables, and Hilbert-space-derived second-moment and real $L^p$ Rosenthal bounds from
Dang Qua Nguyen and Taejoon Kim, *"On the Stability of Approximate Message Passing with Independent
Measurement Ensembles"* (`arXiv:2305.08754v4`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_08754.setIntegral_sq_le_inv_rpow_mul_integral_rpow`,
  `Papers.arxiv_2305_08754.sum_setIntegral_sq_le_inv_rpow_mul_sum_integral_rpow`,
  `Papers.arxiv_2305_08754.sum_integral_rpow_le_card_mul_fold_max`:
  single-variable and row-sum truncation bounds $\int_{|Z| > \varepsilon} Z^2 \, d\mu \le
  \varepsilon^{-2\alpha} \int |Z|^{2+2\alpha} \, d\mu$ and row-sum versus row-maximum inequalities.
* `Papers.arxiv_2305_08754.isLindebergArray_of_max_moment_isLittleO`,
  `Papers.arxiv_2305_08754.isLindebergArray_of_fold_max_isLittleO_inv`:
  sufficient conditions establishing `ProbabilityTheory.IsLindebergArray` when
  $k_n \max_{m < k_n} \mathbb{E}[|X_{n,m}|^{2+2\alpha}] \to 0$, equivalently
  $\max_{m < k_n} \mathbb{E}[|X_{n,m}|^{2+2\alpha}] = o(k_n^{-1})$.
* `Papers.arxiv_2305_08754.tendsto_probabilityMeasure_sum_of_max_moment_isLittleO`,
  `Papers.arxiv_2305_08754.tendstoInDistribution_sum_of_max_moment_isLittleO`,
  `Papers.arxiv_2305_08754.tendsto_probabilityMeasure_sum_of_fold_max_isLittleO_inv`,
  `Papers.arxiv_2305_08754.tendstoInDistribution_sum_of_fold_max_isLittleO_inv`:
  Gaussian weak-convergence and convergence-in-distribution corollaries for centered row-wise
  independent triangular arrays under the row-maximum $(2+2\alpha)$-moment condition.
* `Papers.arxiv_2305_08754.integrable_rpow_abs_inv_sqrt_mul_iff`,
  `Papers.arxiv_2305_08754.integral_rpow_abs_inv_sqrt_mul_eq`,
  `Papers.arxiv_2305_08754.tendsto_sq_mul_integral_rpow_abs_scaled_entry_zero`,
  `Papers.arxiv_2305_08754.isLittleO_integral_rpow_abs_scaled_entry`,
  `Papers.arxiv_2305_08754.isLittleO_integral_rpow_abs_of_hasLaw_scaled`:
  scaling identity $\mathbb{E}[|n^{-1/2} B|^{2+2\alpha}] =
  \mathbb{E}[|B|^{2+2\alpha}] \, n^{-(1+\alpha)}$ and $o(n^{-2})$ decay for $\alpha > 1$.
* `Papers.arxiv_2305_08754.rosenthalMaxConst`,
  `Papers.arxiv_2305_08754.rosenthalMaxConst_nonneg`,
  `Papers.arxiv_2305_08754.integral_sq_sum_eq`,
  `Papers.arxiv_2305_08754.integral_rpow_sum_rosenthal`:
  second-moment additivity $\mathbb{E}[(\sum_i X_i)^2] = \sum_i \mathbb{E}[X_i^2]$ and explicit
  real $L^p$ Rosenthal inequality (`2 ≤ p`) for finite sums of independent centered random
  variables.

## Source correspondence

* Section II.B, Lemma 1 (`Prem.tex` lines 45–48) ↔
  `tendsto_probabilityMeasure_sum_of_isLindebergArray`,
  `tendstoInDistribution_sum_of_isLindebergArray`, and canonical
  `ProbabilityTheory.IsLindebergArray`
  (`PaperLib.Probability.CentralLimitTheorem.LindebergFeller`).
* Section II.B, Proposition 1 (`Prem.tex` lines 52–57) and Appendix B
  (`Appendix.tex` lines 7–8) ↔
  `setIntegral_sq_le_inv_rpow_mul_integral_rpow`,
  `sum_setIntegral_sq_le_inv_rpow_mul_sum_integral_rpow`,
  `sum_integral_rpow_le_card_mul_fold_max`, `isLindebergArray_of_max_moment_isLittleO`,
  `isLindebergArray_of_fold_max_isLittleO_inv`.
* Section II.B, Proposition 2 (`Prem.tex` lines 61–68) ↔
  `tendsto_probabilityMeasure_sum_of_max_moment_isLittleO`,
  `tendstoInDistribution_sum_of_max_moment_isLittleO`,
  `tendsto_probabilityMeasure_sum_of_fold_max_isLittleO_inv`,
  `tendstoInDistribution_sum_of_fold_max_isLittleO_inv`.
* Section III.B, Proposition 4 (`MainResult.tex` lines 69–77) and Appendix D
  (`Appendix.tex` lines 16–17) ↔
  `integrable_rpow_abs_inv_sqrt_mul_iff`, `integral_rpow_abs_inv_sqrt_mul_eq`,
  `tendsto_sq_mul_integral_rpow_abs_scaled_entry_zero`,
  `isLittleO_integral_rpow_abs_scaled_entry`, `isLittleO_integral_rpow_abs_of_hasLaw_scaled`.

## Formalization notes

* Section III.B, Proposition 4 (`MainResult.tex` lines 69–74) states
  $\mathbb{E}[A(n)^{2+2\alpha}] = o(n^{-2})$ for $\alpha > 1$ from $A(n) \sim n^{-1/2}\mu$,
  $\langle\mu\rangle = 0$, and $\langle\mu\rangle_2 = 1$, leaving tacit the finiteness of
  $\int |x|^{2+2\alpha}\,d\mu(x)$ used in Appendix D (`Appendix.tex` line 17). See
  `exists_probMeasure_mean_zero_var_one_not_integrable_rpow` in `MeasurementMatrix.lean` and
  `Papers/arxiv_2305_08754/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2305_08754

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Asymptotics ENNReal NNReal Topology

/-! ### Lindeberg–Feller Central Limit Theorem and Moment Truncation Bounds -/

/-- Diagonal ($k_n = n$) Lindeberg–Feller central limit theorem in `ProbabilityMeasure ℝ`: for a
row-wise independent zero-mean triangular array `{X n m | m < n}` satisfying
`IsLindebergArray X id P` and $\sum_{m < n} \int X_{n,m}^2 \, dP_n \to \sigma_x^2$ (`0 < σ_x_sq`),
the pushforward laws of $\sum_{m < n} X_{n,m}$ converge weakly to
`gaussianReal 0 (Real.toNNReal σ_x_sq)`. -/
theorem tendsto_probabilityMeasure_sum_of_isLindebergArray
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {X : (n : ℕ) → ℕ → Ω n → ℝ} {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {σ_x_sq : ℝ} (hσ : 0 < σ_x_sq)
    (hlind : IsLindebergArray X id P)
    (hindep : ∀ n, iIndepFun ((Finset.range n).restrict (X n)) (P n))
    (hmean : ∀ n, ∀ m < n, ∫ ω, X n m ω ∂P n = 0)
    (hvar : Tendsto (fun n ↦ ∑ m ∈ Finset.range n, ∫ ω, (X n m ω) ^ 2 ∂P n) atTop (𝓝 σ_x_sq)) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun n ↦ ⟨(P n).map (fun ω ↦ ∑ m ∈ Finset.range n, X n m ω), inferInstance⟩)
      atTop (𝓝 ⟨gaussianReal 0 (Real.toNNReal σ_x_sq), inferInstance⟩) :=
  hlind.tendsto_probabilityMeasure_map_sum hindep hmean
    ((Real.coe_toNNReal σ_x_sq hσ.le).symm ▸ hvar)

/-- Diagonal ($k_n = n$) Lindeberg–Feller central limit theorem via `TendstoInDistribution`: for a
row-wise independent zero-mean triangular array `{X n m | m < n}` satisfying
`IsLindebergArray X id P` and $\sum_{m < n} \int X_{n,m}^2 \, dP_n \to \sigma_x^2$ (`0 < σ_x_sq`),
$\sum_{m < n} X_{n,m}$ converges in distribution to any `Z` with
`HasLaw Z (gaussianReal 0 (Real.toNNReal σ_x_sq)) P'`. -/
theorem tendstoInDistribution_sum_of_isLindebergArray
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {X : (n : ℕ) → ℕ → Ω n → ℝ} {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ} {σ_x_sq : ℝ} (hσ : 0 < σ_x_sq)
    (hlind : IsLindebergArray X id P)
    (hindep : ∀ n, iIndepFun ((Finset.range n).restrict (X n)) (P n))
    (hmean : ∀ n, ∀ m < n, ∫ ω, X n m ω ∂P n = 0)
    (hvar : Tendsto (fun n ↦ ∑ m ∈ Finset.range n, ∫ ω, (X n m ω) ^ 2 ∂P n) atTop (𝓝 σ_x_sq))
    (hZ : HasLaw Z (gaussianReal 0 (Real.toNNReal σ_x_sq)) P') :
    TendstoInDistribution (fun n ω ↦ ∑ m ∈ Finset.range n, X n m ω) atTop Z P P' :=
  hlind.tendstoInDistribution_sum hindep hmean
    ((Real.coe_toNNReal σ_x_sq hσ.le).symm ▸ hvar) hZ

private lemma le_fold_max_zero {ι : Type*} {s : Finset ι} {f : ι → ℝ} {j : ι} (hj : j ∈ s) :
    f j ≤ s.fold max (0 : ℝ) f := by
  classical
  induction s using Finset.induction with
  | empty => simp at hj
  | insert _ _ _ ih =>
    rw [Finset.fold_insert_idem]
    exact (Finset.mem_insert.mp hj).elim (fun h ↦ h ▸ le_max_left _ _)
      fun hjt ↦ (ih hjt).trans (le_max_right _ _)

/-- For `0 < α` and `0 < ε`, if `Z` belongs to `ℒ²(μ)` and `|Z| ^ (2 + 2 * α)` is integrable, then
the truncated second moment $\int_{|Z| > \varepsilon} Z^2 \, d\mu$ is bounded above by
$\varepsilon^{-2\alpha} \int |Z|^{2+2\alpha} \, d\mu$. -/
theorem setIntegral_sq_le_inv_rpow_mul_integral_rpow {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ : Measure Ω₀} {Z : Ω₀ → ℝ} {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (hmem : MemLp Z 2 μ) (hint : Integrable (fun ω ↦ |Z ω| ^ (2 + 2 * α)) μ) :
    ∫ ω in {ω | ε < |Z ω|}, (Z ω) ^ 2 ∂μ ≤
      (ε ^ (2 * α))⁻¹ * ∫ ω, |Z ω| ^ (2 + 2 * α) ∂μ := by
  have hδ : 0 < 2 * α := by positivity
  have hε_pos : 0 < ε ^ (2 * α) := Real.rpow_pos_of_pos hε (2 * α)
  have hs : NullMeasurableSet {ω | ε < |Z ω|} μ :=
    (continuous_abs.measurable.comp_aemeasurable hmem.aemeasurable).nullMeasurable measurableSet_Ioi
  refine (integral_mono_ae hmem.integrable_sq.integrableOn
    (hint.const_mul (ε ^ (2 * α))⁻¹).integrableOn ?_).trans ?_
  · filter_upwards [ae_restrict_mem₀ hs] with ω (hω : ε < |Z ω|)
    refine (le_inv_mul_iff₀ hε_pos).mpr ?_
    calc
      ε ^ (2 * α) * (Z ω) ^ 2 ≤ |Z ω| ^ (2 * α) * (Z ω) ^ 2 :=
        mul_le_mul_of_nonneg_right (Real.rpow_lt_rpow hε.le hω hδ).le (sq_nonneg _)
      _ = |Z ω| ^ (2 : ℝ) * |Z ω| ^ (2 * α) := by rw [← sq_abs, Real.rpow_two, mul_comm]
      _ = |Z ω| ^ (2 + 2 * α) := (Real.rpow_add (hε.trans hω) 2 (2 * α)).symm
  · rw [← integral_const_mul]
    exact setIntegral_le_integral (hint.const_mul (ε ^ (2 * α))⁻¹)
      (.of_forall fun _ ↦ mul_nonneg (inv_nonneg.mpr hε_pos.le)
        (Real.rpow_nonneg (abs_nonneg _) _))

/-- For `0 < α` and `0 < ε`, the truncated second-moment row sum
$\sum_{m < k_n} \int_{|X_{n,m}| > \varepsilon} X_{n,m}^2 \, dP_n$ is bounded above by
$\varepsilon^{-2\alpha} \sum_{m < k_n} \int |X_{n,m}|^{2+2\alpha} \, dP_n$. -/
theorem sum_setIntegral_sq_le_inv_rpow_mul_sum_integral_rpow
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {X : (n : ℕ) → ℕ → Ω n → ℝ} {k : ℕ → ℕ} {P : (n : ℕ) → Measure (Ω n)}
    {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) (n : ℕ)
    (hmem : ∀ m < k n, MemLp (X n m) 2 (P n))
    (hint : ∀ m < k n, Integrable (fun ω ↦ |X n m ω| ^ (2 + 2 * α)) (P n)) :
    ∑ m ∈ Finset.range (k n), ∫ ω in {ω | ε < |X n m ω|}, (X n m ω) ^ 2 ∂P n ≤
      (ε ^ (2 * α))⁻¹ *
        ∑ m ∈ Finset.range (k n), ∫ ω, |X n m ω| ^ (2 + 2 * α) ∂P n := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun m hm ↦
    setIntegral_sq_le_inv_rpow_mul_integral_rpow hα hε
      (hmem m (Finset.mem_range.mp hm)) (hint m (Finset.mem_range.mp hm))

/-- The row sum $\sum_{m < k_n} \int |X_{n,m}|^{2+2\alpha} \, dP_n$ is bounded above by $k_n$ times
the nonnegative row maximum `(Finset.range (k n)).fold max 0 (fun m ↦ ∫ ω, |X n m ω|^(2+2*α) ∂P n)`.
-/
theorem sum_integral_rpow_le_card_mul_fold_max
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (X : (n : ℕ) → ℕ → Ω n → ℝ) (k : ℕ → ℕ) (P : (n : ℕ) → Measure (Ω n))
    (α : ℝ) (n : ℕ) :
    ∑ m ∈ Finset.range (k n), ∫ ω, |X n m ω| ^ (2 + 2 * α) ∂P n ≤
      (k n : ℝ) *
        (Finset.range (k n)).fold max (0 : ℝ)
          (fun m ↦ ∫ ω, |X n m ω| ^ (2 + 2 * α) ∂P n) :=
  (Finset.sum_le_sum fun _ hm ↦
    le_fold_max_zero (f := fun m ↦ ∫ ω, |X n m ω| ^ (2 + 2 * α) ∂P n) hm).trans_eq
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])

/-- If `0 < α`, every active entry `m < k n` on finite measure spaces `(Ω n, P n)` is a.e. strongly
measurable with `|X n m| ^ (2 + 2 * α)` integrable, and
$k_n \max_{m < k_n} \int |X_{n,m}|^{2+2\alpha} \, dP_n \to 0$ as $n \to \infty$, then `X` satisfies
the Lindeberg condition `IsLindebergArray X k P`. -/
theorem isLindebergArray_of_max_moment_isLittleO
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {X : (n : ℕ) → ℕ → Ω n → ℝ} {k : ℕ → ℕ} {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsFiniteMeasure (P n)] {α : ℝ} (hα : 0 < α)
    (hmeas : ∀ n, ∀ m < k n, AEStronglyMeasurable (X n m) (P n))
    (hint : ∀ n, ∀ m < k n, Integrable (fun ω ↦ |X n m ω| ^ (2 + 2 * α)) (P n))
    (hmax : Tendsto
      (fun n ↦ (k n : ℝ) *
        (Finset.range (k n)).fold max (0 : ℝ)
          (fun m ↦ ∫ ω, |X n m ω| ^ (2 + 2 * α) ∂P n))
      atTop (𝓝 0)) :
    IsLindebergArray X k P :=
  isLindebergArray_of_lyapunov (δ := 2 * α) (by positivity) hmeas hint <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmax
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (fun n ↦ sum_integral_rpow_le_card_mul_fold_max X k P α n)

private lemma tendsto_card_mul_of_isLittleO_inv {f : ℕ → ℝ} {k : ℕ → ℕ}
    (hf : f =o[atTop] fun n ↦ (k n : ℝ)⁻¹) :
    Tendsto (fun n ↦ (k n : ℝ) * f n) atTop (𝓝 0) :=
  hf.tendsto_div_nhds_zero.congr fun n ↦ by
    by_cases hk : k n = 0 <;> simp [hk, div_inv_eq_mul, mul_comm]

/-- Little-`o` formulation of the row-maximum moment criterion: if `0 < α`, every active entry
`m < k n` on finite measure spaces `(Ω n, P n)` is a.e. strongly measurable with
`|X n m| ^ (2 + 2 * α)` integrable, and the row-maximum $(2+2\alpha)$-moment is
`=o[atTop] (fun n ↦ (k n : ℝ)⁻¹)`, then `IsLindebergArray X k P` holds. -/
theorem isLindebergArray_of_fold_max_isLittleO_inv
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {X : (n : ℕ) → ℕ → Ω n → ℝ} {k : ℕ → ℕ} {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsFiniteMeasure (P n)] {α : ℝ} (hα : 0 < α)
    (hmeas : ∀ n, ∀ m < k n, AEStronglyMeasurable (X n m) (P n))
    (hint : ∀ n, ∀ m < k n, Integrable (fun ω ↦ |X n m ω| ^ (2 + 2 * α)) (P n))
    (hmax : (fun n ↦ (Finset.range (k n)).fold max (0 : ℝ)
        (fun m ↦ ∫ ω, |X n m ω| ^ (2 + 2 * α) ∂P n)) =o[atTop]
      (fun n ↦ (k n : ℝ)⁻¹)) :
    IsLindebergArray X k P :=
  isLindebergArray_of_max_moment_isLittleO hα hmeas hint (tendsto_card_mul_of_isLittleO_inv hmax)

/-- Under row-wise mutual independence, zero means, row second-moment convergence to `v : ℝ≥0`, and
$k_n \max_{m < k_n} \int |X_{n,m}|^{2+2\alpha} \, dP_n \to 0$ (`0 < α`), the pushforward laws of the
row sums converge weakly in `ProbabilityMeasure ℝ` to `gaussianReal 0 v`. -/
theorem tendsto_probabilityMeasure_sum_of_max_moment_isLittleO
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {X : (n : ℕ) → ℕ → Ω n → ℝ} {k : ℕ → ℕ} {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {v : ℝ≥0} {α : ℝ} (hα : 0 < α)
    (hmeas : ∀ n, ∀ m < k n, AEStronglyMeasurable (X n m) (P n))
    (hint : ∀ n, ∀ m < k n, Integrable (fun ω ↦ |X n m ω| ^ (2 + 2 * α)) (P n))
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) (P n))
    (hmean : ∀ n, ∀ m < k n, ∫ ω, X n m ω ∂P n = 0)
    (hvar : Tendsto (fun n ↦ ∑ m ∈ Finset.range (k n), ∫ ω, (X n m ω) ^ 2 ∂P n)
      atTop (𝓝 (v : ℝ)))
    (hmax : Tendsto
      (fun n ↦ (k n : ℝ) *
        (Finset.range (k n)).fold max (0 : ℝ)
          (fun m ↦ ∫ ω, |X n m ω| ^ (2 + 2 * α) ∂P n))
      atTop (𝓝 0)) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun n ↦ ⟨(P n).map (fun ω ↦ ∑ m ∈ Finset.range (k n), X n m ω), inferInstance⟩)
      atTop (𝓝 ⟨gaussianReal 0 v, inferInstance⟩) :=
  (isLindebergArray_of_max_moment_isLittleO hα hmeas hint hmax).tendsto_probabilityMeasure_map_sum
    hindep hmean hvar

/-- Under row-wise mutual independence, zero means, row second-moment convergence to `v : ℝ≥0`, and
$k_n \max_{m < k_n} \int |X_{n,m}|^{2+2\alpha} \, dP_n \to 0$ (`0 < α`), the row sums converge in
distribution to any random variable `Z` having law `gaussianReal 0 v`. -/
theorem tendstoInDistribution_sum_of_max_moment_isLittleO
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {X : (n : ℕ) → ℕ → Ω n → ℝ} {k : ℕ → ℕ} {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ} {v : ℝ≥0}
    {α : ℝ} (hα : 0 < α)
    (hmeas : ∀ n, ∀ m < k n, AEStronglyMeasurable (X n m) (P n))
    (hint : ∀ n, ∀ m < k n, Integrable (fun ω ↦ |X n m ω| ^ (2 + 2 * α)) (P n))
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) (P n))
    (hmean : ∀ n, ∀ m < k n, ∫ ω, X n m ω ∂P n = 0)
    (hvar : Tendsto (fun n ↦ ∑ m ∈ Finset.range (k n), ∫ ω, (X n m ω) ^ 2 ∂P n)
      atTop (𝓝 (v : ℝ)))
    (hmax : Tendsto
      (fun n ↦ (k n : ℝ) *
        (Finset.range (k n)).fold max (0 : ℝ)
          (fun m ↦ ∫ ω, |X n m ω| ^ (2 + 2 * α) ∂P n))
      atTop (𝓝 0))
    (hZ : HasLaw Z (gaussianReal 0 v) P') :
    TendstoInDistribution (fun n ω ↦ ∑ m ∈ Finset.range (k n), X n m ω) atTop Z P P' :=
  (isLindebergArray_of_max_moment_isLittleO hα hmeas hint hmax).tendstoInDistribution_sum
    hindep hmean hvar hZ

/-- Under row-wise mutual independence, zero means, row second-moment convergence to `v : ℝ≥0`, and
$\max_{m < k_n} \int |X_{n,m}|^{2+2\alpha} \, dP_n = o(k_n^{-1})$ (`0 < α`), the pushforward laws of
the row sums converge weakly in `ProbabilityMeasure ℝ` to `gaussianReal 0 v`. -/
theorem tendsto_probabilityMeasure_sum_of_fold_max_isLittleO_inv
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {X : (n : ℕ) → ℕ → Ω n → ℝ} {k : ℕ → ℕ} {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {v : ℝ≥0} {α : ℝ} (hα : 0 < α)
    (hmeas : ∀ n, ∀ m < k n, AEStronglyMeasurable (X n m) (P n))
    (hint : ∀ n, ∀ m < k n, Integrable (fun ω ↦ |X n m ω| ^ (2 + 2 * α)) (P n))
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) (P n))
    (hmean : ∀ n, ∀ m < k n, ∫ ω, X n m ω ∂P n = 0)
    (hvar : Tendsto (fun n ↦ ∑ m ∈ Finset.range (k n), ∫ ω, (X n m ω) ^ 2 ∂P n)
      atTop (𝓝 (v : ℝ)))
    (hmax : (fun n ↦ (Finset.range (k n)).fold max (0 : ℝ)
        (fun m ↦ ∫ ω, |X n m ω| ^ (2 + 2 * α) ∂P n)) =o[atTop]
      (fun n ↦ (k n : ℝ)⁻¹)) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun n ↦ ⟨(P n).map (fun ω ↦ ∑ m ∈ Finset.range (k n), X n m ω), inferInstance⟩)
      atTop (𝓝 ⟨gaussianReal 0 v, inferInstance⟩) :=
  (isLindebergArray_of_fold_max_isLittleO_inv hα hmeas hint hmax).tendsto_probabilityMeasure_map_sum
    hindep hmean hvar

/-- Under row-wise mutual independence, zero means, row second-moment convergence to `v : ℝ≥0`, and
$\max_{m < k_n} \int |X_{n,m}|^{2+2\alpha} \, dP_n = o(k_n^{-1})$ (`0 < α`), the row sums converge
in distribution to any random variable `Z` having law `gaussianReal 0 v`. -/
theorem tendstoInDistribution_sum_of_fold_max_isLittleO_inv
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {X : (n : ℕ) → ℕ → Ω n → ℝ} {k : ℕ → ℕ} {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ} {v : ℝ≥0}
    {α : ℝ} (hα : 0 < α)
    (hmeas : ∀ n, ∀ m < k n, AEStronglyMeasurable (X n m) (P n))
    (hint : ∀ n, ∀ m < k n, Integrable (fun ω ↦ |X n m ω| ^ (2 + 2 * α)) (P n))
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) (P n))
    (hmean : ∀ n, ∀ m < k n, ∫ ω, X n m ω ∂P n = 0)
    (hvar : Tendsto (fun n ↦ ∑ m ∈ Finset.range (k n), ∫ ω, (X n m ω) ^ 2 ∂P n)
      atTop (𝓝 (v : ℝ)))
    (hmax : (fun n ↦ (Finset.range (k n)).fold max (0 : ℝ)
        (fun m ↦ ∫ ω, |X n m ω| ^ (2 + 2 * α) ∂P n)) =o[atTop]
      (fun n ↦ (k n : ℝ)⁻¹))
    (hZ : HasLaw Z (gaussianReal 0 v) P') :
    TendstoInDistribution (fun n ω ↦ ∑ m ∈ Finset.range (k n), X n m ω) atTop Z P P' :=
  (isLindebergArray_of_fold_max_isLittleO_inv hα hmeas hint hmax).tendstoInDistribution_sum
    hindep hmean hvar hZ

/-! ### Higher-Moment Scaling and $o(n^{-2})$ Decay for $n^{-1/2}$-Scaled Entries -/

/-- For `1 ≤ n`, `ω ↦ |(Real.sqrt n)⁻¹ * B ω| ^ (2 + 2 * α)` is integrable under `P` if and only if
`ω ↦ |B ω| ^ (2 + 2 * α)` is integrable under `P`. -/
theorem integrable_rpow_abs_inv_sqrt_mul_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 1 ≤ n) (B : Ω → ℝ) (α : ℝ) :
    Integrable (fun ω ↦ |(Real.sqrt n)⁻¹ * B ω| ^ (2 + 2 * α)) P ↔
      Integrable (fun ω ↦ |B ω| ^ (2 + 2 * α)) P := by
  have hs_pos : 0 < (Real.sqrt n)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
  have hc_ne : ((Real.sqrt n)⁻¹) ^ (2 + 2 * α) ≠ 0 := (Real.rpow_pos_of_pos hs_pos _).ne'
  have hrew : (fun ω ↦ |(Real.sqrt n)⁻¹ * B ω| ^ (2 + 2 * α)) =
      fun ω ↦ ((Real.sqrt n)⁻¹) ^ (2 + 2 * α) * |B ω| ^ (2 + 2 * α) := by
    ext ω; rw [abs_mul, abs_of_pos hs_pos, Real.mul_rpow hs_pos.le (abs_nonneg _)]
  rw [hrew, integrable_const_mul_iff hc_ne.isUnit]

/-- For `1 ≤ n`, scaling `B : Ω → ℝ` by `(Real.sqrt n)⁻¹` scales its $(2+2\alpha)$-th absolute
moment by `n ^ (-(1 + α))`:
$\int |n^{-1/2} B|^{2+2\alpha} \, dP = (\int |B|^{2+2\alpha} \, dP) \, n^{-(1+\alpha)}$. -/
theorem integral_rpow_abs_inv_sqrt_mul_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {n : ℕ} (hn : 1 ≤ n) (B : Ω → ℝ) (α : ℝ) :
    ∫ ω, |(Real.sqrt n)⁻¹ * B ω| ^ (2 + 2 * α) ∂P =
      (∫ ω, |B ω| ^ (2 + 2 * α) ∂P) * (n : ℝ) ^ (-(1 + α)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs_pos : 0 < (Real.sqrt n)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hn_pos)
  have hscale : ((Real.sqrt n)⁻¹) ^ (2 + 2 * α) = (n : ℝ) ^ (-(1 + α)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le, ← Real.rpow_mul hn_pos.le]
    congr 1; ring
  have hrew : (fun ω ↦ |(Real.sqrt n)⁻¹ * B ω| ^ (2 + 2 * α)) =
      fun ω ↦ (n : ℝ) ^ (-(1 + α)) * |B ω| ^ (2 + 2 * α) := by
    ext ω; rw [abs_mul, abs_of_pos hs_pos, Real.mul_rpow hs_pos.le (abs_nonneg _), hscale]
  rw [hrew, integral_const_mul, mul_comm]

/-- If `1 < α` and $\int |B_n|^{2+2\alpha} \, dP_n \le M$ for all `n`, then
$n^2 \int |n^{-1/2} B_n|^{2+2\alpha} \, dP_n \to 0$ as $n \to \infty$. -/
theorem tendsto_sq_mul_integral_rpow_abs_scaled_entry_zero
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} {B : (n : ℕ) → Ω n → ℝ}
    {α M : ℝ} (hα : 1 < α)
    (hB : ∀ n, ∫ ω, |B n ω| ^ (2 + 2 * α) ∂P n ≤ M) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) ^ (2 : ℝ) * ∫ ω, |(Real.sqrt n)⁻¹ * B n ω| ^ (2 + 2 * α) ∂P n)
      atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ ↦ max M 0 * (n : ℝ) ^ (1 - α)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(α - 1))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < α - 1)).comp tendsto_natCast_atTop_atTop
    simpa [show -(α - 1) = 1 - α by ring] using hneg.const_mul (max M 0)
  refine squeeze_zero'
    (Eventually.of_forall fun n ↦
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
    ?_ ht
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [integral_rpow_abs_inv_sqrt_mul_eq (P n) hn (B n) α]
  calc
    (n : ℝ) ^ (2 : ℝ) * ((∫ ω, |B n ω| ^ (2 + 2 * α) ∂P n) * (n : ℝ) ^ (-(1 + α))) =
        (∫ ω, |B n ω| ^ (2 + 2 * α) ∂P n) * ((n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-(1 + α))) := by
      ring
    _ = (∫ ω, |B n ω| ^ (2 + 2 * α) ∂P n) * (n : ℝ) ^ (1 - α) := by
      rw [← Real.rpow_add hn_pos, show (2 : ℝ) + -(1 + α) = 1 - α by ring]
    _ ≤ max M 0 * (n : ℝ) ^ (1 - α) :=
      mul_le_mul_of_nonneg_right ((hB n).trans (le_max_left M 0)) (Real.rpow_nonneg hn_pos.le _)

/-- If `1 < α` and $\int |B_n|^{2+2\alpha} \, dP_n \le M$ for all `n`, then
$\int |n^{-1/2} B_n|^{2+2\alpha} \, dP_n = o(n^{-2})$ as $n \to \infty$. -/
theorem isLittleO_integral_rpow_abs_scaled_entry
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} {B : (n : ℕ) → Ω n → ℝ}
    {α M : ℝ} (hα : 1 < α)
    (hB : ∀ n, ∫ ω, |B n ω| ^ (2 + 2 * α) ∂P n ≤ M) :
    (fun n : ℕ ↦ ∫ ω, |(Real.sqrt n)⁻¹ * B n ω| ^ (2 + 2 * α) ∂P n) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ)) := by
  rw [Asymptotics.isLittleO_iff_tendsto'
    ((eventually_ge_atTop 1).mono fun n hn h0 ↦
      ((Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) (-2 : ℝ)).ne' h0).elim)]
  refine (tendsto_sq_mul_integral_rpow_abs_scaled_entry_zero hα hB).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [div_eq_inv_mul, Real.rpow_neg (Nat.cast_nonneg n), inv_inv]

/-- If `1 < α`, `μ : Measure ℝ` has integrable $(2+2\alpha)$-th absolute moment, and for each
`1 ≤ n` the random variable `A n : Ω n → ℝ` has law `μ.map (fun x ↦ (Real.sqrt n)⁻¹ * x)` under
`P n`, then `|A n| ^ (2 + 2 * α)` is integrable for every `1 ≤ n` and
$\int |A(n)|^{2+2\alpha} \, dP_n = o(n^{-2})$ as $n \to \infty$. -/
theorem isLittleO_integral_rpow_abs_of_hasLaw_scaled
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} {A : (n : ℕ) → Ω n → ℝ}
    {μ : Measure ℝ} {α : ℝ} (hα : 1 < α)
    (hμ : Integrable (fun x : ℝ ↦ |x| ^ (2 + 2 * α)) μ)
    (hA : ∀ n, 1 ≤ n → HasLaw (A n) (μ.map (fun x ↦ (Real.sqrt n)⁻¹ * x)) (P n)) :
    (∀ n, 1 ≤ n → Integrable (fun ω ↦ |A n ω| ^ (2 + 2 * α)) (P n)) ∧
      ((fun n : ℕ ↦ ∫ ω, |A n ω| ^ (2 + 2 * α) ∂P n) =o[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ))) := by
  have hmeas_pow : Measurable (fun x : ℝ ↦ |x| ^ (2 + 2 * α)) :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr (by positivity)).measurable
  refine ⟨fun n hn ↦ ?_, ?_⟩
  · have hmap : Integrable (fun x : ℝ ↦ |x| ^ (2 + 2 * α))
        (μ.map (fun x ↦ (Real.sqrt n)⁻¹ * x)) :=
      (integrable_map_measure hmeas_pow.aestronglyMeasurable (by fun_prop)).mpr
        ((integrable_rpow_abs_inv_sqrt_mul_iff hn id α).mpr hμ)
    rw [← (hA n hn).map_eq] at hmap
    exact (integrable_map_measure hmeas_pow.aestronglyMeasurable (hA n hn).aemeasurable).mp hmap
  · have hscale := isLittleO_integral_rpow_abs_scaled_entry
      (Ω := fun _ ↦ ℝ) (P := fun _ ↦ μ) (B := fun _ x ↦ x) hα (fun _ ↦ le_rfl)
    refine hscale.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h1 : ∫ ω, |A n ω| ^ (2 + 2 * α) ∂P n =
        ∫ x, |x| ^ (2 + 2 * α) ∂((P n).map (A n)) :=
      (integral_map (hA n hn).aemeasurable hmeas_pow.aestronglyMeasurable).symm
    rw [h1, (hA n hn).map_eq, integral_map (by fun_prop) hmeas_pow.aestronglyMeasurable]

/-! ### Hilbert-Space Moment-Sum Identities and Real $L^p$ Rosenthal Inequality -/

/-- Explicit constant in the real $L^p$ Rosenthal inequality (`max` form, `2 ≤ p`). -/
noncomputable def rosenthalMaxConst (p : ℝ) : ℝ :=
  (p * (p - 1) * (2 : ℝ) ^ (p - 2)) ^ (p / 2) + p * (p - 1) * (2 : ℝ) ^ (p - 2)

/-- Definitional unfolding of `rosenthalMaxConst`. -/
@[simp]
theorem rosenthalMaxConst_def (p : ℝ) :
    rosenthalMaxConst p =
      (p * (p - 1) * (2 : ℝ) ^ (p - 2)) ^ (p / 2) + p * (p - 1) * (2 : ℝ) ^ (p - 2) :=
  rfl

/-- Nonnegativity of `rosenthalMaxConst p` for `2 ≤ p`. -/
theorem rosenthalMaxConst_nonneg {p : ℝ} (hp : 2 ≤ p) : 0 ≤ rosenthalMaxConst p := by
  have hc : 0 ≤ p * (p - 1) * (2 : ℝ) ^ (p - 2) := by
    have h1 : 0 ≤ p := by linarith
    have h2 : 0 ≤ p - 1 := by linarith
    positivity
  exact add_nonneg (Real.rpow_nonneg hc _) hc

/-- Second-moment additivity for a finite sum of independent centered square-integrable real random
variables on a probability space. -/
theorem integral_sq_sum_eq {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hind : iIndepFun X P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) (hL2 : ∀ i, MemLp (X i) 2 P) :
    ∫ ω, (∑ i : ι, X i ω) ^ 2 ∂P = ∑ i : ι, ∫ ω, (X i ω) ^ 2 ∂P := by
  simpa [Real.norm_eq_abs, sq_abs] using
    hind.integral_norm_sum_sq_eq_hilbert (H := ℝ) (s := Finset.univ)
      (fun i _ ↦ hmean i) (fun i _ ↦ hL2 i)

/-- Explicit real $L^p$ Rosenthal moment inequality (`max` form, `2 ≤ p`) for finite sums of
independent centered random variables on a probability space. -/
theorem integral_rpow_sum_rosenthal {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {p : ℝ} (hp : 2 ≤ p)
    (hind : iIndepFun X P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hLp : ∀ i, MemLp (X i) (ENNReal.ofReal p) P) :
    ∫ ω, |∑ i : ι, X i ω| ^ p ∂P ≤
      rosenthalMaxConst p *
        max ((∑ i : ι, ∫ ω, (X i ω) ^ 2 ∂P) ^ (p / 2)) (∑ i : ι, ∫ ω, |X i ω| ^ p ∂P) := by
  have hros := integral_norm_pow_sum_le_hilbert_rosenthal (H := ℝ) (s := Finset.univ)
    hp hind (fun i _ ↦ hmean i) (fun i _ ↦ hLp i)
  simp only [Real.norm_eq_abs, sq_abs] at hros
  set A : ℝ := (∑ i : ι, ∫ ω, (X i ω) ^ 2 ∂P) ^ (p / 2)
  set B : ℝ := ∑ i : ι, ∫ ω, |X i ω| ^ p ∂P
  set c : ℝ := p * (p - 1) * (2 : ℝ) ^ (p - 2)
  have hc : 0 ≤ c := by
    have h1 : 0 ≤ p := by linarith
    have h2 : 0 ≤ p - 1 := by linarith
    dsimp [c]; positivity
  have hcp : 0 ≤ c ^ (p / 2) := Real.rpow_nonneg hc _
  have hmax : c ^ (p / 2) * A + c * B ≤ (c ^ (p / 2) + c) * max A B := by
    rw [add_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left A B) hcp)
      (mul_le_mul_of_nonneg_left (le_max_right A B) hc)
  exact hros.trans (hmax.trans_eq (by rw [rosenthalMaxConst_def]))

end Papers.arxiv_2305_08754
