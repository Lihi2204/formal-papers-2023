module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios Los, Thomas Sauerwald, "An
   Improved Drift Theorem for Balanced Allocations", arXiv:2308.11083,
   https://arxiv.org/abs/2308.11083, DOI: https://doi.org/10.1145/3673900. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11083.ExponentialMoments
public import Papers.arxiv_2308_11083.ProbVectors
public import Papers.arxiv_2308_11083.StochasticTools

import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2308_11083.MajorizationCoupling

/-!
# Auxiliary Tools for Verifying Potential Drift Preconditions

This module formalizes the step-labeled normalized load increment (`stepNormLoadChange`),
continuity and measurability of sorted load ranks, gaps, and potentials, and the auxiliary
precondition lemmas for bounding one-round overload and underload potential changes in
`arXiv:2308.11083`: exact step-labeled potential decompositions
(`overloadPot_eq_sum_stepNormLoadChange`, `underloadPot_eq_sum_stepNormLoadChange`), MGF and
bounded-increment drift bounds (`condExp_overloadPot_sub_le_of_mgf`,
`condExp_underloadPot_sub_le_of_mgf`, `integral_overloadPot_sub_le_of_mgf`,
`integral_underloadPot_sub_le_of_mgf`, `condExp_overloadPot_sub_le_of_bounded`,
`condExp_underloadPot_sub_le_of_bounded`, `integral_overloadPot_sub_le_of_bounded`,
`integral_underloadPot_sub_le_of_bounded`), and sequential weighted single-ball step bounds
(`integral_overloadPot_update_sub_le_raw`, `integral_underloadPot_update_sub_le_raw`,
`integral_overloadPot_update_sub_le`, `integral_underloadPot_update_sub_le`,
`condExp_overloadPot_iidFiltration_update_sub_le`,
`condExp_underloadPot_iidFiltration_update_sub_le`).

## Source correspondence

* `arXiv:2308.11083`, `\label{lem:single_step_change}`: `integral_overloadPot_update_sub_le_raw`,
  `integral_underloadPot_update_sub_le_raw`, `integral_overloadPot_update_sub_le`,
  `integral_underloadPot_update_sub_le`, `condExp_overloadPot_iidFiltration_update_sub_le`,
  `condExp_underloadPot_iidFiltration_update_sub_le`.
* `arXiv:2308.11083`, `\label{lem:z_i_t_bounded}`: `stepNormLoadChange`,
  `condExp_overloadPot_sub_le_of_bounded`, `condExp_underloadPot_sub_le_of_bounded`,
  `integral_overloadPot_sub_le_of_bounded`, `integral_underloadPot_sub_le_of_bounded`.
* `arXiv:2308.11083`, `\label{lem:z_i_t_mgf}`: `condExp_overloadPot_sub_le_of_mgf`,
  `condExp_underloadPot_sub_le_of_mgf`, `integral_overloadPot_sub_le_of_mgf`,
  `integral_underloadPot_sub_le_of_mgf`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_11083

open Finset MeasureTheory ProbabilityTheory Filter

/-! ### 1. Step-Labeled Normalized Load Increment and Measurability -/

/-- Step-labeled normalized load increment $Z_r = \tilde{x}'_{\sigma(r)} - y_r$ of the bin that had
sorted rank $r$ in $x$, where $\sigma = (\mathrm{binRank}(x))^{-1}$. -/
noncomputable def stepNormLoadChange {n : ℕ} (x x' : Fin n → ℝ) (r : Fin n) : ℝ :=
  normLoad x' ((binRank x).symm r) - sortedNormLoad x r

lemma stepNormLoadChange_def {n : ℕ} (x x' : Fin n → ℝ) (r : Fin n) :
    stepNormLoadChange x x' r = normLoad x' ((binRank x).symm r) - sortedNormLoad x r := by rfl

@[simp, grind =] lemma stepNormLoadChange_apply {n : ℕ} (x x' : Fin n → ℝ) (r : Fin n) :
    stepNormLoadChange x x' r = normLoad x' ((binRank x).symm r) - sortedNormLoad x r := by rfl

lemma underloadPotBin_eq_overloadPotBin_neg_param {n : ℕ} (γ : ℝ) (x : Fin n → ℝ) (r : Fin n) :
    underloadPotBin γ x r = overloadPotBin (-γ) x r := by
  rw [underloadPotBin_apply, overloadPotBin_apply]

lemma underloadPot_eq_overloadPot_neg_param {n : ℕ} (γ : ℝ) (x : Fin n → ℝ) :
    underloadPot γ x = overloadPot (-γ) x := by simp [underloadPot_def, overloadPot_def]

/-- Exact decomposition of `overloadPot γ x'` over the rank-sorted bins of $x$. -/
theorem overloadPot_eq_sum_stepNormLoadChange {n : ℕ} (γ : ℝ) (x x' : Fin n → ℝ) :
    overloadPot γ x' = ∑ r, overloadPotBin γ x r * Real.exp (γ * stepNormLoadChange x x' r) := by
  rw [overloadPot_eq_sum_normLoad, ← Equiv.sum_comp (binRank x).symm]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [overloadPotBin_apply, stepNormLoadChange_apply, ← Real.exp_add]; congr 1; ring

/-- Exact decomposition of `underloadPot γ x'` over the rank-sorted bins of $x$. -/
theorem underloadPot_eq_sum_stepNormLoadChange {n : ℕ} (γ : ℝ) (x x' : Fin n → ℝ) :
    underloadPot γ x' = ∑ r, underloadPotBin γ x r * Real.exp (-γ * stepNormLoadChange x x' r) := by
  simpa [underloadPot_eq_overloadPot_neg_param, underloadPotBin_eq_overloadPotBin_neg_param] using
    overloadPot_eq_sum_stepNormLoadChange (-γ) x x'

lemma overloadPot_sub_eq_sum_stepNormLoadChange {n : ℕ} (γ : ℝ) (x x' : Fin n → ℝ) :
    overloadPot γ x' - overloadPot γ x =
      ∑ r, overloadPotBin γ x r * (Real.exp (γ * stepNormLoadChange x x' r) - 1) := by
  rw [overloadPot_eq_sum_stepNormLoadChange γ x x', overloadPot_def, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ ↦ by ring

lemma underloadPot_sub_eq_sum_stepNormLoadChange {n : ℕ} (γ : ℝ) (x x' : Fin n → ℝ) :
    underloadPot γ x' - underloadPot γ x =
      ∑ r, underloadPotBin γ x r * (Real.exp (-γ * stepNormLoadChange x x' r) - 1) := by
  simpa [underloadPot_eq_overloadPot_neg_param, underloadPotBin_eq_overloadPotBin_neg_param] using
    overloadPot_sub_eq_sum_stepNormLoadChange (-γ) x x'

@[fun_prop]
theorem continuous_totalWeight {n : ℕ} : Continuous (totalWeight : (Fin n → ℝ) → ℝ) := by
  rw [show (totalWeight : (Fin n → ℝ) → ℝ) = fun x ↦ ∑ i, x i from funext totalWeight_def]; fun_prop

@[fun_prop] theorem continuous_normLoad {n : ℕ} :
    Continuous (normLoad : (Fin n → ℝ) → Fin n → ℝ) := by
  rw [continuous_pi_iff]; intro i
  rw [show (fun x : Fin n → ℝ ↦ normLoad x i) = fun x ↦ x i - totalWeight x / (n : ℝ) from
    funext fun x ↦ normLoad_apply x i]; fun_prop

@[fun_prop] theorem continuous_maxAbsNormLoad {n : ℕ} :
    Continuous (maxAbsNormLoad : (Fin n → ℝ) → ℝ) := by
  by_cases hn : 0 < n
  · rw [show (maxAbsNormLoad : (Fin n → ℝ) → ℝ) =
        fun x ↦ univ.sup' ⟨⟨0, hn⟩, mem_univ _⟩ (fun i ↦ |normLoad x i|) from
      funext (maxAbsNormLoad_eq_sup'_normLoad hn)]
    exact Continuous.finset_sup'_apply _ fun i _ ↦
      continuous_abs.comp ((continuous_apply i).comp continuous_normLoad)
  · rw [show (maxAbsNormLoad : (Fin n → ℝ) → ℝ) = fun _ ↦ 0 by
      ext x; simp [maxAbsNormLoad_def, hn]]
    exact continuous_const

@[fun_prop] theorem continuous_allocGap {n : ℕ} : Continuous (allocGap : (Fin n → ℝ) → ℝ) := by
  by_cases hn : 0 < n
  · rw [show (allocGap : (Fin n → ℝ) → ℝ) =
        fun x ↦ univ.sup' ⟨⟨0, hn⟩, mem_univ _⟩ x - totalWeight x / (n : ℝ) from
      funext (allocGap_eq_sup'_sub_avg hn)]
    exact (Continuous.finset_sup'_apply _ fun i _ ↦ continuous_apply i).sub
      (continuous_totalWeight.div_const _)
  · rw [show (allocGap : (Fin n → ℝ) → ℝ) = fun _ ↦ 0 by ext x; simp [allocGap_def, hn]]
    exact continuous_const

@[fun_prop] theorem continuous_overloadPot {n : ℕ} (γ : ℝ) :
    Continuous (overloadPot γ : (Fin n → ℝ) → ℝ) := by
  rw [show (overloadPot γ : (Fin n → ℝ) → ℝ) = fun x ↦ ∑ i, Real.exp (γ * normLoad x i) from
    funext (overloadPot_eq_sum_normLoad γ)]; fun_prop

@[fun_prop] theorem continuous_underloadPot {n : ℕ} (γ : ℝ) :
    Continuous (underloadPot γ : (Fin n → ℝ) → ℝ) := by
  rw [funext (underloadPot_eq_overloadPot_neg_param γ)]; exact continuous_overloadPot (-γ)

@[fun_prop] theorem continuous_coshPot {n : ℕ} (γ : ℝ) :
    Continuous (coshPot γ : (Fin n → ℝ) → ℝ) := by
  rw [show (coshPot γ : (Fin n → ℝ) → ℝ) = fun x ↦ overloadPot γ x + underloadPot γ x from
    funext (coshPot_def γ)]; fun_prop

@[fun_prop] theorem measurable_sortedNormLoad_apply {n : ℕ} (r : Fin n) :
    Measurable (fun x : Fin n → ℝ ↦ sortedNormLoad x r) := by
  rw [show (fun x : Fin n → ℝ ↦ sortedNormLoad x r) =
      fun x ↦ ∑ i : Fin n, if (binRank x).symm r = i then normLoad x i else 0 by
    ext x; rw [Finset.sum_ite_eq, ite_eq_left (mem_univ _), normLoad_binRank_symm]]
  exact Finset.measurable_sum univ fun i _ ↦ Measurable.ite
    (measurable_binRank_symm_apply r (measurableSet_singleton i))
    ((continuous_apply i).comp continuous_normLoad).measurable measurable_const

@[fun_prop] theorem measurable_overloadPotBin_apply {n : ℕ} (γ : ℝ) (r : Fin n) :
    Measurable (fun x : Fin n → ℝ ↦ overloadPotBin γ x r) := by
  rw [show (fun x : Fin n → ℝ ↦ overloadPotBin γ x r) =
      fun x ↦ Real.exp (γ * sortedNormLoad x r) from funext fun x ↦ overloadPotBin_apply γ x r]
  fun_prop

@[fun_prop] theorem measurable_underloadPotBin_apply {n : ℕ} (γ : ℝ) (r : Fin n) :
    Measurable (fun x : Fin n → ℝ ↦ underloadPotBin γ x r) := by
  rw [funext fun x ↦ underloadPotBin_eq_overloadPotBin_neg_param γ x r]
  exact measurable_overloadPotBin_apply (-γ) r

@[fun_prop] theorem measurable_stepNormLoadChange {n : ℕ} (r : Fin n) :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ stepNormLoadChange p.1 p.2 r) := by
  rw [show (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ stepNormLoadChange p.1 p.2 r) =
      fun p ↦ (∑ i : Fin n, if (binRank p.1).symm r = i then normLoad p.2 i else 0) -
        sortedNormLoad p.1 r by
    ext p; rw [stepNormLoadChange_apply, Finset.sum_ite_eq, ite_eq_left (mem_univ _)]]
  refine (Finset.measurable_sum univ fun i _ ↦ ?_).sub
    ((measurable_sortedNormLoad_apply r).comp measurable_fst)
  exact Measurable.ite
    ((measurable_binRank_symm_apply r).comp measurable_fst (measurableSet_singleton i))
    (((continuous_apply i).comp continuous_normLoad).measurable.comp measurable_snd)
    measurable_const

/-! ### 2. Moment-Generating Function and Bounded-Increment Drift Lemmas -/

/-- Conditional-expectation MGF drift bound for `overloadPot` along $m \le m_\Omega$. -/
theorem condExp_overloadPot_sub_le_of_mgf {n : ℕ} {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {P : Measure Ω} [IsFiniteMeasure P] {γ : ℝ} {X X' : Ω → Fin n → ℝ}
    (hX_meas : Measurable[m] X) (hX_int : Integrable (fun ω ↦ overloadPot γ (X ω)) P)
    {ℓ₁ ℓ₂ : Ω → Fin n → ℝ}
    (hint : ∀ r, Integrable (fun ω ↦ overloadPotBin γ (X ω) r *
      Real.exp (γ * stepNormLoadChange (X ω) (X' ω) r)) P)
    (hmgf : ∀ r, P[fun ω ↦ Real.exp (γ * stepNormLoadChange (X ω) (X' ω) r) | m] ≤ᵐ[P]
      fun ω ↦ 1 + ℓ₁ ω r * γ + ℓ₂ ω r * γ ^ 2)
    (hexp_int : ∀ r, Integrable (fun ω ↦ Real.exp (γ * stepNormLoadChange (X ω) (X' ω) r)) P) :
    Integrable (fun ω ↦ overloadPot γ (X' ω)) P ∧
      P[fun ω ↦ overloadPot γ (X' ω) - overloadPot γ (X ω) | m] ≤ᵐ[P]
        fun ω ↦ ∑ r, overloadPotBin γ (X ω) r * (ℓ₁ ω r * γ + ℓ₂ ω r * γ ^ 2) := by
  have hpot_eq : (fun ω ↦ overloadPot γ (X' ω)) = ∑ r : Fin n, fun ω ↦ overloadPotBin γ (X ω) r *
      Real.exp (γ * stepNormLoadChange (X ω) (X' ω) r) := by
    ext ω; rw [overloadPot_eq_sum_stepNormLoadChange γ (X ω) (X' ω), Finset.sum_apply]
  refine ⟨hpot_eq ▸ integrable_finsetSum' univ fun r _ ↦ hint r, ?_⟩
  let u : Fin n → Ω → ℝ := fun r ω ↦ overloadPotBin γ (X ω) r
  let v : Fin n → Ω → ℝ := fun r ω ↦ Real.exp (γ * stepNormLoadChange (X ω) (X' ω) r)
  have hint' : ∀ r, Integrable (u r * v r) P := fun r ↦ by simpa only [Pi.mul_def] using hint r
  have hbin_int : ∀ r, Integrable (u r) P := fun r ↦ by
    refine hX_int.mono' (((measurable_overloadPotBin_apply γ r).comp
      (hX_meas.mono hm le_rfl)).aestronglyMeasurable) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (overloadPotBin_pos γ (X ω) r).le, overloadPot_def]
    exact single_le_sum (fun j _ ↦ (overloadPotBin_pos γ (X ω) j).le) (mem_univ r)
  have hdiff_eq : (fun ω ↦ overloadPot γ (X' ω) - overloadPot γ (X ω)) =
      ∑ r : Fin n, (u r * v r - u r) := by
    ext ω; rw [overloadPot_sub_eq_sum_stepNormLoadChange, Finset.sum_apply]
    exact sum_congr rfl fun _ _ ↦ by dsimp only [u, v, Pi.sub_apply, Pi.mul_apply]; ring
  have hsum_ce := condExp_finsetSum (μ := P) (s := (univ : Finset (Fin n)))
    (f := fun r ↦ u r * v r - u r) (fun r _ ↦ (hint' r).sub (hbin_int r)) m
  have hterm : ∀ r : Fin n, P[u r * v r - u r | m] ≤ᵐ[P]
      fun ω ↦ overloadPotBin γ (X ω) r * (ℓ₁ ω r * γ + ℓ₂ ω r * γ ^ 2) := fun r ↦ by
    have hbin_m : StronglyMeasurable[m] (u r) :=
      ((measurable_overloadPotBin_apply γ r).comp hX_meas).stronglyMeasurable
    have hsub := condExp_sub (μ := P) (m := m) (hint' r) (hbin_int r)
    have hpull := condExp_mul_of_stronglyMeasurable_left (μ := P) hbin_m (hint' r) (hexp_int r)
    have hself := condExp_of_stronglyMeasurable hm hbin_m (hbin_int r)
    filter_upwards [hsub, hpull, hmgf r] with ω h1 h2 h4
    simp only [Pi.sub_apply, Pi.mul_apply] at h1 h2
    rw [h1, h2, hself]; dsimp only [u, v]
    linarith [mul_le_mul_of_nonneg_left h4 (overloadPotBin_pos γ (X ω) r).le]
  rw [hdiff_eq]
  filter_upwards [hsum_ce, eventually_all.mpr hterm] with ω hce hle
  rw [hce, Finset.sum_apply]; exact sum_le_sum fun r _ ↦ hle r

/-- Conditional-expectation MGF drift bound for `underloadPot` along $m \le m_\Omega$. -/
theorem condExp_underloadPot_sub_le_of_mgf {n : ℕ} {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {P : Measure Ω} [IsFiniteMeasure P] {γ : ℝ} {X X' : Ω → Fin n → ℝ}
    (hX_meas : Measurable[m] X) (hX_int : Integrable (fun ω ↦ underloadPot γ (X ω)) P)
    {ℓ₁ ℓ₂ : Ω → Fin n → ℝ}
    (hint : ∀ r, Integrable (fun ω ↦ underloadPotBin γ (X ω) r *
      Real.exp (-γ * stepNormLoadChange (X ω) (X' ω) r)) P)
    (hmgf : ∀ r, P[fun ω ↦ Real.exp (-γ * stepNormLoadChange (X ω) (X' ω) r) | m] ≤ᵐ[P]
      fun ω ↦ 1 - ℓ₁ ω r * γ + ℓ₂ ω r * γ ^ 2)
    (hexp_int : ∀ r, Integrable (fun ω ↦ Real.exp (-γ * stepNormLoadChange (X ω) (X' ω) r)) P) :
    Integrable (fun ω ↦ underloadPot γ (X' ω)) P ∧
      P[fun ω ↦ underloadPot γ (X' ω) - underloadPot γ (X ω) | m] ≤ᵐ[P]
        fun ω ↦ ∑ r, underloadPotBin γ (X ω) r * (-ℓ₁ ω r * γ + ℓ₂ ω r * γ ^ 2) := by
  have h := condExp_overloadPot_sub_le_of_mgf (γ := -γ) hm hX_meas
    (by simpa [underloadPot_eq_overloadPot_neg_param] using hX_int) (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂)
    (fun r ↦ by simpa [underloadPotBin_eq_overloadPotBin_neg_param] using hint r)
    (fun r ↦ by
      filter_upwards [hmgf r] with ω hω
      linarith [show ℓ₁ ω r * (-γ) + ℓ₂ ω r * (-γ) ^ 2 = -ℓ₁ ω r * γ + ℓ₂ ω r * γ ^ 2 by ring])
    hexp_int
  refine ⟨by simpa [underloadPot_eq_overloadPot_neg_param] using h.1, ?_⟩
  filter_upwards [h.2] with ω hω
  simpa [underloadPot_eq_overloadPot_neg_param, underloadPotBin_eq_overloadPotBin_neg_param,
    mul_neg, neg_mul] using hω

/-- Expectation MGF drift bound for `overloadPot` (allowing arbitrary real $\ell_1, \ell_2$). -/
theorem integral_overloadPot_sub_le_of_mgf {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {γ : ℝ} (x : Fin n → ℝ) {X' : Ω → Fin n → ℝ}
    {ℓ₁ ℓ₂ : Fin n → ℝ}
    (hint : ∀ r, Integrable (fun ω ↦ Real.exp (γ * stepNormLoadChange x (X' ω) r)) P)
    (hmgf : ∀ r, ∫ ω, Real.exp (γ * stepNormLoadChange x (X' ω) r) ∂P ≤
      1 + ℓ₁ r * γ + ℓ₂ r * γ ^ 2) :
    Integrable (fun ω ↦ overloadPot γ (X' ω)) P ∧
      ∫ ω, (overloadPot γ (X' ω) - overloadPot γ x) ∂P ≤
        ∑ r, overloadPotBin γ x r * (ℓ₁ r * γ + ℓ₂ r * γ ^ 2) := by
  obtain ⟨hpot, hce⟩ := condExp_overloadPot_sub_le_of_mgf (bot_le : (⊥ : MeasurableSpace Ω) ≤ mΩ)
    (X := fun _ ↦ x) measurable_const (integrable_const _) (ℓ₁ := fun _ ↦ ℓ₁) (ℓ₂ := fun _ ↦ ℓ₂)
    (fun r ↦ (hint r).const_mul _)
    (fun r ↦ Eventually.of_forall fun _ ↦ by simp only [condExp_bot]; exact hmgf r) hint
  simp only [condExp_bot] at hce; exact ⟨hpot, hce.exists.choose_spec⟩

/-- Expectation MGF drift bound for `underloadPot` (allowing arbitrary real $\ell_1, \ell_2$). -/
theorem integral_underloadPot_sub_le_of_mgf {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {γ : ℝ} (x : Fin n → ℝ) {X' : Ω → Fin n → ℝ}
    {ℓ₁ ℓ₂ : Fin n → ℝ}
    (hint : ∀ r, Integrable (fun ω ↦ Real.exp (-γ * stepNormLoadChange x (X' ω) r)) P)
    (hmgf : ∀ r, ∫ ω, Real.exp (-γ * stepNormLoadChange x (X' ω) r) ∂P ≤
      1 - ℓ₁ r * γ + ℓ₂ r * γ ^ 2) :
    Integrable (fun ω ↦ underloadPot γ (X' ω)) P ∧
      ∫ ω, (underloadPot γ (X' ω) - underloadPot γ x) ∂P ≤
        ∑ r, underloadPotBin γ x r * (-ℓ₁ r * γ + ℓ₂ r * γ ^ 2) := by
  have h := integral_overloadPot_sub_le_of_mgf (γ := -γ) x (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) hint fun r ↦ by
    linarith [hmgf r, show ℓ₁ r * (-γ) + ℓ₂ r * (-γ) ^ 2 = -ℓ₁ r * γ + ℓ₂ r * γ ^ 2 by ring]
  simpa [underloadPot_eq_overloadPot_neg_param, underloadPotBin_eq_overloadPotBin_neg_param,
    mul_neg, neg_mul] using h

private lemma condExp_bounded_mgf_step {n : ℕ} {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {P : Measure Ω} [IsProbabilityMeasure P] {γ : ℝ} (hγ_ne : γ ≠ 0)
    {X X' : Ω → Fin n → ℝ} (hX_meas : Measurable[m] X) (hX' : AEMeasurable X' P)
    (hX_int : Integrable (fun ω ↦ overloadPot γ (X ω)) P)
    (hbd : ∀ᵐ ω ∂P, ∀ r : Fin n, |γ| * |stepNormLoadChange (X ω) (X' ω) r| ≤ 1) :
    Integrable (fun ω ↦ overloadPot γ (X' ω)) P ∧
      P[fun ω ↦ overloadPot γ (X' ω) - overloadPot γ (X ω) | m] ≤ᵐ[P]
        fun ω ↦ ∑ r, overloadPotBin γ (X ω) r *
          ((P[fun ω' ↦ stepNormLoadChange (X ω') (X' ω') r | m]) ω * γ +
            (P[fun ω' ↦ (stepNormLoadChange (X ω') (X' ω') r) ^ 2 | m]) ω * γ ^ 2) := by
  have hγ_pos : 0 < |γ| := abs_pos.mpr hγ_ne
  have hX_full : Measurable X := hX_meas.mono hm le_rfl
  have hZ_meas : ∀ r, AEMeasurable (fun ω ↦ stepNormLoadChange (X ω) (X' ω) r) P := fun r ↦
    (measurable_stepNormLoadChange r).comp_aemeasurable (hX_full.aemeasurable.prodMk hX')
  have hZ_int : ∀ r, Integrable (fun ω ↦ stepNormLoadChange (X ω) (X' ω) r) P := fun r ↦ by
    refine (integrable_const (1 / |γ|)).mono' (hZ_meas r).aestronglyMeasurable ?_
    filter_upwards [hbd] with ω hω
    rw [Real.norm_eq_abs, le_div_iff₀ hγ_pos, mul_comm]; exact hω r
  have hZ2_int : ∀ r, Integrable (fun ω ↦ (stepNormLoadChange (X ω) (X' ω) r) ^ 2) P := fun r ↦ by
    refine (integrable_const ((1 / |γ|) ^ 2)).mono' ((hZ_meas r).pow_const 2).aestronglyMeasurable
      ?_
    filter_upwards [hbd] with ω hω; rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((le_div_iff₀ hγ_pos).mpr (by linarith [hω r])) 2
  have hexp_meas : ∀ r, AEMeasurable (fun ω ↦ Real.exp (γ * stepNormLoadChange (X ω) (X' ω) r)) P :=
    fun r ↦ Real.continuous_exp.measurable.comp_aemeasurable ((hZ_meas r).const_mul γ)
  have hexp_int : ∀ r, Integrable (fun ω ↦ Real.exp (γ * stepNormLoadChange (X ω) (X' ω) r)) P :=
    fun r ↦ by
      refine (integrable_const (Real.exp 1)).mono' (hexp_meas r).aestronglyMeasurable ?_
      filter_upwards [hbd] with ω hω; rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by rw [abs_mul]; exact hω r))
  have hint_prod : ∀ r, Integrable (fun ω ↦ overloadPotBin γ (X ω) r *
      Real.exp (γ * stepNormLoadChange (X ω) (X' ω) r)) P := fun r ↦ by
    refine (hX_int.mul_const (Real.exp 1)).mono'
      (((measurable_overloadPotBin_apply γ r).comp hX_full).aemeasurable.mul
        (hexp_meas r)).aestronglyMeasurable ?_
    filter_upwards [hbd] with ω hω
    rw [Real.norm_of_nonneg (mul_nonneg (overloadPotBin_pos γ (X ω) r).le (Real.exp_nonneg _))]
    refine mul_le_mul ?_ ?_ (Real.exp_nonneg _) (overloadPot_nonneg γ (X ω))
    · rw [overloadPot_def]
      exact single_le_sum (fun j _ ↦ (overloadPotBin_pos γ (X ω) j).le) (mem_univ r)
    · exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by rw [abs_mul]; exact hω r))
  refine condExp_overloadPot_sub_le_of_mgf hm hX_meas hX_int hint_prod (fun r ↦ ?_) hexp_int
  have hle_ae : (fun ω ↦ Real.exp (γ * stepNormLoadChange (X ω) (X' ω) r)) ≤ᵐ[P]
      ((fun _ ↦ (1 : ℝ)) + γ • fun ω ↦ stepNormLoadChange (X ω) (X' ω) r) +
        (γ ^ 2) • fun ω ↦ (stepNormLoadChange (X ω) (X' ω) r) ^ 2 := by
    filter_upwards [hbd] with ω hω; dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h := exp_le_one_add_add_sq (by rw [abs_mul]; exact hω r)
    linarith [show (γ * stepNormLoadChange (X ω) (X' ω) r) ^ 2 =
      γ ^ 2 * (stepNormLoadChange (X ω) (X' ω) r) ^ 2 by ring]
  have h1z_int := (integrable_const (1 : ℝ)).add ((hZ_int r).smul γ)
  have hmono := condExp_mono (m := m) (hexp_int r) (h1z_int.add ((hZ2_int r).smul (γ ^ 2))) hle_ae
  have hadd1 := condExp_add h1z_int ((hZ2_int r).smul (γ ^ 2)) m
  have hadd2 := condExp_add (integrable_const (1 : ℝ)) ((hZ_int r).smul γ) m
  have hc1 := condExp_const hm (1 : ℝ) (μ := P)
  have hcm1 := condExp_smul γ (fun ω ↦ stepNormLoadChange (X ω) (X' ω) r) m (μ := P)
  have hcm2 := condExp_smul (γ ^ 2) (fun ω ↦ (stepNormLoadChange (X ω) (X' ω) r) ^ 2) m (μ := P)
  filter_upwards [hmono, hadd1, hadd2, hcm1, hcm2] with ω hm0 ha1 ha2 hm1 hm2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha1 ha2 hm1 hm2
  rw [ha1, ha2, hc1, hm1, hm2] at hm0; dsimp only at hm0; linarith

/-- Conditional-expectation bounded-increment drift bound for `overloadPot`. -/
theorem condExp_overloadPot_sub_le_of_bounded {n : ℕ} {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {P : Measure Ω} [IsProbabilityMeasure P] {γ : ℝ} (hγ : 0 < γ)
    {X X' : Ω → Fin n → ℝ} (hX_meas : Measurable[m] X) (hX' : AEMeasurable X' P)
    (hX_int : Integrable (fun ω ↦ overloadPot γ (X ω)) P)
    (hbd : ∀ᵐ ω ∂P, ∀ r : Fin n, γ * |stepNormLoadChange (X ω) (X' ω) r| ≤ 1) :
    Integrable (fun ω ↦ overloadPot γ (X' ω)) P ∧
      P[fun ω ↦ overloadPot γ (X' ω) - overloadPot γ (X ω) | m] ≤ᵐ[P]
        fun ω ↦ ∑ r, overloadPotBin γ (X ω) r *
          ((P[fun ω' ↦ stepNormLoadChange (X ω') (X' ω') r | m]) ω * γ +
            (P[fun ω' ↦ (stepNormLoadChange (X ω') (X' ω') r) ^ 2 | m]) ω * γ ^ 2) :=
  condExp_bounded_mgf_step hm hγ.ne' hX_meas hX' hX_int (by simpa [abs_of_pos hγ] using hbd)

/-- Conditional-expectation bounded-increment drift bound for `underloadPot`. -/
theorem condExp_underloadPot_sub_le_of_bounded {n : ℕ} {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {P : Measure Ω} [IsProbabilityMeasure P] {γ : ℝ} (hγ : 0 < γ)
    {X X' : Ω → Fin n → ℝ} (hX_meas : Measurable[m] X) (hX' : AEMeasurable X' P)
    (hX_int : Integrable (fun ω ↦ underloadPot γ (X ω)) P)
    (hbd : ∀ᵐ ω ∂P, ∀ r : Fin n, γ * |stepNormLoadChange (X ω) (X' ω) r| ≤ 1) :
    Integrable (fun ω ↦ underloadPot γ (X' ω)) P ∧
      P[fun ω ↦ underloadPot γ (X' ω) - underloadPot γ (X ω) | m] ≤ᵐ[P]
        fun ω ↦ ∑ r, underloadPotBin γ (X ω) r *
          (-(P[fun ω' ↦ stepNormLoadChange (X ω') (X' ω') r | m]) ω * γ +
            (P[fun ω' ↦ (stepNormLoadChange (X ω') (X' ω') r) ^ 2 | m]) ω * γ ^ 2) := by
  have h := condExp_bounded_mgf_step (γ := -γ) hm (neg_ne_zero.mpr hγ.ne') hX_meas hX'
    (by simpa [underloadPot_eq_overloadPot_neg_param] using hX_int)
    (by simpa [abs_neg, abs_of_pos hγ] using hbd)
  refine ⟨by simpa [underloadPot_eq_overloadPot_neg_param] using h.1, ?_⟩
  filter_upwards [h.2] with ω hω
  simpa [underloadPot_eq_overloadPot_neg_param, underloadPotBin_eq_overloadPotBin_neg_param,
    mul_neg, neg_mul] using hω

/-- Bounded-increment expectation drift bound for `overloadPot`. -/
theorem integral_overloadPot_sub_le_of_bounded {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {γ : ℝ} (hγ : 0 < γ) (x : Fin n → ℝ)
    {X' : Ω → Fin n → ℝ} (hX' : AEMeasurable X' P)
    (hbd : ∀ᵐ ω ∂P, ∀ r : Fin n, γ * |stepNormLoadChange x (X' ω) r| ≤ 1) :
    Integrable (fun ω ↦ overloadPot γ (X' ω)) P ∧
      ∫ ω, (overloadPot γ (X' ω) - overloadPot γ x) ∂P ≤
        ∑ r, overloadPotBin γ x r * ((∫ ω, stepNormLoadChange x (X' ω) r ∂P) * γ +
          (∫ ω, (stepNormLoadChange x (X' ω) r) ^ 2 ∂P) * γ ^ 2) := by
  have hm : (⊥ : MeasurableSpace Ω) ≤ mΩ := bot_le
  obtain ⟨hint, hce⟩ := condExp_overloadPot_sub_le_of_bounded hm hγ (X := fun _ ↦ x)
    measurable_const hX' (integrable_const _) hbd
  simp only [condExp_bot] at hce; exact ⟨hint, hce.exists.choose_spec⟩

/-- Bounded-increment expectation drift bound for `underloadPot`. -/
theorem integral_underloadPot_sub_le_of_bounded {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {γ : ℝ} (hγ : 0 < γ) (x : Fin n → ℝ)
    {X' : Ω → Fin n → ℝ} (hX' : AEMeasurable X' P)
    (hbd : ∀ᵐ ω ∂P, ∀ r : Fin n, γ * |stepNormLoadChange x (X' ω) r| ≤ 1) :
    Integrable (fun ω ↦ underloadPot γ (X' ω)) P ∧
      ∫ ω, (underloadPot γ (X' ω) - underloadPot γ x) ∂P ≤
        ∑ r, underloadPotBin γ x r * (-(∫ ω, stepNormLoadChange x (X' ω) r ∂P) * γ +
          (∫ ω, (stepNormLoadChange x (X' ω) r) ^ 2 ∂P) * γ ^ 2) := by
  have hm : (⊥ : MeasurableSpace Ω) ≤ mΩ := bot_le
  obtain ⟨hint, hce⟩ := condExp_underloadPot_sub_le_of_bounded hm hγ (X := fun _ ↦ x)
    measurable_const hX' (integrable_const _) hbd
  simp only [condExp_bot] at hce; exact ⟨hint, hce.exists.choose_spec⟩

/-! ### 3. Sequential Weighted Single-Step Drift Bounds -/

private lemma stepNormLoadChange_update_add {n : ℕ} (x : Fin n → ℝ) (i r : Fin n) (w : ℝ) :
    stepNormLoadChange x (Function.update x i (x i + w)) r =
      (if binRank x i = r then 1 - 1 / (n : ℝ) else -(1 / (n : ℝ))) * w := by
  rw [stepNormLoadChange_apply, normLoad_update_add, normLoad_binRank_symm]
  have hiff : (binRank x).symm r = i ↔ binRank x i = r := by rw [Equiv.symm_apply_eq, eq_comm]
  by_cases h : binRank x i = r
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]; ring
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]; ring

private lemma single_bin_raw_step {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {S : ℝ} {μ : Measure ℝ} (hμ : IsFiniteMgfWeight S μ)
    {γ : ℝ} (hγ : |γ| ≤ 1 / S) (x : Fin n → ℝ) {B : Ω → Fin n} (hB : Measurable B)
    {W : Ω → ℝ} (hW : HasLaw W μ P) (hind : IndepFun B W P) {p : Fin n → ℝ}
    (hp_law : ∀ r : Fin n, P.real {ω | binRank x (B ω) = r} = p r) :
    Integrable (fun ω ↦ overloadPot γ (Function.update x (B ω) (x (B ω) + W ω))) P ∧
      ∫ ω, (overloadPot γ (Function.update x (B ω) (x (B ω) + W ω)) - overloadPot γ x) ∂P ≤
        ∑ r, overloadPotBin γ x r *
          ((p r - 1 / (n : ℝ)) * γ + S * γ ^ 2 * p r + S * (γ ^ 2 / (n : ℝ) ^ 2) * (1 - p r)) := by
  suffices hstep : ∀ r : Fin n,
      Integrable (fun ω ↦ Real.exp (γ *
        stepNormLoadChange x (Function.update x (B ω) (x (B ω) + W ω)) r)) P ∧
        ∫ ω, Real.exp (γ *
          stepNormLoadChange x (Function.update x (B ω) (x (B ω) + W ω)) r) ∂P ≤
          1 + (p r - 1 / (n : ℝ)) * γ + (S * p r + S * (1 - p r) / (n : ℝ) ^ 2) * γ ^ 2 by
    obtain ⟨hint, hbd⟩ := integral_overloadPot_sub_le_of_mgf x (fun r ↦ (hstep r).1)
      (fun r ↦ (hstep r).2)
    exact ⟨hint, hbd.trans_eq (sum_congr rfl fun _ _ ↦ by ring)⟩
  intro r
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Fin.pos r)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let z_hit : ℝ := γ * (1 - 1 / (n : ℝ))
  let z_miss : ℝ := -(γ / (n : ℝ))
  have h1mn : 0 ≤ 1 - 1 / (n : ℝ) ∧ 1 - 1 / (n : ℝ) ≤ 1 :=
    ⟨sub_nonneg.mpr (div_le_one_of_le₀ hn1 hn_pos.le), sub_le_self 1 (by positivity)⟩
  have hz_hit : |z_hit| ≤ 1 / S := by
    dsimp only [z_hit]; rw [abs_mul, abs_of_nonneg h1mn.1]
    exact (mul_le_of_le_one_right (abs_nonneg γ) h1mn.2).trans hγ
  have hz_miss : |z_miss| ≤ 1 / S := by
    dsimp only [z_miss]; rw [abs_neg, abs_div, abs_of_pos hn_pos]
    exact (div_le_self (abs_nonneg γ) hn1).trans hγ
  have hW_hit_int : Integrable (fun ω ↦ Real.exp (z_hit * W ω)) P :=
    (integrable_map_measure (g := fun w : ℝ ↦ Real.exp (z_hit * w))
      (by fun_prop) hW.aemeasurable).mp (hW.map_eq.symm ▸ hμ.integrable_exp_mul_of_abs_le hz_hit)
  have hW_miss_int : Integrable (fun ω ↦ Real.exp (z_miss * W ω)) P :=
    (integrable_map_measure (g := fun w : ℝ ↦ Real.exp (z_miss * w))
      (by fun_prop) hW.aemeasurable).mp (hW.map_eq.symm ▸ hμ.integrable_exp_mul_of_abs_le hz_miss)
  let A : Set Ω := {ω | binRank x (B ω) = r}
  have hA_meas : MeasurableSet A := ((measurable_of_finite (binRank x)).comp hB)
    (measurableSet_singleton r)
  have hindA : IndepFun (A.indicator (1 : Ω → ℝ)) (fun ω ↦ Real.exp (z_hit * W ω)) P := by
    rw [show A.indicator (1 : Ω → ℝ) = (fun b ↦ if binRank x b = r then (1 : ℝ) else 0) ∘ B by
      ext ω; by_cases h : binRank x (B ω) = r <;> simp [A, h]]
    exact hind.comp (measurable_of_finite _) (by fun_prop : Measurable fun w ↦ Real.exp (_ * w))
  have hindAc : IndepFun (Aᶜ.indicator (1 : Ω → ℝ)) (fun ω ↦ Real.exp (z_miss * W ω)) P := by
    rw [show Aᶜ.indicator (1 : Ω → ℝ) = (fun b ↦ if binRank x b ≠ r then (1 : ℝ) else 0) ∘ B by
      ext ω; by_cases h : binRank x (B ω) = r <;> simp [A, h]]
    exact hind.comp (measurable_of_finite _) (by fun_prop : Measurable fun w ↦ Real.exp (_ * w))
  have hdecomp : ∀ ω, Real.exp (γ *
      stepNormLoadChange x (Function.update x (B ω) (x (B ω) + W ω)) r) =
      (A.indicator (1 : Ω → ℝ) * fun ω' ↦ Real.exp (z_hit * W ω')) ω +
        (Aᶜ.indicator (1 : Ω → ℝ) * fun ω' ↦ Real.exp (z_miss * W ω')) ω := fun ω ↦ by
    dsimp only [Pi.mul_apply]; rw [stepNormLoadChange_update_add]
    by_cases h : binRank x (B ω) = r
    · have hA : ω ∈ A := h; have hAc : ω ∉ Aᶜ := by simp [hA]
      rw [ite_eq_left h, Set.indicator_of_mem hA, Set.indicator_of_notMem hAc]
      simp only [Pi.one_apply, one_mul, zero_mul, add_zero]; congr 1; dsimp only [z_hit]; ring
    · have hA : ω ∉ A := h; have hAc : ω ∈ Aᶜ := h
      rw [ite_eq_right h, Set.indicator_of_notMem hA, Set.indicator_of_mem hAc]
      simp only [Pi.one_apply, one_mul, zero_mul, zero_add]; congr 1; dsimp only [z_miss]; ring
  have h_indA_int := (integrable_const (1 : ℝ) (μ := P)).indicator hA_meas
  have h_indAc_int := (integrable_const (1 : ℝ) (μ := P)).indicator hA_meas.compl
  have ht1_int := hindA.integrable_mul h_indA_int hW_hit_int
  have ht2_int := hindAc.integrable_mul h_indAc_int hW_miss_int
  refine ⟨by rw [funext hdecomp]; exact ht1_int.add ht2_int, ?_⟩
  simp_rw [hdecomp]
  rw [integral_add ht1_int ht2_int, hindA.integral_mul_eq_mul_integral
    h_indA_int.aestronglyMeasurable hW_hit_int.aestronglyMeasurable,
    hindAc.integral_mul_eq_mul_integral h_indAc_int.aestronglyMeasurable
      hW_miss_int.aestronglyMeasurable,
    integral_indicator_one hA_meas, integral_indicator_one hA_meas.compl]
  have hpA : P.real A = p r := hp_law r
  have hpAc : P.real Aᶜ = 1 - p r := by rw [measureReal_compl hA_meas, probReal_univ, hpA]
  rw [hpA, hpAc, show ∫ ω, Real.exp (z_hit * W ω) ∂P = ∫ w, Real.exp (z_hit * w) ∂μ by
    rw [← hW.map_eq, integral_map hW.aemeasurable (by fun_prop)],
    show ∫ ω, Real.exp (z_miss * W ω) ∂P = ∫ w, Real.exp (z_miss * w) ∂μ by
    rw [← hW.map_eq, integral_map hW.aemeasurable (by fun_prop)]]
  have hsq_hit : z_hit ^ 2 ≤ γ ^ 2 := by
    dsimp only [z_hit]; rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg γ) (pow_le_one₀ h1mn.1 h1mn.2)
  have hhit_le : ∫ w, Real.exp (z_hit * w) ∂μ ≤ 1 + z_hit + S * γ ^ 2 :=
    (hμ.integral_exp_mul_le_of_abs_le hz_hit).trans (by nlinarith [hμ.pos])
  have hm1 := mul_le_mul_of_nonneg_left hhit_le (hpA ▸ measureReal_nonneg)
  have hm2 := mul_le_mul_of_nonneg_left (hμ.integral_exp_mul_le_of_abs_le hz_miss)
    (hpAc ▸ measureReal_nonneg)
  dsimp only [z_hit, z_miss] at hm1 hm2
  linarith [show p r * (1 + γ * (1 - 1 / (n : ℝ)) + S * γ ^ 2) +
      (1 - p r) * (1 + -(γ / (n : ℝ)) + S * (-(γ / (n : ℝ))) ^ 2) =
    1 + (p r - 1 / (n : ℝ)) * γ + (S * p r + S * (1 - p r) / (n : ℝ) ^ 2) * γ ^ 2 by ring]

/-- Raw single-step overload potential drift bound before applying Condition $\mathcal{C}_2$. -/
theorem integral_overloadPot_update_sub_le_raw {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {S : ℝ} {μ : Measure ℝ} (hμ : IsFiniteMgfWeight S μ)
    {γ : ℝ} (hγ : γ ∈ Set.Ioc 0 (1 / S)) (x : Fin n → ℝ) {B : Ω → Fin n} (hB : Measurable B)
    {W : Ω → ℝ} (hW : HasLaw W μ P) (hind : IndepFun B W P) {p : Fin n → ℝ}
    (hp_law : ∀ r : Fin n, P.real {ω | binRank x (B ω) = r} = p r) :
    Integrable (fun ω ↦ overloadPot γ (Function.update x (B ω) (x (B ω) + W ω))) P ∧
      ∫ ω, (overloadPot γ (Function.update x (B ω) (x (B ω) + W ω)) - overloadPot γ x) ∂P ≤
        ∑ r, overloadPotBin γ x r *
          ((p r - 1 / (n : ℝ)) * γ + S * γ ^ 2 * p r + S * (γ ^ 2 / (n : ℝ) ^ 2) * (1 - p r)) :=
  single_bin_raw_step hμ (by rw [abs_of_pos hγ.1]; exact hγ.2) x hB hW hind hp_law

/-- Raw single-step underload potential drift bound before applying Condition $\mathcal{C}_2$. -/
theorem integral_underloadPot_update_sub_le_raw {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {S : ℝ} {μ : Measure ℝ} (hμ : IsFiniteMgfWeight S μ)
    {γ : ℝ} (hγ : γ ∈ Set.Ioc 0 (1 / S)) (x : Fin n → ℝ) {B : Ω → Fin n} (hB : Measurable B)
    {W : Ω → ℝ} (hW : HasLaw W μ P) (hind : IndepFun B W P) {p : Fin n → ℝ}
    (hp_law : ∀ r : Fin n, P.real {ω | binRank x (B ω) = r} = p r) :
    Integrable (fun ω ↦ underloadPot γ (Function.update x (B ω) (x (B ω) + W ω))) P ∧
      ∫ ω, (underloadPot γ (Function.update x (B ω) (x (B ω) + W ω)) - underloadPot γ x) ∂P ≤
        ∑ r, underloadPotBin γ x r *
          ((1 / (n : ℝ) - p r) * γ + S * γ ^ 2 * p r + S * (γ ^ 2 / (n : ℝ) ^ 2) * (1 - p r)) := by
  obtain ⟨hint, hbd⟩ := single_bin_raw_step hμ (γ := -γ)
    (by rw [abs_neg, abs_of_pos hγ.1]; exact hγ.2) x hB hW hind hp_law
  refine ⟨by simpa [underloadPot_eq_overloadPot_neg_param] using hint, ?_⟩
  simpa only [underloadPot_eq_overloadPot_neg_param, underloadPotBin_eq_overloadPotBin_neg_param]
    using hbd.trans_eq (sum_congr rfl fun _ _ ↦ by ring)

private lemma quad_term_le_two_mul_C {n : ℕ} {C S : ℝ} (γ : ℝ) (hS : 0 ≤ S) {p : Fin n → ℝ}
    (hp : IsProbVec p) (hc2 : IsCondC2 C p) (r : Fin n) :
    S * γ ^ 2 * p r + S * (γ ^ 2 / (n : ℝ) ^ 2) * (1 - p r) ≤ 2 * C * S * γ ^ 2 / (n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Fin.pos r)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have ht1 : S * γ ^ 2 * p r ≤ C * S * γ ^ 2 / (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left (hc2.le r) (mul_nonneg hS (sq_nonneg γ))
    linarith [show S * γ ^ 2 * (C / (n : ℝ)) = C * S * γ ^ 2 / (n : ℝ) by ring]
  have ht2 : S * (γ ^ 2 / (n : ℝ) ^ 2) * (1 - p r) ≤ C * S * γ ^ 2 / (n : ℝ) := by
    have h1mp : 1 - p r ≤ C := by linarith [hp.nonneg r, hc2.one_le]
    have hC0 : 0 ≤ C := by linarith [hc2.one_le]
    have hdiv : γ ^ 2 / (n : ℝ) ^ 2 ≤ γ ^ 2 / (n : ℝ) :=
      div_le_div_of_nonneg_left (sq_nonneg γ) hn_pos (by nlinarith [hn1])
    have hm1 := mul_le_mul_of_nonneg_left h1mp (mul_nonneg hS
      (div_nonneg (sq_nonneg γ) (sq_nonneg (n : ℝ))))
    have hm2 := mul_le_mul_of_nonneg_left hdiv (mul_nonneg hS hC0)
    linarith [show S * (γ ^ 2 / (n : ℝ) ^ 2) * C = (S * C) * (γ ^ 2 / (n : ℝ) ^ 2) by ring,
      show (S * C) * (γ ^ 2 / (n : ℝ)) = C * S * γ ^ 2 / (n : ℝ) by ring]
  linarith [show C * S * γ ^ 2 / (n : ℝ) + C * S * γ ^ 2 / (n : ℝ) =
    2 * C * S * γ ^ 2 / (n : ℝ) by ring]

private lemma single_bin_c2_step {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {C S : ℝ} {μ : Measure ℝ} (hμ : IsFiniteMgfWeight S μ)
    {γ : ℝ} (hγ : |γ| ≤ 1 / S) (x : Fin n → ℝ) {B : Ω → Fin n} (hB : Measurable B)
    {W : Ω → ℝ} (hW : HasLaw W μ P) (hind : IndepFun B W P) {p : Fin n → ℝ} (hp : IsProbVec p)
    (hc2 : IsCondC2 C p) (hp_law : ∀ r : Fin n, P.real {ω | binRank x (B ω) = r} = p r) :
    Integrable (fun ω ↦ overloadPot γ (Function.update x (B ω) (x (B ω) + W ω))) P ∧
      ∫ ω, (overloadPot γ (Function.update x (B ω) (x (B ω) + W ω)) - overloadPot γ x) ∂P ≤
        ∑ r, overloadPotBin γ x r * ((p r - 1 / (n : ℝ)) * γ + 2 * C * S * γ ^ 2 / (n : ℝ)) := by
  obtain ⟨hint, hraw⟩ := single_bin_raw_step hμ hγ x hB hW hind hp_law
  refine ⟨hint, hraw.trans (sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left ?_
    (overloadPotBin_pos γ x r).le)⟩
  linarith [quad_term_le_two_mul_C γ hμ.pos.le hp hc2 r]

/-- Sequential weighted single-step overload potential drift bound under Condition $\mathcal{C}_2$
($C \ge 1$) and `IsFiniteMgfWeight S μ` ($S \ge 1$) for $\gamma \in (0, 1/S]$. -/
theorem integral_overloadPot_update_sub_le {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {C S : ℝ} {μ : Measure ℝ} (hμ : IsFiniteMgfWeight S μ)
    {γ : ℝ} (hγ : γ ∈ Set.Ioc 0 (1 / S)) (x : Fin n → ℝ) {B : Ω → Fin n} (hB : Measurable B)
    {W : Ω → ℝ} (hW : HasLaw W μ P) (hind : IndepFun B W P) {p : Fin n → ℝ} (hp : IsProbVec p)
    (hc2 : IsCondC2 C p) (hp_law : ∀ r : Fin n, P.real {ω | binRank x (B ω) = r} = p r) :
    Integrable (fun ω ↦ overloadPot γ (Function.update x (B ω) (x (B ω) + W ω))) P ∧
      ∫ ω, (overloadPot γ (Function.update x (B ω) (x (B ω) + W ω)) - overloadPot γ x) ∂P ≤
        ∑ r, overloadPotBin γ x r * ((p r - 1 / (n : ℝ)) * γ + 2 * C * S * γ ^ 2 / (n : ℝ)) :=
  single_bin_c2_step hμ (by rw [abs_of_pos hγ.1]; exact hγ.2) x hB hW hind hp hc2 hp_law

/-- Sequential weighted single-step underload potential drift bound under Condition $\mathcal{C}_2$
($C \ge 1$) and `IsFiniteMgfWeight S μ` ($S \ge 1$) for $\gamma \in (0, 1/S]$. -/
theorem integral_underloadPot_update_sub_le {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {C S : ℝ} {μ : Measure ℝ} (hμ : IsFiniteMgfWeight S μ)
    {γ : ℝ} (hγ : γ ∈ Set.Ioc 0 (1 / S)) (x : Fin n → ℝ) {B : Ω → Fin n} (hB : Measurable B)
    {W : Ω → ℝ} (hW : HasLaw W μ P) (hind : IndepFun B W P) {p : Fin n → ℝ} (hp : IsProbVec p)
    (hc2 : IsCondC2 C p) (hp_law : ∀ r : Fin n, P.real {ω | binRank x (B ω) = r} = p r) :
    Integrable (fun ω ↦ underloadPot γ (Function.update x (B ω) (x (B ω) + W ω))) P ∧
      ∫ ω, (underloadPot γ (Function.update x (B ω) (x (B ω) + W ω)) - underloadPot γ x) ∂P ≤
        ∑ r, underloadPotBin γ x r * ((1 / (n : ℝ) - p r) * γ + 2 * C * S * γ ^ 2 / (n : ℝ)) := by
  obtain ⟨hint, hbd⟩ := single_bin_c2_step hμ (γ := -γ)
    (by rw [abs_neg, abs_of_pos hγ.1]; exact hγ.2) x hB hW hind hp hc2 hp_law
  refine ⟨by simpa [underloadPot_eq_overloadPot_neg_param] using hint, ?_⟩
  simpa only [underloadPot_eq_overloadPot_neg_param, underloadPotBin_eq_overloadPotBin_neg_param]
    using hbd.trans_eq (sum_congr rfl fun _ _ ↦ by ring)

private lemma measurable_update_step {n : ℕ} {E : Type*} [MeasurableSpace E]
    {B : (Fin n → ℝ) → E → Fin n} (hB : Measurable (Function.uncurry B)) {W : E → ℝ}
    (hW : Measurable W) : Measurable (fun q : (Fin n → ℝ) × E ↦
      Function.update q.1 (B q.1 q.2) (q.1 (B q.1 q.2) + W q.2)) := by
  rw [measurable_pi_iff]; intro j
  let pj : ((Fin n → ℝ) × E) → ℝ := fun q ↦ q.1 j
  have hpj : Measurable pj :=
    (continuous_apply j : Continuous fun x : Fin n → ℝ ↦ x j).measurable.comp measurable_fst
  rw [show (fun q : (Fin n → ℝ) × E ↦
      Function.update q.1 (B q.1 q.2) (q.1 (B q.1 q.2) + W q.2) j) =
      fun q ↦ if B q.1 q.2 = j then pj q + W q.2 else pj q by
    ext q; by_cases h : j = B q.1 q.2
    · subst h; simp [pj]
    · rw [Function.update_of_ne h, ite_eq_right (Ne.symm h)]]
  exact Measurable.ite (hB (measurableSet_singleton j)) (hpj.add (hW.comp measurable_snd)) hpj

private lemma condExp_iid_update_step {n : ℕ} {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] {C S : ℝ} {μ : Measure ℝ}
    (hμ : IsFiniteMgfWeight S μ) {γ : ℝ} (hγ : |γ| ≤ 1 / S) {t : ℕ}
    {X : (ℕ → E) → Fin n → ℝ} (hX_meas : Measurable[iidFiltration E t] X)
    (hX_int : Integrable (fun ω ↦ overloadPot γ (X ω)) (iidMeasure ν))
    {B : (Fin n → ℝ) → E → Fin n} (hB : Measurable (Function.uncurry B))
    {W : E → ℝ} (hW_meas : Measurable W) (hW_law : HasLaw W μ ν)
    (hind : ∀ x, IndepFun (B x) W ν) {p : (Fin n → ℝ) → Fin n → ℝ}
    (hp : ∀ x, IsProbVec (p x)) (hc2 : ∀ x, IsCondC2 C (p x))
    (hp_law : ∀ x r, ν.real {e | binRank x (B x e) = r} = p x r) :
    let X' : (ℕ → E) → Fin n → ℝ := fun ω ↦
      Function.update (X ω) (B (X ω) (ω t)) (X ω (B (X ω) (ω t)) + W (ω t))
    Integrable (fun ω ↦ overloadPot γ (X' ω)) (iidMeasure ν) ∧
      (iidMeasure ν)[fun ω ↦ overloadPot γ (X' ω) - overloadPot γ (X ω) |
        iidFiltration E t] ≤ᵐ[iidMeasure ν]
        fun ω ↦ ∑ r, overloadPotBin γ (X ω) r *
          ((p (X ω) r - 1 / (n : ℝ)) * γ + 2 * C * S * γ ^ 2 / (n : ℝ)) := by
  intro X'
  have hX_full : Measurable X := hX_meas.mono ((iidFiltration E).le t) le_rfl
  have hexpW_int : Integrable (fun ω : ℕ → E ↦ Real.exp (|γ| * |W (ω t)|)) (iidMeasure ν) := by
    have hW_ω : HasLaw (fun ω : ℕ → E ↦ W (ω t)) μ (iidMeasure ν) :=
      hW_law.comp (hasLaw_iidMeasure_eval ν t)
    have h1 := hμ.integrable_exp_mul_of_abs_le (z := |γ|) (by simpa using hγ)
    have h2 := hμ.integrable_exp_mul_of_abs_le (z := -|γ|) (by simpa using hγ)
    have h_abs_μ : Integrable (fun w : ℝ ↦ Real.exp (|γ| * |w|)) μ := by
      refine (h1.add h2).mono' (by fun_prop) (Eventually.of_forall fun w ↦ ?_)
      dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      rcases le_total 0 w with hw | hw
      · rw [abs_of_nonneg hw]; linarith [Real.exp_nonneg (-|γ| * w)]
      · rw [abs_of_nonpos hw, mul_neg, ← neg_mul]; linarith [Real.exp_nonneg (|γ| * w)]
    exact (integrable_map_measure (g := fun w : ℝ ↦ Real.exp (|γ| * |w|))
      (by fun_prop) hW_ω.aemeasurable).mp (hW_ω.map_eq.symm ▸ h_abs_μ)
  have hf_m : Measurable[iidFiltration E t] (fun ω ↦ overloadPot γ (X ω)) :=
    (continuous_overloadPot γ).measurable.comp hX_meas
  have hg_m : Measurable[MeasurableSpace.comap (fun ω : ℕ → E ↦ ω t) inferInstance]
      (fun ω ↦ Real.exp (|γ| * |W (ω t)|)) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).measurable.comp
      hW_meas).comp (Measurable.of_comap_le le_rfl)
  have hind_xw : IndepFun (fun ω ↦ overloadPot γ (X ω))
      (fun ω ↦ Real.exp (|γ| * |W (ω t)|)) (iidMeasure ν) :=
    (IndepFun_iff _ _ _).mpr fun t1 t2 ht1 ht2 ↦ (Indep_iff _ _ _).mp
      (indep_iidFiltration_eval ν t) t1 t2 (hf_m.comap_le t1 ht1) (hg_m.comap_le t2 ht2)
  have hX'_int : Integrable (fun ω ↦ overloadPot γ (X' ω)) (iidMeasure ν) := by
    refine (hind_xw.integrable_mul hX_int hexpW_int).mono'
      (((continuous_overloadPot γ).measurable.comp ((measurable_update_step hB hW_meas).comp
        (hX_full.prodMk (measurable_pi_apply t)))).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.mul_apply, X']
    rw [Real.norm_of_nonneg (overloadPot_nonneg _ _),
      overloadPot_eq_sum_stepNormLoadChange γ (X ω) _, overloadPot_def, sum_mul]
    refine sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (overloadPotBin_pos γ (X ω) r).le
    refine (le_abs_self _).trans ?_; rw [abs_mul, stepNormLoadChange_update_add, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg γ)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Fin.pos r)
    split_ifs
    · have h01 : 0 ≤ 1 - 1 / (n : ℝ) ∧ 1 - 1 / (n : ℝ) ≤ 1 :=
        ⟨sub_nonneg.mpr (div_le_one_of_le₀ hn1 (by positivity)), sub_le_self 1 (by positivity)⟩
      rw [abs_of_nonneg h01.1]; exact mul_le_of_le_one_left (abs_nonneg _) h01.2
    · rw [abs_neg, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (abs_nonneg _) (div_le_one_of_le₀ hn1 (by positivity))
  refine ⟨hX'_int, ?_⟩
  let φ : ((Fin n → ℝ) × E) → ℝ := fun q ↦
    overloadPot γ (Function.update q.1 (B q.1 q.2) (q.1 (B q.1 q.2) + W q.2)) - overloadPot γ q.1
  have hφ : Measurable φ := ((continuous_overloadPot γ).measurable.comp
    (measurable_update_step hB hW_meas)).sub ((continuous_overloadPot γ).measurable.comp
    measurable_fst)
  filter_upwards [condExp_iidFiltration_eval_ae_eq ν hX_meas hφ.stronglyMeasurable
    (hX'_int.sub hX_int)] with ω hω
  exact hω.trans_le (single_bin_c2_step hμ hγ (X ω)
    (hB.comp (measurable_const.prodMk measurable_id)) hW_law (hind (X ω)) (hp (X ω)) (hc2 (X ω))
    (hp_law (X ω))).2

/-- Filtration version of the sequential weighted overload drift bound along `iidFiltration`. -/
theorem condExp_overloadPot_iidFiltration_update_sub_le {n : ℕ} {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] {C S : ℝ} {μ : Measure ℝ} (hμ : IsFiniteMgfWeight S μ)
    {γ : ℝ} (hγ : γ ∈ Set.Ioc 0 (1 / S)) {t : ℕ} {X : (ℕ → E) → Fin n → ℝ}
    (hX_meas : Measurable[iidFiltration E t] X)
    (hX_int : Integrable (fun ω ↦ overloadPot γ (X ω)) (iidMeasure ν))
    {B : (Fin n → ℝ) → E → Fin n} (hB : Measurable (Function.uncurry B)) {W : E → ℝ}
    (hW_meas : Measurable W) (hW_law : HasLaw W μ ν) (hind : ∀ x, IndepFun (B x) W ν)
    {p : (Fin n → ℝ) → Fin n → ℝ} (hp : ∀ x, IsProbVec (p x)) (hc2 : ∀ x, IsCondC2 C (p x))
    (hp_law : ∀ x r, ν.real {e | binRank x (B x e) = r} = p x r) :
    let X' : (ℕ → E) → Fin n → ℝ := fun ω ↦
      Function.update (X ω) (B (X ω) (ω t)) (X ω (B (X ω) (ω t)) + W (ω t))
    Integrable (fun ω ↦ overloadPot γ (X' ω)) (iidMeasure ν) ∧
      (iidMeasure ν)[fun ω ↦ overloadPot γ (X' ω) - overloadPot γ (X ω) |
        iidFiltration E t] ≤ᵐ[iidMeasure ν] fun ω ↦ ∑ r, overloadPotBin γ (X ω) r *
          ((p (X ω) r - 1 / (n : ℝ)) * γ + 2 * C * S * γ ^ 2 / (n : ℝ)) :=
  condExp_iid_update_step ν hμ (by rw [abs_of_pos hγ.1]; exact hγ.2) hX_meas hX_int hB hW_meas
    hW_law hind hp hc2 hp_law

/-- Filtration version of the sequential weighted underload drift bound along `iidFiltration`. -/
theorem condExp_underloadPot_iidFiltration_update_sub_le {n : ℕ} {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] {C S : ℝ} {μ : Measure ℝ} (hμ : IsFiniteMgfWeight S μ)
    {γ : ℝ} (hγ : γ ∈ Set.Ioc 0 (1 / S)) {t : ℕ} {X : (ℕ → E) → Fin n → ℝ}
    (hX_meas : Measurable[iidFiltration E t] X)
    (hX_int : Integrable (fun ω ↦ underloadPot γ (X ω)) (iidMeasure ν))
    {B : (Fin n → ℝ) → E → Fin n} (hB : Measurable (Function.uncurry B)) {W : E → ℝ}
    (hW_meas : Measurable W) (hW_law : HasLaw W μ ν) (hind : ∀ x, IndepFun (B x) W ν)
    {p : (Fin n → ℝ) → Fin n → ℝ} (hp : ∀ x, IsProbVec (p x)) (hc2 : ∀ x, IsCondC2 C (p x))
    (hp_law : ∀ x r, ν.real {e | binRank x (B x e) = r} = p x r) :
    let X' : (ℕ → E) → Fin n → ℝ := fun ω ↦
      Function.update (X ω) (B (X ω) (ω t)) (X ω (B (X ω) (ω t)) + W (ω t))
    Integrable (fun ω ↦ underloadPot γ (X' ω)) (iidMeasure ν) ∧
      (iidMeasure ν)[fun ω ↦ underloadPot γ (X' ω) - underloadPot γ (X ω) |
        iidFiltration E t] ≤ᵐ[iidMeasure ν] fun ω ↦ ∑ r, underloadPotBin γ (X ω) r *
          ((1 / (n : ℝ) - p (X ω) r) * γ + 2 * C * S * γ ^ 2 / (n : ℝ)) := by
  intro X'
  obtain ⟨hint, hce⟩ := condExp_iid_update_step ν hμ (γ := -γ)
    (by rw [abs_neg, abs_of_pos hγ.1]; exact hγ.2) hX_meas
    (by simpa [underloadPot_eq_overloadPot_neg_param] using hX_int) hB hW_meas hW_law hind hp hc2
    hp_law
  refine ⟨by simpa [underloadPot_eq_overloadPot_neg_param] using hint, ?_⟩
  have hce' : (iidMeasure ν)[fun ω ↦ underloadPot γ (X' ω) - underloadPot γ (X ω) |
      iidFiltration E t] ≤ᵐ[iidMeasure ν] fun ω ↦ ∑ r, underloadPotBin γ (X ω) r *
        ((p (X ω) r - 1 / (n : ℝ)) * (-γ) + 2 * C * S * (-γ) ^ 2 / (n : ℝ)) := by
    simpa only [underloadPot_eq_overloadPot_neg_param,
      underloadPotBin_eq_overloadPotBin_neg_param] using hce
  filter_upwards [hce'] with ω hω; exact hω.trans_eq (sum_congr rfl fun _ _ ↦ by ring)

end Papers.arxiv_2308_11083
