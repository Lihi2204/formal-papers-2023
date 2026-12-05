module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Domingos Djinja, Sergei Silvestrov, and Alex Behakanira Tumwesigye, "Convergence of commutator of
linear integral operators with separable kernel representing monomial covariance type commutation
relations in L_p", arXiv:2305.09851 (v1), https://arxiv.org/abs/2305.09851. Original
paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2305.09851/README.md.
-/

public import Papers.arxiv_2305_09851.OperatorConvergence
public import Papers.arxiv_2305_09851.Preliminaries

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Laurent-Polynomial Separable-Kernel Operators and Commutator Convergence in `Lᵖ`

Formalization of the Laurent-polynomial integral operator family and its algebraic, norm, and
parameter-space commutator convergence properties on `Lp ℝ p (volume : Measure ℝ)` for
`1 < p ≤ ∞`.

## Main declarations

- `Papers.«arxiv-2305.09851».memLp_indicator_Ici_inv`: `I_{[α, ∞)}(t) / t` belongs to `Lᵖ(ℝ)` for
  all `0 < α` and `1 < p ≤ ∞`.
- `Papers.«arxiv-2305.09851».laurentKernelA`, `Papers.«arxiv-2305.09851».laurentKernelB`,
  `Papers.«arxiv-2305.09851».coeFn_laurentKernelA`,
  `Papers.«arxiv-2305.09851».coeFn_laurentKernelB`: bounded linear integral operators on
  `Lp ℝ p (volume : Measure ℝ)` with separable kernels over `[1, 2]`.
- `Papers.«arxiv-2305.09851».laurentKernelA_mul_laurentKernelB`,
  `Papers.«arxiv-2305.09851».laurentKernelA_sq`,
  `Papers.«arxiv-2305.09851».laurentKernelB_mul_laurentKernelA`,
  `Papers.«arxiv-2305.09851».laurentKernel_cov_rel`,
  `Papers.«arxiv-2305.09851».laurentKernel_seq_left_cov_rel`,
  `Papers.«arxiv-2305.09851».laurentKernel_seq_right_cov_rel`,
  `Papers.«arxiv-2305.09851».laurentKernel_seq_cov_rel`,
  `Papers.«arxiv-2305.09851».coeFn_laurentKernel_commutator`: algebraic identities `A * B = 0`,
  `A ^ 2 = 0`, `A * B = δ • (B * A ^ 2)` (including sequence variants), and the explicit
  commutator integral formula.
- `Papers.«arxiv-2305.09851».norm_laurentKernelA_le_of_lt_top`,
  `Papers.«arxiv-2305.09851».norm_laurentKernelA_le_top`,
  `Papers.«arxiv-2305.09851».norm_laurentKernel_commutator_le_of_lt_top`,
  `Papers.«arxiv-2305.09851».norm_laurentKernel_commutator_le_top`: explicit `Lᵖ` and `L^∞`
  operator-norm bounds.
- `Papers.«arxiv-2305.09851».tendsto_laurentKernelA_zero`,
  `Papers.«arxiv-2305.09851».tendsto_laurentKernel_commutator_zero`: operator-norm convergence to
  `0` when `γ n → 0`.
- `Papers.«arxiv-2305.09851».laurentParamSet`, `Papers.«arxiv-2305.09851».laurentKernelAParam`,
  `Papers.«arxiv-2305.09851».laurentKernelBParam`,
  `Papers.«arxiv-2305.09851».tendsto_laurentKernel_commutator_of_lt_top`,
  `Papers.«arxiv-2305.09851».tendsto_laurentKernel_commutator_top`,
  `Papers.«arxiv-2305.09851».tendsto_laurentKernel_commutator_apply_of_lt_top`,
  `Papers.«arxiv-2305.09851».tendsto_laurentKernel_commutator_apply_top`: convergence along
  parameter filters in `laurentParamSet` toward any `u₀ ∈ closure laurentParamSet`, plus boundary
  witness at `(0, 1, 0) ∈ closure laurentParamSet \ laurentParamSet` and a concrete non-vacuity
  witness.

## Source correspondence

- `\label{PropositionExampleLaurentPolyTheoremIntOpRepGenKernLpConvSeqComOp}`
  (`main.tex:2368-2473`, `arXiv:2305.09851v1`): all declarations above.
- Final Remark (`main.tex:2475-2481`):
  `Papers.«arxiv-2305.09851».boundary_mem_closure_laurentParamSet_diff`,
  `Papers.«arxiv-2305.09851».not_memLp_indicator_Ici_zero_inv`,
  `Papers.«arxiv-2305.09851».tendsto_laurentKernel_commutator_boundary_curve`.

## Formalization notes

In `\label{PropositionExampleLaurentPolyTheoremIntOpRepGenKernLpConvSeqComOp}` (`main.tex:2396`,
item 3), `\gamma_n \gamma_{B,2} \alpha^{(1-p)/p}` is a typographic slip for
`\gamma_{A,2} \gamma_{B,2} \alpha^{(1-p)/p}` (as used in the proof at `main.tex:2464`).
-/

public section

namespace Papers.arxiv_2305_09851

open Filter MeasureTheory
open scoped ENNReal Topology

/-! ### Section 1: `Lᵖ` membership and norm bounds for `I_{[α, ∞)}(t) / t` and coefficients -/

private theorem eLpNorm_indicator_Ici_inv_top {α : ℝ} (hα : 0 < α) :
    eLpNorm ((Set.Ici α).indicator (fun t : ℝ ↦ t⁻¹)) ∞ (volume : Measure ℝ) ≤
      ENNReal.ofReal α⁻¹ := by
  have hmeas : AEStronglyMeasurable ((Set.Ici α).indicator (fun t : ℝ ↦ t⁻¹))
      (volume : Measure ℝ) :=
    (measurable_inv.indicator measurableSet_Ici).aestronglyMeasurable
  have hbound : ∀ t : ℝ, ‖(Set.Ici α).indicator (fun t : ℝ ↦ t⁻¹) t‖ ≤ α⁻¹ := by
    intro t
    by_cases ht : t ∈ Set.Ici α
    · rw [Set.indicator_of_mem ht, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.2 (hα.le.trans ht))]
      exact inv_anti₀ hα ht
    · rw [Set.indicator_of_notMem ht, norm_zero]
      exact inv_nonneg.2 hα.le
  refine (eLpNorm_le_of_ae_bound hmeas (.of_forall hbound)).trans_eq ?_
  simp only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul]

private theorem eLpNorm_indicator_Ici_inv_of_lt_top {α : ℝ} {p : ℝ≥0∞} (hα : 0 < α)
    (hp : 1 < p) (hptop : p ≠ ∞) :
    eLpNorm ((Set.Ici α).indicator (fun t : ℝ ↦ t⁻¹)) p (volume : Measure ℝ) =
      ENNReal.ofReal (α ^ ((1 - p.toReal) / p.toReal) / (p.toReal - 1) ^ (1 / p.toReal)) := by
  have hmeas : AEStronglyMeasurable ((Set.Ici α).indicator (fun t : ℝ ↦ t⁻¹))
      (volume : Measure ℝ) :=
    (measurable_inv.indicator measurableSet_Ici).aestronglyMeasurable
  have hp₀ : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hr₁ : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop).2 hp
  have hr₀ : 0 < p.toReal := zero_lt_one.trans hr₁
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hptop hmeas]
  have hfun : (fun t : ℝ ↦ ‖(Set.Ici α).indicator (fun s : ℝ ↦ s⁻¹) t‖ₑ ^ p.toReal) =
      (Set.Ici α).indicator (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-p.toReal))) := by
    ext t
    by_cases ht : t ∈ Set.Ici α
    · have ht₀ : 0 < t := hα.trans_le ht
      rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (inv_nonneg.2 ht₀.le),
        ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 ht₀.le) hr₀.le,
        ← Real.rpow_neg_one, ← Real.rpow_mul ht₀.le, neg_one_mul]
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, eNorm_zero,
        ENNReal.zero_rpow_of_pos hr₀]
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (-p.toReal)) (Set.Ioi α) (volume : Measure ℝ) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hα
  have hnonneg : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Set.Ioi α), 0 ≤ t ^ (-p.toReal) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
      Real.rpow_nonneg (hα.trans ht).le _
  have hlin : ∫⁻ t, (Set.Ici α).indicator (fun s : ℝ ↦ ENNReal.ofReal (s ^ (-p.toReal))) t =
      ENNReal.ofReal (α ^ (1 - p.toReal) / (p.toReal - 1)) := by
    rw [lintegral_indicator measurableSet_Ici, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
      ← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
      integral_Ioi_rpow_of_lt (by linarith) hα]
    rw [show -α ^ (-p.toReal + 1) / (-p.toReal + 1) = α ^ (1 - p.toReal) / (p.toReal - 1) by
      rw [show -p.toReal + 1 = -(p.toReal - 1) by ring, neg_div_neg_eq]
      congr 2; ring]
  rw [hfun, hlin, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  congr 1
  rw [Real.div_rpow (Real.rpow_nonneg hα.le _) (by linarith), ← Real.rpow_mul hα.le,
    mul_one_div]

/-- For `0 < α` and `1 < p ≤ ∞`, `t ↦ I_{[α, ∞)}(t) / t` belongs to `Lᵖ(ℝ, volume)`. -/
theorem memLp_indicator_Ici_inv {α : ℝ} {p : ℝ≥0∞} (hα : 0 < α) (hp : 1 < p) :
    MemLp ((Set.Ici α).indicator (fun t : ℝ ↦ t⁻¹)) p (volume : Measure ℝ) := by
  by_cases hptop : p = ∞
  · subst hptop
    exact (eLpNorm_indicator_Ici_inv_top hα).trans_lt ENNReal.ofReal_lt_top
  · rw [MemLp, eLpNorm_indicator_Ici_inv_of_lt_top hα hp hptop]
    exact ENNReal.ofReal_lt_top

private theorem isFiniteMeasure_restrict_Icc_one_two :
    IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Icc (1 : ℝ) 2)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩

private theorem laurentCoeffA_aestronglyMeasurable (γA₂ : ℝ) :
    AEStronglyMeasurable (fun s : ℝ ↦ γA₂ * (1 - 2 * Real.log 2 / s))
      ((volume : Measure ℝ).restrict (Set.Icc (1 : ℝ) 2)) :=
  (measurable_const.mul
    (measurable_const.sub (measurable_const.div measurable_id))).aestronglyMeasurable

private theorem norm_laurentCoeffA_le (γA₂ : ℝ) {s : ℝ} (hs : s ∈ Set.Icc (1 : ℝ) 2) :
    ‖γA₂ * (1 - 2 * Real.log 2 / s)‖ ≤ |γA₂| * (1 + 2 * Real.log 2) := by
  have hlog : 0 ≤ 2 * Real.log 2 := mul_nonneg zero_le_two (Real.log_nonneg one_le_two)
  have hdiv : 2 * Real.log 2 / s ≤ 2 * Real.log 2 := div_le_self hlog hs.1
  have habs : |1 - 2 * Real.log 2 / s| ≤ 1 + 2 * Real.log 2 := by
    calc |1 - 2 * Real.log 2 / s|
        ≤ |1| + |2 * Real.log 2 / s| := abs_sub 1 (2 * Real.log 2 / s)
      _ = 1 + 2 * Real.log 2 / s := by
          rw [abs_one, abs_of_nonneg (div_nonneg hlog (zero_le_one.trans hs.1))]
      _ ≤ 1 + 2 * Real.log 2 := add_le_add_right hdiv 1
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left habs (abs_nonneg γA₂)

private theorem memLp_laurentCoeffA (γA₂ : ℝ) (q : ℝ≥0∞) :
    MemLp (fun s : ℝ ↦ γA₂ * (1 - 2 * Real.log 2 / s)) q
      ((volume : Measure ℝ).restrict (Set.Icc (1 : ℝ) 2)) :=
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Icc (1 : ℝ) 2)) :=
    isFiniteMeasure_restrict_Icc_one_two
  MemLp.of_bound (laurentCoeffA_aestronglyMeasurable γA₂) (|γA₂| * (1 + 2 * Real.log 2))
    ((ae_restrict_mem measurableSet_Icc).mono fun _ hs ↦ norm_laurentCoeffA_le γA₂ hs)

private theorem eLpNorm_laurentCoeffA_le (γA₂ : ℝ) (q : ℝ≥0∞) :
    eLpNorm (fun s : ℝ ↦ γA₂ * (1 - 2 * Real.log 2 / s)) q
      ((volume : Measure ℝ).restrict (Set.Icc (1 : ℝ) 2)) ≤
      ENNReal.ofReal (|γA₂| * (1 + 2 * Real.log 2)) := by
  refine (eLpNorm_le_of_ae_bound (laurentCoeffA_aestronglyMeasurable γA₂)
    ((ae_restrict_mem measurableSet_Icc).mono fun _ hs ↦ norm_laurentCoeffA_le γA₂ hs)).trans_eq ?_
  rw [Measure.restrict_apply_univ, Real.volume_Icc, show (2 : ℝ) - 1 = 1 by norm_num,
    ENNReal.ofReal_one, ENNReal.one_rpow, one_mul]

private theorem memLp_laurentCoeffB (γB₂ : ℝ) (q : ℝ≥0∞) :
    MemLp (fun _ : ℝ ↦ γB₂) q ((volume : Measure ℝ).restrict (Set.Icc (1 : ℝ) 2)) :=
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Icc (1 : ℝ) 2)) :=
    isFiniteMeasure_restrict_Icc_one_two
  memLp_const γB₂

/-! ### Section 2: Definitions and integral representations of `A` and `B` -/

/-- Bounded linear integral operator `(A x)(t) = ∫ s in [1, 2], I_{[α, ∞)}(t) * (γA₂ / t -
2 * γA₂ * log 2 / (t * s)) * x s` on `Lp ℝ p (volume : Measure ℝ)` (`1 < p ≤ ∞`, `0 < α`). -/
noncomputable def laurentKernelA (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (γA₂ : ℝ)
    {α : ℝ} (hα : 0 < α) : Lp ℝ p (volume : Measure ℝ) →L[ℝ] Lp ℝ p (volume : Measure ℝ) :=
  separableKernelCLM (q := p.conjExponent) measurableSet_Icc
    (fun _ : Unit ↦ memLp_indicator_Ici_inv hα hp)
    (fun _ : Unit ↦ memLp_laurentCoeffA γA₂ p.conjExponent)

/-- Bounded linear integral operator `(B x)(t) = ∫ s in [1, 2], I_{[α, ∞)}(t) * (γB₂ / t) * x s`
on `Lp ℝ p (volume : Measure ℝ)` (`1 < p ≤ ∞`, `0 < α`). -/
noncomputable def laurentKernelB (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (γB₂ : ℝ)
    {α : ℝ} (hα : 0 < α) : Lp ℝ p (volume : Measure ℝ) →L[ℝ] Lp ℝ p (volume : Measure ℝ) :=
  separableKernelCLM (q := p.conjExponent) measurableSet_Icc
    (fun _ : Unit ↦ memLp_indicator_Ici_inv hα hp)
    (fun _ : Unit ↦ memLp_laurentCoeffB γB₂ p.conjExponent)

/-- Almost-everywhere integral formula for `laurentKernelA`. -/
theorem coeFn_laurentKernelA {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (γA₂ : ℝ)
    {α : ℝ} (hα : 0 < α) (x : Lp ℝ p (volume : Measure ℝ)) :
    laurentKernelA p hp γA₂ hα x =ᵐ[volume]
      fun t ↦ ∫ s in Set.Icc (1 : ℝ) 2,
        (Set.Ici α).indicator (fun _ ↦ (1 : ℝ)) t *
          (γA₂ / t - 2 * γA₂ * Real.log 2 / (t * s)) * x s := by
  refine (coeFn_separableKernelCLM measurableSet_Icc
    (fun _ : Unit ↦ memLp_indicator_Ici_inv hα hp)
    (fun _ : Unit ↦ memLp_laurentCoeffA γA₂ p.conjExponent) x).trans (.of_forall fun t ↦ ?_)
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  simp only [Fintype.sum_unique]
  by_cases ht : t ∈ Set.Ici α
  · simp only [Set.indicator_of_mem ht, one_mul, div_eq_mul_inv, mul_inv_rev]; ring
  · simp [Set.indicator_of_notMem ht]

/-- Almost-everywhere integral formula for `laurentKernelB`. -/
theorem coeFn_laurentKernelB {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (γB₂ : ℝ)
    {α : ℝ} (hα : 0 < α) (x : Lp ℝ p (volume : Measure ℝ)) :
    laurentKernelB p hp γB₂ hα x =ᵐ[volume]
      fun t ↦ ∫ s in Set.Icc (1 : ℝ) 2,
        (Set.Ici α).indicator (fun _ ↦ (1 : ℝ)) t * (γB₂ / t) * x s := by
  refine (coeFn_separableKernelCLM measurableSet_Icc
    (fun _ : Unit ↦ memLp_indicator_Ici_inv hα hp)
    (fun _ : Unit ↦ memLp_laurentCoeffB γB₂ p.conjExponent) x).trans (.of_forall fun t ↦ ?_)
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  simp only [Fintype.sum_unique]
  by_cases ht : t ∈ Set.Ici α
  · simp only [Set.indicator_of_mem ht, one_mul, div_eq_mul_inv]; ring
  · simp [Set.indicator_of_notMem ht]

/-! ### Section 3: Key `[1, 2]` pairings and item 1 identities -/

private theorem setIntegral_Icc_one_two_inv :
    ∫ s in Set.Icc (1 : ℝ) 2, s⁻¹ = Real.log 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
    integral_inv_of_pos zero_lt_one zero_lt_two, div_one]

private theorem setIntegral_Icc_one_two_inv_sq :
    ∫ s in Set.Icc (1 : ℝ) 2, (s ^ 2)⁻¹ = 1 / 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
  have hfun : (fun s : ℝ ↦ (s ^ 2)⁻¹) = fun s : ℝ ↦ s ^ (-2 : ℤ) := by
    ext s; simp [zpow_neg]
  rw [hfun, integral_zpow (Or.inr ⟨by norm_num, Set.notMem_uIcc_of_lt zero_lt_one (by norm_num)⟩)]
  norm_num

private theorem integralPairing_coeffA_indicator_Ici_inv (γA₂ : ℝ) {α : ℝ} (hα₁ : α ≤ 1) :
    integralPairing (volume : Measure ℝ) (Set.Icc (1 : ℝ) 2)
      (fun s ↦ γA₂ * (1 - 2 * Real.log 2 / s))
      ((Set.Ici α).indicator (fun t : ℝ ↦ t⁻¹)) = 0 := by
  rw [integralPairing_smul_left]
  have hcongr : integralPairing (volume : Measure ℝ) (Set.Icc (1 : ℝ) 2)
      (fun s ↦ 1 - 2 * Real.log 2 / s) ((Set.Ici α).indicator (fun t : ℝ ↦ t⁻¹)) =
      ∫ s in Set.Icc (1 : ℝ) 2, (s⁻¹ - (2 * Real.log 2) * (s ^ 2)⁻¹) := by
    rw [integralPairing_def]
    refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
    have hsα : s ∈ Set.Ici α := hα₁.trans hs.1
    rw [Set.indicator_of_mem hsα, div_eq_mul_inv]
    ring
  have h1 : IntegrableOn (fun s : ℝ ↦ s⁻¹) (Set.Icc (1 : ℝ) 2) (volume : Measure ℝ) :=
    (continuousOn_inv₀.mono fun (s : ℝ) (hs : s ∈ Set.Icc (1 : ℝ) 2) ↦
      (zero_lt_one.trans_le hs.1).ne').integrableOn_Icc
  have h2 : IntegrableOn (fun s : ℝ ↦ (2 * Real.log 2) * (s ^ 2)⁻¹) (Set.Icc (1 : ℝ) 2)
      (volume : Measure ℝ) :=
    ((continuousOn_pow 2).inv₀ fun (s : ℝ) (hs : s ∈ Set.Icc (1 : ℝ) 2) ↦
      pow_ne_zero 2 (zero_lt_one.trans_le hs.1).ne').integrableOn_Icc.const_mul _
  rw [hcongr, integral_sub h1 h2, integral_const_mul, setIntegral_Icc_one_two_inv,
    setIntegral_Icc_one_two_inv_sq]
  ring

private theorem integralPairing_coeffB_indicator_Ici_inv (γB₂ : ℝ) {α : ℝ} (hα₁ : α ≤ 1) :
    integralPairing (volume : Measure ℝ) (Set.Icc (1 : ℝ) 2) (fun _ : ℝ ↦ γB₂)
      ((Set.Ici α).indicator (fun t : ℝ ↦ t⁻¹)) = γB₂ * Real.log 2 := by
  have hcongr : integralPairing (volume : Measure ℝ) (Set.Icc (1 : ℝ) 2) (fun _ : ℝ ↦ γB₂)
      ((Set.Ici α).indicator (fun t : ℝ ↦ t⁻¹)) =
      ∫ s in Set.Icc (1 : ℝ) 2, γB₂ * s⁻¹ := by
    rw [integralPairing_def]
    refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
    rw [Set.indicator_of_mem (hα₁.trans hs.1)]
  rw [hcongr, integral_const_mul, setIntegral_Icc_one_two_inv]

/-- Orthogonality identity `A * B = 0` when `0 < α ≤ 1`. -/
theorem laurentKernelA_mul_laurentKernelB {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (γA₂ γB₂ : ℝ) {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) :
    laurentKernelA p hp γA₂ hα * laurentKernelB p hp γB₂ hα = 0 := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  rw [zero_apply, laurentKernelA, laurentKernelB, separableKernelCLM_mul_apply]
  simp [integralPairing_coeffA_indicator_Ici_inv γA₂ hα₁]

/-- Nilpotency identity `A ^ 2 = 0` when `0 < α ≤ 1`. -/
theorem laurentKernelA_sq {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (γA₂ : ℝ)
    {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) :
    laurentKernelA p hp γA₂ hα ^ 2 = 0 := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  rw [sq, zero_apply, laurentKernelA, separableKernelCLM_mul_apply]
  simp [integralPairing_coeffA_indicator_Ici_inv γA₂ hα₁]

/-- Exact composition formula `B * A = laurentKernelA p hp (γA₂ * γB₂ * Real.log 2) hα`
when `0 < α ≤ 1`. -/
theorem laurentKernelB_mul_laurentKernelA {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (γA₂ γB₂ : ℝ) {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) :
    laurentKernelB p hp γB₂ hα * laurentKernelA p hp γA₂ hα =
      laurentKernelA p hp (γA₂ * γB₂ * Real.log 2) hα := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  simp only [laurentKernelA, laurentKernelB]
  rw [separableKernelCLM_mul_apply, separableKernelCLM_apply]
  simp only [Fintype.sum_unique, integralPairing_coeffB_indicator_Ici_inv γB₂ hα₁,
    integralPairing_smul_left]
  ring_nf

/-- Monomial covariance commutation relation `A * B = δ • (B * A ^ 2)` for every `δ : ℝ`
when `0 < α ≤ 1` (both sides vanish). -/
theorem laurentKernel_cov_rel {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (γA₂ γB₂ δ : ℝ) {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) :
    laurentKernelA p hp γA₂ hα * laurentKernelB p hp γB₂ hα =
      δ • (laurentKernelB p hp γB₂ hα * laurentKernelA p hp γA₂ hα ^ 2) := by
  rw [laurentKernelA_mul_laurentKernelB hp γA₂ γB₂ hα hα₁,
    laurentKernelA_sq hp γA₂ hα hα₁, mul_zero, smul_zero]

/-- Sequence variant `A_n * B = δ • (B * A_n ^ 2)` for an arbitrary sequence `γ : ℕ → ℝ`. -/
theorem laurentKernel_seq_left_cov_rel {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (γ : ℕ → ℝ) (γB₂ δ : ℝ) {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) (n : ℕ) :
    laurentKernelA p hp (γ n) hα * laurentKernelB p hp γB₂ hα =
      δ • (laurentKernelB p hp γB₂ hα * laurentKernelA p hp (γ n) hα ^ 2) :=
  laurentKernel_cov_rel hp (γ n) γB₂ δ hα hα₁

/-- Sequence variant `A * B_n = δ • (B_n * A ^ 2)` for an arbitrary sequence `β : ℕ → ℝ`. -/
theorem laurentKernel_seq_right_cov_rel {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (γA₂ : ℝ) (β : ℕ → ℝ) (δ : ℝ) {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) (n : ℕ) :
    laurentKernelA p hp γA₂ hα * laurentKernelB p hp (β n) hα =
      δ • (laurentKernelB p hp (β n) hα * laurentKernelA p hp γA₂ hα ^ 2) :=
  laurentKernel_cov_rel hp γA₂ (β n) δ hα hα₁

/-- Joint sequence variant `A_n * B_n = δ • (B_n * A_n ^ 2)` for arbitrary sequences
`γ β : ℕ → ℝ`. -/
theorem laurentKernel_seq_cov_rel {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (γ β : ℕ → ℝ) (δ : ℝ) {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) (n : ℕ) :
    laurentKernelA p hp (γ n) hα * laurentKernelB p hp (β n) hα =
      δ • (laurentKernelB p hp (β n) hα * laurentKernelA p hp (γ n) hα ^ 2) :=
  laurentKernel_cov_rel hp (γ n) (β n) δ hα hα₁

private theorem laurentKernel_commutator_eq_neg_laurentKernelA {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (γA₂ γB₂ : ℝ) {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) :
    laurentKernelA p hp γA₂ hα * laurentKernelB p hp γB₂ hα -
      laurentKernelB p hp γB₂ hα * laurentKernelA p hp γA₂ hα =
      -laurentKernelA p hp (γA₂ * γB₂ * Real.log 2) hα := by
  rw [laurentKernelA_mul_laurentKernelB hp γA₂ γB₂ hα hα₁, zero_sub,
    laurentKernelB_mul_laurentKernelA hp γA₂ γB₂ hα hα₁]

/-- Almost-everywhere integral formula for the commutator `(A * B - B * A) x = -(B * A) x`
when `0 < α ≤ 1`. -/
theorem coeFn_laurentKernel_commutator {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (γA₂ γB₂ : ℝ) {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) (x : Lp ℝ p (volume : Measure ℝ)) :
    (laurentKernelA p hp γA₂ hα * laurentKernelB p hp γB₂ hα -
      laurentKernelB p hp γB₂ hα * laurentKernelA p hp γA₂ hα) x =ᵐ[volume]
      fun t ↦ -(γA₂ * γB₂ * Real.log 2) * ∫ s in Set.Icc (1 : ℝ) 2,
        (Set.Ici α).indicator (fun _ ↦ (1 : ℝ)) t * (1 / t) * (1 - 2 * Real.log 2 / s) * x s := by
  rw [laurentKernel_commutator_eq_neg_laurentKernelA hp γA₂ γB₂ hα hα₁, neg_apply]
  filter_upwards [Lp.coeFn_neg (laurentKernelA p hp (γA₂ * γB₂ * Real.log 2) hα x),
    coeFn_laurentKernelA hp (γA₂ * γB₂ * Real.log 2) hα x] with t hneg hA
  rw [hneg, Pi.neg_apply, hA, ← integral_neg]
  conv_rhs => rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  by_cases ht : t ∈ Set.Ici α
  · simp only [Set.indicator_of_mem ht, one_mul, one_div]
    ring
  · simp [Set.indicator_of_notMem ht]

/-! ### Section 4: Operator-norm bounds and norm convergence (items 2 and 3) -/

/-- Operator-norm bound for `laurentKernelA` when `1 < p < ∞`. -/
theorem norm_laurentKernelA_le_of_lt_top {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hptop : p ≠ ∞) (γA₂ : ℝ) {α : ℝ} (hα : 0 < α) :
    ‖laurentKernelA p hp γA₂ hα‖ ≤
      |γA₂| * (α ^ ((1 - p.toReal) / p.toReal) / (p.toReal - 1) ^ (1 / p.toReal)) *
        (1 + 2 * Real.log 2) := by
  have hr₁ : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop).2 hp
  have hnorm : ‖laurentKernelA p hp γA₂ hα‖ ≤
      (eLpNorm ((Set.Ici α).indicator (fun t : ℝ ↦ t⁻¹)) p (volume : Measure ℝ) *
        eLpNorm (fun s : ℝ ↦ γA₂ * (1 - 2 * Real.log 2 / s)) p.conjExponent
          ((volume : Measure ℝ).restrict (Set.Icc (1 : ℝ) 2))).toReal := by
    rw [laurentKernelA]
    simpa only [Fintype.sum_unique] using norm_separableKernelCLM_le measurableSet_Icc
      (fun _ : Unit ↦ memLp_indicator_Ici_inv hα hp)
      (fun _ : Unit ↦ memLp_laurentCoeffA γA₂ p.conjExponent)
  have hmul : eLpNorm ((Set.Ici α).indicator (fun t : ℝ ↦ t⁻¹)) p (volume : Measure ℝ) *
      eLpNorm (fun s : ℝ ↦ γA₂ * (1 - 2 * Real.log 2 / s)) p.conjExponent
        ((volume : Measure ℝ).restrict (Set.Icc (1 : ℝ) 2)) ≤
      ENNReal.ofReal (|γA₂| * (α ^ ((1 - p.toReal) / p.toReal) /
        (p.toReal - 1) ^ (1 / p.toReal)) * (1 + 2 * Real.log 2)) := by
    rw [eLpNorm_indicator_Ici_inv_of_lt_top hα hp hptop]
    refine (mul_le_mul_right (eLpNorm_laurentCoeffA_le γA₂ p.conjExponent) _).trans_eq ?_
    have h1 : 0 ≤ α ^ ((1 - p.toReal) / p.toReal) / (p.toReal - 1) ^ (1 / p.toReal) :=
      div_nonneg (Real.rpow_nonneg hα.le _) (Real.rpow_nonneg (by linarith) _)
    rw [← ENNReal.ofReal_mul h1]
    congr 1; ring
  refine hnorm.trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hmul).trans_eq ?_)
  have hlog : 0 ≤ 1 + 2 * Real.log 2 := by have := Real.log_nonneg one_le_two; linarith
  exact ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (abs_nonneg γA₂)
    (div_nonneg (Real.rpow_nonneg hα.le _) (Real.rpow_nonneg (by linarith) _))) hlog)

/-- Operator-norm bound for `laurentKernelA` when `p = ∞`. -/
theorem norm_laurentKernelA_le_top (γA₂ : ℝ) {α : ℝ} (hα : 0 < α) :
    ‖laurentKernelA ∞ ENNReal.one_lt_top γA₂ hα‖ ≤ |γA₂| / α * (1 + 2 * Real.log 2) := by
  have hnorm : ‖laurentKernelA ∞ ENNReal.one_lt_top γA₂ hα‖ ≤
      (eLpNorm ((Set.Ici α).indicator (fun t : ℝ ↦ t⁻¹)) ∞ (volume : Measure ℝ) *
        eLpNorm (fun s : ℝ ↦ γA₂ * (1 - 2 * Real.log 2 / s)) (∞ : ℝ≥0∞).conjExponent
          ((volume : Measure ℝ).restrict (Set.Icc (1 : ℝ) 2))).toReal := by
    rw [laurentKernelA]
    simpa only [Fintype.sum_unique] using norm_separableKernelCLM_le measurableSet_Icc
      (fun _ : Unit ↦ memLp_indicator_Ici_inv hα ENNReal.one_lt_top)
      (fun _ : Unit ↦ memLp_laurentCoeffA γA₂ (∞ : ℝ≥0∞).conjExponent)
  have hmul : eLpNorm ((Set.Ici α).indicator (fun t : ℝ ↦ t⁻¹)) ∞ (volume : Measure ℝ) *
      eLpNorm (fun s : ℝ ↦ γA₂ * (1 - 2 * Real.log 2 / s)) (∞ : ℝ≥0∞).conjExponent
        ((volume : Measure ℝ).restrict (Set.Icc (1 : ℝ) 2)) ≤
      ENNReal.ofReal (|γA₂| / α * (1 + 2 * Real.log 2)) := by
    refine (mul_le_mul' (eLpNorm_indicator_Ici_inv_top hα)
      (eLpNorm_laurentCoeffA_le γA₂ _)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hα.le)]
    congr 1; ring
  refine hnorm.trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hmul).trans_eq ?_)
  have hlog : 0 ≤ 1 + 2 * Real.log 2 := by have := Real.log_nonneg one_le_two; linarith
  exact ENNReal.toReal_ofReal (mul_nonneg (div_nonneg (abs_nonneg γA₂) hα.le) hlog)

/-- Operator-norm bound for the commutator `A * B - B * A` when `1 < p < ∞` and `0 < α ≤ 1`. -/
theorem norm_laurentKernel_commutator_le_of_lt_top {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hptop : p ≠ ∞) (γA₂ γB₂ : ℝ) {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) :
    ‖laurentKernelA p hp γA₂ hα * laurentKernelB p hp γB₂ hα -
      laurentKernelB p hp γB₂ hα * laurentKernelA p hp γA₂ hα‖ ≤
      |γA₂ * γB₂ * Real.log 2| *
        (α ^ ((1 - p.toReal) / p.toReal) / (p.toReal - 1) ^ (1 / p.toReal)) *
        (1 + 2 * Real.log 2) := by
  rw [laurentKernel_commutator_eq_neg_laurentKernelA hp γA₂ γB₂ hα hα₁, norm_neg]
  exact norm_laurentKernelA_le_of_lt_top hp hptop (γA₂ * γB₂ * Real.log 2) hα

/-- Operator-norm bound for the commutator `A * B - B * A` when `p = ∞` and `0 < α ≤ 1`. -/
theorem norm_laurentKernel_commutator_le_top (γA₂ γB₂ : ℝ) {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) :
    ‖laurentKernelA ∞ ENNReal.one_lt_top γA₂ hα * laurentKernelB ∞ ENNReal.one_lt_top γB₂ hα -
      laurentKernelB ∞ ENNReal.one_lt_top γB₂ hα * laurentKernelA ∞ ENNReal.one_lt_top γA₂ hα‖ ≤
      |γA₂ * γB₂ * Real.log 2| / α * (1 + 2 * Real.log 2) := by
  rw [laurentKernel_commutator_eq_neg_laurentKernelA ENNReal.one_lt_top γA₂ γB₂ hα hα₁, norm_neg]
  exact norm_laurentKernelA_le_top (γA₂ * γB₂ * Real.log 2) hα

/-- If `γ n → 0`, then `laurentKernelA p hp (γ n) hα → 0` in operator norm for all `1 < p ≤ ∞`. -/
theorem tendsto_laurentKernelA_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    {γ : ℕ → ℝ} (hγ : Tendsto γ atTop (𝓝 0)) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n ↦ laurentKernelA p hp (γ n) hα) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  by_cases hptop : p = ∞
  · subst hptop
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ norm_laurentKernelA_le_top (γ n) hα) ?_
    rw [show (0 : ℝ) = |0| / α * (1 + 2 * Real.log 2) by simp]
    exact (hγ.abs.div_const α).mul_const (1 + 2 * Real.log 2)
  · refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ norm_laurentKernelA_le_of_lt_top hp hptop (γ n) hα) ?_
    rw [show (0 : ℝ) = |0| * (α ^ ((1 - p.toReal) / p.toReal) /
        (p.toReal - 1) ^ (1 / p.toReal)) * (1 + 2 * Real.log 2) by simp]
    exact (hγ.abs.mul_const _).mul_const _

/-- If `γ n → 0`, then the commutators `A_n * B - B * A_n → 0` in operator norm for all
`1 < p ≤ ∞`. -/
theorem tendsto_laurentKernel_commutator_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    {γ : ℕ → ℝ} (hγ : Tendsto γ atTop (𝓝 0)) (γB₂ : ℝ) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n ↦ laurentKernelA p hp (γ n) hα * laurentKernelB p hp γB₂ hα -
      laurentKernelB p hp γB₂ hα * laurentKernelA p hp (γ n) hα) atTop (𝓝 0) :=
  (tendsto_commutator_left_zero_iff_commute
    (tendsto_laurentKernelA_zero hp hγ hα)).2 (by simp)

/-! ### Section 5: Parameter-space commutator convergence (item 3) and boundary remark -/

/-- Parameter domain `Λ = {(γA₂, γB₂, α) ∈ ℝ³ | 0 < α ∧ α ≤ 1}`. -/
@[expose]
def laurentParamSet : Set (ℝ × ℝ × ℝ) :=
  {u | 0 < u.2.2 ∧ u.2.2 ≤ 1}

@[simp]
theorem mem_laurentParamSet_iff {u : ℝ × ℝ × ℝ} :
    u ∈ laurentParamSet ↔ 0 < u.2.2 ∧ u.2.2 ≤ 1 := Iff.rfl

/-- Totalized parameter-dependent operator `A(γA₂, γB₂, α)` on `Lp ℝ p (volume : Measure ℝ)`. -/
@[expose]
noncomputable def laurentKernelAParam (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p)
    (u : ℝ × ℝ × ℝ) : Lp ℝ p (volume : Measure ℝ) →L[ℝ] Lp ℝ p (volume : Measure ℝ) :=
  if h : 0 < u.2.2 then laurentKernelA p hp u.1 h else 0

/-- Totalized parameter-dependent operator `B(γA₂, γB₂, α)` on `Lp ℝ p (volume : Measure ℝ)`. -/
@[expose]
noncomputable def laurentKernelBParam (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p)
    (u : ℝ × ℝ × ℝ) : Lp ℝ p (volume : Measure ℝ) →L[ℝ] Lp ℝ p (volume : Measure ℝ) :=
  if h : 0 < u.2.2 then laurentKernelB p hp u.2.1 h else 0

@[simp]
theorem laurentKernelAParam_of_pos (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p)
    {u : ℝ × ℝ × ℝ} (hu : 0 < u.2.2) :
    laurentKernelAParam p hp u = laurentKernelA p hp u.1 hu :=
  dite_eq_left hu

@[simp]
theorem laurentKernelBParam_of_pos (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p)
    {u : ℝ × ℝ × ℝ} (hu : 0 < u.2.2) :
    laurentKernelBParam p hp u = laurentKernelB p hp u.2.1 hu :=
  dite_eq_left hu

/-- Operator-norm convergence of `A(u) * B(u) - B(u) * A(u)` to `0` along `nhdsWithin u₀ Λ`
when `1 < p < ∞` and `γA₂ * γB₂ * α ^ ((1 - p) / p) → 0` (in particular for
`u₀ ∈ closure laurentParamSet`, where the filter is nontrivial). -/
theorem tendsto_laurentKernel_commutator_of_lt_top {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hptop : p ≠ ∞) {u₀ : ℝ × ℝ × ℝ}
    (hlim : Tendsto (fun u : ℝ × ℝ × ℝ ↦ u.1 * u.2.1 * u.2.2 ^ ((1 - p.toReal) / p.toReal))
      (𝓝[laurentParamSet] u₀) (𝓝 0)) :
    Tendsto (fun u : ℝ × ℝ × ℝ ↦ laurentKernelAParam p hp u * laurentKernelBParam p hp u -
      laurentKernelBParam p hp u * laurentKernelAParam p hp u)
      (𝓝[laurentParamSet] u₀) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let c : ℝ := |Real.log 2| * (1 + 2 * Real.log 2) / (p.toReal - 1) ^ (1 / p.toReal)
  refine squeeze_zero' (g := fun u ↦ |u.1 * u.2.1 * u.2.2 ^ ((1 - p.toReal) / p.toReal)| * c)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_mem_nhdsWithin] with u hu
    rw [mem_laurentParamSet_iff] at hu
    rw [laurentKernelAParam_of_pos p hp hu.1, laurentKernelBParam_of_pos p hp hu.1]
    refine (norm_laurentKernel_commutator_le_of_lt_top hp hptop u.1 u.2.1 hu.1 hu.2).trans_eq ?_
    have hrpow : 0 ≤ u.2.2 ^ ((1 - p.toReal) / p.toReal) := Real.rpow_nonneg hu.1.le _
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hrpow]
    dsimp only [c]; ring
  · rw [show (0 : ℝ) = |0| * c by simp]
    exact hlim.abs.mul_const c

/-- Strong (pointwise `Lᵖ`) convergence `‖(A(u) * B(u) - B(u) * A(u)) x‖ → 0` along
`nhdsWithin u₀ Λ` when `1 < p < ∞` and `γA₂ * γB₂ * α ^ ((1 - p) / p) → 0`. -/
theorem tendsto_laurentKernel_commutator_apply_of_lt_top {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hptop : p ≠ ∞) {u₀ : ℝ × ℝ × ℝ}
    (hlim : Tendsto (fun u : ℝ × ℝ × ℝ ↦ u.1 * u.2.1 * u.2.2 ^ ((1 - p.toReal) / p.toReal))
      (𝓝[laurentParamSet] u₀) (𝓝 0))
    (x : Lp ℝ p (volume : Measure ℝ)) :
    Tendsto (fun u : ℝ × ℝ × ℝ ↦
      ‖(laurentKernelAParam p hp u * laurentKernelBParam p hp u -
        laurentKernelBParam p hp u * laurentKernelAParam p hp u) x‖)
      (𝓝[laurentParamSet] u₀) (𝓝 0) := by
  have hop := tendsto_laurentKernel_commutator_of_lt_top hp hptop hlim
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun u ↦ ContinuousLinearMap.le_opNorm _ x) ?_
  simpa only [zero_mul] using (tendsto_zero_iff_norm_tendsto_zero.1 hop).mul_const ‖x‖

/-- Operator-norm convergence of `A(u) * B(u) - B(u) * A(u)` to `0` along `nhdsWithin u₀ Λ`
when `p = ∞` and `γA₂ * γB₂ / α → 0`. -/
theorem tendsto_laurentKernel_commutator_top {u₀ : ℝ × ℝ × ℝ}
    (hlim : Tendsto (fun u : ℝ × ℝ × ℝ ↦ u.1 * u.2.1 / u.2.2) (𝓝[laurentParamSet] u₀) (𝓝 0)) :
    Tendsto (fun u : ℝ × ℝ × ℝ ↦
      laurentKernelAParam ∞ ENNReal.one_lt_top u * laurentKernelBParam ∞ ENNReal.one_lt_top u -
      laurentKernelBParam ∞ ENNReal.one_lt_top u * laurentKernelAParam ∞ ENNReal.one_lt_top u)
      (𝓝[laurentParamSet] u₀) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let c : ℝ := |Real.log 2| * (1 + 2 * Real.log 2)
  refine squeeze_zero' (g := fun u ↦ |u.1 * u.2.1 / u.2.2| * c)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_mem_nhdsWithin] with u hu
    rw [mem_laurentParamSet_iff] at hu
    rw [laurentKernelAParam_of_pos ∞ ENNReal.one_lt_top hu.1,
      laurentKernelBParam_of_pos ∞ ENNReal.one_lt_top hu.1]
    refine (norm_laurentKernel_commutator_le_top u.1 u.2.1 hu.1 hu.2).trans_eq ?_
    rw [abs_mul, abs_div, abs_of_pos hu.1]
    dsimp only [c]; ring
  · rw [show (0 : ℝ) = |0| * c by simp]
    exact hlim.abs.mul_const c

/-- Strong (pointwise `L^∞`) convergence `‖(A(u) * B(u) - B(u) * A(u)) x‖ → 0` along
`nhdsWithin u₀ Λ` when `p = ∞` and `γA₂ * γB₂ / α → 0`. -/
theorem tendsto_laurentKernel_commutator_apply_top {u₀ : ℝ × ℝ × ℝ}
    (hlim : Tendsto (fun u : ℝ × ℝ × ℝ ↦ u.1 * u.2.1 / u.2.2) (𝓝[laurentParamSet] u₀) (𝓝 0))
    (x : Lp ℝ ∞ (volume : Measure ℝ)) :
    Tendsto (fun u : ℝ × ℝ × ℝ ↦
      ‖(laurentKernelAParam ∞ ENNReal.one_lt_top u * laurentKernelBParam ∞ ENNReal.one_lt_top u -
        laurentKernelBParam ∞ ENNReal.one_lt_top u * laurentKernelAParam ∞ ENNReal.one_lt_top u) x‖)
      (𝓝[laurentParamSet] u₀) (𝓝 0) := by
  have hop := tendsto_laurentKernel_commutator_top hlim
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun u ↦ ContinuousLinearMap.le_opNorm _ x) ?_
  simpa only [zero_mul] using (tendsto_zero_iff_norm_tendsto_zero.1 hop).mul_const ‖x‖

/-- The boundary point `(0, 1, 0)` lies in `closure laurentParamSet \ laurentParamSet`. -/
theorem boundary_mem_closure_laurentParamSet_diff :
    ((0 : ℝ), (1 : ℝ), (0 : ℝ)) ∈ closure laurentParamSet \ laurentParamSet := by
  refine ⟨mem_closure_iff_seq_limit.2 ⟨fun n ↦ (0, 1, 1 / ((n : ℝ) + 1)), fun n ↦ ?_, ?_⟩, ?_⟩
  · simp only [mem_laurentParamSet_iff]
    exact ⟨by positivity,
      div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1) |>.2
        (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  · rw [nhds_prod_eq, nhds_prod_eq]
    refine Tendsto.prodMk tendsto_const_nhds (Tendsto.prodMk tendsto_const_nhds ?_)
    exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  · simp [laurentParamSet]

/-- At the boundary `α = 0`, `t ↦ I_{[0, ∞)}(t) / t` fails to belong to `Lᵖ(ℝ, volume)` for
every `1 < p ≤ ∞`, illustrating why the individual operators need not exist at `cl(Λ) \ Λ`. -/
theorem not_memLp_indicator_Ici_zero_inv {p : ℝ≥0∞} (hp : 1 < p) :
    ¬ MemLp ((Set.Ici (0 : ℝ)).indicator (fun t : ℝ ↦ t⁻¹)) p (volume : Measure ℝ) := by
  intro hmem
  by_cases hptop : p = ∞
  · subst hptop
    have hlt := hmem.eLpNorm_lt_top
    rw [eLpNorm_exponent_top hmem.aestronglyMeasurable] at hlt
    let C : ℝ := (eLpNormEssSup ((Set.Ici (0 : ℝ)).indicator (fun t : ℝ ↦ t⁻¹))
      (volume : Measure ℝ)).toReal + 1
    have hltC : eLpNormEssSup ((Set.Ici (0 : ℝ)).indicator (fun t : ℝ ↦ t⁻¹))
        (volume : Measure ℝ) < ENNReal.ofReal C := by
      rw [← ENNReal.ofReal_toReal hlt.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (lt_add_one _)
    have hsub : Set.Ioo (0 : ℝ) (C + 1)⁻¹ ⊆
        {t : ℝ | ¬ ‖(Set.Ici (0 : ℝ)).indicator (fun s : ℝ ↦ s⁻¹) t‖ₑ ≤
          eLpNormEssSup ((Set.Ici (0 : ℝ)).indicator (fun s : ℝ ↦ s⁻¹))
            (volume : Measure ℝ)} := by
      intro t ht hle
      have hgt : ENNReal.ofReal C < ‖(Set.Ici (0 : ℝ)).indicator (fun s : ℝ ↦ s⁻¹) t‖ₑ := by
        rw [Set.indicator_of_mem ht.1.le, Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg (inv_nonneg.2 ht.1.le)]
        refine (ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 ht.1)).2 ?_
        have hlt_inv : C + 1 < t⁻¹ := (lt_inv_comm₀ ht.1 (by positivity)).1 ht.2
        linarith
      exact not_le_of_gt (hltC.trans hgt) hle
    have hzero : (volume : Measure ℝ) (Set.Ioo (0 : ℝ) (C + 1)⁻¹) = 0 :=
      measure_mono_null hsub (ae_iff.1 ae_le_eLpNormEssSup)
    have hpos : (volume : Measure ℝ) (Set.Ioo (0 : ℝ) (C + 1)⁻¹) ≠ 0 := by
      rw [Real.volume_Ioo, sub_zero]
      exact (ENNReal.ofReal_pos.2 (inv_pos.2 (by positivity))).ne'
    exact hpos hzero
  · have hp₀ : p ≠ 0 := (zero_lt_one.trans hp).ne'
    have hr₁ : 1 < p.toReal := by
      simpa only [ENNReal.toReal_one] using
        (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop).2 hp
    have hint : IntegrableOn (fun t : ℝ ↦ t ^ (-p.toReal)) (Set.Ioo (0 : ℝ) 1)
        (volume : Measure ℝ) := by
      refine (hmem.integrable_norm_rpow hp₀ hptop).integrableOn.congr_fun ?_ measurableSet_Ioo
      intro t ht
      dsimp only
      rw [Set.indicator_of_mem ht.1.le, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 ht.1.le),
        ← Real.rpow_neg_one, ← Real.rpow_mul ht.1.le, neg_one_mul]
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one] at hint
    linarith

/-- Along the boundary curve `α ↦ (α ^ 2, 1, α)` in `laurentParamSet` approaching
`(0, 1, 0) ∈ closure laurentParamSet \ laurentParamSet`, the commutator converges to `0` in
operator norm for all `1 < p ≤ ∞`. -/
theorem tendsto_laurentKernel_commutator_boundary_curve {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) :
    Tendsto (fun α : ℝ ↦
      laurentKernelAParam p hp (α ^ 2, 1, α) * laurentKernelBParam p hp (α ^ 2, 1, α) -
      laurentKernelBParam p hp (α ^ 2, 1, α) * laurentKernelAParam p hp (α ^ 2, 1, α))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hIoc : ∀ᶠ α in 𝓝[>] (0 : ℝ), α ∈ Set.Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
  by_cases hptop : p = ∞
  · subst hptop
    let c : ℝ := |Real.log 2| * (1 + 2 * Real.log 2)
    refine squeeze_zero' (g := fun α : ℝ ↦ α * c) (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hIoc.mono fun α hα ↦ ?_) ?_
    · rw [laurentKernelAParam_of_pos ∞ ENNReal.one_lt_top (u := (α ^ 2, 1, α)) hα.1,
        laurentKernelBParam_of_pos ∞ ENNReal.one_lt_top (u := (α ^ 2, 1, α)) hα.1]
      refine (norm_laurentKernel_commutator_le_top (α ^ 2) 1 hα.1 hα.2).trans_eq ?_
      rw [mul_one, abs_mul, abs_pow, abs_of_pos hα.1, pow_two]
      dsimp only [c]; field_simp [hα.1.ne']
    · simpa only [id_eq, zero_mul] using
        (tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id (x := (0 : ℝ)))).mul_const c
  · have hp₀ : (0 : ℝ) < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hptop
    have hexp : 0 < 1 + 1 / p.toReal := by positivity
    let c : ℝ := |Real.log 2| * (1 + 2 * Real.log 2) / (p.toReal - 1) ^ (1 / p.toReal)
    refine squeeze_zero' (g := fun α : ℝ ↦ α ^ (1 + 1 / p.toReal) * c)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (hIoc.mono fun α hα ↦ ?_) ?_
    · rw [laurentKernelAParam_of_pos p hp (u := (α ^ 2, 1, α)) hα.1,
        laurentKernelBParam_of_pos p hp (u := (α ^ 2, 1, α)) hα.1]
      refine (norm_laurentKernel_commutator_le_of_lt_top hp hptop (α ^ 2) 1 hα.1 hα.2).trans_eq ?_
      rw [mul_one, abs_mul, abs_pow, abs_of_pos hα.1, ← Real.rpow_natCast α 2, Nat.cast_ofNat]
      have hr : α ^ (2 : ℝ) * α ^ ((1 - p.toReal) / p.toReal) = α ^ (1 + 1 / p.toReal) := by
        rw [← Real.rpow_add hα.1]; congr 1; field_simp; ring
      dsimp only [c]; rw [← hr]; ring
    · have htend : Tendsto (fun α : ℝ ↦ α ^ (1 + 1 / p.toReal)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa only [Real.zero_rpow hexp.ne'] using
          ((Real.continuous_rpow_const hexp.le).continuousAt (x := (0 : ℝ))).tendsto.mono_left
            nhdsWithin_le_nhds
      simpa only [zero_mul] using htend.mul_const c

/-! ### Section 6: Concrete non-vacuity witness (`γA₂ = 1, γB₂ = 1, α = 1, p = 2`) -/

private theorem laurentKernelA_ne_zero_of_ne_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    {γ : ℝ} (hγ : γ ≠ 0) {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) :
    laurentKernelA p hp γ hα ≠ 0 := by
  intro hzero
  rw [laurentKernelA, separableKernelCLM_eq_zero_iff_ae_prod] at hzero
  let S : Set (ℝ × ℝ) := Set.Icc (1 : ℝ) 2 ×ˢ (Set.Icc (1 : ℝ) 2 \ {2 * Real.log 2})
  have hS_pos : (volume : Measure ℝ).prod
      ((volume : Measure ℝ).restrict (Set.Icc (1 : ℝ) 2)) S ≠ 0 := by
    rw [Measure.prod_prod, Real.volume_Icc, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.ofReal_one,
      one_mul, Measure.restrict_apply₀
        (measurableSet_Icc.diff (measurableSet_singleton _)).nullMeasurableSet,
      Set.inter_eq_left.2 Set.sdiff_subset, measure_sdiff_null Real.volume_singleton,
      Real.volume_Icc, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.ofReal_one]
    exact one_ne_zero
  have hS_zero : (volume : Measure ℝ).prod
      ((volume : Measure ℝ).restrict (Set.Icc (1 : ℝ) 2)) S = 0 := by
    refine measure_mono_null (fun z hz ↦ ?_) (ae_iff.1 hzero)
    rcases hz with ⟨hz1, hz2, hz2_ne⟩
    simp only [Set.mem_ofPred_eq, Fintype.sum_unique]
    have h1 : (Set.Ici α).indicator (fun t : ℝ ↦ t⁻¹) z.1 ≠ 0 := by
      rw [Set.indicator_of_mem (hα₁.trans hz1.1)]
      exact inv_ne_zero (zero_lt_one.trans_le hz1.1).ne'
    have h2 : γ * (1 - 2 * Real.log 2 / z.2) ≠ 0 := by
      refine mul_ne_zero hγ fun hsub ↦ hz2_ne ?_
      have hz2_pos : 0 < z.2 := zero_lt_one.trans_le hz2.1
      rw [sub_eq_zero] at hsub
      exact (one_mul z.2).symm.trans ((eq_div_iff hz2_pos.ne').1 hsub)
    exact mul_ne_zero h1 h2
  exact hS_pos hS_zero

/-- Non-vacuity witness at `γA₂ = 1`, `γB₂ = 1`, `α = 1`, `p = 2`: `A ≠ 0`, `B ≠ 0`,
`A * B = δ • (B * A ^ 2)`, and `A * B ≠ B * A`. -/
theorem laurentKernel_nonvacuous_witness (δ : ℝ) :
    let A := laurentKernelA (2 : ℝ≥0∞) (by norm_num) 1 zero_lt_one
    let B := laurentKernelB (2 : ℝ≥0∞) (by norm_num) 1 zero_lt_one
    A ≠ 0 ∧ B ≠ 0 ∧ A * B = δ • (B * A ^ 2) ∧ A * B ≠ B * A := by
  intro A B
  have hAB_ne : A * B ≠ B * A := by
    intro heq
    have hBA0 : B * A = 0 := by
      rw [laurentKernelA_mul_laurentKernelB (by norm_num) 1 1 zero_lt_one le_rfl] at heq
      exact heq.symm
    rw [laurentKernelB_mul_laurentKernelA (by norm_num) 1 1 zero_lt_one le_rfl] at hBA0
    have hlog : 1 * 1 * Real.log 2 ≠ 0 := by
      simpa only [one_mul] using (Real.log_pos one_lt_two).ne'
    exact laurentKernelA_ne_zero_of_ne_zero (by norm_num) hlog zero_lt_one le_rfl hBA0
  refine ⟨laurentKernelA_ne_zero_of_ne_zero (by norm_num) one_ne_zero zero_lt_one le_rfl, ?_,
    laurentKernel_cov_rel (by norm_num) 1 1 δ zero_lt_one le_rfl, hAB_ne⟩
  intro hB0; apply hAB_ne; simp [hB0]

end Papers.arxiv_2305_09851
