/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Dolce, "A note on some Diophantine
   inequalities over adelic curves", arXiv:2308.02998v1, https://arxiv.org/abs/2308.02998.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.AdelicCurve.Basic

/-!
# Diophantine Inequalities over Adelic Curves: System Definitions and Preliminaries

This module formalizes Section 1 (the Diophantine inequality system `(1)`, solution sets,
logarithmic height thresholds, automatic integrability of the exponent function `θ`, and the
derivation of the modified Roth inequality `(2)`) and Section 2 (adelic curve preliminaries,
the integral Liouville inequality, Northcott's property, and the canonical number-field and
rational function-field examples) of Paolo Dolce, *A note on some Diophantine inequalities over
adelic curves* (`Dioph_Inequalities.tex`).

## Main declarations

* `Papers.arxiv_2308_02998.IsApproxSol`: predicate that `β ∈ K \ {0}` satisfies the Diophantine
  inequality system `|β - α i|_ω ≤ (A * H(β)) ^ (-θ ω)` for all `i : Fin n` and `ω ∈ S`.
* `Papers.arxiv_2308_02998.approxSolSet`, `Papers.arxiv_2308_02998.bigApproxSolSet`: the full
  solution set of system `(1)` and the subset of solutions with `L ≤ X.logHeight β`.
* `Papers.arxiv_2308_02998.mainThreshold`, `Papers.arxiv_2308_02998.sharpGap1Threshold`: the
  logarithmic height thresholds governing large solutions in the main finiteness theorem and the
  first gap principle, together with `Papers.arxiv_2308_02998.mainThreshold_nonpos_of_le_one`.
* `Papers.arxiv_2308_02998.integrableOn_of_isApproxSol`: automatic `L¹(S, μ)` integrability of a
  nonnegative `μ|_S`-a.e. measurable exponent function `θ` in the presence of a single solution
  `β` with `0 < log A + h(β)` and `∃ i, β ≠ α i`.
* `Papers.arxiv_2308_02998.integral_div_le_neg_integral_of_isApproxSol`,
  `Papers.arxiv_2308_02998.integral_div_le_neg_integral_of_isApproxSol'`: derivation of the
  modified Roth inequality `(2)` along any measurable selector `choice : Ω → Fin n`.
* `Papers.arxiv_2308_02998.integral_liouville_inequality`: integral Liouville inequality over a
  proper normalized adelic curve.
* `Papers.arxiv_2308_02998.example_numberField_adelicCurve`,
  `Papers.arxiv_2308_02998.example_numberField_adelicCurve_rat`,
  `Papers.arxiv_2308_02998.example_ratFunc_adelicCurve`: canonical adelic curves of number fields
  (proper, normalized, satisfying Northcott's property, with counting measure over `ℚ`) and
  rational function fields over infinite fields (proper, normalized, nonarchimedean, and failing
  Northcott's property).
* `Papers.arxiv_2308_02998.exists_mem_bigApproxSolSet_rat`: concrete non-vacuity witness on
  `NumberField.adelicCurve ℚ` simultaneously inhabiting system `(1)` and all standing hypotheses.

## Source correspondence

* `Dioph_Inequalities.tex`:
  * Eq. (1): `Papers.arxiv_2308_02998.IsApproxSol`,
    `Papers.arxiv_2308_02998.approxSolSet`, `Papers.arxiv_2308_02998.bigApproxSolSet`,
    `Papers.arxiv_2308_02998.mainThreshold`, `Papers.arxiv_2308_02998.sharpGap1Threshold`,
    `Papers.arxiv_2308_02998.mainThreshold_nonpos_of_le_one`,
    `Papers.arxiv_2308_02998.bigApproxSolSet_mainThreshold_eq_approxSolSet_of_le_one`,
    `Papers.arxiv_2308_02998.integrableOn_of_isApproxSol`,
    `Papers.arxiv_2308_02998.exists_mem_bigApproxSolSet_rat`.
  * Eq. (2):
    `Papers.arxiv_2308_02998.integrable_log_absVal_sub_choice`,
    `Papers.arxiv_2308_02998.integrableOn_log_absVal_sub_choice`,
    `Papers.arxiv_2308_02998.integral_div_le_neg_integral_of_isApproxSol`,
    `Papers.arxiv_2308_02998.integral_div_le_neg_integral_of_isApproxSol'`.
  * Section 2, Definitions 2.1–2.2, Eq. (3), Definition 2.6: `AdelicCurve`,
    `AdelicCurve.archSet`, `AdelicCurve.nonarchSet`, `AdelicCurve.archExponent`,
    `AdelicCurve.IsProper`, `AdelicCurve.logHeight`, `AdelicCurve.mulHeight`,
    `AdelicCurve.IsNormalized`.
  * Example 2.3 and Example 2.5 (`d = 1`):
    `Papers.arxiv_2308_02998.example_numberField_adelicCurve`,
    `Papers.arxiv_2308_02998.example_numberField_adelicCurve_rat`,
    `Papers.arxiv_2308_02998.example_ratFunc_adelicCurve`.
  * Proposition 2.7: `Papers.arxiv_2308_02998.integral_liouville_inequality`.
  * Definition 2.8: `AdelicCurve.HasNorthcott`,
    `Papers.arxiv_2308_02998.example_numberField_adelicCurve`,
    `Papers.arxiv_2308_02998.example_ratFunc_adelicCurve`.

## Formalization notes

* In Section 2 (Definition 2.6), the displayed definition of the logarithmic height writes
  `\int_S \log^+ |\beta|_\omega \, d\mu(\omega)` in place of
  `\int_\Omega \log^+ |\beta|_\omega \, d\mu(\omega)` (integration over the full parameter space
  `\Omega`, as used throughout the paper and formalized in `AdelicCurve.logHeight`).
* In Proposition 2.7, `\alpha \ne \beta` is required so that `\alpha - \beta \ne 0` and
  `\omega \mapsto \log |\alpha - \beta|_\omega` is integrable (matching `[dz, Proposition 1.13]`).
* In Definition 2.8, `\{\alpha \in \mathbb{K} : h(a)\} \le C` has a typographical brace and
  variable placement for `\{\alpha \in \mathbb{K} : h(\alpha) \le C\}` (formalized in
  `AdelicCurve.HasNorthcott`).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_2308_02998

/-! ### System `(1)`, solution sets, and logarithmic height thresholds -/

section SystemDefs

variable {K Ω : Type*} [Field K] [MeasurableSpace Ω]

/-- An element `β : K` is an **approximate solution** of the Diophantine inequality system `(1)`
on an adelic curve `X` relative to centers `α : Fin n → K`, scale `A : ℝ`, place subset
`S : Set Ω`, and exponent function `θ : Ω → ℝ` if `β ≠ 0` and
`X.absVal ω (β - α i) ≤ (A * X.mulHeight β) ^ (-θ ω)` for all `i : Fin n` and `ω ∈ S`. -/
@[expose] def IsApproxSol (X : AdelicCurve K Ω) {n : ℕ} (α : Fin n → K) (A : ℝ) (S : Set Ω)
    (θ : Ω → ℝ) (β : K) : Prop :=
  β ≠ 0 ∧ ∀ (i : Fin n), ∀ ω ∈ S, X.absVal ω (β - α i) ≤ (A * X.mulHeight β) ^ (-θ ω)

/-- Propositional defining equation of `Papers.arxiv_2308_02998.IsApproxSol`. -/
theorem isApproxSol_def (X : AdelicCurve K Ω) {n : ℕ} (α : Fin n → K) (A : ℝ) (S : Set Ω)
    (θ : Ω → ℝ) (β : K) :
    IsApproxSol X α A S θ β =
      (β ≠ 0 ∧ ∀ (i : Fin n), ∀ ω ∈ S, X.absVal ω (β - α i) ≤ (A * X.mulHeight β) ^ (-θ ω)) :=
  rfl

/-- Logical characterization of `Papers.arxiv_2308_02998.IsApproxSol`. -/
@[simp, grind =]
theorem isApproxSol_iff (X : AdelicCurve K Ω) {n : ℕ} (α : Fin n → K) (A : ℝ) (S : Set Ω)
    (θ : Ω → ℝ) (β : K) :
    IsApproxSol X α A S θ β ↔
      β ≠ 0 ∧ ∀ (i : Fin n), ∀ ω ∈ S, X.absVal ω (β - α i) ≤ (A * X.mulHeight β) ^ (-θ ω) :=
  Iff.rfl

/-- Every solution of system `(1)` is nonzero. -/
theorem IsApproxSol.ne_zero {X : AdelicCurve K Ω} {n : ℕ} {α : Fin n → K} {A : ℝ}
    {S : Set Ω} {θ : Ω → ℝ} {β : K} (hβ : IsApproxSol X α A S θ β) : β ≠ 0 :=
  hβ.1

/-- Pointwise absolute-value bound for a solution of system `(1)`. -/
theorem IsApproxSol.absVal_sub_le {X : AdelicCurve K Ω} {n : ℕ} {α : Fin n → K} {A : ℝ}
    {S : Set Ω} {θ : Ω → ℝ} {β : K} (hβ : IsApproxSol X α A S θ β) (i : Fin n) {ω : Ω}
    (hω : ω ∈ S) :
    X.absVal ω (β - α i) ≤ (A * X.mulHeight β) ^ (-θ ω) :=
  hβ.2 i ω hω

/-- Restricting the place set `S` preserves solutions of system `(1)`. -/
theorem IsApproxSol.mono_set {X : AdelicCurve K Ω} {n : ℕ} {α : Fin n → K} {A : ℝ}
    {S₁ S₂ : Set Ω} {θ : Ω → ℝ} {β : K} (hβ : IsApproxSol X α A S₂ θ β) (hsub : S₁ ⊆ S₂) :
    IsApproxSol X α A S₁ θ β :=
  ⟨hβ.1, fun i ω hω ↦ hβ.2 i ω (hsub hω)⟩

/-- Pointwise logarithmic form of system `(1)` at a place `ω ∈ S` and center `α i ≠ β` when
`0 < A`: `Real.log (X.absVal ω (β - α i)) ≤ -θ ω * (Real.log A + X.logHeight β)`. -/
theorem IsApproxSol.log_absVal_sub_le {X : AdelicCurve K Ω} {n : ℕ} {α : Fin n → K} {A : ℝ}
    {S : Set Ω} {θ : Ω → ℝ} {β : K} (hβ : IsApproxSol X α A S θ β) (hA : 0 < A) {i : Fin n}
    (hβi : β ≠ α i) {ω : Ω} (hω : ω ∈ S) :
    Real.log (X.absVal ω (β - α i)) ≤ -θ ω * (Real.log A + X.logHeight β) := by
  have hpos_sub : 0 < X.absVal ω (β - α i) := (X.absVal ω).pos (sub_ne_zero.mpr hβi)
  have hH_pos : 0 < X.mulHeight β := X.mulHeight_pos β
  have hAH_pos : 0 < A * X.mulHeight β := mul_pos hA hH_pos
  calc
    Real.log (X.absVal ω (β - α i))
      ≤ Real.log ((A * X.mulHeight β) ^ (-θ ω)) := Real.log_le_log hpos_sub (hβ.absVal_sub_le i hω)
    _ = -θ ω * Real.log (A * X.mulHeight β) := Real.log_rpow hAH_pos (-θ ω)
    _ = -θ ω * (Real.log A + X.logHeight β) := by
      rw [Real.log_mul hA.ne' hH_pos.ne', X.log_mulHeight]

/-- The set of all solutions `β : K` to the Diophantine inequality system `(1)`. -/
@[expose] def approxSolSet (X : AdelicCurve K Ω) {n : ℕ} (α : Fin n → K) (A : ℝ) (S : Set Ω)
    (θ : Ω → ℝ) : Set K :=
  {β : K | IsApproxSol X α A S θ β}

/-- Set-comprehension defining equation of `Papers.arxiv_2308_02998.approxSolSet`. -/
theorem approxSolSet_def (X : AdelicCurve K Ω) {n : ℕ} (α : Fin n → K) (A : ℝ) (S : Set Ω)
    (θ : Ω → ℝ) :
    approxSolSet X α A S θ = {β : K | IsApproxSol X α A S θ β} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2308_02998.approxSolSet`. -/
@[simp, grind =]
theorem mem_approxSolSet_iff (X : AdelicCurve K Ω) {n : ℕ} (α : Fin n → K) (A : ℝ) (S : Set Ω)
    (θ : Ω → ℝ) {β : K} :
    β ∈ approxSolSet X α A S θ ↔ IsApproxSol X α A S θ β :=
  Iff.rfl

/-- The set of solutions `β : K` to system `(1)` whose logarithmic height is at least `L`. -/
@[expose] def bigApproxSolSet (X : AdelicCurve K Ω) {n : ℕ} (α : Fin n → K) (A : ℝ) (S : Set Ω)
    (θ : Ω → ℝ) (L : ℝ) : Set K :=
  {β : K | IsApproxSol X α A S θ β ∧ L ≤ X.logHeight β}

/-- Set-comprehension defining equation of `Papers.arxiv_2308_02998.bigApproxSolSet`. -/
theorem bigApproxSolSet_def (X : AdelicCurve K Ω) {n : ℕ} (α : Fin n → K) (A : ℝ) (S : Set Ω)
    (θ : Ω → ℝ) (L : ℝ) :
    bigApproxSolSet X α A S θ L = {β : K | IsApproxSol X α A S θ β ∧ L ≤ X.logHeight β} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2308_02998.bigApproxSolSet`. -/
@[simp, grind =]
theorem mem_bigApproxSolSet_iff (X : AdelicCurve K Ω) {n : ℕ} (α : Fin n → K) (A : ℝ) (S : Set Ω)
    (θ : Ω → ℝ) (L : ℝ) {β : K} :
    β ∈ bigApproxSolSet X α A S θ L ↔ IsApproxSol X α A S θ β ∧ L ≤ X.logHeight β :=
  Iff.rfl

/-- Every large-height solution of system `(1)` belongs to `approxSolSet`. -/
theorem bigApproxSolSet_subset_approxSolSet (X : AdelicCurve K Ω) {n : ℕ} (α : Fin n → K)
    (A : ℝ) (S : Set Ω) (θ : Ω → ℝ) (L : ℝ) :
    bigApproxSolSet X α A S θ L ⊆ approxSolSet X α A S θ :=
  fun _ h ↦ h.1

/-- Antitonicity of `bigApproxSolSet` in the logarithmic height threshold `L`. -/
theorem bigApproxSolSet_anti (X : AdelicCurve K Ω) {n : ℕ} (α : Fin n → K) (A : ℝ) (S : Set Ω)
    (θ : Ω → ℝ) {L₁ L₂ : ℝ} (hL : L₁ ≤ L₂) :
    bigApproxSolSet X α A S θ L₂ ⊆ bigApproxSolSet X α A S θ L₁ :=
  fun _ h ↦ ⟨h.1, hL.trans h.2⟩

/-- When the height threshold `L` is nonpositive, `bigApproxSolSet` coincides with the full
solution set `approxSolSet` since logarithmic heights are nonnegative. -/
theorem bigApproxSolSet_eq_approxSolSet_of_nonpos (X : AdelicCurve K Ω) {n : ℕ} (α : Fin n → K)
    (A : ℝ) (S : Set Ω) (θ : Ω → ℝ) {L : ℝ} (hL : L ≤ 0) :
    bigApproxSolSet X α A S θ L = approxSolSet X α A S θ := by
  ext β
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hL.trans (X.logHeight_nonneg β)⟩⟩

/-- The logarithmic height lower-bound threshold displayed in the paper's main theorem:
`max (Real.log A) (2 * Real.log A + (4 * Real.log A - 2 * X.logHeight 2 - Real.log 4) / ε)`. -/
@[expose] noncomputable def mainThreshold (X : AdelicCurve K Ω) (A ε : ℝ) : ℝ :=
  max (Real.log A) (2 * Real.log A + (4 * Real.log A - 2 * X.logHeight (2 : K) - Real.log 4) / ε)

/-- Defining equation of `Papers.arxiv_2308_02998.mainThreshold`. -/
theorem mainThreshold_def (X : AdelicCurve K Ω) (A ε : ℝ) :
    mainThreshold X A ε =
      max (Real.log A)
        (2 * Real.log A + (4 * Real.log A - 2 * X.logHeight (2 : K) - Real.log 4) / ε) :=
  rfl

/-- The sharp logarithmic height threshold for the first gap principle:
`-2 * Real.log A + (2 * X.logHeight 2 + Real.log 4 - 4 * Real.log A) / ε`. -/
@[expose] noncomputable def sharpGap1Threshold (X : AdelicCurve K Ω) (A ε : ℝ) : ℝ :=
  -2 * Real.log A + (2 * X.logHeight (2 : K) + Real.log 4 - 4 * Real.log A) / ε

/-- Defining equation of `Papers.arxiv_2308_02998.sharpGap1Threshold`. -/
theorem sharpGap1Threshold_def (X : AdelicCurve K Ω) (A ε : ℝ) :
    sharpGap1Threshold X A ε =
      -2 * Real.log A + (2 * X.logHeight (2 : K) + Real.log 4 - 4 * Real.log A) / ε :=
  rfl

/-- `Real.log A` is bounded above by `mainThreshold X A ε`. -/
theorem log_le_mainThreshold (X : AdelicCurve K Ω) (A ε : ℝ) :
    Real.log A ≤ mainThreshold X A ε :=
  le_max_left _ _

/-- Algebraic relation between `mainThreshold` and `sharpGap1Threshold`. -/
theorem mainThreshold_eq_max_neg_sharpGap1Threshold (X : AdelicCurve K Ω) (A ε : ℝ) :
    mainThreshold X A ε = max (Real.log A) (-sharpGap1Threshold X A ε) := by
  rw [mainThreshold_def, sharpGap1Threshold_def]
  congr 1
  ring

/-- When `0 < A ≤ 1` and `0 < ε`, the paper's `mainThreshold X A ε` is nonpositive. -/
theorem mainThreshold_nonpos_of_le_one (X : AdelicCurve K Ω) {A ε : ℝ} (hA : 0 < A) (hA1 : A ≤ 1)
    (hε : 0 < ε) :
    mainThreshold X A ε ≤ 0 := by
  rw [mainThreshold_def, max_le_iff]
  have hlogA : Real.log A ≤ 0 := Real.log_nonpos hA.le hA1
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hh2 : 0 ≤ X.logHeight (2 : K) := X.logHeight_nonneg (2 : K)
  have hdiv : (4 * Real.log A - 2 * X.logHeight (2 : K) - Real.log 4) / ε < 0 :=
    div_neg_of_neg_of_pos (by linarith) hε
  exact ⟨hlogA, by linarith⟩

/-- When `0 < A ≤ 1` and `0 < ε`, `bigApproxSolSet` at `mainThreshold X A ε` equals the full
solution set `approxSolSet`. -/
theorem bigApproxSolSet_mainThreshold_eq_approxSolSet_of_le_one (X : AdelicCurve K Ω) {n : ℕ}
    (α : Fin n → K) {A ε : ℝ} (S : Set Ω) (θ : Ω → ℝ) (hA : 0 < A) (hA1 : A ≤ 1) (hε : 0 < ε) :
    bigApproxSolSet X α A S θ (mainThreshold X A ε) = approxSolSet X α A S θ :=
  bigApproxSolSet_eq_approxSolSet_of_nonpos X α A S θ (mainThreshold_nonpos_of_le_one X hA hA1 hε)

end SystemDefs

/-! ### Automatic integrability of `θ` and the modified Roth inequality `(2)` -/

section RothReduction

variable {K Ω : Type*} [Field K] [MeasurableSpace Ω]

/-- **Automatic integrability of the exponent function `θ`**: if `β` is a solution of system `(1)`
with `0 < A`, `0 < Real.log A + X.logHeight β`, and `β ≠ α i` for at least one index `i : Fin n`,
then any `X.measure.restrict S`-a.e. measurable function `θ : Ω → ℝ` that is nonnegative on `S`
is automatically `X.measure`-integrable on `S`. -/
theorem integrableOn_of_isApproxSol (X : AdelicCurve K Ω) {n : ℕ} {α : Fin n → K} {A : ℝ}
    {S : Set Ω} {θ : Ω → ℝ} {β : K} (hA : 0 < A) (hS : MeasurableSet S)
    (hθ_meas : AEMeasurable θ (X.measure.restrict S)) (hθ_nn : ∀ ω ∈ S, 0 ≤ θ ω)
    (hβ : IsApproxSol X α A S θ β) (hlog : 0 < Real.log A + X.logHeight β)
    (hne : ∃ i : Fin n, β ≠ α i) :
    IntegrableOn θ S X.measure := by
  obtain ⟨i, hi⟩ := hne
  have hint : Integrable
      (fun ω ↦ -Real.log (X.absVal ω (β - α i)) / (Real.log A + X.logHeight β)) X.measure :=
    (X.integrable_log (sub_ne_zero.mpr hi)).neg.div_const (Real.log A + X.logHeight β)
  refine hint.integrableOn.mono' hθ_meas.aestronglyMeasurable ?_
  rw [ae_restrict_iff' hS]
  refine ae_of_all X.measure fun ω hω ↦ ?_
  rw [Real.norm_of_nonneg (hθ_nn ω hω), le_div_iff₀ hlog]
  have hpt := hβ.log_absVal_sub_le hA hi hω
  linarith

/-- For any measurable center-selection map `choice : Ω → Fin n` and `β : K` distinct from all
`α i`, the function `ω ↦ Real.log (X.absVal ω (β - α (choice ω)))` is `X.measure`-integrable on
the entire parameter space `Ω`. -/
theorem integrable_log_absVal_sub_choice (X : AdelicCurve K Ω) {n : ℕ} {α : Fin n → K} {β : K}
    (hβ_ne : ∀ i : Fin n, β ≠ α i) {choice : Ω → Fin n} (hchoice : Measurable choice) :
    Integrable (fun ω ↦ Real.log (X.absVal ω (β - α (choice ω)))) X.measure := by
  have hsum : Integrable
      (fun ω ↦ ∑ i : Fin n,
        (choice ⁻¹' {i}).indicator (fun ω' ↦ Real.log (X.absVal ω' (β - α i))) ω)
      X.measure := by
    have hs : ∀ s : Finset (Fin n), Integrable
        (fun ω ↦ ∑ i ∈ s,
          (choice ⁻¹' {i}).indicator (fun ω' ↦ Real.log (X.absVal ω' (β - α i))) ω)
        X.measure := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        exact (integrable_zero Ω ℝ X.measure).congr (ae_of_all _ fun _ ↦ by simp)
      | insert a s ha ih =>
        have ha_int : Integrable
            ((choice ⁻¹' {a}).indicator fun ω' ↦ Real.log (X.absVal ω' (β - α a))) X.measure :=
          (X.integrable_log (sub_ne_zero.mpr (hβ_ne a))).indicator
            ((measurableSet_singleton a).preimage hchoice)
        exact (ha_int.add ih).congr (ae_of_all _ fun ω ↦ by simp [Finset.sum_insert ha])
    exact hs Finset.univ
  refine hsum.congr (ae_of_all X.measure fun ω ↦ ?_)
  dsimp only
  rw [Finset.sum_eq_single (choice ω)]
  · exact Set.indicator_of_mem rfl _
  · intro i _ hi
    exact Set.indicator_of_notMem (fun (hmem : choice ω = i) ↦ hi hmem.symm) _
  · intro hnot
    exact absurd (Finset.mem_univ (choice ω)) hnot

/-- Restriction of `integrable_log_absVal_sub_choice` to any subset `S : Set Ω`. -/
theorem integrableOn_log_absVal_sub_choice (X : AdelicCurve K Ω) {n : ℕ} {α : Fin n → K}
    (S : Set Ω) {β : K} (hβ_ne : ∀ i : Fin n, β ≠ α i) {choice : Ω → Fin n}
    (hchoice : Measurable choice) :
    IntegrableOn (fun ω ↦ Real.log (X.absVal ω (β - α (choice ω)))) S X.measure :=
  (integrable_log_absVal_sub_choice X hβ_ne hchoice).integrableOn

/-- **Modified Roth inequality `(2)` from system `(1)`**: if `β` satisfies `IsApproxSol X α A S θ β`
with `β ≠ α i` for all `i`, `0 < A`, `0 < Real.log A + X.logHeight β`, `θ` integrable on `S` with
`2 + ε ≤ ∫ ω in S, θ ω ∂X.measure`, and `choice : Ω → Fin n` is measurable, then
`ω ↦ Real.log (X.absVal ω (β - α (choice ω)))` is integrable on `S` and
`(∫ ω in S, Real.log (X.absVal ω (β - α (choice ω))) ∂X.measure) / (Real.log A + X.logHeight β) ≤
  -(∫ ω in S, θ ω ∂X.measure) ≤ -2 - ε`. -/
theorem integral_div_le_neg_integral_of_isApproxSol (X : AdelicCurve K Ω) {n : ℕ}
    {α : Fin n → K} {A ε : ℝ} {S : Set Ω} {θ : Ω → ℝ} {β : K} (hS : MeasurableSet S)
    (hA : 0 < A) (hθ_int : IntegrableOn θ S X.measure)
    (hθ_ge : 2 + ε ≤ ∫ ω in S, θ ω ∂X.measure) (hβ : IsApproxSol X α A S θ β)
    (hβ_ne : ∀ i : Fin n, β ≠ α i) (hlog : 0 < Real.log A + X.logHeight β)
    {choice : Ω → Fin n} (hchoice : Measurable choice) :
    IntegrableOn (fun ω ↦ Real.log (X.absVal ω (β - α (choice ω)))) S X.measure ∧
      (∫ ω in S, Real.log (X.absVal ω (β - α (choice ω))) ∂X.measure) /
          (Real.log A + X.logHeight β) ≤ -(∫ ω in S, θ ω ∂X.measure) ∧
        -(∫ ω in S, θ ω ∂X.measure) ≤ -2 - ε := by
  have hint_choice :
      IntegrableOn (fun ω ↦ Real.log (X.absVal ω (β - α (choice ω)))) S X.measure :=
    integrableOn_log_absVal_sub_choice X S hβ_ne hchoice
  refine ⟨hint_choice, ?_, by linarith⟩
  rw [div_le_iff₀ hlog]
  have hint_rhs :
      IntegrableOn (fun ω ↦ -(Real.log A + X.logHeight β) * θ ω) S X.measure :=
    hθ_int.const_mul (-(Real.log A + X.logHeight β))
  have hmono :
      ∫ ω in S, Real.log (X.absVal ω (β - α (choice ω))) ∂X.measure ≤
        ∫ ω in S, -(Real.log A + X.logHeight β) * θ ω ∂X.measure := by
    refine setIntegral_mono_on hint_choice hint_rhs hS fun ω hω ↦ ?_
    have hpt := hβ.log_absVal_sub_le hA (hβ_ne (choice ω)) hω
    linarith
  rw [integral_const_mul] at hmono
  linarith

/-- Strengthened version of `integral_div_le_neg_integral_of_isApproxSol` in which
`IntegrableOn θ S X.measure` is deduced automatically from `IsApproxSol` via
`integrableOn_of_isApproxSol` rather than assumed separately. -/
theorem integral_div_le_neg_integral_of_isApproxSol' (X : AdelicCurve K Ω) {n : ℕ}
    {α : Fin n → K} {A ε : ℝ} {S : Set Ω} {θ : Ω → ℝ} {β : K} (hS : MeasurableSet S)
    (hA : 0 < A) (hθ_meas : AEMeasurable θ (X.measure.restrict S))
    (hθ_nn : ∀ ω ∈ S, 0 ≤ θ ω) (hθ_ge : 2 + ε ≤ ∫ ω in S, θ ω ∂X.measure)
    (hβ : IsApproxSol X α A S θ β) (hβ_ne : ∀ i : Fin n, β ≠ α i)
    (hlog : 0 < Real.log A + X.logHeight β) {choice : Ω → Fin n} (hchoice : Measurable choice) :
    IntegrableOn θ S X.measure ∧
      IntegrableOn (fun ω ↦ Real.log (X.absVal ω (β - α (choice ω)))) S X.measure ∧
        (∫ ω in S, Real.log (X.absVal ω (β - α (choice ω))) ∂X.measure) /
            (Real.log A + X.logHeight β) ≤ -(∫ ω in S, θ ω ∂X.measure) ∧
          -(∫ ω in S, θ ω ∂X.measure) ≤ -2 - ε := by
  have hθ_int : IntegrableOn θ S X.measure := by
    rcases isEmpty_or_nonempty Ω with _ | ⟨⟨ω₀⟩⟩
    · have hzero : X.measure.restrict S = 0 := Measure.eq_zero_of_isEmpty _
      rw [IntegrableOn, hzero]
      exact integrable_zero_measure
    · exact integrableOn_of_isApproxSol X hA hS hθ_meas hθ_nn hβ hlog
        ⟨choice ω₀, hβ_ne (choice ω₀)⟩
  exact ⟨hθ_int,
    integral_div_le_neg_integral_of_isApproxSol X hS hA hθ_int hθ_ge hβ hβ_ne hlog hchoice⟩

end RothReduction

/-! ### Section 2 preliminaries: integral Liouville inequality and canonical adelic curves -/

section Preliminaries

/-- **Integral Liouville inequality**: on any proper and normalized adelic curve `X`, for all
distinct `α, β : K` and every measurable subset `U : Set Ω`, the function
`ω ↦ Real.log (X.absVal ω (α - β))` is integrable on `U` and its integral over `U` is bounded
below by `-Real.log 2 - X.logHeight α - X.logHeight β`. -/
theorem integral_liouville_inequality {K Ω : Type*} [Field K] [MeasurableSpace Ω]
    (X : AdelicCurve K Ω) [X.IsProper] [X.IsNormalized] {α β : K} (hαβ : α ≠ β)
    {U : Set Ω} (hU : MeasurableSet U) :
    IntegrableOn (fun ω ↦ Real.log (X.absVal ω (α - β))) U X.measure ∧
      -Real.log 2 - X.logHeight α - X.logHeight β ≤
        ∫ ω in U, Real.log (X.absVal ω (α - β)) ∂X.measure :=
  ⟨(X.integrable_log (sub_ne_zero.mpr hαβ)).integrableOn, X.integral_log_sub_ge hαβ hU⟩

/-- **Canonical number-field adelic curve**: for every algebraic number field `K`,
`NumberField.adelicCurve K` is proper, normalized (`h(2) ≤ log 2`), satisfies Northcott's
finiteness property, and has logarithmic height equal to `NumberField.absLogHeight₁`. -/
theorem example_numberField_adelicCurve (K : Type*) [Field K] [NumberField K] :
    (NumberField.adelicCurve K).IsProper ∧
      (NumberField.adelicCurve K).IsNormalized ∧
        (NumberField.adelicCurve K).HasNorthcott ∧
          ∀ x : K, (NumberField.adelicCurve K).logHeight x = NumberField.absLogHeight₁ x :=
  ⟨NumberField.isProper_adelicCurve K, NumberField.isNormalized_adelicCurve K,
    NumberField.hasNorthcott_adelicCurve K, NumberField.logHeight_adelicCurve_eq K⟩

/-- Over `ℚ`, `NumberField.adelicCurve ℚ` is proper, normalized, satisfies Northcott's property,
and carries the counting measure `Measure.count` on `InfinitePlace ℚ ⊕ FinitePlace ℚ`. -/
theorem example_numberField_adelicCurve_rat :
    (NumberField.adelicCurve ℚ).IsProper ∧
      (NumberField.adelicCurve ℚ).IsNormalized ∧
        (NumberField.adelicCurve ℚ).HasNorthcott ∧
          (NumberField.adelicCurve ℚ).measure = Measure.count :=
  ⟨NumberField.isProper_adelicCurve ℚ, NumberField.isNormalized_adelicCurve ℚ,
    NumberField.hasNorthcott_adelicCurve ℚ,
    Measure.ext fun s _ ↦ NumberField.adelicCurve_rat_measure_apply s⟩

/-- **Canonical rational function-field adelic curve**: over any infinite ground field `k` (in
particular `ℚ` or any field of characteristic zero), `RatFunc.adelicCurve k` is proper,
normalized, purely nonarchimedean (`archSet = ∅`), carries `Measure.count`, and fails Northcott's
property. -/
theorem example_ratFunc_adelicCurve (k : Type*) [Field k] [Infinite k] :
    (RatFunc.adelicCurve k).IsProper ∧
      (RatFunc.adelicCurve k).IsNormalized ∧
        (RatFunc.adelicCurve k).archSet = ∅ ∧
          (RatFunc.adelicCurve k).measure = Measure.count ∧
            ¬ (RatFunc.adelicCurve k).HasNorthcott := by
  refine ⟨RatFunc.isProper_adelicCurve k, RatFunc.isNormalized_adelicCurve k,
    RatFunc.archSet_adelicCurve_eq_empty k, RatFunc.adelicCurve_measure k, ?_⟩
  intro hN
  have hfin : {f : RatFunc k | (RatFunc.adelicCurve k).logHeight f ≤ 0}.Finite :=
    hN.finite_logHeight_le 0
  have hsub : Set.range (RatFunc.C : k → RatFunc k) ⊆
      {f : RatFunc k | (RatFunc.adelicCurve k).logHeight f ≤ 0} := by
    rintro _ ⟨c, rfl⟩
    rw [Set.mem_ofPred_eq, RatFunc.logHeight_adelicCurve_eq, RatFunc.logHeight₁_C]
  exact (Set.infinite_range_of_injective RatFunc.C_injective) (hfin.subset hsub)

end Preliminaries

/-! ### Intended-domain non-vacuity check on `NumberField.adelicCurve ℚ` -/

section NonVacuity

/-- Concrete non-vacuity witness on `NumberField.adelicCurve ℚ`: with `n = 2` distinct nonzero
centers `α = ![21 / 10, 19 / 10]`, `A = 1`, `ε = 1`, `S = {Sum.inl Rat.infinitePlace}` of finite
measure `1`, and `θ = fun _ ↦ 3` satisfying `2 + 1 ≤ ∫ ω in S, θ ω ∂μ`, the point `β = 2 : ℚ`
belongs to `bigApproxSolSet (NumberField.adelicCurve ℚ) α 1 S θ (mainThreshold ... 1 1)` and
satisfies `0 < Real.log 1 + (NumberField.adelicCurve ℚ).logHeight 2`. -/
theorem exists_mem_bigApproxSolSet_rat :
    let X := NumberField.adelicCurve ℚ
    let α : Fin 2 → ℚ := ![21 / 10, 19 / 10]
    let S : Set (NumberField.InfinitePlace ℚ ⊕ NumberField.FinitePlace ℚ) :=
      {Sum.inl Rat.infinitePlace}
    let θ : NumberField.InfinitePlace ℚ ⊕ NumberField.FinitePlace ℚ → ℝ := fun _ ↦ 3
    Function.Injective α ∧ (∀ i, α i ≠ 0) ∧
      MeasurableSet S ∧ X.measure S < ⊤ ∧
        Measurable θ ∧ (∀ ω ∈ S, 0 ≤ θ ω) ∧
          (2 : ℝ) + 1 ≤ ∫ ω in S, θ ω ∂X.measure ∧
            (2 : ℚ) ∈ bigApproxSolSet X α 1 S θ (mainThreshold X 1 1) ∧
              (∀ i, (2 : ℚ) ≠ α i) ∧
                0 < Real.log 1 + X.logHeight (2 : ℚ) := by
  dsimp only
  set X := NumberField.adelicCurve ℚ
  set α : Fin 2 → ℚ := ![21 / 10, 19 / 10]
  set S : Set (NumberField.InfinitePlace ℚ ⊕ NumberField.FinitePlace ℚ) :=
    {Sum.inl Rat.infinitePlace}
  set θ : NumberField.InfinitePlace ℚ ⊕ NumberField.FinitePlace ℚ → ℝ := fun _ ↦ 3
  have hinj : Function.Injective α := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [α] at hij ⊢
  have hα0 : ∀ i, α i ≠ 0 := by
    intro i
    fin_cases i <;> norm_num [α]
  have hS_meas : MeasurableSet S := MeasurableSet.of_discrete
  have hS_measure : X.measure S = 1 := by
    rw [NumberField.adelicCurve_rat_measure_apply, Measure.count_singleton]
  have hS_fin : X.measure S < ⊤ := by
    rw [hS_measure]
    exact ENNReal.one_lt_top
  have hθ_int : ∫ ω in S, θ ω ∂X.measure = 3 := by
    rw [setIntegral_const, Measure.real, hS_measure, ENNReal.toReal_one, one_smul]
  have hh2 : X.logHeight (2 : ℚ) = Real.log 2 := by
    refine le_antisymm (NumberField.isNormalized_adelicCurve ℚ).logHeight_two_le ?_
    have hle := setIntegral_le_integral (s := S) (X.integrable_posLog_absVal (2 : ℚ))
      (ae_of_all _ fun _ ↦ Real.posLog_nonneg)
    have hset : ∫ ω in S, Real.posLog (X.absVal ω (2 : ℚ)) ∂X.measure = Real.log 2 := by
      have hcongr : ∫ ω in S, Real.posLog (X.absVal ω (2 : ℚ)) ∂X.measure =
          ∫ _ in S, Real.log 2 ∂X.measure := by
        refine setIntegral_congr_fun hS_meas fun ω hω ↦ ?_
        rw [Set.mem_singleton_iff] at hω
        subst hω
        rw [NumberField.adelicCurve_absVal_inl, ← NumberField.InfinitePlace.coe_apply,
          Rat.infinitePlace_apply]
        norm_num [Real.posLog_eq_log]
      rw [hcongr, setIntegral_const, Measure.real, hS_measure, ENNReal.toReal_one, one_smul]
    rw [← AdelicCurve.logHeight_def] at hle
    linarith
  have hH2 : X.mulHeight (2 : ℚ) = 2 := by
    rw [AdelicCurve.mulHeight_def, hh2, Real.exp_log zero_lt_two]
  have hsol : IsApproxSol X α 1 S θ (2 : ℚ) := by
    refine ⟨by norm_num, fun i ω hω ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hω
    subst hω
    rw [NumberField.adelicCurve_absVal_inl, ← NumberField.InfinitePlace.coe_apply,
      Rat.infinitePlace_apply, one_mul, hH2]
    have hrpow : (2 : ℝ) ^ (-(3 : ℝ)) = 1 / 8 := by norm_num
    rw [show θ (Sum.inl Rat.infinitePlace) = 3 from rfl, hrpow]
    fin_cases i <;> norm_num [α]
  have hbig : (2 : ℚ) ∈ bigApproxSolSet X α 1 S θ (mainThreshold X 1 1) := by
    rw [bigApproxSolSet_mainThreshold_eq_approxSolSet_of_le_one X α S θ
      zero_lt_one le_rfl zero_lt_one, mem_approxSolSet_iff]
    exact hsol
  have hne : ∀ i, (2 : ℚ) ≠ α i := by
    intro i
    fin_cases i <;> norm_num [α]
  have hlog : 0 < Real.log 1 + X.logHeight (2 : ℚ) := by
    rw [Real.log_one, zero_add, hh2]
    exact Real.log_pos one_lt_two
  exact ⟨hinj, hα0, hS_meas, hS_fin, measurable_const, fun _ _ ↦ by norm_num,
    by linarith [hθ_int], hbig, hne, hlog⟩

end NonVacuity

end Papers.arxiv_2308_02998
