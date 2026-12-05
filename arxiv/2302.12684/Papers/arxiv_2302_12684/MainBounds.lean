module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marat V. Burnashev, "On Stein's lemma in
   hypotheses testing in general non-asymptotic case", arXiv:2302.12684 (v1),
   https://arxiv.org/abs/2302.12684v1, DOI: https://doi.org/10.1007/s11203-022-09278-4. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12684.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Non-Asymptotic Lower and Upper Bounds for Stein's Lemma

Proofs of the main Theorem (non-asymptotic lower bound `(8)` and quantile upper bound `(10)`) and
Corollary (Chebyshev variance upper bound `(13)`) of Burnashev (2022) for testing simple
hypotheses `H₀ : x ~ P` vs `H₁ : x ~ Q` on a general measurable space.

## Main declarations

* `Papers.arxiv_2302_12684.lower_bound_log_minTypeIIError`: Non-asymptotic lower bound
  `-(D(P ‖ Q) + h(α)) / (1 - α) ≤ ln β(α)` (`\eqref{Stein11}`).
* `Papers.arxiv_2302_12684.minTypeIIError_pos`: Strict positivity `0 < β(α)` under `EquivMeasures`
  for `0 < α < 1`.
* `Papers.arxiv_2302_12684.typeIError_acceptanceRegion_thresholdQuantile_le`: Type-I error
  control `α(A_{μ₀(α)}) ≤ α` at the infimum threshold (`\eqref{defmu0}`, `\eqref{SteinQ3b}`).
* `Papers.arxiv_2302_12684.upper_bound_log_minTypeIIError`: Non-asymptotic upper bound
  `ln β(α) ≤ -D(P ‖ Q) + μ₀(α)` (`\eqref{Stein12}`).
* `Papers.arxiv_2302_12684.stein_nonasymptotic_bounds`: Combined two-sided main Theorem.
* `Papers.arxiv_2302_12684.thresholdQuantile_le_llrStdDev`: Chebyshev bound
  `μ₀(α) ≤ α^(-1/2) r₁(P, Q)` (`\eqref{Cheb1}`–`\eqref{SteinQ3}`).
* `Papers.arxiv_2302_12684.stein_nonasymptotic_chebyshev_upper_bound`: Corollary upper bound
  `ln β(α) ≤ -D(P ‖ Q) + α^(-1/2) r₁(P, Q)` (`\eqref{Stein14}`).
* `Papers.arxiv_2302_12684.stein_nonasymptotic_chebyshev_bounds`: Combined two-sided Corollary.

## Source correspondence

* Section 1.2 (`Theorem`, , , ): main two-sided
  non-asymptotic bounds on `ln β(α)` (`arXiv:2302.12684v1`).
* Section 1.2 (`Corollary`, , ): Chebyshev-simplified upper bound.
* Section 2.1 (–): proof of the main Theorem.
* Section 2.2 (–): proof of the Corollary.

## Formalization Notes

None in this module.
-/

public section

open MeasureTheory Real Set Filter Topology

namespace Papers.arxiv_2302_12684

section RadonNikodymIdentities

variable {X : Type*} [MeasurableSpace X]

private lemma setIntegral_rnDeriv_toReal_eq_measureReal (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQP : Q ≪ P)
    {D : Set X} (hD : MeasurableSet D) :
    ∫ x in D, (Q.rnDeriv P x).toReal ∂P = Q.real D := by
  have hwd : P.withDensity (Q.rnDeriv P) = Q := Measure.withDensity_rnDeriv_eq Q P hQP
  have hlt : ∀ᵐ x ∂P, x ∈ D → Q.rnDeriv P x < ⊤ := by
    filter_upwards [Measure.rnDeriv_lt_top Q P] with x hx _
    exact hx
  have hmeas : AEMeasurable (Q.rnDeriv P) (P.restrict D) :=
    (Measure.measurable_rnDeriv Q P).aemeasurable
  have hreal := withDensity_real_apply_eq_integral (μ := P) hmeas hlt hD.nullMeasurableSet
  rw [hwd] at hreal
  exact hreal.symm

private lemma setIntegral_exp_neg_llr_eq_measureReal (P Q : Measure X)
    (h : EquivMeasures P Q) {D : Set X} (hD : MeasurableSet D) :
    ∫ x in D, Real.exp (-llr P Q x) ∂P = Q.real D := by
  have := h.isProbP
  have := h.isProbQ
  have hae : (fun x ↦ Real.exp (-llr P Q x)) =ᵐ[P.restrict D] fun x ↦ (Q.rnDeriv P x).toReal :=
    ae_restrict_of_ae (exp_neg_llr h.acPQ)
  rw [integral_congr_ae hae, setIntegral_rnDeriv_toReal_eq_measureReal P Q h.acQP hD]

private lemma setIntegral_llr_add_setIntegral_compl (P Q : Measure X)
    (h : EquivMeasures P Q) {D : Set X} (hD : MeasurableSet D) :
    ∫ x in D, llr P Q x ∂P + ∫ x in Dᶜ, llr P Q x ∂P = klDivergence P Q := by
  have := h.isProbP
  have := h.isProbQ
  rw [integral_add_compl hD h.integrableLLR, klDivergence_eq_integral_llr P Q h.acPQ]

end RadonNikodymIdentities

section LowerBound

variable {X : Type*} [MeasurableSpace X]

private lemma monotoneOn_klPlusEntropy_div_of_nonneg {c : ℝ} (hc : 0 ≤ c) :
    MonotoneOn (fun t : ℝ ↦ (c + Real.binEntropy t) / (1 - t)) (Ioo 0 1) := by
  have hconv : Convex ℝ (Ioo (0 : ℝ) 1) := convex_Ioo 0 1
  let f : ℝ → ℝ := fun t ↦ (c + Real.binEntropy t) / (1 - t)
  have hf_eq : (fun t : ℝ ↦ (c + Real.binEntropy t) / (1 - t)) = f := rfl
  rw [hf_eq]
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt f ((c - Real.log t) / (1 - t) ^ 2) t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have h1mt : 0 < 1 - t := sub_pos.mpr ht1
    have hd_num : HasDerivAt (fun s ↦ c + Real.binEntropy s) (Real.log (1 - t) - Real.log t) t :=
      (Real.hasDerivAt_binEntropy (ne_of_gt ht0) (ne_of_lt ht1)).const_add c
    have hd_den : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
    refine (hd_num.div hd_den (ne_of_gt h1mt)).congr_deriv ?_
    simp only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
    field_simp [ne_of_gt h1mt]
    ring
  refine monotoneOn_of_deriv_nonneg hconv ?_ ?_ ?_
  · intro t ht
    exact (hderiv t ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioo] at ht
    exact (hderiv t ht).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ioo] at ht
    rw [(hderiv t ht).deriv]
    have hlog : Real.log t < 0 := Real.log_neg ht.1 ht.2
    have hden : 0 < (1 - t) ^ 2 := sq_pos_of_pos (sub_pos.mpr ht.2)
    exact div_nonneg (by linarith) (le_of_lt hden)

private lemma set_lower_bound_core (P Q : Measure X) (h : EquivMeasures P Q)
    {D : Set X} (hD : MeasurableSet D) {α₀ : ℝ}
    (hα₀_pos : 0 < α₀) (hα₀_lt : α₀ < 1) (hα₀_eq : typeIError P D = α₀) :
    -(klDivergence P Q + Real.binEntropy α₀) / (1 - α₀) ≤ Real.log (typeIIError Q D) := by
  have := h.isProbP
  have := h.isProbQ
  have h1m : 0 < 1 - α₀ := sub_pos.mpr hα₀_lt
  have hPD : P.real D = 1 - α₀ := by
    have hcomp : P.real D + P.real Dᶜ = 1 := by
      rw [← measureReal_union disjoint_compl_right hD.compl, Set.union_compl_self, probReal_univ]
    rw [typeIError_def] at hα₀_eq
    linarith
  have hβ_pos : 0 < typeIIError Q D := by
    by_contra hle
    have hβ0 : typeIIError Q D = 0 := le_antisymm (not_lt.mp hle) (typeIIError_nonneg Q D)
    rw [typeIIError_def, measureReal_eq_zero_iff] at hβ0
    have hPD0 : P D = 0 := h.acPQ hβ0
    have hPDr0 : P.real D = 0 := by simp [measureReal_def, hPD0]
    linarith
  set β₀ := typeIIError Q D
  have h_int_D :
      -(∫ x in D, llr P Q x ∂P) + (1 - α₀) * Real.log ((1 - α₀) / β₀) ≤ 0 := by
    have hpt : ∀ x : X,
        -llr P Q x + Real.log ((1 - α₀) / β₀) ≤
          ((1 - α₀) / β₀) * Real.exp (-llr P Q x) - 1 := by
      intro x
      have hy : 0 < ((1 - α₀) / β₀) * Real.exp (-llr P Q x) := by positivity
      have hlog := Real.log_le_sub_one_of_pos hy
      rw [Real.log_mul (ne_of_gt (div_pos h1m hβ_pos)) (ne_of_gt (Real.exp_pos _)),
        Real.log_exp] at hlog
      linarith
    have hint_neg : IntegrableOn (fun x ↦ -llr P Q x) D P := h.integrableLLR.neg.integrableOn
    have hint_c1 : IntegrableOn (fun _ : X ↦ Real.log ((1 - α₀) / β₀)) D P :=
      integrableOn_const (by simp)
    have hint_lhs : IntegrableOn (fun x ↦ -llr P Q x + Real.log ((1 - α₀) / β₀)) D P :=
      hint_neg.add hint_c1
    have hint_exp : IntegrableOn (fun x ↦ Real.exp (-llr P Q x)) D P := by
      have hae : (fun x ↦ Real.exp (-llr P Q x)) =ᵐ[P.restrict D] fun x ↦ (Q.rnDeriv P x).toReal :=
        ae_restrict_of_ae (exp_neg_llr h.acPQ)
      exact (Measure.integrable_toReal_rnDeriv.restrict).congr hae.symm
    have hint_rhs :
        IntegrableOn (fun x ↦ ((1 - α₀) / β₀) * Real.exp (-llr P Q x) - 1) D P :=
      (hint_exp.const_mul _).sub (integrableOn_const (by simp))
    have hmono := setIntegral_mono_on hint_lhs hint_rhs hD fun x _ ↦ hpt x
    rw [integral_add hint_neg hint_c1, integral_neg,
      setIntegral_const, smul_eq_mul, mul_comm (P.real D), hPD,
      integral_sub (hint_exp.const_mul _) (integrableOn_const (by simp)),
      integral_const_mul, setIntegral_exp_neg_llr_eq_measureReal P Q h hD,
      setIntegral_const, smul_eq_mul, mul_one, hPD] at hmono
    have hcancel : (1 - α₀) / β₀ * Q.real D = 1 - α₀ := by
      change (1 - α₀) / β₀ * β₀ = 1 - α₀
      field_simp [ne_of_gt hβ_pos]
    linarith
  have h_int_Dc :
      -(∫ x in Dᶜ, llr P Q x ∂P) + α₀ * Real.log α₀ ≤ 0 := by
    have hpt : ∀ x : X,
        -llr P Q x + Real.log α₀ ≤ α₀ * Real.exp (-llr P Q x) - 1 := by
      intro x
      have hy : 0 < α₀ * Real.exp (-llr P Q x) := by positivity
      have hlog := Real.log_le_sub_one_of_pos hy
      rw [Real.log_mul (ne_of_gt hα₀_pos) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at hlog
      linarith
    have hint_neg : IntegrableOn (fun x ↦ -llr P Q x) Dᶜ P := h.integrableLLR.neg.integrableOn
    have hint_c1 : IntegrableOn (fun _ : X ↦ Real.log α₀) Dᶜ P := integrableOn_const (by simp)
    have hint_lhs : IntegrableOn (fun x ↦ -llr P Q x + Real.log α₀) Dᶜ P :=
      hint_neg.add hint_c1
    have hint_exp : IntegrableOn (fun x ↦ Real.exp (-llr P Q x)) Dᶜ P := by
      have hae : (fun x ↦ Real.exp (-llr P Q x)) =ᵐ[P.restrict Dᶜ] fun x ↦ (Q.rnDeriv P x).toReal :=
        ae_restrict_of_ae (exp_neg_llr h.acPQ)
      exact (Measure.integrable_toReal_rnDeriv.restrict).congr hae.symm
    have hint_rhs : IntegrableOn (fun x ↦ α₀ * Real.exp (-llr P Q x) - 1) Dᶜ P :=
      (hint_exp.const_mul _).sub (integrableOn_const (by simp))
    have hmono := setIntegral_mono_on hint_lhs hint_rhs hD.compl fun x _ ↦ hpt x
    rw [integral_add hint_neg hint_c1, integral_neg,
      setIntegral_const, smul_eq_mul, mul_comm (P.real Dᶜ),
      show P.real Dᶜ = α₀ from hα₀_eq,
      integral_sub (hint_exp.const_mul _) (integrableOn_const (by simp)),
      integral_const_mul, setIntegral_exp_neg_llr_eq_measureReal P Q h hD.compl,
      setIntegral_const, smul_eq_mul, mul_one, show P.real Dᶜ = α₀ from hα₀_eq] at hmono
    have hQDc : Q.real Dᶜ ≤ 1 := (measureReal_mono (Set.subset_univ Dᶜ)).trans_eq (by simp)
    nlinarith
  have hsum :
      -klDivergence P Q + (1 - α₀) * Real.log ((1 - α₀) / β₀) + α₀ * Real.log α₀ ≤ 0 := by
    have hsplit := setIntegral_llr_add_setIntegral_compl P Q h hD
    linarith
  rw [Real.log_div (ne_of_gt h1m) (ne_of_gt hβ_pos)] at hsum
  have hmul_bound : -(klDivergence P Q + Real.binEntropy α₀) ≤ (1 - α₀) * Real.log β₀ := by
    simp only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
    linarith
  rw [div_le_iff₀ h1m]
  linarith

private lemma exp_lower_bound_of_measurableSet (P Q : Measure X) (h : EquivMeasures P Q)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {D : Set X} (hD : MeasurableSet D)
    (hDα : typeIError P D ≤ α) :
    Real.exp (-(klDivergence P Q + Real.binEntropy α) / (1 - α)) ≤ typeIIError Q D := by
  have := h.isProbP
  have := h.isProbQ
  set α₀ := typeIError P D
  have hα₀_nonneg : 0 ≤ α₀ := typeIError_nonneg P D
  rcases eq_or_lt_of_le hα₀_nonneg with hα₀0 | hα₀_pos
  · have hPDc0 : P Dᶜ = 0 := by
      have : P.real Dᶜ = 0 := hα₀0.symm
      rwa [measureReal_eq_zero_iff] at this
    have hQDc0 : Q Dᶜ = 0 := h.acQP hPDc0
    have hQD1 : typeIIError Q D = 1 := by
      have hcomp : Q.real D + Q.real Dᶜ = 1 := by
        rw [← measureReal_union disjoint_compl_right hD.compl, Set.union_compl_self, probReal_univ]
      have hQDr0 : Q.real Dᶜ = 0 := by simp [measureReal_def, hQDc0]
      rw [typeIIError_def]
      linarith
    rw [hQD1, Real.exp_le_one_iff]
    have hnum : 0 < klDivergence P Q + Real.binEntropy α := by
      linarith [klDivergence_nonneg P Q, Real.binEntropy_pos hα0 hα1]
    have hden : 0 < 1 - α := sub_pos.mpr hα1
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hden)
  · have hα₀_lt : α₀ < 1 := lt_of_le_of_lt hDα hα1
    have hcore := set_lower_bound_core P Q h hD hα₀_pos hα₀_lt rfl
    have hmono := monotoneOn_klPlusEntropy_div_of_nonneg (klDivergence_nonneg P Q)
      ⟨hα₀_pos, hα₀_lt⟩ ⟨hα0, hα1⟩ hDα
    have hlog_le :
        -(klDivergence P Q + Real.binEntropy α) / (1 - α) ≤ Real.log (typeIIError Q D) := by
      have hneg : -(klDivergence P Q + Real.binEntropy α) / (1 - α) ≤
          -(klDivergence P Q + Real.binEntropy α₀) / (1 - α₀) := by
        calc
          -(klDivergence P Q + Real.binEntropy α) / (1 - α)
              = -((klDivergence P Q + Real.binEntropy α) / (1 - α)) := by ring
          _ ≤ -((klDivergence P Q + Real.binEntropy α₀) / (1 - α₀)) := neg_le_neg hmono
          _ = -(klDivergence P Q + Real.binEntropy α₀) / (1 - α₀) := by ring
      exact hneg.trans hcore
    have hβ_pos : 0 < typeIIError Q D := by
      by_contra hle
      have hβ0 : typeIIError Q D = 0 := le_antisymm (not_lt.mp hle) (typeIIError_nonneg Q D)
      rw [typeIIError_def, measureReal_eq_zero_iff] at hβ0
      have hPD0 : P D = 0 := h.acPQ hβ0
      have hPDr0 : P.real D = 0 := by simp [measureReal_def, hPD0]
      have hcomp : P.real D + P.real Dᶜ = 1 := by
        rw [← measureReal_union disjoint_compl_right hD.compl, Set.union_compl_self, probReal_univ]
      have hα₀_def : P.real Dᶜ = α₀ := rfl
      linarith
    calc
      Real.exp (-(klDivergence P Q + Real.binEntropy α) / (1 - α))
          ≤ Real.exp (Real.log (typeIIError Q D)) := Real.exp_le_exp.mpr hlog_le
      _ = typeIIError Q D := Real.exp_log hβ_pos

/-- Under `EquivMeasures P Q` and `0 < α < 1`, the minimal type-II error probability `β(α)`
satisfies `exp(-(D(P ‖ Q) + h(α)) / (1 - α)) ≤ β(α)`. -/
theorem exp_lower_bound_minTypeIIError (P Q : Measure X) (h : EquivMeasures P Q)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Real.exp (-(klDivergence P Q + Real.binEntropy α) / (1 - α)) ≤ minTypeIIError P Q α :=
  le_minTypeIIError P Q (le_of_lt hα0) fun _ hD hDα ↦
    exp_lower_bound_of_measurableSet P Q h hα0 hα1 hD hDα

/-- Under `EquivMeasures P Q` and `0 < α < 1`, the minimal type-II error probability `β(α)` is
strictly positive. -/
theorem minTypeIIError_pos (P Q : Measure X) (h : EquivMeasures P Q)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < minTypeIIError P Q α :=
  lt_of_lt_of_le (Real.exp_pos _) (exp_lower_bound_minTypeIIError P Q h hα0 hα1)

/-- Non-asymptotic lower bound (`\eqref{Stein11}`): under assumption **I**, for `0 < α < 1`,
`-(D(P ‖ Q) + h(α)) / (1 - α) ≤ ln β(α)`. -/
theorem lower_bound_log_minTypeIIError (P Q : Measure X) (h : EquivMeasures P Q)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    -(klDivergence P Q + Real.binEntropy α) / (1 - α) ≤ Real.log (minTypeIIError P Q α) := by
  have hle := Real.log_le_log (Real.exp_pos _) (exp_lower_bound_minTypeIIError P Q h hα0 hα1)
  rwa [Real.log_exp] at hle

end LowerBound

section UpperBound

variable {X : Type*} [MeasurableSpace X]

/-- Type-II error bound for the likelihood-ratio acceptance region `A_μ` (`\eqref{SteinQ1}`):
`β(A_μ) ≤ exp(-D(P ‖ Q) + μ)`. -/
theorem typeIIError_acceptanceRegion_le (P Q : Measure X) (h : EquivMeasures P Q) (μ : ℝ) :
    typeIIError Q (acceptanceRegion P Q μ) ≤ Real.exp (-klDivergence P Q + μ) := by
  have := h.isProbP
  have := h.isProbQ
  have hmeas : MeasurableSet (acceptanceRegion P Q μ) := acceptanceRegion_measurableSet P Q μ
  rw [typeIIError_def, ← setIntegral_exp_neg_llr_eq_measureReal P Q h hmeas]
  have hint_exp : IntegrableOn (fun x ↦ Real.exp (-llr P Q x)) (acceptanceRegion P Q μ) P := by
    have hae : (fun x ↦ Real.exp (-llr P Q x)) =ᵐ[P.restrict (acceptanceRegion P Q μ)]
        fun x ↦ (Q.rnDeriv P x).toReal :=
      ae_restrict_of_ae (exp_neg_llr h.acPQ)
    exact (Measure.integrable_toReal_rnDeriv.restrict).congr hae.symm
  calc
    ∫ x in acceptanceRegion P Q μ, Real.exp (-llr P Q x) ∂P
        ≤ ∫ _ in acceptanceRegion P Q μ, Real.exp (-klDivergence P Q + μ) ∂P := by
          refine setIntegral_mono_on hint_exp (integrableOn_const (by simp)) hmeas fun x hx ↦ ?_
          rw [mem_acceptanceRegion_iff] at hx
          exact Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (-klDivergence P Q + μ) * P.real (acceptanceRegion P Q μ) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ Real.exp (-klDivergence P Q + μ) * 1 := by
          gcongr
          exact (measureReal_mono (Set.subset_univ _)).trans_eq (by simp)
    _ = Real.exp (-klDivergence P Q + μ) := mul_one _

/-- Type-I error bound for the likelihood-ratio acceptance region `A_μ` (`\eqref{SteinP1a}`):
`α(A_μ) ≤ P.real { x | ln(dP/dQ)(x) ≤ D(P ‖ Q) - μ }`. -/
theorem typeIError_acceptanceRegion_le (P Q : Measure X) [IsFiniteMeasure P] (μ : ℝ) :
    typeIError P (acceptanceRegion P Q μ) ≤
      P.real { x | llr P Q x ≤ klDivergence P Q - μ } := by
  rw [typeIError_def]
  refine measureReal_mono fun x hx ↦ ?_
  rw [Set.mem_compl_iff, mem_acceptanceRegion_iff, not_le] at hx
  exact le_of_lt hx

private def tailThresholdSet (P Q : Measure X) (α : ℝ) : Set ℝ :=
  { μ : ℝ | P.real { x | llr P Q x ≤ klDivergence P Q - μ } ≤ α }

private lemma tailThresholdSet_upward {P Q : Measure X} [IsFiniteMeasure P] {α μ₁ μ₂ : ℝ}
    (h1 : μ₁ ∈ tailThresholdSet P Q α) (hle : μ₁ ≤ μ₂) :
    μ₂ ∈ tailThresholdSet P Q α := by
  refine le_trans (measureReal_mono fun x hx ↦ ?_) h1
  change llr P Q x ≤ klDivergence P Q - μ₂ at hx
  change llr P Q x ≤ klDivergence P Q - μ₁
  linarith

private lemma tailThresholdSet_nonempty (P Q : Measure X) (h : EquivMeasures P Q)
    {α : ℝ} (hα0 : 0 < α) :
    (tailThresholdSet P Q α).Nonempty := by
  have := h.isProbP
  let E : ℕ → Set X := fun n ↦ { x | llr P Q x ≤ klDivergence P Q - (n : ℝ) }
  have hE_meas : ∀ n, MeasurableSet (E n) :=
    fun n ↦ measurableSet_le (measurable_llr P Q) measurable_const
  have hE_anti : Antitone E := by
    intro m n hmn x hx
    change llr P Q x ≤ klDivergence P Q - (n : ℝ) at hx
    change llr P Q x ≤ klDivergence P Q - (m : ℝ)
    have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    linarith
  have hE_inter : (⋂ n : ℕ, E n) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    obtain ⟨n, hn⟩ := exists_nat_gt (klDivergence P Q - llr P Q x)
    refine ⟨n, fun hx ↦ ?_⟩
    change llr P Q x ≤ klDivergence P Q - (n : ℝ) at hx
    linarith
  have htend := tendsto_measure_iInter_atTop (μ := P)
    (fun n ↦ (hE_meas n).nullMeasurableSet) hE_anti ⟨0, measure_ne_top P _⟩
  rw [hE_inter, measure_empty] at htend
  have hev : ∀ᶠ n in atTop, P (E n) < ENNReal.ofReal α :=
    htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hα0))
  obtain ⟨n, hn⟩ := hev.exists
  refine ⟨(n : ℝ), ?_⟩
  change P.real (E n) ≤ α
  rw [measureReal_def, ← ENNReal.ofReal_le_ofReal_iff (le_of_lt hα0),
    ENNReal.ofReal_toReal (measure_ne_top P _)]
  exact le_of_lt hn

private lemma tailThresholdSet_bddBelow (P Q : Measure X) (h : EquivMeasures P Q)
    {α : ℝ} (hα1 : α < 1) :
    BddBelow (tailThresholdSet P Q α) := by
  have := h.isProbP
  let F : ℕ → Set X := fun n ↦ { x | llr P Q x ≤ klDivergence P Q + (n : ℝ) }
  have hF_mono : Monotone F := by
    intro m n hmn x hx
    change llr P Q x ≤ klDivergence P Q + (m : ℝ) at hx
    change llr P Q x ≤ klDivergence P Q + (n : ℝ)
    have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    linarith
  have hF_union : (⋃ n : ℕ, F n) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_ge (llr P Q x - klDivergence P Q)
    refine ⟨n, ?_⟩
    change llr P Q x ≤ klDivergence P Q + (n : ℝ)
    linarith
  have htend := tendsto_measure_iUnion_atTop (μ := P) hF_mono
  rw [hF_union, measure_univ] at htend
  have hev : ∀ᶠ n in atTop, ENNReal.ofReal α < P (F n) :=
    htend.eventually (lt_mem_nhds (ENNReal.ofReal_lt_one.mpr hα1))
  obtain ⟨N, hN⟩ := hev.exists
  refine ⟨-(N : ℝ), ?_⟩
  intro μ hμ
  by_contra hlt
  push Not at hlt
  have hsub : F N ⊆ { x | llr P Q x ≤ klDivergence P Q - μ } := by
    intro x hx
    change llr P Q x ≤ klDivergence P Q + (N : ℝ) at hx
    change llr P Q x ≤ klDivergence P Q - μ
    linarith
  have hle1 : P.real (F N) ≤ P.real { x | llr P Q x ≤ klDivergence P Q - μ } :=
    measureReal_mono hsub
  have hle2 : α < P.real (F N) := by
    by_cases hα0 : 0 ≤ α
    · have htoReal :=
        (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top P (F N))).mpr hN
      rwa [ENNReal.toReal_ofReal hα0] at htoReal
    · exact lt_of_lt_of_le (not_le.mp hα0) measureReal_nonneg
  change P.real { x | llr P Q x ≤ klDivergence P Q - μ } ≤ α at hμ
  linarith

/-- Under `EquivMeasures P Q` and `0 < α`, the likelihood-ratio acceptance region at the
infimum threshold `μ₀(α)` has type-I error `α(A_{μ₀(α)}) ≤ α`
(`\eqref{defmu0}`, `\eqref{SteinQ3b}`). -/
theorem typeIError_acceptanceRegion_thresholdQuantile_le (P Q : Measure X) (h : EquivMeasures P Q)
    {α : ℝ} (hα0 : 0 < α) :
    typeIError P (acceptanceRegion P Q (thresholdQuantile P Q α)) ≤ α := by
  have := h.isProbP
  set μ₀ := thresholdQuantile P Q α
  have hne : (tailThresholdSet P Q α).Nonempty := tailThresholdSet_nonempty P Q h hα0
  have hstep : ∀ k : ℕ, μ₀ + 1 / ((k : ℝ) + 1) ∈ tailThresholdSet P Q α := by
    intro k
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨μ', hμ'_mem, hμ'_lt⟩ :=
      exists_lt_of_csInf_lt hne (by linarith : μ₀ < μ₀ + 1 / ((k : ℝ) + 1))
    exact tailThresholdSet_upward hμ'_mem (le_of_lt hμ'_lt)
  let G : ℕ → Set X := fun k ↦
    { x | llr P Q x ≤ klDivergence P Q - (μ₀ + 1 / ((k : ℝ) + 1)) }
  have hG_mono : Monotone G := by
    intro m n hmn x hx
    change llr P Q x ≤ klDivergence P Q - (μ₀ + 1 / ((m : ℝ) + 1)) at hx
    change llr P Q x ≤ klDivergence P Q - (μ₀ + 1 / ((n : ℝ) + 1))
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hmn
    have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := one_div_le_one_div_of_le hm1 hmn'
    have hadd : μ₀ + 1 / ((n : ℝ) + 1) ≤ μ₀ + 1 / ((m : ℝ) + 1) := by
      simpa [add_comm] using add_le_add_left hdiv μ₀
    exact hx.trans (sub_le_sub_left hadd _)
  have hG_union : (⋃ k : ℕ, G k) = (acceptanceRegion P Q μ₀)ᶜ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_compl_iff, mem_acceptanceRegion_iff, not_le]
    constructor
    · rintro ⟨k, hk⟩
      change llr P Q x ≤ klDivergence P Q - (μ₀ + 1 / ((k : ℝ) + 1)) at hk
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    · intro hx
      have hdiff : 0 < (klDivergence P Q - μ₀) - llr P Q x := sub_pos.mpr hx
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hdiff
      refine ⟨k, ?_⟩
      change llr P Q x ≤ klDivergence P Q - (μ₀ + 1 / ((k : ℝ) + 1))
      linarith
  have htend := tendsto_measure_iUnion_atTop (μ := P) hG_mono
  rw [hG_union] at htend
  have htend_real : Tendsto (fun k ↦ P.real (G k)) atTop
      (nhds (P.real (acceptanceRegion P Q μ₀)ᶜ)) :=
    (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp htend
  rw [typeIError_def]
  exact le_of_tendsto htend_real (Eventually.of_forall fun k ↦ hstep k)

/-- Non-asymptotic upper bound (`\eqref{Stein12}`): under assumption **I**, for `0 < α < 1`,
`ln β(α) ≤ -D(P ‖ Q) + μ₀(α)`. -/
theorem upper_bound_log_minTypeIIError (P Q : Measure X) (h : EquivMeasures P Q)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Real.log (minTypeIIError P Q α) ≤ -klDivergence P Q + thresholdQuantile P Q α := by
  set μ₀ := thresholdQuantile P Q α
  have hacc : typeIError P (acceptanceRegion P Q μ₀) ≤ α :=
    typeIError_acceptanceRegion_thresholdQuantile_le P Q h hα0
  have hβ_le : minTypeIIError P Q α ≤ Real.exp (-klDivergence P Q + μ₀) :=
    (minTypeIIError_le_of_measurableSet P Q (acceptanceRegion_measurableSet P Q μ₀) hacc).trans
      (typeIIError_acceptanceRegion_le P Q h μ₀)
  have hpos : 0 < minTypeIIError P Q α := minTypeIIError_pos P Q h hα0 hα1
  calc
    Real.log (minTypeIIError P Q α)
        ≤ Real.log (Real.exp (-klDivergence P Q + μ₀)) := Real.log_le_log hpos hβ_le
    _ = -klDivergence P Q + μ₀ := Real.log_exp _

/-- Main Theorem (`\eqref{Stein11}` and `\eqref{Stein12}`): under assumption **I**, for `0 < α < 1`,
`-(D(P ‖ Q) + h(α)) / (1 - α) ≤ ln β(α) ≤ -D(P ‖ Q) + μ₀(α)`. -/
theorem stein_nonasymptotic_bounds (P Q : Measure X) (h : EquivMeasures P Q)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    -(klDivergence P Q + Real.binEntropy α) / (1 - α) ≤ Real.log (minTypeIIError P Q α) ∧
      Real.log (minTypeIIError P Q α) ≤ -klDivergence P Q + thresholdQuantile P Q α :=
  ⟨lower_bound_log_minTypeIIError P Q h hα0 hα1, upper_bound_log_minTypeIIError P Q h hα0 hα1⟩

end UpperBound

section ChebyshevCorollary

variable {X : Type*} [MeasurableSpace X]

/-- One-sided Chebyshev bound (`\eqref{Cheb1}`–`\eqref{Cheb1a}`): for `μ > 0`,
`P.real { x | ln(dP/dQ)(x) ≤ D(P ‖ Q) - μ } ≤ r₁(P, Q)^2 / μ^2`. -/
theorem tail_prob_le_llrStdDev_sq_div (P Q : Measure X) (h : EquivMeasures P Q)
    (hsq_int : Integrable (fun x ↦ (llr P Q x) ^ 2) P) {μ : ℝ} (hμ : 0 < μ) :
    P.real { x | llr P Q x ≤ klDivergence P Q - μ } ≤ (llrStdDev P Q) ^ 2 / μ ^ 2 := by
  have := h.isProbP
  let η : X → ℝ := fun x ↦ klDivergence P Q - llr P Q x
  have hη_sq_int : Integrable (fun x ↦ (η x) ^ 2) P := by
    have hexp :
        (fun x ↦ (η x) ^ 2) =
          fun x ↦
            ((klDivergence P Q) ^ 2 - 2 * klDivergence P Q * llr P Q x) + (llr P Q x) ^ 2 := by
      ext x
      dsimp [η]
      ring
    rw [hexp]
    exact ((integrable_const _).sub (h.integrableLLR.const_mul _)).add hsq_int
  have hsub :
      { x | llr P Q x ≤ klDivergence P Q - μ } ⊆ { x | μ ^ 2 ≤ (η x) ^ 2 } := by
    intro x hx
    change llr P Q x ≤ klDivergence P Q - μ at hx
    change μ ^ 2 ≤ (klDivergence P Q - llr P Q x) ^ 2
    nlinarith
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (ae_of_all P fun x ↦ sq_nonneg (η x)) hη_sq_int (μ ^ 2)
  have hmeas_le :
      P.real { x | llr P Q x ≤ klDivergence P Q - μ } ≤ P.real { x | μ ^ 2 ≤ (η x) ^ 2 } :=
    measureReal_mono hsub
  have hμ2 : 0 < μ ^ 2 := sq_pos_of_pos hμ
  rw [le_div_iff₀ hμ2, mul_comm, llrStdDev_sq P Q h hsq_int]
  exact (mul_le_mul_of_nonneg_left hmeas_le (le_of_lt hμ2)).trans hmarkov

/-- Chebyshev upper bound on the threshold quantile (`\eqref{Cheb2}`–`\eqref{SteinQ3}`):
`μ₀(α) ≤ α^(-1/2) r₁(P, Q)`. -/
theorem thresholdQuantile_le_llrStdDev (P Q : Measure X) (h : EquivMeasures P Q)
    (hsq_int : Integrable (fun x ↦ (llr P Q x) ^ 2) P) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    thresholdQuantile P Q α ≤ α ^ (-(1 : ℝ) / 2) * llrStdDev P Q := by
  have := h.isProbP
  have hbdd : BddBelow (tailThresholdSet P Q α) := tailThresholdSet_bddBelow P Q h hα1
  have hr_nonneg : 0 ≤ llrStdDev P Q := llrStdDev_nonneg P Q
  have hα_rpow_pos : 0 < α ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hα0 _
  have hα_rpow_sq : (α ^ (-(1 : ℝ) / 2)) ^ 2 = α⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hα0)]
    norm_num [Real.rpow_neg_one]
  rcases eq_or_lt_of_le hr_nonneg with hr0 | hr_pos
  · rw [← hr0, mul_zero]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    refine csInf_le hbdd ?_
    change P.real { x | llr P Q x ≤ klDivergence P Q - ε } ≤ α
    have htail := tail_prob_le_llrStdDev_sq_div P Q h hsq_int hε
    rw [← hr0] at htail
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div] at htail
    linarith
  · set μ₁ := α ^ (-(1 : ℝ) / 2) * llrStdDev P Q
    have hμ₁_pos : 0 < μ₁ := mul_pos hα_rpow_pos hr_pos
    refine csInf_le hbdd ?_
    change P.real { x | llr P Q x ≤ klDivergence P Q - μ₁ } ≤ α
    have htail := tail_prob_le_llrStdDev_sq_div P Q h hsq_int hμ₁_pos
    have hid : (llrStdDev P Q) ^ 2 / μ₁ ^ 2 = α := by
      dsimp [μ₁]
      rw [mul_pow, hα_rpow_sq]
      field_simp [ne_of_gt hr_pos, ne_of_gt hα0]
    rwa [hid] at htail

/-- Corollary (`\eqref{Stein14}`): under assumption **I** and square-integrability of
`ln(dP/dQ)` under `P`, for `0 < α < 1`,
`ln β(α) ≤ -D(P ‖ Q) + α^(-1/2) r₁(P, Q)`. -/
theorem stein_nonasymptotic_chebyshev_upper_bound (P Q : Measure X) (h : EquivMeasures P Q)
    (hsq_int : Integrable (fun x ↦ (llr P Q x) ^ 2) P) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Real.log (minTypeIIError P Q α) ≤
      -klDivergence P Q + α ^ (-(1 : ℝ) / 2) * llrStdDev P Q := by
  calc
    Real.log (minTypeIIError P Q α)
        ≤ -klDivergence P Q + thresholdQuantile P Q α :=
          upper_bound_log_minTypeIIError P Q h hα0 hα1
    _ ≤ -klDivergence P Q + α ^ (-(1 : ℝ) / 2) * llrStdDev P Q := by
          gcongr
          exact thresholdQuantile_le_llrStdDev P Q h hsq_int hα0 hα1

/-- Combined two-sided bounds from the Theorem (`\eqref{Stein11}`) and Corollary
(`\eqref{Stein14}`): for `0 < α < 1`,
`-(D(P ‖ Q) + h(α)) / (1 - α) ≤ ln β(α) ≤ -D(P ‖ Q) + α^(-1/2) r₁(P, Q)`. -/
theorem stein_nonasymptotic_chebyshev_bounds (P Q : Measure X) (h : EquivMeasures P Q)
    (hsq_int : Integrable (fun x ↦ (llr P Q x) ^ 2) P) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    -(klDivergence P Q + Real.binEntropy α) / (1 - α) ≤ Real.log (minTypeIIError P Q α) ∧
      Real.log (minTypeIIError P Q α) ≤
        -klDivergence P Q + α ^ (-(1 : ℝ) / 2) * llrStdDev P Q :=
  ⟨lower_bound_log_minTypeIIError P Q h hα0 hα1,
    stein_nonasymptotic_chebyshev_upper_bound P Q h hsq_int hα0 hα1⟩

end ChebyshevCorollary

end Papers.arxiv_2302_12684
