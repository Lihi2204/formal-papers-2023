module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masako Kishida, "A Risk-Aware Control:
   Integrating Worst-Case CVaR with Control Barrier Function", arXiv:2308.14265 (v1),
   https://arxiv.org/abs/2308.14265v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_14265.WorstCaseCVaR
public import PaperLib.Optimization.Control.StateRollout

/-!
# Coherence of Worst-Case CVaR, Vector Extensions, and Risk-Aware Control Barrier Functions

This module formalizes under standard Lean axioms Proposition II.3 (coherence properties of
worst-case $\mathrm{CVaR}$), Remark II.8 (element-wise vector extensions), Section III
discrete-time control-affine dynamics, and Section IV Definition IV.1 (risk-aware control barrier
functions $\mathrm{CBF}$s), building on `Papers.arxiv_2308_14265.WorstCaseCVaR`.

## Main declarations

- **Coherence of CVaR and worst-case CVaR**: `erealCVaR_add_le`, `erealWcCVaR_add_le`,
  `wcCVaR_add_le`, `erealCVaR_const_mul`, `erealWcCVaR_const_mul`, `wcCVaR_const_mul`,
  `erealWcCVaR_zero`, `wcCVaR_zero`, `wcCVaR_const_mul_of_nonneg`, `erealWcCVaR_mono_ae`,
  `erealWcCVaR_mono`, `wcCVaR_mono_ae`, `wcCVaR_mono`, `erealCVaR_add_const`,
  `erealWcCVaR_add_const`, `wcCVaR_add_const`, `wcCVaR_const`, `quadGrowthSubmodule`,
  `quadGrowthUnit`, `quadGrowthWcCVaR`, `isCoherentRiskMeasure_quadGrowthWcCVaR`.
- **Element-wise vector operations**: `VecLe`, `vecAbs`, `vecWcCVaR`.
- **Control-affine dynamics and risk-aware CBFs**: `controlAffineStep`,
  `isClosedLoopTrajectory_iff_eq_stateRollout`, `safeSet`, `polySafeSet`, `IsRiskCBFAdmissible`,
  `isRiskCBFAdmissible_iff_wcCVaR`, `IsRiskAwareCBF`, `IsPolyRiskCBFAdmissible`.

## Source correspondence

In `2023arxiv.tex`:
- Section II-B: Proposition II.3 (`\label{prop:coh}`, lines 140--166) and Remark II.8 (lines
  242--260).
- Section III: system `\eqref{eq:sys}` (lines 266--284).
- Section IV: safe set `\eqref{eq:safeset}` and Definition IV.1 (`\label{defi:CBF}`, lines
  290--307).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory PaperLib ProbabilityTheory Set
open scoped ENNReal Matrix NNReal ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2308_14265

/-! ### Coherence properties of worst-case CVaR -/

section Coherence

/-- Extended-real sub-additivity of `erealCVaR` for measurable losses on a probability space. -/
theorem erealCVaR_add_le {n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P]
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) {L₁ L₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hL₁ : Measurable L₁) (hL₂ : Measurable L₂) :
    erealCVaR P ε (L₁ + L₂) ≤ erealCVaR P ε L₁ + erealCVaR P ε L₂ := by
  have hobj : ∀ β₁ β₂ : ℝ,
      erealCvarObj P ε (L₁ + L₂) (β₁ + β₂) ≤ erealCvarObj P ε L₁ β₁ + erealCvarObj P ε L₂ β₂ :=
    fun β₁ β₂ ↦ by
      have hmeas₁ : Measurable (fun ξ ↦ ENNReal.ofReal (max (L₁ ξ - β₁) 0)) :=
        ENNReal.measurable_ofReal.comp ((hL₁.sub measurable_const).max measurable_const)
      have hlin : (∫⁻ ξ, ENNReal.ofReal (max ((L₁ + L₂) ξ - (β₁ + β₂)) 0) ∂P) ≤
          (∫⁻ ξ, ENNReal.ofReal (max (L₁ ξ - β₁) 0) ∂P) +
            ∫⁻ ξ, ENNReal.ofReal (max (L₂ ξ - β₂) 0) ∂P := by
        rw [← lintegral_add_left hmeas₁]
        refine lintegral_mono fun ξ ↦ ?_
        rw [← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
        exact ENNReal.ofReal_le_ofReal (max_le
          ((show L₁ ξ + L₂ ξ - (β₁ + β₂) = (L₁ ξ - β₁) + (L₂ ξ - β₂) by ring).trans_le
            (add_le_add (le_max_left _ _) (le_max_left _ _)))
          (add_nonneg (le_max_right _ _) (le_max_right _ _)))
      let A₁ : ℝ≥0∞ := ENNReal.ofReal ε⁻¹ * ∫⁻ ξ, ENNReal.ofReal (max (L₁ ξ - β₁) 0) ∂P
      let A₂ : ℝ≥0∞ := ENNReal.ofReal ε⁻¹ * ∫⁻ ξ, ENNReal.ofReal (max (L₂ ξ - β₂) 0) ∂P
      have hmul : ENNReal.ofReal ε⁻¹ * ∫⁻ ξ, ENNReal.ofReal (max ((L₁ + L₂) ξ - (β₁ + β₂)) 0) ∂P ≤
          A₁ + A₂ := (mul_le_mul_right hlin _).trans_eq (mul_add _ _ _)
      have hrearr : ((β₁ + β₂ : ℝ) : EReal) + ((A₁ + A₂ : ℝ≥0∞) : EReal) =
          ((β₁ : EReal) + (A₁ : EReal)) + ((β₂ : EReal) + (A₂ : EReal)) := by
        rcases eq_or_ne A₁ ⊤ with hA₁ | hA₁
        · simp [hA₁, EReal.top_add_of_ne_bot (ne_bot_of_le_ne_bot (EReal.coe_ne_bot β₂)
            (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg A₂)))]
        · rcases eq_or_ne A₂ ⊤ with hA₂ | hA₂
          · simp [hA₂, EReal.add_top_of_ne_bot (ne_bot_of_le_ne_bot (EReal.coe_ne_bot β₁)
              (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg A₁)))]
          · rw [← ENNReal.ofReal_toReal hA₁, ← ENNReal.ofReal_toReal hA₂,
              ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
              EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal,
              max_eq_left (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
              max_eq_left ENNReal.toReal_nonneg, max_eq_left ENNReal.toReal_nonneg,
              ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add]
            congr 1; ring
      rw [erealCvarObj_apply, erealCvarObj_apply, erealCvarObj_apply]
      exact (add_le_add_right (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hmul) _).trans_eq hrearr
  refine EReal.le_add_of_forall_gt (.inl (erealCVaR_ne_bot P hε hL₁))
    (.inr (erealCVaR_ne_bot P hε hL₂)) fun a' ha' b' hb' ↦ ?_
  have ha'' : erealCVaR P ε L₁ < a' := ha'
  have hb'' : erealCVaR P ε L₂ < b' := hb'
  rw [erealCVaR_apply, iInf_lt_iff] at ha'' hb''
  obtain ⟨β₁, hβ₁⟩ := ha''; obtain ⟨β₂, hβ₂⟩ := hb''
  exact (iInf_le _ (β₁ + β₂)).trans ((hobj β₁ β₂).trans (add_le_add hβ₁.le hβ₂.le))

/-- **Sub-additivity of extended-real worst-case CVaR** for all measurable losses `L₁` and `L₂`. -/
theorem erealWcCVaR_add_le {n : ℕ} {μ : EuclideanSpace ℝ (Fin n)} {S : Matrix (Fin n) (Fin n) ℝ}
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) {L₁ L₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hL₁ : Measurable L₁) (hL₂ : Measurable L₂) :
    erealWcCVaR μ S ε (L₁ + L₂) ≤ erealWcCVaR μ S ε L₁ + erealWcCVaR μ S ε L₂ := by
  rw [erealWcCVaR_apply]; refine iSup₂_le fun P hP ↦ ?_
  have : IsProbabilityMeasure P := (ChanceConstrained.mem_meanCovAmbiguitySet_iff.mp hP).1
  exact (erealCVaR_add_le hε hL₁ hL₂).trans
    (add_le_add (le_biSup (fun Q ↦ erealCVaR Q ε L₁) hP)
      (le_biSup (fun Q ↦ erealCVaR Q ε L₂) hP))

/-- **Sub-additivity of real worst-case CVaR** under `HasQuadGrowth`. -/
theorem wcCVaR_add_le {n : ℕ} {μ : EuclideanSpace ℝ (Fin n)} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    {L₁ L₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hL₁ : HasQuadGrowth L₁) (hL₂ : HasQuadGrowth L₂) :
    wcCVaR μ S ε (L₁ + L₂) ≤ wcCVaR μ S ε L₁ + wcCVaR μ S ε L₂ := by
  rw [← EReal.coe_le_coe_iff, EReal.coe_add, coe_wcCVaR hS hε (hL₁.add hL₂),
    coe_wcCVaR hS hε hL₁, coe_wcCVaR hS hε hL₂]
  exact erealWcCVaR_add_le hε hL₁.measurable hL₂.measurable

private lemma ereal_mul_inv_cancel_left {c : ℝ} (hc : 0 < c) (x : EReal) :
    (c : EReal) * (((c⁻¹ : ℝ) : EReal) * x) = x := by
  cases x with
  | bot => rw [EReal.coe_mul_bot_of_pos (inv_pos.mpr hc), EReal.coe_mul_bot_of_pos hc]
  | top => rw [EReal.coe_mul_top_of_pos (inv_pos.mpr hc), EReal.coe_mul_top_of_pos hc]
  | coe r => rw [← EReal.coe_mul, ← EReal.coe_mul, mul_inv_cancel_left₀ hc.ne']

private lemma erealCVaR_const_mul_le {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n)))
    {ε : ℝ} {L : EuclideanSpace ℝ (Fin n) → ℝ} (hL : Measurable L) {c : ℝ} (hc : 0 < c) :
    erealCVaR P ε (fun ξ ↦ c * L ξ) ≤ (c : EReal) * erealCVaR P ε L := by
  have hobj : ∀ β : ℝ,
      erealCvarObj P ε (fun ξ ↦ c * L ξ) (c * β) = (c : EReal) * erealCvarObj P ε L β :=
    fun β ↦ by
      have hmeas : Measurable (fun ξ ↦ ENNReal.ofReal (max (L ξ - β) 0)) :=
        ENNReal.measurable_ofReal.comp ((hL.sub measurable_const).max measurable_const)
      have hlin : (∫⁻ ξ, ENNReal.ofReal (max (c * L ξ - c * β) 0) ∂P) =
          ENNReal.ofReal c * ∫⁻ ξ, ENNReal.ofReal (max (L ξ - β) 0) ∂P := by
        have hfn : (fun ξ ↦ ENNReal.ofReal (max (c * L ξ - c * β) 0)) =
            fun ξ ↦ ENNReal.ofReal c * ENNReal.ofReal (max (L ξ - β) 0) := by
          ext ξ
          rw [show max (c * L ξ - c * β) 0 = c * max (L ξ - β) 0 by
            rw [← mul_sub, mul_max_of_nonneg (L ξ - β) 0 hc.le, mul_zero],
            ENNReal.ofReal_mul hc.le]
        rw [hfn, lintegral_const_mul _ hmeas]
      let A : ℝ≥0∞ := ENNReal.ofReal ε⁻¹ * ∫⁻ ξ, ENNReal.ofReal (max (L ξ - β) 0) ∂P
      have hmul_A : ENNReal.ofReal ε⁻¹ *
          (ENNReal.ofReal c * ∫⁻ ξ, ENNReal.ofReal (max (L ξ - β) 0) ∂P) =
          ENNReal.ofReal c * A := by dsimp only [A]; ring
      rw [erealCvarObj_apply, erealCvarObj_apply, hlin, hmul_A]
      change ((c * β : ℝ) : EReal) + ((ENNReal.ofReal c * A : ℝ≥0∞) : EReal) =
        (c : EReal) * ((β : EReal) + (A : EReal))
      rcases eq_or_ne A ⊤ with hA | hA
      · rw [hA, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hc), EReal.coe_ennreal_top,
          EReal.coe_add_top, EReal.coe_add_top, EReal.mul_top_of_pos (EReal.coe_pos.mpr hc)]
      · rw [← ENNReal.ofReal_toReal hA, ← ENNReal.ofReal_mul hc.le, EReal.coe_ennreal_ofReal,
          EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg,
          max_eq_left (mul_nonneg hc.le ENNReal.toReal_nonneg), ← EReal.coe_add,
          ← EReal.coe_add, ← EReal.coe_mul, mul_add]
  refine EReal.le_of_forall_lt_iff_le.mp fun z hz ↦ ?_
  have hz_div : erealCVaR P ε L < ((c⁻¹ * z : ℝ) : EReal) := by
    rcases eq_bot_or_bot_lt (erealCVaR P ε L) with hb | hb
    · exact hb ▸ EReal.bot_lt_coe _
    have hlt_top : erealCVaR P ε L < ⊤ := by
      by_contra htop; rw [not_lt_top_iff] at htop
      rw [htop, EReal.mul_top_of_pos (EReal.coe_pos.mpr hc)] at hz
      exact EReal.coe_ne_top z (top_le_iff.mp hz.le)
    lift erealCVaR P ε L to ℝ using ⟨hlt_top.ne, hb.ne'⟩ with r
    rw [← EReal.coe_mul, EReal.coe_lt_coe_iff] at hz
    exact EReal.coe_lt_coe_iff.mpr ((lt_inv_mul_iff₀ hc).mpr hz)
  rw [erealCVaR_apply, iInf_lt_iff] at hz_div; obtain ⟨β, hβ⟩ := hz_div
  exact (iInf_le _ (c * β)).trans ((hobj β).trans_le
    ((mul_le_mul_of_nonneg_left hβ.le (EReal.coe_nonneg.mpr hc.le)).trans_eq
      (by rw [← EReal.coe_mul, mul_inv_cancel_left₀ hc.ne'])))

/-- Extended-real positive homogeneity of `erealCVaR` for `0 < c` and measurable `L`. -/
theorem erealCVaR_const_mul {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n)))
    {ε : ℝ} {L : EuclideanSpace ℝ (Fin n) → ℝ} (hL : Measurable L) {c : ℝ} (hc : 0 < c) :
    erealCVaR P ε (fun ξ ↦ c * L ξ) = (c : EReal) * erealCVaR P ε L := by
  refine le_antisymm (erealCVaR_const_mul_le P hL hc) ?_
  have hinv := erealCVaR_const_mul_le P (ε := ε) (hL.const_mul c) (inv_pos.mpr hc)
  rw [show (fun ξ ↦ c⁻¹ * (c * L ξ)) = L by ext ξ; exact inv_mul_cancel_left₀ hc.ne' (L ξ)] at hinv
  simpa only [ereal_mul_inv_cancel_left hc] using
    mul_le_mul_of_nonneg_left hinv (EReal.coe_nonneg.mpr hc.le)

/-- **Positive homogeneity of extended-real worst-case CVaR** for `0 < c₁` and measurable `L₁`. -/
theorem erealWcCVaR_const_mul {n : ℕ} {μ : EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ}
    {L₁ : EuclideanSpace ℝ (Fin n) → ℝ} (hL₁ : Measurable L₁) {c₁ : ℝ} (hc₁ : 0 < c₁) :
    erealWcCVaR μ S ε (fun ξ ↦ c₁ * L₁ ξ) = (c₁ : EReal) * erealWcCVaR μ S ε L₁ := by
  have hle : ∀ {M : EuclideanSpace ℝ (Fin n) → ℝ}, Measurable M → ∀ {d : ℝ}, 0 < d →
      erealWcCVaR μ S ε (fun ξ ↦ d * M ξ) ≤ (d : EReal) * erealWcCVaR μ S ε M :=
    fun {M} hM {d} hd ↦ by
      rw [erealWcCVaR_apply]
      refine iSup₂_le fun P hP ↦ (erealCVaR_const_mul_le P hM hd).trans ?_
      exact mul_le_mul_of_nonneg_left (le_biSup (fun Q ↦ erealCVaR Q ε M) hP)
        (EReal.coe_nonneg.mpr hd.le)
  refine le_antisymm (hle hL₁ hc₁) ?_
  have hinv := hle (hL₁.const_mul c₁) (inv_pos.mpr hc₁)
  rw [show (fun ξ ↦ c₁⁻¹ * (c₁ * L₁ ξ)) = L₁ by
    ext ξ; exact inv_mul_cancel_left₀ hc₁.ne' (L₁ ξ)] at hinv
  simpa only [ereal_mul_inv_cancel_left hc₁] using
    mul_le_mul_of_nonneg_left hinv (EReal.coe_nonneg.mpr hc₁.le)

/-- **Positive homogeneity of real worst-case CVaR** for `0 < c₁` under `HasQuadGrowth`. -/
theorem wcCVaR_const_mul {n : ℕ} {μ : EuclideanSpace ℝ (Fin n)} {S : Matrix (Fin n) (Fin n) ℝ}
    {ε : ℝ} {L₁ : EuclideanSpace ℝ (Fin n) → ℝ} (hL₁ : HasQuadGrowth L₁)
    {c₁ : ℝ} (hc₁ : 0 < c₁) :
    wcCVaR μ S ε (fun ξ ↦ c₁ * L₁ ξ) = c₁ * wcCVaR μ S ε L₁ := by
  rw [wcCVaR_apply, erealWcCVaR_const_mul hL₁.measurable hc₁, EReal.toReal_mul,
    EReal.toReal_coe, ← wcCVaR_apply]

/-- At zero loss `0`, `erealWcCVaR μ S ε 0 = 0` for `S.PosSemidef` and `ε ∈ Set.Ioo 0 1`. -/
theorem erealWcCVaR_zero {n : ℕ} {μ : EuclideanSpace ℝ (Fin n)} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) : erealWcCVaR μ S ε 0 = 0 := by
  have h1ε : 1 - ε ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hε.2, sub_lt_self 1 hε.1⟩
  obtain ⟨P₀, hP₀⟩ := ChanceConstrained.nonempty_meanCovAmbiguitySet_iff.mpr hS
  rw [erealWcCVaR_apply]
  refine le_antisymm (iSup₂_le fun P hP ↦ ?_) ?_
  · have : IsProbabilityMeasure P := (ChanceConstrained.mem_meanCovAmbiguitySet_iff.mp hP).1
    rw [erealCVaR_eq_coe_rvExpectedShortfall hε (integrable_zero _ _ P),
      ProbabilityTheory.rvExpectedShortfall_zero h1ε, EReal.coe_zero]
  · have : IsProbabilityMeasure P₀ := (ChanceConstrained.mem_meanCovAmbiguitySet_iff.mp hP₀).1
    exact (by rw [erealCVaR_eq_coe_rvExpectedShortfall hε (integrable_zero _ _ P₀),
      ProbabilityTheory.rvExpectedShortfall_zero h1ε, EReal.coe_zero] :
        (0 : EReal) = erealCVaR P₀ ε 0).trans_le (le_biSup (fun Q ↦ erealCVaR Q ε 0) hP₀)

/-- At zero loss `0`, `wcCVaR μ S ε 0 = 0` for `S.PosSemidef` and `ε ∈ Set.Ioo 0 1`. -/
theorem wcCVaR_zero {n : ℕ} {μ : EuclideanSpace ℝ (Fin n)} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) : wcCVaR μ S ε 0 = 0 := by
  rw [wcCVaR_apply, erealWcCVaR_zero hS hε, EReal.toReal_zero]

/-- Nonnegative homogeneity `wcCVaR μ S ε (fun ξ ↦ c₁ * L₁ ξ) = c₁ * wcCVaR μ S ε L₁` for
`0 ≤ c₁`. -/
theorem wcCVaR_const_mul_of_nonneg {n : ℕ} {μ : EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    {L₁ : EuclideanSpace ℝ (Fin n) → ℝ} (hL₁ : HasQuadGrowth L₁) {c₁ : ℝ} (hc₁ : 0 ≤ c₁) :
    wcCVaR μ S ε (fun ξ ↦ c₁ * L₁ ξ) = c₁ * wcCVaR μ S ε L₁ := by
  rcases hc₁.eq_or_lt with rfl | hpos
  · simp only [zero_mul]; exact wcCVaR_zero hS hε
  · exact wcCVaR_const_mul hL₁ hpos

/-- **Almost-everywhere monotonicity of extended-real worst-case CVaR** across
`ChanceConstrained.meanCovAmbiguitySet μ S`. -/
theorem erealWcCVaR_mono_ae {n : ℕ} {μ : EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ} {L₁ L₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : ∀ P ∈ ChanceConstrained.meanCovAmbiguitySet μ S, L₁ ≤ᵐ[P] L₂) :
    erealWcCVaR μ S ε L₁ ≤ erealWcCVaR μ S ε L₂ := by
  rw [erealWcCVaR_apply]
  refine iSup₂_le fun P hP ↦ (?_ : erealCVaR P ε L₁ ≤ erealCVaR P ε L₂).trans
    (le_biSup (fun Q ↦ erealCVaR Q ε L₂) hP)
  rw [erealCVaR_apply, erealCVaR_apply]
  refine iInf_mono fun β ↦ add_le_add_right (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
    (mul_le_mul_right ?_ _)) (β : EReal)
  exact lintegral_mono_ae ((h P hP).mono fun ξ hξ ↦
    ENNReal.ofReal_le_ofReal (max_le_max_right 0 (sub_le_sub_right hξ β)))

/-- Pointwise monotonicity of `erealWcCVaR`. -/
theorem erealWcCVaR_mono {n : ℕ} {μ : EuclideanSpace ℝ (Fin n)} {S : Matrix (Fin n) (Fin n) ℝ}
    {ε : ℝ} {L₁ L₂ : EuclideanSpace ℝ (Fin n) → ℝ} (h : ∀ ξ, L₁ ξ ≤ L₂ ξ) :
    erealWcCVaR μ S ε L₁ ≤ erealWcCVaR μ S ε L₂ :=
  erealWcCVaR_mono_ae fun P _ ↦ ae_of_all P h

/-- **Almost-everywhere monotonicity of real worst-case CVaR** under `HasQuadGrowth`. -/
theorem wcCVaR_mono_ae {n : ℕ} {μ : EuclideanSpace ℝ (Fin n)} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    {L₁ L₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hL₁ : HasQuadGrowth L₁) (hL₂ : HasQuadGrowth L₂)
    (h : ∀ P ∈ ChanceConstrained.meanCovAmbiguitySet μ S, L₁ ≤ᵐ[P] L₂) :
    wcCVaR μ S ε L₁ ≤ wcCVaR μ S ε L₂ := by
  rw [← EReal.coe_le_coe_iff, coe_wcCVaR hS hε hL₁, coe_wcCVaR hS hε hL₂]
  exact erealWcCVaR_mono_ae h

/-- Pointwise monotonicity of `wcCVaR` under `HasQuadGrowth`. -/
theorem wcCVaR_mono {n : ℕ} {μ : EuclideanSpace ℝ (Fin n)} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    {L₁ L₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hL₁ : HasQuadGrowth L₁) (hL₂ : HasQuadGrowth L₂)
    (h : ∀ ξ, L₁ ξ ≤ L₂ ξ) : wcCVaR μ S ε L₁ ≤ wcCVaR μ S ε L₂ :=
  wcCVaR_mono_ae hS hε hL₁ hL₂ fun P _ ↦ ae_of_all P h

private lemma ereal_add_neg_cancel (x : EReal) (c : ℝ) :
    (x + ((-c : ℝ) : EReal)) + (c : EReal) = x := by
  cases x with
  | bot => simp
  | top => simp
  | coe r => rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring

private lemma erealCVaR_add_const_le {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n))) (ε : ℝ)
    (L : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) :
    erealCVaR P ε (fun ξ ↦ L ξ + c) ≤ erealCVaR P ε L + (c : EReal) := by
  have hobj : ∀ β : ℝ,
      erealCvarObj P ε (fun ξ ↦ L ξ + c) (β + c) = erealCvarObj P ε L β + (c : EReal) :=
    fun β ↦ by
      have hsub : ∀ ξ, L ξ + c - (β + c) = L ξ - β := fun _ ↦ by ring
      simp only [erealCvarObj_apply, hsub]
      let B : ℝ≥0∞ := ENNReal.ofReal ε⁻¹ * ∫⁻ ξ, ENNReal.ofReal (max (L ξ - β) 0) ∂P
      change ((β + c : ℝ) : EReal) + (B : EReal) = ((β : EReal) + (B : EReal)) + (c : EReal)
      rcases eq_or_ne B ⊤ with hB | hB
      · rw [hB, EReal.coe_ennreal_top, EReal.coe_add_top, EReal.coe_add_top, EReal.top_add_coe]
      · rw [← ENNReal.ofReal_toReal hB, EReal.coe_ennreal_ofReal,
          max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add]
        congr 1; ring
  refine EReal.le_of_forall_lt_iff_le.mp fun z hz ↦ ?_
  have hz_sub : erealCVaR P ε L < ((z - c : ℝ) : EReal) := by
    rcases eq_bot_or_bot_lt (erealCVaR P ε L) with hb | hb
    · exact hb ▸ EReal.bot_lt_coe _
    have hlt_top : erealCVaR P ε L < ⊤ := by
      by_contra htop; rw [not_lt_top_iff] at htop
      rw [htop, EReal.top_add_coe] at hz; exact EReal.coe_ne_top z (top_le_iff.mp hz.le)
    lift erealCVaR P ε L to ℝ using ⟨hlt_top.ne, hb.ne'⟩ with r
    rw [← EReal.coe_add, EReal.coe_lt_coe_iff] at hz
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  rw [erealCVaR_apply, iInf_lt_iff] at hz_sub; obtain ⟨β, hβ⟩ := hz_sub
  exact (iInf_le _ (β + c)).trans ((hobj β).trans_le
    ((add_le_add_left hβ.le (c : EReal)).trans_eq (by rw [← EReal.coe_add, sub_add_cancel])))

/-- Extended-real translation invariance of `erealCVaR`. -/
theorem erealCVaR_add_const {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n))) (ε : ℝ)
    (L : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) :
    erealCVaR P ε (fun ξ ↦ L ξ + c) = erealCVaR P ε L + (c : EReal) := by
  refine le_antisymm (erealCVaR_add_const_le P ε L c) ?_
  have hsub := erealCVaR_add_const_le P ε (fun ξ ↦ L ξ + c) (-c)
  rw [show (fun ξ ↦ L ξ + c + -c) = L by ext ξ; ring] at hsub
  simpa only [ereal_add_neg_cancel] using add_le_add_left hsub (c : EReal)

/-- **Translation invariance of extended-real worst-case CVaR**. -/
theorem erealWcCVaR_add_const {n : ℕ} {μ : EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin n) ℝ} (ε : ℝ) (L₁ : EuclideanSpace ℝ (Fin n) → ℝ) (c₂ : ℝ) :
    erealWcCVaR μ S ε (fun ξ ↦ L₁ ξ + c₂) = erealWcCVaR μ S ε L₁ + (c₂ : EReal) := by
  have hle : ∀ (M : EuclideanSpace ℝ (Fin n) → ℝ) (d : ℝ),
      erealWcCVaR μ S ε (fun ξ ↦ M ξ + d) ≤ erealWcCVaR μ S ε M + (d : EReal) := fun M d ↦ by
    rw [erealWcCVaR_apply]; refine iSup₂_le fun P hP ↦ ?_
    rw [erealCVaR_add_const]
    exact add_le_add_left (le_biSup (fun Q ↦ erealCVaR Q ε M) hP) (d : EReal)
  refine le_antisymm (hle L₁ c₂) ?_
  have hsub := hle (fun ξ ↦ L₁ ξ + c₂) (-c₂)
  rw [show (fun ξ ↦ L₁ ξ + c₂ + -c₂) = L₁ by ext ξ; ring] at hsub
  simpa only [ereal_add_neg_cancel] using add_le_add_left hsub (c₂ : EReal)

/-- **Translation invariance of real worst-case CVaR** under `HasQuadGrowth`. -/
theorem wcCVaR_add_const {n : ℕ} {μ : EuclideanSpace ℝ (Fin n)} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    {L₁ : EuclideanSpace ℝ (Fin n) → ℝ} (hL₁ : HasQuadGrowth L₁) (c₂ : ℝ) :
    wcCVaR μ S ε (fun ξ ↦ L₁ ξ + c₂) = wcCVaR μ S ε L₁ + c₂ := by
  have hLc : HasQuadGrowth (fun ξ ↦ L₁ ξ + c₂) := hL₁.fun_add (hasQuadGrowth_const c₂)
  rw [← EReal.coe_eq_coe_iff, EReal.coe_add, coe_wcCVaR hS hε hLc, coe_wcCVaR hS hε hL₁]
  exact erealWcCVaR_add_const ε L₁ c₂

/-- Worst-case CVaR of a deterministic constant `c` equals `c` when `S.PosSemidef` and
`ε ∈ Set.Ioo 0 1`. -/
theorem wcCVaR_const {n : ℕ} {μ : EuclideanSpace ℝ (Fin n)} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) (c : ℝ) :
    wcCVaR μ S ε (fun _ ↦ c) = c := by
  have h := wcCVaR_add_const (μ := μ) hS hε (hasQuadGrowth_zero (n := n)) c
  rw [wcCVaR_zero hS hε, zero_add] at h; simpa using h

/-- The `ℝ`-submodule of measurable functions on `EuclideanSpace ℝ (Fin n)` with `HasQuadGrowth`. -/
def quadGrowthSubmodule (n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n) → ℝ) where
  carrier := {L | HasQuadGrowth L}
  zero_mem' := hasQuadGrowth_zero
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' c _ h := h.smul c

@[simp, grind =]
lemma mem_quadGrowthSubmodule_iff {n : ℕ} {L : EuclideanSpace ℝ (Fin n) → ℝ} :
    L ∈ quadGrowthSubmodule n ↔ HasQuadGrowth L := Iff.rfl

/-- Constant unit loss `1` in `quadGrowthSubmodule n`. -/
def quadGrowthUnit (n : ℕ) : quadGrowthSubmodule n := ⟨fun _ ↦ 1, hasQuadGrowth_const 1⟩

@[simp, grind =]
lemma coe_quadGrowthUnit (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    (quadGrowthUnit n : EuclideanSpace ℝ (Fin n) → ℝ) ξ = 1 := rfl

/-- Bundled worst-case CVaR risk functional on `quadGrowthSubmodule n`. -/
noncomputable def quadGrowthWcCVaR {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) (L : quadGrowthSubmodule n) : ℝ :=
  wcCVaR μ S ε L.1

/-- Function-level definitional identity for `quadGrowthWcCVaR`. -/
theorem quadGrowthWcCVaR_def {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) :
    quadGrowthWcCVaR μ S ε = fun L : quadGrowthSubmodule n ↦ wcCVaR μ S ε L.1 := rfl

@[simp, grind =]
lemma quadGrowthWcCVaR_apply {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) (L : quadGrowthSubmodule n) :
    quadGrowthWcCVaR μ S ε L = wcCVaR μ S ε L.1 := rfl

/-- **Bundled coherence of worst-case CVaR**: `quadGrowthWcCVaR μ S ε` satisfies
`ProbabilityTheory.IsCoherentRiskMeasure` on `quadGrowthSubmodule n` relative to `quadGrowthUnit n`
whenever `S.PosSemidef` and `ε ∈ Set.Ioo 0 1`. -/
theorem isCoherentRiskMeasure_quadGrowthWcCVaR {n : ℕ} {μ : EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    ProbabilityTheory.IsCoherentRiskMeasure (quadGrowthUnit n) (quadGrowthWcCVaR μ S ε) := by
  rw [ProbabilityTheory.isCoherentRiskMeasure_iff, ProbabilityTheory.isMonetaryRiskMeasure_iff]
  refine ⟨⟨fun L₁ L₂ hle ↦ wcCVaR_mono hS hε L₁.2 L₂.2 hle, fun L c ↦ ?_⟩,
    fun c hc L ↦ wcCVaR_const_mul_of_nonneg hS hε L.2 hc,
    fun L₁ L₂ ↦ wcCVaR_add_le hS hε L₁.2 L₂.2⟩
  simp only [quadGrowthWcCVaR_apply]
  have hfn : ((L + c • quadGrowthUnit n : quadGrowthSubmodule n) :
      EuclideanSpace ℝ (Fin n) → ℝ) = fun ξ ↦ L.1 ξ + c := by ext ξ; simp [quadGrowthUnit]
  rw [hfn, wcCVaR_add_const hS hε L.2 c]

end Coherence

/-! ### Element-wise vector operations -/

section VectorOps

/-- Element-wise vector inequality `∀ i : Fin p, u.ofLp i ≤ v.ofLp i`. -/
def VecLe {p : ℕ} (u v : EuclideanSpace ℝ (Fin p)) : Prop := ∀ i : Fin p, u.ofLp i ≤ v.ofLp i

/-- Definitional equality for `VecLe`. -/
theorem vecLe_def {p : ℕ} (u v : EuclideanSpace ℝ (Fin p)) :
    VecLe u v = (∀ i : Fin p, u.ofLp i ≤ v.ofLp i) := rfl

/-- Equivalence characterization of `VecLe`. -/
@[simp, grind =]
lemma vecLe_iff {p : ℕ} {u v : EuclideanSpace ℝ (Fin p)} :
    VecLe u v ↔ ∀ i : Fin p, u.ofLp i ≤ v.ofLp i := Iff.rfl

/-- Element-wise absolute value `i ↦ |v.ofLp i|` on `EuclideanSpace ℝ (Fin p)`. -/
noncomputable def vecAbs {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (fun i : Fin p ↦ |v.ofLp i|)

/-- Definitional equality for `vecAbs`. -/
theorem vecAbs_def {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    vecAbs v = WithLp.toLp 2 (fun i : Fin p ↦ |v.ofLp i|) := rfl

/-- Coordinatewise evaluation of `vecAbs`. -/
@[simp, grind =]
lemma vecAbs_apply {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    (vecAbs v).ofLp i = |v.ofLp i| := rfl

/-- Element-wise worst-case CVaR of `V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)`. -/
noncomputable def vecWcCVaR {n p : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    (V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (fun i : Fin p ↦ wcCVaR μ S ε (fun ξ ↦ (V ξ).ofLp i))

/-- Definitional equality for `vecWcCVaR`. -/
theorem vecWcCVaR_def {n p : ℕ} (μ : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ)
    (ε : ℝ) (V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) :
    vecWcCVaR μ S ε V = WithLp.toLp 2 (fun i : Fin p ↦ wcCVaR μ S ε (fun ξ ↦ (V ξ).ofLp i)) := rfl

/-- Coordinatewise evaluation of `vecWcCVaR`. -/
@[simp, grind =]
lemma vecWcCVaR_apply {n p : ℕ} (μ : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ)
    (ε : ℝ) (V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    (vecWcCVaR μ S ε V).ofLp i = wcCVaR μ S ε (fun ξ ↦ (V ξ).ofLp i) := rfl

end VectorOps

/-! ### Discrete-time control-affine dynamics and risk-aware control barrier functions -/

section ControlAffineAndRiskCBF

/-- One-step transition `f x + (g x).toEuclideanLin u + w` of a discrete-time control-affine
system subject to additive disturbance `w`. -/
noncomputable def controlAffineStep {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  f x + (g x).toEuclideanLin u + w

/-- Function-level definitional identity for `controlAffineStep`. -/
theorem controlAffineStep_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) :
    controlAffineStep f g = fun x u w ↦ f x + (g x).toEuclideanLin u + w := rfl

/-- Pointwise evaluation of `controlAffineStep`. -/
@[simp, grind =]
lemma controlAffineStep_apply {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin n)) :
    controlAffineStep f g x u w = f x + (g x).toEuclideanLin u + w := rfl

/-- Closed-loop trajectory bridge to `Dynamics.stateRollout`. -/
theorem isClosedLoopTrajectory_iff_eq_stateRollout {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (u_ctrl : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (w x : ℕ → EuclideanSpace ℝ (Fin n)) :
    (x 0 = x₀ ∧ ∀ t : ℕ, x (t + 1) = controlAffineStep f g (x t) (u_ctrl (x t)) (w t)) ↔
      x = Dynamics.stateRollout (fun _ z d ↦ controlAffineStep f g z (u_ctrl z) d) x₀ w :=
  Dynamics.isStateTrajectory_iff_eq_stateRollout
    (fun _ z d ↦ controlAffineStep f g z (u_ctrl z) d) x₀ w x

/-- Scalar superlevel safe set `{x | 0 ≤ h x}` on `EuclideanSpace ℝ (Fin n)`. -/
def safeSet {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | 0 ≤ h x}

/-- Definitional equality for `safeSet`. -/
theorem safeSet_def {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ) : safeSet h = {x | 0 ≤ h x} := rfl

/-- Membership in `safeSet h` holds if and only if `0 ≤ h x`. -/
@[simp, grind =]
lemma mem_safeSet_iff {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ safeSet h ↔ 0 ≤ h x := Iff.rfl

/-- Vector/polytopic superlevel safe set `{x | VecLe 0 (h x)}` on `EuclideanSpace ℝ (Fin n)`. -/
def polySafeSet {n p : ℕ} (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) :
    Set (EuclideanSpace ℝ (Fin n)) := {x | VecLe 0 (h x)}

/-- Definitional equality for `polySafeSet`. -/
theorem polySafeSet_def {n p : ℕ} (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) :
    polySafeSet h = {x | VecLe 0 (h x)} := rfl

/-- Membership in `polySafeSet h` holds if and only if `VecLe 0 (h x)`. -/
@[simp, grind =]
lemma mem_polySafeSet_iff {n p : ℕ} {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {x : EuclideanSpace ℝ (Fin n)} : x ∈ polySafeSet h ↔ VecLe 0 (h x) := Iff.rfl

/-- Pointwise risk-aware control barrier admissibility of control input `u` at state `x`. -/
def IsRiskCBFAdmissible {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (S_w : Matrix (Fin n) (Fin n) ℝ)
    (ε α : ℝ) (h : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) : Prop :=
  erealWcCVaR 0 S_w ε (fun w ↦ -h (controlAffineStep f g x u w)) ≤ (-(α * h x) : EReal)

/-- Definitional equality for `IsRiskCBFAdmissible`. -/
theorem isRiskCBFAdmissible_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (S_w : Matrix (Fin n) (Fin n) ℝ)
    (ε α : ℝ) (h : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) :
    IsRiskCBFAdmissible f g S_w ε α h x u =
      (erealWcCVaR 0 S_w ε (fun w ↦ -h (controlAffineStep f g x u w)) ≤ (-(α * h x) : EReal)) := rfl

/-- Equivalence characterization of `IsRiskCBFAdmissible`. -/
@[simp, grind =]
lemma isRiskCBFAdmissible_iff {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ} {S_w : Matrix (Fin n) (Fin n) ℝ}
    {ε α : ℝ} {h : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin m)} :
    IsRiskCBFAdmissible f g S_w ε α h x u ↔
      erealWcCVaR 0 S_w ε (fun w ↦ -h (controlAffineStep f g x u w)) ≤ (-(α * h x) : EReal) :=
  Iff.rfl

/-- Real equivalence of `IsRiskCBFAdmissible` under `HasQuadGrowth`, `S_w.PosSemidef`, and
`ε ∈ Set.Ioo 0 1`. -/
theorem isRiskCBFAdmissible_iff_wcCVaR {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ} {S_w : Matrix (Fin n) (Fin n) ℝ}
    (hS : S_w.PosSemidef) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) (α : ℝ)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin m)}
    (hL : HasQuadGrowth (fun w ↦ -h (controlAffineStep f g x u w))) :
    IsRiskCBFAdmissible f g S_w ε α h x u ↔
      wcCVaR 0 S_w ε (fun w ↦ -h (controlAffineStep f g x u w)) ≤ -α * h x := by
  rw [isRiskCBFAdmissible_iff, ← coe_wcCVaR hS hε hL, ← EReal.coe_mul, ← EReal.coe_neg,
    EReal.coe_le_coe_iff, neg_mul]

/-- Discrete-time risk-aware control barrier function (`IsRiskAwareCBF`). -/
def IsRiskAwareCBF {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (S_w : Matrix (Fin n) (Fin n) ℝ)
    (ε : ℝ) (h : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ α ∈ Set.Icc (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin n),
    ∃ u : EuclideanSpace ℝ (Fin m), IsRiskCBFAdmissible f g S_w ε α h x u

/-- Definitional equality for `IsRiskAwareCBF`. -/
theorem isRiskAwareCBF_def {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (S_w : Matrix (Fin n) (Fin n) ℝ)
    (ε : ℝ) (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsRiskAwareCBF f g S_w ε h =
      (∃ α ∈ Set.Icc (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin n),
        ∃ u : EuclideanSpace ℝ (Fin m), IsRiskCBFAdmissible f g S_w ε α h x u) := rfl

/-- Equivalence characterization of `IsRiskAwareCBF`. -/
@[simp, grind =]
lemma isRiskAwareCBF_iff {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ} {S_w : Matrix (Fin n) (Fin n) ℝ}
    {ε : ℝ} {h : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsRiskAwareCBF f g S_w ε h ↔
      ∃ α ∈ Set.Icc (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin n),
        ∃ u : EuclideanSpace ℝ (Fin m), IsRiskCBFAdmissible f g S_w ε α h x u := Iff.rfl

/-- Polytopic risk-aware control barrier admissibility across all `p` components of `h`. -/
def IsPolyRiskCBFAdmissible {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (S_w : Matrix (Fin n) (Fin n) ℝ)
    (ε α : ℝ) (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ i : Fin p, IsRiskCBFAdmissible f g S_w ε α (fun z ↦ (h z).ofLp i) x u

/-- Definitional equality for `IsPolyRiskCBFAdmissible`. -/
theorem isPolyRiskCBFAdmissible_def {n m p : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (S_w : Matrix (Fin n) (Fin n) ℝ)
    (ε α : ℝ) (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    IsPolyRiskCBFAdmissible f g S_w ε α h x u =
      (∀ i : Fin p, IsRiskCBFAdmissible f g S_w ε α (fun z ↦ (h z).ofLp i) x u) := rfl

/-- Equivalence characterization of `IsPolyRiskCBFAdmissible`. -/
@[simp, grind =]
lemma isPolyRiskCBFAdmissible_iff {n m p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ} {S_w : Matrix (Fin n) (Fin n) ℝ}
    {ε α : ℝ} {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)} :
    IsPolyRiskCBFAdmissible f g S_w ε α h x u ↔
      ∀ i : Fin p, IsRiskCBFAdmissible f g S_w ε α (fun z ↦ (h z).ofLp i) x u := Iff.rfl

end ControlAffineAndRiskCBF

end Papers.arxiv_2308_14265
