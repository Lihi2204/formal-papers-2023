module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Herdegen, Cosimo Munari, "An
   elementary proof of the dual representation of Expected Shortfall", arXiv:2306.14506 (v1),
   https://arxiv.org/abs/2306.14506. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14506.Quantiles
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Elementary Properties of Expected Shortfall (Proposition 1)

Formalization of Section 2 (`\label{prop:ES}`, Proposition 1) of Martin Herdegen and Cosimo Munari,
*An elementary proof of the dual representation of Expected Shortfall* (`arXiv:2306.14506v1`).

## Main statements

- `Papers.«arxiv-2306.14506».integrableOn_vaR`: integrability of `β ↦ VaR_β(X)` on `(0, α)` for
  `X ∈ L^1(P)` and `α ∈ (0, 1)`, showing `ES_α(X)` is well defined in `ℝ` (Proposition 1(a)).
- `Papers.«arxiv-2306.14506».es_mono_ae`: monotonicity `ES_α(X) ≤ ES_α(Y)` when `Y ≤ X` `P`-a.s.
  (Proposition 1(b)).
- `Papers.«arxiv-2306.14506».es_add_const`: cash invariance `ES_α(X + c) = ES_α(X) - c`
  (Proposition 1(c)).
- `Papers.«arxiv-2306.14506».monotone_es_of_antitone`: monotonicity of `n ↦ ES_α(X_n)` along an
  antitone sequence `X_{n+1} ≤ X_n`.
- `Papers.«arxiv-2306.14506».tendsto_es_of_tendsto_ae`: upward continuity
  `ES_α(X_n) ↑ ES_α(Y)` when `X_n ↓ Y` `P`-a.s. (Proposition 1(d)).
- `Papers.«arxiv-2306.14506».exists_nat_es_min_eq`: truncation invariance
  `ES_α(X) = ES_α(min{X, m})` for all `m ≥ k` (Proposition 1(e)).

## Source correspondence

- Section 2, Proposition 1 (p. 3, `\label{prop:ES}`).
-/

namespace Papers.arxiv_2306_14506

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

public section

section ESProperties

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Proposition 1(a)**: for `X ∈ L^1(P)` and `α ∈ (0, 1)`, `β ↦ VaR_β(X)` is integrable on
`(0, α)`, so `ES_α(X)` is well defined as a finite Lebesgue integral in `ℝ`. -/
theorem integrableOn_vaR {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Integrable X P) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    IntegrableOn (fun β ↦ vaR P β X) (Set.Ioo 0 α) := by
  have hrew : (fun β ↦ vaR P β X) = fun β ↦ -upperQuantile P β X :=
    funext fun β ↦ vaR_apply P β X
  rw [hrew]
  exact (integrableOn_upperQuantile hX).neg.mono_set (Set.Ioo_subset_Ioo_right hα.2.le)

/-- **Proposition 1(b)**: monotonicity `ES_α(X) ≤ ES_α(Y)` when `Y ≤ X` `P`-almost surely. -/
theorem es_mono_ae {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : Integrable X P) (hY : Integrable Y P) (hYX : Y ≤ᵐ[P] X)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    es P α X ≤ es P α Y := by
  rw [es_apply, es_apply]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hα.1.le)
  refine setIntegral_mono_on (integrableOn_vaR hX hα) (integrableOn_vaR hY hα)
    measurableSet_Ioo fun β hβ ↦ ?_
  have hβ1 : β ∈ Set.Ioo 0 1 := ⟨hβ.1, hβ.2.trans hα.2⟩
  rw [vaR_apply, vaR_apply]
  exact neg_le_neg (upperQuantile_mono_ae hX.aemeasurable hY.aemeasurable hYX hβ1)

/-- **Proposition 1(c)**: cash invariance `ES_α(X + c) = ES_α(X) - c`. -/
theorem es_add_const {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Integrable X P) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (c : ℝ) :
    es P α (fun ω ↦ X ω + c) = es P α X - c := by
  have hcongr :
      ∫ β in Set.Ioo 0 α, vaR P β (fun ω ↦ X ω + c) =
        ∫ β in Set.Ioo 0 α, (vaR P β X - c) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun β hβ ↦ ?_
    have hβ1 : β ∈ Set.Ioo 0 1 := ⟨hβ.1, hβ.2.trans hα.2⟩
    rw [vaR_apply, vaR_apply, upperQuantile_add_const hX.aemeasurable hβ1 c]
    ring
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ c) (Set.Ioo 0 α) :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hvol : volume.real (Set.Ioo (0 : ℝ) α) = α := by
    simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hα.1.le]
  rw [es_apply, es_apply, hcongr, integral_sub (integrableOn_vaR hX hα) hconst_int,
    setIntegral_const, hvol, smul_eq_mul, mul_sub, inv_mul_cancel_left₀ hα.1.ne']

/-- Monotonicity of `n ↦ ES_α(X_n)` along an antitone sequence `X_{n+1} ≤ X_n`. -/
theorem monotone_es_of_antitone {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ n, Integrable (X n) P) (hanti : ∀ n, X (n + 1) ≤ X n)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    Monotone (fun n ↦ es P α (X n)) := by
  have hX_anti : Antitone X := antitone_nat_of_succ_le hanti
  intro m n hmn
  exact es_mono_ae (hX m) (hX n) (ae_of_all _ fun ω ↦ hX_anti hmn ω) hα

/-- **Proposition 1(d)**: upward continuity `ES_α(X_n) ↑ ES_α(Y)` when `X_n ↓ Y`
`P`-almost surely. -/
theorem tendsto_es_of_tendsto_ae {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} (hX : ∀ n, Integrable (X n) P) (hY : Integrable Y P)
    (hanti : ∀ n, X (n + 1) ≤ X n)
    (htend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (nhds (Y ω)))
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    Tendsto (fun n ↦ es P α (X n)) atTop (nhds (es P α Y)) := by
  have hX_anti : Antitone X := antitone_nat_of_succ_le hanti
  have hY_le : ∀ n, Y ≤ᵐ[P] X n := by
    intro n
    filter_upwards [htend] with ω hω
    exact le_of_tendsto' (hω.comp (tendsto_add_atTop_nat n)) fun k ↦
      hX_anti (Nat.le_add_left n k) ω
  have hdom_int :
      IntegrableOn (fun β ↦ |upperQuantile P β (X 0)| + |upperQuantile P β Y|) (Set.Ioo 0 α) :=
    ((integrableOn_abs_upperQuantile (hX 0)).add (integrableOn_abs_upperQuantile hY)).mono_set
      (Set.Ioo_subset_Ioo_right hα.2.le)
  have hbound : ∀ n, ∀ᵐ β ∂volume.restrict (Set.Ioo 0 α),
      ‖vaR P β (X n)‖ ≤ |upperQuantile P β (X 0)| + |upperQuantile P β Y| := by
    intro n
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine ae_of_all _ fun β hβ ↦ ?_
    have hβ1 : β ∈ Set.Ioo 0 1 := ⟨hβ.1, hβ.2.trans hα.2⟩
    have hq_lo : upperQuantile P β Y ≤ upperQuantile P β (X n) :=
      upperQuantile_mono_ae (hX n).aemeasurable hY.aemeasurable (hY_le n) hβ1
    have hq_hi : upperQuantile P β (X n) ≤ upperQuantile P β (X 0) :=
      upperQuantile_mono_ae (hX 0).aemeasurable (hX n).aemeasurable
        (ae_of_all _ fun ω ↦ hX_anti (Nat.zero_le n) ω) hβ1
    rw [vaR_apply, Real.norm_eq_abs, abs_neg]
    rcases le_or_gt 0 (upperQuantile P β (X n)) with hnn | hneg
    · rw [abs_of_nonneg hnn]
      exact (hq_hi.trans (le_abs_self _)).trans (le_add_of_nonneg_right (abs_nonneg _))
    · rw [abs_of_neg hneg]
      exact ((neg_le_neg hq_lo).trans (neg_le_abs _)).trans (le_add_of_nonneg_left (abs_nonneg _))
  have hlim : ∀ᵐ β ∂volume.restrict (Set.Ioo 0 α),
      Tendsto (fun n ↦ vaR P β (X n)) atTop (nhds (vaR P β Y)) := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine ae_of_all _ fun β hβ ↦ ?_
    have hβ1 : β ∈ Set.Ioo 0 1 := ⟨hβ.1, hβ.2.trans hα.2⟩
    rw [vaR_apply]
    simp_rw [vaR_apply]
    exact (tendsto_upperQuantile_of_tendsto_ae (fun n ↦ (hX n).aemeasurable) hY.aemeasurable
      hanti htend hβ1).neg
  have hint_tend :
      Tendsto (fun n ↦ ∫ β in Set.Ioo 0 α, vaR P β (X n)) atTop
        (nhds (∫ β in Set.Ioo 0 α, vaR P β Y)) :=
    tendsto_integral_of_dominated_convergence
      (fun β ↦ |upperQuantile P β (X 0)| + |upperQuantile P β Y|)
      (fun n ↦ (measurable_vaR P (X n)).aestronglyMeasurable)
      hdom_int hbound hlim
  simp_rw [es_apply]
  exact tendsto_const_nhds.mul hint_tend

/-- **Proposition 1(e)**: for `X ∈ L^1(P)` and `α ∈ (0, 1)`, there exists `k : ℕ` such that
`ES_α(X) = ES_α(min{X, m})` for all `m ≥ k`. -/
theorem exists_nat_es_min_eq {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Integrable X P) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    ∃ k : ℕ, ∀ m : ℝ, (k : ℝ) ≤ m →
      es P α X = es P α (fun ω ↦ min (X ω) m) := by
  obtain ⟨k, hk⟩ := exists_nat_upperQuantile_min_eq hX.aemeasurable hα
  refine ⟨k, fun m hm ↦ ?_⟩
  rw [es_apply, es_apply]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun β hβ ↦ ?_
  rw [vaR_apply, vaR_apply, hk β hβ m hm]

end ESProperties

end

end Papers.arxiv_2306_14506
