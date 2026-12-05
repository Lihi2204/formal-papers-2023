module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: AmirEmad Ghassami, Yunshu Zhang, Ilya
   Shpitser, Eric Tchetgen Tchetgen, "Partial Identification of Causal Effects Using Proxy
   Variables", arXiv:2304.04374 (v1), https://arxiv.org/abs/2304.04374v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04374.LogSumExp
public import Papers.arxiv_2304_04374.SingleProxy
public import Papers.arxiv_2304_04374.TreatmentProxy

/-!
# Smooth LogSumExp Partial Identification Bounds and Bootstrap Intervals (`arXiv:2304.04374v1`)

This module formalizes Corollary 3 (, lines 614--632) and the smooth
bootstrap pivot confidence intervals $C_{W_n}(\alpha)$ and $C_{Z_n}(\alpha)$ (lines 634--647) from
Section 5 of *Partial Identification of Causal Effects Using Proxy Variables*
(`arXiv:2304.04374v1`) by AmirEmad Ghassami, Yunshu Zhang, Ilya Shpitser, and Eric Tchetgen
Tchetgen under standard Lean axioms.

## Main declarations

- Smooth outcome-proxy bounds (Corollary 3(a)):
  `rW`, `rW_def`, `rW_neg_le_outcomeProxyMinRatio`,
  `outcomeProxyMinRatio_sub_log_card_div_le_rW_neg`, `outcomeProxyMaxRatio_le_rW`,
  `rW_le_outcomeProxyMaxRatio_add_log_card_div`, `tendsto_rW_neg_atTop`, `tendsto_rW_atTop`,
  `psiLW`, `psiLW_def`, `psiUW`, `psiUW_def`,
  `psiLW_le_outcomeProxyCondLowerBound`, `outcomeProxyCondUpperBound_le_psiUW`,
  `psiLW_le_condPotentialOutcomeMean`, `condPotentialOutcomeMean_le_psiUW`,
  `smoothOutcomeProxy_condPotentialOutcomeMean_bounds`,
  `tendsto_psiLW_atTop`, `tendsto_psiUW_atTop`,
  `bootstrapConfidenceIntervalW`, `bootstrapConfidenceIntervalW_def`,
  `mem_bootstrapConfidenceIntervalW_iff`,
  `condPotentialOutcomeMean_mem_bootstrapConfidenceIntervalW`.
- Smooth treatment-proxy bounds (Corollary 3(b)):
  `rZ`, `rZ_def`, `rZ_neg_le_treatmentProxyMinOutcome`,
  `treatmentProxyMinOutcome_sub_log_card_div_le_rZ_neg`, `treatmentProxyMaxOutcome_le_rZ`,
  `rZ_le_treatmentProxyMaxOutcome_add_log_card_div`, `tendsto_rZ_neg_atTop`, `tendsto_rZ_atTop`,
  `psiLZ`, `psiLZ_def`, `psiUZ`, `psiUZ_def`,
  `psiLZ_le_treatmentProxyCondLowerBound`, `treatmentProxyCondUpperBound_le_psiUZ`,
  `psiLZ_le_condPotentialOutcomeMean`, `condPotentialOutcomeMean_le_psiUZ`,
  `smoothTreatmentProxy_condPotentialOutcomeMean_bounds`,
  `tendsto_psiLZ_atTop`, `tendsto_psiUZ_atTop`,
  `bootstrapConfidenceIntervalZ`, `bootstrapConfidenceIntervalZ_def`,
  `mem_bootstrapConfidenceIntervalZ_iff`,
  `condPotentialOutcomeMean_mem_bootstrapConfidenceIntervalZ`.

## Source correspondence

- Section 5, Corollary 3(a) (, lines 618--624) and
  bootstrap confidence interval $C_{W_n}(\alpha)$ (lines 634--640):
  `rW`, `psiLW`, `psiUW`, `smoothOutcomeProxy_condPotentialOutcomeMean_bounds`,
  `tendsto_psiLW_atTop`, `tendsto_psiUW_atTop`, `bootstrapConfidenceIntervalW`,
  `condPotentialOutcomeMean_mem_bootstrapConfidenceIntervalW`.
- Section 5, Corollary 3(b) (, lines 625--632) and
  bootstrap confidence interval $C_{Z_n}(\alpha)$ (lines 641--647):
  `rZ`, `psiLZ`, `psiUZ`, `smoothTreatmentProxy_condPotentialOutcomeMean_bounds`,
  `tendsto_psiLZ_atTop`, `tendsto_psiUZ_atTop`, `bootstrapConfidenceIntervalZ`,
  `condPotentialOutcomeMean_mem_bootstrapConfidenceIntervalZ`.

## Formalization Notes

None.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2304_04374

public section

private theorem tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {g : ι → ℝ}
    (h : ∀ i ∈ s, Tendsto (f i) atTop (nhds (g i))) :
    Tendsto (fun α : ℝ ↦ ∑ i ∈ s, f i α) atTop (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-! ### Section 5, Corollary 3(a): Smooth Outcome-Proxy Partial Identification Bounds -/

section SmoothOutcomeProxyBounds

variable {Ω 𝒲 𝒳 𝒰 : Type*} [MeasurableSpace Ω]

/-- Smooth LogSumExp approximation
$r_W(x; \alpha) = \mathrm{LSE}\big(\big\{\frac{p(W = w \mid A = 1-a, X = x)}
{p(W = w \mid A = a, X = x)}\big\}_{w \in \mathcal{W}}; \alpha\big)$
of the outcome-proxy conditional probability ratio over $\mathcal{W}$ at covariate stratum $x$. -/
noncomputable def rW [Fintype 𝒲] (μ : Measure Ω) (W : Ω → 𝒲) (A : Ω → Bool) (X : Ω → 𝒳)
    (a : Bool) (α : ℝ) (x : 𝒳) : ℝ :=
  scaledLSE Finset.univ α (fun w ↦
    condProbEvent μ {ω | W ω = w} {ω | A ω = !a ∧ X ω = x} /
      condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x})

/-- Definitional expansion of `rW`. -/
theorem rW_def [Fintype 𝒲] (μ : Measure Ω) (W : Ω → 𝒲) (A : Ω → Bool) (X : Ω → 𝒳)
    (a : Bool) (α : ℝ) (x : 𝒳) :
    rW μ W A X a α x =
      scaledLSE Finset.univ α (fun w ↦
        condProbEvent μ {ω | W ω = w} {ω | A ω = !a ∧ X ω = x} /
          condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x}) := by rfl

/-- For `α > 0`, $r_W(x; -\alpha)$ bounds `outcomeProxyMinRatio` from below. -/
theorem rW_neg_le_outcomeProxyMinRatio [Fintype 𝒲] [Nonempty 𝒲] (μ : Measure Ω)
    (W : Ω → 𝒲) (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) {α : ℝ} (hα : 0 < α) (x : 𝒳) :
    rW μ W A X a (-α) x ≤ outcomeProxyMinRatio μ W A X a x := by
  rw [rW_def, outcomeProxyMinRatio_def]
  exact scaledLSE_neg_le_inf' Finset.univ_nonempty hα _

/-- Lower sandwich bound for $r_W(x; -\alpha)$ when `α > 0`:
$\mathrm{outcomeProxyMinRatio} - \frac{\log |\mathcal{W}|}{\alpha} \le r_W(x; -\alpha)$. -/
theorem outcomeProxyMinRatio_sub_log_card_div_le_rW_neg [Fintype 𝒲] [Nonempty 𝒲]
    (μ : Measure Ω) (W : Ω → 𝒲) (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) {α : ℝ} (hα : 0 < α)
    (x : 𝒳) :
    outcomeProxyMinRatio μ W A X a x - Real.log (Fintype.card 𝒲) / α ≤ rW μ W A X a (-α) x := by
  simpa only [rW_def, outcomeProxyMinRatio_def, Finset.card_univ] using
    inf'_sub_log_card_div_le_scaledLSE_neg Finset.univ_nonempty hα (fun w : 𝒲 ↦
      condProbEvent μ {ω | W ω = w} {ω | A ω = !a ∧ X ω = x} /
        condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x})

/-- For `α > 0`, $r_W(x; \alpha)$ bounds `outcomeProxyMaxRatio` from above. -/
theorem outcomeProxyMaxRatio_le_rW [Fintype 𝒲] [Nonempty 𝒲] (μ : Measure Ω)
    (W : Ω → 𝒲) (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) {α : ℝ} (hα : 0 < α) (x : 𝒳) :
    outcomeProxyMaxRatio μ W A X a x ≤ rW μ W A X a α x := by
  rw [rW_def, outcomeProxyMaxRatio_def]
  exact sup'_le_scaledLSE Finset.univ_nonempty hα _

/-- Upper sandwich bound for $r_W(x; \alpha)$ when `α > 0`:
$r_W(x; \alpha) \le \mathrm{outcomeProxyMaxRatio} + \frac{\log |\mathcal{W}|}{\alpha}$. -/
theorem rW_le_outcomeProxyMaxRatio_add_log_card_div [Fintype 𝒲] [Nonempty 𝒲]
    (μ : Measure Ω) (W : Ω → 𝒲) (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) {α : ℝ} (hα : 0 < α)
    (x : 𝒳) :
    rW μ W A X a α x ≤ outcomeProxyMaxRatio μ W A X a x + Real.log (Fintype.card 𝒲) / α := by
  simpa only [rW_def, outcomeProxyMaxRatio_def, Finset.card_univ] using
    scaledLSE_le_sup'_add Finset.univ_nonempty hα (fun w : 𝒲 ↦
      condProbEvent μ {ω | W ω = w} {ω | A ω = !a ∧ X ω = x} /
        condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x})

/-- As $\alpha \to +\infty$, $r_W(x; -\alpha)$ converges to `outcomeProxyMinRatio`. -/
theorem tendsto_rW_neg_atTop [Fintype 𝒲] [Nonempty 𝒲] (μ : Measure Ω)
    (W : Ω → 𝒲) (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) (x : 𝒳) :
    Tendsto (fun α : ℝ ↦ rW μ W A X a (-α) x) atTop
      (nhds (outcomeProxyMinRatio μ W A X a x)) := by
  simp_rw [rW_def, outcomeProxyMinRatio_def]
  exact tendsto_scaledLSE_neg_atTop Finset.univ_nonempty _

/-- As $\alpha \to +\infty$, $r_W(x; \alpha)$ converges to `outcomeProxyMaxRatio`. -/
theorem tendsto_rW_atTop [Fintype 𝒲] [Nonempty 𝒲] (μ : Measure Ω)
    (W : Ω → 𝒲) (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) (x : 𝒳) :
    Tendsto (fun α : ℝ ↦ rW μ W A X a α x) atTop (nhds (outcomeProxyMaxRatio μ W A X a x)) := by
  simp_rw [rW_def, outcomeProxyMaxRatio_def]
  exact tendsto_scaledLSE_atTop Finset.univ_nonempty _

/-- Smooth outcome-proxy lower bound
$\psi_{LW}(\alpha) = \mathrm{LSE}\big(\big\{\inf \mathcal{Y},\;
\mathbb{E}[r_W(X; -\alpha)\mathbb{E}[Y \mid A = a, X] \mid A = 1-a]\big\}; \alpha\big)
- \frac{\log 2}{\alpha}$
on $\mathbb{E}[Y^{(A=a)} \mid A = 1-a]$. -/
noncomputable def psiLW [Fintype 𝒲] (μ : Measure Ω) (Y : Ω → ℝ) (W : Ω → 𝒲)
    (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) (yMin α : ℝ) : ℝ :=
  pairLSE α yMin (condExpEvent μ (fun ω ↦ rW μ W A X a (-α) (X ω) *
    condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω}) {ω | A ω = !a}) - Real.log 2 / α

/-- Definitional expansion of `psiLW`. -/
theorem psiLW_def [Fintype 𝒲] (μ : Measure Ω) (Y : Ω → ℝ) (W : Ω → 𝒲)
    (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) (yMin α : ℝ) :
    psiLW μ Y W A X a yMin α =
      pairLSE α yMin (condExpEvent μ (fun ω ↦ rW μ W A X a (-α) (X ω) *
        condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω}) {ω | A ω = !a}) - Real.log 2 / α := by rfl

/-- Smooth outcome-proxy upper bound
$\psi_{UW}(\alpha) = \mathrm{LSE}\big(\big\{\sup \mathcal{Y},\;
\mathbb{E}[r_W(X; \alpha)\mathbb{E}[Y \mid A = a, X] \mid A = 1-a]\big\}; -\alpha\big)
+ \frac{\log 2}{\alpha}$
on $\mathbb{E}[Y^{(A=a)} \mid A = 1-a]$. -/
noncomputable def psiUW [Fintype 𝒲] (μ : Measure Ω) (Y : Ω → ℝ) (W : Ω → 𝒲)
    (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) (yMax α : ℝ) : ℝ :=
  pairLSE (-α) yMax (condExpEvent μ (fun ω ↦ rW μ W A X a α (X ω) *
    condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω}) {ω | A ω = !a}) + Real.log 2 / α

/-- Definitional expansion of `psiUW`. -/
theorem psiUW_def [Fintype 𝒲] (μ : Measure Ω) (Y : Ω → ℝ) (W : Ω → 𝒲)
    (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) (yMax α : ℝ) :
    psiUW μ Y W A X a yMax α =
      pairLSE (-α) yMax (condExpEvent μ (fun ω ↦ rW μ W A X a α (X ω) *
        condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω}) {ω | A ω = !a}) + Real.log 2 / α := by rfl

/-- For `α > 0`, the smooth lower bound $\psi_{LW}(\alpha)$ is bounded above by the exact
non-smooth lower bound `outcomeProxyCondLowerBound` whenever the stratum conditional expectations
$\mathbb{E}[Y \mid A = a, X = x]$ are nonnegative. -/
theorem psiLW_le_outcomeProxyCondLowerBound [Fintype 𝒲] [Nonempty 𝒲] [Finite 𝒳]
    {μ : Measure Ω} {Y : Ω → ℝ} {W : Ω → 𝒲} {A : Ω → Bool} {X : Ω → 𝒳}
    (a : Bool) (yMin : ℝ) {α : ℝ} (hα : 0 < α) (hX : ∀ x, MeasurableSet {ω | X ω = x})
    (hY_nonneg : ∀ x, 0 ≤ condExpEvent μ Y {ω | A ω = a ∧ X ω = x}) :
    psiLW μ Y W A X a yMin α ≤ outcomeProxyCondLowerBound μ Y W A X a yMin := by
  cases nonempty_fintype 𝒳
  rw [psiLW_def, outcomeProxyCondLowerBound_def]
  refine (pairLSE_sub_log_two_div_le_max hα _ _).trans (max_le_max_left yMin ?_)
  rw [condExpEvent_comp_eq_sum μ X hX
      (fun x ↦ rW μ W A X a (-α) x * condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = x}),
    condExpEvent_comp_eq_sum μ X hX
      (fun x ↦ outcomeProxyMinRatio μ W A X a x * condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = x})]
  refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (rW_neg_le_outcomeProxyMinRatio μ W A X a hα x) (hY_nonneg x))
    (condProbEvent_nonneg μ _ _)

/-- For `α > 0`, the smooth upper bound $\psi_{UW}(\alpha)$ bounds the exact non-smooth upper bound
`outcomeProxyCondUpperBound` from above whenever the stratum conditional expectations
$\mathbb{E}[Y \mid A = a, X = x]$ are nonnegative. -/
theorem outcomeProxyCondUpperBound_le_psiUW [Fintype 𝒲] [Nonempty 𝒲] [Finite 𝒳]
    {μ : Measure Ω} {Y : Ω → ℝ} {W : Ω → 𝒲} {A : Ω → Bool} {X : Ω → 𝒳}
    (a : Bool) (yMax : ℝ) {α : ℝ} (hα : 0 < α) (hX : ∀ x, MeasurableSet {ω | X ω = x})
    (hY_nonneg : ∀ x, 0 ≤ condExpEvent μ Y {ω | A ω = a ∧ X ω = x}) :
    outcomeProxyCondUpperBound μ Y W A X a yMax ≤ psiUW μ Y W A X a yMax α := by
  cases nonempty_fintype 𝒳
  rw [psiUW_def, outcomeProxyCondUpperBound_def]
  refine (min_le_min_left yMax ?_).trans (min_le_pairLSE_neg_add_log_two_div hα _ _)
  rw [condExpEvent_comp_eq_sum μ X hX
      (fun x ↦ outcomeProxyMaxRatio μ W A X a x * condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = x}),
    condExpEvent_comp_eq_sum μ X hX
      (fun x ↦ rW μ W A X a α x * condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = x})]
  refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (outcomeProxyMaxRatio_le_rW μ W A X a hα x) (hY_nonneg x))
    (condProbEvent_nonneg μ _ _)

/-- Smooth outcome-proxy lower bound $\psi_{LW}(\alpha) \le \mathbb{E}[Y^{(A=a)} \mid A = 1-a]$
for any $\alpha > 0$ under the outcome-proxy partial identification assumptions. -/
theorem psiLW_le_condPotentialOutcomeMean {μ : Measure Ω}
    [IsFiniteMeasure μ] [MeasurableSpace 𝒲] [MeasurableSingletonClass 𝒲]
    [Fintype 𝒲] [Nonempty 𝒲] [Finite 𝒳] [Finite 𝒰]
    {Ypot : Bool → Ω → ℝ} {Y : Ω → ℝ} {W : Ω → 𝒲} {A : Ω → Bool} {X : Ω → 𝒳} {U : Ω → 𝒰}
    {yMin α : ℝ} (hProxy : IsOutcomeConfoundingProxy μ W A X U)
    (hHasBridge : HasOutcomeBridgeFunction μ Y W A X U)
    (hModel : IsLatentExchangeableModel μ Ypot Y A X U)
    (a : Bool) (hα : 0 < α) (hA : Measurable A) (hYa_meas : Measurable (Ypot a))
    (hYa_int : Integrable (Ypot a) (μ[|{ω | A ω = !a}]))
    (hY_int : ∀ x, Integrable Y (μ[|{ω | A ω = a ∧ X ω = x}]))
    (hW : ∀ w, MeasurableSet {ω | W ω = w}) (hX : ∀ x, MeasurableSet {ω | X ω = x})
    (hU : ∀ u, MeasurableSet {ω | U ω = u}) (hAna : μ {ω | A ω = !a} ≠ 0)
    (hyMin : ∀ ω, yMin ≤ Ypot a ω)
    (hposW : ∀ w x, 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x}) :
    psiLW μ Y W A X a yMin α ≤ condPotentialOutcomeMean μ Ypot A a (!a) :=
  (psiLW_le_outcomeProxyCondLowerBound a yMin hα hX fun x ↦
    condExpEvent_obs_nonneg_of_hasOutcomeBridge hHasBridge a x hA (hY_int x) hW hX hU).trans
    (outcomeProxyCondLowerBound_le_condPotentialOutcomeMean hProxy hHasBridge hModel a hA
      hYa_meas hYa_int hY_int hW hX hU hAna hyMin hposW)

/-- Smooth outcome-proxy upper bound $\mathbb{E}[Y^{(A=a)} \mid A = 1-a] \le \psi_{UW}(\alpha)$
for any $\alpha > 0$ under the outcome-proxy partial identification assumptions. -/
theorem condPotentialOutcomeMean_le_psiUW {μ : Measure Ω}
    [IsFiniteMeasure μ] [MeasurableSpace 𝒲] [MeasurableSingletonClass 𝒲]
    [Fintype 𝒲] [Nonempty 𝒲] [Finite 𝒳] [Finite 𝒰]
    {Ypot : Bool → Ω → ℝ} {Y : Ω → ℝ} {W : Ω → 𝒲} {A : Ω → Bool} {X : Ω → 𝒳} {U : Ω → 𝒰}
    {yMax α : ℝ} (hProxy : IsOutcomeConfoundingProxy μ W A X U)
    (hHasBridge : HasOutcomeBridgeFunction μ Y W A X U)
    (hModel : IsLatentExchangeableModel μ Ypot Y A X U)
    (a : Bool) (hα : 0 < α) (hA : Measurable A) (hYa_meas : Measurable (Ypot a))
    (hYa_int : Integrable (Ypot a) (μ[|{ω | A ω = !a}]))
    (hY_int : ∀ x, Integrable Y (μ[|{ω | A ω = a ∧ X ω = x}]))
    (hW : ∀ w, MeasurableSet {ω | W ω = w}) (hX : ∀ x, MeasurableSet {ω | X ω = x})
    (hU : ∀ u, MeasurableSet {ω | U ω = u}) (hAna : μ {ω | A ω = !a} ≠ 0)
    (hyMax : ∀ ω, Ypot a ω ≤ yMax)
    (hposW : ∀ w x, 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x}) :
    condPotentialOutcomeMean μ Ypot A a (!a) ≤ psiUW μ Y W A X a yMax α :=
  (condPotentialOutcomeMean_le_outcomeProxyCondUpperBound hProxy hHasBridge hModel a hA
    hYa_meas hYa_int hY_int hW hX hU hAna hyMax hposW).trans
    (outcomeProxyCondUpperBound_le_psiUW a yMax hα hX fun x ↦
      condExpEvent_obs_nonneg_of_hasOutcomeBridge hHasBridge a x hA (hY_int x) hW hX hU)

/-- Two-sided smooth outcome-proxy bounds
$\psi_{LW}(\alpha) \le \mathbb{E}[Y^{(A=a)} \mid A = 1-a] \le \psi_{UW}(\alpha)$
for any $\alpha > 0$ under the outcome-proxy partial identification assumptions. -/
theorem smoothOutcomeProxy_condPotentialOutcomeMean_bounds {μ : Measure Ω}
    [IsFiniteMeasure μ] [MeasurableSpace 𝒲] [MeasurableSingletonClass 𝒲]
    [Fintype 𝒲] [Nonempty 𝒲] [Finite 𝒳] [Finite 𝒰]
    {Ypot : Bool → Ω → ℝ} {Y : Ω → ℝ} {W : Ω → 𝒲} {A : Ω → Bool} {X : Ω → 𝒳} {U : Ω → 𝒰}
    {yMin yMax α : ℝ} (hProxy : IsOutcomeConfoundingProxy μ W A X U)
    (hHasBridge : HasOutcomeBridgeFunction μ Y W A X U)
    (hModel : IsLatentExchangeableModel μ Ypot Y A X U)
    (a : Bool) (hα : 0 < α) (hA : Measurable A) (hYa_meas : Measurable (Ypot a))
    (hYa_int : Integrable (Ypot a) (μ[|{ω | A ω = !a}]))
    (hY_int : ∀ x, Integrable Y (μ[|{ω | A ω = a ∧ X ω = x}]))
    (hW : ∀ w, MeasurableSet {ω | W ω = w}) (hX : ∀ x, MeasurableSet {ω | X ω = x})
    (hU : ∀ u, MeasurableSet {ω | U ω = u}) (hAna : μ {ω | A ω = !a} ≠ 0)
    (hyMin : ∀ ω, yMin ≤ Ypot a ω) (hyMax : ∀ ω, Ypot a ω ≤ yMax)
    (hposW : ∀ w x, 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x}) :
    psiLW μ Y W A X a yMin α ≤ condPotentialOutcomeMean μ Ypot A a (!a) ∧
      condPotentialOutcomeMean μ Ypot A a (!a) ≤ psiUW μ Y W A X a yMax α :=
  ⟨psiLW_le_condPotentialOutcomeMean hProxy hHasBridge hModel a hα hA hYa_meas hYa_int hY_int
      hW hX hU hAna hyMin hposW,
    condPotentialOutcomeMean_le_psiUW hProxy hHasBridge hModel a hα hA hYa_meas hYa_int hY_int
      hW hX hU hAna hyMax hposW⟩

/-- As $\alpha \to +\infty$, the smooth lower bound $\psi_{LW}(\alpha)$ converges to the exact
outcome-proxy lower bound `outcomeProxyCondLowerBound`. -/
theorem tendsto_psiLW_atTop [Fintype 𝒲] [Nonempty 𝒲] [Finite 𝒳]
    (μ : Measure Ω) (Y : Ω → ℝ) (W : Ω → 𝒲) (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) (yMin : ℝ)
    (hX : ∀ x, MeasurableSet {ω | X ω = x}) :
    Tendsto (fun α : ℝ ↦ psiLW μ Y W A X a yMin α) atTop
      (nhds (outcomeProxyCondLowerBound μ Y W A X a yMin)) := by
  cases nonempty_fintype 𝒳
  let E : ℝ → ℝ := fun α ↦ condExpEvent μ (fun ω ↦ rW μ W A X a (-α) (X ω) *
    condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω}) {ω | A ω = !a}
  let E₀ : ℝ := condExpEvent μ (fun ω ↦ outcomeProxyMinRatio μ W A X a (X ω) *
    condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω}) {ω | A ω = !a}
  have hExp : Tendsto E atTop (nhds E₀) := by
    have hsum : E = fun α : ℝ ↦ ∑ x : 𝒳, (rW μ W A X a (-α) x *
        condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = x}) *
        condProbEvent μ {ω | X ω = x} {ω | A ω = !a} := funext fun α ↦
      condExpEvent_comp_eq_sum μ X hX
        (fun x ↦ rW μ W A X a (-α) x * condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = x}) _
    rw [hsum, show E₀ = ∑ x : 𝒳, (outcomeProxyMinRatio μ W A X a x *
        condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = x}) *
        condProbEvent μ {ω | X ω = x} {ω | A ω = !a} from
      condExpEvent_comp_eq_sum μ X hX (fun x ↦ outcomeProxyMinRatio μ W A X a x *
        condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = x}) _]
    exact tendsto_sum_finset Finset.univ fun x _ ↦
      ((tendsto_rW_neg_atTop μ W A X a x).mul_const _).mul_const _
  have hMax : Tendsto (fun α : ℝ ↦ max yMin (E α)) atTop
      (nhds (outcomeProxyCondLowerBound μ Y W A X a yMin)) := by
    rw [outcomeProxyCondLowerBound_def]
    exact tendsto_const_nhds.max hExp
  have hDiv0 : Tendsto (fun α : ℝ ↦ Real.log 2 / α) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hLow : Tendsto (fun α : ℝ ↦ max yMin (E α) - Real.log 2 / α) atTop
      (nhds (outcomeProxyCondLowerBound μ Y W A X a yMin)) := by
    simpa only [sub_zero] using hMax.sub hDiv0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLow hMax ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    rw [psiLW_def]
    exact max_sub_log_two_div_le_pairLSE_sub_log_two_div hα _ _
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    rw [psiLW_def]
    exact pairLSE_sub_log_two_div_le_max hα _ _

/-- As $\alpha \to +\infty$, the smooth upper bound $\psi_{UW}(\alpha)$ converges to the exact
outcome-proxy upper bound `outcomeProxyCondUpperBound`. -/
theorem tendsto_psiUW_atTop [Fintype 𝒲] [Nonempty 𝒲] [Finite 𝒳]
    (μ : Measure Ω) (Y : Ω → ℝ) (W : Ω → 𝒲) (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) (yMax : ℝ)
    (hX : ∀ x, MeasurableSet {ω | X ω = x}) :
    Tendsto (fun α : ℝ ↦ psiUW μ Y W A X a yMax α) atTop
      (nhds (outcomeProxyCondUpperBound μ Y W A X a yMax)) := by
  cases nonempty_fintype 𝒳
  let E : ℝ → ℝ := fun α ↦ condExpEvent μ (fun ω ↦ rW μ W A X a α (X ω) *
    condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω}) {ω | A ω = !a}
  let E₀ : ℝ := condExpEvent μ (fun ω ↦ outcomeProxyMaxRatio μ W A X a (X ω) *
    condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω}) {ω | A ω = !a}
  have hExp : Tendsto E atTop (nhds E₀) := by
    have hsum : E = fun α : ℝ ↦ ∑ x : 𝒳, (rW μ W A X a α x *
        condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = x}) *
        condProbEvent μ {ω | X ω = x} {ω | A ω = !a} := funext fun α ↦
      condExpEvent_comp_eq_sum μ X hX
        (fun x ↦ rW μ W A X a α x * condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = x}) _
    rw [hsum, show E₀ = ∑ x : 𝒳, (outcomeProxyMaxRatio μ W A X a x *
        condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = x}) *
        condProbEvent μ {ω | X ω = x} {ω | A ω = !a} from
      condExpEvent_comp_eq_sum μ X hX (fun x ↦ outcomeProxyMaxRatio μ W A X a x *
        condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = x}) _]
    exact tendsto_sum_finset Finset.univ fun x _ ↦
      ((tendsto_rW_atTop μ W A X a x).mul_const _).mul_const _
  have hMin : Tendsto (fun α : ℝ ↦ min yMax (E α)) atTop
      (nhds (outcomeProxyCondUpperBound μ Y W A X a yMax)) := by
    rw [outcomeProxyCondUpperBound_def]
    exact tendsto_const_nhds.min hExp
  have hDiv0 : Tendsto (fun α : ℝ ↦ Real.log 2 / α) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hHigh : Tendsto (fun α : ℝ ↦ min yMax (E α) + Real.log 2 / α) atTop
      (nhds (outcomeProxyCondUpperBound μ Y W A X a yMax)) := by
    simpa only [add_zero] using hMin.add hDiv0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hMin hHigh ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    rw [psiUW_def]
    exact min_le_pairLSE_neg_add_log_two_div hα _ _
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    rw [psiUW_def]
    exact pairLSE_neg_add_log_two_div_le_min_add_log_two_div hα _ _

/-- The outcome-proxy bootstrap pivot confidence interval
$C_{W_n}(\alpha) = \big(2\hat{\psi}_{LW_n}(\alpha) - \hat{\psi}^*_{LW, 1-\beta/2}(\alpha),\;
2\hat{\psi}_{UW_n}(\alpha) - \hat{\psi}^*_{UW, \beta/2}(\alpha)\big)$. -/
def bootstrapConfidenceIntervalW
    (psiHatLW psiStarLWUpperQuantile psiHatUW psiStarUWLowerQuantile : ℝ → ℝ) (α : ℝ) : Set ℝ :=
  bootstrapConfidenceInterval
    (psiHatLW α) (psiStarLWUpperQuantile α) (psiHatUW α) (psiStarUWLowerQuantile α)

/-- Definitional expansion of `bootstrapConfidenceIntervalW`. -/
lemma bootstrapConfidenceIntervalW_def
    (psiHatLW psiStarLWUpperQuantile psiHatUW psiStarUWLowerQuantile : ℝ → ℝ) (α : ℝ) :
    bootstrapConfidenceIntervalW
        psiHatLW psiStarLWUpperQuantile psiHatUW psiStarUWLowerQuantile α =
      bootstrapConfidenceInterval
        (psiHatLW α) (psiStarLWUpperQuantile α) (psiHatUW α) (psiStarUWLowerQuantile α) := by rfl

/-- Characterization of membership in `bootstrapConfidenceIntervalW`. -/
@[simp, grind =]
lemma mem_bootstrapConfidenceIntervalW_iff
    {psiHatLW psiStarLWUpperQuantile psiHatUW psiStarUWLowerQuantile : ℝ → ℝ} {α θ : ℝ} :
    θ ∈ bootstrapConfidenceIntervalW
        psiHatLW psiStarLWUpperQuantile psiHatUW psiStarUWLowerQuantile α ↔
      2 * psiHatLW α - psiStarLWUpperQuantile α < θ ∧
        θ < 2 * psiHatUW α - psiStarUWLowerQuantile α := by
  rw [bootstrapConfidenceIntervalW_def, mem_bootstrapConfidenceInterval_iff]

/-- Coverage of $\mathbb{E}[Y^{(A=a)} \mid A = 1-a]$ by the outcome-proxy bootstrap confidence
interval $C_{W_n}(\alpha)$ when bootstrap quantile deviations bracket the sample estimation errors
of $\hat{\psi}_{LW_n}(\alpha)$ and $\hat{\psi}_{UW_n}(\alpha)$. -/
theorem condPotentialOutcomeMean_mem_bootstrapConfidenceIntervalW {μ : Measure Ω}
    [IsFiniteMeasure μ] [MeasurableSpace 𝒲] [MeasurableSingletonClass 𝒲]
    [Fintype 𝒲] [Nonempty 𝒲] [Finite 𝒳] [Finite 𝒰]
    {Ypot : Bool → Ω → ℝ} {Y : Ω → ℝ} {W : Ω → 𝒲} {A : Ω → Bool} {X : Ω → 𝒳} {U : Ω → 𝒰}
    {yMin yMax α : ℝ} {psiHatLW psiStarLWUpperQuantile psiHatUW psiStarUWLowerQuantile : ℝ → ℝ}
    (hProxy : IsOutcomeConfoundingProxy μ W A X U)
    (hHasBridge : HasOutcomeBridgeFunction μ Y W A X U)
    (hModel : IsLatentExchangeableModel μ Ypot Y A X U)
    (a : Bool) (hα : 0 < α) (hA : Measurable A) (hYa_meas : Measurable (Ypot a))
    (hYa_int : Integrable (Ypot a) (μ[|{ω | A ω = !a}]))
    (hY_int : ∀ x, Integrable Y (μ[|{ω | A ω = a ∧ X ω = x}]))
    (hW : ∀ w, MeasurableSet {ω | W ω = w}) (hX : ∀ x, MeasurableSet {ω | X ω = x})
    (hU : ∀ u, MeasurableSet {ω | U ω = u}) (hAna : μ {ω | A ω = !a} ≠ 0)
    (hyMin : ∀ ω, yMin ≤ Ypot a ω) (hyMax : ∀ ω, Ypot a ω ≤ yMax)
    (hposW : ∀ w x, 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x})
    (hErrL : psiHatLW α - psiLW μ Y W A X a yMin α < psiStarLWUpperQuantile α - psiHatLW α)
    (hErrU : psiStarUWLowerQuantile α - psiHatUW α < psiHatUW α - psiUW μ Y W A X a yMax α) :
    condPotentialOutcomeMean μ Ypot A a (!a) ∈
      bootstrapConfidenceIntervalW
        psiHatLW psiStarLWUpperQuantile psiHatUW psiStarUWLowerQuantile α := by
  have hbd := smoothOutcomeProxy_condPotentialOutcomeMean_bounds hProxy hHasBridge hModel a hα hA
    hYa_meas hYa_int hY_int hW hX hU hAna hyMin hyMax hposW
  rw [bootstrapConfidenceIntervalW_def]
  exact mem_bootstrapConfidenceInterval_of_bounds hbd.1 hbd.2 hErrL hErrU

end SmoothOutcomeProxyBounds

/-! ### Section 5, Corollary 3(b): Smooth Treatment-Proxy Partial Identification Bounds -/

section SmoothTreatmentProxyBounds

variable {Ω 𝒵 𝒳 𝒰 : Type*} [MeasurableSpace Ω]

/-- Smooth LogSumExp approximation
$r_Z(x; \alpha) = \mathrm{LSE}\big(\big\{\mathbb{E}[Y \mid Z = z, X = x, A = a]\big\}_{z \in
\mathcal{Z}}; \alpha\big)$
of the treatment-proxy stratum outcome expectations over $\mathcal{Z}$ at covariate stratum $x$. -/
noncomputable def rZ [Fintype 𝒵] (μ : Measure Ω) (Y : Ω → ℝ) (Z : Ω → 𝒵)
    (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) (α : ℝ) (x : 𝒳) : ℝ :=
  scaledLSE Finset.univ α (fun z ↦ condExpEvent μ Y {ω | Z ω = z ∧ X ω = x ∧ A ω = a})

/-- Definitional expansion of `rZ`. -/
theorem rZ_def [Fintype 𝒵] (μ : Measure Ω) (Y : Ω → ℝ) (Z : Ω → 𝒵)
    (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) (α : ℝ) (x : 𝒳) :
    rZ μ Y Z A X a α x =
      scaledLSE Finset.univ α (fun z ↦ condExpEvent μ Y {ω | Z ω = z ∧ X ω = x ∧ A ω = a}) := by
  rfl

/-- For `α > 0`, $r_Z(x; -\alpha)$ bounds `treatmentProxyMinOutcome` from below. -/
theorem rZ_neg_le_treatmentProxyMinOutcome [Fintype 𝒵] [Nonempty 𝒵] (μ : Measure Ω)
    (Y : Ω → ℝ) (Z : Ω → 𝒵) (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) {α : ℝ} (hα : 0 < α)
    (x : 𝒳) :
    rZ μ Y Z A X a (-α) x ≤ treatmentProxyMinOutcome μ Y Z A X a x := by
  rw [rZ_def, treatmentProxyMinOutcome_def]
  exact scaledLSE_neg_le_inf' Finset.univ_nonempty hα _

/-- Lower sandwich bound for $r_Z(x; -\alpha)$ when `α > 0`:
$\mathrm{treatmentProxyMinOutcome} - \frac{\log |\mathcal{Z}|}{\alpha} \le r_Z(x; -\alpha)$. -/
theorem treatmentProxyMinOutcome_sub_log_card_div_le_rZ_neg [Fintype 𝒵] [Nonempty 𝒵]
    (μ : Measure Ω) (Y : Ω → ℝ) (Z : Ω → 𝒵) (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool)
    {α : ℝ} (hα : 0 < α) (x : 𝒳) :
    treatmentProxyMinOutcome μ Y Z A X a x - Real.log (Fintype.card 𝒵) / α ≤
      rZ μ Y Z A X a (-α) x := by
  simpa only [rZ_def, treatmentProxyMinOutcome_def, Finset.card_univ] using
    inf'_sub_log_card_div_le_scaledLSE_neg Finset.univ_nonempty hα
      (fun z : 𝒵 ↦ condExpEvent μ Y {ω | Z ω = z ∧ X ω = x ∧ A ω = a})

/-- For `α > 0`, $r_Z(x; \alpha)$ bounds `treatmentProxyMaxOutcome` from above. -/
theorem treatmentProxyMaxOutcome_le_rZ [Fintype 𝒵] [Nonempty 𝒵] (μ : Measure Ω)
    (Y : Ω → ℝ) (Z : Ω → 𝒵) (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) {α : ℝ} (hα : 0 < α)
    (x : 𝒳) :
    treatmentProxyMaxOutcome μ Y Z A X a x ≤ rZ μ Y Z A X a α x := by
  rw [rZ_def, treatmentProxyMaxOutcome_def]
  exact sup'_le_scaledLSE Finset.univ_nonempty hα _

/-- Upper sandwich bound for $r_Z(x; \alpha)$ when `α > 0`:
$r_Z(x; \alpha) \le \mathrm{treatmentProxyMaxOutcome} + \frac{\log |\mathcal{Z}|}{\alpha}$. -/
theorem rZ_le_treatmentProxyMaxOutcome_add_log_card_div [Fintype 𝒵] [Nonempty 𝒵]
    (μ : Measure Ω) (Y : Ω → ℝ) (Z : Ω → 𝒵) (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool)
    {α : ℝ} (hα : 0 < α) (x : 𝒳) :
    rZ μ Y Z A X a α x ≤
      treatmentProxyMaxOutcome μ Y Z A X a x + Real.log (Fintype.card 𝒵) / α := by
  simpa only [rZ_def, treatmentProxyMaxOutcome_def, Finset.card_univ] using
    scaledLSE_le_sup'_add Finset.univ_nonempty hα
      (fun z : 𝒵 ↦ condExpEvent μ Y {ω | Z ω = z ∧ X ω = x ∧ A ω = a})

/-- As $\alpha \to +\infty$, $r_Z(x; -\alpha)$ converges to `treatmentProxyMinOutcome`. -/
theorem tendsto_rZ_neg_atTop [Fintype 𝒵] [Nonempty 𝒵] (μ : Measure Ω)
    (Y : Ω → ℝ) (Z : Ω → 𝒵) (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) (x : 𝒳) :
    Tendsto (fun α : ℝ ↦ rZ μ Y Z A X a (-α) x) atTop
      (nhds (treatmentProxyMinOutcome μ Y Z A X a x)) := by
  simp_rw [rZ_def, treatmentProxyMinOutcome_def]
  exact tendsto_scaledLSE_neg_atTop Finset.univ_nonempty _

/-- As $\alpha \to +\infty$, $r_Z(x; \alpha)$ converges to `treatmentProxyMaxOutcome`. -/
theorem tendsto_rZ_atTop [Fintype 𝒵] [Nonempty 𝒵] (μ : Measure Ω)
    (Y : Ω → ℝ) (Z : Ω → 𝒵) (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) (x : 𝒳) :
    Tendsto (fun α : ℝ ↦ rZ μ Y Z A X a α x) atTop
      (nhds (treatmentProxyMaxOutcome μ Y Z A X a x)) := by
  simp_rw [rZ_def, treatmentProxyMaxOutcome_def]
  exact tendsto_scaledLSE_atTop Finset.univ_nonempty _

/-- Smooth treatment-proxy lower bound
$\psi_{LZ}(\alpha) = \mathbb{E}[r_Z(X; -\alpha) \mid A = 1-a]$
on $\mathbb{E}[Y^{(A=a)} \mid A = 1-a]$. -/
noncomputable def psiLZ [Fintype 𝒵] (μ : Measure Ω) (Y : Ω → ℝ) (Z : Ω → 𝒵)
    (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) (α : ℝ) : ℝ :=
  condExpEvent μ (fun ω ↦ rZ μ Y Z A X a (-α) (X ω)) {ω | A ω = !a}

/-- Definitional expansion of `psiLZ`. -/
theorem psiLZ_def [Fintype 𝒵] (μ : Measure Ω) (Y : Ω → ℝ) (Z : Ω → 𝒵)
    (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) (α : ℝ) :
    psiLZ μ Y Z A X a α =
      condExpEvent μ (fun ω ↦ rZ μ Y Z A X a (-α) (X ω)) {ω | A ω = !a} := by rfl

/-- Smooth treatment-proxy upper bound
$\psi_{UZ}(\alpha) = \mathbb{E}[r_Z(X; \alpha) \mid A = 1-a]$
on $\mathbb{E}[Y^{(A=a)} \mid A = 1-a]$. -/
noncomputable def psiUZ [Fintype 𝒵] (μ : Measure Ω) (Y : Ω → ℝ) (Z : Ω → 𝒵)
    (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) (α : ℝ) : ℝ :=
  condExpEvent μ (fun ω ↦ rZ μ Y Z A X a α (X ω)) {ω | A ω = !a}

/-- Definitional expansion of `psiUZ`. -/
theorem psiUZ_def [Fintype 𝒵] (μ : Measure Ω) (Y : Ω → ℝ) (Z : Ω → 𝒵)
    (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) (α : ℝ) :
    psiUZ μ Y Z A X a α =
      condExpEvent μ (fun ω ↦ rZ μ Y Z A X a α (X ω)) {ω | A ω = !a} := by rfl

/-- For `α > 0`, the smooth treatment-proxy lower bound $\psi_{LZ}(\alpha)$ is bounded above by
the exact non-smooth lower bound `treatmentProxyCondLowerBound`. -/
theorem psiLZ_le_treatmentProxyCondLowerBound [Fintype 𝒵] [Nonempty 𝒵] [Finite 𝒳]
    {μ : Measure Ω} {Y : Ω → ℝ} {Z : Ω → 𝒵} {A : Ω → Bool} {X : Ω → 𝒳}
    (a : Bool) {α : ℝ} (hα : 0 < α) (hX : ∀ x, MeasurableSet {ω | X ω = x}) :
    psiLZ μ Y Z A X a α ≤ treatmentProxyCondLowerBound μ Y Z A X a := by
  cases nonempty_fintype 𝒳
  rw [psiLZ_def, treatmentProxyCondLowerBound_def,
    condExpEvent_comp_eq_sum μ X hX (fun x ↦ rZ μ Y Z A X a (-α) x),
    condExpEvent_comp_eq_sum μ X hX (fun x ↦ treatmentProxyMinOutcome μ Y Z A X a x)]
  refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right
    (rZ_neg_le_treatmentProxyMinOutcome μ Y Z A X a hα x) (condProbEvent_nonneg μ _ _)

/-- For `α > 0`, the smooth treatment-proxy upper bound $\psi_{UZ}(\alpha)$ bounds the exact
non-smooth upper bound `treatmentProxyCondUpperBound` from above. -/
theorem treatmentProxyCondUpperBound_le_psiUZ [Fintype 𝒵] [Nonempty 𝒵] [Finite 𝒳]
    {μ : Measure Ω} {Y : Ω → ℝ} {Z : Ω → 𝒵} {A : Ω → Bool} {X : Ω → 𝒳}
    (a : Bool) {α : ℝ} (hα : 0 < α) (hX : ∀ x, MeasurableSet {ω | X ω = x}) :
    treatmentProxyCondUpperBound μ Y Z A X a ≤ psiUZ μ Y Z A X a α := by
  cases nonempty_fintype 𝒳
  rw [psiUZ_def, treatmentProxyCondUpperBound_def,
    condExpEvent_comp_eq_sum μ X hX (fun x ↦ treatmentProxyMaxOutcome μ Y Z A X a x),
    condExpEvent_comp_eq_sum μ X hX (fun x ↦ rZ μ Y Z A X a α x)]
  refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right
    (treatmentProxyMaxOutcome_le_rZ μ Y Z A X a hα x) (condProbEvent_nonneg μ _ _)

/-- Smooth treatment-proxy lower bound $\psi_{LZ}(\alpha) \le \mathbb{E}[Y^{(A=a)} \mid A = 1-a]$
for any $\alpha > 0$ under the treatment-proxy partial identification assumptions. -/
theorem psiLZ_le_condPotentialOutcomeMean {μ : Measure Ω}
    [IsFiniteMeasure μ] [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    [Fintype 𝒵] [Nonempty 𝒵] [Finite 𝒳] [Finite 𝒰]
    {Ypot : Bool → Ω → ℝ} {Y : Ω → ℝ} {Z : Ω → 𝒵} {A : Ω → Bool} {X : Ω → 𝒳} {U : Ω → 𝒰}
    {α : ℝ} (hProxy : IsTreatmentConfoundingProxy μ Z Y A X U)
    (hHasBridge : HasTreatmentBridgeFunction μ Z A X U)
    (hModel : IsLatentExchangeableModel μ Ypot Y A X U)
    (a : Bool) (hα : 0 < α) (hA : Measurable A) (hY_meas : Measurable Y)
    (hYa_meas : Measurable (Ypot a)) (hYa_int : Integrable (Ypot a) (μ[|{ω | A ω = !a}]))
    (hY_int : ∀ z x, Integrable Y (μ[|{ω | Z ω = z ∧ X ω = x ∧ A ω = a}]))
    (hZ_meas : Measurable Z) (hZ : ∀ z, MeasurableSet {ω | Z ω = z})
    (hX : ∀ x, MeasurableSet {ω | X ω = x}) (hU : ∀ u, MeasurableSet {ω | U ω = u}) :
    psiLZ μ Y Z A X a α ≤ condPotentialOutcomeMean μ Ypot A a (!a) :=
  (psiLZ_le_treatmentProxyCondLowerBound a hα hX).trans
    (treatmentProxyCondLowerBound_le_condPotentialOutcomeMean hProxy hHasBridge hModel a hA
      hY_meas hYa_meas hYa_int hY_int hZ_meas hZ hX hU)

/-- Smooth treatment-proxy upper bound $\mathbb{E}[Y^{(A=a)} \mid A = 1-a] \le \psi_{UZ}(\alpha)$
for any $\alpha > 0$ under the treatment-proxy partial identification assumptions. -/
theorem condPotentialOutcomeMean_le_psiUZ {μ : Measure Ω}
    [IsFiniteMeasure μ] [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    [Fintype 𝒵] [Nonempty 𝒵] [Finite 𝒳] [Finite 𝒰]
    {Ypot : Bool → Ω → ℝ} {Y : Ω → ℝ} {Z : Ω → 𝒵} {A : Ω → Bool} {X : Ω → 𝒳} {U : Ω → 𝒰}
    {α : ℝ} (hProxy : IsTreatmentConfoundingProxy μ Z Y A X U)
    (hHasBridge : HasTreatmentBridgeFunction μ Z A X U)
    (hModel : IsLatentExchangeableModel μ Ypot Y A X U)
    (a : Bool) (hα : 0 < α) (hA : Measurable A) (hY_meas : Measurable Y)
    (hYa_meas : Measurable (Ypot a)) (hYa_int : Integrable (Ypot a) (μ[|{ω | A ω = !a}]))
    (hY_int : ∀ z x, Integrable Y (μ[|{ω | Z ω = z ∧ X ω = x ∧ A ω = a}]))
    (hZ_meas : Measurable Z) (hZ : ∀ z, MeasurableSet {ω | Z ω = z})
    (hX : ∀ x, MeasurableSet {ω | X ω = x}) (hU : ∀ u, MeasurableSet {ω | U ω = u}) :
    condPotentialOutcomeMean μ Ypot A a (!a) ≤ psiUZ μ Y Z A X a α :=
  (condPotentialOutcomeMean_le_treatmentProxyCondUpperBound hProxy hHasBridge hModel a hA
    hY_meas hYa_meas hYa_int hY_int hZ_meas hZ hX hU).trans
    (treatmentProxyCondUpperBound_le_psiUZ a hα hX)

/-- Two-sided smooth treatment-proxy bounds
$\psi_{LZ}(\alpha) \le \mathbb{E}[Y^{(A=a)} \mid A = 1-a] \le \psi_{UZ}(\alpha)$
for any $\alpha > 0$ under the treatment-proxy partial identification assumptions. -/
theorem smoothTreatmentProxy_condPotentialOutcomeMean_bounds {μ : Measure Ω}
    [IsFiniteMeasure μ] [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    [Fintype 𝒵] [Nonempty 𝒵] [Finite 𝒳] [Finite 𝒰]
    {Ypot : Bool → Ω → ℝ} {Y : Ω → ℝ} {Z : Ω → 𝒵} {A : Ω → Bool} {X : Ω → 𝒳} {U : Ω → 𝒰}
    {α : ℝ} (hProxy : IsTreatmentConfoundingProxy μ Z Y A X U)
    (hHasBridge : HasTreatmentBridgeFunction μ Z A X U)
    (hModel : IsLatentExchangeableModel μ Ypot Y A X U)
    (a : Bool) (hα : 0 < α) (hA : Measurable A) (hY_meas : Measurable Y)
    (hYa_meas : Measurable (Ypot a)) (hYa_int : Integrable (Ypot a) (μ[|{ω | A ω = !a}]))
    (hY_int : ∀ z x, Integrable Y (μ[|{ω | Z ω = z ∧ X ω = x ∧ A ω = a}]))
    (hZ_meas : Measurable Z) (hZ : ∀ z, MeasurableSet {ω | Z ω = z})
    (hX : ∀ x, MeasurableSet {ω | X ω = x}) (hU : ∀ u, MeasurableSet {ω | U ω = u}) :
    psiLZ μ Y Z A X a α ≤ condPotentialOutcomeMean μ Ypot A a (!a) ∧
      condPotentialOutcomeMean μ Ypot A a (!a) ≤ psiUZ μ Y Z A X a α :=
  ⟨psiLZ_le_condPotentialOutcomeMean hProxy hHasBridge hModel a hα hA hY_meas hYa_meas hYa_int
      hY_int hZ_meas hZ hX hU,
    condPotentialOutcomeMean_le_psiUZ hProxy hHasBridge hModel a hα hA hY_meas hYa_meas hYa_int
      hY_int hZ_meas hZ hX hU⟩

/-- As $\alpha \to +\infty$, the smooth treatment-proxy lower bound $\psi_{LZ}(\alpha)$ converges
to `treatmentProxyCondLowerBound`. -/
theorem tendsto_psiLZ_atTop [Fintype 𝒵] [Nonempty 𝒵] [Finite 𝒳]
    (μ : Measure Ω) (Y : Ω → ℝ) (Z : Ω → 𝒵) (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool)
    (hX : ∀ x, MeasurableSet {ω | X ω = x}) :
    Tendsto (fun α : ℝ ↦ psiLZ μ Y Z A X a α) atTop
      (nhds (treatmentProxyCondLowerBound μ Y Z A X a)) := by
  cases nonempty_fintype 𝒳
  simp_rw [psiLZ_def, treatmentProxyCondLowerBound_def, condExpEvent_comp_eq_sum μ X hX]
  exact tendsto_sum_finset Finset.univ fun x _ ↦
    (tendsto_rZ_neg_atTop μ Y Z A X a x).mul_const _

/-- As $\alpha \to +\infty$, the smooth treatment-proxy upper bound $\psi_{UZ}(\alpha)$ converges
to `treatmentProxyCondUpperBound`. -/
theorem tendsto_psiUZ_atTop [Fintype 𝒵] [Nonempty 𝒵] [Finite 𝒳]
    (μ : Measure Ω) (Y : Ω → ℝ) (Z : Ω → 𝒵) (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool)
    (hX : ∀ x, MeasurableSet {ω | X ω = x}) :
    Tendsto (fun α : ℝ ↦ psiUZ μ Y Z A X a α) atTop
      (nhds (treatmentProxyCondUpperBound μ Y Z A X a)) := by
  cases nonempty_fintype 𝒳
  simp_rw [psiUZ_def, treatmentProxyCondUpperBound_def, condExpEvent_comp_eq_sum μ X hX]
  exact tendsto_sum_finset Finset.univ fun x _ ↦
    (tendsto_rZ_atTop μ Y Z A X a x).mul_const _

/-- The treatment-proxy bootstrap pivot confidence interval
$C_{Z_n}(\alpha) = \big(2\hat{\psi}_{LZ_n}(\alpha) - \hat{\psi}^*_{LZ, 1-\beta/2}(\alpha),\;
2\hat{\psi}_{UZ_n}(\alpha) - \hat{\psi}^*_{UZ, \beta/2}(\alpha)\big)$. -/
def bootstrapConfidenceIntervalZ
    (psiHatLZ psiStarLZUpperQuantile psiHatUZ psiStarUZLowerQuantile : ℝ → ℝ) (α : ℝ) : Set ℝ :=
  bootstrapConfidenceInterval
    (psiHatLZ α) (psiStarLZUpperQuantile α) (psiHatUZ α) (psiStarUZLowerQuantile α)

/-- Definitional expansion of `bootstrapConfidenceIntervalZ`. -/
lemma bootstrapConfidenceIntervalZ_def
    (psiHatLZ psiStarLZUpperQuantile psiHatUZ psiStarUZLowerQuantile : ℝ → ℝ) (α : ℝ) :
    bootstrapConfidenceIntervalZ
        psiHatLZ psiStarLZUpperQuantile psiHatUZ psiStarUZLowerQuantile α =
      bootstrapConfidenceInterval
        (psiHatLZ α) (psiStarLZUpperQuantile α) (psiHatUZ α) (psiStarUZLowerQuantile α) := by rfl

/-- Characterization of membership in `bootstrapConfidenceIntervalZ`. -/
@[simp, grind =]
lemma mem_bootstrapConfidenceIntervalZ_iff
    {psiHatLZ psiStarLZUpperQuantile psiHatUZ psiStarUZLowerQuantile : ℝ → ℝ} {α θ : ℝ} :
    θ ∈ bootstrapConfidenceIntervalZ
        psiHatLZ psiStarLZUpperQuantile psiHatUZ psiStarUZLowerQuantile α ↔
      2 * psiHatLZ α - psiStarLZUpperQuantile α < θ ∧
        θ < 2 * psiHatUZ α - psiStarUZLowerQuantile α := by
  rw [bootstrapConfidenceIntervalZ_def, mem_bootstrapConfidenceInterval_iff]

/-- Coverage of $\mathbb{E}[Y^{(A=a)} \mid A = 1-a]$ by the treatment-proxy bootstrap confidence
interval $C_{Z_n}(\alpha)$ when bootstrap quantile deviations bracket the sample estimation errors
of $\hat{\psi}_{LZ_n}(\alpha)$ and $\hat{\psi}_{UZ_n}(\alpha)$. -/
theorem condPotentialOutcomeMean_mem_bootstrapConfidenceIntervalZ {μ : Measure Ω}
    [IsFiniteMeasure μ] [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    [Fintype 𝒵] [Nonempty 𝒵] [Finite 𝒳] [Finite 𝒰]
    {Ypot : Bool → Ω → ℝ} {Y : Ω → ℝ} {Z : Ω → 𝒵} {A : Ω → Bool} {X : Ω → 𝒳} {U : Ω → 𝒰}
    {α : ℝ} {psiHatLZ psiStarLZUpperQuantile psiHatUZ psiStarUZLowerQuantile : ℝ → ℝ}
    (hProxy : IsTreatmentConfoundingProxy μ Z Y A X U)
    (hHasBridge : HasTreatmentBridgeFunction μ Z A X U)
    (hModel : IsLatentExchangeableModel μ Ypot Y A X U)
    (a : Bool) (hα : 0 < α) (hA : Measurable A) (hY_meas : Measurable Y)
    (hYa_meas : Measurable (Ypot a)) (hYa_int : Integrable (Ypot a) (μ[|{ω | A ω = !a}]))
    (hY_int : ∀ z x, Integrable Y (μ[|{ω | Z ω = z ∧ X ω = x ∧ A ω = a}]))
    (hZ_meas : Measurable Z) (hZ : ∀ z, MeasurableSet {ω | Z ω = z})
    (hX : ∀ x, MeasurableSet {ω | X ω = x}) (hU : ∀ u, MeasurableSet {ω | U ω = u})
    (hErrL : psiHatLZ α - psiLZ μ Y Z A X a α < psiStarLZUpperQuantile α - psiHatLZ α)
    (hErrU : psiStarUZLowerQuantile α - psiHatUZ α < psiHatUZ α - psiUZ μ Y Z A X a α) :
    condPotentialOutcomeMean μ Ypot A a (!a) ∈
      bootstrapConfidenceIntervalZ
        psiHatLZ psiStarLZUpperQuantile psiHatUZ psiStarUZLowerQuantile α := by
  have hbd := smoothTreatmentProxy_condPotentialOutcomeMean_bounds hProxy hHasBridge hModel a hα hA
    hY_meas hYa_meas hYa_int hY_int hZ_meas hZ hX hU
  rw [bootstrapConfidenceIntervalZ_def]
  exact mem_bootstrapConfidenceInterval_of_bounds hbd.1 hbd.2 hErrL hErrU

end SmoothTreatmentProxyBounds

end

end Papers.arxiv_2304_04374
