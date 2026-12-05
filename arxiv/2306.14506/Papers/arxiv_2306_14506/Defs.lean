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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import TauCeti.Probability.Quantile

/-!
# Core Definitions for Expected Shortfall Dual Representation

Definitions and foundational API for cumulative distribution functions, upper quantiles,
Value at Risk, Expected Shortfall, and the dual probability set `𝒫_α` from Martin Herdegen and
Cosimo Munari, *An elementary proof of the dual representation of Expected Shortfall*
(`arXiv:2306.14506v1`).

## Main declarations

- `Papers.«arxiv-2306.14506».cdfRV`: cumulative distribution function `F_X(x) = P(X ≤ x)`.
- `Papers.«arxiv-2306.14506».upperQuantile`: upper quantile `q^+_α(X) = inf {x | F_X(x) > α}`.
- `Papers.«arxiv-2306.14506».vaR`: Value at Risk `VaR_β(X) = -q^+_β(X)` (P&L convention).
- `Papers.«arxiv-2306.14506».es`: Expected Shortfall `ES_α(X) = α⁻¹ ∫_0^α VaR_β(X) dβ`.
- `Papers.«arxiv-2306.14506».IsDualProbMeasure`: predicate `Q ≪ P` and `dQ/dP ≤ α⁻¹` `P`-a.s.
- `Papers.«arxiv-2306.14506».dualExpectationSet`: set `{E_Q[-X] | Q ∈ 𝒫_α}`.
- `Papers.«arxiv-2306.14506».IsDiscreteRV`: discrete random variable with ordered atoms of positive
  probability summing to `1`.

## Source correspondence

- Section 1 (pp. 2–3, eq. (1)–(2)) and Appendix A (p. 7): definitions of `F_X`, `q^+_α(X)`,
  `VaR_β(X)`, `ES_α(X)`, and `𝒫_α`.
- Section 2, Proposition 2 Step 1 (p. 4): discrete random variable parameterization.
-/

namespace Papers.arxiv_2306_14506

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

public section

section Definitions

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Cumulative distribution function `F_X(x) := P(X ≤ x)` of `X : Ω → ℝ` under `P`. -/
@[expose] noncomputable def cdfRV (P : Measure Ω) (X : Ω → ℝ) (x : ℝ) : ℝ :=
  P.real {ω | X ω ≤ x}

/-- Definitional equality for `cdfRV`. -/
lemma cdfRV_def (P : Measure Ω) (X : Ω → ℝ) :
    cdfRV P X = fun x ↦ P.real {ω | X ω ≤ x} := rfl

/-- Pointwise evaluation of `cdfRV`. -/
@[simp, grind =] lemma cdfRV_apply (P : Measure Ω) (X : Ω → ℝ) (x : ℝ) :
    cdfRV P X x = P.real {ω | X ω ≤ x} := rfl

/-- Upper quantile `q^+_α(X) := inf {x ∈ ℝ | F_X(x) > α}` at level `α`, defined via the
canonical `Measure.upperQuantile` on the pushforward law `P.map X`. -/
@[expose] noncomputable def upperQuantile (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) : ℝ :=
  (P.map X).upperQuantile α

/-- Definitional equality for `upperQuantile`. -/
lemma upperQuantile_def (P : Measure Ω) (α : ℝ) :
    upperQuantile P α = fun X ↦ (P.map X).upperQuantile α := rfl

/-- Pointwise evaluation of `upperQuantile`. -/
@[simp, grind =] lemma upperQuantile_apply (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) :
    upperQuantile P α X = (P.map X).upperQuantile α := rfl

/-- Value at Risk `VaR_β(X) := -q^+_β(X)` in the profit-and-loss convention. -/
@[expose] noncomputable def vaR (P : Measure Ω) (β : ℝ) (X : Ω → ℝ) : ℝ :=
  -upperQuantile P β X

/-- Definitional equality for `vaR`. -/
lemma vaR_def (P : Measure Ω) (β : ℝ) :
    vaR P β = fun X ↦ -upperQuantile P β X := rfl

/-- Pointwise evaluation of `vaR`. -/
@[simp, grind =] lemma vaR_apply (P : Measure Ω) (β : ℝ) (X : Ω → ℝ) :
    vaR P β X = -upperQuantile P β X := rfl

/-- Expected Shortfall `ES_α(X) := α⁻¹ * ∫ β in (0, α), VaR_β(X)` at level `α`. -/
@[expose] noncomputable def es (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) : ℝ :=
  α⁻¹ * ∫ β in Set.Ioo 0 α, vaR P β X

/-- Definitional equality for `es`. -/
lemma es_def (P : Measure Ω) (α : ℝ) :
    es P α = fun X ↦ α⁻¹ * ∫ β in Set.Ioo 0 α, vaR P β X := rfl

/-- Pointwise evaluation of `es`. -/
@[simp, grind =] lemma es_apply (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) :
    es P α X = α⁻¹ * ∫ β in Set.Ioo 0 α, vaR P β X := rfl

/-- Dual density condition for `Q ∈ 𝒫_α`: `Q ≪ P` and `dQ/dP ≤ α⁻¹` `P`-a.s. -/
def IsDualProbMeasure (P : Measure Ω) (α : ℝ) (Q : Measure Ω) : Prop :=
  Q ≪ P ∧ ∀ᵐ ω ∂P, Q.rnDeriv P ω ≤ ENNReal.ofReal α⁻¹

/-- Equivalence characterization of `IsDualProbMeasure`. -/
@[simp, grind =] lemma isDualProbMeasure_iff {P Q : Measure Ω} {α : ℝ} :
    IsDualProbMeasure P α Q ↔ Q ≪ P ∧ ∀ᵐ ω ∂P, Q.rnDeriv P ω ≤ ENNReal.ofReal α⁻¹ :=
  Iff.rfl

/-- Set of dual expectations `{E_Q[-X] | Q ∈ 𝒫_α}` over probability measures `Q` satisfying
`IsDualProbMeasure P α Q`. -/
def dualExpectationSet (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) : Set ℝ :=
  {r : ℝ | ∃ (Q : Measure Ω) (_ : IsProbabilityMeasure Q),
    IsDualProbMeasure P α Q ∧ r = ∫ ω, -X ω ∂Q}

/-- Membership characterization for `dualExpectationSet`. -/
@[simp, grind =] lemma mem_dualExpectationSet_iff {P : Measure Ω} {α : ℝ} {X : Ω → ℝ} {r : ℝ} :
    r ∈ dualExpectationSet P α X ↔
      ∃ (Q : Measure Ω) (_ : IsProbabilityMeasure Q),
        IsDualProbMeasure P α Q ∧ r = ∫ ω, -X ω ∂Q :=
  Iff.rfl

/-- Discrete random variable taking strictly ordered values `x 0 < ... < x (N - 1)` with
strictly positive `P`-probabilities summing to `1`. -/
def IsDiscreteRV (P : Measure Ω) (X : Ω → ℝ) : Prop :=
  ∃ (N : ℕ) (x : Fin N → ℝ),
    0 < N ∧
    Measurable X ∧
    StrictMono x ∧
    (∀ k : Fin N, 0 < P.real {ω | X ω = x k}) ∧
    (∀ᵐ ω ∂P, ∃ k : Fin N, X ω = x k)

/-- Equivalence characterization of `IsDiscreteRV`. -/
@[simp, grind =] lemma isDiscreteRV_iff {P : Measure Ω} {X : Ω → ℝ} :
    IsDiscreteRV P X ↔
      ∃ (N : ℕ) (x : Fin N → ℝ),
        0 < N ∧
        Measurable X ∧
        StrictMono x ∧
        (∀ k : Fin N, 0 < P.real {ω | X ω = x k}) ∧
        (∀ᵐ ω ∂P, ∃ k : Fin N, X ω = x k) :=
  Iff.rfl

end Definitions

section BasicLemmas

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `cdfRV P X x` agrees with `ProbabilityTheory.cdf (P.map X) x` when `X` is `AEMeasurable`. -/
theorem cdfRV_eq_cdf_map {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : AEMeasurable X P) (x : ℝ) : cdfRV P X x = cdf (P.map X) x := by
  have _ : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  rw [cdfRV_apply, cdf_eq_real, Measure.real, Measure.real,
    Measure.map_apply_of_aemeasurable hX measurableSet_Iic]
  rfl

/-- `cdfRV P X` is monotone on `ℝ` for any finite measure `P`. -/
theorem monotone_cdfRV (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → ℝ) :
    Monotone (cdfRV P X) := by
  intro x y hxy
  exact measureReal_mono (fun ω (hω : X ω ≤ x) ↦ le_trans hω hxy)

/-- `cdfRV P X x` is always nonnegative. -/
theorem cdfRV_nonneg (P : Measure Ω) (X : Ω → ℝ) (x : ℝ) : 0 ≤ cdfRV P X x :=
  measureReal_nonneg

/-- `cdfRV P X x` is at most `1` when `P` is a probability measure. -/
theorem cdfRV_le_one (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (x : ℝ) :
    cdfRV P X x ≤ 1 := by
  simp [cdfRV_apply]

/-- `cdfRV` is invariant under `P`-almost-everywhere equality. -/
theorem cdfRV_congr_ae {P : Measure Ω} {X Y : Ω → ℝ} (hXY : X =ᵐ[P] Y) (x : ℝ) :
    cdfRV P X x = cdfRV P Y x := by
  simp only [cdfRV_apply, Measure.real]
  congr 1
  apply measure_congr
  filter_upwards [hXY] with ω hω
  simp [hω]

/-- Right-continuity of `cdfRV P X` for `AEMeasurable` `X`. -/
theorem continuousWithinAt_Ici_cdfRV {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : AEMeasurable X P) (x : ℝ) : ContinuousWithinAt (cdfRV P X) (Set.Ici x) x := by
  have hcongr : cdfRV P X = cdf (P.map X) := funext (cdfRV_eq_cdf_map hX)
  rw [hcongr]
  exact (cdf (P.map X)).right_continuous x

/-- `cdfRV P X x → 0` as `x → -∞`. -/
theorem tendsto_cdfRV_atBot {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : AEMeasurable X P) : Tendsto (cdfRV P X) atBot (nhds 0) := by
  have _ : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  have hcongr : cdfRV P X = cdf (P.map X) := funext (cdfRV_eq_cdf_map hX)
  rw [hcongr]
  exact tendsto_cdf_atBot (P.map X)

/-- `cdfRV P X x → 1` as `x → +∞`. -/
theorem tendsto_cdfRV_atTop {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : AEMeasurable X P) : Tendsto (cdfRV P X) atTop (nhds 1) := by
  have _ : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  have hcongr : cdfRV P X = cdf (P.map X) := funext (cdfRV_eq_cdf_map hX)
  rw [hcongr]
  exact tendsto_cdf_atTop (P.map X)

/-- Infimum formula `q^+_α(X) = sInf {x : ℝ | α < cdfRV P X x}` for `AEMeasurable` `X`. -/
theorem upperQuantile_eq_sInf {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : AEMeasurable X P) (α : ℝ) :
    upperQuantile P α X = sInf {x : ℝ | α < cdfRV P X x} := by
  rw [upperQuantile_apply, Measure.upperQuantile_def]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  rw [cdfRV_eq_cdf_map hX]

/-- `upperQuantile` is invariant under `P`-almost-everywhere equality. -/
theorem upperQuantile_congr_ae {P : Measure Ω} {X Y : Ω → ℝ} (hXY : X =ᵐ[P] Y) (α : ℝ) :
    upperQuantile P α X = upperQuantile P α Y := by
  simp only [upperQuantile_apply, Measure.map_congr hXY]

/-- If `α < cdfRV P X x` with `0 < α`, then `upperQuantile P α X ≤ x`. -/
theorem upperQuantile_le_of_lt_cdfRV {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : AEMeasurable X P) {α x : ℝ} (hα : 0 < α) (hx : α < cdfRV P X x) :
    upperQuantile P α X ≤ x := by
  rw [upperQuantile_apply]
  apply Measure.upperQuantile_le_of_lt_cdf (P.map X) hα
  rwa [← cdfRV_eq_cdf_map hX]

/-- If `upperQuantile P α X < x` with `α < 1`, then `α < cdfRV P X x`. -/
theorem lt_cdfRV_of_upperQuantile_lt {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : AEMeasurable X P) {α x : ℝ} (hα : α < 1) (hx : upperQuantile P α X < x) :
    α < cdfRV P X x := by
  rw [cdfRV_eq_cdf_map hX]
  exact Measure.lt_cdf_of_upperQuantile_lt (P.map X) hα hx

/-- Contrapositive of `upperQuantile_le_of_lt_cdfRV`: if `x < upperQuantile P α X` and `0 < α`,
then `cdfRV P X x ≤ α`. -/
theorem cdfRV_le_of_lt_upperQuantile {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : AEMeasurable X P) {α x : ℝ} (hα : 0 < α) (hx : x < upperQuantile P α X) :
    cdfRV P X x ≤ α := by
  by_contra hlt
  push Not at hlt
  exact not_le_of_gt hx (upperQuantile_le_of_lt_cdfRV hX hα hlt)

/-- At `x = upperQuantile P α X` (for `α < 1`), `α ≤ cdfRV P X (upperQuantile P α X)`. -/
theorem le_cdfRV_upperQuantile {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : AEMeasurable X P) {α : ℝ} (hα : α < 1) :
    α ≤ cdfRV P X (upperQuantile P α X) := by
  rw [cdfRV_eq_cdf_map hX, upperQuantile_apply]
  exact Measure.le_cdf_upperQuantile (P.map X) hα

/-- `β ↦ upperQuantile P β X` is monotone on `(0, 1)`. -/
theorem monotoneOn_upperQuantile (P : Measure Ω) (X : Ω → ℝ) :
    MonotoneOn (fun β ↦ upperQuantile P β X) (Set.Ioo 0 1) :=
  Measure.monotoneOn_upperQuantile (P.map X)

/-- `β ↦ upperQuantile P β X` is measurable on `ℝ`. -/
theorem measurable_upperQuantile (P : Measure Ω) (X : Ω → ℝ) :
    Measurable (fun β ↦ upperQuantile P β X) :=
  Measure.measurable_upperQuantile (P.map X)

/-- `vaR` is invariant under `P`-almost-everywhere equality. -/
theorem vaR_congr_ae {P : Measure Ω} {X Y : Ω → ℝ} (hXY : X =ᵐ[P] Y) (β : ℝ) :
    vaR P β X = vaR P β Y := by
  simp only [vaR_apply, upperQuantile_congr_ae hXY]

/-- `β ↦ vaR P β X` is antitone on `(0, 1)`. -/
theorem antitoneOn_vaR (P : Measure Ω) (X : Ω → ℝ) :
    AntitoneOn (fun β ↦ vaR P β X) (Set.Ioo 0 1) :=
  fun _ ha _ hb hab ↦ neg_le_neg (monotoneOn_upperQuantile P X ha hb hab)

/-- `β ↦ vaR P β X` is measurable on `ℝ`. -/
theorem measurable_vaR (P : Measure Ω) (X : Ω → ℝ) :
    Measurable (fun β ↦ vaR P β X) :=
  (measurable_upperQuantile P X).neg

/-- Interval-integral form `ES_α(X) = α⁻¹ * ∫ β in 0..α, VaR_β(X)` for `0 < α`. -/
theorem es_eq_intervalIntegral {P : Measure Ω} {α : ℝ} (hα : 0 < α) (X : Ω → ℝ) :
    es P α X = α⁻¹ * ∫ β in (0 : ℝ)..α, vaR P β X := by
  rw [es_apply, intervalIntegral.integral_of_le hα.le, integral_Ioc_eq_integral_Ioo]

/-- `es` is invariant under `P`-almost-everywhere equality. -/
theorem es_congr_ae {P : Measure Ω} {X Y : Ω → ℝ} (hXY : X =ᵐ[P] Y) (α : ℝ) :
    es P α X = es P α Y := by
  rw [es_apply, es_apply, setIntegral_congr_fun measurableSet_Ioo fun β _ ↦ vaR_congr_ae hXY β]

end BasicLemmas

end

end Papers.arxiv_2306_14506
