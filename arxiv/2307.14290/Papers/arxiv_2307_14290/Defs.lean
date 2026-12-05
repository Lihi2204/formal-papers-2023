module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Capaldo, Antonio Di Crescenzo,
   Alessandra Meoli, "Cumulative Information Generating Function and Generalized Gini
   Functions", arXiv:2307.14290 (v1), https://arxiv.org/abs/2307.14290v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.RingTheory.Binomial
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import PaperLib.Geometry.Euclidean.BallIntersection
public import PaperLib.Statistics.Survival.Defs
public import PaperLib.Statistics.Survival.ReversedHazard
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Dirac

/-!
# Core Definitions for the Cumulative Information Generating Function

Foundational definitions and basic API for the cumulative information generating function (CIGF)
$G_X(\alpha, \beta)$, its marginal cumulative information generating measures $H_X(\alpha)$ and
$K_X(\beta)$, the odds function $\theta(x)$, generalized and fractional cumulative residual and
cumulative entropies (bridged at order $1$ to `InformationTheory.cumulativeResidualEntropy` and
`InformationTheory.cumulativeEntropy`), right-sided Caputo fractional derivatives, proportional
hazard and proportional reversed hazard models (reusing
`ProbabilityTheory.propRevHazardMeasure`), Golomb's information generating function, generalized
binomial series helpers for `Ring.choose` (`Mathlib.RingTheory.Binomial`), and `incompleteBeta`
(bridged to `Real.incompleteBeta`), alongside `Real.upperIncompleteGamma` from
`PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma`.

## Main declarations

- `Papers.arxiv_2307_14290.lowerSupport`, `Papers.arxiv_2307_14290.upperSupport`,
  `Papers.arxiv_2307_14290.upperSupport_eq_rightEndpoint`,
  `Papers.arxiv_2307_14290.supportInterval`: support endpoints $(l, r)$ (with `upperSupport`
  bridged to `ProbabilityTheory.rightEndpoint`) and active support locus of a real measure.
- `Papers.arxiv_2307_14290.cigf`, `Papers.arxiv_2307_14290.cigfDomain`: the cumulative
  information generating function $G_X(\alpha, \beta)$ and its finiteness domain $D_X$.
- `Papers.arxiv_2307_14290.cumInfoGen`, `Papers.arxiv_2307_14290.cumResInfoGen`: marginal
  measures $H_X(\alpha) = G_X(\alpha, 0)$ and $K_X(\beta) = G_X(0, \beta)$.
- `Papers.arxiv_2307_14290.oddsFun`, `Papers.arxiv_2307_14290.oddsCigfDomain`: the odds
  function $\theta(x) = \overline{F}(x)/F(x)$ and domain $D_{X,\theta}$.
- `Papers.arxiv_2307_14290.genCumResEntropy`, `Papers.arxiv_2307_14290.genCumEntropy`,
  `Papers.arxiv_2307_14290.fracCumResEntropy`, `Papers.arxiv_2307_14290.fracCumEntropy`:
  generalized and fractional cumulative entropies from Table 1, bridged at order $1$ to
  `InformationTheory.cumulativeResidualEntropy` and `InformationTheory.cumulativeEntropy`.
- `Papers.arxiv_2307_14290.rightCaputoDeriv`: left-sided Caputo partial fractional derivative on
  $(x, +\infty)$.
- `Papers.arxiv_2307_14290.propHazardMeasure`,
  `Papers.arxiv_2307_14290.supportInterval_propRevHazardMeasure`,
  `Papers.arxiv_2307_14290.cumInfoGen_propRevHazardMeasure`: proportional hazard measure and
  support/CIG results for `ProbabilityTheory.propRevHazardMeasure` (with
  `ProbabilityTheory.isProbabilityMeasure_propRevHazardMeasure` and
  `ProbabilityTheory.cdf_propRevHazardMeasure`).
- `Papers.arxiv_2307_14290.golombInfoGen`, `Papers.arxiv_2307_14290.equilibriumPdf`:
  Golomb's information generating function and equilibrium PDF.
- `Papers.arxiv_2307_14290.ringChoose_succ`,
  `Papers.arxiv_2307_14290.hasSum_ringChoose_one_add`,
  `Papers.arxiv_2307_14290.hasSum_ringChoose_one_sub`: recurrence and power-series identities
  for `Ring.choose` (`Mathlib.RingTheory.Binomial`).
- `Papers.arxiv_2307_14290.incompleteBeta`,
  `Papers.arxiv_2307_14290.incompleteBeta_eq_real_incompleteBeta`: unregularized incomplete Beta
  integral and bridge to `Real.incompleteBeta` (`PaperLib.Geometry.Euclidean.BallIntersection`).

## Source correspondence

Formalizes definitions and elementary properties from
`paper_arXiv.tex` (`arXiv:2307.14290v1`):
- Eq. `\eqref{eq:defIGX}`: `golombInfoGen`.
- Table 1: `InformationTheory.cumulativeResidualEntropy`,
  `InformationTheory.cumulativeEntropy` (reused from
  `PaperLib.InformationTheory.CumulativeEntropy.Basic`), `genCumResEntropy`,
  `genCumEntropy`, `fracCumResEntropy`, `fracCumEntropy` (with order-$1$ identifications).
- Definition 2.1 (`\label{def G_X}`, Eqs. `\eqref{eq:deflr}`, `\eqref{G_X}`): `lowerSupport`,
  `upperSupport`, `upperSupport_eq_rightEndpoint`, `supportInterval`, `cigf`, `cigfDomain`,
  `cigf_dirac`, `cigf_pos_of_nondegenerate`, and discrete finite-support representation
  `cigf_discrete_fin`.
- Definition 2.2 (`\label{remark H}`, Eqs. `\eqref{H_X}`, `\eqref{CIG}`): `cumInfoGen`,
  `cumResInfoGen`.
- Caputo fractional derivative (`\prescript{C}{}{D_{-,x_1}^\nu y}`): `rightCaputoDeriv`.
- Remarks 2.5–2.6 (Eqs. `\eqref{propotional hazard model}`,
  `\eqref{proportional reversed hazard model}`): `propHazardSurvival`, `propRevHazardCdf`,
  `propHazardMeasure`, `ProbabilityTheory.propRevHazardMeasure` (reused from
  `PaperLib.Statistics.Survival.ReversedHazard`), `cumResInfoGen_propHazardMeasure`,
  `cumInfoGen_propRevHazardMeasure`, `cigf_eq_integral_propRevHazard_mul_propHazard`.
- Odds function (Eqs. `\eqref{Odds Function}`,
  `\eqref{G_X in terms of only Odds Function with beta}`): `oddsFun`, `oddsCigfDomain`,
  `cigf_eq_integral_oddsFun_left`, `cigf_eq_integral_oddsFun_right`,
  `cigf_neg_self_eq_integral_oddsFun`.
- Eq. `\eqref{f_e(x) of X_e}`: `equilibriumPdf`.
- Eq. `\eqref{useful for applications}`: `ringChoose_succ`, `hasSum_ringChoose_one_add`,
  `hasSum_ringChoose_one_sub` (for `Ring.choose`).
- Canonical special functions reused: `Real.upperIncompleteGamma`
  (`PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma`) and `Real.incompleteBeta`
  (`PaperLib.Geometry.Euclidean.BallIntersection`).

## Source notes

See `Papers/arxiv_2307_14290/README.md` (`## Formalization Notes`) for domain and constant notes
in the examples, Propositions 2.1–2.2 and 3.2, and Table 2.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace InformationTheory

/-- Cumulative residual entropy
$\mathcal{E}(X) = -\int_{\mathbb{R}} \overline{F}(x) \log \overline{F}(x)\,\mathrm{d}x$. -/
noncomputable def cumulativeResidualEntropy (μ : Measure ℝ) : ℝ :=
  ∫ x, -survivalFun μ x * Real.log (survivalFun μ x)

/-- Definitional expansion of `InformationTheory.cumulativeResidualEntropy`. -/
theorem cumulativeResidualEntropy_def (μ : Measure ℝ) :
    cumulativeResidualEntropy μ = ∫ x, -survivalFun μ x * Real.log (survivalFun μ x) := by rfl

/-- Nonnegativity of `InformationTheory.cumulativeResidualEntropy`. -/
theorem cumulativeResidualEntropy_nonneg (μ : Measure ℝ) :
    0 ≤ cumulativeResidualEntropy μ := by
  rw [cumulativeResidualEntropy_def]
  exact integral_nonneg fun x ↦ by
    rw [neg_mul]
    exact neg_nonneg.mpr <|
      mul_nonpos_of_nonneg_of_nonpos (survivalFun_nonneg μ x)
        (Real.log_nonpos (survivalFun_nonneg μ x) (survivalFun_le_one μ x))

/-- Cumulative entropy
$\mathcal{CE}(X) = -\int_{\mathbb{R}} F(x) \log F(x)\,\mathrm{d}x$. -/
noncomputable def cumulativeEntropy (μ : Measure ℝ) : ℝ :=
  ∫ x, -cdf μ x * Real.log (cdf μ x)

/-- Definitional expansion of `InformationTheory.cumulativeEntropy`. -/
theorem cumulativeEntropy_def (μ : Measure ℝ) :
    cumulativeEntropy μ = ∫ x, -cdf μ x * Real.log (cdf μ x) := by rfl

/-- Cumulative distribution function under a positive affine map `x ↦ γ * x + δ`. -/
theorem cdf_map_affine (μ : Measure ℝ) [IsProbabilityMeasure μ] {γ : ℝ} (hγ : 0 < γ) (δ y : ℝ) :
    cdf (μ.map (fun x ↦ γ * x + δ)) y = cdf μ ((y - δ) / γ) := by
  have heq : (fun x : ℝ ↦ γ * x + δ) = (fun x : ℝ ↦ δ + γ * x) := funext fun x ↦ add_comm _ _
  rw [heq]
  exact TauCeti.Probability.cdf_map_affine_of_pos hγ y

/-- Survival function under a positive affine map `x ↦ γ * x + δ`. -/
theorem survivalFun_map_affine (μ : Measure ℝ) [IsProbabilityMeasure μ] {γ : ℝ} (hγ : 0 < γ)
    (δ y : ℝ) :
    survivalFun (μ.map (fun x ↦ γ * x + δ)) y = survivalFun μ ((y - δ) / γ) := by
  rw [survivalFun_def, survivalFun_def, cdf_map_affine μ hγ δ y]

end InformationTheory

namespace Papers.arxiv_2307_14290

/-! ### Support interval and cumulative information generating function -/

section CoreCigf

/-- Lower support endpoint $l = \inf\{x \in \mathbb{R} : F(x) > 0\}$ in $[-\infty, +\infty]$. -/
noncomputable def lowerSupport (μ : Measure ℝ) : EReal :=
  ⨅ x : {x : ℝ // 0 < cdf μ x}, (x.1 : EReal)

/-- Definitional expansion of `lowerSupport`. -/
theorem lowerSupport_def (μ : Measure ℝ) :
    lowerSupport μ = ⨅ x : {x : ℝ // 0 < cdf μ x}, (x.1 : EReal) := by rfl

/-- Upper support endpoint $r = \sup\{x \in \mathbb{R} : \overline{F}(x) > 0\}$ in
$[-\infty, +\infty]$. -/
noncomputable def upperSupport (μ : Measure ℝ) : EReal :=
  ⨆ x : {x : ℝ // 0 < survivalFun μ x}, (x.1 : EReal)

/-- Definitional expansion of `upperSupport`. -/
theorem upperSupport_def (μ : Measure ℝ) :
    upperSupport μ = ⨆ x : {x : ℝ // 0 < survivalFun μ x}, (x.1 : EReal) := by rfl

/-- `upperSupport μ` coincides unconditionally with `ProbabilityTheory.rightEndpoint μ`. -/
theorem upperSupport_eq_rightEndpoint (μ : Measure ℝ) :
    upperSupport μ = ProbabilityTheory.rightEndpoint μ := by
  rw [upperSupport_def, ProbabilityTheory.rightEndpoint_def]
  have hset : Set.range (fun x : {x : ℝ // 0 < survivalFun μ x} ↦ (x.1 : EReal)) =
      (fun x : ℝ ↦ (x : EReal)) '' {x : ℝ | cdf μ x < 1} := by
    ext z
    simp only [Set.mem_range, Subtype.exists, exists_prop, Set.mem_image, Set.mem_ofPred_eq,
      survivalFun_pos_iff_cdf_lt_one]
  rw [← hset, sSup_range]

/-- Active support locus $\{x \in \mathbb{R} : 0 < F(x) \land 0 < \overline{F}(x)\}$, which
agrees Lebesgue-a.e. with the open interval $(l, r)$. -/
def supportInterval (μ : Measure ℝ) : Set ℝ :=
  {x : ℝ | 0 < cdf μ x ∧ 0 < survivalFun μ x}

/-- Definitional expansion of `supportInterval`. -/
theorem supportInterval_def (μ : Measure ℝ) :
    supportInterval μ = {x : ℝ | 0 < cdf μ x ∧ 0 < survivalFun μ x} := by rfl

/-- Membership characterization for `supportInterval`. -/
@[simp, grind =]
theorem mem_supportInterval_iff {μ : Measure ℝ} {x : ℝ} :
    x ∈ supportInterval μ ↔ 0 < cdf μ x ∧ 0 < survivalFun μ x := by rfl

/-- `supportInterval μ` is measurable for every real measure `μ`. -/
@[measurability]
theorem measurableSet_supportInterval (μ : Measure ℝ) : MeasurableSet (supportInterval μ) := by
  rw [supportInterval_def]
  exact (measurableSet_lt measurable_const (monotone_cdf μ).measurable).inter
    (measurableSet_lt measurable_const (measurable_survivalFun μ))

/-- On `supportInterval μ`, `cdf μ x` lies strictly in `(0, 1)`. -/
theorem cdf_mem_Ioo_of_mem_supportInterval {μ : Measure ℝ} {x : ℝ} (hx : x ∈ supportInterval μ) :
    cdf μ x ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨hx.1, survivalFun_pos_iff_cdf_lt_one.mp hx.2⟩

/-- On `supportInterval μ`, `survivalFun μ x` lies strictly in `(0, 1)`. -/
theorem survivalFun_mem_Ioo_of_mem_supportInterval {μ : Measure ℝ} {x : ℝ}
    (hx : x ∈ supportInterval μ) : survivalFun μ x ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [mem_supportInterval_iff, survivalFun_def] at hx
  rw [survivalFun_def]
  exact ⟨hx.2, sub_lt_self 1 hx.1⟩

/-- `supportInterval μ` is order-connected (an interval in `ℝ`). -/
theorem ordConnected_supportInterval (μ : Measure ℝ) : (supportInterval μ).OrdConnected where
  out' _ hx _ hy _ hz :=
    ⟨lt_of_lt_of_le hx.1 (monotone_cdf μ hz.1),
      lt_of_lt_of_le hy.2 (antitone_survivalFun μ hz.2)⟩

/-- Any point strictly between `lowerSupport μ` and `upperSupport μ` lies in
`supportInterval μ`. -/
theorem mem_supportInterval_of_lowerSupport_lt_lt_upperSupport {μ : Measure ℝ} {x : ℝ}
    (hl : lowerSupport μ < (x : EReal)) (hr : (x : EReal) < upperSupport μ) :
    x ∈ supportInterval μ := by
  rw [lowerSupport_def, iInf_lt_iff] at hl
  rw [upperSupport_def, lt_iSup_iff] at hr
  rcases hl with ⟨⟨y, hy⟩, hyx⟩
  rcases hr with ⟨⟨z, hz⟩, hxz⟩
  exact ⟨lt_of_lt_of_le hy (monotone_cdf μ (EReal.coe_le_coe_iff.mp hyx.le)),
    lt_of_lt_of_le hz (antitone_survivalFun μ (EReal.coe_le_coe_iff.mp hxz.le))⟩

/-- Every point of `supportInterval μ` satisfies `lowerSupport μ ≤ x ≤ upperSupport μ`. -/
theorem lowerSupport_le_and_le_upperSupport_of_mem {μ : Measure ℝ} {x : ℝ}
    (hx : x ∈ supportInterval μ) :
    lowerSupport μ ≤ (x : EReal) ∧ (x : EReal) ≤ upperSupport μ := by
  refine ⟨?_, ?_⟩
  · rw [lowerSupport_def]
    exact iInf_le (fun y : {y : ℝ // 0 < cdf μ y} ↦ (y.1 : EReal)) ⟨x, hx.1⟩
  · rw [upperSupport_def]
    exact le_iSup (fun y : {y : ℝ // 0 < survivalFun μ y} ↦ (y.1 : EReal)) ⟨x, hx.2⟩

/-- Every probability measure assigns mass `1` to `[l, r]`, i.e. `ℙ(l ≤ X ≤ r) = 1`. -/
theorem ae_lowerSupport_le_and_le_upperSupport (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∀ᵐ (x : ℝ) ∂μ, lowerSupport μ ≤ (x : EReal) ∧ (x : EReal) ≤ upperSupport μ := by
  have h1 : ∀ᵐ (x : ℝ) ∂μ, lowerSupport μ ≤ (x : EReal) := by
    by_contra hnot
    rw [ae_iff] at hnot
    have hpos : 0 < μ {x : ℝ | ¬ (lowerSupport μ ≤ (x : EReal))} := pos_iff_ne_zero.mpr hnot
    by_cases hbot : lowerSupport μ = ⊥
    · simp [hbot] at hpos
    · by_cases htop : lowerSupport μ = ⊤
      · have hzero : ∀ x : ℝ, cdf μ x = 0 := fun x ↦ by
          by_contra hxne
          have hxpos : 0 < cdf μ x := (cdf_nonneg μ x).lt_of_ne' hxne
          have hle : (⊤ : EReal) ≤ (x : EReal) := by
            rw [← htop, lowerSupport_def]
            exact iInf_le (fun y : {y : ℝ // 0 < cdf μ y} ↦ (y.1 : EReal)) ⟨x, hxpos⟩
          simp at hle
        have htend := tendsto_cdf_atTop μ
        have hfun : (cdf μ : ℝ → ℝ) = fun _ ↦ 0 := funext hzero
        rw [hfun] at htend
        exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds htend)
      · let l : ℝ := (lowerSupport μ).toReal
        have hl_eq : lowerSupport μ = (l : EReal) := (EReal.coe_toReal htop hbot).symm
        have hlt : {x : ℝ | ¬ (lowerSupport μ ≤ (x : EReal))} = Set.Iio l := by
          ext x; simp [hl_eq]
        rw [hlt] at hpos
        have hUnion : Set.Iio l = ⋃ n : ℕ, Set.Iic (l - 1 / ((n : ℝ) + 1)) := by
          ext x
          simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Iic]
          constructor
          · intro hxl
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hxl)
            exact ⟨n, by linarith⟩
          · rintro ⟨n, hxn⟩
            have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            linarith
        rw [hUnion] at hpos
        have hex : ∃ n : ℕ, 0 < μ (Set.Iic (l - 1 / ((n : ℝ) + 1))) := by
          by_contra hall
          push Not at hall
          exact hpos.ne' (measure_iUnion_null fun n ↦ le_antisymm (hall n) zero_le)
        rcases hex with ⟨n, hn⟩
        have hcdf_lt : 0 < cdf μ (l - 1 / ((n : ℝ) + 1)) := by
          rw [cdf_eq_real, measureReal_def]
          exact ENNReal.toReal_pos hn.ne' (measure_ne_top μ _)
        have hle : (l : EReal) ≤ ((l - 1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
          rw [← hl_eq, lowerSupport_def]
          exact iInf_le (fun y : {y : ℝ // 0 < cdf μ y} ↦ (y.1 : EReal)) ⟨_, hcdf_lt⟩
        rw [EReal.coe_le_coe_iff] at hle
        have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
  have h2 : ∀ᵐ (x : ℝ) ∂μ, (x : EReal) ≤ upperSupport μ := by
    by_contra hnot
    rw [ae_iff] at hnot
    have hpos : 0 < μ {x : ℝ | ¬ ((x : EReal) ≤ upperSupport μ)} := pos_iff_ne_zero.mpr hnot
    by_cases hbot : upperSupport μ = ⊥
    · have hzero : ∀ x : ℝ, survivalFun μ x = 0 := fun x ↦ by
        by_contra hxne
        have hxpos : 0 < survivalFun μ x := (survivalFun_nonneg μ x).lt_of_ne' hxne
        have hle : (x : EReal) ≤ (⊥ : EReal) := by
          rw [← hbot, upperSupport_def]
          exact le_iSup (fun y : {y : ℝ // 0 < survivalFun μ y} ↦ (y.1 : EReal)) ⟨x, hxpos⟩
        simp at hle
      have htend := tendsto_survivalFun_atBot μ
      have hfun : survivalFun μ = fun _ ↦ 0 := funext hzero
      rw [hfun] at htend
      exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds htend)
    · by_cases htop : upperSupport μ = ⊤
      · simp [htop] at hpos
      · let r : ℝ := (upperSupport μ).toReal
        have hr_eq : upperSupport μ = (r : EReal) := (EReal.coe_toReal htop hbot).symm
        have hgt : {x : ℝ | ¬ ((x : EReal) ≤ upperSupport μ)} = Set.Ioi r := by
          ext x; simp [hr_eq]
        rw [hgt] at hpos
        have hUnion : Set.Ioi r = ⋃ n : ℕ, Set.Ioi (r + 1 / ((n : ℝ) + 1)) := by
          ext x
          simp only [Set.mem_Ioi, Set.mem_iUnion]
          constructor
          · intro hrx
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hrx)
            exact ⟨n, by linarith⟩
          · rintro ⟨n, hxn⟩
            have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            linarith
        rw [hUnion] at hpos
        have hex : ∃ n : ℕ, 0 < μ (Set.Ioi (r + 1 / ((n : ℝ) + 1))) := by
          by_contra hall
          push Not at hall
          exact hpos.ne' (measure_iUnion_null fun n ↦ le_antisymm (hall n) zero_le)
        rcases hex with ⟨n, hn⟩
        have hsf_gt : 0 < survivalFun μ (r + 1 / ((n : ℝ) + 1)) := by
          rw [survivalFun_eq_measureReal_Ioi, measureReal_def]
          exact ENNReal.toReal_pos hn.ne' (measure_ne_top μ _)
        have hle : ((r + 1 / ((n : ℝ) + 1) : ℝ) : EReal) ≤ (r : EReal) := by
          rw [← hr_eq, upperSupport_def]
          exact le_iSup (fun y : {y : ℝ // 0 < survivalFun μ y} ↦ (y.1 : EReal)) ⟨_, hsf_gt⟩
        rw [EReal.coe_le_coe_iff] at hle
        have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
  exact h1.and h2

/-- `supportInterval μ` agrees Lebesgue-a.e. with the open support interval
$\{x \in \mathbb{R} : l < x < r\}$. -/
theorem supportInterval_ae_eq_openInterval (μ : Measure ℝ) :
    supportInterval μ =ᵐ[volume]
      {x : ℝ | lowerSupport μ < (x : EReal) ∧ (x : EReal) < upperSupport μ} := by
  let O : Set ℝ := {x : ℝ | lowerSupport μ < (x : EReal) ∧ (x : EReal) < upperSupport μ}
  have hsub1 : O ⊆ supportInterval μ := fun x hx ↦
    mem_supportInterval_of_lowerSupport_lt_lt_upperSupport hx.1 hx.2
  have hdiff : supportInterval μ \ O ⊆
      {x : ℝ | (x : EReal) = lowerSupport μ} ∪ {x : ℝ | (x : EReal) = upperSupport μ} := by
    intro x hx
    have hle := lowerSupport_le_and_le_upperSupport_of_mem hx.1
    by_cases h1 : (x : EReal) = lowerSupport μ
    · exact Or.inl h1
    · by_cases h2 : (x : EReal) = upperSupport μ
      · exact Or.inr h2
      · exfalso
        exact hx.2 ⟨lt_of_le_of_ne hle.1 (Ne.symm h1), lt_of_le_of_ne hle.2 h2⟩
  have hsub_single : ∀ c : EReal, volume {x : ℝ | (x : EReal) = c} = 0 := fun c ↦ by
    by_cases hbot : c = ⊥
    · simp [hbot]
    · by_cases htop : c = ⊤
      · simp [htop]
      · have hcoe : c = ((c.toReal : ℝ) : EReal) := (EReal.coe_toReal htop hbot).symm
        have heq : {x : ℝ | (x : EReal) = c} = ({c.toReal} : Set ℝ) := by
          ext x
          rw [hcoe]
          simp
        rw [heq, Real.volume_singleton]
  have hnull1 : volume (supportInterval μ \ O) = 0 :=
    measure_mono_null hdiff (measure_union_null (hsub_single _) (hsub_single _))
  have hnull2 : volume (O \ supportInterval μ) = 0 := by
    rw [Set.sdiff_eq_empty.mpr hsub1, measure_empty]
  exact Filter.eventuallyEqSet_iff.mpr (ae_iff.mpr (by
    have hsymm : {x | ¬(x ∈ supportInterval μ ↔ x ∈ O)} =
        (supportInterval μ \ O) ∪ (O \ supportInterval μ) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_sdiff]; tauto
    rw [hsymm, measure_union_null hnull1 hnull2]))

/-- If `μ` has finite support interval `(l, r)` (`l < r`), `supportInterval μ` agrees
Lebesgue-a.e. with `Set.Ioo l r`. -/
theorem supportInterval_ae_eq_Ioo {μ : Measure ℝ} {l r : ℝ} (hlr : l < r)
    (hl : ∀ x, x < l → cdf μ x = 0) (hr : ∀ x, r ≤ x → survivalFun μ x = 0)
    (hpos : ∀ x ∈ Set.Ioo l r, 0 < cdf μ x ∧ 0 < survivalFun μ x) :
    supportInterval μ =ᵐ[volume] Set.Ioo l r := by
  have hsub1 : Set.Ioo l r ⊆ supportInterval μ := fun x hx ↦ hpos x hx
  have hsub2 : supportInterval μ ⊆ Set.Icc l r := by
    intro x hx
    refine ⟨?_, ?_⟩
    · by_contra hlt
      exact hx.1.ne' (hl x (not_le.mp hlt))
    · by_contra hgt
      exact hx.2.ne' (hr x (not_le.mp hgt).le)
  have hdiff : supportInterval μ \ Set.Ioo l r ⊆ ({l, r} : Set ℝ) := by
    intro x hx
    have hcc := hsub2 hx.1
    rcases eq_or_lt_of_le hcc.1 with rfl | hxl
    · simp
    · rcases eq_or_lt_of_le hcc.2 with rfl | hxr
      · simp
      · exact absurd ⟨hxl, hxr⟩ hx.2
  have hnull : volume (supportInterval μ \ Set.Ioo l r) = 0 :=
    measure_mono_null hdiff ((Set.finite_singleton r).insert l |>.measure_zero volume)
  have hnull2 : volume (Set.Ioo l r \ supportInterval μ) = 0 := by
    rw [Set.sdiff_eq_empty.mpr hsub1, measure_empty]
  exact Filter.eventuallyEqSet_iff.mpr (ae_iff.mpr (by
    have hsymm : {x | ¬(x ∈ supportInterval μ ↔ x ∈ Set.Ioo l r)} =
        (supportInterval μ \ Set.Ioo l r) ∪ (Set.Ioo l r \ supportInterval μ) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_sdiff]; tauto
    rw [hsymm, measure_union_null hnull hnull2]))

/-- If `μ` has half-line support `(0, +∞)`, `supportInterval μ` agrees Lebesgue-a.e. with
`Set.Ioi 0`. -/
theorem supportInterval_ae_eq_Ioi_zero {μ : Measure ℝ}
    (hl : ∀ x, x < 0 → cdf μ x = 0)
    (hpos : ∀ x, 0 < x → 0 < cdf μ x ∧ 0 < survivalFun μ x) :
    supportInterval μ =ᵐ[volume] Set.Ioi (0 : ℝ) := by
  have hsub1 : Set.Ioi (0 : ℝ) ⊆ supportInterval μ := fun x hx ↦ hpos x hx
  have hsub2 : supportInterval μ ⊆ Set.Ici (0 : ℝ) := by
    intro x hx
    by_contra hlt
    exact hx.1.ne' (hl x (not_le.mp hlt))
  have hdiff : supportInterval μ \ Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ) := by
    intro x hx
    have hci := hsub2 hx.1
    rcases eq_or_lt_of_le hci with rfl | hx0
    · simp
    · exact absurd hx0 hx.2
  have hnull : volume (supportInterval μ \ Set.Ioi (0 : ℝ)) = 0 :=
    measure_mono_null hdiff (Set.finite_singleton 0 |>.measure_zero volume)
  have hnull2 : volume (Set.Ioi (0 : ℝ) \ supportInterval μ) = 0 := by
    rw [Set.sdiff_eq_empty.mpr hsub1, measure_empty]
  exact Filter.eventuallyEqSet_iff.mpr (ae_iff.mpr (by
    have hsymm : {x | ¬(x ∈ supportInterval μ ↔ x ∈ Set.Ioi (0 : ℝ))} =
        (supportInterval μ \ Set.Ioi (0 : ℝ)) ∪ (Set.Ioi (0 : ℝ) \ supportInterval μ) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_sdiff]; tauto
    rw [hsymm, measure_union_null hnull hnull2]))

/-- Finiteness domain
$D_X = \{(\alpha, \beta) \in \mathbb{R}^2 : G_X(\alpha, \beta) < +\infty\}$
of the cumulative information generating function. -/
def cigfDomain (μ : Measure ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | IntegrableOn (fun x ↦ cdf μ x ^ p.1 * survivalFun μ x ^ p.2) (supportInterval μ)}

/-- Membership characterization for `cigfDomain`. -/
@[simp, grind =]
theorem mem_cigfDomain_iff {μ : Measure ℝ} {p : ℝ × ℝ} :
    p ∈ cigfDomain μ ↔
      IntegrableOn (fun x ↦ cdf μ x ^ p.1 * survivalFun μ x ^ p.2) (supportInterval μ) := by
  rfl

/-- Upward monotonicity of `cigfDomain` in both exponents. -/
theorem cigfDomain_mono {μ : Measure ℝ} {α₁ α₂ β₁ β₂ : ℝ} (hα : α₁ ≤ α₂) (hβ : β₁ ≤ β₂)
    (h : (α₁, β₁) ∈ cigfDomain μ) : (α₂, β₂) ∈ cigfDomain μ := by
  rw [mem_cigfDomain_iff] at h ⊢
  refine h.mono' ?_ ?_
  · refine AEStronglyMeasurable.mul ?_ ?_
    · exact (((monotone_cdf μ).measurable.pow_const α₂).aestronglyMeasurable).restrict
    · exact (((measurable_survivalFun μ).pow_const β₂).aestronglyMeasurable).restrict
  · filter_upwards [ae_restrict_mem (measurableSet_supportInterval μ)] with x hx
    have hc := cdf_mem_Ioo_of_mem_supportInterval hx
    have hs := survivalFun_mem_Ioo_of_mem_supportInterval hx
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hc.1.le _) (Real.rpow_nonneg hs.1.le _))]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hc.1 hc.2.le hα)
      (Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2.le hβ) (Real.rpow_nonneg hs.1.le _)
      (Real.rpow_nonneg hc.1.le _)

/-- Cumulative information generating function
$G_X(\alpha, \beta) = \int_l^r [F(x)]^\alpha [\overline{F}(x)]^\beta\,\mathrm{d}x$. -/
noncomputable def cigf (μ : Measure ℝ) (α β : ℝ) : ℝ :=
  ∫ x in supportInterval μ, cdf μ x ^ α * survivalFun μ x ^ β

/-- Definitional expansion of `cigf`. -/
theorem cigf_def (μ : Measure ℝ) (α β : ℝ) :
    cigf μ α β = ∫ x in supportInterval μ, cdf μ x ^ α * survivalFun μ x ^ β := by rfl

/-- `cigf μ α β` is always nonnegative. -/
theorem cigf_nonneg (μ : Measure ℝ) (α β : ℝ) : 0 ≤ cigf μ α β := by
  rw [cigf_def]
  exact setIntegral_nonneg (measurableSet_supportInterval μ) fun x _ ↦
    mul_nonneg (Real.rpow_nonneg (cdf_nonneg μ x) _) (Real.rpow_nonneg (survivalFun_nonneg μ x) _)

/-- For a degenerate (Dirac) distribution, `supportInterval` is empty. -/
@[simp]
theorem supportInterval_dirac (c : ℝ) : supportInterval (Measure.dirac c) = ∅ := by
  ext x
  simp only [mem_supportInterval_iff, survivalFun_dirac, Set.mem_empty_iff_false, iff_false,
    not_and, not_lt]
  intro hx
  split_ifs with hxc
  · have hcdf : cdf (Measure.dirac c) x = 0 := by
      have h1 := survivalFun_def (Measure.dirac c) x
      rw [survivalFun_dirac, ite_eq_left hxc] at h1
      linarith
    linarith
  · exact le_rfl

/-- For a degenerate (Dirac) distribution, the CIGF vanishes identically. -/
@[simp]
theorem cigf_dirac (c α β : ℝ) : cigf (Measure.dirac c) α β = 0 := by
  rw [cigf_def, supportInterval_dirac, setIntegral_empty]

/-- A probability measure has empty `supportInterval` if and only if it is a Dirac mass. -/
theorem supportInterval_eq_empty_iff_exists_dirac (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    supportInterval μ = ∅ ↔ ∃ c : ℝ, μ = Measure.dirac c := by
  constructor
  · intro hemp
    have h01 : ∀ x : ℝ, cdf μ x = 0 ∨ cdf μ x = 1 := by
      intro x
      by_contra hnot
      push Not at hnot
      have hpos : 0 < cdf μ x := (cdf_nonneg μ x).lt_of_ne' hnot.1
      have hlt : cdf μ x < 1 := (cdf_le_one μ x).lt_of_ne hnot.2
      have hmem : x ∈ supportInterval μ := ⟨hpos, survivalFun_pos_iff_cdf_lt_one.mpr hlt⟩
      rw [hemp] at hmem
      exact Set.notMem_empty x hmem
    let S : Set ℝ := {x : ℝ | cdf μ x = 1}
    have hS_ne : S.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      have hzero : ∀ x, cdf μ x = 0 := fun x ↦ by
        rcases h01 x with h | h
        · exact h
        · have hx : x ∈ S := h
          rw [hne] at hx
          exact absurd hx (Set.notMem_empty x)
      have htend := tendsto_cdf_atTop μ
      have hfun : (cdf μ : ℝ → ℝ) = fun _ ↦ 0 := funext hzero
      rw [hfun] at htend
      exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds htend)
    have hS_bdd : BddBelow S := by
      by_contra hnb
      rw [bddBelow_def] at hnb
      push Not at hnb
      have hall : ∀ x : ℝ, cdf μ x = 1 := fun x ↦ by
        obtain ⟨y, hyS, hyx⟩ := hnb x
        exact le_antisymm (cdf_le_one μ x) (hyS.symm.le.trans (monotone_cdf μ hyx.le))
      have htend := tendsto_cdf_atBot μ
      have hfun : (cdf μ : ℝ → ℝ) = fun _ ↦ 1 := funext hall
      rw [hfun] at htend
      exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds htend)
    let c := sInf S
    refine ⟨c, (Measure.cdf_eq_iff μ (Measure.dirac c)).mp (StieltjesFunction.ext fun x ↦ ?_)⟩
    rw [TauCeti.Probability.cdf_dirac]
    split_ifs with hcx
    · by_cases heq : x = c
      · have hright : ∀ n : ℕ, c + 1 / ((n : ℝ) + 1) ∈ S := fun n ↦ by
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := div_pos zero_lt_one (by positivity)
          obtain ⟨y, hyS, hy⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right c hpos)
          exact le_antisymm (cdf_le_one μ _) (hyS.symm.le.trans (monotone_cdf μ hy.le))
        have ht0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hadd : Tendsto (fun n : ℕ ↦ c + 1 / ((n : ℝ) + 1)) atTop (𝓝 c) := by
          simpa using tendsto_const_nhds.add ht0
        have htend : Tendsto (fun n : ℕ ↦ cdf μ (c + 1 / ((n : ℝ) + 1))) atTop (𝓝 (cdf μ c)) :=
          ((cdf μ).right_continuous c).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hadd,
            Eventually.of_forall fun n ↦ Set.mem_Ici.mpr (le_add_of_nonneg_right (by positivity))⟩)
        have hconst : ∀ n : ℕ, cdf μ (c + 1 / ((n : ℝ) + 1)) = 1 := hright
        have hfun : (fun n : ℕ ↦ cdf μ (c + 1 / ((n : ℝ) + 1))) = fun _ ↦ 1 := funext hconst
        rw [hfun] at htend
        rw [heq]
        exact tendsto_nhds_unique htend tendsto_const_nhds
      · obtain ⟨y, hyS, hy⟩ := exists_lt_of_csInf_lt hS_ne (lt_of_le_of_ne hcx (Ne.symm heq))
        exact le_antisymm (cdf_le_one μ x) (hyS.symm.le.trans (monotone_cdf μ hy.le))
    · have hxc : x < c := not_le.mp hcx
      rcases h01 x with hx0 | hx1
      · exact hx0
      · exact absurd (csInf_le hS_bdd hx1) (not_le.mpr hxc)
  · rintro ⟨c, rfl⟩
    exact supportInterval_dirac c

/-- For a nondegenerate distribution (where `supportInterval μ` is nonempty) and
`(α, β) ∈ cigfDomain μ`, the CIGF is strictly positive. -/
theorem cigf_pos_of_nondegenerate {μ : Measure ℝ} {α β : ℝ}
    (hne : (supportInterval μ).Nonempty) (hdom : (α, β) ∈ cigfDomain μ) :
    0 < cigf μ α β := by
  rcases hne with ⟨x₀, hx₀⟩
  obtain ⟨u, hu, hIcc⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    ((rightContinuous_survivalFun μ x₀) (Ioi_mem_nhds hx₀.2))
  have hsub : Set.Ioo x₀ u ⊆ supportInterval μ := fun x hx ↦
    ⟨lt_of_lt_of_le hx₀.1 (monotone_cdf μ hx.1.le), hIcc ⟨hx.1.le, hx.2.le⟩⟩
  have hpos_on : ∀ x ∈ supportInterval μ, 0 < cdf μ x ^ α * survivalFun μ x ^ β :=
    fun x hx ↦ mul_pos (Real.rpow_pos_of_pos hx.1 _) (Real.rpow_pos_of_pos hx.2 _)
  have hmeas_pos : 0 < volume (supportInterval μ) := by
    calc (0 : ℝ≥0∞) < volume (Set.Ioo x₀ u) := by simp [hu]
      _ ≤ volume (supportInterval μ) := measure_mono hsub
  rw [cigf_def]
  rw [mem_cigfDomain_iff] at hdom
  exact (setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun x ↦
      mul_nonneg (Real.rpow_nonneg (cdf_nonneg μ x) _)
        (Real.rpow_nonneg (survivalFun_nonneg μ x) _))
    hdom).mpr (by
      have hsupp : Function.support (fun x ↦ cdf μ x ^ α * survivalFun μ x ^ β) ∩
          supportInterval μ = supportInterval μ := by
        ext x
        simp only [Set.mem_inter_iff, Function.mem_support, and_iff_right_iff_imp]
        intro hx
        exact (hpos_on x hx).ne'
      rw [hsupp]
      exact hmeas_pos)

/-- For a discrete probability distribution supported on sorted atoms
$x_0 \le x_1 \le \dots \le x_n$ with $0 < F(x_0)$, $F(x_k) < 1$ for $k < n$, and cumulative
probabilities $P_k = F(x_k)$, the CIGF reduces to the finite Riemann sum
$\sum_{k=0}^{n-1} P_k^\alpha (1 - P_k)^\beta (x_{k+1} - x_k)$. -/
theorem cigf_discrete_fin {n : ℕ} {μ : Measure ℝ}
    {x : Fin (n + 1) → ℝ} (hx_mono : Monotone x)
    (hx_bot : ∀ t, t < x 0 → cdf μ t = 0)
    (hx_top : ∀ t, x (Fin.last n) ≤ t → cdf μ t = 1)
    (hx_pos : 0 < cdf μ (x 0))
    (hx_lt_one : ∀ k : Fin n, cdf μ (x k.castSucc) < 1)
    (hx_step : ∀ k : Fin n, ∀ t ∈ Set.Ioo (x k.castSucc) (x k.succ),
      cdf μ t = cdf μ (x k.castSucc))
    (α β : ℝ) :
    cigf μ α β =
      ∑ k : Fin n, cdf μ (x k.castSucc) ^ α * (1 - cdf μ (x k.castSucc)) ^ β *
        (x k.succ - x k.castSucc) := by
  rw [cigf_def]
  have hsub : supportInterval μ ⊆ Set.Ico (x 0) (x (Fin.last n)) := by
    intro t ht
    refine ⟨?_, ?_⟩
    · by_contra hle
      exact ht.1.ne' (hx_bot t (not_le.mp hle))
    · by_contra hge
      have h1 : survivalFun μ t = 0 := by
        rw [survivalFun_def, hx_top t (not_lt.mp hge), sub_self]
      exact ht.2.ne' h1
  have h_ae_eq : (supportInterval μ : Set ℝ) =ᵐ[volume]
      ⋃ k : Fin n, Set.Ioo (x k.castSucc) (x k.succ) := by
    have hfin_null : volume (Set.range x) = 0 := (Set.finite_range x).measure_zero volume
    rw [Filter.eventuallyEqSet_iff, ae_iff]
    refine measure_mono_null (fun t ht ↦ ?_) hfin_null
    simp only [Set.mem_ofPred_eq] at ht
    by_contra hnot_mem
    have h_iff : t ∈ supportInterval μ ↔ t ∈ ⋃ k : Fin n, Set.Ioo (x k.castSucc) (x k.succ) := by
      constructor
      · intro hts
        have h0n := hsub hts
        have h_ex : ∃ m : ℕ, ∃ hm : m < n + 1, t < x ⟨m, hm⟩ :=
          ⟨n, Nat.lt_succ_self n, h0n.2⟩
        let j := Nat.find h_ex
        have hj_spec := Nat.find_spec h_ex
        rcases hj_spec with ⟨hj_lt, htxj⟩
        have hj_pos : 0 < j := by
          rcases Nat.eq_zero_or_pos j with hj0 | hjp
          · exfalso
            have h0 : (⟨j, hj_lt⟩ : Fin (n + 1)) = 0 := Fin.ext hj0
            rw [h0] at htxj
            exact not_lt.mpr h0n.1 htxj
          · exact hjp
        have hj_sub_lt : j - 1 < n := by omega
        let k : Fin n := ⟨j - 1, hj_sub_lt⟩
        have hk_succ : k.succ = ⟨j, hj_lt⟩ := by ext; simp [k]; omega
        have h_ge : x k.castSucc ≤ t := by
          by_contra hlt_prev
          have hfind_le := Nat.find_min' h_ex (m := j - 1) ⟨by omega, not_le.mp hlt_prev⟩
          omega
        have h_ne : x k.castSucc ≠ t := fun heq ↦ hnot_mem ⟨k.castSucc, heq⟩
        exact Set.mem_iUnion.mpr ⟨k, lt_of_le_of_ne h_ge h_ne, hk_succ ▸ htxj⟩
      · intro htu
        rcases Set.mem_iUnion.mp htu with ⟨k, htk⟩
        have h_const := hx_step k t htk
        rw [mem_supportInterval_iff, h_const, survivalFun_def, h_const, sub_pos]
        exact ⟨lt_of_lt_of_le hx_pos (monotone_cdf μ (hx_mono (Fin.zero_le _))), hx_lt_one k⟩
    exact ht h_iff
  rw [setIntegral_congr_set h_ae_eq]
  have hdisj : Pairwise fun i j : Fin n ↦
      Disjoint (Set.Ioo (x i.castSucc) (x i.succ)) (Set.Ioo (x j.castSucc) (x j.succ)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro t hti htj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hle : x i.succ ≤ x j.castSucc := hx_mono (Fin.succ_le_castSucc_iff.mpr hlt)
      linarith [hti.2, htj.1]
    · exact hij rfl
    · have hle : x j.succ ≤ x i.castSucc := hx_mono (Fin.succ_le_castSucc_iff.mpr hgt)
      linarith [htj.2, hti.1]
  rw [integral_iUnion_fintype (fun _ ↦ measurableSet_Ioo) hdisj]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcongr : EqOn (fun t ↦ cdf μ t ^ α * survivalFun μ t ^ β)
        (fun _ ↦ cdf μ (x k.castSucc) ^ α * (1 - cdf μ (x k.castSucc)) ^ β)
        (Set.Ioo (x k.castSucc) (x k.succ)) := by
      intro t ht
      dsimp only
      rw [hx_step k t ht, survivalFun_def, hx_step k t ht]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_const, Measure.real,
      Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr (hx_mono (Fin.castSucc_le_succ k))),
      smul_eq_mul, mul_comm]
  · intro k
    refine IntegrableOn.congr_fun
      (integrableOn_const (C := cdf μ (x k.castSucc) ^ α * (1 - cdf μ (x k.castSucc)) ^ β)
        (hs := measure_Ioo_lt_top.ne))
      (fun t ht ↦ by rw [hx_step k t ht, survivalFun_def, hx_step k t ht])
      measurableSet_Ioo

end CoreCigf

/-! ### Marginal cumulative information generating measures -/

section Marginals

/-- Cumulative information generating measure
$H_X(\alpha) = G_X(\alpha, 0) = \int_l^r [F(x)]^\alpha\,\mathrm{d}x$
(Definition 2.2, Eq. `\eqref{H_X}`). -/
noncomputable def cumInfoGen (μ : Measure ℝ) (α : ℝ) : ℝ :=
  cigf μ α 0

/-- Definitional expansion of `cumInfoGen`. -/
theorem cumInfoGen_def (μ : Measure ℝ) (α : ℝ) : cumInfoGen μ α = cigf μ α 0 := by rfl

/-- Integral expression
$H_X(\alpha) = \int_{\mathrm{supportInterval}} [F(x)]^\alpha\,\mathrm{d}x$. -/
theorem cumInfoGen_eq_integral (μ : Measure ℝ) (α : ℝ) :
    cumInfoGen μ α = ∫ x in supportInterval μ, cdf μ x ^ α := by
  simp [cumInfoGen_def, cigf_def]

/-- `cumInfoGen μ α` is always nonnegative. -/
theorem cumInfoGen_nonneg (μ : Measure ℝ) (α : ℝ) : 0 ≤ cumInfoGen μ α :=
  cigf_nonneg μ α 0

/-- For a Dirac mass, `cumInfoGen` vanishes identically. -/
@[simp]
theorem cumInfoGen_dirac (c α : ℝ) : cumInfoGen (Measure.dirac c) α = 0 := by
  simp [cumInfoGen_def]

/-- Cumulative residual information generating measure
$K_X(\beta) = G_X(0, \beta) = \int_l^r [\overline{F}(x)]^\beta\,\mathrm{d}x$
(Definition 2.2, Eq. `\eqref{CIG}`). -/
noncomputable def cumResInfoGen (μ : Measure ℝ) (β : ℝ) : ℝ :=
  cigf μ 0 β

/-- Definitional expansion of `cumResInfoGen`. -/
theorem cumResInfoGen_def (μ : Measure ℝ) (β : ℝ) : cumResInfoGen μ β = cigf μ 0 β := by rfl

/-- Integral expression
$K_X(\beta) = \int_{\mathrm{supportInterval}} [\overline{F}(x)]^\beta\,\mathrm{d}x$. -/
theorem cumResInfoGen_eq_integral (μ : Measure ℝ) (β : ℝ) :
    cumResInfoGen μ β = ∫ x in supportInterval μ, survivalFun μ x ^ β := by
  simp [cumResInfoGen_def, cigf_def]

/-- `cumResInfoGen μ β` is always nonnegative. -/
theorem cumResInfoGen_nonneg (μ : Measure ℝ) (β : ℝ) : 0 ≤ cumResInfoGen μ β :=
  cigf_nonneg μ 0 β

/-- For a Dirac mass, `cumResInfoGen` vanishes identically. -/
@[simp]
theorem cumResInfoGen_dirac (c β : ℝ) : cumResInfoGen (Measure.dirac c) β = 0 := by
  simp [cumResInfoGen_def]

end Marginals

/-! ### Odds function and proportional hazard / reversed hazard models -/

section OddsAndProportional

/-- Odds function $\theta(x) = \overline{F}(x) / F(x)$ (Eq. `\eqref{Odds Function}`). -/
noncomputable def oddsFun (μ : Measure ℝ) (x : ℝ) : ℝ :=
  survivalFun μ x / cdf μ x

/-- Definitional expansion of `oddsFun`. -/
theorem oddsFun_def (μ : Measure ℝ) (x : ℝ) : oddsFun μ x = survivalFun μ x / cdf μ x := by rfl

/-- On `supportInterval μ`, `oddsFun μ x` is strictly positive. -/
theorem oddsFun_pos_of_mem_supportInterval {μ : Measure ℝ} {x : ℝ}
    (hx : x ∈ supportInterval μ) : 0 < oddsFun μ x := by
  rw [oddsFun_def]
  exact div_pos hx.2 hx.1

/-- Domain $D_{X,\theta} = \{\beta \in \mathbb{R} : G_X(-\beta, \beta) < +\infty\}$ for the
odds-function representation of the CIGF. -/
def oddsCigfDomain (μ : Measure ℝ) : Set ℝ :=
  {β : ℝ | (-β, β) ∈ cigfDomain μ}

/-- Membership characterization for `oddsCigfDomain`. -/
@[simp, grind =]
theorem mem_oddsCigfDomain_iff {μ : Measure ℝ} {β : ℝ} :
    β ∈ oddsCigfDomain μ ↔ (-β, β) ∈ cigfDomain μ := by rfl

/-- First odds-function representation of the CIGF (Eq. `\eqref{Odds Function}` consequence):
$G_X(\alpha, \beta) = \int_l^r [F(x)]^{\alpha+\beta} [\theta(x)]^\beta\,\mathrm{d}x$. -/
theorem cigf_eq_integral_oddsFun_left (μ : Measure ℝ) (α β : ℝ) :
    cigf μ α β = ∫ x in supportInterval μ, cdf μ x ^ (α + β) * oddsFun μ x ^ β := by
  rw [cigf_def]
  refine setIntegral_congr_fun (measurableSet_supportInterval μ) fun x hx ↦ ?_
  rw [oddsFun_def, Real.div_rpow (survivalFun_nonneg μ x) (cdf_nonneg μ x),
    Real.rpow_add hx.1, mul_assoc, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hx.1 β).ne']

/-- Second odds-function representation of the CIGF:
$G_X(\alpha, \beta) = \int_l^r [\theta(x)]^{-\alpha}
[\overline{F}(x)]^{\alpha+\beta}\,\mathrm{d}x$. -/
theorem cigf_eq_integral_oddsFun_right (μ : Measure ℝ) (α β : ℝ) :
    cigf μ α β = ∫ x in supportInterval μ, oddsFun μ x ^ (-α) * survivalFun μ x ^ (α + β) := by
  rw [cigf_def]
  refine setIntegral_congr_fun (measurableSet_supportInterval μ) fun x hx ↦ ?_
  rw [oddsFun_def, Real.div_rpow (survivalFun_nonneg μ x) (cdf_nonneg μ x),
    Real.rpow_neg (cdf_nonneg μ x), Real.rpow_neg (survivalFun_nonneg μ x),
    Real.rpow_add hx.2]
  have ha : cdf μ x ^ α ≠ 0 := (Real.rpow_pos_of_pos hx.1 α).ne'
  have hb : survivalFun μ x ^ α ≠ 0 := (Real.rpow_pos_of_pos hx.2 α).ne'
  field_simp

/-- Anti-diagonal specialization $G_X(-\beta, \beta) = \int_l^r [\theta(x)]^\beta\,\mathrm{d}x$
(Eq. `\eqref{G_X in terms of only Odds Function with beta}`). -/
theorem cigf_neg_self_eq_integral_oddsFun (μ : Measure ℝ) (β : ℝ) :
    cigf μ (-β) β = ∫ x in supportInterval μ, oddsFun μ x ^ β := by
  rw [cigf_eq_integral_oddsFun_left]
  refine setIntegral_congr_fun (measurableSet_supportInterval μ) fun x _ ↦ ?_
  simp

/-- Survival function under the proportional hazard model
$\overline{F}_{X^*_\gamma}(x) = [\overline{F}(x)]^\gamma$
(Eq. `\eqref{propotional hazard model}`). -/
noncomputable def propHazardSurvival (μ : Measure ℝ) (γ x : ℝ) : ℝ :=
  survivalFun μ x ^ γ

/-- Definitional expansion of `propHazardSurvival`. -/
theorem propHazardSurvival_def (μ : Measure ℝ) (γ x : ℝ) :
    propHazardSurvival μ γ x = survivalFun μ x ^ γ := by rfl

/-- Cumulative distribution function under the proportional reversed hazard model
$F_{\hat{X}_\theta}(x) = [F(x)]^\theta$
(Eq. `\eqref{proportional reversed hazard model}`). -/
noncomputable def propRevHazardCdf (μ : Measure ℝ) (θ x : ℝ) : ℝ :=
  cdf μ x ^ θ

/-- Definitional expansion of `propRevHazardCdf`. -/
theorem propRevHazardCdf_def (μ : Measure ℝ) (θ x : ℝ) :
    propRevHazardCdf μ θ x = cdf μ x ^ θ := by rfl

private noncomputable def propHazardStieltjes (μ : Measure ℝ) {γ : ℝ} (hγ : 0 < γ) :
    StieltjesFunction ℝ where
  toFun x := 1 - survivalFun μ x ^ γ
  mono' _ _ hxy := sub_le_sub_left
    (Real.rpow_le_rpow (survivalFun_nonneg μ _) (antitone_survivalFun μ hxy) hγ.le) 1
  right_continuous' x := continuousWithinAt_const.sub
    ((rightContinuous_survivalFun μ x).rpow_const (Or.inr hγ.le))

private lemma tendsto_propHazardStieltjes_atBot (μ : Measure ℝ) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (propHazardStieltjes μ hγ) atBot (𝓝 0) := by
  have ht : Tendsto (fun t ↦ 1 - survivalFun μ t ^ γ) atBot (𝓝 (1 - (1 : ℝ) ^ γ)) :=
    tendsto_const_nhds.sub ((tendsto_survivalFun_atBot μ).rpow_const (Or.inr hγ.le))
  simpa [propHazardStieltjes] using ht

private lemma tendsto_propHazardStieltjes_atTop (μ : Measure ℝ) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (propHazardStieltjes μ hγ) atTop (𝓝 1) := by
  have ht : Tendsto (fun t ↦ 1 - survivalFun μ t ^ γ) atTop (𝓝 (1 - (0 : ℝ) ^ γ)) :=
    tendsto_const_nhds.sub ((tendsto_survivalFun_atTop μ).rpow_const (Or.inr hγ.le))
  simpa [propHazardStieltjes, Real.zero_rpow hγ.ne'] using ht

/-- Probability measure $X^*_\gamma$ realizing the proportional hazard model with
$\overline{F}_{X^*_\gamma}(x) = [\overline{F}_X(x)]^\gamma$ for $\gamma > 0$. -/
noncomputable def propHazardMeasure (μ : Measure ℝ) {γ : ℝ} (hγ : 0 < γ) : Measure ℝ :=
  (propHazardStieltjes μ hγ).measure

scoped instance instIsProbabilityMeasurePropHazard (μ : Measure ℝ) {γ : ℝ} (hγ : 0 < γ) :
    IsProbabilityMeasure (propHazardMeasure μ hγ) := by
  constructor
  simpa [propHazardMeasure] using (propHazardStieltjes μ hγ).measure_univ
    (tendsto_propHazardStieltjes_atBot μ hγ) (tendsto_propHazardStieltjes_atTop μ hγ)

/-- The CDF of `propHazardMeasure μ hγ` is `1 - (survivalFun μ x) ^ γ`. -/
theorem cdf_propHazardMeasure (μ : Measure ℝ) {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    cdf (propHazardMeasure μ hγ) x = 1 - survivalFun μ x ^ γ := by
  rw [propHazardMeasure, ProbabilityTheory.cdf_measure_stieltjesFunction _
    (tendsto_propHazardStieltjes_atBot μ hγ) (tendsto_propHazardStieltjes_atTop μ hγ)]
  rfl

/-- The survival function of `propHazardMeasure μ hγ` is `propHazardSurvival μ γ`. -/
theorem survivalFun_propHazardMeasure (μ : Measure ℝ) {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    survivalFun (propHazardMeasure μ hγ) x = propHazardSurvival μ γ x := by
  rw [survivalFun_def, cdf_propHazardMeasure μ hγ, propHazardSurvival_def]
  ring

/-- Support interval of `propHazardMeasure μ hγ` equals `supportInterval μ`. -/
theorem supportInterval_propHazardMeasure (μ : Measure ℝ) {γ : ℝ} (hγ : 0 < γ) :
    supportInterval (propHazardMeasure μ hγ) = supportInterval μ := by
  ext x
  simp only [mem_supportInterval_iff, cdf_propHazardMeasure μ hγ,
    survivalFun_propHazardMeasure μ hγ, propHazardSurvival_def, sub_pos]
  constructor
  · rintro ⟨h1, h2⟩
    have hsf_pos : 0 < survivalFun μ x := by
      by_contra hle
      have h0 : survivalFun μ x = 0 := le_antisymm (not_lt.mp hle) (survivalFun_nonneg μ x)
      rw [h0, Real.zero_rpow hγ.ne'] at h2
      exact lt_irrefl 0 h2
    have hcdf_pos : 0 < cdf μ x := by
      by_contra hle
      have h0 : cdf μ x = 0 := le_antisymm (not_lt.mp hle) (cdf_nonneg μ x)
      have hsf1 : survivalFun μ x = 1 := by rw [survivalFun_def, h0, sub_zero]
      rw [hsf1, Real.one_rpow] at h1
      exact lt_irrefl 1 h1
    exact ⟨hcdf_pos, hsf_pos⟩
  · rintro ⟨h1, h2⟩
    have hc := survivalFun_mem_Ioo_of_mem_supportInterval ⟨h1, h2⟩
    exact ⟨Real.rpow_lt_one hc.1.le hc.2 hγ, Real.rpow_pos_of_pos h2 γ⟩

/-- Support interval of `ProbabilityTheory.propRevHazardMeasure μ θ` (a probability measure by
`ProbabilityTheory.isProbabilityMeasure_propRevHazardMeasure`) equals `supportInterval μ`. -/
theorem supportInterval_propRevHazardMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ] {θ : ℝ}
    (hθ : 0 < θ) :
    supportInterval (ProbabilityTheory.propRevHazardMeasure μ θ) = supportInterval μ := by
  ext x
  simp only [mem_supportInterval_iff, survivalFun_def,
    ProbabilityTheory.cdf_propRevHazardMeasure hθ, sub_pos]
  constructor
  · rintro ⟨h1, h2⟩
    have hcdf_pos : 0 < cdf μ x := by
      by_contra hle
      have h0 : cdf μ x = 0 := le_antisymm (not_lt.mp hle) (cdf_nonneg μ x)
      rw [h0, Real.zero_rpow hθ.ne'] at h1
      exact lt_irrefl 0 h1
    have hcdf_lt : cdf μ x < 1 := by
      by_contra hge
      have h1' : cdf μ x = 1 := le_antisymm (cdf_le_one μ x) (not_lt.mp hge)
      rw [h1', Real.one_rpow] at h2
      exact lt_irrefl 1 h2
    exact ⟨hcdf_pos, hcdf_lt⟩
  · rintro ⟨h1, h2⟩
    exact ⟨Real.rpow_pos_of_pos h1 θ, Real.rpow_lt_one h1.le h2 hθ⟩

/-- Remark 2.5(i) (measure form): under the proportional hazard model with $\gamma > 0$,
$K_{X^*_\gamma}(\beta) = K_X(\gamma\beta)$. -/
theorem cumResInfoGen_propHazardMeasure (μ : Measure ℝ) {γ : ℝ} (hγ : 0 < γ) (β : ℝ) :
    cumResInfoGen (propHazardMeasure μ hγ) β = cumResInfoGen μ (γ * β) := by
  rw [cumResInfoGen_eq_integral, cumResInfoGen_eq_integral, supportInterval_propHazardMeasure μ hγ]
  refine setIntegral_congr_fun (measurableSet_supportInterval μ) fun x _ ↦ ?_
  rw [survivalFun_propHazardMeasure μ hγ, propHazardSurvival_def,
    ← Real.rpow_mul (survivalFun_nonneg μ x)]

/-- Remark 2.5(ii) (measure form): under the proportional reversed hazard model with $\theta > 0$,
$H_{\hat{X}_\theta}(\alpha) = H_X(\theta\alpha)$ for
`ProbabilityTheory.propRevHazardMeasure μ θ` (a probability measure by
`ProbabilityTheory.isProbabilityMeasure_propRevHazardMeasure`). -/
theorem cumInfoGen_propRevHazardMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ] {θ : ℝ}
    (hθ : 0 < θ) (α : ℝ) :
    cumInfoGen (ProbabilityTheory.propRevHazardMeasure μ θ) α = cumInfoGen μ (θ * α) := by
  rw [cumInfoGen_eq_integral, cumInfoGen_eq_integral, supportInterval_propRevHazardMeasure μ hθ]
  refine setIntegral_congr_fun (measurableSet_supportInterval μ) fun x _ ↦ ?_
  rw [ProbabilityTheory.cdf_propRevHazardMeasure hθ, ← Real.rpow_mul (cdf_nonneg μ x)]

/-- Remark 2.5(i) (pointwise function form). -/
theorem integral_propHazardSurvival_rpow (μ : Measure ℝ) (γ β : ℝ) :
    ∫ x in supportInterval μ, propHazardSurvival μ γ x ^ β = cumResInfoGen μ (γ * β) := by
  rw [cumResInfoGen_eq_integral]
  refine setIntegral_congr_fun (measurableSet_supportInterval μ) fun x _ ↦ ?_
  rw [propHazardSurvival_def, ← Real.rpow_mul (survivalFun_nonneg μ x)]

/-- Remark 2.5(ii) (pointwise function form). -/
theorem integral_propRevHazardCdf_rpow (μ : Measure ℝ) (θ α : ℝ) :
    ∫ x in supportInterval μ, propRevHazardCdf μ θ x ^ α = cumInfoGen μ (θ * α) := by
  rw [cumInfoGen_eq_integral]
  refine setIntegral_congr_fun (measurableSet_supportInterval μ) fun x _ ↦ ?_
  rw [propRevHazardCdf_def, ← Real.rpow_mul (cdf_nonneg μ x)]

/-- Remark 2.6:
$G_X(\alpha, \beta) = \int_l^r F_{\hat{X}_\alpha}(x)\overline{F}_{X^*_\beta}(x)\,\mathrm{d}x$. -/
theorem cigf_eq_integral_propRevHazard_mul_propHazard (μ : Measure ℝ) (α β : ℝ) :
    cigf μ α β =
      ∫ x in supportInterval μ, propRevHazardCdf μ α x * propHazardSurvival μ β x := by
  rw [cigf_def]
  refine setIntegral_congr_fun (measurableSet_supportInterval μ) fun x _ ↦ ?_
  rw [propRevHazardCdf_def, propHazardSurvival_def]

end OddsAndProportional

/-! ### One-dimensional cumulative entropies and Caputo fractional derivative -/

section CumulativeEntropies

/-- Generalized cumulative residual entropy of order $n \in \mathbb{N}_0$,
$\mathcal{CRE}_n(X) = \frac{1}{n!}\int_l^r \overline{F}(x)[-\log\overline{F}(x)]^n\,\mathrm{d}x$
(Table 1(iii)). -/
noncomputable def genCumResEntropy (μ : Measure ℝ) (n : ℕ) : ℝ :=
  ((n.factorial : ℝ)⁻¹) *
    ∫ x in supportInterval μ, survivalFun μ x * (-Real.log (survivalFun μ x)) ^ n

/-- Definitional expansion of `genCumResEntropy`. -/
theorem genCumResEntropy_def (μ : Measure ℝ) (n : ℕ) :
    genCumResEntropy μ n = ((n.factorial : ℝ)⁻¹) *
      ∫ x in supportInterval μ, survivalFun μ x * (-Real.log (survivalFun μ x)) ^ n := by rfl

/-- Generalized cumulative entropy of order $n \in \mathbb{N}$,
$\mathcal{CE}_n(X) = \frac{1}{n!}\int_l^r F(x)[-\log F(x)]^n\,\mathrm{d}x$ (Table 1(iv)). -/
noncomputable def genCumEntropy (μ : Measure ℝ) (n : ℕ) : ℝ :=
  ((n.factorial : ℝ)⁻¹) *
    ∫ x in supportInterval μ, cdf μ x * (-Real.log (cdf μ x)) ^ n

/-- Definitional expansion of `genCumEntropy`. -/
theorem genCumEntropy_def (μ : Measure ℝ) (n : ℕ) :
    genCumEntropy μ n = ((n.factorial : ℝ)⁻¹) *
      ∫ x in supportInterval μ, cdf μ x * (-Real.log (cdf μ x)) ^ n := by rfl

/-- Generalized fractional cumulative residual entropy of order $\nu \ge 0$,
$\mathcal{CRE}_\nu(X) = \frac{1}{\Gamma(\nu+1)}\int_l^r
\overline{F}(x)[-\log\overline{F}(x)]^\nu\,\mathrm{d}x$ (Table 1(v)). -/
noncomputable def fracCumResEntropy (μ : Measure ℝ) (ν : ℝ) : ℝ :=
  (Real.Gamma (ν + 1))⁻¹ *
    ∫ x in supportInterval μ, survivalFun μ x * (-Real.log (survivalFun μ x)) ^ ν

/-- Definitional expansion of `fracCumResEntropy`. -/
theorem fracCumResEntropy_def (μ : Measure ℝ) (ν : ℝ) :
    fracCumResEntropy μ ν = (Real.Gamma (ν + 1))⁻¹ *
      ∫ x in supportInterval μ, survivalFun μ x * (-Real.log (survivalFun μ x)) ^ ν := by rfl

/-- Generalized fractional cumulative entropy of order $\nu > 0$,
$\mathcal{CE}_\nu(X) = \frac{1}{\Gamma(\nu+1)}\int_l^r F(x)[-\log F(x)]^\nu\,\mathrm{d}x$
(Table 1(vi)). -/
noncomputable def fracCumEntropy (μ : Measure ℝ) (ν : ℝ) : ℝ :=
  (Real.Gamma (ν + 1))⁻¹ *
    ∫ x in supportInterval μ, cdf μ x * (-Real.log (cdf μ x)) ^ ν

/-- Definitional expansion of `fracCumEntropy`. -/
theorem fracCumEntropy_def (μ : Measure ℝ) (ν : ℝ) :
    fracCumEntropy μ ν = (Real.Gamma (ν + 1))⁻¹ *
      ∫ x in supportInterval μ, cdf μ x * (-Real.log (cdf μ x)) ^ ν := by rfl

private lemma survivalFun_mul_log_eq_zero_of_notMem_supportInterval {μ : Measure ℝ} {x : ℝ}
    (hx : x ∉ supportInterval μ) :
    survivalFun μ x * Real.log (survivalFun μ x) = 0 := by
  rw [mem_supportInterval_iff, not_and] at hx
  by_cases hc : 0 < cdf μ x
  · have hs : survivalFun μ x = 0 := le_antisymm (not_lt.mp (hx hc)) (survivalFun_nonneg μ x)
    simp [hs]
  · have hc0 : cdf μ x = 0 := le_antisymm (not_lt.mp hc) (cdf_nonneg μ x)
    have hs1 : survivalFun μ x = 1 := by rw [survivalFun_def, hc0, sub_zero]
    simp [hs1]

private lemma cdf_mul_log_eq_zero_of_notMem_supportInterval {μ : Measure ℝ} {x : ℝ}
    (hx : x ∉ supportInterval μ) :
    cdf μ x * Real.log (cdf μ x) = 0 := by
  rw [mem_supportInterval_iff, not_and] at hx
  by_cases hc : 0 < cdf μ x
  · have hs : survivalFun μ x = 0 := le_antisymm (not_lt.mp (hx hc)) (survivalFun_nonneg μ x)
    rw [survivalFun_def, sub_eq_zero] at hs
    simp [← hs]
  · have hc0 : cdf μ x = 0 := le_antisymm (not_lt.mp hc) (cdf_nonneg μ x)
    simp [hc0]

private lemma setIntegral_supportInterval_eq_integral {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : ∀ x ∉ supportInterval μ, f x = 0) :
    ∫ x in supportInterval μ, f x = ∫ x, f x := by
  rw [← integral_indicator (measurableSet_supportInterval μ)]
  congr 1
  ext x
  by_cases hx : x ∈ supportInterval μ
  · exact Set.indicator_of_mem hx f
  · rw [Set.indicator_of_notMem hx, hf x hx]

/-- At $n = 1$, `genCumResEntropy` agrees with `InformationTheory.cumulativeResidualEntropy`. -/
@[simp]
theorem genCumResEntropy_one (μ : Measure ℝ) :
    genCumResEntropy μ 1 = InformationTheory.cumulativeResidualEntropy μ := by
  rw [genCumResEntropy_def, InformationTheory.cumulativeResidualEntropy_def]
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, pow_one, mul_neg, neg_mul]
  exact setIntegral_supportInterval_eq_integral fun _ hx ↦ by
    rw [survivalFun_mul_log_eq_zero_of_notMem_supportInterval hx, neg_zero]

/-- At $n = 1$, `genCumEntropy` agrees with `InformationTheory.cumulativeEntropy`. -/
@[simp]
theorem genCumEntropy_one (μ : Measure ℝ) :
    genCumEntropy μ 1 = InformationTheory.cumulativeEntropy μ := by
  rw [genCumEntropy_def, InformationTheory.cumulativeEntropy_def]
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, pow_one, mul_neg, neg_mul]
  exact setIntegral_supportInterval_eq_integral fun _ hx ↦ by
    rw [cdf_mul_log_eq_zero_of_notMem_supportInterval hx, neg_zero]

/-- At $\nu = 1$, `fracCumResEntropy` agrees with
`InformationTheory.cumulativeResidualEntropy`. -/
@[simp]
theorem fracCumResEntropy_one (μ : Measure ℝ) :
    fracCumResEntropy μ 1 = InformationTheory.cumulativeResidualEntropy μ := by
  rw [fracCumResEntropy_def, InformationTheory.cumulativeResidualEntropy_def]
  norm_num [Real.Gamma_two]
  exact setIntegral_supportInterval_eq_integral fun _ hx ↦ by
    rw [survivalFun_mul_log_eq_zero_of_notMem_supportInterval hx, neg_zero]

/-- At $\nu = 1$, `fracCumEntropy` agrees with `InformationTheory.cumulativeEntropy`. -/
@[simp]
theorem fracCumEntropy_one (μ : Measure ℝ) :
    fracCumEntropy μ 1 = InformationTheory.cumulativeEntropy μ := by
  rw [fracCumEntropy_def, InformationTheory.cumulativeEntropy_def]
  norm_num [Real.Gamma_two]
  exact setIntegral_supportInterval_eq_integral fun _ hx ↦ by
    rw [cdf_mul_log_eq_zero_of_notMem_supportInterval hx, neg_zero]

/-- Left-sided Caputo fractional derivative on the whole axis (anchored at $+\infty$):
$(\prescript{C}{}{D_-^\nu f})(x) = \frac{(-1)^n}{\Gamma(n - \nu)}
\int_x^{+\infty} \frac{f^{(n)}(t)}{(t - x)^{\nu + 1 - n}}\,\mathrm{d}t$,
where $n = \lfloor \nu \rfloor + 1$ for $\nu > 0$. -/
noncomputable def rightCaputoDeriv (ν : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  let n : ℕ := Nat.floor ν + 1
  ((-1 : ℝ) ^ n / Real.Gamma ((n : ℝ) - ν)) *
    ∫ t in Set.Ioi x, iteratedDeriv n f t / (t - x) ^ (ν + 1 - (n : ℝ))

/-- Definitional expansion of `rightCaputoDeriv`. -/
theorem rightCaputoDeriv_def (ν : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    rightCaputoDeriv ν f x =
      ((-1 : ℝ) ^ (Nat.floor ν + 1) / Real.Gamma (((Nat.floor ν + 1 : ℕ) : ℝ) - ν)) *
        ∫ t in Set.Ioi x, iteratedDeriv (Nat.floor ν + 1) f t /
          (t - x) ^ (ν + 1 - ((Nat.floor ν + 1 : ℕ) : ℝ)) := by rfl

/-- Golomb's information generating function $\mathcal{IG}(f; \nu) = \int_s [f(x)]^\nu\,\mathrm{d}x$
for a probability density $f$ on domain $s \subseteq \mathbb{R}$ (Eq. `\eqref{eq:defIGX}`). -/
noncomputable def golombInfoGen (f : ℝ → ℝ) (s : Set ℝ) (ν : ℝ) : ℝ :=
  ∫ x in s, f x ^ ν

/-- Definitional expansion of `golombInfoGen`. -/
theorem golombInfoGen_def (f : ℝ → ℝ) (s : Set ℝ) (ν : ℝ) :
    golombInfoGen f s ν = ∫ x in s, f x ^ ν := by rfl

/-- Equilibrium probability density $f_e(x) = \overline{F}(x) / \mathbb{E}[X]$ of a nonnegative
random variable with finite positive expectation (Eq. `\eqref{f_e(x) of X_e}`). -/
noncomputable def equilibriumPdf (μ : Measure ℝ) (x : ℝ) : ℝ :=
  survivalFun μ x / ∫ y, y ∂μ

/-- Definitional expansion of `equilibriumPdf`. -/
theorem equilibriumPdf_def (μ : Measure ℝ) (x : ℝ) :
    equilibriumPdf μ x = survivalFun μ x / ∫ y, y ∂μ := by rfl

end CumulativeEntropies

/-! ### Special-function helpers (generalized binomial and incomplete Beta) -/

section SpecialFunctions

/-- Recurrence $\binom{\alpha}{n + 1} = \binom{\alpha}{n} \frac{\alpha - n}{n + 1}$ for
Mathlib's `Ring.choose`. -/
theorem ringChoose_succ (α : ℝ) (n : ℕ) :
    Ring.choose α (n + 1) = Ring.choose α n * ((α - (n : ℝ)) / ((n : ℝ) + 1)) := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right, Polynomial.smeval_mul,
    Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, smul_eq_mul,
    pow_one, pow_zero, nsmul_eq_mul, mul_one]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  field_simp

/-- Generalized binomial series $(1 + x)^\alpha = \sum_{n=0}^\infty \binom{\alpha}{n} x^n$ for
$|x| < 1$ (Eq. `\eqref{useful for applications}`). -/
theorem hasSum_ringChoose_one_add (α : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ Ring.choose α n * x ^ n) ((1 + x) ^ α) := by
  have hx_ball : x ∈ Metric.eball (0 : ℝ) 1 := by
    simpa [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_one]
      using hx
  have hsum := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := α)).hasSum hx_ball
  simp only [zero_add] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  rw [binomialSeries_apply, List.prod_ofFn, Finset.prod_const, Finset.card_fin, smul_eq_mul]

/-- Generalized binomial series $(1 - x)^\alpha = \sum_{n=0}^\infty (-1)^n \binom{\alpha}{n} x^n$
for $|x| < 1$. -/
theorem hasSum_ringChoose_one_sub (α : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ (-1) ^ n * Ring.choose α n * x ^ n) ((1 - x) ^ α) := by
  have h := hasSum_ringChoose_one_add α (x := -x) (by simpa using hx)
  rw [← sub_eq_add_neg] at h
  refine h.congr_fun fun n ↦ ?_
  rw [neg_pow]
  ring

/-- Incomplete Beta function
$B(p; x, y) = \int_0^p t^{x-1} (1 - t)^{y-1}\,\mathrm{d}t$. -/
noncomputable def incompleteBeta (p x y : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..p, t ^ (x - 1) * (1 - t) ^ (y - 1)

/-- Definitional expansion of `incompleteBeta`. -/
theorem incompleteBeta_def (p x y : ℝ) :
    incompleteBeta p x y = ∫ t in (0 : ℝ)..p, t ^ (x - 1) * (1 - t) ^ (y - 1) := by rfl

/-- Bridge to TauCeti's regularized incomplete Beta function on `[0, 1]`. -/
theorem incompleteBeta_eq_mul_regularizedIncompleteBeta {p x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    incompleteBeta p x y =
      ProbabilityTheory.beta x y * TauCeti.regularizedIncompleteBeta x y p := by
  rw [incompleteBeta_def, TauCeti.regularizedIncompleteBeta_def_of_mem_Icc hx hy ⟨hp0, hp1⟩,
    mul_div_cancel₀ _ (ProbabilityTheory.beta_pos hx hy).ne']

/-- Bridge to PaperLib's `Real.incompleteBeta`
(`PaperLib.Geometry.Euclidean.BallIntersection`) for `0 < x`, `0 < y`, and `0 ≤ p ≤ 1`. -/
theorem incompleteBeta_eq_real_incompleteBeta {p x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    incompleteBeta p x y = Real.incompleteBeta x y p := by
  rw [incompleteBeta_eq_mul_regularizedIncompleteBeta hx hy hp0 hp1, Real.incompleteBeta_def]

/-- At $p = 1$ (for $x > 0, y > 0$), `incompleteBeta 1 x y` equals `ProbabilityTheory.beta x y`. -/
theorem incompleteBeta_one {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    incompleteBeta 1 x y = ProbabilityTheory.beta x y := by
  rw [incompleteBeta_def, TauCeti.integral_rpow_mul_one_sub_rpow hx hy]

end SpecialFunctions

end Papers.arxiv_2307_14290
