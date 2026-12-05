module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helder Rojas, Cirilo Alvarez, Nilton Rojas,
   "Statistical Hypothesis Testing for Information Value (IV)", arXiv:2309.13183,
   https://arxiv.org/abs/2309.13183. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import TauCeti.Probability.Distributions.Categorical.Basic

import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Information Value, Jeffreys Divergence, and Empirical Estimators

Foundational definitions, basic properties, and measure-theoretic bridges for Information Value
(IV), Weight of Evidence (WoE), Jeffreys divergence on positive categorical distributions,
Siddiqi's predictive-power threshold classification, empirical frequency estimators (independent
streams and joint binary-labeled i.i.d. samples), supremum deviation diagnostics, and the
parametric simulation model of Rojas, Alvarez, and Rojas (`arXiv:2309.13183`):

1. **Positive-weight categorical distributions**: `IsPositiveSimplex` on
   `Convexity.StdSimplex ℝ≥0 (Fin r)`, non-vanishing singleton masses, and `1 ≤ r`.
2. **Jeffreys divergence and Weight of Evidence**: `jeffreysScalarPhi`, `woe`, `jeffreysDivReal`,
   exact bridge to `InformationTheory.jeffreysDiv` of `TauCeti.Probability.categoricalMeasure`,
   symmetry, nonnegativity, identity of indiscernibles, and measurability.
3. **Siddiqi predictive-power thresholds**: `PredictivePower`, `classifyIV`, and interval
   characterizations.
4. **Empirical estimators and conditional/joint distributions**: `streamCount`, `streamFreq`,
   `streamSimplex`, `streamSimplexOrSingle`, `streamJeffreysDiv`; `jointPosCount`, `jointNegCount`,
   `jointBinPosCount`, `jointBinNegCount`, `jointEmpP`, `jointEmpQ`, `jointEmpPSimplex`,
   `jointEmpQSimplex`, `jointEmpPSimplexOrSingle`, `jointEmpQSimplexOrSingle`,
   `jointEmpJeffreysDiv`; `posMargin`, `negMargin`, `condPosSimplex`, `condNegSimplex`,
   `jointSimplex` with exact round-trip equivalence; and supremum deviations `supDev`, `supDevA`,
   `supDevB`, `supDevC`, `streamSupDev`, `streamSupDevC`.
5. **Parametric simulation model**: `binomTiltWeight`, `binomTiltSimplex`, normalization witness
   `binomTilt_std_sum_eq_one`, `imbalanceRate`, and `empiricalPower`.

## Main declarations

- `Papers.arxiv_2309_13183.IsPositiveSimplex`, `Papers.arxiv_2309_13183.stdSimplex_one_le`,
  `Papers.arxiv_2309_13183.IsPositiveSimplex.one_le_r`.
- `Papers.arxiv_2309_13183.jeffreysScalarPhi`, `Papers.arxiv_2309_13183.woe`,
  `Papers.arxiv_2309_13183.jeffreysDivReal`,
  `Papers.arxiv_2309_13183.jeffreysDivReal_eq_toReal_jeffreysDiv`,
  `Papers.arxiv_2309_13183.ofReal_jeffreysDivReal_eq_jeffreysDiv`,
  `Papers.arxiv_2309_13183.jeffreysDivReal_comm`,
  `Papers.arxiv_2309_13183.jeffreysDivReal_nonneg`,
  `Papers.arxiv_2309_13183.jeffreysDivReal_eq_zero_iff`.
- `Papers.arxiv_2309_13183.PredictivePower`, `Papers.arxiv_2309_13183.classifyIV`.
- `Papers.arxiv_2309_13183.streamCount`, `Papers.arxiv_2309_13183.streamFreq`,
  `Papers.arxiv_2309_13183.streamSimplex`, `Papers.arxiv_2309_13183.streamSimplexOrSingle`,
  `Papers.arxiv_2309_13183.streamJeffreysDiv`.
- `Papers.arxiv_2309_13183.jointPosCount`, `Papers.arxiv_2309_13183.jointNegCount`,
  `Papers.arxiv_2309_13183.jointBinPosCount`, `Papers.arxiv_2309_13183.jointBinNegCount`,
  `Papers.arxiv_2309_13183.jointEmpP`, `Papers.arxiv_2309_13183.jointEmpQ`,
  `Papers.arxiv_2309_13183.jointEmpPSimplex`, `Papers.arxiv_2309_13183.jointEmpQSimplex`,
  `Papers.arxiv_2309_13183.jointEmpPSimplexOrSingle`,
  `Papers.arxiv_2309_13183.jointEmpQSimplexOrSingle`,
  `Papers.arxiv_2309_13183.jointEmpJeffreysDiv`.
- `Papers.arxiv_2309_13183.posMargin`, `Papers.arxiv_2309_13183.negMargin`,
  `Papers.arxiv_2309_13183.condPosSimplex`, `Papers.arxiv_2309_13183.condNegSimplex`,
  `Papers.arxiv_2309_13183.jointSimplex`,
  `Papers.arxiv_2309_13183.jointSimplex_condPosSimplex_condNegSimplex`.
- `Papers.arxiv_2309_13183.supDev`, `Papers.arxiv_2309_13183.empBinDevP`,
  `Papers.arxiv_2309_13183.empBinDevQ`, `Papers.arxiv_2309_13183.supDevA`,
  `Papers.arxiv_2309_13183.supDevB`, `Papers.arxiv_2309_13183.supDevC`,
  `Papers.arxiv_2309_13183.streamSupDev`, `Papers.arxiv_2309_13183.streamSupDevC`.
- `Papers.arxiv_2309_13183.binomTiltWeight`, `Papers.arxiv_2309_13183.binomTiltSimplex`,
  `Papers.arxiv_2309_13183.binomTilt_std_sum_eq_one`,
  `Papers.arxiv_2309_13183.binomTiltStdSimplex`,
  `Papers.arxiv_2309_13183.isPositiveSimplex_binomTiltStdSimplex`,
  `Papers.arxiv_2309_13183.exists_positiveSimplex_jeffreysDivReal_pos`,
  `Papers.arxiv_2309_13183.imbalanceRate`, `Papers.arxiv_2309_13183.empiricalPower`.

## Source correspondence

Corresponds to `sample.tex`:
- Section 1 (`\label{intro}`, Table `\ref{Theshold_IV}`, Eq. `\eqref{IV}`): `woe`, `classifyIV`,
  `jeffreysDivReal`. (Note: Eq. `\eqref{IV}` prints `\hat p_j - \hat p_j`, whereas the prose
  immediately following it and Definitions 1 and 2 give `\hat p_j - \hat q_j`.)
- Section 2 (`\label{test}`, Eq. `\eqref{p_q}`, Eq. `\eqref{assumption}`, Definition 1, Remark 1,
  Eqs. `\eqref{empirical_p}`–`\eqref{empirical_q}`, Definition 2, Eqs. at lines 172–173):
  `IsPositiveSimplex`, `jeffreysDivReal`, `jointPosCount`, `jointNegCount`, `jointBinPosCount`,
  `jointBinNegCount`, `jointEmpP`, `jointEmpQ`, `jointEmpJeffreysDiv`, `condPosSimplex`,
  `condNegSimplex`, `jointSimplex`, `empBinDevP`, `empBinDevQ`, `supDevA`, `supDevB`, `supDevC`.
- Section 3 (`\label{simulation}`, Eqs. `\eqref{multinomial_model}`–`\eqref{probs_thetas}`,
  empirical power and imbalance rate): `binomTiltWeight`, `binomTiltSimplex`, `imbalanceRate`,
  `empiricalPower`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Convexity
open scoped ENNReal NNReal

namespace Papers.arxiv_2309_13183

/-! ### Positive-weight categorical distributions -/

section PositiveSimplex

/-- Strict positivity of every bin probability in a finite categorical distribution. -/
def IsPositiveSimplex {r : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin r)) : Prop :=
  ∀ j : Fin r, 0 < (p.weights j : ℝ)

/-- Definitional unfolding of `IsPositiveSimplex`. -/
theorem isPositiveSimplex_def {r : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    IsPositiveSimplex p = ∀ j : Fin r, 0 < (p.weights j : ℝ) := rfl

/-- Equivalence characterization of `IsPositiveSimplex`. -/
@[simp, grind =]
theorem isPositiveSimplex_iff {r : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    IsPositiveSimplex p ↔ ∀ j : Fin r, 0 < (p.weights j : ℝ) := Iff.rfl

/-- Every bin weight of a positive simplex is strictly positive as a real number. -/
theorem IsPositiveSimplex.pos {r : ℕ} {p : Convexity.StdSimplex ℝ≥0 (Fin r)}
    (hp : IsPositiveSimplex p) (j : Fin r) : 0 < (p.weights j : ℝ) := hp j

/-- Every bin weight of a positive simplex is strictly positive in `ℝ≥0`. -/
theorem IsPositiveSimplex.nnreal_pos {r : ℕ} {p : Convexity.StdSimplex ℝ≥0 (Fin r)}
    (hp : IsPositiveSimplex p) (j : Fin r) : 0 < p.weights j := NNReal.coe_pos.mp (hp j)

/-- Every bin weight of a positive simplex is nonzero as a real number. -/
theorem IsPositiveSimplex.ne_zero {r : ℕ} {p : Convexity.StdSimplex ℝ≥0 (Fin r)}
    (hp : IsPositiveSimplex p) (j : Fin r) : (p.weights j : ℝ) ≠ 0 := (hp j).ne'

/-- Every bin weight of a positive simplex is nonzero in `ℝ≥0`. -/
theorem IsPositiveSimplex.weights_ne_zero {r : ℕ} {p : Convexity.StdSimplex ℝ≥0 (Fin r)}
    (hp : IsPositiveSimplex p) (j : Fin r) : p.weights j ≠ 0 := (hp.nnreal_pos j).ne'

/-- Any standard simplex over `Fin r` forces positive dimension `1 ≤ r`. -/
theorem stdSimplex_one_le {r : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin r)) : 1 ≤ r :=
  Fin.pos_iff_nonempty.mpr p.nonempty

/-- Every positive simplex over `Fin r` has positive bin count `1 ≤ r` (true for every standard
simplex on `Fin r`). -/
theorem IsPositiveSimplex.one_le_r {r : ℕ} {p : Convexity.StdSimplex ℝ≥0 (Fin r)}
    (hp : IsPositiveSimplex p) : 1 ≤ r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact stdSimplex_one_le p
  · exact hr

/-- Under a positive simplex, every singleton bin has nonzero categorical measure. -/
theorem IsPositiveSimplex.categoricalMeasure_singleton_ne_zero {r : ℕ}
    {p : Convexity.StdSimplex ℝ≥0 (Fin r)} (hp : IsPositiveSimplex p) (j : Fin r) :
    TauCeti.Probability.categoricalMeasure p {j} ≠ 0 := by
  rw [TauCeti.Probability.categoricalMeasure_singleton]
  exact ENNReal.coe_ne_zero.mpr (hp.weights_ne_zero j)

end PositiveSimplex

/-! ### Jeffreys divergence and Weight of Evidence -/

section JeffreysDiv

/-- Scalar Jeffreys divergence generator `(x - y) * log (x / y)`. -/
noncomputable def jeffreysScalarPhi (x y : ℝ) : ℝ := (x - y) * Real.log (x / y)

/-- Definitional unfolding of `jeffreysScalarPhi`. -/
theorem jeffreysScalarPhi_def (x y : ℝ) :
    jeffreysScalarPhi x y = (x - y) * Real.log (x / y) := rfl

/-- The scalar Jeffreys generator vanishes on the diagonal. -/
@[simp]
theorem jeffreysScalarPhi_self (x : ℝ) : jeffreysScalarPhi x x = 0 := by
  simp [jeffreysScalarPhi_def]

/-- Symmetry of the scalar Jeffreys generator `jeffreysScalarPhi`. -/
theorem jeffreysScalarPhi_comm (x y : ℝ) : jeffreysScalarPhi x y = jeffreysScalarPhi y x := by
  rw [jeffreysScalarPhi_def, jeffreysScalarPhi_def, ← inv_div x y, Real.log_inv]; ring

/-- Nonnegativity of `jeffreysScalarPhi x y` for positive reals `x, y`. -/
theorem jeffreysScalarPhi_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 ≤ jeffreysScalarPhi x y := by
  rw [jeffreysScalarPhi_def]
  rcases le_total x y with hxy | hyx
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxy)
      (Real.log_nonpos (div_pos hx hy).le ((div_le_one hy).mpr hxy))
  · exact mul_nonneg (sub_nonneg.mpr hyx) (Real.log_nonneg ((one_le_div hy).mpr hyx))

/-- For positive reals `x, y`, `jeffreysScalarPhi x y = 0` iff `x = y`. -/
theorem jeffreysScalarPhi_eq_zero_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    jeffreysScalarPhi x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact jeffreysScalarPhi_self x⟩
  rw [jeffreysScalarPhi_def, mul_eq_zero] at h
  rcases h with hsub | hlog
  · exact sub_eq_zero.mp hsub
  · have hdiv : 0 < x / y := div_pos hx hy
    rcases Real.log_eq_zero.mp hlog with h0 | h1 | hm1
    · exact absurd h0 hdiv.ne'
    · exact (div_eq_one_iff_eq hy.ne').mp h1
    · linarith

/-- Weight of Evidence (WoE) of bin `j` comparing distribution `p` to `q`: `log (p_j / q_j)`. -/
noncomputable def woe {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) (j : Fin r) : ℝ :=
  Real.log ((p.weights j : ℝ) / (q.weights j : ℝ))

/-- Definitional unfolding of `woe`. -/
theorem woe_def {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) (j : Fin r) :
    woe p q j = Real.log ((p.weights j : ℝ) / (q.weights j : ℝ)) := rfl

/-- Weight of Evidence between identical distributions vanishes. -/
@[simp]
theorem woe_self {r : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin r)) (j : Fin r) : woe p p j = 0 := by
  rw [woe_def]
  by_cases h : (p.weights j : ℝ) = 0 <;> simp [h, div_self]

/-- Swapping arguments negates Weight of Evidence. -/
theorem woe_swap {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) (j : Fin r) :
    woe q p j = -woe p q j := by
  rw [woe_def, woe_def, ← inv_div (p.weights j : ℝ) (q.weights j : ℝ), Real.log_inv]

/-- Jeffreys divergence (Information Value) on `Fin r`: `∑ j, (p_j - q_j) * log (p_j / q_j)`. -/
noncomputable def jeffreysDivReal {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) : ℝ :=
  ∑ j : Fin r, ((p.weights j : ℝ) - (q.weights j : ℝ)) *
    Real.log ((p.weights j : ℝ) / (q.weights j : ℝ))

/-- Definitional unfolding of `jeffreysDivReal`. -/
theorem jeffreysDivReal_def {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    jeffreysDivReal p q = ∑ j : Fin r, ((p.weights j : ℝ) - (q.weights j : ℝ)) *
      Real.log ((p.weights j : ℝ) / (q.weights j : ℝ)) := rfl

/-- Representation of `jeffreysDivReal` as a sum of `jeffreysScalarPhi`. -/
theorem jeffreysDivReal_eq_sum_phi {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    jeffreysDivReal p q = ∑ j : Fin r, jeffreysScalarPhi (p.weights j : ℝ) (q.weights j : ℝ) :=
  rfl

/-- Representation of `jeffreysDivReal` as a weighted sum of `woe`. -/
theorem jeffreysDivReal_eq_sum_woe {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    jeffreysDivReal p q = ∑ j : Fin r, ((p.weights j : ℝ) - (q.weights j : ℝ)) * woe p q j :=
  rfl

/-- Exact equality between `jeffreysDivReal p q` and `(InformationTheory.jeffreysDiv
(categoricalMeasure p) (categoricalMeasure q)).toReal` for positive simplices. -/
theorem jeffreysDivReal_eq_toReal_jeffreysDiv {r : ℕ}
    {p q : Convexity.StdSimplex ℝ≥0 (Fin r)} (hp : IsPositiveSimplex p)
    (hq : IsPositiveSimplex q) :
    jeffreysDivReal p q =
      (InformationTheory.jeffreysDiv (TauCeti.Probability.categoricalMeasure p)
        (TauCeti.Probability.categoricalMeasure q)).toReal := by
  let μ := TauCeti.Probability.categoricalMeasure p
  let ν := TauCeti.Probability.categoricalMeasure q
  have hμν : μ ≪ ν :=
    TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hq.categoricalMeasure_singleton_ne_zero
  have hνμ : ν ≪ μ :=
    TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hp.categoricalMeasure_singleton_ne_zero
  rw [InformationTheory.toReal_jeffreysDiv_of_ac hμν hνμ Integrable.of_finite Integrable.of_finite,
    TauCeti.Probability.integral_categoricalMeasure, jeffreysDivReal_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hrn : (μ.rnDeriv ν j).toReal = (p.weights j : ℝ) / (q.weights j : ℝ) := by
    rw [Measure.rnDeriv_eq_measure_singleton_div (hq.categoricalMeasure_singleton_ne_zero j)
      (measure_ne_top ν _), ENNReal.toReal_div]
    dsimp only [μ, ν]
    simp only [TauCeti.Probability.categoricalMeasure_singleton, ENNReal.coe_toReal]
  have hq0 : (q.weights j : ℝ) ≠ 0 := hq.ne_zero j
  rw [hrn, smul_eq_mul]
  field_simp [hq0]

/-- Symmetry of `jeffreysDivReal`. -/
theorem jeffreysDivReal_comm {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    jeffreysDivReal p q = jeffreysDivReal q p := by
  rw [jeffreysDivReal_eq_sum_phi, jeffreysDivReal_eq_sum_phi]
  exact Finset.sum_congr rfl fun j _ ↦ jeffreysScalarPhi_comm _ _

/-- The real Jeffreys divergence of a distribution to itself is zero. -/
@[simp]
theorem jeffreysDivReal_self {r : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    jeffreysDivReal p p = 0 := by simp [jeffreysDivReal_eq_sum_phi]

/-- Nonnegativity of `jeffreysDivReal` for positive simplices. -/
theorem jeffreysDivReal_nonneg {r : ℕ} {p q : Convexity.StdSimplex ℝ≥0 (Fin r)}
    (hp : IsPositiveSimplex p) (hq : IsPositiveSimplex q) : 0 ≤ jeffreysDivReal p q := by
  rw [jeffreysDivReal_eq_sum_phi]
  exact Finset.sum_nonneg fun j _ ↦ jeffreysScalarPhi_nonneg (hp j) (hq j)

/-- Exact equality between `ENNReal.ofReal (jeffreysDivReal p q)` and
`InformationTheory.jeffreysDiv (categoricalMeasure p) (categoricalMeasure q)` for positive
simplices. -/
theorem ofReal_jeffreysDivReal_eq_jeffreysDiv {r : ℕ}
    {p q : Convexity.StdSimplex ℝ≥0 (Fin r)} (hp : IsPositiveSimplex p)
    (hq : IsPositiveSimplex q) :
    ENNReal.ofReal (jeffreysDivReal p q) =
      InformationTheory.jeffreysDiv (TauCeti.Probability.categoricalMeasure p)
        (TauCeti.Probability.categoricalMeasure q) := by
  let μ := TauCeti.Probability.categoricalMeasure p
  let ν := TauCeti.Probability.categoricalMeasure q
  have hμν : μ ≪ ν :=
    TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hq.categoricalMeasure_singleton_ne_zero
  have hνμ : ν ≪ μ :=
    TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hp.categoricalMeasure_singleton_ne_zero
  have hne : InformationTheory.jeffreysDiv μ ν ≠ ⊤ :=
    InformationTheory.jeffreysDiv_ne_top hμν hνμ Integrable.of_finite Integrable.of_finite
  rw [jeffreysDivReal_eq_toReal_jeffreysDiv hp hq, ENNReal.ofReal_toReal hne]

/-- For positive simplices `p, q`, `jeffreysDivReal p q = 0` iff `p = q`. -/
theorem jeffreysDivReal_eq_zero_iff {r : ℕ} {p q : Convexity.StdSimplex ℝ≥0 (Fin r)}
    (hp : IsPositiveSimplex p) (hq : IsPositiveSimplex q) :
    jeffreysDivReal p q = 0 ↔ p = q := by
  rw [jeffreysDivReal_eq_sum_phi,
    Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ jeffreysScalarPhi_nonneg (hp j) (hq j)]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  ext1; ext j
  exact (jeffreysScalarPhi_eq_zero_iff (hp j) (hq j)).mp (h j (Finset.mem_univ j))

/-- Measurability of `jeffreysDivReal` along measurable families of simplices. -/
@[fun_prop]
theorem measurable_jeffreysDivReal {r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {p q : Ω → Convexity.StdSimplex ℝ≥0 (Fin r)} (hp : Measurable p) (hq : Measurable q) :
    Measurable (fun ω ↦ jeffreysDivReal (p ω) (q ω)) := by
  simp only [jeffreysDivReal_def]
  refine Finset.measurable_sum _ fun j _ ↦ ?_
  have hpj : Measurable (fun ω ↦ ((p ω).weights j : ℝ)) := measurable_coe_nnreal_real.comp
    ((measurable_pi_apply j).comp (StdSimplex.measurable_toFun_comp_weights.comp hp))
  have hqj : Measurable (fun ω ↦ ((q ω).weights j : ℝ)) := measurable_coe_nnreal_real.comp
    ((measurable_pi_apply j).comp (StdSimplex.measurable_toFun_comp_weights.comp hq))
  exact (hpj.sub hqj).mul (Real.measurable_log.comp (hpj.div hqj))

end JeffreysDiv

/-! ### Siddiqi IV predictive power thresholds -/

section PredictivePowerThresholds

/-- Categories of predictive power assigned by Siddiqi's conventional IV threshold rule. -/
inductive PredictivePower
  | notUseful
  | weak
  | medium
  | strong
  | suspicious
  deriving DecidableEq, Repr

/-- Conventional predictive power classification from an Information Value `iv : ℝ`:
`< 0.02` is `notUseful`, `[0.02, 0.1)` is `weak`, `[0.1, 0.3)` is `medium`, `[0.3, 0.5]` is
`strong`, and `> 0.5` is `suspicious`. -/
noncomputable def classifyIV (iv : ℝ) : PredictivePower :=
  if iv < 0.02 then .notUseful
  else if iv < 0.1 then .weak
  else if iv < 0.3 then .medium
  else if iv ≤ 0.5 then .strong
  else .suspicious

/-- Definitional unfolding of `classifyIV`. -/
theorem classifyIV_def (iv : ℝ) :
    classifyIV iv =
      if iv < 0.02 then .notUseful
      else if iv < 0.1 then .weak
      else if iv < 0.3 then .medium
      else if iv ≤ 0.5 then .strong
      else .suspicious := rfl

/-- Characterization of the `notUseful` IV regime (`iv < 0.02`). -/
@[simp]
theorem classifyIV_eq_notUseful_iff (iv : ℝ) : classifyIV iv = .notUseful ↔ iv < 0.02 := by
  rw [classifyIV_def]
  split_ifs with h1 <;>
    first | exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩ | exact ⟨(fun h ↦ by cases h), fun h ↦ absurd h h1⟩

/-- Characterization of the `weak` IV regime (`0.02 ≤ iv < 0.1`). -/
@[simp]
theorem classifyIV_eq_weak_iff (iv : ℝ) : classifyIV iv = .weak ↔ 0.02 ≤ iv ∧ iv < 0.1 := by
  rw [classifyIV_def]
  split_ifs with h1 h2 <;>
    first
    | exact ⟨fun _ ↦ ⟨le_of_not_gt h1, h2⟩, fun _ ↦ rfl⟩
    | exact ⟨(fun h ↦ by cases h), fun ⟨h, _⟩ ↦ by linarith⟩

/-- Characterization of the `medium` IV regime (`0.1 ≤ iv < 0.3`). -/
@[simp]
theorem classifyIV_eq_medium_iff (iv : ℝ) : classifyIV iv = .medium ↔ 0.1 ≤ iv ∧ iv < 0.3 := by
  rw [classifyIV_def]
  split_ifs with h1 h2 h3 <;>
    first
    | exact ⟨fun _ ↦ ⟨le_of_not_gt h2, h3⟩, fun _ ↦ rfl⟩
    | exact ⟨(fun h ↦ by cases h), fun ⟨h, _⟩ ↦ by linarith⟩

/-- Characterization of the `strong` IV regime (`0.3 ≤ iv ≤ 0.5`). -/
@[simp]
theorem classifyIV_eq_strong_iff (iv : ℝ) : classifyIV iv = .strong ↔ 0.3 ≤ iv ∧ iv ≤ 0.5 := by
  rw [classifyIV_def]
  split_ifs with h1 h2 h3 h4 <;>
    first
    | exact ⟨fun _ ↦ ⟨le_of_not_gt h3, h4⟩, fun _ ↦ rfl⟩
    | exact ⟨(fun h ↦ by cases h), fun ⟨h, _⟩ ↦ by linarith⟩

/-- Characterization of the `suspicious` IV regime (`0.5 < iv`). -/
@[simp]
theorem classifyIV_eq_suspicious_iff (iv : ℝ) : classifyIV iv = .suspicious ↔ 0.5 < iv := by
  rw [classifyIV_def]
  split_ifs with h1 h2 h3 h4 <;>
    first
    | exact ⟨fun _ ↦ lt_of_not_ge h4, fun _ ↦ rfl⟩
    | exact ⟨(fun h ↦ by cases h), fun h ↦ by linarith⟩

/-- Variables classified as medium or above are precisely those satisfying `0.1 ≤ iv`. -/
theorem classifyIV_medium_or_above_iff (iv : ℝ) :
    (classifyIV iv = .medium ∨ classifyIV iv = .strong ∨ classifyIV iv = .suspicious) ↔
      0.1 ≤ iv := by
  rw [classifyIV_eq_medium_iff, classifyIV_eq_strong_iff, classifyIV_eq_suspicious_iff]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro (⟨h, _⟩ | ⟨h, _⟩ | h) <;> linarith
  · by_cases h3 : iv < 0.3
    · exact Or.inl ⟨h, h3⟩
    · by_cases h5 : iv ≤ 0.5
      · exact Or.inr (Or.inl ⟨le_of_not_gt h3, h5⟩)
      · exact Or.inr (Or.inr (lt_of_not_ge h5))

end PredictivePowerThresholds

/-! ### Empirical estimators: independent streams and joint i.i.d. samples -/

section EmpiricalEstimators

/-- Number of observations in `Finset.range n` falling into bin `j` for `x : ℕ → Fin r`. -/
def streamCount {r : ℕ} (n : ℕ) (x : ℕ → Fin r) (j : Fin r) : ℕ :=
  ((Finset.range n).filter (fun i ↦ x i = j)).card

/-- Definitional unfolding of `streamCount`. -/
theorem streamCount_def {r : ℕ} (n : ℕ) (x : ℕ → Fin r) (j : Fin r) :
    streamCount n x j = ((Finset.range n).filter (fun i ↦ x i = j)).card := rfl

/-- Bin counts in a stream of length `n` sum to `n`. -/
theorem sum_streamCount {r : ℕ} (n : ℕ) (x : ℕ → Fin r) :
    ∑ j : Fin r, streamCount n x j = n := by
  simpa [streamCount_def, Finset.card_range] using
    (Finset.card_eq_sum_card_fiberwise (f := x) (s := Finset.range n) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)).symm

/-- Each bin count in a stream of length `n` is at most `n`. -/
theorem streamCount_le {r : ℕ} (n : ℕ) (x : ℕ → Fin r) (j : Fin r) : streamCount n x j ≤ n := by
  rw [streamCount_def]
  exact (Finset.card_filter_le _ _).trans (Finset.card_range n).le

/-- Indicator-sum formula for `streamCount`. -/
theorem streamCount_eq_sum_ite {r : ℕ} (n : ℕ) (x : ℕ → Fin r) (j : Fin r) :
    streamCount n x j = ∑ i ∈ Finset.range n, if x i = j then 1 else 0 := by
  rw [streamCount_def, Finset.card_filter]

/-- Measurability of `streamCount n · j` on `ℕ → Fin r`. -/
@[fun_prop]
theorem measurable_streamCount {r : ℕ} (n : ℕ) (j : Fin r) :
    Measurable (fun x : ℕ → Fin r ↦ streamCount n x j) := by
  simp_rw [streamCount_eq_sum_ite]
  exact Finset.measurable_sum _ fun i _ ↦ Measurable.ite
    ((measurableSet_singleton j).preimage (measurable_pi_apply i)) measurable_const measurable_const

/-- Empirical relative frequency of bin `j` in the first `n` observations of `x : ℕ → Fin r`. -/
noncomputable def streamFreq {r : ℕ} (n : ℕ) (x : ℕ → Fin r) (j : Fin r) : ℝ :=
  (streamCount n x j : ℝ) / (n : ℝ)

/-- Definitional unfolding of `streamFreq`. -/
theorem streamFreq_def {r : ℕ} (n : ℕ) (x : ℕ → Fin r) (j : Fin r) :
    streamFreq n x j = (streamCount n x j : ℝ) / (n : ℝ) := rfl

/-- Empirical stream frequencies are nonnegative. -/
theorem streamFreq_nonneg {r : ℕ} (n : ℕ) (x : ℕ → Fin r) (j : Fin r) :
    0 ≤ streamFreq n x j := by rw [streamFreq_def]; positivity

/-- Empirical stream frequencies are at most `1`. -/
theorem streamFreq_le_one {r : ℕ} (n : ℕ) (x : ℕ → Fin r) (j : Fin r) :
    streamFreq n x j ≤ 1 := by
  rw [streamFreq_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (div_le_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_le.mpr (streamCount_le n x j))

/-- Empirical stream frequencies sum to `1` whenever `n ≠ 0`. -/
theorem sum_streamFreq_eq_one {r : ℕ} {n : ℕ} (hn : n ≠ 0) (x : ℕ → Fin r) :
    ∑ j : Fin r, streamFreq n x j = 1 := by
  simp only [streamFreq_def, ← Finset.sum_div]
  have hsum : (∑ j : Fin r, (streamCount n x j : ℝ)) = (n : ℝ) := by
    exact_mod_cast sum_streamCount n x
  rw [hsum, div_self (Nat.cast_ne_zero.mpr hn)]

/-- Measurability of `streamFreq n · j` on `ℕ → Fin r`. -/
@[fun_prop]
theorem measurable_streamFreq {r : ℕ} (n : ℕ) (j : Fin r) :
    Measurable (fun x : ℕ → Fin r ↦ streamFreq n x j) :=
  (measurable_from_top.comp (measurable_streamCount n j)).div_const (n : ℝ)

/-- Empirical probability distribution on `Fin r` from `n > 0` stream observations. -/
noncomputable def streamSimplex {r : ℕ} (n : ℕ) (hn : 0 < n) (x : ℕ → Fin r) :
    Convexity.StdSimplex ℝ≥0 (Fin r) where
  weights := Finsupp.equivFunOnFinite.symm fun j ↦ (streamCount n x j : ℝ≥0) / (n : ℝ≥0)
  nonneg := fun _ ↦ bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, ← Finset.sum_div]
    have hsum : (∑ j : Fin r, (streamCount n x j : ℝ≥0)) = (n : ℝ≥0) := by
      exact_mod_cast sum_streamCount n x
    rw [hsum, div_self (Nat.cast_ne_zero.mpr hn.ne')]

/-- Coordinates of `streamSimplex` as `ℝ≥0`. -/
@[simp]
theorem weights_streamSimplex {r : ℕ} (n : ℕ) (hn : 0 < n) (x : ℕ → Fin r) (j : Fin r) :
    (streamSimplex n hn x).weights j = (streamCount n x j : ℝ≥0) / (n : ℝ≥0) := by
  simp [streamSimplex]

/-- Real coordinates of `streamSimplex` equal `streamFreq`. -/
theorem coe_weights_streamSimplex {r : ℕ} (n : ℕ) (hn : 0 < n) (x : ℕ → Fin r) (j : Fin r) :
    ((streamSimplex n hn x).weights j : ℝ) = streamFreq n x j := by
  simp [streamSimplex, streamFreq_def]

/-- Measurability of `streamSimplex n hn` on `ℕ → Fin r`. -/
@[fun_prop]
theorem measurable_streamSimplex {r : ℕ} (n : ℕ) (hn : 0 < n) :
    Measurable (fun x : ℕ → Fin r ↦ streamSimplex n hn x) := by
  rw [StdSimplex.measurable_iff_toFun_comp_weights]
  refine measurable_pi_iff.mpr fun j ↦ ?_
  simp only [weights_streamSimplex]
  exact (measurable_from_top.comp (measurable_streamCount n j)).div_const (n : ℝ≥0)

/-- Totalized empirical simplex on `Fin r` falling back to `StdSimplex.single 0` when `n = 0`. -/
noncomputable def streamSimplexOrSingle {r : ℕ} [NeZero r] (n : ℕ) (x : ℕ → Fin r) :
    Convexity.StdSimplex ℝ≥0 (Fin r) :=
  if hn : 0 < n then streamSimplex n hn x else Convexity.StdSimplex.single 0

/-- For `n > 0`, `streamSimplexOrSingle` equals `streamSimplex`. -/
theorem streamSimplexOrSingle_eq_of_pos {r : ℕ} [NeZero r] {n : ℕ} (hn : 0 < n)
    (x : ℕ → Fin r) : streamSimplexOrSingle n x = streamSimplex n hn x := by
  simp [streamSimplexOrSingle, hn]

/-- At `n = 0`, `streamSimplexOrSingle 0 x` equals `Convexity.StdSimplex.single 0`. -/
theorem streamSimplexOrSingle_zero {r : ℕ} [NeZero r] (x : ℕ → Fin r) :
    streamSimplexOrSingle 0 x = Convexity.StdSimplex.single 0 := by
  simp [streamSimplexOrSingle]

/-- Real coordinates of `streamSimplexOrSingle` equal `streamFreq` when `n > 0`. -/
theorem coe_weights_streamSimplexOrSingle_of_pos {r : ℕ} [NeZero r] {n : ℕ} (hn : 0 < n)
    (x : ℕ → Fin r) (j : Fin r) :
    ((streamSimplexOrSingle n x).weights j : ℝ) = streamFreq n x j := by
  rw [streamSimplexOrSingle_eq_of_pos hn, coe_weights_streamSimplex]

/-- Measurability of `streamSimplexOrSingle n` on `ℕ → Fin r`. -/
@[fun_prop]
theorem measurable_streamSimplexOrSingle {r : ℕ} [NeZero r] (n : ℕ) :
    Measurable (fun x : ℕ → Fin r ↦ streamSimplexOrSingle n x) := by
  by_cases hn : 0 < n
  · simpa [streamSimplexOrSingle, hn] using measurable_streamSimplex n hn
  · simp [streamSimplexOrSingle, hn]

/-- Empirical Jeffreys divergence comparing two independent streams `x, y : ℕ → Fin r`. -/
noncomputable def streamJeffreysDiv {r : ℕ} (n m : ℕ) (x y : ℕ → Fin r) : ℝ :=
  ∑ j : Fin r, jeffreysScalarPhi (streamFreq n x j) (streamFreq m y j)

/-- Definitional unfolding of `streamJeffreysDiv`. -/
theorem streamJeffreysDiv_def {r : ℕ} (n m : ℕ) (x y : ℕ → Fin r) :
    streamJeffreysDiv n m x y =
      ∑ j : Fin r, (streamFreq n x j - streamFreq m y j) *
        Real.log (streamFreq n x j / streamFreq m y j) := rfl

/-- Agreement between `streamJeffreysDiv` and `jeffreysDivReal` when `0 < n` and `0 < m`. -/
theorem streamJeffreysDiv_eq_jeffreysDivReal {r : ℕ} {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (x y : ℕ → Fin r) :
    streamJeffreysDiv n m x y =
      jeffreysDivReal (streamSimplex n hn x) (streamSimplex m hm y) := by
  simp only [streamJeffreysDiv_def, jeffreysDivReal_def, coe_weights_streamSimplex]

/-- Measurability of `streamJeffreysDiv n m` on pairs of sequences. -/
@[fun_prop]
theorem measurable_streamJeffreysDiv {r : ℕ} (n m : ℕ) :
    Measurable (fun p : (ℕ → Fin r) × (ℕ → Fin r) ↦ streamJeffreysDiv n m p.1 p.2) := by
  simp only [streamJeffreysDiv_def]
  refine Finset.measurable_sum _ fun j _ ↦ ?_
  have hx : Measurable (fun p : (ℕ → Fin r) × (ℕ → Fin r) ↦ streamFreq n p.1 j) :=
    (measurable_streamFreq n j).comp measurable_fst
  have hy : Measurable (fun p : (ℕ → Fin r) × (ℕ → Fin r) ↦ streamFreq m p.2 j) :=
    (measurable_streamFreq m j).comp measurable_snd
  exact (hx.sub hy).mul (Real.measurable_log.comp (hx.div hy))

/-- Number of positive-target observations (`Y = true`) among the first `N` samples of `z`. -/
def jointPosCount {r : ℕ} (N : ℕ) (z : ℕ → Fin r × Bool) : ℕ :=
  ((Finset.range N).filter (fun i ↦ (z i).2 = true)).card

/-- Number of negative-target observations (`Y = false`) among the first `N` samples of `z`. -/
def jointNegCount {r : ℕ} (N : ℕ) (z : ℕ → Fin r × Bool) : ℕ :=
  ((Finset.range N).filter (fun i ↦ (z i).2 = false)).card

/-- Definitional unfolding of `jointPosCount`. -/
theorem jointPosCount_def {r : ℕ} (N : ℕ) (z : ℕ → Fin r × Bool) :
    jointPosCount N z = ((Finset.range N).filter (fun i ↦ (z i).2 = true)).card := rfl

/-- Definitional unfolding of `jointNegCount`. -/
theorem jointNegCount_def {r : ℕ} (N : ℕ) (z : ℕ → Fin r × Bool) :
    jointNegCount N z = ((Finset.range N).filter (fun i ↦ (z i).2 = false)).card := rfl

/-- Indicator-sum formula for `jointPosCount`. -/
theorem jointPosCount_eq_sum_ite {r : ℕ} (N : ℕ) (z : ℕ → Fin r × Bool) :
    jointPosCount N z = ∑ i ∈ Finset.range N, if (z i).2 = true then 1 else 0 := by
  rw [jointPosCount_def, Finset.card_filter]

/-- Indicator-sum formula for `jointNegCount`. -/
theorem jointNegCount_eq_sum_ite {r : ℕ} (N : ℕ) (z : ℕ → Fin r × Bool) :
    jointNegCount N z = ∑ i ∈ Finset.range N, if (z i).2 = false then 1 else 0 := by
  rw [jointNegCount_def, Finset.card_filter]

/-- Positive and negative target counts partition the total sample size `N`. -/
theorem jointPosCount_add_jointNegCount {r : ℕ} (N : ℕ) (z : ℕ → Fin r × Bool) :
    jointPosCount N z + jointNegCount N z = N := by
  rw [jointPosCount_eq_sum_ite, jointNegCount_eq_sum_ite, ← Finset.sum_add_distrib]
  have h1 : ∀ i ∈ Finset.range N,
      (if (z i).2 = true then 1 else 0) + (if (z i).2 = false then 1 else 0) = 1 := by
    intro i _; cases (z i).2 <;> simp
  rw [Finset.sum_congr rfl h1]; simp

/-- Number of observations in bin `j` with `Y = true` among the first `N` samples of `z`. -/
def jointBinPosCount {r : ℕ} (N : ℕ) (z : ℕ → Fin r × Bool) (j : Fin r) : ℕ :=
  ((Finset.range N).filter (fun i ↦ z i = (j, true))).card

/-- Number of observations in bin `j` with `Y = false` among the first `N` samples of `z`. -/
def jointBinNegCount {r : ℕ} (N : ℕ) (z : ℕ → Fin r × Bool) (j : Fin r) : ℕ :=
  ((Finset.range N).filter (fun i ↦ z i = (j, false))).card

/-- Definitional unfolding of `jointBinPosCount`. -/
theorem jointBinPosCount_def {r : ℕ} (N : ℕ) (z : ℕ → Fin r × Bool) (j : Fin r) :
    jointBinPosCount N z j = ((Finset.range N).filter (fun i ↦ z i = (j, true))).card := rfl

/-- Definitional unfolding of `jointBinNegCount`. -/
theorem jointBinNegCount_def {r : ℕ} (N : ℕ) (z : ℕ → Fin r × Bool) (j : Fin r) :
    jointBinNegCount N z j = ((Finset.range N).filter (fun i ↦ z i = (j, false))).card := rfl

/-- Indicator-sum formula for `jointBinPosCount`. -/
theorem jointBinPosCount_eq_sum_ite {r : ℕ} (N : ℕ) (z : ℕ → Fin r × Bool) (j : Fin r) :
    jointBinPosCount N z j = ∑ i ∈ Finset.range N, if z i = (j, true) then 1 else 0 := by
  rw [jointBinPosCount_def, Finset.card_filter]

/-- Indicator-sum formula for `jointBinNegCount`. -/
theorem jointBinNegCount_eq_sum_ite {r : ℕ} (N : ℕ) (z : ℕ → Fin r × Bool) (j : Fin r) :
    jointBinNegCount N z j = ∑ i ∈ Finset.range N, if z i = (j, false) then 1 else 0 := by
  rw [jointBinNegCount_def, Finset.card_filter]

/-- Bin counts for `Y = true` sum to `jointPosCount`. -/
theorem sum_jointBinPosCount {r : ℕ} (N : ℕ) (z : ℕ → Fin r × Bool) :
    ∑ j : Fin r, jointBinPosCount N z j = jointPosCount N z := by
  simp_rw [jointBinPosCount_eq_sum_ite, jointPosCount_eq_sum_ite]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases z i with ⟨j, b⟩; cases b <;> simp [Prod.ext_iff]

/-- Bin counts for `Y = false` sum to `jointNegCount`. -/
theorem sum_jointBinNegCount {r : ℕ} (N : ℕ) (z : ℕ → Fin r × Bool) :
    ∑ j : Fin r, jointBinNegCount N z j = jointNegCount N z := by
  simp_rw [jointBinNegCount_eq_sum_ite, jointNegCount_eq_sum_ite]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases z i with ⟨j, b⟩; cases b <;> simp [Prod.ext_iff]

/-- Each positive bin count is bounded by `jointPosCount`. -/
theorem jointBinPosCount_le {r : ℕ} (N : ℕ) (z : ℕ → Fin r × Bool) (j : Fin r) :
    jointBinPosCount N z j ≤ jointPosCount N z := by
  rw [← sum_jointBinPosCount N z]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)

/-- Each negative bin count is bounded by `jointNegCount`. -/
theorem jointBinNegCount_le {r : ℕ} (N : ℕ) (z : ℕ → Fin r × Bool) (j : Fin r) :
    jointBinNegCount N z j ≤ jointNegCount N z := by
  rw [← sum_jointBinNegCount N z]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)

/-- Measurability of `jointPosCount` on `ℕ → Fin r × Bool`. -/
@[fun_prop]
theorem measurable_jointPosCount {r : ℕ} (N : ℕ) :
    Measurable (fun z : ℕ → Fin r × Bool ↦ jointPosCount N z) := by
  simp_rw [jointPosCount_eq_sum_ite]
  exact Finset.measurable_sum _ fun i _ ↦ Measurable.ite
    ((measurableSet_singleton true).preimage (measurable_snd.comp (measurable_pi_apply i)))
    measurable_const measurable_const

/-- Measurability of `jointNegCount` on `ℕ → Fin r × Bool`. -/
@[fun_prop]
theorem measurable_jointNegCount {r : ℕ} (N : ℕ) :
    Measurable (fun z : ℕ → Fin r × Bool ↦ jointNegCount N z) := by
  simp_rw [jointNegCount_eq_sum_ite]
  exact Finset.measurable_sum _ fun i _ ↦ Measurable.ite
    ((measurableSet_singleton false).preimage (measurable_snd.comp (measurable_pi_apply i)))
    measurable_const measurable_const

/-- Measurability of `jointBinPosCount` on `ℕ → Fin r × Bool`. -/
@[fun_prop]
theorem measurable_jointBinPosCount {r : ℕ} (N : ℕ) (j : Fin r) :
    Measurable (fun z : ℕ → Fin r × Bool ↦ jointBinPosCount N z j) := by
  simp_rw [jointBinPosCount_eq_sum_ite]
  exact Finset.measurable_sum _ fun i _ ↦ Measurable.ite
    ((measurableSet_singleton (j, true)).preimage (measurable_pi_apply i))
    measurable_const measurable_const

/-- Measurability of `jointBinNegCount` on `ℕ → Fin r × Bool`. -/
@[fun_prop]
theorem measurable_jointBinNegCount {r : ℕ} (N : ℕ) (j : Fin r) :
    Measurable (fun z : ℕ → Fin r × Bool ↦ jointBinNegCount N z j) := by
  simp_rw [jointBinNegCount_eq_sum_ite]
  exact Finset.measurable_sum _ fun i _ ↦ Measurable.ite
    ((measurableSet_singleton (j, false)).preimage (measurable_pi_apply i))
    measurable_const measurable_const

/-- Empirical conditional probability `\hat p_n^{a_j}` of bin `j` given `Y = true`. -/
noncomputable def jointEmpP {r : ℕ} (N : ℕ) (z : ℕ → Fin r × Bool) (j : Fin r) : ℝ :=
  (jointBinPosCount N z j : ℝ) / (jointPosCount N z : ℝ)

/-- Empirical conditional probability `\hat q_m^{a_j}` of bin `j` given `Y = false`. -/
noncomputable def jointEmpQ {r : ℕ} (N : ℕ) (z : ℕ → Fin r × Bool) (j : Fin r) : ℝ :=
  (jointBinNegCount N z j : ℝ) / (jointNegCount N z : ℝ)

/-- Definitional unfolding of `jointEmpP`. -/
theorem jointEmpP_def {r : ℕ} (N : ℕ) (z : ℕ → Fin r × Bool) (j : Fin r) :
    jointEmpP N z j = (jointBinPosCount N z j : ℝ) / (jointPosCount N z : ℝ) := rfl

/-- Definitional unfolding of `jointEmpQ`. -/
theorem jointEmpQ_def {r : ℕ} (N : ℕ) (z : ℕ → Fin r × Bool) (j : Fin r) :
    jointEmpQ N z j = (jointBinNegCount N z j : ℝ) / (jointNegCount N z : ℝ) := rfl

/-- Empirical positive-class probabilities are nonnegative. -/
theorem jointEmpP_nonneg {r : ℕ} (N : ℕ) (z : ℕ → Fin r × Bool) (j : Fin r) :
    0 ≤ jointEmpP N z j := by rw [jointEmpP_def]; positivity

/-- Empirical negative-class probabilities are nonnegative. -/
theorem jointEmpQ_nonneg {r : ℕ} (N : ℕ) (z : ℕ → Fin r × Bool) (j : Fin r) :
    0 ≤ jointEmpQ N z j := by rw [jointEmpQ_def]; positivity

/-- Empirical positive-class probabilities are at most `1`. -/
theorem jointEmpP_le_one {r : ℕ} (N : ℕ) (z : ℕ → Fin r × Bool) (j : Fin r) :
    jointEmpP N z j ≤ 1 := by
  rw [jointEmpP_def]
  rcases Nat.eq_zero_or_pos (jointPosCount N z) with h0 | hpos
  · simp [h0]
  · exact (div_le_one (Nat.cast_pos.mpr hpos)).mpr (Nat.cast_le.mpr (jointBinPosCount_le N z j))

/-- Empirical negative-class probabilities are at most `1`. -/
theorem jointEmpQ_le_one {r : ℕ} (N : ℕ) (z : ℕ → Fin r × Bool) (j : Fin r) :
    jointEmpQ N z j ≤ 1 := by
  rw [jointEmpQ_def]
  rcases Nat.eq_zero_or_pos (jointNegCount N z) with h0 | hpos
  · simp [h0]
  · exact (div_le_one (Nat.cast_pos.mpr hpos)).mpr (Nat.cast_le.mpr (jointBinNegCount_le N z j))

/-- Empirical positive-class probabilities sum to `1` whenever `0 < jointPosCount N z`. -/
theorem sum_jointEmpP_eq_one {r : ℕ} (N : ℕ) {z : ℕ → Fin r × Bool}
    (hz : 0 < jointPosCount N z) : ∑ j : Fin r, jointEmpP N z j = 1 := by
  simp only [jointEmpP_def, ← Finset.sum_div]
  have hsum : (∑ j : Fin r, (jointBinPosCount N z j : ℝ)) = (jointPosCount N z : ℝ) := by
    exact_mod_cast sum_jointBinPosCount N z
  rw [hsum, div_self (Nat.cast_ne_zero.mpr hz.ne')]

/-- Empirical negative-class probabilities sum to `1` whenever `0 < jointNegCount N z`. -/
theorem sum_jointEmpQ_eq_one {r : ℕ} (N : ℕ) {z : ℕ → Fin r × Bool}
    (hz : 0 < jointNegCount N z) : ∑ j : Fin r, jointEmpQ N z j = 1 := by
  simp only [jointEmpQ_def, ← Finset.sum_div]
  have hsum : (∑ j : Fin r, (jointBinNegCount N z j : ℝ)) = (jointNegCount N z : ℝ) := by
    exact_mod_cast sum_jointBinNegCount N z
  rw [hsum, div_self (Nat.cast_ne_zero.mpr hz.ne')]

/-- Measurability of `jointEmpP N · j` on `ℕ → Fin r × Bool`. -/
@[fun_prop]
theorem measurable_jointEmpP {r : ℕ} (N : ℕ) (j : Fin r) :
    Measurable (fun z : ℕ → Fin r × Bool ↦ jointEmpP N z j) :=
  (measurable_from_top.comp (measurable_jointBinPosCount N j)).div
    (measurable_from_top.comp (measurable_jointPosCount N))

/-- Measurability of `jointEmpQ N · j` on `ℕ → Fin r × Bool`. -/
@[fun_prop]
theorem measurable_jointEmpQ {r : ℕ} (N : ℕ) (j : Fin r) :
    Measurable (fun z : ℕ → Fin r × Bool ↦ jointEmpQ N z j) :=
  (measurable_from_top.comp (measurable_jointBinNegCount N j)).div
    (measurable_from_top.comp (measurable_jointNegCount N))

/-- Empirical positive-class simplex when `0 < jointPosCount N z`. -/
noncomputable def jointEmpPSimplex {r : ℕ} (N : ℕ) (z : ℕ → Fin r × Bool)
    (hz : 0 < jointPosCount N z) : Convexity.StdSimplex ℝ≥0 (Fin r) where
  weights := Finsupp.equivFunOnFinite.symm
    fun j ↦ (jointBinPosCount N z j : ℝ≥0) / (jointPosCount N z : ℝ≥0)
  nonneg := fun _ ↦ bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, ← Finset.sum_div]
    have hsum : (∑ j : Fin r, (jointBinPosCount N z j : ℝ≥0)) = (jointPosCount N z : ℝ≥0) := by
      exact_mod_cast sum_jointBinPosCount N z
    rw [hsum, div_self (Nat.cast_ne_zero.mpr hz.ne')]

/-- Empirical negative-class simplex when `0 < jointNegCount N z`. -/
noncomputable def jointEmpQSimplex {r : ℕ} (N : ℕ) (z : ℕ → Fin r × Bool)
    (hz : 0 < jointNegCount N z) : Convexity.StdSimplex ℝ≥0 (Fin r) where
  weights := Finsupp.equivFunOnFinite.symm
    fun j ↦ (jointBinNegCount N z j : ℝ≥0) / (jointNegCount N z : ℝ≥0)
  nonneg := fun _ ↦ bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, ← Finset.sum_div]
    have hsum : (∑ j : Fin r, (jointBinNegCount N z j : ℝ≥0)) = (jointNegCount N z : ℝ≥0) := by
      exact_mod_cast sum_jointBinNegCount N z
    rw [hsum, div_self (Nat.cast_ne_zero.mpr hz.ne')]

/-- Coordinates of `jointEmpPSimplex` as `ℝ≥0`. -/
@[simp]
theorem weights_jointEmpPSimplex {r : ℕ} (N : ℕ) (z : ℕ → Fin r × Bool)
    (hz : 0 < jointPosCount N z) (j : Fin r) :
    (jointEmpPSimplex N z hz).weights j =
      (jointBinPosCount N z j : ℝ≥0) / (jointPosCount N z : ℝ≥0) := by simp [jointEmpPSimplex]

/-- Coordinates of `jointEmpQSimplex` as `ℝ≥0`. -/
@[simp]
theorem weights_jointEmpQSimplex {r : ℕ} (N : ℕ) (z : ℕ → Fin r × Bool)
    (hz : 0 < jointNegCount N z) (j : Fin r) :
    (jointEmpQSimplex N z hz).weights j =
      (jointBinNegCount N z j : ℝ≥0) / (jointNegCount N z : ℝ≥0) := by simp [jointEmpQSimplex]

/-- Real coordinates of `jointEmpPSimplex` equal `jointEmpP`. -/
theorem coe_weights_jointEmpPSimplex {r : ℕ} (N : ℕ) (z : ℕ → Fin r × Bool)
    (hz : 0 < jointPosCount N z) (j : Fin r) :
    ((jointEmpPSimplex N z hz).weights j : ℝ) = jointEmpP N z j := by
  simp [jointEmpPSimplex, jointEmpP_def]

/-- Real coordinates of `jointEmpQSimplex` equal `jointEmpQ`. -/
theorem coe_weights_jointEmpQSimplex {r : ℕ} (N : ℕ) (z : ℕ → Fin r × Bool)
    (hz : 0 < jointNegCount N z) (j : Fin r) :
    ((jointEmpQSimplex N z hz).weights j : ℝ) = jointEmpQ N z j := by
  simp [jointEmpQSimplex, jointEmpQ_def]

/-- Totalized positive-class empirical simplex falling back to `StdSimplex.single 0`. -/
noncomputable def jointEmpPSimplexOrSingle {r : ℕ} [NeZero r] (N : ℕ)
    (z : ℕ → Fin r × Bool) : Convexity.StdSimplex ℝ≥0 (Fin r) :=
  if hz : 0 < jointPosCount N z then jointEmpPSimplex N z hz else Convexity.StdSimplex.single 0

/-- Totalized negative-class empirical simplex falling back to `StdSimplex.single 0`. -/
noncomputable def jointEmpQSimplexOrSingle {r : ℕ} [NeZero r] (N : ℕ)
    (z : ℕ → Fin r × Bool) : Convexity.StdSimplex ℝ≥0 (Fin r) :=
  if hz : 0 < jointNegCount N z then jointEmpQSimplex N z hz else Convexity.StdSimplex.single 0

/-- Agreement between `jointEmpPSimplexOrSingle` and `jointEmpPSimplex` when `0 < jointPosCount`.
-/
theorem jointEmpPSimplexOrSingle_eq_of_pos {r : ℕ} [NeZero r] {N : ℕ} {z : ℕ → Fin r × Bool}
    (hz : 0 < jointPosCount N z) : jointEmpPSimplexOrSingle N z = jointEmpPSimplex N z hz := by
  simp [jointEmpPSimplexOrSingle, hz]

/-- Agreement between `jointEmpQSimplexOrSingle` and `jointEmpQSimplex` when `0 < jointNegCount`.
-/
theorem jointEmpQSimplexOrSingle_eq_of_pos {r : ℕ} [NeZero r] {N : ℕ} {z : ℕ → Fin r × Bool}
    (hz : 0 < jointNegCount N z) : jointEmpQSimplexOrSingle N z = jointEmpQSimplex N z hz := by
  simp [jointEmpQSimplexOrSingle, hz]

/-- Real coordinates of `jointEmpPSimplexOrSingle` match `jointEmpP` when `0 < jointPosCount`. -/
theorem coe_weights_jointEmpPSimplexOrSingle_of_pos {r : ℕ} [NeZero r] {N : ℕ}
    {z : ℕ → Fin r × Bool} (hz : 0 < jointPosCount N z) (j : Fin r) :
    ((jointEmpPSimplexOrSingle N z).weights j : ℝ) = jointEmpP N z j := by
  rw [jointEmpPSimplexOrSingle_eq_of_pos hz, coe_weights_jointEmpPSimplex]

/-- Real coordinates of `jointEmpQSimplexOrSingle` match `jointEmpQ` when `0 < jointNegCount`. -/
theorem coe_weights_jointEmpQSimplexOrSingle_of_pos {r : ℕ} [NeZero r] {N : ℕ}
    {z : ℕ → Fin r × Bool} (hz : 0 < jointNegCount N z) (j : Fin r) :
    ((jointEmpQSimplexOrSingle N z).weights j : ℝ) = jointEmpQ N z j := by
  rw [jointEmpQSimplexOrSingle_eq_of_pos hz, coe_weights_jointEmpQSimplex]

/-- Measurability of `jointEmpPSimplexOrSingle N` on `ℕ → Fin r × Bool`. -/
@[fun_prop]
theorem measurable_jointEmpPSimplexOrSingle {r : ℕ} [NeZero r] (N : ℕ) :
    Measurable (fun z : ℕ → Fin r × Bool ↦ jointEmpPSimplexOrSingle N z) := by
  rw [StdSimplex.measurable_iff_toFun_comp_weights]
  refine measurable_pi_iff.mpr fun j ↦ ?_
  have hset : MeasurableSet {z : ℕ → Fin r × Bool | 0 < jointPosCount N z} :=
    measurableSet_lt measurable_const (measurable_jointPosCount N)
  have hfun : (fun z : ℕ → Fin r × Bool ↦ (jointEmpPSimplexOrSingle N z).weights j) =
      fun z ↦ if 0 < jointPosCount N z then
        (jointBinPosCount N z j : ℝ≥0) / (jointPosCount N z : ℝ≥0)
      else (Convexity.StdSimplex.single (R := ℝ≥0) (0 : Fin r)).weights j := by
    funext z; by_cases hz : 0 < jointPosCount N z <;> simp [jointEmpPSimplexOrSingle, hz]
  rw [hfun]
  exact Measurable.ite hset ((measurable_from_top.comp (measurable_jointBinPosCount N j)).div
    (measurable_from_top.comp (measurable_jointPosCount N))) measurable_const

/-- Measurability of `jointEmpQSimplexOrSingle N` on `ℕ → Fin r × Bool`. -/
@[fun_prop]
theorem measurable_jointEmpQSimplexOrSingle {r : ℕ} [NeZero r] (N : ℕ) :
    Measurable (fun z : ℕ → Fin r × Bool ↦ jointEmpQSimplexOrSingle N z) := by
  rw [StdSimplex.measurable_iff_toFun_comp_weights]
  refine measurable_pi_iff.mpr fun j ↦ ?_
  have hset : MeasurableSet {z : ℕ → Fin r × Bool | 0 < jointNegCount N z} :=
    measurableSet_lt measurable_const (measurable_jointNegCount N)
  have hfun : (fun z : ℕ → Fin r × Bool ↦ (jointEmpQSimplexOrSingle N z).weights j) =
      fun z ↦ if 0 < jointNegCount N z then
        (jointBinNegCount N z j : ℝ≥0) / (jointNegCount N z : ℝ≥0)
      else (Convexity.StdSimplex.single (R := ℝ≥0) (0 : Fin r)).weights j := by
    funext z; by_cases hz : 0 < jointNegCount N z <;> simp [jointEmpQSimplexOrSingle, hz]
  rw [hfun]
  exact Measurable.ite hset ((measurable_from_top.comp (measurable_jointBinNegCount N j)).div
    (measurable_from_top.comp (measurable_jointNegCount N))) measurable_const

/-- Empirical Jeffreys divergence estimator `J(\hat p_n, \hat q_m)` from a joint sample `z` of
size `N` (guarded on empty-class samples via `Real.log 0 = 0`). -/
noncomputable def jointEmpJeffreysDiv {r : ℕ} (N : ℕ) (z : ℕ → Fin r × Bool) : ℝ :=
  ∑ j : Fin r, (jointEmpP N z j - jointEmpQ N z j) *
    Real.log (jointEmpP N z j / jointEmpQ N z j)

/-- Definitional unfolding of `jointEmpJeffreysDiv`. -/
theorem jointEmpJeffreysDiv_def {r : ℕ} (N : ℕ) (z : ℕ → Fin r × Bool) :
    jointEmpJeffreysDiv N z =
      ∑ j : Fin r, (jointEmpP N z j - jointEmpQ N z j) *
        Real.log (jointEmpP N z j / jointEmpQ N z j) := rfl

/-- Agreement between `jointEmpJeffreysDiv` and `jeffreysDivReal` when both classes appear. -/
theorem jointEmpJeffreysDiv_eq_jeffreysDivReal {r : ℕ} {N : ℕ} {z : ℕ → Fin r × Bool}
    (hp : 0 < jointPosCount N z) (hq : 0 < jointNegCount N z) :
    jointEmpJeffreysDiv N z =
      jeffreysDivReal (jointEmpPSimplex N z hp) (jointEmpQSimplex N z hq) := by
  simp only [jointEmpJeffreysDiv_def, jeffreysDivReal_def,
    coe_weights_jointEmpPSimplex, coe_weights_jointEmpQSimplex]

/-- Agreement between `jointEmpJeffreysDiv` and `jeffreysDivReal` on totalized simplices when
both classes appear. -/
theorem jointEmpJeffreysDiv_eq_jeffreysDivReal_orSingle {r : ℕ} [NeZero r] {N : ℕ}
    {z : ℕ → Fin r × Bool} (hp : 0 < jointPosCount N z) (hq : 0 < jointNegCount N z) :
    jointEmpJeffreysDiv N z =
      jeffreysDivReal (jointEmpPSimplexOrSingle N z) (jointEmpQSimplexOrSingle N z) := by
  rw [jointEmpJeffreysDiv_eq_jeffreysDivReal hp hq,
    jointEmpPSimplexOrSingle_eq_of_pos hp, jointEmpQSimplexOrSingle_eq_of_pos hq]

/-- Measurability of `jointEmpJeffreysDiv N` on `ℕ → Fin r × Bool`. -/
@[fun_prop]
theorem measurable_jointEmpJeffreysDiv {r : ℕ} (N : ℕ) :
    Measurable (fun z : ℕ → Fin r × Bool ↦ jointEmpJeffreysDiv N z) := by
  simp only [jointEmpJeffreysDiv_def]
  refine Finset.measurable_sum _ fun j _ ↦ ?_
  have hpj := measurable_jointEmpP (r := r) N j
  have hqj := measurable_jointEmpQ (r := r) N j
  exact (hpj.sub hqj).mul (Real.measurable_log.comp (hpj.div hqj))

end EmpiricalEstimators

/-! ### Joint and conditional categorical distributions on `Fin r × Bool` -/

section JointAndConditional

/-- Marginal probability `P(Y = true)` of a joint categorical distribution on `Fin r × Bool`. -/
noncomputable def posMargin {r : ℕ} (μ : Convexity.StdSimplex ℝ≥0 (Fin r × Bool)) : ℝ≥0 :=
  ∑ j : Fin r, μ.weights (j, true)

/-- Marginal probability `P(Y = false)` of a joint categorical distribution on `Fin r × Bool`. -/
noncomputable def negMargin {r : ℕ} (μ : Convexity.StdSimplex ℝ≥0 (Fin r × Bool)) : ℝ≥0 :=
  ∑ j : Fin r, μ.weights (j, false)

/-- Definitional unfolding of `posMargin`. -/
theorem posMargin_def {r : ℕ} (μ : Convexity.StdSimplex ℝ≥0 (Fin r × Bool)) :
    posMargin μ = ∑ j : Fin r, μ.weights (j, true) := rfl

/-- Definitional unfolding of `negMargin`. -/
theorem negMargin_def {r : ℕ} (μ : Convexity.StdSimplex ℝ≥0 (Fin r × Bool)) :
    negMargin μ = ∑ j : Fin r, μ.weights (j, false) := rfl

/-- Marginal target probabilities sum to `1`. -/
theorem posMargin_add_negMargin {r : ℕ} (μ : Convexity.StdSimplex ℝ≥0 (Fin r × Bool)) :
    posMargin μ + negMargin μ = 1 := by
  rw [posMargin_def, negMargin_def, ← Finset.sum_add_distrib]
  have htot : ∑ z : Fin r × Bool, μ.weights z = 1 := μ.total_of_fintype
  rw [Fintype.sum_prod_type] at htot
  simpa only [Fintype.sum_bool, add_comm] using htot

/-- Upper bound `posMargin μ ≤ 1`. -/
theorem posMargin_le_one {r : ℕ} (μ : Convexity.StdSimplex ℝ≥0 (Fin r × Bool)) :
    posMargin μ ≤ 1 := le_self_add.trans_eq (posMargin_add_negMargin μ)

/-- Upper bound `negMargin μ ≤ 1`. -/
theorem negMargin_le_one {r : ℕ} (μ : Convexity.StdSimplex ℝ≥0 (Fin r × Bool)) :
    negMargin μ ≤ 1 := le_add_self.trans_eq (posMargin_add_negMargin μ)

/-- Complement identity `1 - posMargin μ = negMargin μ`. -/
theorem one_sub_posMargin {r : ℕ} (μ : Convexity.StdSimplex ℝ≥0 (Fin r × Bool)) :
    1 - posMargin μ = negMargin μ := tsub_eq_of_eq_add_rev (posMargin_add_negMargin μ).symm

/-- Conditional distribution `p_j = P(X = j | Y = true)` from `μ` when `0 < posMargin μ`. -/
noncomputable def condPosSimplex {r : ℕ} (μ : Convexity.StdSimplex ℝ≥0 (Fin r × Bool))
    (hpos : 0 < posMargin μ) : Convexity.StdSimplex ℝ≥0 (Fin r) where
  weights := Finsupp.equivFunOnFinite.symm fun j ↦ μ.weights (j, true) / posMargin μ
  nonneg := fun _ ↦ bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, ← Finset.sum_div, ← posMargin_def]
    exact div_self hpos.ne'

/-- Conditional distribution `q_j = P(X = j | Y = false)` from `μ` when `0 < negMargin μ`. -/
noncomputable def condNegSimplex {r : ℕ} (μ : Convexity.StdSimplex ℝ≥0 (Fin r × Bool))
    (hneg : 0 < negMargin μ) : Convexity.StdSimplex ℝ≥0 (Fin r) where
  weights := Finsupp.equivFunOnFinite.symm fun j ↦ μ.weights (j, false) / negMargin μ
  nonneg := fun _ ↦ bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, ← Finset.sum_div, ← negMargin_def]
    exact div_self hneg.ne'

/-- Coordinates of `condPosSimplex`. -/
@[simp]
theorem weights_condPosSimplex {r : ℕ} (μ : Convexity.StdSimplex ℝ≥0 (Fin r × Bool))
    (hpos : 0 < posMargin μ) (j : Fin r) :
    (condPosSimplex μ hpos).weights j = μ.weights (j, true) / posMargin μ := by
  simp [condPosSimplex]

/-- Coordinates of `condNegSimplex`. -/
@[simp]
theorem weights_condNegSimplex {r : ℕ} (μ : Convexity.StdSimplex ℝ≥0 (Fin r × Bool))
    (hneg : 0 < negMargin μ) (j : Fin r) :
    (condNegSimplex μ hneg).weights j = μ.weights (j, false) / negMargin μ := by
  simp [condNegSimplex]

/-- Categorical measure identity `P(Y = true) = posMargin μ`. -/
theorem categoricalMeasure_snd_true {r : ℕ} (μ : Convexity.StdSimplex ℝ≥0 (Fin r × Bool)) :
    (TauCeti.Probability.categoricalMeasure (μ.map Prod.snd)).real {true} = (posMargin μ : ℝ) := by
  rw [TauCeti.Probability.categoricalMeasure_real_singleton, StdSimplex.weights_map]
  simp only [Finsupp.mapDomain, Finsupp.sum_apply]
  rw [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type]
  simp [posMargin_def]

/-- Categorical measure identity `P(Y = false) = negMargin μ`. -/
theorem categoricalMeasure_snd_false {r : ℕ} (μ : Convexity.StdSimplex ℝ≥0 (Fin r × Bool)) :
    (TauCeti.Probability.categoricalMeasure (μ.map Prod.snd)).real {false} =
      (negMargin μ : ℝ) := by
  rw [TauCeti.Probability.categoricalMeasure_real_singleton, StdSimplex.weights_map]
  simp only [Finsupp.mapDomain, Finsupp.sum_apply]
  rw [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type]
  simp [negMargin_def]

/-- Real mass under `condPosSimplex` equals `P(X = j, Y = true) / P(Y = true)`. -/
theorem categoricalMeasure_condPosSimplex_singleton {r : ℕ}
    (μ : Convexity.StdSimplex ℝ≥0 (Fin r × Bool)) (hpos : 0 < posMargin μ) (j : Fin r) :
    (TauCeti.Probability.categoricalMeasure (condPosSimplex μ hpos)).real {j} =
      (TauCeti.Probability.categoricalMeasure μ).real {(j, true)} /
        (TauCeti.Probability.categoricalMeasure (μ.map Prod.snd)).real {true} := by
  rw [TauCeti.Probability.categoricalMeasure_real_singleton,
    TauCeti.Probability.categoricalMeasure_real_singleton, categoricalMeasure_snd_true,
    weights_condPosSimplex, NNReal.coe_div]

/-- Real mass under `condNegSimplex` equals `P(X = j, Y = false) / P(Y = false)`. -/
theorem categoricalMeasure_condNegSimplex_singleton {r : ℕ}
    (μ : Convexity.StdSimplex ℝ≥0 (Fin r × Bool)) (hneg : 0 < negMargin μ) (j : Fin r) :
    (TauCeti.Probability.categoricalMeasure (condNegSimplex μ hneg)).real {j} =
      (TauCeti.Probability.categoricalMeasure μ).real {(j, false)} /
        (TauCeti.Probability.categoricalMeasure (μ.map Prod.snd)).real {false} := by
  rw [TauCeti.Probability.categoricalMeasure_real_singleton,
    TauCeti.Probability.categoricalMeasure_real_singleton, categoricalMeasure_snd_false,
    weights_condNegSimplex, NNReal.coe_div]

/-- Joint categorical distribution on `Fin r × Bool` from `π₁ ≤ 1` and conditionals `p, q`. -/
noncomputable def jointSimplex {r : ℕ} (π₁ : ℝ≥0) (hπ₁ : π₁ ≤ 1)
    (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) : Convexity.StdSimplex ℝ≥0 (Fin r × Bool) where
  weights := Finsupp.equivFunOnFinite.symm
    fun z ↦ if z.2 then π₁ * p.weights z.1 else (1 - π₁) * q.weights z.1
  nonneg := fun _ ↦ bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, Fintype.sum_prod_type, Fintype.sum_bool,
      Bool.false_eq_true, ↓reduceIte]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, q.total_of_fintype,
      p.total_of_fintype, mul_one, mul_one]
    exact add_tsub_cancel_of_le hπ₁

/-- Weight of `(j, true)` under `jointSimplex`. -/
@[simp]
theorem jointSimplex_weights_true {r : ℕ} (π₁ : ℝ≥0) (hπ₁ : π₁ ≤ 1)
    (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) (j : Fin r) :
    (jointSimplex π₁ hπ₁ p q).weights (j, true) = π₁ * p.weights j := by simp [jointSimplex]

/-- Weight of `(j, false)` under `jointSimplex`. -/
@[simp]
theorem jointSimplex_weights_false {r : ℕ} (π₁ : ℝ≥0) (hπ₁ : π₁ ≤ 1)
    (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) (j : Fin r) :
    (jointSimplex π₁ hπ₁ p q).weights (j, false) = (1 - π₁) * q.weights j := by
  simp [jointSimplex]

/-- Positive marginal of `jointSimplex π₁ hπ₁ p q` equals `π₁`. -/
@[simp]
theorem posMargin_jointSimplex {r : ℕ} (π₁ : ℝ≥0) (hπ₁ : π₁ ≤ 1)
    (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    posMargin (jointSimplex π₁ hπ₁ p q) = π₁ := by simp [posMargin_def, ← Finset.mul_sum]

/-- Negative marginal of `jointSimplex π₁ hπ₁ p q` equals `1 - π₁`. -/
@[simp]
theorem negMargin_jointSimplex {r : ℕ} (π₁ : ℝ≥0) (hπ₁ : π₁ ≤ 1)
    (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    negMargin (jointSimplex π₁ hπ₁ p q) = 1 - π₁ := by simp [negMargin_def, ← Finset.mul_sum]

/-- Conditioning `jointSimplex π₁ hπ₁ p q` on `Y = true` recovers `p` when `0 < π₁`. -/
theorem condPosSimplex_jointSimplex {r : ℕ} {π₁ : ℝ≥0} (hπ₁ : π₁ ≤ 1) (hπ₁_pos : 0 < π₁)
    (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    condPosSimplex (jointSimplex π₁ hπ₁ p q) (by simpa using hπ₁_pos) = p := by
  ext1; ext j; simp [mul_div_cancel_left₀ _ hπ₁_pos.ne']

/-- Conditioning `jointSimplex π₁ hπ₁ p q` on `Y = false` recovers `q` when `π₁ < 1`. -/
theorem condNegSimplex_jointSimplex {r : ℕ} {π₁ : ℝ≥0} (hπ₁ : π₁ ≤ 1) (hπ₁_lt : π₁ < 1)
    (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    condNegSimplex (jointSimplex π₁ hπ₁ p q) (by simpa [tsub_pos_iff_lt] using hπ₁_lt) = q := by
  ext1; ext j
  have hsub : (1 - π₁ : ℝ≥0) ≠ 0 := (tsub_pos_iff_lt.mpr hπ₁_lt).ne'
  simp [mul_div_cancel_left₀ _ hsub]

/-- Round-trip reconstruction of `μ` with positive marginals from `posMargin μ`,
`condPosSimplex μ hpos`, and `condNegSimplex μ hneg`. -/
theorem jointSimplex_condPosSimplex_condNegSimplex {r : ℕ}
    (μ : Convexity.StdSimplex ℝ≥0 (Fin r × Bool))
    (hpos : 0 < posMargin μ) (hneg : 0 < negMargin μ) :
    jointSimplex (posMargin μ) (posMargin_le_one μ)
      (condPosSimplex μ hpos) (condNegSimplex μ hneg) = μ := by
  ext1; ext ⟨j, b⟩
  cases b
  · simp [one_sub_posMargin, mul_div_cancel₀ _ hneg.ne']
  · simp [mul_div_cancel₀ _ hpos.ne']

end JointAndConditional

/-! ### Supremum deviations `A_n`, `B_m`, `C_{n,m}` -/

section SupremumDeviations

/-- Supremum deviation `sup_{j : Fin r} |u j - v j|`, evaluating to `0` when `r = 0`. -/
noncomputable def supDev {r : ℕ} (u v : Fin r → ℝ) : ℝ :=
  (((Finset.univ : Finset (Fin r)).sup (fun j ↦ |u j - v j|.toNNReal) : ℝ≥0) : ℝ)

/-- Definitional unfolding of `supDev`. -/
theorem supDev_def {r : ℕ} (u v : Fin r → ℝ) :
    supDev u v =
      (((Finset.univ : Finset (Fin r)).sup (fun j ↦ |u j - v j|.toNNReal) : ℝ≥0) : ℝ) := rfl

/-- `supDev` is always nonnegative. -/
theorem supDev_nonneg {r : ℕ} (u v : Fin r → ℝ) : 0 ≤ supDev u v := NNReal.coe_nonneg _

/-- Every coordinate difference is bounded by `supDev`. -/
theorem abs_sub_le_supDev {r : ℕ} (u v : Fin r → ℝ) (j : Fin r) :
    |u j - v j| ≤ supDev u v := by
  rw [supDev_def, ← Real.coe_toNNReal |u j - v j| (abs_nonneg _), NNReal.coe_le_coe]
  exact Finset.le_sup (f := fun i : Fin r ↦ |u i - v i|.toNNReal) (Finset.mem_univ j)

/-- Upper-bound characterization of `supDev`. -/
theorem supDev_le_iff {r : ℕ} (u v : Fin r → ℝ) {c : ℝ} :
    supDev u v ≤ c ↔ 0 ≤ c ∧ ∀ j : Fin r, |u j - v j| ≤ c := by
  refine ⟨fun h ↦ ⟨(supDev_nonneg u v).trans h, fun j ↦ (abs_sub_le_supDev u v j).trans h⟩, ?_⟩
  rintro ⟨hc, h⟩
  rw [supDev_def, ← Real.coe_toNNReal c hc, NNReal.coe_le_coe]
  exact Finset.sup_le fun j _ ↦ Real.toNNReal_le_toNNReal (h j)

/-- Symmetry of `supDev`. -/
theorem supDev_comm {r : ℕ} (u v : Fin r → ℝ) : supDev u v = supDev v u := by
  simp only [supDev_def, abs_sub_comm]

/-- `supDev` of a vector with itself vanishes. -/
@[simp]
theorem supDev_self {r : ℕ} (u : Fin r → ℝ) : supDev u u = 0 := by
  refine le_antisymm ?_ (supDev_nonneg u u)
  rw [supDev_le_iff]
  exact ⟨le_rfl, fun j ↦ by simp⟩

/-- When `Fin r` is nonempty, `supDev u v` is attained at some coordinate `j`. -/
theorem exists_supDev_eq {r : ℕ} [Nonempty (Fin r)] (u v : Fin r → ℝ) :
    ∃ j : Fin r, supDev u v = |u j - v j| := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun j ↦ |u j - v j|.toNNReal)
  refine ⟨j, ?_⟩
  rw [supDev_def, ← Real.coe_toNNReal |u j - v j| (abs_nonneg _)]
  exact congrArg NNReal.toReal hj

/-- Measurability of `supDev (u ·) (v ·)` from coordinatewise measurability. -/
@[fun_prop]
theorem measurable_supDev {r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {u v : Ω → Fin r → ℝ} (hu : ∀ j, Measurable (fun ω ↦ u ω j))
    (hv : ∀ j, Measurable (fun ω ↦ v ω j)) :
    Measurable (fun ω ↦ supDev (u ω) (v ω)) := by
  simp only [supDev_def]
  refine measurable_coe_nnreal_real.comp ?_
  have hmem : ∀ s : Finset (Fin r),
      Measurable (fun ω ↦ s.sup (fun j ↦ |u ω j - v ω j|.toNNReal)) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp [measurable_const]
    | @insert a s has ih =>
      simp only [Finset.sup_insert]
      exact (Measurable.real_toNNReal (continuous_abs.measurable.comp ((hu a).sub (hv a)))).sup ih
  exact hmem Finset.univ

/-- Signed empirical bin deviation `\Delta_{p_n}^{a_j} = \hat p_n^{a_j} - p_j`. -/
noncomputable def empBinDevP {r : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin r)) (N : ℕ)
    (z : ℕ → Fin r × Bool) (j : Fin r) : ℝ := jointEmpP N z j - (p.weights j : ℝ)

/-- Signed empirical bin deviation `\Delta_{q_m}^{a_j} = \hat q_m^{a_j} - q_j`. -/
noncomputable def empBinDevQ {r : ℕ} (q : Convexity.StdSimplex ℝ≥0 (Fin r)) (N : ℕ)
    (z : ℕ → Fin r × Bool) (j : Fin r) : ℝ := jointEmpQ N z j - (q.weights j : ℝ)

/-- Definitional unfolding of `empBinDevP`. -/
theorem empBinDevP_def {r : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin r)) (N : ℕ)
    (z : ℕ → Fin r × Bool) (j : Fin r) :
    empBinDevP p N z j = jointEmpP N z j - (p.weights j : ℝ) := rfl

/-- Definitional unfolding of `empBinDevQ`. -/
theorem empBinDevQ_def {r : ℕ} (q : Convexity.StdSimplex ℝ≥0 (Fin r)) (N : ℕ)
    (z : ℕ → Fin r × Bool) (j : Fin r) :
    empBinDevQ q N z j = jointEmpQ N z j - (q.weights j : ℝ) := rfl

/-- Supremum positive-class deviation `A_n = \sup_j |\Delta_{p_n}^{a_j}|`. -/
noncomputable def supDevA {r : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin r)) (N : ℕ)
    (z : ℕ → Fin r × Bool) : ℝ := supDev (jointEmpP N z) (fun j ↦ (p.weights j : ℝ))

/-- Supremum negative-class deviation `B_m = \sup_j |\Delta_{q_m}^{a_j}|`. -/
noncomputable def supDevB {r : ℕ} (q : Convexity.StdSimplex ℝ≥0 (Fin r)) (N : ℕ)
    (z : ℕ → Fin r × Bool) : ℝ := supDev (jointEmpQ N z) (fun j ↦ (q.weights j : ℝ))

/-- Combined supremum deviation `C_{n,m} = \max(A_n, B_m)`. -/
noncomputable def supDevC {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) (N : ℕ)
    (z : ℕ → Fin r × Bool) : ℝ := max (supDevA p N z) (supDevB q N z)

/-- Definitional unfolding of `supDevA`. -/
theorem supDevA_def {r : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin r)) (N : ℕ)
    (z : ℕ → Fin r × Bool) :
    supDevA p N z = supDev (jointEmpP N z) (fun j ↦ (p.weights j : ℝ)) := rfl

/-- Definitional unfolding of `supDevB`. -/
theorem supDevB_def {r : ℕ} (q : Convexity.StdSimplex ℝ≥0 (Fin r)) (N : ℕ)
    (z : ℕ → Fin r × Bool) :
    supDevB q N z = supDev (jointEmpQ N z) (fun j ↦ (q.weights j : ℝ)) := rfl

/-- Definitional unfolding of `supDevC`. -/
theorem supDevC_def {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) (N : ℕ)
    (z : ℕ → Fin r × Bool) :
    supDevC p q N z = max (supDevA p N z) (supDevB q N z) := rfl

/-- Nonnegativity of `supDevA`. -/
theorem supDevA_nonneg {r : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin r)) (N : ℕ)
    (z : ℕ → Fin r × Bool) : 0 ≤ supDevA p N z := supDev_nonneg _ _

/-- Nonnegativity of `supDevB`. -/
theorem supDevB_nonneg {r : ℕ} (q : Convexity.StdSimplex ℝ≥0 (Fin r)) (N : ℕ)
    (z : ℕ → Fin r × Bool) : 0 ≤ supDevB q N z := supDev_nonneg _ _

/-- Nonnegativity of `supDevC`. -/
theorem supDevC_nonneg {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) (N : ℕ)
    (z : ℕ → Fin r × Bool) : 0 ≤ supDevC p q N z := le_max_of_le_left (supDevA_nonneg p N z)

/-- Every positive-class bin deviation is bounded by `supDevA`. -/
theorem abs_empBinDevP_le_supDevA {r : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin r)) (N : ℕ)
    (z : ℕ → Fin r × Bool) (j : Fin r) : |empBinDevP p N z j| ≤ supDevA p N z :=
  abs_sub_le_supDev (jointEmpP N z) (fun i ↦ (p.weights i : ℝ)) j

/-- Every negative-class bin deviation is bounded by `supDevB`. -/
theorem abs_empBinDevQ_le_supDevB {r : ℕ} (q : Convexity.StdSimplex ℝ≥0 (Fin r)) (N : ℕ)
    (z : ℕ → Fin r × Bool) (j : Fin r) : |empBinDevQ q N z j| ≤ supDevB q N z :=
  abs_sub_le_supDev (jointEmpQ N z) (fun i ↦ (q.weights i : ℝ)) j

/-- Every positive-class bin deviation is bounded by `supDevC`. -/
theorem abs_empBinDevP_le_supDevC {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) (N : ℕ)
    (z : ℕ → Fin r × Bool) (j : Fin r) : |empBinDevP p N z j| ≤ supDevC p q N z :=
  (abs_empBinDevP_le_supDevA p N z j).trans (le_max_left _ _)

/-- Every negative-class bin deviation is bounded by `supDevC`. -/
theorem abs_empBinDevQ_le_supDevC {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) (N : ℕ)
    (z : ℕ → Fin r × Bool) (j : Fin r) : |empBinDevQ q N z j| ≤ supDevC p q N z :=
  (abs_empBinDevQ_le_supDevB q N z j).trans (le_max_right _ _)

/-- Measurability of `supDevA p N` on `ℕ → Fin r × Bool`. -/
@[fun_prop]
theorem measurable_supDevA {r : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin r)) (N : ℕ) :
    Measurable (fun z : ℕ → Fin r × Bool ↦ supDevA p N z) :=
  measurable_supDev (fun j ↦ measurable_jointEmpP N j) (fun _ ↦ measurable_const)

/-- Measurability of `supDevB q N` on `ℕ → Fin r × Bool`. -/
@[fun_prop]
theorem measurable_supDevB {r : ℕ} (q : Convexity.StdSimplex ℝ≥0 (Fin r)) (N : ℕ) :
    Measurable (fun z : ℕ → Fin r × Bool ↦ supDevB q N z) :=
  measurable_supDev (fun j ↦ measurable_jointEmpQ N j) (fun _ ↦ measurable_const)

/-- Measurability of `supDevC p q N` on `ℕ → Fin r × Bool`. -/
@[fun_prop]
theorem measurable_supDevC {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) (N : ℕ) :
    Measurable (fun z : ℕ → Fin r × Bool ↦ supDevC p q N z) :=
  (measurable_supDevA p N).max (measurable_supDevB q N)

/-- Supremum deviation `\sup_j |\hat p_n^{a_j} - p_j|` for an independent stream `x`. -/
noncomputable def streamSupDev {r : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin r)) (n : ℕ)
    (x : ℕ → Fin r) : ℝ := supDev (streamFreq n x) (fun j ↦ (p.weights j : ℝ))

/-- Combined supremum deviation `max(streamSupDev p n x, streamSupDev q m y)` for two streams. -/
noncomputable def streamSupDevC {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) (n m : ℕ)
    (x y : ℕ → Fin r) : ℝ := max (streamSupDev p n x) (streamSupDev q m y)

/-- Definitional unfolding of `streamSupDev`. -/
theorem streamSupDev_def {r : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin r)) (n : ℕ)
    (x : ℕ → Fin r) :
    streamSupDev p n x = supDev (streamFreq n x) (fun j ↦ (p.weights j : ℝ)) := rfl

/-- Definitional unfolding of `streamSupDevC`. -/
theorem streamSupDevC_def {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) (n m : ℕ)
    (x y : ℕ → Fin r) :
    streamSupDevC p q n m x y = max (streamSupDev p n x) (streamSupDev q m y) := rfl

/-- Nonnegativity of `streamSupDev`. -/
theorem streamSupDev_nonneg {r : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin r)) (n : ℕ)
    (x : ℕ → Fin r) : 0 ≤ streamSupDev p n x := supDev_nonneg _ _

/-- Nonnegativity of `streamSupDevC`. -/
theorem streamSupDevC_nonneg {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) (n m : ℕ)
    (x y : ℕ → Fin r) : 0 ≤ streamSupDevC p q n m x y :=
  le_max_of_le_left (streamSupDev_nonneg p n x)

/-- Every coordinate difference in `x` is bounded by `streamSupDev`. -/
theorem abs_streamFreq_sub_le_streamSupDev {r : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin r)) (n : ℕ)
    (x : ℕ → Fin r) (j : Fin r) : |streamFreq n x j - (p.weights j : ℝ)| ≤ streamSupDev p n x :=
  abs_sub_le_supDev (streamFreq n x) (fun i ↦ (p.weights i : ℝ)) j

/-- Measurability of `streamSupDev p n` on `ℕ → Fin r`. -/
@[fun_prop]
theorem measurable_streamSupDev {r : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin r)) (n : ℕ) :
    Measurable (fun x : ℕ → Fin r ↦ streamSupDev p n x) :=
  measurable_supDev (fun j ↦ measurable_streamFreq n j) (fun _ ↦ measurable_const)

end SupremumDeviations

/-! ### Section 3 parametric simulation model, imbalance rate, and empirical power -/

section SimulationModel

/-- Binomial-tilt weight `z_j * θ^(j + 1) * (1 - θ)^(r - (j + 1))` with 1-based `(j : ℕ) + 1`. -/
noncomputable def binomTiltWeight (r : ℕ) (z : Fin r → ℝ) (θ : ℝ) (j : Fin r) : ℝ :=
  z j * θ ^ ((j : ℕ) + 1) * (1 - θ) ^ (r - ((j : ℕ) + 1))

/-- Definitional unfolding of `binomTiltWeight`. -/
theorem binomTiltWeight_def (r : ℕ) (z : Fin r → ℝ) (θ : ℝ) (j : Fin r) :
    binomTiltWeight r z θ j = z j * θ ^ ((j : ℕ) + 1) * (1 - θ) ^ (r - ((j : ℕ) + 1)) := rfl

/-- Nonnegativity of `binomTiltWeight` when `0 ≤ z j` and `θ ∈ [0, 1]`. -/
theorem binomTiltWeight_nonneg (r : ℕ) (z : Fin r → ℝ) (θ : ℝ) (hz : ∀ j, 0 ≤ z j)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (j : Fin r) : 0 ≤ binomTiltWeight r z θ j := by
  rw [binomTiltWeight_def]
  exact mul_nonneg (mul_nonneg (hz j) (pow_nonneg hθ0 _)) (pow_nonneg (sub_nonneg.mpr hθ1) _)

/-- Strict positivity of `binomTiltWeight` when `0 < z j` and `θ ∈ (0, 1)`. -/
theorem binomTiltWeight_pos (r : ℕ) (z : Fin r → ℝ) (θ : ℝ) (hz : ∀ j, 0 < z j)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (j : Fin r) : 0 < binomTiltWeight r z θ j := by
  rw [binomTiltWeight_def]
  exact mul_pos (mul_pos (hz j) (pow_pos hθ0 _)) (pow_pos (sub_pos.mpr hθ1) _)

/-- Standard simplex defined by normalized binomial-tilt weights. -/
noncomputable def binomTiltSimplex (r : ℕ) (z : Fin r → ℝ) (θ : ℝ) (hz : ∀ j, 0 ≤ z j)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hsum : ∑ j : Fin r, binomTiltWeight r z θ j = 1) :
    Convexity.StdSimplex ℝ≥0 (Fin r) where
  weights := Finsupp.equivFunOnFinite.symm fun j ↦ (binomTiltWeight r z θ j).toNNReal
  nonneg := fun _ ↦ bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    apply NNReal.coe_injective
    push_cast
    simp_rw [Real.coe_toNNReal _ (binomTiltWeight_nonneg r z θ hz hθ0 hθ1 _)]
    exact hsum

/-- Real coordinates of `binomTiltSimplex` equal `binomTiltWeight`. -/
@[simp]
theorem coe_weights_binomTiltSimplex (r : ℕ) (z : Fin r → ℝ) (θ : ℝ) (hz : ∀ j, 0 ≤ z j)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hsum : ∑ j : Fin r, binomTiltWeight r z θ j = 1)
    (j : Fin r) :
    ((binomTiltSimplex r z θ hz hθ0 hθ1 hsum).weights j : ℝ) = binomTiltWeight r z θ j := by
  simp [binomTiltSimplex, Real.coe_toNNReal _ (binomTiltWeight_nonneg r z θ hz hθ0 hθ1 j)]

/-- `binomTiltSimplex` is positive whenever all `z j > 0` and `θ ∈ (0, 1)`. -/
theorem isPositiveSimplex_binomTiltSimplex (r : ℕ) (z : Fin r → ℝ) (θ : ℝ)
    (hz : ∀ j, 0 < z j) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hsum : ∑ j : Fin r, binomTiltWeight r z θ j = 1) :
    IsPositiveSimplex (binomTiltSimplex r z θ (fun j ↦ (hz j).le) hθ0.le hθ1.le hsum) := by
  intro j; rw [coe_weights_binomTiltSimplex]; exact binomTiltWeight_pos r z θ hz hθ0 hθ1 j

/-- Concrete normalized binomial-tilt witness: for `r ≥ 1` and `θ > 0`, choosing
`z j = Nat.choose (r - 1) j / θ` yields weights summing to `1`. -/
theorem binomTilt_std_sum_eq_one {r : ℕ} (hr : 1 ≤ r) {θ : ℝ} (hθ0 : 0 < θ) :
    ∑ j : Fin r, binomTiltWeight r (fun j ↦ (Nat.choose (r - 1) (j : ℕ) : ℝ) / θ) θ j = 1 := by
  have hterm : ∀ j : Fin r,
      binomTiltWeight r (fun j ↦ (Nat.choose (r - 1) (j : ℕ) : ℝ) / θ) θ j =
        (Nat.choose (r - 1) (j : ℕ) : ℝ) * θ ^ (j : ℕ) * (1 - θ) ^ ((r - 1) - (j : ℕ)) := by
    intro j; rw [binomTiltWeight_def]
    have hpow : θ ^ ((j : ℕ) + 1) = θ * θ ^ (j : ℕ) := by ring
    have hexp : r - ((j : ℕ) + 1) = (r - 1) - (j : ℕ) := by omega
    rw [hpow, hexp]; field_simp [hθ0.ne']
  simp_rw [hterm]
  have hlen : r = (r - 1) + 1 := by omega
  have hfin : (∑ j : Fin r, (Nat.choose (r - 1) (j : ℕ) : ℝ) * θ ^ (j : ℕ) *
      (1 - θ) ^ ((r - 1) - (j : ℕ))) =
      ∑ k ∈ Finset.range (r - 1 + 1),
        (Nat.choose (r - 1) k : ℝ) * θ ^ k * (1 - θ) ^ ((r - 1) - k) := by
    rw [← Fin.sum_univ_eq_sum_range (n := r - 1 + 1), ← hlen]
  rw [hfin]
  have hbin := add_pow θ (1 - θ) (r - 1)
  have hcomm : (θ + (1 - θ)) ^ (r - 1) = 1 := by ring_nf
  rw [hcomm] at hbin
  exact (Finset.sum_congr rfl fun k _ ↦ by ring).trans hbin.symm

/-- Concrete positive `binomTiltSimplex` witness for any `1 ≤ r` and `θ ∈ (0, 1)`. -/
noncomputable def binomTiltStdSimplex {r : ℕ} (hr : 1 ≤ r) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    Convexity.StdSimplex ℝ≥0 (Fin r) :=
  binomTiltSimplex r (fun j ↦ (Nat.choose (r - 1) (j : ℕ) : ℝ) / θ) θ
    (fun _ ↦ div_nonneg (Nat.cast_nonneg _) hθ0.le) hθ0.le hθ1.le
    (binomTilt_std_sum_eq_one hr hθ0)

/-- Real coordinates of `binomTiltStdSimplex` equal `binomTiltWeight`. -/
theorem coe_weights_binomTiltStdSimplex {r : ℕ} (hr : 1 ≤ r) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (j : Fin r) :
    ((binomTiltStdSimplex hr hθ0 hθ1).weights j : ℝ) =
      binomTiltWeight r (fun i ↦ (Nat.choose (r - 1) (i : ℕ) : ℝ) / θ) θ j :=
  coe_weights_binomTiltSimplex r _ θ _ hθ0.le hθ1.le (binomTilt_std_sum_eq_one hr hθ0) j

/-- The concrete witness `binomTiltStdSimplex` has strictly positive bin probabilities. -/
theorem isPositiveSimplex_binomTiltStdSimplex {r : ℕ} (hr : 1 ≤ r) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) : IsPositiveSimplex (binomTiltStdSimplex hr hθ0 hθ1) :=
  isPositiveSimplex_binomTiltSimplex r (fun j ↦ (Nat.choose (r - 1) (j : ℕ) : ℝ) / θ) θ
    (fun j ↦ div_pos (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_pred_of_lt j.isLt))) hθ0)
    hθ0 hθ1 (binomTilt_std_sum_eq_one hr hθ0)

/-- Non-vacuity check: there exist distinct positive simplices on `Fin 2` with strictly positive
Jeffreys divergence. -/
theorem exists_positiveSimplex_jeffreysDivReal_pos :
    ∃ p q : Convexity.StdSimplex ℝ≥0 (Fin 2),
      IsPositiveSimplex p ∧ IsPositiveSimplex q ∧ 0 < jeffreysDivReal p q := by
  have hp := isPositiveSimplex_binomTiltStdSimplex (r := 2) (by decide)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hq := isPositiveSimplex_binomTiltStdSimplex (r := 2) (by decide)
    (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num)
  refine ⟨_, _, hp, hq, lt_of_le_of_ne (jeffreysDivReal_nonneg hp hq) ?_⟩
  intro heq
  have hpq := (jeffreysDivReal_eq_zero_iff hp hq).mp heq.symm
  have hw := congrArg (fun s : Convexity.StdSimplex ℝ≥0 (Fin 2) ↦ (s.weights 0 : ℝ)) hpq
  simp [binomTiltStdSimplex, binomTiltWeight_def] at hw

/-- Class imbalance rate `n / (n + m)` for class counts `n, m`. -/
noncomputable def imbalanceRate (n m : ℕ) : ℝ := (n : ℝ) / ((n : ℝ) + (m : ℝ))

/-- Definitional unfolding of `imbalanceRate`. -/
theorem imbalanceRate_def (n m : ℕ) : imbalanceRate n m = (n : ℝ) / ((n : ℝ) + (m : ℝ)) := rfl

/-- `imbalanceRate` is nonnegative. -/
theorem imbalanceRate_nonneg (n m : ℕ) : 0 ≤ imbalanceRate n m := by
  rw [imbalanceRate_def]; positivity

/-- `imbalanceRate` is at most `1`. -/
theorem imbalanceRate_le_one (n m : ℕ) : imbalanceRate n m ≤ 1 := by
  rw [imbalanceRate_def]
  rcases Nat.eq_zero_or_pos (n + m) with h0 | hpos
  · have hn : n = 0 := by omega
    simp [hn]
  · exact (div_le_one (by exact_mod_cast hpos)).mpr (le_add_of_nonneg_right (Nat.cast_nonneg m))
/-- `imbalanceRate` is strictly positive whenever `0 < n`. -/
theorem imbalanceRate_pos {n : ℕ} (hn : 0 < n) (m : ℕ) : 0 < imbalanceRate n m := by
  rw [imbalanceRate_def]; positivity
/-- `imbalanceRate` is strictly less than `1` whenever `0 < m`. -/
theorem imbalanceRate_lt_one (n : ℕ) {m : ℕ} (hm : 0 < m) : imbalanceRate n m < 1 := by
  rw [imbalanceRate_def]
  exact (div_lt_one (by positivity)).mpr (lt_add_of_pos_right _ (Nat.cast_pos.mpr hm))
/-- Equal positive class sizes `n = m ≠ 0` give `imbalanceRate n n = 1 / 2`. -/
theorem imbalanceRate_self {n : ℕ} (hn : n ≠ 0) : imbalanceRate n n = 1 / 2 := by
  rw [imbalanceRate_def]; have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  field_simp [hn0]; ring
/-- Empirical power function `(1 / M) * ∑_{i=1}^M I[stat i ∈ R]`. -/
noncomputable def empiricalPower {α : Type*} (M : ℕ) (stat : ℕ → α) (R : Set α)
    [DecidablePred (· ∈ R)] : ℝ :=
  (((Finset.range M).filter (fun i ↦ stat i ∈ R)).card : ℝ) / (M : ℝ)
/-- Definitional unfolding of `empiricalPower`. -/
theorem empiricalPower_def {α : Type*} (M : ℕ) (stat : ℕ → α) (R : Set α)
    [DecidablePred (· ∈ R)] :
    empiricalPower M stat R =
      (((Finset.range M).filter (fun i ↦ stat i ∈ R)).card : ℝ) / (M : ℝ) := rfl

/-- `empiricalPower` is nonnegative. -/
theorem empiricalPower_nonneg {α : Type*} (M : ℕ) (stat : ℕ → α) (R : Set α)
    [DecidablePred (· ∈ R)] : 0 ≤ empiricalPower M stat R := by
  rw [empiricalPower_def]; positivity
/-- `empiricalPower` is at most `1`. -/
theorem empiricalPower_le_one {α : Type*} (M : ℕ) (stat : ℕ → α) (R : Set α)
    [DecidablePred (· ∈ R)] : empiricalPower M stat R ≤ 1 := by
  rw [empiricalPower_def]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · exact (div_le_one (Nat.cast_pos.mpr hM)).mpr
      (Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans (Finset.card_range M).le))

/-- Monotonicity of `empiricalPower` under enlargement of the rejection region `R₁ ⊆ R₂`. -/
theorem empiricalPower_mono {α : Type*} (M : ℕ) (stat : ℕ → α) {R₁ R₂ : Set α}
    [DecidablePred (· ∈ R₁)] [DecidablePred (· ∈ R₂)] (hR : R₁ ⊆ R₂) :
    empiricalPower M stat R₁ ≤ empiricalPower M stat R₂ := by
  rw [empiricalPower_def, empiricalPower_def]; gcongr
end SimulationModel
end Papers.arxiv_2309_13183
