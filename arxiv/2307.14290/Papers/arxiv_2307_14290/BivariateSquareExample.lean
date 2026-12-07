module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Capaldo, Antonio Di Crescenzo,
   Alessandra Meoli, "Cumulative Information Generating Function and Generalized Gini
   Functions", arXiv:2307.14290 (v2), https://arxiv.org/abs/2307.14290v2. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_14290.Bivariate

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Bivariate CIGF Example 6.3: Linear Density $f(x, y) = x + y$ on $[0, 1]^2$

Formalizes Example 6.3 of Section 6 of
`paper_arXiv.tex` (`arXiv:2307.14290v2`) under standard Lean
axioms: for the bivariate probability law `squareLinearPdfMeasure` with PDF $f(x, y) = x + y$ on
$\mathcal{Q} = [0, 1]^2$, we prove:
- $F(x, y) = \frac{1}{2} xy(x + y)$ and
  $\overline{F}(x, y) = \frac{1}{2}(1 - x)(1 - y)(x + y + 2)$ on $(0, 1)^2$;
- $\mathcal{S}_{(X,Y)} = (0, 1)^2$ (open interior; note $F > 0, \overline{F} > 0$ fails on
  $\partial\mathcal{Q}$);
- exact finiteness domain
  $D_{(X,Y)} = \{(\alpha, \beta) \in \mathbb{R}^2 : \alpha > -2/3, \beta > -1\}$;
- convergent binomial series expansion of $G_{(X,Y)}(\alpha, \beta)$: partial-sum convergence
  (`tendsto_sum_bivariateCigf_squareLinearPdfMeasure`) on the full domain $\alpha > -2/3$,
  $\beta > -1$, unconditional `HasSum` (`hasSum_bivariateCigf_squareLinearPdfMeasure`) for
  $\alpha > -2/3$, $\beta > -2/3$, and base value $G_{(X,Y)}(0, 0) = 1$.

## Main declarations

- `Papers.arxiv_2307_14290.unitSquare`, `Papers.arxiv_2307_14290.unitSquareInterior`,
  `Papers.arxiv_2307_14290.squareLinearPdfMeasure`
- `Papers.arxiv_2307_14290.jointCdf_squareLinearPdfMeasure_of_mem_interior`,
  `Papers.arxiv_2307_14290.jointSurvival_squareLinearPdfMeasure_of_mem_interior`
- `Papers.arxiv_2307_14290.bivariateSupportDomain_squareLinearPdfMeasure`,
  `Papers.arxiv_2307_14290.bivariateCigfDomain_squareLinearPdfMeasure`,
  `Papers.arxiv_2307_14290.hasSum_bivariateCigf_squareLinearPdfMeasure`,
  `Papers.arxiv_2307_14290.tendsto_sum_bivariateCigf_squareLinearPdfMeasure`,
  `Papers.arxiv_2307_14290.bivariateCigf_squareLinearPdfMeasure_zero_zero`

## Source correspondence

Formalizes `paper_arXiv.tex` (`arXiv:2307.14290v2`),
lines 1517–1552 (Example 6.3).

## Source notes

Line 1550 of `paper_arXiv.tex` omits the joint pole constraints and states
$D_{(X,Y)} = \{(\alpha, \beta) \in \mathbb{R}^2 : \alpha, \beta \in \mathbb{R} \setminus
\mathbb{Z}_0^-\}$, whereas the exact finiteness and partial-sum convergence region proved here is
$\{(\alpha, \beta) \in \mathbb{R}^2 : \alpha > -2/3, \beta > -1\}$ (with unconditional
summability for $\alpha > -2/3, \beta > -2/3$); additionally, lines 1543–1545 contain parameter
differences in the printed ${}_3F_2$ terms (see `Papers/arxiv_2307_14290/README.md`,
`## Formalization Notes`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2307_14290

/-! ### Example 6.3: Linear density $f(x, y) = x + y$ on $[0, 1]^2$ -/

section SquareLinearPdfExample

/-- Closed unit square $\mathcal{Q} = [0, 1]^2$ (Example 6.3). -/
def unitSquare : Set (ℝ × ℝ) :=
  Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

/-- Definitional expansion of `unitSquare`. -/
theorem unitSquare_def :
    unitSquare = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by rfl

/-- Open unit square $(0, 1)^2$. -/
def unitSquareInterior : Set (ℝ × ℝ) :=
  Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1

/-- Definitional expansion of `unitSquareInterior`. -/
theorem unitSquareInterior_def :
    unitSquareInterior = Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := by rfl

/-- Probability measure on $[0, 1]^2$ with density $f(x, y) = x + y$ (Example 6.3). -/
noncomputable def squareLinearPdfMeasure : Measure (ℝ × ℝ) :=
  volume.withDensity (unitSquare.indicator fun p ↦ ENNReal.ofReal (p.1 + p.2))

/-- Definitional expansion of `squareLinearPdfMeasure`. -/
theorem squareLinearPdfMeasure_def :
    squareLinearPdfMeasure =
      volume.withDensity (unitSquare.indicator fun p ↦ ENNReal.ofReal (p.1 + p.2)) := by rfl

private lemma integral_rect_add_coords {a b c d : ℝ} :
    ∫ u in a..b, ∫ v in c..d, (u + v) =
      (b - a) * (d - c) * ((a + b) / 2 + (c + d) / 2) := by
  have hinner : ∀ u : ℝ, ∫ v in c..d, (u + v) = u * (d - c) + (d ^ 2 - c ^ 2) / 2 := fun u ↦ by
    have hd : ∀ v ∈ Set.uIcc c d, HasDerivAt (fun t : ℝ ↦ u * t + t ^ 2 / 2) (u + v) v :=
      fun v _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ u * t + t ^ 2 / 2)
            (u * 1 + ((2 : ℕ) : ℝ) * v ^ (2 - 1) / 2) v :=
          ((hasDerivAt_id v).const_mul u).add ((hasDerivAt_pow 2 v).div_const 2)
        convert h1 using 1
        ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) c d)]
    ring
  simp_rw [hinner]
  have hd2 : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ ↦ (t ^ 2 / 2) * (d - c) + ((d ^ 2 - c ^ 2) / 2) * t)
        (u * (d - c) + (d ^ 2 - c ^ 2) / 2) u := fun u _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t ^ 2 / 2) * (d - c) + ((d ^ 2 - c ^ 2) / 2) * t)
        ((((2 : ℕ) : ℝ) * u ^ (2 - 1) / 2) * (d - c) + ((d ^ 2 - c ^ 2) / 2) * 1) u :=
      (((hasDerivAt_pow 2 u).div_const 2).mul_const (d - c)).add
        ((hasDerivAt_id u).const_mul ((d ^ 2 - c ^ 2) / 2))
    convert h1 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd2
    (Continuous.intervalIntegrable (by fun_prop) a b)]
  ring

private lemma squareLinearPdfMeasure_apply_Icc_prod {a b c d : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) (hc0 : 0 ≤ c) (hcd : c ≤ d) (hd1 : d ≤ 1) :
    squareLinearPdfMeasure (Set.Icc a b ×ˢ Set.Icc c d) =
      ENNReal.ofReal ((b - a) * (d - c) * ((a + b) / 2 + (c + d) / 2)) := by
  have hm : MeasurableSet (Set.Icc a b ×ˢ Set.Icc c d) := measurableSet_Icc.prod measurableSet_Icc
  rw [squareLinearPdfMeasure, withDensity_apply _ hm, ← lintegral_indicator hm]
  have hind : (Set.Icc a b ×ˢ Set.Icc c d).indicator
      (unitSquare.indicator fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.1 + p.2)) =
      (Set.Icc a b ×ˢ Set.Icc c d).indicator fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.1 + p.2) := by
    ext p
    by_cases hp : p ∈ Set.Icc a b ×ˢ Set.Icc c d
    · have hpQ : p ∈ unitSquare :=
        ⟨⟨ha0.trans hp.1.1, hp.1.2.trans hb1⟩, ⟨hc0.trans hp.2.1, hp.2.2.trans hd1⟩⟩
      simp only [hp, hpQ, Set.indicator_of_mem]
    · simp only [hp, not_false_eq_true, Set.indicator_of_notMem]
  have hint_cc : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 + p.2) (Set.Icc a b ×ˢ Set.Icc c d) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  rw [hind, lintegral_indicator hm,
    ← ofReal_integral_eq_lintegral_ofReal hint_cc
      (ae_restrict_of_forall_mem hm fun p hp ↦ by
        change (0 : ℝ) ≤ p.1 + p.2; linarith [ha0, hp.1.1, hc0, hp.2.1])]
  congr 1
  rw [Measure.volume_eq_prod, setIntegral_prod _ hint_cc]
  simp_rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le hcd,
    ← intervalIntegral.integral_of_le hab]
  exact integral_rect_add_coords

/-- `squareLinearPdfMeasure` is a probability measure. -/
scoped instance instIsProbabilityMeasureSquareLinearPdfMeasure :
    IsProbabilityMeasure squareLinearPdfMeasure := by
  constructor
  have huniv : squareLinearPdfMeasure Set.univ = squareLinearPdfMeasure unitSquare := by
    have hm_unit : MeasurableSet unitSquare := by
      rw [unitSquare_def]; exact measurableSet_Icc.prod measurableSet_Icc
    rw [squareLinearPdfMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      withDensity_apply _ hm_unit, ← lintegral_indicator hm_unit]
    congr 1
    ext p
    by_cases hp : p ∈ unitSquare
    · simp only [hp, Set.indicator_of_mem]
    · simp only [hp, not_false_eq_true, Set.indicator_of_notMem]
  rw [huniv, unitSquare_def, squareLinearPdfMeasure_apply_Icc_prod le_rfl zero_le_one le_rfl
    le_rfl zero_le_one le_rfl]
  norm_num

/-- On $(0, 1)^2$, the joint CDF of `squareLinearPdfMeasure` is
$F(x, y) = \frac{1}{2} xy(x + y)$ (Example 6.3). -/
theorem jointCdf_squareLinearPdfMeasure_of_mem_interior {p : ℝ × ℝ}
    (hp : p ∈ unitSquareInterior) :
    ProbabilityTheory.jointCdf squareLinearPdfMeasure p.1 p.2 =
      (1 / 2 : ℝ) * p.1 * p.2 * (p.1 + p.2) := by
  rw [ProbabilityTheory.jointCdf_def, measureReal_def, squareLinearPdfMeasure,
    withDensity_apply _ (measurableSet_Iic.prod measurableSet_Iic),
    ← lintegral_indicator (measurableSet_Iic.prod measurableSet_Iic)]
  have hind : (Set.Iic p.1 ×ˢ Set.Iic p.2).indicator
      (unitSquare.indicator fun q : ℝ × ℝ ↦ ENNReal.ofReal (q.1 + q.2)) =
      (Set.Icc 0 p.1 ×ˢ Set.Icc 0 p.2).indicator
        (unitSquare.indicator fun q : ℝ × ℝ ↦ ENNReal.ofReal (q.1 + q.2)) := by
    ext q
    by_cases hq1 : q ∈ Set.Iic p.1 ×ˢ Set.Iic p.2
    · by_cases hq2 : q ∈ unitSquare
      · have hq3 : q ∈ Set.Icc 0 p.1 ×ˢ Set.Icc 0 p.2 := ⟨⟨hq2.1.1, hq1.1⟩, ⟨hq2.2.1, hq1.2⟩⟩
        simp only [hq1, hq2, hq3, Set.indicator_of_mem]
      · have hq3 : q ∉ Set.Icc 0 p.1 ×ˢ Set.Icc 0 p.2 := fun h ↦
          hq2 ⟨⟨h.1.1, h.1.2.trans hp.1.2.le⟩, ⟨h.2.1, h.2.2.trans hp.2.2.le⟩⟩
        simp only [hq1, hq2, hq3, not_false_eq_true, Set.indicator_of_mem,
          Set.indicator_of_notMem]
    · have hq3 : q ∉ Set.Icc 0 p.1 ×ˢ Set.Icc 0 p.2 := fun h ↦ hq1 ⟨h.1.2, h.2.2⟩
      simp only [hq1, hq3, not_false_eq_true, Set.indicator_of_notMem]
  have hm_cc : MeasurableSet (Set.Icc 0 p.1 ×ˢ Set.Icc 0 p.2) :=
    measurableSet_Icc.prod measurableSet_Icc
  rw [hind, lintegral_indicator hm_cc, ← withDensity_apply _ hm_cc]
  change (squareLinearPdfMeasure (Set.Icc 0 p.1 ×ˢ Set.Icc 0 p.2)).toReal = _
  have hnn : 0 ≤ (p.1 - 0) * (p.2 - 0) * ((0 + p.1) / 2 + (0 + p.2) / 2) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hp.1.1.le) (sub_nonneg.mpr hp.2.1.le))
      (by linarith [hp.1.1, hp.2.1])
  rw [squareLinearPdfMeasure_apply_Icc_prod le_rfl hp.1.1.le hp.1.2.le
    le_rfl hp.2.1.le hp.2.2.le, ENNReal.toReal_ofReal hnn]
  ring

/-- On $(0, 1)^2$, the joint survival function of `squareLinearPdfMeasure` is
$\overline{F}(x, y) = \frac{1}{2} (1 - x)(1 - y)(x + y + 2)$ (Example 6.3). -/
theorem jointSurvival_squareLinearPdfMeasure_of_mem_interior {p : ℝ × ℝ}
    (hp : p ∈ unitSquareInterior) :
    ProbabilityTheory.jointSurvival squareLinearPdfMeasure p.1 p.2 =
      (1 / 2 : ℝ) * (1 - p.1) * (1 - p.2) * (p.1 + p.2 + 2) := by
  rw [ProbabilityTheory.jointSurvival_def, measureReal_def, squareLinearPdfMeasure,
    withDensity_apply _ (measurableSet_Ioi.prod measurableSet_Ioi),
    ← lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioi)]
  have hind : (Set.Ioi p.1 ×ˢ Set.Ioi p.2).indicator
      (unitSquare.indicator fun q : ℝ × ℝ ↦ ENNReal.ofReal (q.1 + q.2)) =
      (Set.Ioc p.1 1 ×ˢ Set.Ioc p.2 1).indicator
        fun q : ℝ × ℝ ↦ ENNReal.ofReal (q.1 + q.2) := by
    ext q
    by_cases hq1 : q ∈ Set.Ioi p.1 ×ˢ Set.Ioi p.2
    · by_cases hq2 : q ∈ unitSquare
      · have hq3 : q ∈ Set.Ioc p.1 1 ×ˢ Set.Ioc p.2 1 := ⟨⟨hq1.1, hq2.1.2⟩, ⟨hq1.2, hq2.2.2⟩⟩
        simp only [hq1, hq2, hq3, Set.indicator_of_mem]
      · have hq3 : q ∉ Set.Ioc p.1 1 ×ˢ Set.Ioc p.2 1 := fun h ↦
          hq2 ⟨⟨hp.1.1.le.trans h.1.1.le, h.1.2⟩, ⟨hp.2.1.le.trans h.2.1.le, h.2.2⟩⟩
        simp only [hq1, hq2, hq3, not_false_eq_true, Set.indicator_of_mem,
          Set.indicator_of_notMem]
    · have hq3 : q ∉ Set.Ioc p.1 1 ×ˢ Set.Ioc p.2 1 := fun h ↦ hq1 ⟨h.1.1, h.2.1⟩
      simp only [hq1, hq3, not_false_eq_true, Set.indicator_of_notMem]
  have hm_oc : MeasurableSet (Set.Ioc p.1 1 ×ˢ Set.Ioc p.2 1) :=
    measurableSet_Ioc.prod measurableSet_Ioc
  have hint_oc : IntegrableOn (fun q : ℝ × ℝ ↦ q.1 + q.2) (Set.Ioc p.1 1 ×ˢ Set.Ioc p.2 1) :=
    ((Continuous.continuousOn (by fun_prop)).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  rw [hind, lintegral_indicator hm_oc,
    ← ofReal_integral_eq_lintegral_ofReal hint_oc
      (ae_restrict_of_forall_mem hm_oc fun q hq ↦ by
        change (0 : ℝ) ≤ q.1 + q.2; linarith [hp.1.1, hq.1.1, hp.2.1, hq.2.1]),
    Measure.volume_eq_prod, setIntegral_prod _ hint_oc]
  simp_rw [← intervalIntegral.integral_of_le hp.2.2.le,
    ← intervalIntegral.integral_of_le hp.1.2.le, integral_rect_add_coords]
  have hnn : 0 ≤ (1 - p.1) * (1 - p.2) * ((p.1 + 1) / 2 + (p.2 + 1) / 2) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hp.1.2.le) (sub_nonneg.mpr hp.2.2.le))
      (by linarith [hp.1.1, hp.2.1])
  rw [ENNReal.toReal_ofReal hnn]
  ring

/-- Active bivariate support domain of `squareLinearPdfMeasure` is $(0, 1)^2$ (Example 6.3). -/
theorem bivariateSupportDomain_squareLinearPdfMeasure :
    bivariateSupportDomain squareLinearPdfMeasure = unitSquareInterior := by
  have hm_unit : MeasurableSet unitSquare := measurableSet_Icc.prod measurableSet_Icc
  ext p
  simp only [mem_bivariateSupportDomain_iff, unitSquareInterior, Set.mem_prod, Set.mem_Ioo]
  constructor
  · rintro ⟨hc, hs⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · by_contra hle
      have hp1 : p.1 ≤ 0 := not_lt.mp hle
      have hnull : volume ((Set.Iic p.1 ×ˢ Set.Iic p.2) ∩ unitSquare) = 0 := by
        refine measure_mono_null (t := {(0 : ℝ)} ×ˢ (Set.univ : Set ℝ)) (fun q hq ↦ ?_) ?_
        · simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Iic, unitSquare,
            Set.mem_Icc] at hq
          exact ⟨le_antisymm (hq.1.1.trans hp1) hq.2.1.1, Set.mem_univ _⟩
        · rw [Measure.volume_eq_prod, Measure.prod_prod]; simp
      have hc0 : ProbabilityTheory.jointCdf squareLinearPdfMeasure p.1 p.2 = 0 := by
        rw [ProbabilityTheory.jointCdf_def, measureReal_def, squareLinearPdfMeasure,
          withDensity_apply _ (measurableSet_Iic.prod measurableSet_Iic),
          ← lintegral_indicator (measurableSet_Iic.prod measurableSet_Iic)]
        have hle_ind : (Set.Iic p.1 ×ˢ Set.Iic p.2).indicator
            (unitSquare.indicator fun q : ℝ × ℝ ↦ ENNReal.ofReal (q.1 + q.2)) ≤
            ((Set.Iic p.1 ×ˢ Set.Iic p.2) ∩ unitSquare).indicator fun _ ↦ (2 : ℝ≥0∞) := by
          intro q
          by_cases h1 : q ∈ Set.Iic p.1 ×ˢ Set.Iic p.2
          · by_cases h2 : q ∈ unitSquare
            · simp only [Set.mem_inter_iff, h1, h2, and_self, Set.indicator_of_mem]
              rw [← ENNReal.ofReal_ofNat]
              exact ENNReal.ofReal_le_ofReal (by linarith [h2.1.2, h2.2.2])
            · simp only [Set.mem_inter_iff, h1, h2, and_false, not_false_eq_true,
                Set.indicator_of_mem, Set.indicator_of_notMem, le_refl]
          · simp only [Set.mem_inter_iff, h1, false_and, not_false_eq_true,
              Set.indicator_of_notMem, le_refl]
        have hzero : ∫⁻ q, (Set.Iic p.1 ×ˢ Set.Iic p.2).indicator
            (unitSquare.indicator fun q : ℝ × ℝ ↦ ENNReal.ofReal (q.1 + q.2)) q = 0 :=
          le_antisymm ((lintegral_mono hle_ind).trans (by
            rw [lintegral_indicator_const
              ((measurableSet_Iic.prod measurableSet_Iic).inter hm_unit), hnull, mul_zero])) zero_le
        rw [hzero, ENNReal.toReal_zero]
      linarith
    · by_contra hge
      have hp1 : 1 ≤ p.1 := not_lt.mp hge
      have hemp : (Set.Ioi p.1 ×ˢ Set.Ioi p.2) ∩ unitSquare = ∅ :=
        Set.eq_empty_of_forall_notMem fun q hq ↦ by
          simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioi, unitSquare, Set.mem_Icc] at hq
          linarith [hq.1.1, hq.2.1.2, hp1]
      have hs0 : ProbabilityTheory.jointSurvival squareLinearPdfMeasure p.1 p.2 = 0 := by
        rw [ProbabilityTheory.jointSurvival_def, measureReal_def, squareLinearPdfMeasure,
          withDensity_apply _ (measurableSet_Ioi.prod measurableSet_Ioi),
          ← lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioi)]
        have hind : ∀ q : ℝ × ℝ, (Set.Ioi p.1 ×ˢ Set.Ioi p.2).indicator
            (unitSquare.indicator fun q : ℝ × ℝ ↦ ENNReal.ofReal (q.1 + q.2)) q = 0 := by
          intro q
          by_cases h1 : q ∈ Set.Ioi p.1 ×ˢ Set.Ioi p.2
          · by_cases h2 : q ∈ unitSquare
            · exfalso; exact Set.notMem_empty q (hemp ▸ Set.mem_inter h1 h2)
            · simp only [h1, h2, not_false_eq_true, Set.indicator_of_mem, Set.indicator_of_notMem]
          · simp only [h1, not_false_eq_true, Set.indicator_of_notMem]
        simp [hind]
      linarith
    · by_contra hle
      have hp2 : p.2 ≤ 0 := not_lt.mp hle
      have hnull : volume ((Set.Iic p.1 ×ˢ Set.Iic p.2) ∩ unitSquare) = 0 := by
        refine measure_mono_null (t := (Set.univ : Set ℝ) ×ˢ {(0 : ℝ)}) (fun q hq ↦ ?_) ?_
        · simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Iic, unitSquare,
            Set.mem_Icc] at hq
          exact ⟨Set.mem_univ _, le_antisymm (hq.1.2.trans hp2) hq.2.2.1⟩
        · rw [Measure.volume_eq_prod, Measure.prod_prod]; simp
      have hc0 : ProbabilityTheory.jointCdf squareLinearPdfMeasure p.1 p.2 = 0 := by
        rw [ProbabilityTheory.jointCdf_def, measureReal_def, squareLinearPdfMeasure,
          withDensity_apply _ (measurableSet_Iic.prod measurableSet_Iic),
          ← lintegral_indicator (measurableSet_Iic.prod measurableSet_Iic)]
        have hle_ind : (Set.Iic p.1 ×ˢ Set.Iic p.2).indicator
            (unitSquare.indicator fun q : ℝ × ℝ ↦ ENNReal.ofReal (q.1 + q.2)) ≤
            ((Set.Iic p.1 ×ˢ Set.Iic p.2) ∩ unitSquare).indicator fun _ ↦ (2 : ℝ≥0∞) := by
          intro q
          by_cases h1 : q ∈ Set.Iic p.1 ×ˢ Set.Iic p.2
          · by_cases h2 : q ∈ unitSquare
            · simp only [Set.mem_inter_iff, h1, h2, and_self, Set.indicator_of_mem]
              rw [← ENNReal.ofReal_ofNat]
              exact ENNReal.ofReal_le_ofReal (by linarith [h2.1.2, h2.2.2])
            · simp only [Set.mem_inter_iff, h1, h2, and_false, not_false_eq_true,
                Set.indicator_of_mem, Set.indicator_of_notMem, le_refl]
          · simp only [Set.mem_inter_iff, h1, false_and, not_false_eq_true,
              Set.indicator_of_notMem, le_refl]
        have hzero : ∫⁻ q, (Set.Iic p.1 ×ˢ Set.Iic p.2).indicator
            (unitSquare.indicator fun q : ℝ × ℝ ↦ ENNReal.ofReal (q.1 + q.2)) q = 0 :=
          le_antisymm ((lintegral_mono hle_ind).trans (by
            rw [lintegral_indicator_const
              ((measurableSet_Iic.prod measurableSet_Iic).inter hm_unit), hnull, mul_zero])) zero_le
        rw [hzero, ENNReal.toReal_zero]
      linarith
    · by_contra hge
      have hp2 : 1 ≤ p.2 := not_lt.mp hge
      have hemp : (Set.Ioi p.1 ×ˢ Set.Ioi p.2) ∩ unitSquare = ∅ :=
        Set.eq_empty_of_forall_notMem fun q hq ↦ by
          simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioi, unitSquare, Set.mem_Icc] at hq
          linarith [hq.1.2, hq.2.2.2, hp2]
      have hs0 : ProbabilityTheory.jointSurvival squareLinearPdfMeasure p.1 p.2 = 0 := by
        rw [ProbabilityTheory.jointSurvival_def, measureReal_def, squareLinearPdfMeasure,
          withDensity_apply _ (measurableSet_Ioi.prod measurableSet_Ioi),
          ← lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioi)]
        have hind : ∀ q : ℝ × ℝ, (Set.Ioi p.1 ×ˢ Set.Ioi p.2).indicator
            (unitSquare.indicator fun q : ℝ × ℝ ↦ ENNReal.ofReal (q.1 + q.2)) q = 0 := by
          intro q
          by_cases h1 : q ∈ Set.Ioi p.1 ×ˢ Set.Ioi p.2
          · by_cases h2 : q ∈ unitSquare
            · exfalso; exact Set.notMem_empty q (hemp ▸ Set.mem_inter h1 h2)
            · simp only [h1, h2, not_false_eq_true, Set.indicator_of_mem, Set.indicator_of_notMem]
          · simp only [h1, not_false_eq_true, Set.indicator_of_notMem]
        simp [hind]
      linarith
  · rintro ⟨hp1, hp2⟩
    have hp : p ∈ unitSquareInterior := ⟨hp1, hp2⟩
    rw [jointCdf_squareLinearPdfMeasure_of_mem_interior hp,
      jointSurvival_squareLinearPdfMeasure_of_mem_interior hp]
    exact ⟨mul_pos (mul_pos (mul_pos (by norm_num) hp1.1) hp2.1) (by linarith [hp1.1, hp2.1]),
      mul_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hp1.2))
        (sub_pos.mpr hp2.2)) (by linarith [hp1.1, hp2.1])⟩

private lemma squareLinearPdf_integrand_eq {α β : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ unitSquareInterior) :
    ProbabilityTheory.jointCdf squareLinearPdfMeasure p.1 p.2 ^ α *
        ProbabilityTheory.jointSurvival squareLinearPdfMeasure p.1 p.2 ^ β =
      (1 / 2 : ℝ) ^ (α + β) * (p.1 * p.2 * (p.1 + p.2)) ^ α *
        ((1 - p.1) * (1 - p.2)) ^ β * (p.1 + p.2 + 2) ^ β := by
  have h12nn : 0 ≤ (1 - p.1) * (1 - p.2) :=
    mul_nonneg (sub_nonneg.mpr hp.1.2.le) (sub_nonneg.mpr hp.2.2.le)
  rw [jointCdf_squareLinearPdfMeasure_of_mem_interior hp,
    jointSurvival_squareLinearPdfMeasure_of_mem_interior hp,
    mul_assoc (1 / 2 : ℝ), mul_assoc (1 / 2 : ℝ),
    Real.mul_rpow (by norm_num) (mul_nonneg (mul_nonneg hp.1.1.le hp.2.1.le)
      (by linarith [hp.1.1, hp.2.1])),
    mul_assoc (1 / 2 : ℝ), mul_assoc (1 / 2 : ℝ),
    Real.mul_rpow (by norm_num) (mul_nonneg h12nn (by linarith [hp.1.1, hp.2.1])),
    Real.mul_rpow h12nn (by linarith [hp.1.1, hp.2.1]),
    Real.rpow_add (by norm_num)]
  ring

/-- Base evaluation $G_{(X,Y)}(0, 0) = 1$ for `squareLinearPdfMeasure`. -/
theorem bivariateCigf_squareLinearPdfMeasure_zero_zero :
    bivariateCigf squareLinearPdfMeasure 0 0 = 1 := by
  rw [bivariateCigf_def, bivariateSupportDomain_squareLinearPdfMeasure, unitSquareInterior]
  simp only [Real.rpow_zero, mul_one, setIntegral_const, Measure.real, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Ioo, sub_zero, smul_eq_mul]
  norm_num

/-- Exact finiteness domain of `squareLinearPdfMeasure`:
$D_{(X,Y)} = \{(\alpha, \beta) \in \mathbb{R}^2 : \alpha > -\frac{2}{3}, \beta > -1\}$
(Example 6.3). -/
theorem bivariateCigfDomain_squareLinearPdfMeasure :
    bivariateCigfDomain squareLinearPdfMeasure =
      {q : ℝ × ℝ | -(2 / 3 : ℝ) < q.1 ∧ -1 < q.2} := by
  ext ⟨α, β⟩
  simp only [mem_bivariateCigfDomain_iff, Set.mem_ofPred_eq,
    bivariateSupportDomain_squareLinearPdfMeasure]
  constructor
  · intro hint
    have hint_rw : IntegrableOn
        (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) ^ (α + β) * (p.1 * p.2 * (p.1 + p.2)) ^ α *
          ((1 - p.1) * (1 - p.2)) ^ β * (p.1 + p.2 + 2) ^ β) unitSquareInterior :=
      hint.congr_fun (fun _ hp ↦ squareLinearPdf_integrand_eq hp)
        (measurableSet_Ioo.prod measurableSet_Ioo)
    have hβ : -1 < β := by
      let Ψ : ℝ × ℝ → ℝ := unitSquareInterior.indicator fun p ↦
        (1 / 2 : ℝ) ^ (α + β) * (p.1 * p.2 * (p.1 + p.2)) ^ α *
          ((1 - p.1) * (1 - p.2)) ^ β * (p.1 + p.2 + 2) ^ β
      have hΨ_int : Integrable Ψ (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        dsimp only [Ψ, unitSquareInterior]
        rw [integrable_indicator_iff (measurableSet_Ioo.prod measurableSet_Ioo)]
        exact hint_rw
      obtain ⟨hae, _⟩ := (integrable_prod_iff hΨ_int.aestronglyMeasurable).mp hΨ_int
      have hex : ∃ x ∈ Set.Ioo (0 : ℝ) 1, Integrable (fun y ↦ Ψ (x, y)) volume := by
        by_contra hall
        push Not at hall
        have hsub : Set.Ioo (0 : ℝ) 1 ⊆ {x : ℝ | ¬ Integrable (fun y ↦ Ψ (x, y)) volume} :=
          fun x hx ↦ hall x hx
        have h0 := measure_mono_null hsub (ae_iff.mp hae)
        simp at h0
      rcases hex with ⟨x, hx, hint_x⟩
      have hint_half : IntegrableOn (fun y : ℝ ↦ (1 - y) ^ β) (Set.Ioo (1 / 2 : ℝ) 1) := by
        have hsub : Set.Ioo (1 / 2 : ℝ) 1 ⊆ Set.Ioo (0 : ℝ) 1 :=
          Set.Ioo_subset_Ioo (by norm_num) le_rfl
        have h_on_ioo : IntegrableOn (fun y : ℝ ↦ Ψ (x, y)) (Set.Ioo (1 / 2 : ℝ) 1) :=
          hint_x.integrableOn.mono_set hsub
        let c_lo : ℝ := (1 / 2 : ℝ) ^ (α + β) *
          min ((x * (1 / 2) * x) ^ α) ((x * 1 * (x + 1)) ^ α) *
          (1 - x) ^ β * min ((2 : ℝ) ^ β) ((4 : ℝ) ^ β)
        have hc_lo : 0 < c_lo := by
          dsimp [c_lo]
          refine mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) ?_)
            (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _)) ?_
          · exact lt_min
              (Real.rpow_pos_of_pos (mul_pos (mul_pos hx.1 (by norm_num)) hx.1) _)
              (Real.rpow_pos_of_pos (mul_pos (mul_pos hx.1 one_pos) (by linarith [hx.1])) _)
          · exact lt_min (Real.rpow_pos_of_pos (by norm_num) _)
              (Real.rpow_pos_of_pos (by norm_num) _)
        have hm_pow : AEStronglyMeasurable (fun y : ℝ ↦ (1 - y) ^ β)
            (volume.restrict (Set.Ioo (1 / 2 : ℝ) 1)) :=
          ((measurable_const.sub measurable_id).pow_const β).aemeasurable.aestronglyMeasurable
        refine (h_on_ioo.const_mul c_lo⁻¹).mono' hm_pow ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        have hy01 : y ∈ Set.Ioo (0 : ℝ) 1 := hsub hy
        have hp : (x, y) ∈ unitSquareInterior := ⟨hx, hy01⟩
        simp only [Ψ, hp, Set.indicator_of_mem, Real.norm_eq_abs,
          abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hy.2) β)]
        rw [inv_mul_eq_div, le_div_iff₀ hc_lo]
        have hpos_m : 0 < x * (1 / 2) * x := mul_pos (mul_pos hx.1 (by norm_num)) hx.1
        have hpos_xy : 0 < x * y * (x + y) :=
          mul_pos (mul_pos hx.1 hy01.1) (add_pos hx.1 hy01.1)
        have hle_lo : x * (1 / 2) * x ≤ x * y * (x + y) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hy.1.le hx.1.le)
            (le_add_of_nonneg_right hy01.1.le) hx.1.le (mul_nonneg hx.1.le hy01.1.le)
        have hle_hi : x * y * (x + y) ≤ x * 1 * (x + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hy01.2.le hx.1.le)
            (by linarith [hy01.2]) (add_pos hx.1 hy01.1).le
            (mul_nonneg hx.1.le zero_le_one)
        have h1 : min ((x * (1 / 2) * x) ^ α) ((x * 1 * (x + 1)) ^ α) ≤
            (x * y * (x + y)) ^ α := by
          rcases le_or_gt 0 α with hα0 | hα0
          · exact (min_le_left _ _).trans (Real.rpow_le_rpow hpos_m.le hle_lo hα0)
          · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos hpos_xy hle_hi hα0.le)
        have h2 : min ((2 : ℝ) ^ β) ((4 : ℝ) ^ β) ≤ (x + y + 2) ^ β := by
          rcases le_or_gt 0 β with hβ0 | hβ0
          · exact (min_le_left _ _).trans (Real.rpow_le_rpow (by norm_num)
              (by linarith [hx.1, hy.1]) hβ0)
          · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos
              (by linarith [hx.1, hy.1]) (by linarith [hx.2, hy.2]) hβ0.le)
        have h1x_nn : 0 ≤ (1 - x) ^ β := Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _
        have h1y_nn : 0 ≤ (1 - y) ^ β := Real.rpow_nonneg (sub_nonneg.mpr hy.2.le) _
        have hhalf_nn : 0 ≤ (1 / 2 : ℝ) ^ (α + β) := Real.rpow_nonneg (by norm_num) _
        have hmin1_nn : 0 ≤ min ((x * (1 / 2) * x) ^ α) ((x * 1 * (x + 1)) ^ α) :=
          le_trans (le_min (Real.rpow_nonneg hpos_m.le _)
            (Real.rpow_nonneg (mul_nonneg (mul_nonneg hx.1.le zero_le_one)
              (by linarith [hx.1])) _)) le_rfl
        have hmin2_nn : 0 ≤ min ((2 : ℝ) ^ β) ((4 : ℝ) ^ β) :=
          le_min (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by norm_num) _)
        rw [Real.mul_rpow (sub_nonneg.mpr hx.2.le) (sub_nonneg.mpr hy.2.le)]
        calc (1 - y) ^ β * c_lo
            = (1 / 2 : ℝ) ^ (α + β) * min ((x * (1 / 2) * x) ^ α) ((x * 1 * (x + 1)) ^ α) *
                (1 - x) ^ β * min ((2 : ℝ) ^ β) ((4 : ℝ) ^ β) * (1 - y) ^ β := by
              dsimp [c_lo]; ring
          _ ≤ (1 / 2 : ℝ) ^ (α + β) * (x * y * (x + y)) ^ α * (1 - x) ^ β *
                (x + y + 2) ^ β * (1 - y) ^ β := by
              refine mul_le_mul_of_nonneg_right ?_ h1y_nn
              refine mul_le_mul ?_ h2 hmin2_nn
                (mul_nonneg (mul_nonneg hhalf_nn (Real.rpow_nonneg hpos_xy.le α)) h1x_nn)
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hhalf_nn) h1x_nn
          _ = (1 / 2 : ℝ) ^ (α + β) * (x * y * (x + y)) ^ α *
                ((1 - x) ^ β * (1 - y) ^ β) * (x + y + 2) ^ β := by ring
      have hint_left : IntegrableOn (fun y : ℝ ↦ (1 - y) ^ β) (Set.Ioc (0 : ℝ) (1 / 2)) := by
        refine ((ContinuousOn.rpow_const (Continuous.continuousOn (by fun_prop))
          fun y hy ↦ Or.inl (sub_ne_zero.mpr (by linarith [hy.2]))).integrableOn_compact
          isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
      have hint_01 : IntegrableOn (fun y : ℝ ↦ y ^ ((1 : ℝ) - 1) * (1 - y) ^ ((β + 1) - 1))
          (Set.Ioo (0 : ℝ) 1) := by
        have hunion : Set.Ioo (0 : ℝ) 1 = Set.Ioc (0 : ℝ) (1 / 2) ∪ Set.Ioo (1 / 2) 1 := by
          ext y; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Ioc]; constructor
          · intro hy; rcases le_or_gt y (1 / 2) with h | h
            · exact Or.inl ⟨hy.1, h⟩
            · exact Or.inr ⟨h, hy.2⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
        rw [hunion]
        refine (hint_left.union hint_half).congr_fun
          (fun y _ ↦ by simp only [sub_self, Real.rpow_zero, one_mul, add_sub_cancel_right])
          (measurableSet_Ioc.union measurableSet_Ioo)
      have hres := TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mp hint_01
      linarith [hres.2]
    have hα : -(2 / 3 : ℝ) < α := by
      by_contra hle
      have hα_le : α ≤ -(2 / 3 : ℝ) := not_lt.mp hle
      have hα_neg : α < 0 := by linarith
      let Q : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) (1 / 2) ×ˢ Set.Ioo (0 : ℝ) (1 / 2)
      have hQ_sub : Q ⊆ unitSquareInterior :=
        Set.prod_mono (Set.Ioo_subset_Ioo le_rfl (by norm_num))
          (Set.Ioo_subset_Ioo le_rfl (by norm_num))
      have hint_Q := hint_rw.mono_set hQ_sub
      let c_lo : ℝ := (1 / 2 : ℝ) ^ (α + β) * (4 : ℝ) ^ (-α) *
        min ((1 / 2 : ℝ) ^ β) ((3 : ℝ) ^ β)
      have hc_lo : 0 < c_lo := by
        dsimp [c_lo]
        exact mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
          (Real.rpow_pos_of_pos (by norm_num) _))
          (lt_min (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _))
      have hint_sum_pow : IntegrableOn (fun p : ℝ × ℝ ↦ (p.1 + p.2) ^ (3 * α)) Q := by
        have hm_sum : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (p.1 + p.2) ^ (3 * α))
            (volume.restrict Q) :=
          ((measurable_fst.add measurable_snd).pow_const
            (3 * α)).aemeasurable.aestronglyMeasurable
        refine (hint_Q.const_mul c_lo⁻¹).mono' hm_sum ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
        have hpos_s : 0 < p.1 + p.2 := add_pos hp.1.1 hp.2.1
        rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hpos_s _),
          inv_mul_eq_div, le_div_iff₀ hc_lo]
        have hxy_le : p.1 * p.2 * (p.1 + p.2) ≤ (p.1 + p.2) ^ 3 / 4 := by
          have hsq : 0 ≤ (p.1 - p.2) ^ 2 := sq_nonneg _
          nlinarith
        have hpow1 : (4 : ℝ) ^ (-α) * (p.1 + p.2) ^ (3 * α) ≤
            (p.1 * p.2 * (p.1 + p.2)) ^ α := by
          have hpos_m : 0 < p.1 * p.2 * (p.1 + p.2) :=
            mul_pos (mul_pos hp.1.1 hp.2.1) hpos_s
          have hr1 : ((p.1 + p.2) ^ 3 / 4) ^ α ≤ (p.1 * p.2 * (p.1 + p.2)) ^ α :=
            Real.rpow_le_rpow_of_nonpos hpos_m hxy_le hα_neg.le
          have hr2 : ((p.1 + p.2) ^ 3 / 4) ^ α = (4 : ℝ) ^ (-α) * (p.1 + p.2) ^ (3 * α) := by
            rw [div_eq_mul_inv, Real.mul_rpow (pow_nonneg hpos_s.le 3) (by norm_num),
              ← Real.rpow_natCast (p.1 + p.2) 3, ← Real.rpow_mul hpos_s.le,
              Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
            push_cast; ring
          exact hr2 ▸ hr1
        have h1x_nn : 0 ≤ 1 - p.1 := sub_nonneg.mpr (by linarith [hp.1.2])
        have h1y_nn : 0 ≤ 1 - p.2 := sub_nonneg.mpr (by linarith [hp.2.2])
        have h12_lo : (1 / 4 : ℝ) ≤ (1 - p.1) * (1 - p.2) := by
          nlinarith [hp.1.2, hp.2.2]
        have h12_hi : (1 - p.1) * (1 - p.2) ≤ 1 := by
          nlinarith [hp.1.1, hp.2.1, hp.1.2, hp.2.2]
        have hprod_lo : (1 / 2 : ℝ) ≤ (1 - p.1) * (1 - p.2) * (p.1 + p.2 + 2) := by
          calc (1 / 2 : ℝ) = (1 / 4 : ℝ) * 2 := by norm_num
            _ ≤ (1 - p.1) * (1 - p.2) * (p.1 + p.2 + 2) :=
                mul_le_mul h12_lo (by linarith [hp.1.1, hp.2.1]) (by norm_num)
                  (mul_nonneg h1x_nn h1y_nn)
        have hprod_hi : (1 - p.1) * (1 - p.2) * (p.1 + p.2 + 2) ≤ 3 := by
          calc (1 - p.1) * (1 - p.2) * (p.1 + p.2 + 2)
              ≤ 1 * 3 :=
                mul_le_mul h12_hi (by linarith [hp.1.2, hp.2.2]) (by linarith [hp.1.1, hp.2.1])
                  zero_le_one
            _ = 3 := one_mul 3
        have hpow2 : min ((1 / 2 : ℝ) ^ β) ((3 : ℝ) ^ β) ≤
            ((1 - p.1) * (1 - p.2)) ^ β * (p.1 + p.2 + 2) ^ β := by
          rw [← Real.mul_rpow (mul_nonneg h1x_nn h1y_nn) (by linarith [hp.1.1, hp.2.1])]
          rcases le_or_gt 0 β with hβ0 | hβ0
          · exact (min_le_left _ _).trans (Real.rpow_le_rpow (by norm_num) hprod_lo hβ0)
          · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos
              (lt_of_lt_of_le (by norm_num) hprod_lo) hprod_hi hβ0.le)
        have hhalf_nn : 0 ≤ (1 / 2 : ℝ) ^ (α + β) := Real.rpow_nonneg (by norm_num) _
        have hmin_nn : 0 ≤ min ((1 / 2 : ℝ) ^ β) ((3 : ℝ) ^ β) :=
          le_min (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by norm_num) _)
        have h4_nn : 0 ≤ (4 : ℝ) ^ (-α) * (p.1 + p.2) ^ (3 * α) :=
          mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hpos_s.le _)
        calc (p.1 + p.2) ^ (3 * α) * c_lo
            = (1 / 2 : ℝ) ^ (α + β) * ((4 : ℝ) ^ (-α) * (p.1 + p.2) ^ (3 * α)) *
                min ((1 / 2 : ℝ) ^ β) ((3 : ℝ) ^ β) := by
              dsimp [c_lo]; ring
          _ ≤ (1 / 2 : ℝ) ^ (α + β) * (p.1 * p.2 * (p.1 + p.2)) ^ α *
                (((1 - p.1) * (1 - p.2)) ^ β * (p.1 + p.2 + 2) ^ β) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hpow1 hhalf_nn) hpow2 hmin_nn
                (mul_nonneg hhalf_nn (h4_nn.trans hpow1))
          _ = (1 / 2 : ℝ) ^ (α + β) * (p.1 * p.2 * (p.1 + p.2)) ^ α *
                ((1 - p.1) * (1 - p.2)) ^ β * (p.1 + p.2 + 2) ^ β := by ring
      let Θ : ℝ × ℝ → ℝ := Q.indicator fun p ↦ (p.1 + p.2) ^ (3 * α)
      have hΘ_int : Integrable Θ (volume.prod volume) := by
        rw [← Measure.volume_eq_prod, integrable_indicator_iff
          (measurableSet_Ioo.prod measurableSet_Ioo)]
        exact hint_sum_pow
      obtain ⟨_, hint_outer⟩ := (integrable_prod_iff hΘ_int.aestronglyMeasurable).mp hΘ_int
      have hint_x : IntegrableOn (fun x : ℝ ↦ x ^ (3 * α + 1)) (Set.Ioo (0 : ℝ) (1 / 2)) := by
        have hm_x : AEStronglyMeasurable (fun x : ℝ ↦ x ^ (3 * α + 1))
            (volume.restrict (Set.Ioo (0 : ℝ) (1 / 2))) :=
          (measurable_id.pow_const (3 * α + 1)).aemeasurable.aestronglyMeasurable
        refine (hint_outer.integrableOn (s := Set.Ioo (0 : ℝ) (1 / 2)).const_mul
          ((2 : ℝ) ^ (3 * α))⁻¹).mono' hm_x ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx.1 _),
          inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
        have hnorm_y : (fun y : ℝ ↦ ‖Θ (x, y)‖) = fun y : ℝ ↦ Θ (x, y) := funext fun y ↦ by
          by_cases hy : (x, y) ∈ Q
          · have hxy_nn : 0 ≤ x + y := by linarith [hy.1.1, hy.2.1]
            simp only [Θ, hy, Set.indicator_of_mem, Real.norm_eq_abs,
              abs_of_nonneg (Real.rpow_nonneg hxy_nn (3 * α))]
          · simp only [Θ, hy, not_false_eq_true, Set.indicator_of_notMem, norm_zero]
        rw [hnorm_y]
        have hslice_eq : (fun y : ℝ ↦ Θ (x, y)) =
            (Set.Ioo (0 : ℝ) (1 / 2)).indicator fun y : ℝ ↦ (x + y) ^ (3 * α) := by
          ext y
          by_cases hy : y ∈ Set.Ioo (0 : ℝ) (1 / 2)
          · have hp : (x, y) ∈ Q := ⟨hx, hy⟩
            simp only [Θ, hp, hy, Set.indicator_of_mem]
          · have hp : (x, y) ∉ Q := fun h ↦ hy h.2
            simp only [Θ, hp, hy, not_false_eq_true, Set.indicator_of_notMem]
        rw [hslice_eq, integral_indicator measurableSet_Ioo]
        have hsub_x : Set.Ioo (0 : ℝ) x ⊆ Set.Ioo (0 : ℝ) (1 / 2) :=
          Set.Ioo_subset_Ioo le_rfl hx.2.le
        have hinner_int : IntegrableOn (fun y : ℝ ↦ (x + y) ^ (3 * α))
            (Set.Ioo (0 : ℝ) (1 / 2)) := by
          have hm_xy : AEStronglyMeasurable (fun y : ℝ ↦ (x + y) ^ (3 * α))
              (volume.restrict (Set.Ioo (0 : ℝ) (1 / 2))) :=
            ((measurable_const.add measurable_id).pow_const
              (3 * α)).aemeasurable.aestronglyMeasurable
          refine (integrableOn_const (C := x ^ (3 * α))
            (hs := measure_Ioo_lt_top.ne)).mono' hm_xy ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
          rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (add_pos hx.1 hy.1) _)]
          exact Real.rpow_le_rpow_of_nonpos hx.1 (by linarith [hy.1]) (by linarith)
        calc x ^ (3 * α + 1) * (2 : ℝ) ^ (3 * α)
            = ∫ _ in Set.Ioo (0 : ℝ) x, (2 * x) ^ (3 * α) := by
              rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
                ENNReal.toReal_ofReal hx.1.le, smul_eq_mul,
                Real.mul_rpow (by norm_num) hx.1.le,
                Real.rpow_add hx.1, Real.rpow_one]
              ring
          _ ≤ ∫ y in Set.Ioo (0 : ℝ) x, (x + y) ^ (3 * α) := by
              refine setIntegral_mono_on
                (integrableOn_const (hs := measure_Ioo_lt_top.ne))
                (hinner_int.mono_set hsub_x) measurableSet_Ioo fun y hy ↦ ?_
              exact Real.rpow_le_rpow_of_nonpos (add_pos hx.1 hy.1) (by linarith [hy.2])
                (by linarith)
          _ ≤ ∫ y in Set.Ioo (0 : ℝ) (1 / 2), (x + y) ^ (3 * α) :=
              setIntegral_mono_set hinner_int
                (ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦ by
                  change (0 : ℝ) ≤ (x + y) ^ (3 * α)
                  exact Real.rpow_nonneg (by linarith [hx.1, hy.1]) _)
                (Filter.Eventually.of_forall hsub_x)
      have hint_x2 : IntegrableOn (fun x : ℝ ↦ x ^ (3 * α + 1)) (Set.Ico (1 / 2 : ℝ) 1) :=
        ((ContinuousOn.rpow_const (Continuous.continuousOn (by fun_prop)) fun x hx ↦
          Or.inl (by linarith [hx.1])).integrableOn_compact isCompact_Icc).mono_set
          Set.Ico_subset_Icc_self
      have hint_01 : IntegrableOn (fun x : ℝ ↦ x ^ ((3 * α + 2) - 1) * (1 - x) ^ ((1 : ℝ) - 1))
          (Set.Ioo (0 : ℝ) 1) := by
        have hunion : Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) (1 / 2) ∪ Set.Ico (1 / 2) 1 := by
          ext x; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Ico]; constructor
          · intro hx; rcases lt_or_ge x (1 / 2) with h | h
            · exact Or.inl ⟨hx.1, h⟩
            · exact Or.inr ⟨h, hx.2⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
        rw [hunion]
        refine (hint_x.union hint_x2).congr_fun (fun x _ ↦ by
            simp only [sub_self, Real.rpow_zero, mul_one]; ring_nf)
          (measurableSet_Ioo.union measurableSet_Ico)
      have hres := TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mp hint_01
      linarith [hres.1]
    exact ⟨hα, hβ⟩
  · rintro ⟨hα, hβ⟩
    let α' : ℝ := min α (3 * α / 2)
    have hα' : -1 < α' := lt_min (by linarith) (by linarith)
    let C : ℝ := (1 / 2 : ℝ) ^ (α + β) * max ((1 : ℝ) ^ α) ((2 : ℝ) ^ α) *
      max ((2 : ℝ) ^ β) ((4 : ℝ) ^ β)
    have hint_prod : IntegrableOn
        (fun p : ℝ × ℝ ↦ C * ((p.1 ^ ((α' + 1) - 1) * (1 - p.1) ^ ((β + 1) - 1)) *
          (p.2 ^ ((α' + 1) - 1) * (1 - p.2) ^ ((β + 1) - 1))))
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
      have h1d : IntegrableOn (fun t : ℝ ↦ t ^ ((α' + 1) - 1) * (1 - t) ^ ((β + 1) - 1))
          (Set.Ioo (0 : ℝ) 1) :=
        TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨by linarith, by linarith⟩
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact (h1d.mul_prod h1d).const_mul C
    have hm_dom : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ ProbabilityTheory.jointCdf squareLinearPdfMeasure p.1 p.2 ^ α *
          ProbabilityTheory.jointSurvival squareLinearPdfMeasure p.1 p.2 ^ β)
        (volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)) :=
      (((measurable_jointCdf squareLinearPdfMeasure).pow_const α).mul
        ((measurable_jointSurvival squareLinearPdfMeasure).pow_const β)).aestronglyMeasurable
        |>.restrict
    refine hint_prod.mono' hm_dom ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    have hp_int : p ∈ unitSquareInterior := hp
    have hpos_m : 0 < ProbabilityTheory.jointCdf squareLinearPdfMeasure p.1 p.2 ^ α *
        ProbabilityTheory.jointSurvival squareLinearPdfMeasure p.1 p.2 ^ β := by
      rw [jointCdf_squareLinearPdfMeasure_of_mem_interior hp_int,
        jointSurvival_squareLinearPdfMeasure_of_mem_interior hp_int]
      exact mul_pos
        (Real.rpow_pos_of_pos (mul_pos (mul_pos (mul_pos (by norm_num) hp.1.1) hp.2.1)
          (add_pos hp.1.1 hp.2.1)) _)
        (Real.rpow_pos_of_pos (mul_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hp.1.2))
          (sub_pos.mpr hp.2.2)) (by linarith [hp.1.1, hp.2.1])) _)
    rw [Real.norm_of_nonneg hpos_m.le, squareLinearPdf_integrand_eq hp_int]
    have hx_sub : p.1 ^ ((α' + 1) - 1) = p.1 ^ α' := by simp only [add_sub_cancel_right]
    have hy_sub : p.2 ^ ((α' + 1) - 1) = p.2 ^ α' := by simp only [add_sub_cancel_right]
    have h1x_sub : (1 - p.1) ^ ((β + 1) - 1) = (1 - p.1) ^ β := by simp only [add_sub_cancel_right]
    have h1y_sub : (1 - p.2) ^ ((β + 1) - 1) = (1 - p.2) ^ β := by simp only [add_sub_cancel_right]
    rw [hx_sub, hy_sub, h1x_sub, h1y_sub]
    have hβ_bd : (p.1 + p.2 + 2) ^ β ≤ max ((2 : ℝ) ^ β) ((4 : ℝ) ^ β) := by
      rcases le_or_gt 0 β with hβ0 | hβ0
      · exact (Real.rpow_le_rpow (by linarith [hp.1.1, hp.2.1])
          (by linarith [hp.1.2, hp.2.2]) hβ0).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hp.1.1, hp.2.1])
          hβ0.le).trans (le_max_left _ _)
    have hp1a_nn : 0 ≤ p.1 ^ α := Real.rpow_nonneg hp.1.1.le _
    have hp2a_nn : 0 ≤ p.2 ^ α := Real.rpow_nonneg hp.2.1.le _
    have hα_bd : (p.1 * p.2 * (p.1 + p.2)) ^ α ≤
        max ((1 : ℝ) ^ α) ((2 : ℝ) ^ α) * (p.1 ^ α' * p.2 ^ α') := by
      rw [Real.mul_rpow (mul_nonneg hp.1.1.le hp.2.1.le) (by linarith [hp.1.1, hp.2.1]),
        Real.mul_rpow hp.1.1.le hp.2.1.le]
      rcases le_or_gt 0 α with hα0 | hα0
      · have hα'_eq : α' = α := min_eq_left (by linarith)
        rw [hα'_eq]
        have hsum_le : (p.1 + p.2) ^ α ≤ max ((1 : ℝ) ^ α) ((2 : ℝ) ^ α) :=
          (Real.rpow_le_rpow (add_pos hp.1.1 hp.2.1).le
            (by linarith [hp.1.2, hp.2.2]) hα0).trans (le_max_right _ _)
        calc p.1 ^ α * p.2 ^ α * (p.1 + p.2) ^ α
            ≤ p.1 ^ α * p.2 ^ α * max ((1 : ℝ) ^ α) ((2 : ℝ) ^ α) :=
              mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hp1a_nn hp2a_nn)
          _ = max ((1 : ℝ) ^ α) ((2 : ℝ) ^ α) * (p.1 ^ α * p.2 ^ α) := by ring
      · have hα'_eq : α' = 3 * α / 2 := min_eq_right (by linarith)
        rw [hα'_eq]
        have hamgm : 2 * Real.sqrt (p.1 * p.2) ≤ p.1 + p.2 := by
          have hsq : 0 ≤ (Real.sqrt p.1 - Real.sqrt p.2) ^ 2 := sq_nonneg _
          rw [Real.sqrt_mul hp.1.1.le]
          nlinarith [Real.sq_sqrt hp.1.1.le, Real.sq_sqrt hp.2.1.le]
        have hsum_le : (p.1 + p.2) ^ α ≤ (2 : ℝ) ^ α * (p.1 ^ (α / 2) * p.2 ^ (α / 2)) := by
          calc (p.1 + p.2) ^ α
              ≤ (2 * Real.sqrt (p.1 * p.2)) ^ α :=
                Real.rpow_le_rpow_of_nonpos
                  (mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos hp.1.1 hp.2.1)))
                  hamgm hα0.le
            _ = (2 : ℝ) ^ α * ((p.1 * p.2) ^ (1 / 2 : ℝ)) ^ α := by
                rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow]
            _ = (2 : ℝ) ^ α * (p.1 ^ (α / 2) * p.2 ^ (α / 2)) := by
                rw [← Real.rpow_mul (mul_nonneg hp.1.1.le hp.2.1.le),
                  Real.mul_rpow hp.1.1.le hp.2.1.le,
                  show (1 / 2 : ℝ) * α = α / 2 by ring]
        have h2_le : (2 : ℝ) ^ α ≤ max ((1 : ℝ) ^ α) ((2 : ℝ) ^ α) := le_max_right _ _
        have h3a_nn : 0 ≤ p.1 ^ (3 * α / 2) * p.2 ^ (3 * α / 2) :=
          mul_nonneg (Real.rpow_nonneg hp.1.1.le _) (Real.rpow_nonneg hp.2.1.le _)
        calc p.1 ^ α * p.2 ^ α * (p.1 + p.2) ^ α
            ≤ p.1 ^ α * p.2 ^ α * ((2 : ℝ) ^ α * (p.1 ^ (α / 2) * p.2 ^ (α / 2))) :=
              mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hp1a_nn hp2a_nn)
          _ = (2 : ℝ) ^ α * ((p.1 ^ α * p.1 ^ (α / 2)) * (p.2 ^ α * p.2 ^ (α / 2))) := by ring
          _ ≤ max ((1 : ℝ) ^ α) ((2 : ℝ) ^ α) * (p.1 ^ (3 * α / 2) * p.2 ^ (3 * α / 2)) := by
              rw [← Real.rpow_add hp.1.1, ← Real.rpow_add hp.2.1]
              have he1 : α + α / 2 = 3 * α / 2 := by ring
              rw [he1]
              exact mul_le_mul_of_nonneg_right h2_le h3a_nn
    rw [Real.mul_rpow (sub_nonneg.mpr hp.1.2.le) (sub_nonneg.mpr hp.2.2.le)]
    have hhalf_nn : 0 ≤ (1 / 2 : ℝ) ^ (α + β) := Real.rpow_nonneg (by norm_num) _
    have h12b_nn : 0 ≤ (1 - p.1) ^ β * (1 - p.2) ^ β :=
      mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hp.1.2.le) _)
        (Real.rpow_nonneg (sub_nonneg.mpr hp.2.2.le) _)
    have hsum2_nn : 0 ≤ (p.1 + p.2 + 2) ^ β := Real.rpow_nonneg (by linarith [hp.1.1, hp.2.1]) _
    have hmax1_nn : 0 ≤ max ((1 : ℝ) ^ α) ((2 : ℝ) ^ α) * (p.1 ^ α' * p.2 ^ α') :=
      mul_nonneg (le_max_of_le_left (Real.rpow_nonneg zero_le_one _))
        (mul_nonneg (Real.rpow_nonneg hp.1.1.le _) (Real.rpow_nonneg hp.2.1.le _))
    dsimp [C]
    calc (1 / 2 : ℝ) ^ (α + β) * (p.1 * p.2 * (p.1 + p.2)) ^ α *
          ((1 - p.1) ^ β * (1 - p.2) ^ β) * (p.1 + p.2 + 2) ^ β
        ≤ (1 / 2 : ℝ) ^ (α + β) * (max ((1 : ℝ) ^ α) ((2 : ℝ) ^ α) * (p.1 ^ α' * p.2 ^ α')) *
          ((1 - p.1) ^ β * (1 - p.2) ^ β) * max ((2 : ℝ) ^ β) ((4 : ℝ) ^ β) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα_bd hhalf_nn) h12b_nn)
            hβ_bd hsum2_nn (mul_nonneg (mul_nonneg hhalf_nn hmax1_nn) h12b_nn)
      _ = (1 / 2 : ℝ) ^ (α + β) * max ((1 : ℝ) ^ α) ((2 : ℝ) ^ α) *
          max ((2 : ℝ) ^ β) ((4 : ℝ) ^ β) *
          (p.1 ^ α' * (1 - p.1) ^ β * (p.2 ^ α' * (1 - p.2) ^ β)) := by ring

private lemma abs_ringChoose_le (β : ℝ) (k : ℕ) :
    |Ring.choose β k| ≤ (-1) ^ k * Ring.choose (-|β|) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hnn : 0 ≤ (-1 : ℝ) ^ k * Ring.choose (-|β|) k := (abs_nonneg _).trans ih
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hterm : |β - (k : ℝ)| / ((k : ℝ) + 1) ≤ (|β| + (k : ℝ)) / ((k : ℝ) + 1) := by
      refine div_le_div_of_nonneg_right ?_ hk1.le
      simpa [sub_eq_add_neg] using abs_add_le β (-(k : ℝ))
    have hrew_l : |Ring.choose β (k + 1)| =
        |Ring.choose β k| * (|β - (k : ℝ)| / ((k : ℝ) + 1)) := by
      rw [ringChoose_succ, abs_mul, abs_div, abs_of_pos hk1]
    have hrew_r : (-1 : ℝ) ^ (k + 1) * Ring.choose (-|β|) (k + 1) =
        ((-1 : ℝ) ^ k * Ring.choose (-|β|) k) * ((|β| + (k : ℝ)) / ((k : ℝ) + 1)) := by
      rw [pow_succ, ringChoose_succ]
      ring
    rw [hrew_l, hrew_r]
    exact mul_le_mul ih hterm (by positivity) hnn

/-- Binomial series expansion of `bivariateCigf squareLinearPdfMeasure α β` for
$\alpha > -\frac{2}{3}$ and $\beta > -\frac{2}{3}$ (Example 6.3). -/
theorem hasSum_bivariateCigf_squareLinearPdfMeasure {α β : ℝ}
    (hα : -(2 / 3 : ℝ) < α) (hβ : -(2 / 3 : ℝ) < β) :
    HasSum
      (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (α + (k : ℝ)) * Ring.choose β k *
        ∫ p in unitSquareInterior,
          p.1 ^ α * (1 - p.1) ^ β * p.2 ^ α * (1 - p.2) ^ β * (p.1 + p.2) ^ (α + (k : ℝ)))
      (bivariateCigf squareLinearPdfMeasure α β) := by
  let μQ : Measure (ℝ × ℝ) := volume.restrict unitSquareInterior
  have hQ_meas : MeasurableSet unitSquareInterior := measurableSet_Ioo.prod measurableSet_Ioo
  let F : ℕ → ℝ × ℝ → ℝ := fun k p ↦
    (1 / 2 : ℝ) ^ (α + (k : ℝ)) * Ring.choose β k *
      (p.1 ^ α * (1 - p.1) ^ β * p.2 ^ α * (1 - p.2) ^ β * (p.1 + p.2) ^ (α + (k : ℝ)))
  let G : ℕ → ℝ × ℝ → ℝ := fun k p ↦
    (1 / 2 : ℝ) ^ α * (p.1 * p.2 * (p.1 + p.2)) ^ α * ((1 - p.1) * (1 - p.2)) ^ β *
      ((-1 : ℝ) ^ k * Ring.choose (-|β|) k * ((p.1 + p.2) / 2) ^ k)
  have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) μQ := fun k ↦ by
    dsimp [F]
    have hm1 : Measurable fun p : ℝ × ℝ ↦ p.1 ^ α := measurable_fst.pow_const α
    have hm2 : Measurable fun p : ℝ × ℝ ↦ (1 - p.1) ^ β :=
      (measurable_const.sub measurable_fst).pow_const β
    have hm3 : Measurable fun p : ℝ × ℝ ↦ p.2 ^ α := measurable_snd.pow_const α
    have hm4 : Measurable fun p : ℝ × ℝ ↦ (1 - p.2) ^ β :=
      (measurable_const.sub measurable_snd).pow_const β
    have hm5 : Measurable fun p : ℝ × ℝ ↦ (p.1 + p.2) ^ (α + (k : ℝ)) :=
      (measurable_fst.add measurable_snd).pow_const (α + (k : ℝ))
    exact (measurable_const.mul
      ((((hm1.mul hm2).mul hm3).mul hm4).mul hm5)).aemeasurable.aestronglyMeasurable
  have hG_meas : ∀ k : ℕ, AEStronglyMeasurable (G k) μQ := fun k ↦ by
    dsimp [G]
    have hm1 : Measurable fun p : ℝ × ℝ ↦ (p.1 * p.2 * (p.1 + p.2)) ^ α :=
      ((measurable_fst.mul measurable_snd).mul (measurable_fst.add measurable_snd)).pow_const α
    have hm2 : Measurable fun p : ℝ × ℝ ↦ ((1 - p.1) * (1 - p.2)) ^ β :=
      ((measurable_const.sub measurable_fst).mul (measurable_const.sub measurable_snd)).pow_const β
    have hm3 : Measurable fun p : ℝ × ℝ ↦
        (-1 : ℝ) ^ k * Ring.choose (-|β|) k * ((p.1 + p.2) / 2) ^ k :=
      measurable_const.mul
        (((measurable_fst.add measurable_snd).div_const (2 : ℝ)).pow measurable_const)
    exact (((measurable_const.mul hm1).mul hm2).mul hm3).aemeasurable.aestronglyMeasurable
  have hG_nonneg : ∀ k : ℕ, ∀ p ∈ unitSquareInterior, 0 ≤ G k p := fun k p hp ↦ by
    dsimp [G]
    have hcoeff : 0 ≤ (-1 : ℝ) ^ k * Ring.choose (-|β|) k :=
      (abs_nonneg (Ring.choose β k)).trans (abs_ringChoose_le β k)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (Real.rpow_nonneg (mul_nonneg (mul_nonneg hp.1.1.le hp.2.1.le)
        (by linarith [hp.1.1, hp.2.1])) _))
      (Real.rpow_nonneg (mul_nonneg (sub_nonneg.mpr hp.1.2.le) (sub_nonneg.mpr hp.2.2.le)) _))
      (mul_nonneg hcoeff (pow_nonneg (by linarith [hp.1.1, hp.2.1]) k))
  have hFG_norm : ∀ k : ℕ, ∀ p ∈ unitSquareInterior, ‖F k p‖ ≤ G k p := fun k p hp ↦ by
    have hF_eq : F k p =
        (1 / 2 : ℝ) ^ α * (p.1 * p.2 * (p.1 + p.2)) ^ α * ((1 - p.1) * (1 - p.2)) ^ β *
          (Ring.choose β k * ((p.1 + p.2) / 2) ^ k) := by
      dsimp [F]
      rw [Real.rpow_add (by norm_num), Real.rpow_natCast,
        Real.rpow_add (add_pos hp.1.1 hp.2.1), Real.rpow_natCast,
        Real.mul_rpow (mul_nonneg hp.1.1.le hp.2.1.le) (by linarith [hp.1.1, hp.2.1]),
        Real.mul_rpow hp.1.1.le hp.2.1.le,
        Real.mul_rpow (sub_nonneg.mpr hp.1.2.le) (sub_nonneg.mpr hp.2.2.le),
        div_eq_mul_inv (p.1 + p.2) 2, mul_pow, one_div]
      ring
    rw [hF_eq, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _),
      abs_of_pos (Real.rpow_pos_of_pos
        (mul_pos (mul_pos hp.1.1 hp.2.1) (add_pos hp.1.1 hp.2.1)) _),
      abs_of_pos (Real.rpow_pos_of_pos
        (mul_pos (sub_pos.mpr hp.1.2) (sub_pos.mpr hp.2.2)) _),
      abs_of_nonneg (pow_nonneg (div_nonneg (add_pos hp.1.1 hp.2.1).le zero_le_two) k)]
    dsimp [G]
    refine mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (abs_ringChoose_le β k)
        (pow_nonneg (div_nonneg (add_pos hp.1.1 hp.2.1).le zero_le_two) k))
      (mul_nonneg (mul_nonneg (by positivity)
        (Real.rpow_nonneg (mul_nonneg (mul_nonneg hp.1.1.le hp.2.1.le)
          (by linarith [hp.1.1, hp.2.1])) _))
        (Real.rpow_nonneg (mul_nonneg (sub_nonneg.mpr hp.1.2.le)
          (sub_nonneg.mpr hp.2.2.le)) _))
  have hG_sum_pt : ∀ p ∈ unitSquareInterior,
      HasSum (fun k ↦ G k p)
        ((1 / 2 : ℝ) ^ α * (p.1 * p.2 * (p.1 + p.2)) ^ α * ((1 - p.1) * (1 - p.2)) ^ β *
          (1 - (p.1 + p.2) / 2) ^ (-|β|)) := fun p hp ↦ by
    have hu : |(p.1 + p.2) / 2| < 1 := by
      rw [abs_of_pos (by linarith [hp.1.1, hp.2.1])]
      linarith [hp.1.2, hp.2.2]
    exact (hasSum_ringChoose_one_sub (-|β|) hu).mul_left _
  have hG_lim_int : Integrable
      (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) ^ α * (p.1 * p.2 * (p.1 + p.2)) ^ α *
        ((1 - p.1) * (1 - p.2)) ^ β * (1 - (p.1 + p.2) / 2) ^ (-|β|)) μQ := by
    let β' : ℝ := min (β / 2) (3 * β / 2)
    have hβ' : -1 < β' := lt_min (by linarith) (by linarith)
    let c_adj : ℝ := (min (1 : ℝ) ((4 : ℝ) ^ β'))⁻¹ * (1 / 2 : ℝ) ^ (-β')
    have hmin_pos : 0 < min (1 : ℝ) ((4 : ℝ) ^ β') :=
      lt_min one_pos (Real.rpow_pos_of_pos (by norm_num) _)
    have hdom_mem : (α, β') ∈ bivariateCigfDomain squareLinearPdfMeasure := by
      rw [bivariateCigfDomain_squareLinearPdfMeasure]
      exact ⟨hα, hβ'⟩
    rw [mem_bivariateCigfDomain_iff, bivariateSupportDomain_squareLinearPdfMeasure] at hdom_mem
    have hm_lim : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) ^ α * (p.1 * p.2 * (p.1 + p.2)) ^ α *
          ((1 - p.1) * (1 - p.2)) ^ β * (1 - (p.1 + p.2) / 2) ^ (-|β|)) μQ := by
      have hm1 : Measurable fun p : ℝ × ℝ ↦ (p.1 * p.2 * (p.1 + p.2)) ^ α :=
        ((measurable_fst.mul measurable_snd).mul (measurable_fst.add measurable_snd)).pow_const α
      have hm2 : Measurable fun p : ℝ × ℝ ↦ ((1 - p.1) * (1 - p.2)) ^ β :=
        ((measurable_const.sub measurable_fst).mul
          (measurable_const.sub measurable_snd)).pow_const β
      have hm3 : Measurable fun p : ℝ × ℝ ↦ (1 - (p.1 + p.2) / 2) ^ (-|β|) :=
        (measurable_const.sub
          ((measurable_fst.add measurable_snd).div_const (2 : ℝ))).pow_const (-|β|)
      exact (((measurable_const.mul hm1).mul hm2).mul hm3).aemeasurable.aestronglyMeasurable
    refine (hdom_mem.const_mul c_adj).mono' hm_lim ?_
    filter_upwards [ae_restrict_mem hQ_meas] with p hp
    have h1u : 0 < 1 - (p.1 + p.2) / 2 := by linarith [hp.1.2, hp.2.2]
    have h1x : 0 < 1 - p.1 := sub_pos.mpr hp.1.2
    have h1y : 0 < 1 - p.2 := sub_pos.mpr hp.2.2
    have hpos_t : 0 < (1 / 2 : ℝ) ^ α * (p.1 * p.2 * (p.1 + p.2)) ^ α *
        ((1 - p.1) * (1 - p.2)) ^ β * (1 - (p.1 + p.2) / 2) ^ (-|β|) :=
      mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
        (Real.rpow_pos_of_pos (mul_pos (mul_pos hp.1.1 hp.2.1) (add_pos hp.1.1 hp.2.1)) _))
        (Real.rpow_pos_of_pos (mul_pos h1x h1y) _)) (Real.rpow_pos_of_pos h1u _)
    rw [Real.norm_of_nonneg hpos_t.le, squareLinearPdf_integrand_eq hp]
    have hamgm : Real.sqrt ((1 - p.1) * (1 - p.2)) ≤ 1 - (p.1 + p.2) / 2 := by
      have hsq : 0 ≤ (Real.sqrt (1 - p.1) - Real.sqrt (1 - p.2)) ^ 2 := sq_nonneg _
      rw [Real.sqrt_mul h1x.le]
      nlinarith [Real.sq_sqrt h1x.le, Real.sq_sqrt h1y.le]
    have hneg_abs : -|β| ≤ 0 := neg_nonpos.mpr (abs_nonneg β)
    have hpow_u : (1 - (p.1 + p.2) / 2) ^ (-|β|) ≤ ((1 - p.1) * (1 - p.2)) ^ (-|β| / 2) := by
      calc (1 - (p.1 + p.2) / 2) ^ (-|β|)
          ≤ (Real.sqrt ((1 - p.1) * (1 - p.2))) ^ (-|β|) :=
            Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.mpr (mul_pos h1x h1y)) hamgm hneg_abs
        _ = (((1 - p.1) * (1 - p.2)) ^ (1 / 2 : ℝ)) ^ (-|β|) := by rw [Real.sqrt_eq_rpow]
        _ = ((1 - p.1) * (1 - p.2)) ^ (-|β| / 2) := by
            rw [← Real.rpow_mul (mul_nonneg h1x.le h1y.le)]; congr 1; ring
    have hexp_eq : β + (-|β| / 2) = β' := by
      dsimp [β']
      rcases le_or_gt 0 β with hβ0 | hβ0
      · rw [abs_of_nonneg hβ0, min_eq_left (by linarith)]; ring
      · rw [abs_of_neg hβ0, min_eq_right (by linarith)]; ring
    have hmin_le_sum : min (1 : ℝ) ((4 : ℝ) ^ β') ≤ (p.1 + p.2 + 2) ^ β' := by
      rcases le_or_gt 0 β' with hβ'0 | hβ'0
      · exact (min_le_left _ _).trans (Real.one_le_rpow (by linarith [hp.1.1, hp.2.1]) hβ'0)
      · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos
          (by linarith [hp.1.1, hp.2.1]) (by linarith [hp.1.2, hp.2.2]) hβ'0.le)
    have h1_le_adj : 1 ≤ (min (1 : ℝ) ((4 : ℝ) ^ β'))⁻¹ * (p.1 + p.2 + 2) ^ β' := by
      rw [inv_mul_eq_div, one_le_div hmin_pos]
      exact hmin_le_sum
    have h12b_nn : 0 ≤ ((1 - p.1) * (1 - p.2)) ^ β :=
      Real.rpow_nonneg (mul_pos h1x h1y).le _
    have hprod_le : ((1 - p.1) * (1 - p.2)) ^ β * (1 - (p.1 + p.2) / 2) ^ (-|β|) ≤
        (min (1 : ℝ) ((4 : ℝ) ^ β'))⁻¹ *
          (((1 - p.1) * (1 - p.2)) ^ β' * (p.1 + p.2 + 2) ^ β') := by
      calc ((1 - p.1) * (1 - p.2)) ^ β * (1 - (p.1 + p.2) / 2) ^ (-|β|)
          ≤ ((1 - p.1) * (1 - p.2)) ^ β * ((1 - p.1) * (1 - p.2)) ^ (-|β| / 2) :=
            mul_le_mul_of_nonneg_left hpow_u h12b_nn
        _ = ((1 - p.1) * (1 - p.2)) ^ β' := by
            rw [← Real.rpow_add (mul_pos h1x h1y), hexp_eq]
        _ ≤ ((1 - p.1) * (1 - p.2)) ^ β' *
              ((min (1 : ℝ) ((4 : ℝ) ^ β'))⁻¹ * (p.1 + p.2 + 2) ^ β') :=
            le_mul_of_one_le_right (Real.rpow_nonneg (mul_pos h1x h1y).le _) h1_le_adj
        _ = (min (1 : ℝ) ((4 : ℝ) ^ β'))⁻¹ *
              (((1 - p.1) * (1 - p.2)) ^ β' * (p.1 + p.2 + 2) ^ β') := by ring
    have hhalf_eq : (1 / 2 : ℝ) ^ (-β') * (1 / 2 : ℝ) ^ (α + β') = (1 / 2 : ℝ) ^ α := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    have hnn_a : 0 ≤ (1 / 2 : ℝ) ^ α * (p.1 * p.2 * (p.1 + p.2)) ^ α :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (Real.rpow_nonneg (mul_nonneg (mul_nonneg hp.1.1.le hp.2.1.le)
          (by linarith [hp.1.1, hp.2.1])) _)
    calc (1 / 2 : ℝ) ^ α * (p.1 * p.2 * (p.1 + p.2)) ^ α *
          ((1 - p.1) * (1 - p.2)) ^ β * (1 - (p.1 + p.2) / 2) ^ (-|β|)
        = (1 / 2 : ℝ) ^ α * (p.1 * p.2 * (p.1 + p.2)) ^ α *
          (((1 - p.1) * (1 - p.2)) ^ β * (1 - (p.1 + p.2) / 2) ^ (-|β|)) := by ring
      _ ≤ (1 / 2 : ℝ) ^ α * (p.1 * p.2 * (p.1 + p.2)) ^ α *
          ((min (1 : ℝ) ((4 : ℝ) ^ β'))⁻¹ *
            (((1 - p.1) * (1 - p.2)) ^ β' * (p.1 + p.2 + 2) ^ β')) :=
          mul_le_mul_of_nonneg_left hprod_le hnn_a
      _ = c_adj * ((1 / 2 : ℝ) ^ (α + β') *
          (p.1 * p.2 * (p.1 + p.2)) ^ α * ((1 - p.1) * (1 - p.2)) ^ β' *
          (p.1 + p.2 + 2) ^ β') := by
          dsimp [c_adj]
          calc (1 / 2 : ℝ) ^ α * (p.1 * p.2 * (p.1 + p.2)) ^ α *
                ((min (1 : ℝ) ((4 : ℝ) ^ β'))⁻¹ *
                  (((1 - p.1) * (1 - p.2)) ^ β' * (p.1 + p.2 + 2) ^ β'))
              = (min (1 : ℝ) ((4 : ℝ) ^ β'))⁻¹ *
                  ((1 / 2 : ℝ) ^ (-β') * (1 / 2 : ℝ) ^ (α + β')) *
                  (p.1 * p.2 * (p.1 + p.2)) ^ α *
                  ((1 - p.1) * (1 - p.2)) ^ β' * (p.1 + p.2 + 2) ^ β' := by
                  rw [hhalf_eq]; ring
            _ = (min (1 : ℝ) ((4 : ℝ) ^ β'))⁻¹ * (1 / 2 : ℝ) ^ (-β') *
                  ((1 / 2 : ℝ) ^ (α + β') * (p.1 * p.2 * (p.1 + p.2)) ^ α *
                    ((1 - p.1) * (1 - p.2)) ^ β' * (p.1 + p.2 + 2) ^ β') := by ring
  have hG_int : ∀ k : ℕ, Integrable (G k) μQ := fun k ↦ by
    refine hG_lim_int.mono' (hG_meas k) ?_
    filter_upwards [ae_restrict_mem hQ_meas] with p hp
    rw [Real.norm_of_nonneg (hG_nonneg k p hp), ← (hG_sum_pt p hp).tsum_eq]
    exact (hG_sum_pt p hp).summable.le_tsum k (fun m _ ↦ hG_nonneg m p hp)
  have hG_sum_int : Summable (fun k : ℕ ↦ ∫ p, G k p ∂μQ) := by
    refine summable_of_sum_range_le
      (c := ∫ p : ℝ × ℝ, (1 / 2 : ℝ) ^ α * (p.1 * p.2 * (p.1 + p.2)) ^ α *
        ((1 - p.1) * (1 - p.2)) ^ β * (1 - (p.1 + p.2) / 2) ^ (-|β|) ∂μQ)
      (fun k ↦ integral_nonneg_of_ae (ae_restrict_of_forall_mem hQ_meas (hG_nonneg k)))
      (fun N ↦ ?_)
    rw [← integral_finsetSum _ fun k _ ↦ hG_int k]
    refine integral_mono_ae (integrable_finsetSum _ fun k _ ↦ hG_int k) hG_lim_int ?_
    filter_upwards [ae_restrict_mem hQ_meas] with p hp
    exact sum_le_hasSum (Finset.range N) (fun m _ ↦ hG_nonneg m p hp) (hG_sum_pt p hp)
  have hF_int : ∀ k : ℕ, Integrable (F k) μQ := fun k ↦
    (hG_int k).mono' (hF_meas k)
      (ae_restrict_of_forall_mem hQ_meas fun p hp ↦ hFG_norm k p hp)
  have hF_sum_norm : Summable (fun k : ℕ ↦ ∫ p, ‖F k p‖ ∂μQ) := by
    refine hG_sum_int.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
    refine integral_mono_ae (hF_int k).norm (hG_int k) ?_
    filter_upwards [ae_restrict_mem hQ_meas] with p hp
    exact hFG_norm k p hp
  have htsum := integral_tsum_of_summable_integral_norm hF_int hF_sum_norm
  have hF_sum_pt : ∀ p ∈ unitSquareInterior,
      HasSum (fun k ↦ F k p)
        (ProbabilityTheory.jointCdf squareLinearPdfMeasure p.1 p.2 ^ α *
          ProbabilityTheory.jointSurvival squareLinearPdfMeasure p.1 p.2 ^ β) := fun p hp ↦ by
    have hu : |(p.1 + p.2) / 2| < 1 := by
      rw [abs_of_pos (by linarith [hp.1.1, hp.2.1])]
      linarith [hp.1.2, hp.2.2]
    have hbin := (hasSum_ringChoose_one_add β hu).mul_left
      ((1 / 2 : ℝ) ^ α * (p.1 * p.2 * (p.1 + p.2)) ^ α * ((1 - p.1) * (1 - p.2)) ^ β)
    have hlim_eq : (1 / 2 : ℝ) ^ α * (p.1 * p.2 * (p.1 + p.2)) ^ α *
        ((1 - p.1) * (1 - p.2)) ^ β * (1 + (p.1 + p.2) / 2) ^ β =
        ProbabilityTheory.jointCdf squareLinearPdfMeasure p.1 p.2 ^ α *
          ProbabilityTheory.jointSurvival squareLinearPdfMeasure p.1 p.2 ^ β := by
      rw [squareLinearPdf_integrand_eq hp]
      have h1add : (1 + (p.1 + p.2) / 2) ^ β = (1 / 2 : ℝ) ^ β * (p.1 + p.2 + 2) ^ β := by
        have hrew : 1 + (p.1 + p.2) / 2 = (1 / 2 : ℝ) * (p.1 + p.2 + 2) := by ring
        rw [hrew, Real.mul_rpow (by norm_num) (by linarith [hp.1.1, hp.2.1])]
      rw [h1add, Real.rpow_add (by norm_num)]
      ring
    rw [hlim_eq] at hbin
    refine hbin.congr_fun fun k ↦ ?_
    dsimp [F]
    rw [Real.rpow_add (by norm_num), Real.rpow_natCast,
      Real.rpow_add (add_pos hp.1.1 hp.2.1), Real.rpow_natCast,
      Real.mul_rpow (mul_nonneg hp.1.1.le hp.2.1.le) (by linarith [hp.1.1, hp.2.1]),
      Real.mul_rpow hp.1.1.le hp.2.1.le,
      Real.mul_rpow (sub_nonneg.mpr hp.1.2.le) (sub_nonneg.mpr hp.2.2.le),
      div_eq_mul_inv (p.1 + p.2) 2, mul_pow, one_div]
    ring
  have h_eq_int : ∫ p, (∑' k : ℕ, F k p) ∂μQ = bivariateCigf squareLinearPdfMeasure α β := by
    rw [bivariateCigf_def, bivariateSupportDomain_squareLinearPdfMeasure]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hQ_meas] with p hp
    exact (hF_sum_pt p hp).tsum_eq
  have h_term_eq : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (α + (k : ℝ)) * Ring.choose β k *
      ∫ p in unitSquareInterior,
        p.1 ^ α * (1 - p.1) ^ β * p.2 ^ α * (1 - p.2) ^ β * (p.1 + p.2) ^ (α + (k : ℝ))) =
      fun k : ℕ ↦ ∫ p, F k p ∂μQ := by
    ext k
    dsimp [F, μQ]
    rw [integral_const_mul]
  rw [h_term_eq, ← h_eq_int, ← htsum]
  exact (hF_sum_norm.of_norm_bounded fun k ↦ norm_integral_le_integral_norm _).hasSum

private lemma alternating_sum_range_even_bounds {a : ℕ → ℝ}
    (ha_anti : ∀ k, a (k + 1) ≤ a k) (m : ℕ) :
    0 ≤ ∑ k ∈ Finset.range (2 * m), (-1 : ℝ) ^ k * a k ∧
      ∑ k ∈ Finset.range (2 * m), (-1 : ℝ) ^ k * a k ≤ a 0 - a (2 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ]
    have heven : (-1 : ℝ) ^ (2 * m) = 1 := by simp
    have hodd : (-1 : ℝ) ^ (2 * m + 1) = -1 := by simp [pow_succ]
    rw [heven, hodd, one_mul, neg_one_mul]
    have h1 := ha_anti (2 * m)
    have h2 := ha_anti (2 * m + 1)
    exact ⟨by linarith [ih.1], by linarith [ih.2]⟩

private lemma alternating_sum_range_mem_Icc {a : ℕ → ℝ}
    (ha_nn : ∀ k, 0 ≤ a k) (ha_anti : ∀ k, a (k + 1) ≤ a k) (N : ℕ) :
    0 ≤ ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * a k ∧
      ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * a k ≤ a 0 := by
  rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩
  · have h := alternating_sum_range_even_bounds ha_anti m
    exact ⟨h.1, h.2.trans (sub_le_self _ (ha_nn (2 * m)))⟩
  · have h := alternating_sum_range_even_bounds ha_anti m
    rw [Finset.sum_range_succ]
    have heven : (-1 : ℝ) ^ (2 * m) = 1 := by simp
    rw [heven, one_mul]
    exact ⟨add_nonneg h.1 (ha_nn (2 * m)), by linarith [h.2]⟩

private lemma sum_range_ringChoose_mul_pow_mem_Icc {β u : ℝ} (hβ_lo : -1 < β) (hβ_hi : β ≤ 0)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (N : ℕ) :
    0 ≤ ∑ k ∈ Finset.range N, Ring.choose β k * u ^ k ∧
      ∑ k ∈ Finset.range N, Ring.choose β k * u ^ k ≤ 1 := by
  let c : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * Ring.choose β k
  have hc_nn : ∀ k, 0 ≤ c k := by
    intro k
    induction k with
    | zero => simp [c]
    | succ k ih =>
      dsimp [c] at ih ⊢
      have hratio : 0 ≤ ((k : ℝ) - β) / ((k : ℝ) + 1) :=
        div_nonneg (by linarith) (by positivity)
      have hrew : (-1 : ℝ) ^ (k + 1) * Ring.choose β (k + 1) =
          ((-1 : ℝ) ^ k * Ring.choose β k) * (((k : ℝ) - β) / ((k : ℝ) + 1)) := by
        rw [pow_succ, ringChoose_succ]
        ring
      rw [hrew]
      exact mul_nonneg ih hratio
  have hc_anti : ∀ k, c (k + 1) ≤ c k := by
    intro k
    dsimp [c]
    have hratio : ((k : ℝ) - β) / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have hrew : (-1 : ℝ) ^ (k + 1) * Ring.choose β (k + 1) =
        ((-1 : ℝ) ^ k * Ring.choose β k) * (((k : ℝ) - β) / ((k : ℝ) + 1)) := by
      rw [pow_succ, ringChoose_succ]
      ring
    rw [hrew]
    exact mul_le_of_le_one_right (hc_nn k) hratio
  let a : ℕ → ℝ := fun k ↦ c k * u ^ k
  have ha_nn : ∀ k, 0 ≤ a k := fun k ↦ mul_nonneg (hc_nn k) (pow_nonneg hu0 k)
  have ha_anti : ∀ k, a (k + 1) ≤ a k := fun k ↦ by
    dsimp [a]
    rw [pow_succ]
    exact mul_le_mul (hc_anti k) (mul_le_of_le_one_right (pow_nonneg hu0 k) hu1)
      (mul_nonneg (pow_nonneg hu0 k) hu0) (hc_nn k)
  have hsum := alternating_sum_range_mem_Icc ha_nn ha_anti N
  have ha0 : a 0 = 1 := by simp [a, c]
  have hrew_sum : (∑ k ∈ Finset.range N, Ring.choose β k * u ^ k) =
      ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * a k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [a, c]
    have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
      rw [← mul_pow]
      norm_num
    calc Ring.choose β k * u ^ k
        = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (Ring.choose β k * u ^ k) := by rw [hsq, one_mul]
      _ = (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * Ring.choose β k * u ^ k) := by ring
  rw [hrew_sum]
  exact ⟨hsum.1, hsum.2.trans_eq ha0⟩

/-- Partial-sum convergence of the binomial series expansion of
`bivariateCigf squareLinearPdfMeasure α β` on the full finiteness domain
$\alpha > -\frac{2}{3}$ and $\beta > -1$ (Example 6.3). -/
theorem tendsto_sum_bivariateCigf_squareLinearPdfMeasure {α β : ℝ}
    (hα : -(2 / 3 : ℝ) < α) (hβ : -1 < β) :
    Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
        (1 / 2 : ℝ) ^ (α + (k : ℝ)) * Ring.choose β k *
          ∫ p in unitSquareInterior,
            p.1 ^ α * (1 - p.1) ^ β * p.2 ^ α * (1 - p.2) ^ β * (p.1 + p.2) ^ (α + (k : ℝ)))
      atTop (𝓝 (bivariateCigf squareLinearPdfMeasure α β)) := by
  rcases lt_or_ge (-(2 / 3 : ℝ)) β with hβ_gt | hβ_le
  · exact (hasSum_bivariateCigf_squareLinearPdfMeasure hα hβ_gt).tendsto_sum_nat
  · have hβ0 : β ≤ 0 := hβ_le.trans (by norm_num)
    let μQ : Measure (ℝ × ℝ) := volume.restrict unitSquareInterior
    have hQ_meas : MeasurableSet unitSquareInterior := measurableSet_Ioo.prod measurableSet_Ioo
    let F : ℕ → ℝ × ℝ → ℝ := fun k p ↦
      (1 / 2 : ℝ) ^ (α + (k : ℝ)) * Ring.choose β k *
        (p.1 ^ α * (1 - p.1) ^ β * p.2 ^ α * (1 - p.2) ^ β * (p.1 + p.2) ^ (α + (k : ℝ)))
    let S : ℕ → ℝ × ℝ → ℝ := fun N p ↦ ∑ k ∈ Finset.range N, F k p
    let bound : ℝ × ℝ → ℝ := fun p ↦
      (1 / 2 : ℝ) ^ α * (p.1 * p.2 * (p.1 + p.2)) ^ α * ((1 - p.1) * (1 - p.2)) ^ β
    have hF_eq : ∀ k : ℕ, ∀ p ∈ unitSquareInterior,
        F k p = bound p * (Ring.choose β k * ((p.1 + p.2) / 2) ^ k) := fun k p hp ↦ by
      dsimp [F, bound]
      rw [Real.rpow_add (by norm_num), Real.rpow_natCast,
        Real.rpow_add (add_pos hp.1.1 hp.2.1), Real.rpow_natCast,
        Real.mul_rpow (mul_nonneg hp.1.1.le hp.2.1.le) (by linarith [hp.1.1, hp.2.1]),
        Real.mul_rpow hp.1.1.le hp.2.1.le,
        Real.mul_rpow (sub_nonneg.mpr hp.1.2.le) (sub_nonneg.mpr hp.2.2.le),
        div_eq_mul_inv (p.1 + p.2) 2, mul_pow, one_div]
      ring
    have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) μQ := fun k ↦ by
      dsimp [F]
      have hm1 : Measurable fun p : ℝ × ℝ ↦ p.1 ^ α := measurable_fst.pow_const α
      have hm2 : Measurable fun p : ℝ × ℝ ↦ (1 - p.1) ^ β :=
        (measurable_const.sub measurable_fst).pow_const β
      have hm3 : Measurable fun p : ℝ × ℝ ↦ p.2 ^ α := measurable_snd.pow_const α
      have hm4 : Measurable fun p : ℝ × ℝ ↦ (1 - p.2) ^ β :=
        (measurable_const.sub measurable_snd).pow_const β
      have hm5 : Measurable fun p : ℝ × ℝ ↦ (p.1 + p.2) ^ (α + (k : ℝ)) :=
        (measurable_fst.add measurable_snd).pow_const (α + (k : ℝ))
      exact (measurable_const.mul
        ((((hm1.mul hm2).mul hm3).mul hm4).mul hm5)).aemeasurable.aestronglyMeasurable
    have hbound_int : Integrable bound μQ := by
      have hdom_mem : (α, β) ∈ bivariateCigfDomain squareLinearPdfMeasure := by
        rw [bivariateCigfDomain_squareLinearPdfMeasure]
        exact ⟨hα, hβ⟩
      rw [mem_bivariateCigfDomain_iff, bivariateSupportDomain_squareLinearPdfMeasure] at hdom_mem
      have hm_bound : AEStronglyMeasurable bound μQ := by
        dsimp [bound]
        have hm1 : Measurable fun p : ℝ × ℝ ↦ (p.1 * p.2 * (p.1 + p.2)) ^ α :=
          ((measurable_fst.mul measurable_snd).mul
            (measurable_fst.add measurable_snd)).pow_const α
        have hm2 : Measurable fun p : ℝ × ℝ ↦ ((1 - p.1) * (1 - p.2)) ^ β :=
          ((measurable_const.sub measurable_fst).mul
            (measurable_const.sub measurable_snd)).pow_const β
        exact ((measurable_const.mul hm1).mul hm2).aemeasurable.aestronglyMeasurable
      let c_adj : ℝ := (1 / 2 : ℝ) ^ (-β) * (4 : ℝ) ^ (-β)
      refine (hdom_mem.const_mul c_adj).mono' hm_bound ?_
      filter_upwards [ae_restrict_mem hQ_meas] with p hp
      have h1x : 0 < 1 - p.1 := sub_pos.mpr hp.1.2
      have h1y : 0 < 1 - p.2 := sub_pos.mpr hp.2.2
      have hbound_nn : 0 ≤ bound p :=
        mul_nonneg (mul_nonneg (by positivity)
          (Real.rpow_nonneg (mul_nonneg (mul_nonneg hp.1.1.le hp.2.1.le)
            (by linarith [hp.1.1, hp.2.1])) _))
          (Real.rpow_nonneg (mul_pos h1x h1y).le _)
      rw [Real.norm_of_nonneg hbound_nn, squareLinearPdf_integrand_eq hp]
      have h4_le : (4 : ℝ) ^ β ≤ (p.1 + p.2 + 2) ^ β :=
        Real.rpow_le_rpow_of_nonpos (by linarith [hp.1.1, hp.2.1])
          (by linarith [hp.1.2, hp.2.2]) hβ0
      have h4_one : 1 ≤ (4 : ℝ) ^ (-β) * (p.1 + p.2 + 2) ^ β := by
        calc (1 : ℝ) = (4 : ℝ) ^ (-β) * (4 : ℝ) ^ β := by
              rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
          _ ≤ (4 : ℝ) ^ (-β) * (p.1 + p.2 + 2) ^ β :=
              mul_le_mul_of_nonneg_left h4_le (Real.rpow_nonneg (by norm_num) _)
      have hhalf_eq : (1 / 2 : ℝ) ^ (-β) * (1 / 2 : ℝ) ^ (α + β) = (1 / 2 : ℝ) ^ α := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      calc bound p
          ≤ bound p * ((4 : ℝ) ^ (-β) * (p.1 + p.2 + 2) ^ β) :=
            le_mul_of_one_le_right hbound_nn h4_one
        _ = c_adj * ((1 / 2 : ℝ) ^ (α + β) * (p.1 * p.2 * (p.1 + p.2)) ^ α *
              ((1 - p.1) * (1 - p.2)) ^ β * (p.1 + p.2 + 2) ^ β) := by
            dsimp [c_adj, bound]
            calc (1 / 2 : ℝ) ^ α * (p.1 * p.2 * (p.1 + p.2)) ^ α *
                  ((1 - p.1) * (1 - p.2)) ^ β * ((4 : ℝ) ^ (-β) * (p.1 + p.2 + 2) ^ β)
                = ((1 / 2 : ℝ) ^ (-β) * (1 / 2 : ℝ) ^ (α + β)) *
                    (p.1 * p.2 * (p.1 + p.2)) ^ α * ((1 - p.1) * (1 - p.2)) ^ β *
                    ((4 : ℝ) ^ (-β) * (p.1 + p.2 + 2) ^ β) := by
                  rw [hhalf_eq]
              _ = _ := by ring
    have hF_int : ∀ k : ℕ, Integrable (F k) μQ := fun k ↦ by
      refine (hbound_int.const_mul |Ring.choose β k|).mono' (hF_meas k) ?_
      filter_upwards [ae_restrict_mem hQ_meas] with p hp
      rw [hF_eq k p hp, Real.norm_eq_abs, abs_mul (bound p), abs_mul (Ring.choose β k)]
      have hbound_nn : 0 ≤ bound p :=
        mul_nonneg (mul_nonneg (by positivity)
          (Real.rpow_nonneg (mul_nonneg (mul_nonneg hp.1.1.le hp.2.1.le)
            (by linarith [hp.1.1, hp.2.1])) _))
          (Real.rpow_nonneg (mul_nonneg (sub_nonneg.mpr hp.1.2.le)
            (sub_nonneg.mpr hp.2.2.le)) _)
      have hu_pow_le : |((p.1 + p.2) / 2) ^ k| ≤ 1 := by
        rw [abs_of_nonneg (pow_nonneg (by linarith [hp.1.1, hp.2.1]) k)]
        exact pow_le_one₀ (by linarith [hp.1.1, hp.2.1]) (by linarith [hp.1.2, hp.2.2])
      rw [abs_of_nonneg hbound_nn]
      calc bound p * (|Ring.choose β k| * |((p.1 + p.2) / 2) ^ k|)
          ≤ bound p * (|Ring.choose β k| * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hu_pow_le (abs_nonneg _)) hbound_nn
        _ = |Ring.choose β k| * bound p := by ring
    have hS_meas : ∀ N : ℕ, AEStronglyMeasurable (S N) μQ := fun N ↦
      (integrable_finsetSum _ fun k _ ↦ hF_int k).aestronglyMeasurable
    have hS_bound : ∀ N : ℕ, ∀ᵐ p ∂μQ, ‖S N p‖ ≤ bound p := fun N ↦ by
      filter_upwards [ae_restrict_mem hQ_meas] with p hp
      have hS_eq : S N p =
          bound p * ∑ k ∈ Finset.range N, Ring.choose β k * ((p.1 + p.2) / 2) ^ k := by
        dsimp [S]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ hF_eq k p hp
      have hsum_mem := sum_range_ringChoose_mul_pow_mem_Icc (u := (p.1 + p.2) / 2)
        hβ hβ0 (by linarith [hp.1.1, hp.2.1]) (by linarith [hp.1.2, hp.2.2]) N
      have hbound_nn : 0 ≤ bound p :=
        mul_nonneg (mul_nonneg (by positivity)
          (Real.rpow_nonneg (mul_nonneg (mul_nonneg hp.1.1.le hp.2.1.le)
            (by linarith [hp.1.1, hp.2.1])) _))
          (Real.rpow_nonneg (mul_nonneg (sub_nonneg.mpr hp.1.2.le)
            (sub_nonneg.mpr hp.2.2.le)) _)
      rw [hS_eq, Real.norm_of_nonneg (mul_nonneg hbound_nn hsum_mem.1)]
      exact mul_le_of_le_one_right hbound_nn hsum_mem.2
    have hS_lim : ∀ᵐ p ∂μQ, Tendsto (fun N ↦ S N p) atTop
        (𝓝 (ProbabilityTheory.jointCdf squareLinearPdfMeasure p.1 p.2 ^ α *
          ProbabilityTheory.jointSurvival squareLinearPdfMeasure p.1 p.2 ^ β)) := by
      filter_upwards [ae_restrict_mem hQ_meas] with p hp
      have hu : |(p.1 + p.2) / 2| < 1 := by
        rw [abs_of_pos (by linarith [hp.1.1, hp.2.1])]
        linarith [hp.1.2, hp.2.2]
      have hbin := (hasSum_ringChoose_one_add β hu).mul_left (bound p)
      have hlim_eq : bound p * (1 + (p.1 + p.2) / 2) ^ β =
          ProbabilityTheory.jointCdf squareLinearPdfMeasure p.1 p.2 ^ α *
            ProbabilityTheory.jointSurvival squareLinearPdfMeasure p.1 p.2 ^ β := by
        dsimp [bound]
        rw [squareLinearPdf_integrand_eq hp]
        have h1add : (1 + (p.1 + p.2) / 2) ^ β = (1 / 2 : ℝ) ^ β * (p.1 + p.2 + 2) ^ β := by
          have hrew : 1 + (p.1 + p.2) / 2 = (1 / 2 : ℝ) * (p.1 + p.2 + 2) := by ring
          rw [hrew, Real.mul_rpow (by norm_num) (by linarith [hp.1.1, hp.2.1])]
        rw [h1add, Real.rpow_add (by norm_num)]
        ring
      rw [hlim_eq] at hbin
      exact (hbin.congr_fun fun k ↦ hF_eq k p hp).tendsto_sum_nat
    have htend := tendsto_integral_of_dominated_convergence bound hS_meas hbound_int hS_bound hS_lim
    have h_eq_lim : ∫ p, (ProbabilityTheory.jointCdf squareLinearPdfMeasure p.1 p.2 ^ α *
        ProbabilityTheory.jointSurvival squareLinearPdfMeasure p.1 p.2 ^ β) ∂μQ =
        bivariateCigf squareLinearPdfMeasure α β := by
      rw [bivariateCigf_def, bivariateSupportDomain_squareLinearPdfMeasure]
    have h_eq_seq : (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
        (1 / 2 : ℝ) ^ (α + (k : ℝ)) * Ring.choose β k *
          ∫ p in unitSquareInterior,
            p.1 ^ α * (1 - p.1) ^ β * p.2 ^ α * (1 - p.2) ^ β * (p.1 + p.2) ^ (α + (k : ℝ))) =
        fun N : ℕ ↦ ∫ p, S N p ∂μQ := by
      ext N
      dsimp [S]
      rw [integral_finsetSum _ fun k _ ↦ hF_int k]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [F, μQ]
      rw [integral_const_mul]
    rw [h_eq_seq, ← h_eq_lim]
    exact htend

end SquareLinearPdfExample

end Papers.arxiv_2307_14290
