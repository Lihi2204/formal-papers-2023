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

public import PaperLib.Statistics.Dependence.Copula.Sklar
public import Papers.arxiv_2307_14290.Defs

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Two-Dimensional Cumulative Information Generating Function: Core, Independence, and Odds

Formalizes the foundational definitions and structural results of Section 6 of
Capaldo–Di Crescenzo–Meoli (`arXiv:2307.14290v2`) under standard Lean axioms:

- **Bivariate CIGF and finiteness domain** (Definition 6.1):
  reusing `ProbabilityTheory.jointCdf` and `ProbabilityTheory.jointSurvival` from
  `PaperLib.Statistics.Dependence.Copula.Sklar`, defines `bivariateSupportDomain`,
  `bivariateCigf`, and `bivariateCigfDomain`, together with Borel measurability, positivity on
  nondegenerate planar distributions, and domain monotonicity.
- **Independence factorization** (Proposition 6.1): for a product probability measure
  $\mu_1 \otimes \mu_2$, $G_{(X,Y)}(\alpha, \beta) = G_X(\alpha, \beta)\,G_Y(\alpha, \beta)$.
- **Two-dimensional odds function** (Eq. `\eqref{eq:odd2d}`): `bivariateOddsFun`
  $\theta(x, y) = \overline{F}(x, y) / F(x, y)$, `bivariateOddsCigfDomain`, and the anti-diagonal
  representation $G_{(X,Y)}(-\beta, \beta) = \iint_{\mathcal{S}_{(X,Y)}} [\theta(x, y)]^\beta
  \,\mathrm{d}x\,\mathrm{d}y$.

Bivariate examples (Examples 6.1–6.3) and joint cumulative entropies (Definitions 6.2–6.3,
Remarks 6.1–6.2, and Proposition 6.2) appear in `BivariateExamples.lean`,
`BivariateSquareExample.lean`, and `BivariateEntropies.lean`.

## Main declarations

- `Papers.arxiv_2307_14290.jointSurvival_nonneg`,
  `Papers.arxiv_2307_14290.jointCdf_add_jointSurvival_le_one`,
  `Papers.arxiv_2307_14290.jointSurvival_le_one`,
  `Papers.arxiv_2307_14290.measurable_jointCdf`,
  `Papers.arxiv_2307_14290.measurable_jointSurvival`
- `Papers.arxiv_2307_14290.bivariateSupportDomain`,
  `Papers.arxiv_2307_14290.bivariateCigf`, `Papers.arxiv_2307_14290.bivariateCigfDomain`
- `Papers.arxiv_2307_14290.bivariateSupportDomain_prod`,
  `Papers.arxiv_2307_14290.bivariateCigf_prod`,
  `Papers.arxiv_2307_14290.mem_bivariateCigfDomain_prod_iff`
- `Papers.arxiv_2307_14290.bivariateOddsFun`,
  `Papers.arxiv_2307_14290.bivariateOddsCigfDomain`,
  `Papers.arxiv_2307_14290.bivariateCigf_neg_self_eq_integral_bivariateOddsFun`

## Source correspondence

Formalizes `paper_arXiv.tex` (`arXiv:2307.14290v2`):
- Definition 6.1 (`\label{def G_(X,Y)}`, lines 1437–1457).
- Proposition 6.1 (lines 1557–1563).
- Eq. `\eqref{eq:odd2d}` (lines 1697–1711).

## Source notes

See `Papers/arxiv_2307_14290/README.md` (`## Formalization Notes`) for source notes elsewhere.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2307_14290

/-! ### Bivariate cumulative information generating function (Definition 6.1) -/

section CoreBivariateCigf

/-- `ProbabilityTheory.jointSurvival μ x y` is everywhere nonnegative. -/
theorem jointSurvival_nonneg (μ : Measure (ℝ × ℝ)) (x y : ℝ) :
    0 ≤ ProbabilityTheory.jointSurvival μ x y := by
  rw [ProbabilityTheory.jointSurvival_def]
  exact measureReal_nonneg

/-- For a probability measure, `ProbabilityTheory.jointCdf μ x y +
ProbabilityTheory.jointSurvival μ x y ≤ 1`. -/
theorem jointCdf_add_jointSurvival_le_one (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (x y : ℝ) : ProbabilityTheory.jointCdf μ x y + ProbabilityTheory.jointSurvival μ x y ≤ 1 := by
  have hdisj : Disjoint (Set.Iic x ×ˢ Set.Iic y) (Set.Ioi x ×ˢ Set.Ioi y) :=
    Set.disjoint_left.mpr fun q hq1 hq2 ↦ not_le.mpr hq2.1 hq1.1
  have hm2 : MeasurableSet (Set.Ioi x ×ˢ Set.Ioi y) := measurableSet_Ioi.prod measurableSet_Ioi
  rw [ProbabilityTheory.jointCdf_def, ProbabilityTheory.jointSurvival_def,
    ← measureReal_union hdisj hm2]
  exact measureReal_le_one

/-- For a probability measure, `ProbabilityTheory.jointSurvival μ x y ≤ 1`. -/
theorem jointSurvival_le_one (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] (x y : ℝ) :
    ProbabilityTheory.jointSurvival μ x y ≤ 1 := by
  linarith [jointCdf_add_jointSurvival_le_one μ x y, ProbabilityTheory.jointCdf_nonneg μ x y]

/-- `fun p : ℝ × ℝ ↦ ProbabilityTheory.jointCdf μ p.1 p.2` is Borel measurable for every finite
planar measure `μ`. -/
@[fun_prop]
theorem measurable_jointCdf (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] :
    Measurable (fun p : ℝ × ℝ ↦ ProbabilityTheory.jointCdf μ p.1 p.2) := by
  let approx : ℕ → ℝ × ℝ → ℝ := fun n p ↦
    ProbabilityTheory.jointCdf μ
      ((Int.ceil ((2 : ℝ) ^ n * p.1) : ℝ) / (2 : ℝ) ^ n)
      ((Int.ceil ((2 : ℝ) ^ n * p.2) : ℝ) / (2 : ℝ) ^ n)
  have hmeas_n : ∀ n : ℕ, Measurable (approx n) := fun n ↦ by
    let idx : ℝ × ℝ → ℤ × ℤ := fun p ↦
      (Int.ceil ((2 : ℝ) ^ n * p.1), Int.ceil ((2 : ℝ) ^ n * p.2))
    have hidx : Measurable idx :=
      (Int.measurable_ceil.comp (measurable_const.mul measurable_fst)).prodMk
        (Int.measurable_ceil.comp (measurable_const.mul measurable_snd))
    have hcomp : approx n = (fun z : ℤ × ℤ ↦
        ProbabilityTheory.jointCdf μ ((z.1 : ℝ) / (2 : ℝ) ^ n)
          ((z.2 : ℝ) / (2 : ℝ) ^ n)) ∘ idx := rfl
    rw [hcomp]
    exact Measurable.comp (measurable_of_countable _) hidx
  refine measurable_of_tendsto_metrizable hmeas_n (tendsto_pi_nhds.mpr fun p ↦ ?_)
  have hstep : ∀ (x : ℝ) (n : ℕ), (Int.ceil ((2 : ℝ) ^ (n + 1) * x) : ℝ) / (2 : ℝ) ^ (n + 1) ≤
      (Int.ceil ((2 : ℝ) ^ n * x) : ℝ) / (2 : ℝ) ^ n := fun x n ↦ by
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have h2n1 : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
    rw [div_le_div_iff₀ h2n1 h2n]
    have hceil : Int.ceil ((2 : ℝ) ^ (n + 1) * x) ≤ 2 * Int.ceil ((2 : ℝ) ^ n * x) := by
      rw [Int.ceil_le, Int.cast_mul, Int.cast_two, pow_succ']
      have hle := Int.le_ceil ((2 : ℝ) ^ n * x)
      linarith
    calc (Int.ceil ((2 : ℝ) ^ (n + 1) * x) : ℝ) * (2 : ℝ) ^ n
        ≤ ((2 * Int.ceil ((2 : ℝ) ^ n * x) : ℤ) : ℝ) * (2 : ℝ) ^ n := by gcongr
      _ = (Int.ceil ((2 : ℝ) ^ n * x) : ℝ) * (2 : ℝ) ^ (n + 1) := by
          push_cast; rw [pow_succ']; ring
  have hlim : ∀ x : ℝ,
      Tendsto (fun n : ℕ ↦ (Int.ceil ((2 : ℝ) ^ n * x) : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 x) :=
    fun x ↦ by
      have ht_half : Tendsto (fun n : ℕ ↦ x + (1 / 2 : ℝ) ^ n) atTop (𝓝 (x + 0)) :=
        tendsto_const_nhds.add (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      rw [add_zero] at ht_half
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_half (fun n ↦ ?_)
        (fun n ↦ ?_)
      · rw [le_div_iff₀ (by positivity), mul_comm]
        exact Int.le_ceil _
      · have h1 : (Int.ceil ((2 : ℝ) ^ n * x) : ℝ) < (2 : ℝ) ^ n * x + 1 := Int.ceil_lt_add_one _
        rw [div_le_iff₀ (by positivity), add_mul, one_div, inv_pow, inv_mul_cancel₀ (by positivity)]
        linarith
  exact ProbabilityTheory.tendsto_jointCdf_of_antitone μ
    (antitone_nat_of_succ_le (hstep p.1)) (antitone_nat_of_succ_le (hstep p.2))
    (hlim p.1) (hlim p.2)

/-- `fun p : ℝ × ℝ ↦ ProbabilityTheory.jointSurvival μ p.1 p.2` is Borel measurable for every
finite planar measure `μ`. -/
@[fun_prop]
theorem measurable_jointSurvival (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] :
    Measurable (fun p : ℝ × ℝ ↦ ProbabilityTheory.jointSurvival μ p.1 p.2) := by
  let approx : ℕ → ℝ × ℝ → ℝ := fun n p ↦
    ProbabilityTheory.jointSurvival μ
      (((Int.floor ((2 : ℝ) ^ n * p.1) + 1 : ℤ) : ℝ) / (2 : ℝ) ^ n)
      (((Int.floor ((2 : ℝ) ^ n * p.2) + 1 : ℤ) : ℝ) / (2 : ℝ) ^ n)
  have hmeas_n : ∀ n : ℕ, Measurable (approx n) := fun n ↦ by
    let idx : ℝ × ℝ → ℤ × ℤ := fun p ↦
      (Int.floor ((2 : ℝ) ^ n * p.1) + 1, Int.floor ((2 : ℝ) ^ n * p.2) + 1)
    have hidx : Measurable idx :=
      ((Int.measurable_floor.comp (measurable_const.mul measurable_fst)).add_const 1).prodMk
        ((Int.measurable_floor.comp (measurable_const.mul measurable_snd)).add_const 1)
    have hcomp : approx n = (fun z : ℤ × ℤ ↦
        ProbabilityTheory.jointSurvival μ ((z.1 : ℝ) / (2 : ℝ) ^ n)
          ((z.2 : ℝ) / (2 : ℝ) ^ n)) ∘ idx := rfl
    rw [hcomp]
    exact Measurable.comp (measurable_of_countable _) hidx
  refine measurable_of_tendsto_metrizable hmeas_n (tendsto_pi_nhds.mpr fun p ↦ ?_)
  let a : ℕ → ℝ → ℝ := fun n x ↦
    ((Int.floor ((2 : ℝ) ^ n * x) + 1 : ℤ) : ℝ) / (2 : ℝ) ^ n
  let S : ℕ → Set (ℝ × ℝ) := fun n ↦ Set.Ioi (a n p.1) ×ˢ Set.Ioi (a n p.2)
  have ha_step : ∀ (n : ℕ) (x : ℝ), a (n + 1) x ≤ a n x := fun n x ↦ by
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have h2n1 : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
    dsimp only [a]
    rw [div_le_div_iff₀ h2n1 h2n]
    have hfl : Int.floor ((2 : ℝ) ^ (n + 1) * x) + 1 ≤
        2 * (Int.floor ((2 : ℝ) ^ n * x) + 1) := by
      have hlt : Int.floor ((2 : ℝ) ^ (n + 1) * x) <
          2 * (Int.floor ((2 : ℝ) ^ n * x) + 1) := by
        rw [Int.floor_lt]
        have h1 := Int.lt_floor_add_one ((2 : ℝ) ^ n * x)
        push_cast
        rw [pow_succ']
        linarith
      omega
    calc ((Int.floor ((2 : ℝ) ^ (n + 1) * x) + 1 : ℤ) : ℝ) * (2 : ℝ) ^ n
        ≤ ((2 * (Int.floor ((2 : ℝ) ^ n * x) + 1) : ℤ) : ℝ) * (2 : ℝ) ^ n := by gcongr
      _ = ((Int.floor ((2 : ℝ) ^ n * x) + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (n + 1) := by
          push_cast; rw [pow_succ']; ring
  have hS_mono : Monotone S := monotone_nat_of_le_succ fun n q hq ↦
    ⟨(ha_step n p.1).trans_lt hq.1, (ha_step n p.2).trans_lt hq.2⟩
  have hx_lt_a : ∀ (n : ℕ) (x : ℝ), x < a n x := fun n x ↦ by
    dsimp only [a]
    rw [lt_div_iff₀ (by positivity), mul_comm, Int.cast_add, Int.cast_one]
    exact Int.lt_floor_add_one _
  have ha_le_add : ∀ (n : ℕ) (x : ℝ), a n x ≤ x + 1 / (2 : ℝ) ^ n := fun n x ↦ by
    dsimp only [a]
    rw [div_le_iff₀ (by positivity), add_mul, one_div, inv_mul_cancel₀ (by positivity),
      Int.cast_add, Int.cast_one]
    have hle := Int.floor_le ((2 : ℝ) ^ n * x)
    linarith
  have hS_union : (⋃ n : ℕ, S n) = Set.Ioi p.1 ×ˢ Set.Ioi p.2 := by
    ext q
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_Ioi, S]
    constructor
    · rintro ⟨n, h1, h2⟩
      exact ⟨(hx_lt_a n p.1).trans h1, (hx_lt_a n p.2).trans h2⟩
    · rintro ⟨hq1, hq2⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (sub_pos.mpr hq1) (sub_pos.mpr hq2))
      have hpow : 1 / (2 : ℝ) ^ n ≤ 1 / ((n : ℝ) + 1) := by
        have hn2 : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
          have : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
          exact_mod_cast this
        exact one_div_le_one_div_of_le (by positivity) hn2
      refine ⟨n, ?_, ?_⟩
      · exact (ha_le_add n p.1).trans_lt (by linarith [hpow, lt_min_iff.mp hn |>.1])
      · exact (ha_le_add n p.2).trans_lt (by linarith [hpow, lt_min_iff.mp hn |>.2])
  have htend : Tendsto (fun n ↦ μ (S n)) atTop (𝓝 (μ (⋃ n : ℕ, S n))) :=
    tendsto_measure_iUnion_atTop hS_mono
  rw [hS_union] at htend
  simp only [approx, ProbabilityTheory.jointSurvival_def, measureReal_def]
  exact (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp htend

/-- Active bivariate support domain
$\mathcal{S}_{(X,Y)} = \{(x, y) \in \mathbb{R}^2 : F(x, y) > 0 \land \overline{F}(x, y) > 0\}$
(Definition 6.1). -/
def bivariateSupportDomain (μ : Measure (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ |
    0 < ProbabilityTheory.jointCdf μ p.1 p.2 ∧ 0 < ProbabilityTheory.jointSurvival μ p.1 p.2}

/-- Definitional expansion of `bivariateSupportDomain`. -/
theorem bivariateSupportDomain_def (μ : Measure (ℝ × ℝ)) :
    bivariateSupportDomain μ =
      {p : ℝ × ℝ |
        0 < ProbabilityTheory.jointCdf μ p.1 p.2 ∧ 0 < ProbabilityTheory.jointSurvival μ p.1 p.2} :=
  by rfl

/-- Membership characterization for `bivariateSupportDomain`. -/
@[simp, grind =]
theorem mem_bivariateSupportDomain_iff {μ : Measure (ℝ × ℝ)} {p : ℝ × ℝ} :
    p ∈ bivariateSupportDomain μ ↔
      0 < ProbabilityTheory.jointCdf μ p.1 p.2 ∧
        0 < ProbabilityTheory.jointSurvival μ p.1 p.2 := by
  rfl

/-- `bivariateSupportDomain μ` is Borel measurable for every finite planar measure `μ`. -/
@[measurability]
theorem measurableSet_bivariateSupportDomain (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] :
    MeasurableSet (bivariateSupportDomain μ) :=
  (measurableSet_lt measurable_const (measurable_jointCdf μ)).inter
    (measurableSet_lt measurable_const (measurable_jointSurvival μ))

/-- On `bivariateSupportDomain μ` for a probability measure, `jointCdf μ p.1 p.2 ∈ (0, 1)`. -/
theorem jointCdf_mem_Ioo_of_mem_bivariateSupportDomain {μ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure μ] {p : ℝ × ℝ} (hp : p ∈ bivariateSupportDomain μ) :
    ProbabilityTheory.jointCdf μ p.1 p.2 ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨hp.1, by linarith [jointCdf_add_jointSurvival_le_one μ p.1 p.2, hp.2]⟩

/-- On `bivariateSupportDomain μ` for a probability measure,
`jointSurvival μ p.1 p.2 ∈ (0, 1)`. -/
theorem jointSurvival_mem_Ioo_of_mem_bivariateSupportDomain {μ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure μ] {p : ℝ × ℝ} (hp : p ∈ bivariateSupportDomain μ) :
    ProbabilityTheory.jointSurvival μ p.1 p.2 ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨hp.2, by linarith [jointCdf_add_jointSurvival_le_one μ p.1 p.2, hp.1]⟩

/-- Two-dimensional cumulative information generating function
$G_{(X,Y)}(\alpha, \beta) =
\iint_{\mathcal{S}_{(X,Y)}} [F(x, y)]^\alpha [\overline{F}(x, y)]^\beta\,\mathrm{d}x\,\mathrm{d}y$
(Definition 6.1). -/
noncomputable def bivariateCigf (μ : Measure (ℝ × ℝ)) (α β : ℝ) : ℝ :=
  ∫ p in bivariateSupportDomain μ,
    ProbabilityTheory.jointCdf μ p.1 p.2 ^ α * ProbabilityTheory.jointSurvival μ p.1 p.2 ^ β

/-- Definitional expansion of `bivariateCigf`. -/
theorem bivariateCigf_def (μ : Measure (ℝ × ℝ)) (α β : ℝ) :
    bivariateCigf μ α β =
      ∫ p in bivariateSupportDomain μ,
        ProbabilityTheory.jointCdf μ p.1 p.2 ^ α *
          ProbabilityTheory.jointSurvival μ p.1 p.2 ^ β := by
  rfl

/-- Finiteness domain
$D_{(X,Y)} = \{(\alpha, \beta) \in \mathbb{R}^2 : G_{(X,Y)}(\alpha, \beta) < +\infty\}$
(Definition 6.1). -/
def bivariateCigfDomain (μ : Measure (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ |
    IntegrableOn
      (fun p : ℝ × ℝ ↦
        ProbabilityTheory.jointCdf μ p.1 p.2 ^ q.1 *
          ProbabilityTheory.jointSurvival μ p.1 p.2 ^ q.2)
      (bivariateSupportDomain μ)}

/-- Membership characterization for `bivariateCigfDomain`. -/
@[simp, grind =]
theorem mem_bivariateCigfDomain_iff {μ : Measure (ℝ × ℝ)} {q : ℝ × ℝ} :
    q ∈ bivariateCigfDomain μ ↔
      IntegrableOn
        (fun p : ℝ × ℝ ↦
          ProbabilityTheory.jointCdf μ p.1 p.2 ^ q.1 *
            ProbabilityTheory.jointSurvival μ p.1 p.2 ^ q.2)
        (bivariateSupportDomain μ) := by
  rfl

/-- `bivariateCigf μ α β` is always nonnegative. -/
theorem bivariateCigf_nonneg (μ : Measure (ℝ × ℝ)) (α β : ℝ) : 0 ≤ bivariateCigf μ α β := by
  rw [bivariateCigf_def]
  exact integral_nonneg fun p ↦
    mul_nonneg (Real.rpow_nonneg (ProbabilityTheory.jointCdf_nonneg μ p.1 p.2) _)
      (Real.rpow_nonneg (jointSurvival_nonneg μ p.1 p.2) _)

/-- Upward monotonicity of `bivariateCigfDomain` in both exponents. -/
theorem bivariateCigfDomain_mono {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    {α₁ α₂ β₁ β₂ : ℝ} (hα : α₁ ≤ α₂) (hβ : β₁ ≤ β₂)
    (h : (α₁, β₁) ∈ bivariateCigfDomain μ) : (α₂, β₂) ∈ bivariateCigfDomain μ := by
  rw [mem_bivariateCigfDomain_iff] at h ⊢
  refine h.mono' ?_ ?_
  · exact (((measurable_jointCdf μ).pow_const α₂).mul
      ((measurable_jointSurvival μ).pow_const β₂)).aestronglyMeasurable.restrict
  · filter_upwards [ae_restrict_mem (measurableSet_bivariateSupportDomain μ)] with p hp
    have hc := jointCdf_mem_Ioo_of_mem_bivariateSupportDomain hp
    have hs := jointSurvival_mem_Ioo_of_mem_bivariateSupportDomain hp
    rw [Real.norm_of_nonneg
      (mul_nonneg (Real.rpow_nonneg hc.1.le _) (Real.rpow_nonneg hs.1.le _))]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hc.1 hc.2.le hα)
      (Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2.le hβ) (Real.rpow_nonneg hs.1.le _)
      (Real.rpow_nonneg hc.1.le _)

/-- For a nondegenerate planar distribution whose `bivariateSupportDomain` has positive Lebesgue
measure, `bivariateCigf μ α β` is strictly positive on `bivariateCigfDomain μ`. -/
theorem bivariateCigf_pos_of_nondegenerate {μ : Measure (ℝ × ℝ)}
    (hpos : 0 < volume (bivariateSupportDomain μ)) {α β : ℝ}
    (hdom : (α, β) ∈ bivariateCigfDomain μ) : 0 < bivariateCigf μ α β := by
  rw [bivariateCigf_def]
  rw [mem_bivariateCigfDomain_iff] at hdom
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun p : ℝ × ℝ ↦
      mul_nonneg (Real.rpow_nonneg (ProbabilityTheory.jointCdf_nonneg μ p.1 p.2) _)
        (Real.rpow_nonneg (jointSurvival_nonneg μ p.1 p.2) _)) hdom).mpr ?_
  have hsupp : Function.support
      (fun p : ℝ × ℝ ↦
        ProbabilityTheory.jointCdf μ p.1 p.2 ^ α *
          ProbabilityTheory.jointSurvival μ p.1 p.2 ^ β) ∩
      bivariateSupportDomain μ = bivariateSupportDomain μ := by
    ext p
    simp only [Set.mem_inter_iff, Function.mem_support, and_iff_right_iff_imp]
    intro hp
    exact (mul_pos (Real.rpow_pos_of_pos hp.1 _) (Real.rpow_pos_of_pos hp.2 _)).ne'
  rw [hsupp]
  exact hpos

end CoreBivariateCigf

/-! ### Independence factorization (Proposition 6.1) -/

section ProdIndependence

/-- Active support domain of a product probability measure equals the Cartesian product of the
marginal support intervals. -/
theorem bivariateSupportDomain_prod (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] :
    bivariateSupportDomain (μ₁.prod μ₂) = supportInterval μ₁ ×ˢ supportInterval μ₂ := by
  ext p
  simp only [mem_bivariateSupportDomain_iff, Set.mem_prod, mem_supportInterval_iff,
    ProbabilityTheory.jointCdf_prod, ProbabilityTheory.jointSurvival_prod, ← survivalFun_def]
  constructor
  · rintro ⟨hc, hs⟩
    have hc1 : 0 < cdf μ₁ p.1 := by
      by_contra h
      have h0 : cdf μ₁ p.1 = 0 := le_antisymm (not_lt.mp h) (cdf_nonneg μ₁ p.1)
      rw [h0, zero_mul] at hc
      exact lt_irrefl 0 hc
    have hc2 : 0 < cdf μ₂ p.2 := by
      by_contra h
      have h0 : cdf μ₂ p.2 = 0 := le_antisymm (not_lt.mp h) (cdf_nonneg μ₂ p.2)
      rw [h0, mul_zero] at hc
      exact lt_irrefl 0 hc
    have hs1 : 0 < survivalFun μ₁ p.1 := by
      by_contra h
      have h0 : survivalFun μ₁ p.1 = 0 := le_antisymm (not_lt.mp h) (survivalFun_nonneg μ₁ p.1)
      rw [h0, zero_mul] at hs
      exact lt_irrefl 0 hs
    have hs2 : 0 < survivalFun μ₂ p.2 := by
      by_contra h
      have h0 : survivalFun μ₂ p.2 = 0 := le_antisymm (not_lt.mp h) (survivalFun_nonneg μ₂ p.2)
      rw [h0, mul_zero] at hs
      exact lt_irrefl 0 hs
    exact ⟨⟨hc1, hs1⟩, ⟨hc2, hs2⟩⟩
  · rintro ⟨⟨hc1, hs1⟩, ⟨hc2, hs2⟩⟩
    exact ⟨mul_pos hc1 hc2, mul_pos hs1 hs2⟩

/-- Product of marginal CIGF finiteness domains lies in `bivariateCigfDomain (μ₁.prod μ₂)`. -/
theorem mem_bivariateCigfDomain_prod {μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] {α β : ℝ} (h₁ : (α, β) ∈ cigfDomain μ₁)
    (h₂ : (α, β) ∈ cigfDomain μ₂) :
    (α, β) ∈ bivariateCigfDomain (μ₁.prod μ₂) := by
  rw [mem_bivariateCigfDomain_iff, bivariateSupportDomain_prod]
  rw [mem_cigfDomain_iff] at h₁ h₂
  have hprod : IntegrableOn
      (fun p : ℝ × ℝ ↦ (cdf μ₁ p.1 ^ α * survivalFun μ₁ p.1 ^ β) *
        (cdf μ₂ p.2 ^ α * survivalFun μ₂ p.2 ^ β))
      (supportInterval μ₁ ×ˢ supportInterval μ₂) volume := by
    change Integrable (fun p : ℝ × ℝ ↦ (cdf μ₁ p.1 ^ α * survivalFun μ₁ p.1 ^ β) *
        (cdf μ₂ p.2 ^ α * survivalFun μ₂ p.2 ^ β))
      (volume.restrict (supportInterval μ₁ ×ˢ supportInterval μ₂))
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact h₁.mul_prod h₂
  refine hprod.congr_fun (fun p _ ↦ ?_)
    ((measurableSet_supportInterval μ₁).prod (measurableSet_supportInterval μ₂))
  rw [ProbabilityTheory.jointCdf_prod, ProbabilityTheory.jointSurvival_prod, ← survivalFun_def,
    ← survivalFun_def, Real.mul_rpow (cdf_nonneg μ₁ _) (cdf_nonneg μ₂ _),
    Real.mul_rpow (survivalFun_nonneg μ₁ _) (survivalFun_nonneg μ₂ _)]
  ring

/-- Characterization of `bivariateCigfDomain (μ₁.prod μ₂)` for nondegenerate marginals. -/
theorem mem_bivariateCigfDomain_prod_iff {μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] (hpos₁ : 0 < volume (supportInterval μ₁))
    (hpos₂ : 0 < volume (supportInterval μ₂)) {α β : ℝ} :
    (α, β) ∈ bivariateCigfDomain (μ₁.prod μ₂) ↔
      (α, β) ∈ cigfDomain μ₁ ∧ (α, β) ∈ cigfDomain μ₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ mem_bivariateCigfDomain_prod h₁ h₂⟩
  rw [mem_bivariateCigfDomain_iff, bivariateSupportDomain_prod] at h
  have hm₁ := measurableSet_supportInterval μ₁
  have hm₂ := measurableSet_supportInterval μ₂
  let ν₁ : Measure ℝ := volume.restrict (supportInterval μ₁)
  let ν₂ : Measure ℝ := volume.restrict (supportInterval μ₂)
  let f : ℝ → ℝ := fun x ↦ cdf μ₁ x ^ α * survivalFun μ₁ x ^ β
  let g : ℝ → ℝ := fun y ↦ cdf μ₂ y ^ α * survivalFun μ₂ y ^ β
  have hf_meas : Measurable f :=
    ((monotone_cdf μ₁).measurable.pow_const α).mul
      ((measurable_survivalFun μ₁).pow_const β)
  have hg_meas : Measurable g :=
    ((monotone_cdf μ₂).measurable.pow_const α).mul
      ((measurable_survivalFun μ₂).pow_const β)
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (ν₁.prod ν₂) := by
    have heq : EqOn
        (fun p : ℝ × ℝ ↦
          ProbabilityTheory.jointCdf (μ₁.prod μ₂) p.1 p.2 ^ α *
            ProbabilityTheory.jointSurvival (μ₁.prod μ₂) p.1 p.2 ^ β)
        (fun p : ℝ × ℝ ↦ f p.1 * g p.2)
        (supportInterval μ₁ ×ˢ supportInterval μ₂) := fun p _ ↦ by
      dsimp only [f, g]
      rw [ProbabilityTheory.jointCdf_prod, ProbabilityTheory.jointSurvival_prod, ← survivalFun_def,
        ← survivalFun_def, Real.mul_rpow (cdf_nonneg μ₁ _) (cdf_nonneg μ₂ _),
        Real.mul_rpow (survivalFun_nonneg μ₁ _) (survivalFun_nonneg μ₂ _)]
      ring
    have h1 := h.congr_fun heq (hm₁.prod hm₂)
    change Integrable (fun p : ℝ × ℝ ↦ f p.1 * g p.2)
      (volume.restrict (supportInterval μ₁ ×ˢ supportInterval μ₂)) at h1
    rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at h1
  have hprod_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (ν₁.prod ν₂) :=
    ((hf_meas.comp measurable_fst).mul (hg_meas.comp measurable_snd)).aestronglyMeasurable
  obtain ⟨hae, hint_outer⟩ := (integrable_prod_iff hprod_meas).mp hint_prod
  have hne₁ : {x : ℝ | Integrable (fun y ↦ f x * g y) ν₂ ∧ x ∈ supportInterval μ₁}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : supportInterval μ₁ ⊆ {x : ℝ | ¬ Integrable (fun y ↦ f x * g y) ν₂} := by
      intro x hx hint_x
      exact Set.notMem_empty x (hemp ▸ ⟨hint_x, hx⟩)
    have h0 : ν₁ (supportInterval μ₁) = 0 :=
      measure_mono_null hsub (ae_iff.mp hae)
    have hvol : ν₁ (supportInterval μ₁) = volume (supportInterval μ₁) :=
      Measure.restrict_apply_self volume (supportInterval μ₁)
    rw [hvol] at h0
    exact hpos₁.ne' h0
  rcases hne₁ with ⟨x₀, hint_x₀, hx₀⟩
  rw [mem_supportInterval_iff] at hx₀
  have hfx₀_pos : 0 < f x₀ :=
    mul_pos (Real.rpow_pos_of_pos hx₀.1 α) (Real.rpow_pos_of_pos hx₀.2 β)
  have hg_int : Integrable g ν₂ := by
    have hcm : Integrable (fun y ↦ f x₀ * g y) ν₂ := hint_x₀
    rwa [integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hfx₀_pos.ne')] at hcm
  have hc_pos : 0 < ∫ y, ‖g y‖ ∂ν₂ := by
    have hsupp_eq : Function.support (fun y ↦ ‖g y‖) ∩ supportInterval μ₂ = supportInterval μ₂ := by
      ext y
      simp only [Set.mem_inter_iff, Function.mem_support, norm_ne_zero_iff,
        and_iff_right_iff_imp, mem_supportInterval_iff]
      intro hy
      exact (mul_pos (Real.rpow_pos_of_pos hy.1 α) (Real.rpow_pos_of_pos hy.2 β)).ne'
    have hnonneg_g : ∀ᵐ y ∂ν₂, (0 : ℝ) ≤ ‖g y‖ :=
      Filter.Eventually.of_forall fun _ ↦ norm_nonneg _
    change 0 < ∫ y in supportInterval μ₂, ‖g y‖
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnonneg_g hg_int.norm, hsupp_eq]
    exact hpos₂
  have hf_norm_int : Integrable (fun x ↦ ‖f x‖) ν₁ := by
    have houter_eq : (fun x ↦ ∫ y, ‖f x * g y‖ ∂ν₂) = fun x ↦ ‖f x‖ * ∫ y, ‖g y‖ ∂ν₂ := by
      ext x
      simp_rw [norm_mul, integral_const_mul]
    rw [houter_eq] at hint_outer
    exact (integrable_mul_const_iff (isUnit_iff_ne_zero.mpr hc_pos.ne')
      (fun x ↦ ‖f x‖)).mp hint_outer
  have hf_int : Integrable f ν₁ :=
    (hf_norm_int.mono hf_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by simp))
  rw [mem_cigfDomain_iff, mem_cigfDomain_iff]
  exact ⟨hf_int, hg_int⟩

/-- Proposition 6.1: For independent random variables $X$ and $Y$ (modeled as a product
probability measure $\mu_1 \otimes \mu_2$), the bivariate CIGF factors as
$G_{(X,Y)}(\alpha, \beta) = G_X(\alpha, \beta)\,G_Y(\alpha, \beta)$. -/
theorem bivariateCigf_prod (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (α β : ℝ) :
    bivariateCigf (μ₁.prod μ₂) α β = cigf μ₁ α β * cigf μ₂ α β := by
  rw [bivariateCigf_def, bivariateSupportDomain_prod, cigf_def, cigf_def]
  have heq : EqOn
      (fun p : ℝ × ℝ ↦
        ProbabilityTheory.jointCdf (μ₁.prod μ₂) p.1 p.2 ^ α *
          ProbabilityTheory.jointSurvival (μ₁.prod μ₂) p.1 p.2 ^ β)
      (fun p : ℝ × ℝ ↦ (cdf μ₁ p.1 ^ α * survivalFun μ₁ p.1 ^ β) *
        (cdf μ₂ p.2 ^ α * survivalFun μ₂ p.2 ^ β))
      (supportInterval μ₁ ×ˢ supportInterval μ₂) := fun p _ ↦ by
    dsimp only
    rw [ProbabilityTheory.jointCdf_prod, ProbabilityTheory.jointSurvival_prod, ← survivalFun_def,
      ← survivalFun_def, Real.mul_rpow (cdf_nonneg μ₁ _) (cdf_nonneg μ₂ _),
      Real.mul_rpow (survivalFun_nonneg μ₁ _) (survivalFun_nonneg μ₂ _)]
    ring
  rw [setIntegral_congr_fun ((measurableSet_supportInterval μ₁).prod
    (measurableSet_supportInterval μ₂)) heq, Measure.volume_eq_prod]
  exact setIntegral_prod_mul (fun x ↦ cdf μ₁ x ^ α * survivalFun μ₁ x ^ β)
    (fun y ↦ cdf μ₂ y ^ α * survivalFun μ₂ y ^ β) (supportInterval μ₁) (supportInterval μ₂)

end ProdIndependence

/-! ### Two-dimensional odds function (Eq. 43) -/

section BivariateOdds

/-- Two-dimensional odds function $\theta(x, y) = \overline{F}(x, y) / F(x, y)$
(Eq. `\eqref{eq:odd2d}`). -/
noncomputable def bivariateOddsFun (μ : Measure (ℝ × ℝ)) (p : ℝ × ℝ) : ℝ :=
  ProbabilityTheory.jointSurvival μ p.1 p.2 / ProbabilityTheory.jointCdf μ p.1 p.2

/-- Definitional expansion of `bivariateOddsFun`. -/
theorem bivariateOddsFun_def (μ : Measure (ℝ × ℝ)) (p : ℝ × ℝ) :
    bivariateOddsFun μ p =
      ProbabilityTheory.jointSurvival μ p.1 p.2 / ProbabilityTheory.jointCdf μ p.1 p.2 := by
  rfl

/-- `bivariateOddsFun μ p` is always nonnegative. -/
theorem bivariateOddsFun_nonneg (μ : Measure (ℝ × ℝ)) (p : ℝ × ℝ) :
    0 ≤ bivariateOddsFun μ p :=
  div_nonneg (jointSurvival_nonneg μ p.1 p.2) (ProbabilityTheory.jointCdf_nonneg μ p.1 p.2)

/-- On `bivariateSupportDomain μ`, `bivariateOddsFun μ p` is strictly positive. -/
theorem bivariateOddsFun_pos_of_mem_bivariateSupportDomain {μ : Measure (ℝ × ℝ)} {p : ℝ × ℝ}
    (hp : p ∈ bivariateSupportDomain μ) : 0 < bivariateOddsFun μ p :=
  div_pos hp.2 hp.1

/-- Finiteness domain
$D_{(X,Y),\theta} = \{\beta \in \mathbb{R} : G_{(X,Y)}(-\beta, \beta) < \infty\}$
for the two-dimensional odds-function representation. -/
def bivariateOddsCigfDomain (μ : Measure (ℝ × ℝ)) : Set ℝ :=
  {β : ℝ | (-β, β) ∈ bivariateCigfDomain μ}

/-- Definitional expansion of `bivariateOddsCigfDomain`. -/
theorem bivariateOddsCigfDomain_def (μ : Measure (ℝ × ℝ)) :
    bivariateOddsCigfDomain μ = {β : ℝ | (-β, β) ∈ bivariateCigfDomain μ} := by rfl

/-- Membership characterization for `bivariateOddsCigfDomain`. -/
@[simp, grind =]
theorem mem_bivariateOddsCigfDomain_iff {μ : Measure (ℝ × ℝ)} {β : ℝ} :
    β ∈ bivariateOddsCigfDomain μ ↔ (-β, β) ∈ bivariateCigfDomain μ := by rfl

/-- First 2D odds-function representation of the bivariate CIGF:
$G_{(X,Y)}(\alpha, \beta) = \iint_{\mathcal{S}_{(X,Y)}}
[F(x, y)]^{\alpha + \beta} [\theta(x, y)]^\beta\,\mathrm{d}x\,\mathrm{d}y$. -/
theorem bivariateCigf_eq_integral_bivariateOddsFun_left (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    (α β : ℝ) :
    bivariateCigf μ α β =
      ∫ p in bivariateSupportDomain μ,
        ProbabilityTheory.jointCdf μ p.1 p.2 ^ (α + β) * bivariateOddsFun μ p ^ β := by
  rw [bivariateCigf_def]
  refine setIntegral_congr_fun (measurableSet_bivariateSupportDomain μ) fun p hp ↦ ?_
  rw [bivariateOddsFun_def,
    Real.div_rpow (jointSurvival_nonneg μ p.1 p.2) (ProbabilityTheory.jointCdf_nonneg μ p.1 p.2),
    Real.rpow_add hp.1, mul_assoc, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hp.1 β).ne']

/-- Second 2D odds-function representation of the bivariate CIGF:
$G_{(X,Y)}(\alpha, \beta) = \iint_{\mathcal{S}_{(X,Y)}}
[\theta(x, y)]^{-\alpha} [\overline{F}(x, y)]^{\alpha + \beta}\,\mathrm{d}x\,\mathrm{d}y$. -/
theorem bivariateCigf_eq_integral_bivariateOddsFun_right (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    (α β : ℝ) :
    bivariateCigf μ α β =
      ∫ p in bivariateSupportDomain μ,
        bivariateOddsFun μ p ^ (-α) * ProbabilityTheory.jointSurvival μ p.1 p.2 ^ (α + β) := by
  rw [bivariateCigf_def]
  refine setIntegral_congr_fun (measurableSet_bivariateSupportDomain μ) fun p hp ↦ ?_
  rw [bivariateOddsFun_def,
    Real.div_rpow (jointSurvival_nonneg μ p.1 p.2) (ProbabilityTheory.jointCdf_nonneg μ p.1 p.2),
    Real.rpow_neg (ProbabilityTheory.jointCdf_nonneg μ p.1 p.2),
    Real.rpow_neg (jointSurvival_nonneg μ p.1 p.2), Real.rpow_add hp.2]
  have ha : ProbabilityTheory.jointCdf μ p.1 p.2 ^ α ≠ 0 := (Real.rpow_pos_of_pos hp.1 α).ne'
  have hb : ProbabilityTheory.jointSurvival μ p.1 p.2 ^ α ≠ 0 := (Real.rpow_pos_of_pos hp.2 α).ne'
  field_simp

/-- Anti-diagonal 2D odds-function identity (Eq. `\eqref{eq:odd2d}` consequence):
$G_{(X,Y)}(-\beta, \beta) =
\iint_{\mathcal{S}_{(X,Y)}} [\theta(x, y)]^\beta\,\mathrm{d}x\,\mathrm{d}y$. -/
theorem bivariateCigf_neg_self_eq_integral_bivariateOddsFun (μ : Measure (ℝ × ℝ))
    [IsFiniteMeasure μ] (β : ℝ) :
    bivariateCigf μ (-β) β = ∫ p in bivariateSupportDomain μ, bivariateOddsFun μ p ^ β := by
  rw [bivariateCigf_eq_integral_bivariateOddsFun_left]
  refine setIntegral_congr_fun (measurableSet_bivariateSupportDomain μ) fun p _ ↦ ?_
  simp

end BivariateOdds

end Papers.arxiv_2307_14290
