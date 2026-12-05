module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sergio Palomo and Jamol Pender,
"The Maximum Overlap Time in the M/M/1 Queue", arXiv:2311.04387 (v1),
https://arxiv.org/abs/2311.04387v1. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2311_04387.MaxOverlap
public import Papers.arxiv_2311_04387.MinOverlap

/-!
# Laplace-Transform Statement Discrepancies and Joint Stationary Witness

Lean 4 formalization under standard Lean axioms comparing the steady-state overlap Laplace
transforms with the displayed expressions in Sergio Palomo and Jamol Pender, *The Maximum Overlap
Time in the M/M/1 Queue* (`arXiv:2311.04387v1`, <https://arxiv.org/abs/2311.04387v1>), together with
counterexamples on canonical stationary $M/M/1$ path spaces and a joint stationary witness.

## Mathematical scope

1. **Displayed Laplace expressions**: `printedMaxOverlapLaplace` and `printedMinAdjOverlapLaplace`.
2. **Maximum-overlap comparison and counterexamples**: equivalence with `mu - lam = 1` and
   stationary $M/M/1$ counterexamples at $(\lambda, \mu, \theta) = (1 / 2, 1, 1)$ and
   $(4 / 5, 1, 1 / 5)$ (where the displayed value $7 / 3$ exceeds $1$).
3. **Minimum-adjacent-overlap comparison and counterexamples**: equivalence with `mu - lam = 1`
   and stationary $M/M/1$ counterexamples at $(\lambda, \mu, \theta) = (1 / 2, 1, 1)$ and
   $(4 / 5, 1, 1 / 5)$ (where the displayed value $31 / 15$ exceeds $1$).
4. **Joint stationary $M/M/1$ witness**: simultaneous verification on
   `mm1StationaryPathMeasure (4 / 5) 1` of queue axioms, `expDiffPDFReal` density, and overlap
   tail probabilities, moments, variance, and Laplace transforms.

## Main declarations

- `printedMaxOverlapLaplace`, `printedMinAdjOverlapLaplace`.
- `Papers.arxiv_2311_04387.laplace_mm1MaxOverlap_eq_printed_iff`,
  `Papers.arxiv_2311_04387.laplace_mm1MaxOverlap_ne_printed_of_sub_ne_one`,
  `Papers.arxiv_2311_04387.stationary_maxOverlap_laplace_counterexample_half_one`,
  `Papers.arxiv_2311_04387.stationary_maxOverlap_laplace_gt_one_counterexample_four_fifths_one`.
- `Papers.arxiv_2311_04387.laplace_mm1MinAdjOverlap_eq_printed_iff`,
  `Papers.arxiv_2311_04387.laplace_mm1MinAdjOverlap_ne_printed_of_sub_ne_one`,
  `Papers.arxiv_2311_04387.stationary_minAdjOverlap_laplace_counterexample_half_one`,
  `Papers.arxiv_2311_04387.stationary_minAdjOverlap_laplace_gt_one_counterexample_four_fifths_one`.
- `Papers.arxiv_2311_04387.mm1_stationary_four_fifths_one_joint_witness`.

## Source correspondence

All line references below refer to `Maximum_Overlap.tex` (`arXiv:2311.04387v1`):
- Section 3 (`\label{Max_overlap}`, lines 271–285, displayed formula at line 274;
  `\label{fig:max_1}` parameters at line 240): `printedMaxOverlapLaplace`,
  `laplace_mm1MaxOverlap_eq_printed_iff`, `laplace_mm1MaxOverlap_ne_printed_of_sub_ne_one`,
  `stationary_maxOverlap_laplace_counterexample_half_one`,
  `stationary_maxOverlap_laplace_gt_one_counterexample_four_fifths_one`.
- Section 4 (`\label{Min_overlap}`, lines 355–369, displayed formula at line 358;
  `\label{fig:min_1}` parameters at line 339): `printedMinAdjOverlapLaplace`,
  `laplace_mm1MinAdjOverlap_eq_printed_iff`, `laplace_mm1MinAdjOverlap_ne_printed_of_sub_ne_one`,
  `stationary_minAdjOverlap_laplace_counterexample_half_one`,
  `stationary_minAdjOverlap_laplace_gt_one_counterexample_four_fifths_one`.
- Sections 2–4 (`\label{Overlap_Model}`, `\label{Max_overlap}`, `\label{Min_overlap}`, lines 240
  and 339): `mm1_stationary_four_fifths_one_joint_witness`.

-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2311_04387

/-! ### 1. Displayed Laplace-Transform Expressions -/

section PrintedLaplaceExpressions

/-- Algebraic expression $(\mu - \lambda) / (\mu + \lambda) +
2\lambda / ((\mu + \lambda)(\mu + \theta - \lambda))$ printed for the steady-state maximum-overlap
Laplace transform before multiplying the continuous-part term by `mu - lam`. -/
def printedMaxOverlapLaplace (lam mu θ : ℝ) : ℝ :=
  (mu - lam) / (mu + lam) + 2 * lam / ((mu + lam) * (mu + θ - lam))

/-- Definitional formula for `ProbabilityTheory.printedMaxOverlapLaplace`. -/
theorem printedMaxOverlapLaplace_def (lam mu θ : ℝ) : printedMaxOverlapLaplace lam mu θ =
    (mu - lam) / (mu + lam) + 2 * lam / ((mu + lam) * (mu + θ - lam)) := rfl

@[simp, grind =]
theorem printedMaxOverlapLaplace_apply (lam mu θ : ℝ) : printedMaxOverlapLaplace lam mu θ =
    (mu - lam) / (mu + lam) + 2 * lam / ((mu + lam) * (mu + θ - lam)) := rfl

/-- Algebraic expression $(1 - 2\lambda^2 / (\mu(\mu + \lambda))) +
2\lambda^2 / (\mu(\mu + \lambda)(\mu + \theta - \lambda))$ printed for the steady-state
minimum-adjacent-overlap Laplace transform before multiplying the continuous-part term by
`mu - lam`. -/
def printedMinAdjOverlapLaplace (lam mu θ : ℝ) : ℝ :=
  (1 - 2 * lam ^ 2 / (mu * (mu + lam))) + 2 * lam ^ 2 / (mu * (mu + lam) * (mu + θ - lam))

/-- Definitional formula for `ProbabilityTheory.printedMinAdjOverlapLaplace`. -/
theorem printedMinAdjOverlapLaplace_def (lam mu θ : ℝ) :
    printedMinAdjOverlapLaplace lam mu θ = (1 - 2 * lam ^ 2 / (mu * (mu + lam))) +
      2 * lam ^ 2 / (mu * (mu + lam) * (mu + θ - lam)) := rfl

@[simp, grind =]
theorem printedMinAdjOverlapLaplace_apply (lam mu θ : ℝ) :
    printedMinAdjOverlapLaplace lam mu θ = (1 - 2 * lam ^ 2 / (mu * (mu + lam))) +
      2 * lam ^ 2 / (mu * (mu + lam) * (mu + θ - lam)) := rfl

end PrintedLaplaceExpressions

/-! ### 2. Maximum-Overlap Laplace-Transform Comparison and Counterexamples -/

section MaxOverlapDiscrepancy

private lemma hasLaw_maxOverlap_mm1StationaryPathMeasure {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : lam < mu) {n : ℕ} (hn : 1 ≤ n) :
    HasLaw (fun p : ℝ × (ℕ → ℝ × ℝ) ↦
        maxOverlap p.1 (fun k ↦ (p.2 k).1) (fun k ↦ (p.2 k).2) n)
      (mm1MaxOverlapMeasure lam mu) (mm1StationaryPathMeasure lam mu) := by
  have _ := isProbabilityMeasure_mm1StationaryPathMeasure hlam hmu
  exact IsMM1Queue.hasLaw_maxOverlap_mm1MaxOverlapMeasure
    (isMM1Queue_mm1StationaryPathMeasure hlam hmu) hmu measurable_fst
    (hasLaw_fst_mm1StationaryPathMeasure hlam hmu)
    (indepFun_fst_snd_mm1StationaryPathMeasure hlam hmu) hn

/-- For `0 < lam < mu`, `0 < mu + θ - lam`, and any random variable `M` with law
`mm1MaxOverlapMeasure lam mu`, `∫ ω, exp (-θ * M ω) ∂P` equals
`printedMaxOverlapLaplace lam mu θ` if and only if `mu - lam = 1`. -/
theorem laplace_mm1MaxOverlap_eq_printed_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → ℝ} {lam mu θ : ℝ} (hlam : 0 < lam) (hmu : lam < mu)
    (hM : HasLaw M (mm1MaxOverlapMeasure lam mu) P) (hθ : 0 < mu + θ - lam) :
    (∫ ω, Real.exp (-θ * M ω) ∂P = printedMaxOverlapLaplace lam mu θ) ↔ mu - lam = 1 := by
  have hden : (mu + lam) * (mu + θ - lam) ≠ 0 :=
    mul_ne_zero (add_pos (hlam.trans hmu) hlam).ne' hθ.ne'
  rw [laplace_mm1MaxOverlap hlam hmu hM hθ, printedMaxOverlapLaplace_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, mul_one]⟩
  have h1 : 2 * lam * (mu - lam) / ((mu + lam) * (mu + θ - lam)) =
      2 * lam / ((mu + lam) * (mu + θ - lam)) := by linarith
  have h2 : 2 * lam * (mu - lam) = 2 * lam := by
    simpa [div_mul_cancel₀ _ hden] using congrArg (· * ((mu + lam) * (mu + θ - lam))) h1
  nlinarith

/-- Whenever `0 < lam < mu`, `0 < mu + θ - lam`, and `mu - lam ≠ 1`, the Laplace transform of any
random variable `M` with law `mm1MaxOverlapMeasure lam mu` differs from
`printedMaxOverlapLaplace lam mu θ`. -/
theorem laplace_mm1MaxOverlap_ne_printed_of_sub_ne_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → ℝ} {lam mu θ : ℝ} (hlam : 0 < lam) (hmu : lam < mu)
    (hM : HasLaw M (mm1MaxOverlapMeasure lam mu) P) (hθ : 0 < mu + θ - lam)
    (hsub : mu - lam ≠ 1) :
    ∫ ω, Real.exp (-θ * M ω) ∂P ≠ printedMaxOverlapLaplace lam mu θ :=
  mt (laplace_mm1MaxOverlap_eq_printed_iff hlam hmu hM hθ).mp hsub

/-- Stationary $M/M/1$ counterexample on `mm1StationaryPathMeasure (1 / 2) 1` at `θ = 1`: all
stationary queue hypotheses hold, customer `1`'s all-customer maximum overlap satisfies
`∫ p, exp (-1 * M₁ p) ∂P = 5 / 9`, and `printedMaxOverlapLaplace (1 / 2) 1 1 = 7 / 9 ≠ 5 / 9`. -/
theorem stationary_maxOverlap_laplace_counterexample_half_one :
    let P := mm1StationaryPathMeasure (1 / 2) 1
    IsMM1Queue (1 / 2) 1 (fun n p ↦ (p.2 n).1) (fun n p ↦ (p.2 n).2) P ∧
      HasLaw Prod.fst (mm1WaitingMeasure (1 / 2) 1) P ∧ IndepFun Prod.fst Prod.snd P ∧
      (∫ p, Real.exp (-1 * maxOverlap p.1 (fun k ↦ (p.2 k).1) (fun k ↦ (p.2 k).2) 1) ∂P) =
        5 / 9 ∧
      printedMaxOverlapLaplace (1 / 2) 1 1 = 7 / 9 ∧
      (∫ p, Real.exp (-1 * maxOverlap p.1 (fun k ↦ (p.2 k).1) (fun k ↦ (p.2 k).2) 1) ∂P) ≠
        printedMaxOverlapLaplace (1 / 2) 1 1 := by
  have hlam : (0 : ℝ) < 1 / 2 := by norm_num
  have hmu : (1 / 2 : ℝ) < 1 := by norm_num
  have hlaw := hasLaw_maxOverlap_mm1StationaryPathMeasure hlam hmu le_rfl
  have hint : (∫ p, Real.exp (-1 * maxOverlap p.1 (fun k ↦ (p.2 k).1) (fun k ↦ (p.2 k).2) 1)
        ∂mm1StationaryPathMeasure (1 / 2) 1) = 5 / 9 := by
    rw [laplace_mm1MaxOverlap hlam hmu hlaw (by norm_num : (0 : ℝ) < 1 + 1 - 1 / 2)]; norm_num
  have hprt : printedMaxOverlapLaplace (1 / 2) 1 1 = 7 / 9 := by
    rw [printedMaxOverlapLaplace_def]; norm_num
  exact ⟨isMM1Queue_mm1StationaryPathMeasure hlam hmu,
    hasLaw_fst_mm1StationaryPathMeasure hlam hmu,
    indepFun_fst_snd_mm1StationaryPathMeasure hlam hmu, hint, hprt, by rw [hint, hprt]; norm_num⟩

/-- Stationary $M/M/1$ counterexample on `mm1StationaryPathMeasure (4 / 5) 1` at `θ = 1 / 5 > 0`:
customer `1`'s all-customer maximum overlap satisfies `∫ p, exp (-(1 / 5) * M₁ p) ∂P = 5 / 9 ≤ 1`,
whereas `printedMaxOverlapLaplace (4 / 5) 1 (1 / 5) = 7 / 3 > 1`. -/
theorem stationary_maxOverlap_laplace_gt_one_counterexample_four_fifths_one :
    let P := mm1StationaryPathMeasure (4 / 5) 1
    let M₁ : ℝ × (ℕ → ℝ × ℝ) → ℝ :=
      fun p ↦ maxOverlap p.1 (fun k ↦ (p.2 k).1) (fun k ↦ (p.2 k).2) 1
    IsMM1Queue (4 / 5) 1 (fun n p ↦ (p.2 n).1) (fun n p ↦ (p.2 n).2) P ∧
      HasLaw Prod.fst (mm1WaitingMeasure (4 / 5) 1) P ∧ IndepFun Prod.fst Prod.snd P ∧
      (∫ p, Real.exp (-(1 / 5 : ℝ) * M₁ p) ∂P) = 5 / 9 ∧
      (∫ p, Real.exp (-(1 / 5 : ℝ) * M₁ p) ∂P) ≤ 1 ∧
      printedMaxOverlapLaplace (4 / 5) 1 (1 / 5) = 7 / 3 ∧
      1 < printedMaxOverlapLaplace (4 / 5) 1 (1 / 5) ∧
      (∫ p, Real.exp (-(1 / 5 : ℝ) * M₁ p) ∂P) ≠ printedMaxOverlapLaplace (4 / 5) 1 (1 / 5) := by
  have hlam : (0 : ℝ) < 4 / 5 := by norm_num
  have hmu : (4 / 5 : ℝ) < 1 := by norm_num
  have hlaw := hasLaw_maxOverlap_mm1StationaryPathMeasure hlam hmu le_rfl
  have hint : (∫ p, Real.exp (-(1 / 5 : ℝ) *
        maxOverlap p.1 (fun k ↦ (p.2 k).1) (fun k ↦ (p.2 k).2) 1)
        ∂mm1StationaryPathMeasure (4 / 5) 1) = 5 / 9 := by
    rw [laplace_mm1MaxOverlap hlam hmu hlaw (by norm_num)]; norm_num
  have hprt : printedMaxOverlapLaplace (4 / 5) 1 (1 / 5) = 7 / 3 := by
    rw [printedMaxOverlapLaplace_def]; norm_num
  exact ⟨isMM1Queue_mm1StationaryPathMeasure hlam hmu,
    hasLaw_fst_mm1StationaryPathMeasure hlam hmu,
    indepFun_fst_snd_mm1StationaryPathMeasure hlam hmu,
    hint, by rw [hint]; norm_num, hprt, by rw [hprt]; norm_num, by rw [hint, hprt]; norm_num⟩

end MaxOverlapDiscrepancy

/-! ### 3. Minimum-Adjacent-Overlap Laplace-Transform Comparison and Counterexamples -/

section MinAdjOverlapDiscrepancy

/-- For `0 < lam < mu`, `0 < mu + θ - lam`, and any random variable `Mstar` with law
`mm1MinAdjOverlapMeasure lam mu`, `∫ ω, exp (-θ * Mstar ω) ∂P` equals
`printedMinAdjOverlapLaplace lam mu θ` if and only if `mu - lam = 1`. -/
theorem laplace_mm1MinAdjOverlap_eq_printed_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Mstar : Ω → ℝ} {lam mu θ : ℝ} (hlam : 0 < lam) (hmu : lam < mu)
    (hM : HasLaw Mstar (mm1MinAdjOverlapMeasure lam mu) P) (hθ : 0 < mu + θ - lam) :
    (∫ ω, Real.exp (-θ * Mstar ω) ∂P = printedMinAdjOverlapLaplace lam mu θ) ↔ mu - lam = 1 := by
  have hmu_pos : 0 < mu := hlam.trans hmu
  have hden : mu * (mu + lam) * (mu + θ - lam) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hmu_pos.ne' (add_pos hmu_pos hlam).ne') hθ.ne'
  rw [laplace_mm1MinAdjOverlap hlam hmu hM hθ, printedMinAdjOverlapLaplace_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, mul_one]⟩
  have h1 : 2 * lam ^ 2 * (mu - lam) / (mu * (mu + lam) * (mu + θ - lam)) =
      2 * lam ^ 2 / (mu * (mu + lam) * (mu + θ - lam)) := by linarith
  have h2 : 2 * lam ^ 2 * (mu - lam) = 2 * lam ^ 2 := by
    simpa [div_mul_cancel₀ _ hden] using congrArg (· * (mu * (mu + lam) * (mu + θ - lam))) h1
  have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
  nlinarith

/-- Whenever `0 < lam < mu`, `0 < mu + θ - lam`, and `mu - lam ≠ 1`, the Laplace transform of any
random variable `Mstar` with law `mm1MinAdjOverlapMeasure lam mu` differs from
`printedMinAdjOverlapLaplace lam mu θ`. -/
theorem laplace_mm1MinAdjOverlap_ne_printed_of_sub_ne_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Mstar : Ω → ℝ} {lam mu θ : ℝ} (hlam : 0 < lam) (hmu : lam < mu)
    (hM : HasLaw Mstar (mm1MinAdjOverlapMeasure lam mu) P) (hθ : 0 < mu + θ - lam)
    (hsub : mu - lam ≠ 1) :
    ∫ ω, Real.exp (-θ * Mstar ω) ∂P ≠ printedMinAdjOverlapLaplace lam mu θ :=
  mt (laplace_mm1MinAdjOverlap_eq_printed_iff hlam hmu hM hθ).mp hsub

/-- Stationary $M/M/1$ counterexample on `mm1StationaryPathMeasure (1 / 2) 1` at `θ = 1`: all
stationary queue hypotheses hold, customer `1`'s minimum adjacent overlap satisfies
`∫ p, exp (-1 * M₁* p) ∂P = 7 / 9`, and
`printedMinAdjOverlapLaplace (1 / 2) 1 1 = 8 / 9 ≠ 7 / 9`. -/
theorem stationary_minAdjOverlap_laplace_counterexample_half_one :
    let P := mm1StationaryPathMeasure (1 / 2) 1
    IsMM1Queue (1 / 2) 1 (fun n p ↦ (p.2 n).1) (fun n p ↦ (p.2 n).2) P ∧
      HasLaw Prod.fst (mm1WaitingMeasure (1 / 2) 1) P ∧ IndepFun Prod.fst Prod.snd P ∧
      (∫ p, Real.exp (-1 * minAdjOverlap p.1 (fun k ↦ (p.2 k).1) (fun k ↦ (p.2 k).2) 1) ∂P) =
        7 / 9 ∧
      printedMinAdjOverlapLaplace (1 / 2) 1 1 = 8 / 9 ∧
      (∫ p, Real.exp (-1 * minAdjOverlap p.1 (fun k ↦ (p.2 k).1) (fun k ↦ (p.2 k).2) 1) ∂P) ≠
        printedMinAdjOverlapLaplace (1 / 2) 1 1 := by
  have hlam : (0 : ℝ) < 1 / 2 := by norm_num
  have hmu : (1 / 2 : ℝ) < 1 := by norm_num
  have hlaw := hasLaw_minAdjOverlap_mm1StationaryPathMeasure hlam hmu 1
  have hint : (∫ p, Real.exp (-1 * minAdjOverlap p.1 (fun k ↦ (p.2 k).1) (fun k ↦ (p.2 k).2) 1)
        ∂mm1StationaryPathMeasure (1 / 2) 1) = 7 / 9 := by
    rw [laplace_mm1MinAdjOverlap hlam hmu hlaw (by norm_num : (0 : ℝ) < 1 + 1 - 1 / 2)]; norm_num
  have hprt : printedMinAdjOverlapLaplace (1 / 2) 1 1 = 8 / 9 := by
    rw [printedMinAdjOverlapLaplace_def]; norm_num
  exact ⟨isMM1Queue_mm1StationaryPathMeasure hlam hmu,
    hasLaw_fst_mm1StationaryPathMeasure hlam hmu,
    indepFun_fst_snd_mm1StationaryPathMeasure hlam hmu, hint, hprt, by rw [hint, hprt]; norm_num⟩

/-- Stationary $M/M/1$ counterexample on `mm1StationaryPathMeasure (4 / 5) 1` at `θ = 1 / 5 > 0`:
customer `1`'s minimum adjacent overlap satisfies
`∫ p, exp (-(1 / 5) * M₁* p) ∂P = 29 / 45 ≤ 1`, whereas
`printedMinAdjOverlapLaplace (4 / 5) 1 (1 / 5) = 31 / 15 > 1`. -/
theorem stationary_minAdjOverlap_laplace_gt_one_counterexample_four_fifths_one :
    let P := mm1StationaryPathMeasure (4 / 5) 1
    let Mstar₁ : ℝ × (ℕ → ℝ × ℝ) → ℝ :=
      fun p ↦ minAdjOverlap p.1 (fun k ↦ (p.2 k).1) (fun k ↦ (p.2 k).2) 1
    IsMM1Queue (4 / 5) 1 (fun n p ↦ (p.2 n).1) (fun n p ↦ (p.2 n).2) P ∧
      HasLaw Prod.fst (mm1WaitingMeasure (4 / 5) 1) P ∧ IndepFun Prod.fst Prod.snd P ∧
      (∫ p, Real.exp (-(1 / 5 : ℝ) * Mstar₁ p) ∂P) = 29 / 45 ∧
      (∫ p, Real.exp (-(1 / 5 : ℝ) * Mstar₁ p) ∂P) ≤ 1 ∧
      printedMinAdjOverlapLaplace (4 / 5) 1 (1 / 5) = 31 / 15 ∧
      1 < printedMinAdjOverlapLaplace (4 / 5) 1 (1 / 5) ∧
      (∫ p, Real.exp (-(1 / 5 : ℝ) * Mstar₁ p) ∂P) ≠
        printedMinAdjOverlapLaplace (4 / 5) 1 (1 / 5) := by
  have hlam : (0 : ℝ) < 4 / 5 := by norm_num
  have hmu : (4 / 5 : ℝ) < 1 := by norm_num
  have hlaw := hasLaw_minAdjOverlap_mm1StationaryPathMeasure hlam hmu 1
  have hint : (∫ p, Real.exp (-(1 / 5 : ℝ) *
        minAdjOverlap p.1 (fun k ↦ (p.2 k).1) (fun k ↦ (p.2 k).2) 1)
        ∂mm1StationaryPathMeasure (4 / 5) 1) = 29 / 45 := by
    rw [laplace_mm1MinAdjOverlap hlam hmu hlaw (by norm_num)]; norm_num
  have hprt : printedMinAdjOverlapLaplace (4 / 5) 1 (1 / 5) = 31 / 15 := by
    rw [printedMinAdjOverlapLaplace_def]; norm_num
  exact ⟨isMM1Queue_mm1StationaryPathMeasure hlam hmu,
    hasLaw_fst_mm1StationaryPathMeasure hlam hmu,
    indepFun_fst_snd_mm1StationaryPathMeasure hlam hmu,
    hint, by rw [hint]; norm_num, hprt, by rw [hprt]; norm_num, by rw [hint, hprt]; norm_num⟩

end MinAdjOverlapDiscrepancy

/-! ### 4. End-to-End Joint Stationary $M/M/1$ Witness -/

section JointIntendedDomainWitness

/-- End-to-end joint stationary $M/M/1$ witness on `mm1StationaryPathMeasure (4 / 5) 1`: verifies
`IsProbabilityMeasure`, `IsMM1Queue`, stationary independent initial waiting time, Lebesgue density
`expDiffPDFReal 1 (4 / 5)` of `S₁ - A₁`, and positive-overlap probabilities, first and second raw
moments, variance, and Laplace transforms at `θ = 1` of customer `1`'s `maxOverlap` and
`minAdjOverlap`. -/
theorem mm1_stationary_four_fifths_one_joint_witness :
    let P := mm1StationaryPathMeasure (4 / 5) 1
    let M₁ : ℝ × (ℕ → ℝ × ℝ) → ℝ :=
      fun p ↦ maxOverlap p.1 (fun k ↦ (p.2 k).1) (fun k ↦ (p.2 k).2) 1
    let Mstar₁ : ℝ × (ℕ → ℝ × ℝ) → ℝ :=
      fun p ↦ minAdjOverlap p.1 (fun k ↦ (p.2 k).1) (fun k ↦ (p.2 k).2) 1
    IsProbabilityMeasure P ∧
      IsMM1Queue (4 / 5) 1 (fun n p ↦ (p.2 n).1) (fun n p ↦ (p.2 n).2) P ∧
      HasLaw Prod.fst (mm1WaitingMeasure (4 / 5) 1) P ∧ IndepFun Prod.fst Prod.snd P ∧
      (pdf (fun p ↦ (p.2 1).1 - (p.2 1).2) P volume =ᵐ[volume]
        fun z ↦ ENNReal.ofReal (expDiffPDFReal 1 (4 / 5) z)) ∧
      P.real {p | 0 < M₁ p} = 8 / 9 ∧ moment M₁ 1 P = 40 / 9 ∧ moment M₁ 2 P = 400 / 9 ∧
      variance M₁ P = 2000 / 81 ∧ (∫ p, Real.exp (-1 * M₁ p) ∂P) = 7 / 27 ∧
      P.real {p | 0 < Mstar₁ p} = 32 / 45 ∧ moment Mstar₁ 1 P = 32 / 9 ∧
      moment Mstar₁ 2 P = 320 / 9 ∧ (∫ p, Real.exp (-1 * Mstar₁ p) ∂P) = 11 / 27 := by
  have hlam : (0 : ℝ) < 4 / 5 := by norm_num
  have hmu : (4 / 5 : ℝ) < 1 := by norm_num
  have hprob := isProbabilityMeasure_mm1StationaryPathMeasure hlam hmu
  have hQ := isMM1Queue_mm1StationaryPathMeasure hlam hmu
  have hM := hasLaw_maxOverlap_mm1StationaryPathMeasure hlam hmu le_rfl
  have hMstar := hasLaw_minAdjOverlap_mm1StationaryPathMeasure hlam hmu 1
  refine ⟨hprob, hQ, hasLaw_fst_mm1StationaryPathMeasure hlam hmu,
    indepFun_fst_snd_mm1StationaryPathMeasure hlam hmu,
    pdf_sub_expMeasure_ae_eq (hQ.indepFun_step 1) (hQ.hasLaw_service 1) (hQ.hasLaw_arrival 1),
    by rw [probReal_mm1MaxOverlap_gt hlam hmu hM le_rfl]; norm_num,
    by rw [moment_mm1MaxOverlap hlam hmu hM le_rfl]; norm_num,
    by rw [moment_mm1MaxOverlap hlam hmu hM (by decide)]; norm_num [Nat.factorial],
    by rw [variance_mm1MaxOverlap hlam hmu hM]; norm_num,
    by rw [laplace_mm1MaxOverlap hlam hmu hM (by norm_num)]; norm_num,
    by rw [probReal_mm1MinAdjOverlap_gt hlam hmu hMstar le_rfl]; norm_num,
    by rw [moment_mm1MinAdjOverlap hlam hmu hMstar le_rfl]; norm_num,
    by rw [moment_mm1MinAdjOverlap hlam hmu hMstar (by decide)]; norm_num [Nat.factorial],
    by rw [laplace_mm1MinAdjOverlap hlam hmu hMstar (by norm_num)]; norm_num⟩

end JointIntendedDomainWitness

end Papers.arxiv_2311_04387

end
