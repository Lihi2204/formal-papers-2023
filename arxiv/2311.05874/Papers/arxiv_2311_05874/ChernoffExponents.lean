module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vered Paslev, Wasim Huleihel, "Testing
   Dependency of Unlabeled Databases", arXiv:2311.05874, https://arxiv.org/abs/2311.05874, DOI:
   https://doi.org/10.1109/tit.2024.3442977. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_05874.ModelAndRisk
public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import PaperLib.Probability.LargeDeviations.Cramer

import Mathlib.Analysis.SpecialFunctions.Stirling
import TauCeti.InformationTheory.KullbackLeibler.Basic

/-!
# Symmetric KL Divergence, LLR Cramér Exponents, and Product Bounds (arXiv:2311.05874)

Formalization of symmetric Kullback--Leibler divergence, the log-likelihood ratio (LLR) Cramér
exponent Legendre-shift calculus, non-asymptotic finite-product Cramér tail bounds under
`Measure.pi` and `alignedDbMeasure`, and a Stirling factorial upper bound from Sections 3 and 5
(`main.tex` lines 154, 360--368, 928--981, 1232--1236) of Vered Paslev and Wasim Huleihel,
*Testing Dependency of Unlabeled Databases* (arXiv:2311.05874v1).

## Main declarations

- **Symmetric KL & LLR Cramér calculus**: `Papers.arxiv_2311_05874.symmKLDiv`,
  `Papers.arxiv_2311_05874.integral_llr_P_eq`, `Papers.arxiv_2311_05874.integral_llr_Q_eq`,
  `Papers.arxiv_2311_05874.mgf_llr_P_eq_add_one`,
  `Papers.arxiv_2311_05874.integrableExpSet_llr_P_iff`,
  `Papers.arxiv_2311_05874.cgf_llr_P_eq_add_one`,
  `Papers.arxiv_2311_05874.toReal_cramerRate_llr_P_eq_sub`,
  `Papers.arxiv_2311_05874.toReal_cramerRate_llr_Q_eq_add`,
  `Papers.arxiv_2311_05874.cramerRate_llr_Q_eq_cramerRatePos`,
  `Papers.arxiv_2311_05874.cramerRate_llr_P_eq_cramerRateNeg`.
- **Finite-product Cramér & Stirling bounds**: `Papers.arxiv_2311_05874.identDistrib_eval_pi`,
  `Papers.arxiv_2311_05874.prob_pi_empiricalMean_ge_le_exp_cramerRatePos`,
  `Papers.arxiv_2311_05874.prob_pi_empiricalMean_le_le_exp_cramerRateNeg`,
  `Papers.arxiv_2311_05874.probReal_pi_empiricalMean_ge_le_exp_cramerRatePos`,
  `Papers.arxiv_2311_05874.probReal_pi_empiricalMean_le_le_exp_cramerRateNeg`,
  `Papers.arxiv_2311_05874.stirling_factorial_le`,
  `Papers.arxiv_2311_05874.alignedDbMeasure_real_sum_ge_le_exp`,
  `Papers.arxiv_2311_05874.alignedDbMeasure_real_sum_le_le_exp`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2311.05874v1`):
- Notation & Section 3 (lines 154, 360--368): `symmKLDiv`, `integral_llr_P_eq`,
  `integral_llr_Q_eq`, `mgf_llr_P_eq_add_one`, `integrableExpSet_llr_P_iff`,
  `cgf_llr_P_eq_add_one`, `toReal_cramerRate_llr_P_eq_sub`, `toReal_cramerRate_llr_Q_eq_add`,
  `cramerRate_llr_Q_eq_cramerRatePos`, `cramerRate_llr_P_eq_cramerRateNeg`.
- Section 5.1 (lines 934--944) and Section 5.3 (lines 1232--1236): `stirling_factorial_le`,
  `probReal_pi_empiricalMean_ge_le_exp_cramerRatePos`,
  `probReal_pi_empiricalMean_le_le_exp_cramerRateNeg`,
  `alignedDbMeasure_real_sum_ge_le_exp`, `alignedDbMeasure_real_sum_le_le_exp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_05874

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

/-! ### Symmetric KL divergence and LLR Cramér exponent calculus -/

section LLRCramer

variable {γ : Type*} [MeasurableSpace γ]

/-- Symmetric Kullback--Leibler (Jeffreys) divergence `D_KL(P ‖ Q) + D_KL(Q ‖ P)` as a real
number (`d_SKL(P ‖ Q) = (1 / 2) * symmKLDiv P Q` in the paper's half-sum convention). -/
noncomputable def symmKLDiv (P Q : Measure γ) : ℝ :=
  (InformationTheory.jeffreysDiv P Q).toReal

/-- Definitional unfolding of `symmKLDiv`. -/
theorem symmKLDiv_def (P Q : Measure γ) :
    symmKLDiv P Q = (InformationTheory.jeffreysDiv P Q).toReal := by rfl

/-- Symmetry of `symmKLDiv`. -/
theorem symmKLDiv_comm (P Q : Measure γ) : symmKLDiv P Q = symmKLDiv Q P := by
  rw [symmKLDiv_def, symmKLDiv_def, InformationTheory.jeffreysDiv_comm]

/-- Nonnegativity of `symmKLDiv`. -/
theorem symmKLDiv_nonneg (P Q : Measure γ) : 0 ≤ symmKLDiv P Q := ENNReal.toReal_nonneg

/-- Expansion of `symmKLDiv P Q` as `(klDiv P Q).toReal + (klDiv Q P).toReal` when finite. -/
theorem symmKLDiv_eq_toReal_klDiv_add {P Q : Measure γ}
    (h : InformationTheory.jeffreysDiv P Q ≠ ⊤) :
    symmKLDiv P Q =
      (InformationTheory.klDiv P Q).toReal + (InformationTheory.klDiv Q P).toReal := by
  have h' : InformationTheory.klDiv P Q + InformationTheory.klDiv Q P ≠ ⊤ := by
    rwa [← InformationTheory.jeffreysDiv_def]
  rw [symmKLDiv_def, InformationTheory.jeffreysDiv_def,
    ENNReal.toReal_add (ENNReal.add_ne_top.mp h').1 (ENNReal.add_ne_top.mp h').2]

/-- Finiteness of `jeffreysDiv P Q` under mutual absolute continuity and LLR integrability. -/
theorem jeffreysDiv_ne_top_of_ac {P Q : Measure γ} (hPQ : P ≪ Q) (hQP : Q ≪ P)
    (hintP : Integrable (llr P Q) P) (hintQ : Integrable (llr Q P) Q) :
    InformationTheory.jeffreysDiv P Q ≠ ⊤ :=
  InformationTheory.jeffreysDiv_ne_top hPQ hQP hintP hintQ

/-- Half of `symmKLDiv P Q` equals `((klDiv P Q).toReal + (klDiv Q P).toReal) / 2`. -/
theorem half_symmKLDiv_eq {P Q : Measure γ} (h : InformationTheory.jeffreysDiv P Q ≠ ⊤) :
    (1 / 2 : ℝ) * symmKLDiv P Q =
      ((InformationTheory.klDiv P Q).toReal + (InformationTheory.klDiv Q P).toReal) / 2 := by
  rw [symmKLDiv_eq_toReal_klDiv_add h]; ring

/-- Under `P ≪ Q`, the `P`-expectation of `llr P Q` equals `(klDiv P Q).toReal`. -/
theorem integral_llr_P_eq (P Q : Measure γ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) : ∫ x, llr P Q x ∂P = (InformationTheory.klDiv P Q).toReal :=
  (InformationTheory.toReal_klDiv_of_measure_eq hPQ (by simp)).symm

/-- Under `Q ≪ P`, `llr P Q` is `Q`-integrable iff `llr Q P` is `Q`-integrable. -/
theorem integrable_llr_Q_iff {P Q : Measure γ} [SigmaFinite P] [SigmaFinite Q] (hQP : Q ≪ P) :
    Integrable (llr P Q) Q ↔ Integrable (llr Q P) Q := by
  rw [← integrable_congr (MeasureTheory.neg_llr hQP), integrable_neg_iff]

/-- Under `Q ≪ P`, the `Q`-expectation of `llr P Q` equals `-(klDiv Q P).toReal`. -/
theorem integral_llr_Q_eq (P Q : Measure γ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hQP : Q ≪ P) : ∫ x, llr P Q x ∂Q = -(InformationTheory.klDiv Q P).toReal := by
  rw [← integral_congr_ae (MeasureTheory.neg_llr hQP)]
  simp_rw [Pi.neg_apply]
  rw [integral_neg, integral_llr_P_eq Q P hQP]

/-- Exponential-integrability domain shift: `t ∈ integrableExpSet (llr P Q) P` iff
`t + 1 ∈ integrableExpSet (llr P Q) Q`. -/
theorem integrableExpSet_llr_P_iff (P Q : Measure γ) [SigmaFinite P] [SigmaFinite Q]
    (hPQ : P ≪ Q) (hQP : Q ≪ P) (t : ℝ) :
    t ∈ integrableExpSet (llr P Q) P ↔ t + 1 ∈ integrableExpSet (llr P Q) Q := by
  simp only [integrableExpSet, mem_ofPred_eq]
  have hPeq : Integrable (fun x ↦ Real.exp (t * llr P Q x)) P ↔
      Integrable (fun x ↦ Real.exp (t * llr P Q x)) (Q.withDensity (P.rnDeriv Q)) :=
    eq_iff_iff.mp (congrArg (fun ν ↦ Integrable (fun x ↦ Real.exp (t * llr P Q x)) ν)
      (Measure.withDensity_rnDeriv_eq P Q hPQ).symm)
  rw [hPeq, MeasureTheory.integrable_withDensity_iff (Measure.measurable_rnDeriv P Q)
    (Measure.rnDeriv_lt_top P Q)]
  refine integrable_congr ?_
  filter_upwards [MeasureTheory.exp_llr_of_ac' P Q hQP] with x hx
  rw [← hx, ← Real.exp_add]
  congr 1; ring

/-- Moment-generating function shift (`\psi_P(\lambda) = \psi_Q(\lambda + 1)`):
`mgf (llr P Q) P lam = mgf (llr P Q) Q (lam + 1)`. -/
theorem mgf_llr_P_eq_add_one (P Q : Measure γ) [SigmaFinite P] [SigmaFinite Q]
    (hPQ : P ≪ Q) (hQP : Q ≪ P) (lam : ℝ) :
    mgf (llr P Q) P lam = mgf (llr P Q) Q (lam + 1) := by
  rw [mgf, mgf, ← MeasureTheory.integral_toReal_rnDeriv_mul hPQ
    (f := fun x ↦ Real.exp (lam * llr P Q x))]
  refine integral_congr_ae ?_
  filter_upwards [MeasureTheory.exp_llr_of_ac' P Q hQP] with x hx
  rw [← hx, mul_comm, ← Real.exp_add]
  congr 1; ring

/-- Cumulant-generating function shift: `cgf (llr P Q) P lam = cgf (llr P Q) Q (lam + 1)`. -/
theorem cgf_llr_P_eq_add_one (P Q : Measure γ) [SigmaFinite P] [SigmaFinite Q]
    (hPQ : P ≪ Q) (hQP : Q ≪ P) (lam : ℝ) :
    cgf (llr P Q) P lam = cgf (llr P Q) Q (lam + 1) := by
  rw [cgf, cgf, mgf_llr_P_eq_add_one P Q hPQ hQP lam]

private lemma zero_mem_integrableExpSet (X : γ → ℝ) (μ : Measure γ) [IsFiniteMeasure μ] :
    (0 : ℝ) ∈ integrableExpSet X μ := by
  simp [integrableExpSet]

/-- `1 ∈ integrableExpSet (llr P Q) Q` whenever `P` is finite and `P, Q` are mutually a.c. -/
theorem one_mem_integrableExpSet_llr_Q (P Q : Measure γ) [IsFiniteMeasure P] [SigmaFinite Q]
    (hPQ : P ≪ Q) (hQP : Q ≪ P) : (1 : ℝ) ∈ integrableExpSet (llr P Q) Q := by
  simpa using (integrableExpSet_llr_P_iff P Q hPQ hQP 0).mp (zero_mem_integrableExpSet _ P)

/-- `-1 ∈ integrableExpSet (llr P Q) P` whenever `Q` is finite and `P, Q` are mutually a.c. -/
theorem neg_one_mem_integrableExpSet_llr_P (P Q : Measure γ) [SigmaFinite P] [IsFiniteMeasure Q]
    (hPQ : P ≪ Q) (hQP : Q ≪ P) : (-1 : ℝ) ∈ integrableExpSet (llr P Q) P := by
  refine (integrableExpSet_llr_P_iff P Q hPQ hQP (-1)).mpr ?_
  simpa using zero_mem_integrableExpSet (llr P Q) Q

/-- `cgf (llr P Q) Q 1 = 0` when `P` is a probability measure and `P, Q` are mutually a.c. -/
theorem cgf_llr_Q_one_eq_zero (P Q : Measure γ) [IsProbabilityMeasure P] [SigmaFinite Q]
    (hPQ : P ≪ Q) (hQP : Q ≪ P) : cgf (llr P Q) Q 1 = 0 := by
  simpa using (cgf_llr_P_eq_add_one P Q hPQ hQP 0).symm

/-- `cgf (llr P Q) P (-1) = 0` when `Q` is a probability measure and `P, Q` are mutually a.c. -/
theorem cgf_llr_P_neg_one_eq_zero (P Q : Measure γ) [SigmaFinite P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) (hQP : Q ≪ P) : cgf (llr P Q) P (-1) = 0 := by
  simpa using cgf_llr_P_eq_add_one P Q hPQ hQP (-1)

/-- Lower bound `ENNReal.ofReal θ ≤ cramerRate (llr P Q) Q θ`. -/
theorem ofReal_le_cramerRate_llr_Q (P Q : Measure γ) [IsProbabilityMeasure P] [SigmaFinite Q]
    (hPQ : P ≪ Q) (hQP : Q ≪ P) (θ : ℝ) :
    ENNReal.ofReal θ ≤ cramerRate (llr P Q) Q θ := by
  have h1 := le_cramerRate_of_mem (one_mem_integrableExpSet_llr_Q P Q hPQ hQP) θ
  rwa [cgf_llr_Q_one_eq_zero P Q hPQ hQP, one_mul, sub_zero] at h1

/-- Lower bound `ENNReal.ofReal (-θ) ≤ cramerRate (llr P Q) P θ`. -/
theorem ofReal_neg_le_cramerRate_llr_P (P Q : Measure γ) [SigmaFinite P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) (hQP : Q ≪ P) (θ : ℝ) :
    ENNReal.ofReal (-θ) ≤ cramerRate (llr P Q) P θ := by
  have h1 := le_cramerRate_of_mem (neg_one_mem_integrableExpSet_llr_P P Q hPQ hQP) θ
  rwa [cgf_llr_P_neg_one_eq_zero P Q hPQ hQP, neg_one_mul, sub_zero] at h1

private lemma le_of_ofReal_le_ofReal {x y : ℝ} (hy : 0 ≤ y)
    (h : ENNReal.ofReal x ≤ ENNReal.ofReal y) : x ≤ y := by
  rcases le_total x 0 with hx | hx
  · exact hx.trans hy
  · exact (ENNReal.ofReal_le_ofReal_iff hy).mp h

private lemma cramerRate_llr_Q_le_of_ne_top (P Q : Measure γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P) (θ : ℝ)
    (hP : cramerRate (llr P Q) P θ ≠ ⊤) :
    0 ≤ (cramerRate (llr P Q) P θ).toReal + θ ∧
      cramerRate (llr P Q) Q θ ≤ ENNReal.ofReal ((cramerRate (llr P Q) P θ).toReal + θ) := by
  set rP := (cramerRate (llr P Q) P θ).toReal
  have hrP : cramerRate (llr P Q) P θ = ENNReal.ofReal rP := (ENNReal.ofReal_toReal hP).symm
  have hnegθ : -θ ≤ rP := le_of_ofReal_le_ofReal ENNReal.toReal_nonneg
    (hrP ▸ ofReal_neg_le_cramerRate_llr_P P Q hPQ hQP θ)
  refine ⟨by linarith, ?_⟩
  rw [cramerRate_def]; refine sSup_le ?_; rintro _ ⟨s, hs, rfl⟩
  have hs1 : s - 1 ∈ integrableExpSet (llr P Q) P :=
    (integrableExpSet_llr_P_iff P Q hPQ hQP (s - 1)).mpr (by simpa using hs)
  have hle : (s - 1) * θ - cgf (llr P Q) P (s - 1) ≤ rP :=
    le_of_ofReal_le_ofReal ENNReal.toReal_nonneg (hrP ▸ le_cramerRate_of_mem hs1 θ)
  have hcgf : cgf (llr P Q) P (s - 1) = cgf (llr P Q) Q s := by
    simpa using cgf_llr_P_eq_add_one P Q hPQ hQP (s - 1)
  refine ENNReal.ofReal_le_ofReal ?_
  linarith [show s * θ - cgf (llr P Q) Q s = ((s - 1) * θ - cgf (llr P Q) P (s - 1)) + θ by
    rw [hcgf]; ring]

private lemma cramerRate_llr_P_le_of_ne_top (P Q : Measure γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P) (θ : ℝ)
    (hQ : cramerRate (llr P Q) Q θ ≠ ⊤) :
    0 ≤ (cramerRate (llr P Q) Q θ).toReal - θ ∧
      cramerRate (llr P Q) P θ ≤ ENNReal.ofReal ((cramerRate (llr P Q) Q θ).toReal - θ) := by
  set rQ := (cramerRate (llr P Q) Q θ).toReal
  have hrQ : cramerRate (llr P Q) Q θ = ENNReal.ofReal rQ := (ENNReal.ofReal_toReal hQ).symm
  have hθ : θ ≤ rQ := le_of_ofReal_le_ofReal ENNReal.toReal_nonneg
    (hrQ ▸ ofReal_le_cramerRate_llr_Q P Q hPQ hQP θ)
  refine ⟨by linarith, ?_⟩
  rw [cramerRate_def]; refine sSup_le ?_; rintro _ ⟨t, ht, rfl⟩
  have ht1 : t + 1 ∈ integrableExpSet (llr P Q) Q :=
    (integrableExpSet_llr_P_iff P Q hPQ hQP t).mp ht
  have hle : (t + 1) * θ - cgf (llr P Q) Q (t + 1) ≤ rQ :=
    le_of_ofReal_le_ofReal ENNReal.toReal_nonneg (hrQ ▸ le_cramerRate_of_mem ht1 θ)
  have hcgf := cgf_llr_P_eq_add_one P Q hPQ hQP t
  refine ENNReal.ofReal_le_ofReal ?_
  linarith [show t * θ - cgf (llr P Q) P t = ((t + 1) * θ - cgf (llr P Q) Q (t + 1)) - θ by
    rw [hcgf]; ring]

/-- Finiteness of `cramerRate (llr P Q) P θ` is equivalent to finiteness of
`cramerRate (llr P Q) Q θ`. -/
theorem cramerRate_llr_P_eq_top_iff (P Q : Measure γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P) (θ : ℝ) :
    cramerRate (llr P Q) P θ = ⊤ ↔ cramerRate (llr P Q) Q θ = ⊤ := by
  refine ⟨fun hP ↦ by_contra fun hQ ↦ ?_, fun hQ ↦ by_contra fun hP ↦ ?_⟩
  · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (cramerRate_llr_P_le_of_ne_top P Q hPQ hQP θ hQ).2 hP
  · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (cramerRate_llr_Q_le_of_ne_top P Q hPQ hQP θ hP).2 hQ

/-- Legendre shift identity (`E_P(\theta) = E_Q(\theta) - \theta`) in `ℝ`:
`(cramerRate (llr P Q) P θ).toReal = (cramerRate (llr P Q) Q θ).toReal - θ` when finite. -/
theorem toReal_cramerRate_llr_P_eq_sub (P Q : Measure γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P) (θ : ℝ)
    (hQ : cramerRate (llr P Q) Q θ ≠ ⊤) :
    (cramerRate (llr P Q) P θ).toReal = (cramerRate (llr P Q) Q θ).toReal - θ := by
  have hP : cramerRate (llr P Q) P θ ≠ ⊤ :=
    mt (cramerRate_llr_P_eq_top_iff P Q hPQ hQP θ).mp hQ
  obtain ⟨hnn1, hle1⟩ := cramerRate_llr_P_le_of_ne_top P Q hPQ hQP θ hQ
  obtain ⟨hnn2, hle2⟩ := cramerRate_llr_Q_le_of_ne_top P Q hPQ hQP θ hP
  have h1 : (cramerRate (llr P Q) P θ).toReal ≤ (cramerRate (llr P Q) Q θ).toReal - θ := by
    simpa [ENNReal.toReal_ofReal hnn1] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle1
  have h2 : (cramerRate (llr P Q) Q θ).toReal ≤ (cramerRate (llr P Q) P θ).toReal + θ := by
    simpa [ENNReal.toReal_ofReal hnn2] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle2
  linarith

/-- Legendre shift identity (`E_Q(\theta) = E_P(\theta) + \theta`) in `ℝ`. -/
theorem toReal_cramerRate_llr_Q_eq_add (P Q : Measure γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P) (θ : ℝ)
    (hP : cramerRate (llr P Q) P θ ≠ ⊤) :
    (cramerRate (llr P Q) Q θ).toReal = (cramerRate (llr P Q) P θ).toReal + θ := by
  have hQ : cramerRate (llr P Q) Q θ ≠ ⊤ :=
    mt (cramerRate_llr_P_eq_top_iff P Q hPQ hQP θ).mpr hP
  linarith [toReal_cramerRate_llr_P_eq_sub P Q hPQ hQP θ hQ]

/-- `E_P(d_KL(P ‖ Q)) = 0`. -/
theorem cramerRate_llr_P_klDiv_eq_zero (P Q : Measure γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    (hintP : Integrable (llr P Q) P) :
    cramerRate (llr P Q) P ((InformationTheory.klDiv P Q).toReal) = 0 := by
  rw [← integral_llr_P_eq P Q hPQ]
  exact cramerRate_integral_eq_zero hintP

/-- `E_Q(-d_KL(Q ‖ P)) = 0`. -/
theorem cramerRate_llr_Q_neg_klDiv_eq_zero (P Q : Measure γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQP : Q ≪ P)
    (hintQ : Integrable (llr Q P) Q) :
    cramerRate (llr P Q) Q (-(InformationTheory.klDiv Q P).toReal) = 0 := by
  rw [← integral_llr_Q_eq P Q hQP]
  exact cramerRate_integral_eq_zero ((integrable_llr_Q_iff hQP).mpr hintQ)

/-- `E_Q(d_KL(P ‖ Q)) = d_KL(P ‖ Q)`. -/
theorem cramerRate_llr_Q_klDiv_eq (P Q : Measure γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P)
    (hintP : Integrable (llr P Q) P) :
    cramerRate (llr P Q) Q ((InformationTheory.klDiv P Q).toReal) =
      InformationTheory.klDiv P Q := by
  have hP0 := cramerRate_llr_P_klDiv_eq_zero P Q hPQ hintP
  have hPfin : cramerRate (llr P Q) P ((InformationTheory.klDiv P Q).toReal) ≠ ⊤ := by simp [hP0]
  have hQfin : cramerRate (llr P Q) Q ((InformationTheory.klDiv P Q).toReal) ≠ ⊤ :=
    mt (cramerRate_llr_P_eq_top_iff P Q hPQ hQP _).mpr hPfin
  rw [← ENNReal.ofReal_toReal hQfin, toReal_cramerRate_llr_Q_eq_add P Q hPQ hQP _ hPfin,
    hP0, ENNReal.toReal_zero, zero_add,
    ENNReal.ofReal_toReal (InformationTheory.klDiv_ne_top hPQ hintP)]

/-- `E_P(-d_KL(Q ‖ P)) = d_KL(Q ‖ P)`. -/
theorem cramerRate_llr_P_neg_klDiv_eq (P Q : Measure γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P)
    (hintQ : Integrable (llr Q P) Q) :
    cramerRate (llr P Q) P (-(InformationTheory.klDiv Q P).toReal) =
      InformationTheory.klDiv Q P := by
  have hQ0 := cramerRate_llr_Q_neg_klDiv_eq_zero P Q hQP hintQ
  have hQfin : cramerRate (llr P Q) Q (-(InformationTheory.klDiv Q P).toReal) ≠ ⊤ := by
    simp [hQ0]
  have hPfin : cramerRate (llr P Q) P (-(InformationTheory.klDiv Q P).toReal) ≠ ⊤ :=
    mt (cramerRate_llr_P_eq_top_iff P Q hPQ hQP _).mp hQfin
  rw [← ENNReal.ofReal_toReal hPfin, toReal_cramerRate_llr_P_eq_sub P Q hPQ hQP _ hQfin,
    hQ0, ENNReal.toReal_zero, zero_sub, neg_neg,
    ENNReal.ofReal_toReal (InformationTheory.klDiv_ne_top hQP hintQ)]

/-- For `θ ∈ [-(klDiv Q P).toReal, (klDiv P Q).toReal]`, `cramerRate (llr P Q) Q θ` is finite. -/
theorem cramerRate_llr_Q_ne_top_of_mem_Icc (P Q : Measure γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P)
    (hintP : Integrable (llr P Q) P) (hintQ : Integrable (llr Q P) Q) {θ : ℝ}
    (hθ : θ ∈ Icc (-(InformationTheory.klDiv Q P).toReal) ((InformationTheory.klDiv P Q).toReal)) :
    cramerRate (llr P Q) Q θ ≠ ⊤ := by
  set mQ := -(InformationTheory.klDiv Q P).toReal
  set mP := (InformationTheory.klDiv P Q).toReal
  rcases hθ.1.eq_or_lt with h_eq | hlt
  · rw [← h_eq, cramerRate_llr_Q_neg_klDiv_eq_zero P Q hQP hintQ]; simp
  have hdiff : 0 < mP - mQ := sub_pos.mpr (hlt.trans_le hθ.2)
  let b : ℝ≥0 := ⟨(θ - mQ) / (mP - mQ), div_nonneg (sub_nonneg.mpr hθ.1) hdiff.le⟩
  let a : ℝ≥0 := ⟨(mP - θ) / (mP - mQ), div_nonneg (sub_nonneg.mpr hθ.2) hdiff.le⟩
  have hab : a + b = 1 := by
    ext
    change (mP - θ) / (mP - mQ) + (θ - mQ) / (mP - mQ) = 1
    rw [← add_div, sub_add_sub_cancel, div_self hdiff.ne']
  have hcomb : (a : ℝ) * mQ + (b : ℝ) * mP = θ := by
    change (mP - θ) / (mP - mQ) * mQ + (θ - mQ) / (mP - mQ) * mP = θ
    field_simp [hdiff.ne']; ring
  have hle := hcomb ▸ cramerRate_combo_le (llr P Q) Q hab
  rw [cramerRate_llr_Q_neg_klDiv_eq_zero P Q hQP hintQ,
    cramerRate_llr_Q_klDiv_eq P Q hPQ hQP hintP, mul_zero, zero_add] at hle
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (InformationTheory.klDiv_ne_top hPQ hintP)) hle

/-- For `θ ∈ [-(klDiv Q P).toReal, (klDiv P Q).toReal]`, `cramerRate (llr P Q) P θ` is finite. -/
theorem cramerRate_llr_P_ne_top_of_mem_Icc (P Q : Measure γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P)
    (hintP : Integrable (llr P Q) P) (hintQ : Integrable (llr Q P) Q) {θ : ℝ}
    (hθ : θ ∈ Icc (-(InformationTheory.klDiv Q P).toReal) ((InformationTheory.klDiv P Q).toReal)) :
    cramerRate (llr P Q) P θ ≠ ⊤ :=
  mt (cramerRate_llr_P_eq_top_iff P Q hPQ hQP θ).mp
    (cramerRate_llr_Q_ne_top_of_mem_Icc P Q hPQ hQP hintP hintQ hθ)

/-- Above `-(klDiv Q P).toReal`, `cramerRate (llr P Q) Q` agrees with `cramerRatePos`. -/
theorem cramerRate_llr_Q_eq_cramerRatePos (P Q : Measure γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQP : Q ≪ P)
    (hintQ : Integrable (llr Q P) Q) {θ : ℝ}
    (hθ : -(InformationTheory.klDiv Q P).toReal ≤ θ) :
    cramerRate (llr P Q) Q θ = cramerRatePos (llr P Q) Q θ := by
  refine cramerRate_eq_cramerRatePos_of_ge ((integrable_llr_Q_iff hQP).mpr hintQ) ?_
  rwa [integral_llr_Q_eq P Q hQP]

/-- Below `(klDiv P Q).toReal`, `cramerRate (llr P Q) P` agrees with `cramerRateNeg`. -/
theorem cramerRate_llr_P_eq_cramerRateNeg (P Q : Measure γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    (hintP : Integrable (llr P Q) P) {θ : ℝ}
    (hθ : θ ≤ (InformationTheory.klDiv P Q).toReal) :
    cramerRate (llr P Q) P θ = cramerRateNeg (llr P Q) P θ := by
  refine cramerRate_eq_cramerRateNeg_of_le hintP ?_
  rwa [integral_llr_P_eq P Q hPQ]

/-! ### Finite-`m` product Cramér upper bounds -/

/-- Coordinate projection of `X` under `Measure.pi (fun _ : ι ↦ μ)` is identically distributed
with `X` under `μ`. -/
theorem identDistrib_eval_pi {ι : Type*} [Fintype ι] {X : γ → ℝ} {μ : Measure γ}
    [IsProbabilityMeasure μ] (hX : AEMeasurable X μ) (i : ι) :
    IdentDistrib (fun ω : ι → γ ↦ X (ω i)) X (Measure.pi fun _ : ι ↦ μ) μ :=
  let hmp := measurePreserving_eval (fun _ : ι ↦ μ) i
  { aemeasurable_fst := hX.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
    aemeasurable_snd := hX
    map_eq := by
      change (Measure.pi fun _ : ι ↦ μ).map (X ∘ Function.eval i) = μ.map X
      rw [← AEMeasurable.map_map_of_aemeasurable
        (hmp.map_eq.symm ▸ hX) hmp.measurable.aemeasurable, hmp.map_eq] }

/-- Non-asymptotic right-tail Chernoff bound (`ℝ≥0∞` form) for `m ≥ 1` i.i.d. draws under
`Measure.pi`. -/
theorem prob_pi_empiricalMean_ge_le_exp_cramerRatePos {X : γ → ℝ} {μ : Measure γ}
    [IsProbabilityMeasure μ] (hX : AEMeasurable X μ) {m : ℕ} (hm : 1 ≤ m) (a : ℝ) :
    (Measure.pi fun _ : Fin m ↦ μ) {ω | a ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, X (ω i)} ≤
      EReal.exp (-((m : ℝ) : EReal) * (cramerRatePos X μ a : EReal)) := by
  let μPi := Measure.pi fun _ : Fin m ↦ μ
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let i0 : Fin m := ⟨0, hm⟩
  have hindep : iIndepFun (fun (i : Fin m) (ω : Fin m → γ) ↦ X (ω i)) μPi :=
    iIndepFun_pi fun _ ↦ hX
  have hident_i : ∀ i : Fin m, IdentDistrib (fun ω : Fin m → γ ↦ X (ω i)) X μPi μ :=
    identDistrib_eval_pi hX
  have hident : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      ∀ j ∈ (Finset.univ : Finset (Fin m)),
        IdentDistrib (fun ω : Fin m → γ ↦ X (ω i)) (fun ω : Fin m → γ ↦ X (ω j)) μPi μPi :=
    fun i _ j _ ↦ (hident_i i).trans (hident_i j).symm
  by_cases hP0 : μPi {ω | a ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, X (ω i)} = 0
  · rw [hP0]; exact bot_le
  have hP_top : μPi {ω | a ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, X (ω i)} ≠ ∞ := measure_ne_top _ _
  have hPreal_pos : 0 < μPi.real {ω | a ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, X (ω i)} :=
    ENNReal.toReal_pos hP0 hP_top
  let c : ℝ := (m : ℝ)⁻¹ * Real.log (μPi.real {ω | a ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, X (ω i)})
  have hc_nonpos : c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hm_pos.le)
    (Real.log_nonpos hPreal_pos.le measureReal_le_one)
  have hsup : cramerRatePos X μ a ≤ ENNReal.ofReal (-c) := by
    rw [cramerRatePos_def]; refine sSup_le ?_; rintro _ ⟨t, ⟨ht, ht0⟩, rfl⟩
    refine ENNReal.ofReal_le_ofReal ?_
    have ht_i : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        Integrable (fun ω : Fin m → γ ↦ Real.exp (t * X (ω i))) μPi := fun i _ ↦
      ((hident_i i).symm.comp (measurable_const_mul t).exp).integrable_iff.mp ht
    have hsum_int :
        Integrable (fun ω : Fin m → γ ↦ Real.exp (t * (∑ i : Fin m, fun ω ↦ X (ω i)) ω)) μPi := by
      rw [← mgf_pos_iff, hindep.mgf_sum₀ (fun i ↦ (hident_i i).aemeasurable_fst)]
      exact Finset.prod_pos fun i hi ↦ mgf_pos (ht_i i hi)
    have hmgf_sum : mgf (∑ i : Fin m, fun ω : Fin m → γ ↦ X (ω i)) μPi t = mgf X μ t ^ m := by
      rw [mgf_sum_of_identDistrib₀ (fun i ↦ (hident_i i).aemeasurable_fst) hindep hident
        (Finset.mem_univ i0) t, Finset.card_univ, Fintype.card_fin,
        mgf_congr_of_identDistrib _ X (hident_i i0) t]
    have hset : {ω : Fin m → γ | a ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, X (ω i)} =
        {ω | (m : ℝ) * a ≤ (∑ i : Fin m, fun ω : Fin m → γ ↦ X (ω i)) ω} := by
      ext ω; simp only [mem_ofPred_eq, Finset.sum_apply, inv_mul_eq_div, le_div_iff₀' hm_pos]
    have hchern : μPi.real {ω | a ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, X (ω i)} ≤
        Real.exp (-((m : ℝ) * (t * a - cgf X μ t))) := by
      rw [hset]
      refine (measure_ge_le_exp_mul_mgf ((m : ℝ) * a) ht0 hsum_int).trans_eq ?_
      rw [hmgf_sum, ← exp_cgf ht, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; ring
    have hmul := mul_le_mul_of_nonneg_left
      ((Real.log_le_log hPreal_pos hchern).trans_eq (Real.log_exp _)) (inv_nonneg.mpr hm_pos.le)
    dsimp only [c]
    linarith [show (m : ℝ)⁻¹ * -((m : ℝ) * (t * a - cgf X μ t)) = -(t * a - cgf X μ t) by
      field_simp [hm_pos.ne']]
  lift cramerRatePos X μ a to ℝ≥0 using ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsup with r
  have hr_le : (r : ℝ) ≤ -c := (ENNReal.ofReal_le_ofReal_iff (neg_nonneg.mpr hc_nonpos)).mp
    (by simpa [ENNReal.ofReal_coe_nnreal] using hsup)
  have hmc : (m : ℝ) * c = Real.log (μPi.real {ω | a ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, X (ω i)}) := by
    dsimp only [c]; field_simp [hm_pos.ne']
  have hexp_le : Real.exp ((m : ℝ) * c) ≤ Real.exp (-((m : ℝ) * (r : ℝ))) :=
    Real.exp_le_exp.mpr (by nlinarith)
  rw [← ENNReal.ofReal_toReal hP_top, ← measureReal_def, ← Real.exp_log hPreal_pos, ← hmc]
  refine (ENNReal.ofReal_le_ofReal hexp_le).trans_eq ?_
  rw [← EReal.exp_coe, EReal.coe_neg, EReal.coe_mul, neg_mul]
  congr 2

/-- Non-asymptotic left-tail Chernoff bound (`ℝ≥0∞` form) for `m ≥ 1` i.i.d. draws under
`Measure.pi`. -/
theorem prob_pi_empiricalMean_le_le_exp_cramerRateNeg {X : γ → ℝ} {μ : Measure γ}
    [IsProbabilityMeasure μ] (hX : AEMeasurable X μ) {m : ℕ} (hm : 1 ≤ m) (a : ℝ) :
    (Measure.pi fun _ : Fin m ↦ μ) {ω | (m : ℝ)⁻¹ * ∑ i : Fin m, X (ω i) ≤ a} ≤
      EReal.exp (-((m : ℝ) : EReal) * (cramerRateNeg X μ a : EReal)) := by
  have hge := prob_pi_empiricalMean_ge_le_exp_cramerRatePos hX.neg hm (-a)
  rw [cramerRatePos_neg, neg_neg] at hge
  convert hge using 3
  ext ω; simp only [Pi.neg_apply, Finset.sum_neg_distrib, mul_neg, neg_le_neg_iff]

/-- Non-asymptotic right-tail Chernoff bound (`ℝ` form) for `m ≥ 1` i.i.d. draws under
`Measure.pi` when `cramerRatePos X μ a ≠ ⊤`. -/
theorem probReal_pi_empiricalMean_ge_le_exp_cramerRatePos {X : γ → ℝ} {μ : Measure γ}
    [IsProbabilityMeasure μ] (hX : AEMeasurable X μ) {m : ℕ} (hm : 1 ≤ m) (a : ℝ)
    (hfin : cramerRatePos X μ a ≠ ⊤) :
    (Measure.pi fun _ : Fin m ↦ μ).real {ω | a ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, X (ω i)} ≤
      Real.exp (-(m : ℝ) * (cramerRatePos X μ a).toReal) := by
  have h := prob_pi_empiricalMean_ge_le_exp_cramerRatePos hX hm a
  lift cramerRatePos X μ a to ℝ≥0 using hfin with r
  have h' : (Measure.pi fun _ : Fin m ↦ μ) {ω | a ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, X (ω i)} ≤
      ENNReal.ofReal (Real.exp (-(m : ℝ) * (r : ℝ))) := by
    refine h.trans_eq ?_
    rw [EReal.coe_nnreal_eq_coe_real r, neg_mul, ← EReal.coe_mul, ← EReal.coe_neg, EReal.exp_coe,
      neg_mul]
  simpa [measureReal_def, ENNReal.toReal_ofReal (Real.exp_pos _).le] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top h'

/-- Non-asymptotic left-tail Chernoff bound (`ℝ` form) for `m ≥ 1` i.i.d. draws under
`Measure.pi` when `cramerRateNeg X μ a ≠ ⊤`. -/
theorem probReal_pi_empiricalMean_le_le_exp_cramerRateNeg {X : γ → ℝ} {μ : Measure γ}
    [IsProbabilityMeasure μ] (hX : AEMeasurable X μ) {m : ℕ} (hm : 1 ≤ m) (a : ℝ)
    (hfin : cramerRateNeg X μ a ≠ ⊤) :
    (Measure.pi fun _ : Fin m ↦ μ).real {ω | (m : ℝ)⁻¹ * ∑ i : Fin m, X (ω i) ≤ a} ≤
      Real.exp (-(m : ℝ) * (cramerRateNeg X μ a).toReal) := by
  have hge := probReal_pi_empiricalMean_ge_le_exp_cramerRatePos hX.neg hm (-a)
    (by simpa [cramerRatePos_neg] using hfin)
  rw [cramerRatePos_neg, neg_neg] at hge
  convert hge using 3
  ext ω; simp only [Pi.neg_apply, Finset.sum_neg_distrib, mul_neg, neg_le_neg_iff]

end LLRCramer

/-! ### Stirling factorial bound and aligned database-pair Cramér bounds -/

section AlignedDbChernoff

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Stirling upper bound `n! ≤ exp(n log(n/e) + log n + 1)` for `1 ≤ n`. -/
theorem stirling_factorial_le {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) ≤
      Real.exp ((n : ℝ) * Real.log ((n : ℝ) / Real.exp 1) + Real.log (n : ℝ) + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  have hanti := Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  simp only [Function.comp_apply, Stirling.stirlingSeq_one] at hanti
  rw [Stirling.stirlingSeq] at hanti
  have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hden_pos :
      0 < Real.sqrt (2 * (m + 1 : ℕ)) * ((m + 1 : ℕ) / Real.exp 1) ^ (m + 1) := by positivity
  have h1 : ((m + 1).factorial : ℝ) ≤
      (Real.exp 1 / Real.sqrt 2) *
        (Real.sqrt (2 * (m + 1 : ℕ)) * ((m + 1 : ℕ) / Real.exp 1) ^ (m + 1)) :=
    (div_le_iff₀ hden_pos).mp hanti
  have hsqrt : Real.sqrt (2 * (m + 1 : ℕ)) = Real.sqrt 2 * Real.sqrt (m + 1 : ℕ) :=
    Real.sqrt_mul zero_le_two _
  have hsqrt_le : Real.sqrt (m + 1 : ℕ) ≤ (m + 1 : ℕ) := by
    refine Real.sqrt_le_iff.mpr ⟨hm_pos.le, ?_⟩
    have hm1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
    nlinarith
  have h2 : ((m + 1).factorial : ℝ) ≤
      ((m + 1 : ℕ) / Real.exp 1) ^ (m + 1) * (m + 1 : ℕ) * Real.exp 1 := by
    have hcancel : (Real.exp 1 / Real.sqrt 2) *
        (Real.sqrt (2 * (m + 1 : ℕ)) * ((m + 1 : ℕ) / Real.exp 1) ^ (m + 1)) =
        ((m + 1 : ℕ) / Real.exp 1) ^ (m + 1) * Real.sqrt (m + 1 : ℕ) * Real.exp 1 := by
      rw [hsqrt]; field_simp [Real.sqrt_ne_zero'.mpr zero_lt_two]
    rw [hcancel] at h1
    exact h1.trans (by gcongr)
  refine h2.trans_eq ?_
  rw [Real.exp_add, Real.exp_add, Real.exp_log hm_pos, ← Real.rpow_natCast,
    Real.rpow_def_of_pos (div_pos hm_pos (Real.exp_pos 1)),
    mul_comm (Real.log ((m + 1 : ℕ) / Real.exp 1)) ((m + 1 : ℕ) : ℝ)]

/-- Non-asymptotic right-tail Cramér bound (`ℝ` form) for the `n × d` sum under
`alignedDbMeasure n d μ`. -/
theorem alignedDbMeasure_real_sum_ge_le_exp {X : α × β → ℝ} {μ : Measure (α × β)}
    [IsProbabilityMeasure μ] (hX : AEMeasurable X μ) {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (a : ℝ) (hfin : cramerRatePos X μ a ≠ ⊤) :
    (alignedDbMeasure n d μ).real
        {z | (d * n : ℝ) * a ≤ ∑ i : Fin n, ∑ l : Fin d, X (z.1 i l, z.2 i l)} ≤
      Real.exp (-(d * n : ℝ) * (cramerRatePos X μ a).toReal) := by
  let μd := Measure.pi fun _ : Fin d ↦ μ
  let μnd := Measure.pi fun _ : Fin n ↦ μd
  let rowSum : (Fin d → α × β) → ℝ := fun w ↦ ∑ l : Fin d, X (w l)
  have hrow_meas : AEMeasurable rowSum μd :=
    Finset.aemeasurable_fun_sum _ fun l _ ↦ (identDistrib_eval_pi hX l).aemeasurable_fst
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hdn_pos : (0 : ℝ) < (d * n : ℝ) := mul_pos hd_pos hn_pos
  have heq_set : (alignedDbMeasure n d μ).real
        {z | (d * n : ℝ) * a ≤ ∑ i : Fin n, ∑ l : Fin d, X (z.1 i l, z.2 i l)} =
      μnd.real {f : Fin n → Fin d → α × β | (d * n : ℝ) * a ≤ ∑ i : Fin n, rowSum (f i)} := by
    rw [measureReal_def, measureReal_def, alignedDbMeasure_def,
      (rowPairToDbPair α β n d).map_apply]
    congr 2
  rw [heq_set]
  let E := {f : Fin n → Fin d → α × β | (d * n : ℝ) * a ≤ ∑ i : Fin n, rowSum (f i)}
  by_cases hP0 : μnd E = 0
  · rw [measureReal_def, hP0, ENNReal.toReal_zero]; exact (Real.exp_pos _).le
  have hP_top : μnd E ≠ ∞ := measure_ne_top _ _
  have hPreal_pos : 0 < μnd.real E := ENNReal.toReal_pos hP0 hP_top
  let c : ℝ := ((d * n : ℝ))⁻¹ * Real.log (μnd.real E)
  have hc_nonpos : c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hdn_pos.le)
    (Real.log_nonpos hPreal_pos.le measureReal_le_one)
  let i0 : Fin n := ⟨0, hn⟩
  let l0 : Fin d := ⟨0, hd⟩
  have hind_d : iIndepFun (fun (l : Fin d) (w : Fin d → α × β) ↦ X (w l)) μd :=
    iIndepFun_pi fun _ ↦ hX
  have hid_d : ∀ l : Fin d, IdentDistrib (fun w : Fin d → α × β ↦ X (w l)) X μd μ :=
    identDistrib_eval_pi hX
  have hind_n : iIndepFun (fun (i : Fin n) (f : Fin n → Fin d → α × β) ↦ rowSum (f i)) μnd :=
    iIndepFun_pi fun _ ↦ hrow_meas
  have hid_n : ∀ i : Fin n, IdentDistrib (fun f : Fin n → Fin d → α × β ↦ rowSum (f i))
      rowSum μnd μd := identDistrib_eval_pi hrow_meas
  have hsup : cramerRatePos X μ a ≤ ENNReal.ofReal (-c) := by
    rw [cramerRatePos_def]; refine sSup_le ?_; rintro _ ⟨t, ⟨ht, ht0⟩, rfl⟩
    refine ENNReal.ofReal_le_ofReal ?_
    have ht_d : ∀ l ∈ (Finset.univ : Finset (Fin d)),
        Integrable (fun w : Fin d → α × β ↦ Real.exp (t * X (w l))) μd := fun l _ ↦
      ((hid_d l).symm.comp (measurable_const_mul t).exp).integrable_iff.mp ht
    have hrow_int : Integrable (fun w : Fin d → α × β ↦ Real.exp (t * rowSum w)) μd := by
      have h1 : Integrable (fun w ↦ Real.exp (t * (∑ l : Fin d, fun w ↦ X (w l)) w)) μd := by
        rw [← mgf_pos_iff, hind_d.mgf_sum₀ (fun l ↦ (hid_d l).aemeasurable_fst)]
        exact Finset.prod_pos fun l hl ↦ mgf_pos (ht_d l hl)
      simpa [rowSum, Finset.sum_apply] using h1
    have ht_n : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        Integrable (fun f : Fin n → Fin d → α × β ↦ Real.exp (t * rowSum (f i))) μnd := fun i _ ↦
      ((hid_n i).symm.comp (measurable_const_mul t).exp).integrable_iff.mp hrow_int
    have hsum_int :
        Integrable (fun f : Fin n → Fin d → α × β ↦
          Real.exp (t * (∑ i : Fin n, fun f ↦ rowSum (f i)) f)) μnd := by
      rw [← mgf_pos_iff, hind_n.mgf_sum₀ (fun i ↦ (hid_n i).aemeasurable_fst)]
      exact Finset.prod_pos fun i hi ↦ mgf_pos (ht_n i hi)
    have hmgf_d : mgf rowSum μd t = mgf X μ t ^ d := by
      have h1 := mgf_sum_of_identDistrib₀ (fun l ↦ (hid_d l).aemeasurable_fst) hind_d
        (fun l₁ _ l₂ _ ↦ (hid_d l₁).trans (hid_d l₂).symm) (Finset.mem_univ l0) t
      rw [Finset.card_univ, Fintype.card_fin,
        mgf_congr_of_identDistrib _ X (hid_d l0) t] at h1
      simpa [mgf, rowSum, Finset.sum_apply] using h1
    have hmgf_nd : mgf (∑ i : Fin n, fun f : Fin n → Fin d → α × β ↦ rowSum (f i)) μnd t =
        mgf X μ t ^ (d * n) := by
      rw [mgf_sum_of_identDistrib₀ (fun i ↦ (hid_n i).aemeasurable_fst) hind_n
        (fun i₁ _ i₂ _ ↦ (hid_n i₁).trans (hid_n i₂).symm) (Finset.mem_univ i0) t,
        Finset.card_univ, Fintype.card_fin,
        mgf_congr_of_identDistrib _ rowSum (hid_n i0) t, hmgf_d, ← pow_mul]
    have hchern : μnd.real E ≤ Real.exp (-((d * n : ℝ) * (t * a - cgf X μ t))) := by
      have hE_eq : E = {f | (d * n : ℝ) * a ≤ (∑ i : Fin n, fun f ↦ rowSum (f i)) f} := by
        ext f; simp [E]
      rw [hE_eq]
      refine (measure_ge_le_exp_mul_mgf ((d * n : ℝ) * a) ht0 hsum_int).trans_eq ?_
      rw [hmgf_nd, ← exp_cgf ht, ← Real.exp_nat_mul, ← Real.exp_add]
      push_cast; congr 1; ring
    have hmul := mul_le_mul_of_nonneg_left
      ((Real.log_le_log hPreal_pos hchern).trans_eq (Real.log_exp _)) (inv_nonneg.mpr hdn_pos.le)
    dsimp only [c]
    linarith [show ((d * n : ℝ))⁻¹ * -((d * n : ℝ) * (t * a - cgf X μ t)) = -(t * a - cgf X μ t)
      by field_simp [hdn_pos.ne']]
  lift cramerRatePos X μ a to ℝ≥0 using hfin with r
  have hr_le : (r : ℝ) ≤ -c := (ENNReal.ofReal_le_ofReal_iff (neg_nonneg.mpr hc_nonpos)).mp
    (by simpa [ENNReal.ofReal_coe_nnreal] using hsup)
  have hmc : (d * n : ℝ) * c = Real.log (μnd.real E) := by
    dsimp only [c]; field_simp [hdn_pos.ne']
  rw [← Real.exp_log hPreal_pos, ← hmc, ENNReal.coe_toReal]
  exact Real.exp_le_exp.mpr (by nlinarith)

/-- Non-asymptotic left-tail Cramér bound (`ℝ` form) for the `n × d` sum under
`alignedDbMeasure n d μ`. -/
theorem alignedDbMeasure_real_sum_le_le_exp {X : α × β → ℝ} {μ : Measure (α × β)}
    [IsProbabilityMeasure μ] (hX : AEMeasurable X μ) {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (a : ℝ) (hfin : cramerRateNeg X μ a ≠ ⊤) :
    (alignedDbMeasure n d μ).real
        {z | ∑ i : Fin n, ∑ l : Fin d, X (z.1 i l, z.2 i l) ≤ (d * n : ℝ) * a} ≤
      Real.exp (-(d * n : ℝ) * (cramerRateNeg X μ a).toReal) := by
  have hge := alignedDbMeasure_real_sum_ge_le_exp hX.neg hn hd (-a)
    (by simpa [cramerRatePos_neg] using hfin)
  rw [cramerRatePos_neg, neg_neg] at hge
  convert hge using 3
  ext z; simp only [Pi.neg_apply, Finset.sum_neg_distrib, mul_neg, neg_le_neg_iff]

end AlignedDbChernoff

end Papers.arxiv_2311_05874
