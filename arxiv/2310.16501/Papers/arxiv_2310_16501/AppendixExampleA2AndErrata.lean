module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cong Li, Tianjiao Feng, Xiudeng Zheng,
   Sabin Lessard, Yi Tao, "Noise-induced stochastic Nash equilibrium", arXiv:2310.16501 (v1),
   https://arxiv.org/abs/2310.16501v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_16501.AppendixExampleA1

/-!
# Stochastic Nash Equilibrium: Appendix Example A2 and Errata Counterexamples

Formalization of Appendix Example A2 (Eq. A31–A33) in `arXiv:2310.16501v1` and compiling
counterexamples (`errata_eq11_counterexample`, `errata_exA1_eqA28_counterexample`,
`errata_exA2_a_regime_counterexample`) disproving the algebraic claims documented in
`README.md#formalization-notes`.
-/

namespace Papers.arxiv_2310_16501

open MeasureTheory ProbabilityTheory Set

public section

section ExampleA2

/-- Random payoff matrix of Example A2 (Eq. A31):
$\mathbf{A}(\eta) = \begin{pmatrix} c + (1 - a)(1 - \hat{v})\eta & b - (1 - a)\hat{v}\eta \\
c - a(1 - \hat{v})\eta & b + a\hat{v}\eta \end{pmatrix}$. -/
noncomputable def exA2Payoff (b c a vHat η : ℝ) : PayoffMatrix2 :=
  Matrix.of ![![c + (1 - a) * (1 - vHat) * η, b - (1 - a) * vHat * η],
    ![c - a * (1 - vHat) * η, b + a * vHat * η]]

@[simp]
lemma exA2Payoff_apply (b c a vHat η : ℝ) :
    exA2Payoff b c a vHat η 0 0 = c + (1 - a) * (1 - vHat) * η ∧
      exA2Payoff b c a vHat η 0 1 = b - (1 - a) * vHat * η ∧
      exA2Payoff b c a vHat η 1 0 = c - a * (1 - vHat) * η ∧
      exA2Payoff b c a vHat η 1 1 = b + a * vHat * η := by
  simp [exA2Payoff]

lemma exA2_strategyDiff (b c a vHat η v : ℝ) :
    strategyDiff (exA2Payoff b c a vHat η) v = (v - vHat) * η := by
  simp only [strategyDiff_eq, exA2Payoff_apply]
  ring

lemma exA2_contrastPayoff (b c a vHat η : ℝ) :
    contrastPayoff (exA2Payoff b c a vHat η) = η := by
  simp only [contrastPayoff_def, exA2Payoff_apply]
  ring

lemma exA2_det (b c a vHat η : ℝ) :
    (exA2Payoff b c a vHat η).det = η * (c * vHat + b * (1 - vHat)) := by
  simp only [Matrix.det_fin_two, exA2Payoff_apply]
  ring

lemma exA2_strategyPayoff (b c a vHat η u v : ℝ) :
    strategyPayoff (exA2Payoff b c a vHat η) u v =
      (v * c + (1 - v) * b) + (v - vHat) * (u - a) * η := by
  simp only [strategyPayoff_eq, exA2Payoff_apply]
  ring

lemma exA2_measurable {Ω : Type*} [MeasurableSpace Ω] {b c a vHat : ℝ} {η : Ω → ℝ}
    (hη : Measurable η) :
    MeasurablePayoff (fun ω ↦ exA2Payoff b c a vHat (η ω)) := by
  rw [measurablePayoff_iff]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [exA2Payoff, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one] <;>
    fun_prop

/-- Exact properties of Example A2 on a general probability space with zero-mean, non-a.s.-zero
noise $\eta$: $\hat{v}$ is the unique weak SNE, $D = 0$,
$G = \frac{1 - a}{(c\hat{v} + b(1 - \hat{v}))^2} \langle \eta^2 \rangle > 0$,
$H = \frac{-a}{(c\hat{v} + b(1 - \hat{v}))^2} \langle \eta^2 \rangle < 0$,
$\hat{u} = a$, and $\phi(v) = a$ for all $v \neq \hat{v}$ across *all* $a \in (0, 1)$. -/
theorem exA2_analysis {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {b c a vHat lo hi : ℝ} (hb : 0 < b) (hc : 0 < c)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hvHat : vHat ∈ Set.Ioo (0 : ℝ) 1)
    {η : Ω → ℝ} (hηm : Measurable η)
    (hAb : IsUniformlyBoundedPos (fun ω ↦ exA2Payoff b c a vHat (η ω)) lo hi)
    (hmean : ∫ ω, η ω ∂P = 0)
    (hnonconst : P {ω | η ω = 0} < 1) :
    IsWeakSNE P (fun ω ↦ exA2Payoff b c a vHat (η ω)) vHat ∧
      (∀ v, IsWeakSNE P (fun ω ↦ exA2Payoff b c a vHat (η ω)) v → v = vHat) ∧
      stabilityIndexD P (fun ω ↦ exA2Payoff b c a vHat (η ω)) = 0 ∧
      thirdOrderIndexG P (fun ω ↦ exA2Payoff b c a vHat (η ω)) =
        (1 - a) * (∫ ω, (η ω) ^ 2 ∂P) / (c * vHat + b * (1 - vHat)) ^ 2 ∧
      thirdOrderIndexH P (fun ω ↦ exA2Payoff b c a vHat (η ω)) =
        -a * (∫ ω, (η ω) ^ 2 ∂P) / (c * vHat + b * (1 - vHat)) ^ 2 ∧
      criticalThresholdU P (fun ω ↦ exA2Payoff b c a vHat (η ω)) = a ∧
      ∀ v ∈ Set.Icc (0 : ℝ) 1, v ≠ vHat →
        bestReplyPhi P (fun ω ↦ exA2Payoff b c a vHat (η ω)) v = a := by
  let A : Ω → PayoffMatrix2 := fun ω ↦ exA2Payoff b c a vHat (η ω)
  have hAm : MeasurablePayoff A := exA2_measurable hηm
  have hK_pos : 0 < c * vHat + b * (1 - vHat) := by
    have h1 : 0 < c * vHat := mul_pos hc hvHat.1
    have h2 : 0 < b * (1 - vHat) := mul_pos hb (sub_pos.mpr hvHat.2)
    linarith
  have hK_ne : c * vHat + b * (1 - vHat) ≠ 0 := ne_of_gt hK_pos
  have hv_icc : vHat ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hvHat.1, le_of_lt hvHat.2⟩
  have hprob_v : P {ω | strategyDiff (A ω) vHat = 0} = 1 := by
    have huniv : {ω | strategyDiff (A ω) vHat = 0} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, A, exA2_strategyDiff, sub_self,
        zero_mul]
    rw [huniv, measure_univ]
  have hw : IsWeakSNE P A vHat :=
    (isWeakSNE_iff_ae_strategyDiff_eq_zero P hAm hAb hv_icc).mpr hprob_v
  have hnondeg : P {ω | A ω 0 0 = A ω 1 0 ∧ A ω 1 1 = A ω 0 1} < 1 := by
    have hsub : {ω | A ω 0 0 = A ω 1 0 ∧ A ω 1 1 = A ω 0 1} ⊆ {ω | η ω = 0} := by
      intro ω ⟨h0, _⟩
      have hd : strategyDiff (A ω) 1 = 0 := by
        simp only [strategyDiff_eq, mul_one, sub_self, mul_zero, sub_zero, sub_eq_zero]
        exact h0
      rw [show A ω = exA2Payoff b c a vHat (η ω) from rfl, exA2_strategyDiff, mul_eq_zero] at hd
      exact hd.resolve_left (sub_ne_zero.mpr (ne_of_gt hvHat.2))
    exact lt_of_le_of_lt (measure_mono hsub) hnonconst
  have huniq : ∀ v, IsWeakSNE P A v → v = vHat :=
    fun v hv ↦ weakSNE_unique P hAm hAb hnondeg hv hw
  have hD : stabilityIndexD P A = 0 := by
    rw [stabilityIndexD_def]
    have hfn : (fun ω ↦ (contrastPayoff (A ω)) ^ 2 / (A ω).det) =
        fun ω ↦ η ω / (c * vHat + b * (1 - vHat)) := by
      ext ω
      rw [show A ω = exA2Payoff b c a vHat (η ω) from rfl, exA2_contrastPayoff, exA2_det]
      by_cases hη0 : η ω = 0
      · simp [hη0]
      · field_simp [hη0, hK_ne]
    rw [hfn, integral_div, hmean, zero_div]
  have hη_bd : ∀ ω, |η ω| ≤ 2 * (hi - lo) := fun ω ↦ by
    simpa [A, exA2_contrastPayoff] using hAb.abs_contrastPayoff_le ω
  have hη_int : Integrable η P :=
    Integrable.of_bound hηm.aestronglyMeasurable (2 * (hi - lo)) (ae_of_all _ hη_bd)
  have hη2_int : Integrable (fun ω ↦ (η ω) ^ 2) P :=
    Integrable.of_bound (hηm.pow_const 2).aestronglyMeasurable ((2 * (hi - lo)) ^ 2)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        have := hη_bd ω
        nlinarith [abs_nonneg (η ω)])
  have hG : thirdOrderIndexG P A =
      (1 - a) * (∫ ω, (η ω) ^ 2 ∂P) / (c * vHat + b * (1 - vHat)) ^ 2 := by
    rw [thirdOrderIndexG_def]
    have hfn :
        (fun ω ↦ (contrastPayoff (A ω)) ^ 3 / (A ω).det ^ 2 * (A ω 0 0 - A ω 0 1)) =
          fun ω ↦ ((c - b) / (c * vHat + b * (1 - vHat)) ^ 2) * η ω +
            ((1 - a) / (c * vHat + b * (1 - vHat)) ^ 2) * (η ω) ^ 2 := by
      ext ω
      have hdiff0 : A ω 0 0 - A ω 0 1 = c - b + (1 - a) * η ω := by
        simp only [A, exA2Payoff_apply]
        ring
      rw [show A ω = exA2Payoff b c a vHat (η ω) from rfl, exA2_contrastPayoff, exA2_det, hdiff0]
      by_cases hη0 : η ω = 0
      · simp [hη0]
      · field_simp [hη0, hK_ne]
    rw [hfn, integral_add (hη_int.const_mul _) (hη2_int.const_mul _),
      integral_const_mul, integral_const_mul, hmean, mul_zero, zero_add]
    ring
  have hH : thirdOrderIndexH P A =
      -a * (∫ ω, (η ω) ^ 2 ∂P) / (c * vHat + b * (1 - vHat)) ^ 2 := by
    rw [thirdOrderIndexH_def]
    have hfn :
        (fun ω ↦ (contrastPayoff (A ω)) ^ 3 / (A ω).det ^ 2 * (A ω 1 0 - A ω 1 1)) =
          fun ω ↦ ((c - b) / (c * vHat + b * (1 - vHat)) ^ 2) * η ω +
            ((-a) / (c * vHat + b * (1 - vHat)) ^ 2) * (η ω) ^ 2 := by
      ext ω
      have hdiff1 : A ω 1 0 - A ω 1 1 = c - b - a * η ω := by
        simp only [A, exA2Payoff_apply]
        ring
      rw [show A ω = exA2Payoff b c a vHat (η ω) from rfl, exA2_contrastPayoff, exA2_det, hdiff1]
      by_cases hη0 : η ω = 0
      · simp [hη0]
      · field_simp [hη0, hK_ne]
        ring
    rw [hfn, integral_add (hη_int.const_mul _) (hη2_int.const_mul _),
      integral_const_mul, integral_const_mul, hmean, mul_zero, zero_add]
    ring
  have hGH_pos := (thirdOrderIndexG_sub_H P hAm hAb hnondeg hw).2
  have huHat : criticalThresholdU P A = a := by
    rw [criticalThresholdU_eq_H_div_H_sub_G P hAm hAb hnondeg hw, hG, hH]
    have hGH_ne :
        -a * (∫ ω, (η ω) ^ 2 ∂P) / (c * vHat + b * (1 - vHat)) ^ 2 -
          (1 - a) * (∫ ω, (η ω) ^ 2 ∂P) / (c * vHat + b * (1 - vHat)) ^ 2 ≠ 0 := by
      linarith
    have hη2_ne : ∫ ω, (η ω) ^ 2 ∂P ≠ 0 := by
      intro h0
      rw [h0, mul_zero, zero_div] at hG hH
      linarith
    field_simp [hK_ne, hη2_ne]
    ring
  have hphi : ∀ v ∈ Set.Icc (0 : ℝ) 1, v ≠ vHat → bestReplyPhi P A v = a := by
    intro v hv hne
    have hprob : P {ω | strategyDiff (A ω) v = 0} < 1 := by
      have heq : {ω | strategyDiff (A ω) v = 0} = {ω | η ω = 0} := by
        ext ω
        simp only [Set.mem_ofPred_eq, A, exA2_strategyDiff, mul_eq_zero, sub_ne_zero.mpr hne,
          false_or]
      rw [heq]
      exact hnonconst
    have ha_icc : a ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ha.1, le_of_lt ha.2⟩
    rw [bestReplyPhi_eq_iff P hAm hAb ha_icc hv hprob]
    refine Or.inr (Or.inr ⟨ha, ?_⟩)
    rw [dQdu_def]
    have hfn : (fun ω ↦ strategyDiff (A ω) v / strategyPayoff (A ω) a v) =
        fun ω ↦ ((v - vHat) / (v * c + (1 - v) * b)) * η ω := by
      ext ω
      rw [show A ω = exA2Payoff b c a vHat (η ω) from rfl, exA2_strategyDiff, exA2_strategyPayoff,
        sub_self, mul_zero, zero_mul, add_zero]
      ring
    rw [hfn, integral_const_mul, hmean, mul_zero]
  exact ⟨hw, huniq, hD, hG, hH, huHat, hphi⟩

/-- Exact repaired Eq. (A33) formula for $F(u, v) = \partial Q(u, v)/\partial u$ in Example A2:
$F(u, v) = (v - \hat{v})\left\langle \frac{\eta}{(vc + (1-v)b) + (v - \hat{v})(u - a)\eta}
\right\rangle$. -/
theorem exA2_dQdu_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (b c a vHat u v : ℝ) (η : Ω → ℝ) :
    dQdu P (fun ω ↦ exA2Payoff b c a vHat (η ω)) u v =
      (v - vHat) * ∫ ω, (η ω / ((v * c + (1 - v) * b) + (v - vHat) * (u - a) * η ω)) ∂P := by
  rw [dQdu_def, ← integral_const_mul]
  congr 1
  ext ω
  rw [exA2_strategyDiff, exA2_strategyPayoff]
  ring

end ExampleA2

section ErrataCounterexamples

/-- Counterexample to Eq. (11) (line 251), where the paper drops the positive factor $(1 + r)^2$
from the formula for $D$ in the case $a_{11} - a_{21} = r(a_{22} - a_{12})$: for $r = 1$ and the
deterministic matrix $\mathbf{A} = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$, we have
$\hat{v} = 1/2$, $D = 4/3$, whereas $\langle (a_{22} - a_{12}) / (r a_{22} + a_{21}) \rangle = 1/3
\neq 4/3$. -/
theorem errata_eq11_counterexample :
    ∃ (P : Measure Unit) (_ : IsProbabilityMeasure P) (A : Unit → PayoffMatrix2),
      A () = Matrix.of ![![(2 : ℝ), 1], ![1, 2]] ∧
      IsWeakSNE P A (1 / 2) ∧
      stabilityIndexD P A = 4 / 3 ∧
      ∫ ω, ((A ω 1 1 - A ω 0 1) / (1 * A ω 1 1 + A ω 1 0)) ∂P = 1 / 3 ∧
      stabilityIndexD P A ≠ ∫ ω, ((A ω 1 1 - A ω 0 1) / (1 * A ω 1 1 + A ω 1 0)) ∂P := by
  let A : Unit → PayoffMatrix2 := fun _ ↦ Matrix.of ![![(2 : ℝ), 1], ![1, 2]]
  let P : Measure Unit := Measure.dirac ()
  have hP : IsProbabilityMeasure P := MeasureTheory.Measure.dirac.isProbabilityMeasure
  have hm : MeasurablePayoff A := by rw [measurablePayoff_iff]; intro i j; exact measurable_const
  have hbd : IsUniformlyBoundedPos A 1 2 := by
    rw [isUniformlyBoundedPos_iff]
    refine ⟨zero_lt_one, fun _ i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;>
      simp only [A, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one] <;>
      constructor <;> norm_num
  have hpr : P {ω | A ω 0 0 - A ω 1 0 = 1 * (A ω 1 1 - A ω 0 1)} = 1 := by
    have huniv : {ω | A ω 0 0 - A ω 1 0 = 1 * (A ω 1 1 - A ω 0 1)} = Set.univ := by
      ext ω
      simp [A]
    rw [huniv, measure_univ]
  obtain ⟨hw, hD⟩ := isWeakSNE_ratio_of_ae_prop P hm hbd (r := 1) zero_lt_one hpr
  have hw' : IsWeakSNE P A (1 / 2) := by
    simpa [show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num] using hw
  have hint : ∫ ω, ((A ω 1 1 - A ω 0 1) / (1 * A ω 1 1 + A ω 1 0)) ∂P = 1 / 3 := by
    dsimp [P]
    rw [integral_dirac]
    simp [A]
    norm_num
  have hD_val : stabilityIndexD P A = 4 / 3 := by
    rw [hD, hint]
    norm_num
  exact ⟨P, hP, A, rfl, hw', hD_val, hint, by rw [hD_val, hint]; norm_num⟩

/-- Counterexample to the right-hand side of Eq. (A28) (line 682), which omits the factor
$(r + 1)^2$: in Example A1 with $b = 1, c = 1, r = 1, s = 7/10, p = 7/10$, we have
$D = 28/351$ while the printed formula gives $7/351$. -/
theorem errata_exA1_eqA28_counterexample :
    stabilityIndexD (boolBernoulliMeasure ⟨7 / 10, ⟨by norm_num, by norm_num⟩⟩)
        (exA1Payoff 1 1 1 (7 / 10)) = 28 / 351 ∧
      (7 / 10 : ℝ) * ((2 * (7 / 10 : ℝ) - 1) * (1 + 1 * 1) - 1 * (7 / 10)) /
        ((1 + 1 * 1) ^ 2 - 1 ^ 2 * (7 / 10) ^ 2) = 7 / 351 ∧
      stabilityIndexD (boolBernoulliMeasure ⟨7 / 10, ⟨by norm_num, by norm_num⟩⟩)
          (exA1Payoff 1 1 1 (7 / 10)) ≠
        (7 / 10 : ℝ) * ((2 * (7 / 10 : ℝ) - 1) * (1 + 1 * 1) - 1 * (7 / 10)) /
          ((1 + 1 * 1) ^ 2 - 1 ^ 2 * (7 / 10) ^ 2) := by
  let p : Set.Icc (0 : ℝ) 1 := ⟨7 / 10, ⟨by norm_num, by norm_num⟩⟩
  have hD := exA1_stabilityIndexD (b := 1) (c := 1) (r := 1) (s := 7 / 10)
    (by norm_num) (by norm_num) (by norm_num) p (by norm_num)
  have hD_val :
      stabilityIndexD (boolBernoulliMeasure ⟨7 / 10, ⟨by norm_num, by norm_num⟩⟩)
        (exA1Payoff 1 1 1 (7 / 10)) = 28 / 351 := by
    have hp : (⟨7 / 10, ⟨by norm_num, by norm_num⟩⟩ : Set.Icc (0 : ℝ) 1) = p := rfl
    rw [hp, hD]
    simp only [p]
    norm_num
  have hrhs :
      (7 / 10 : ℝ) * ((2 * (7 / 10 : ℝ) - 1) * (1 + 1 * 1) - 1 * (7 / 10)) /
        ((1 + 1 * 1) ^ 2 - 1 ^ 2 * (7 / 10) ^ 2) = 7 / 351 := by
    norm_num
  exact ⟨hD_val, hrhs, by rw [hD_val, hrhs]; norm_num⟩

/-- Counterexample to lines 753–760 and Eq. (A32)–(A33) in Example A2: even when
$a = 2/5 \in [1/3, 1/2)$ or $a = 3/4 \in (1/2, 1)$, the payoff matrix Eq. (A31) has $G > 0 > H$,
$\hat{u} = a \in (0, 1)$, and $\phi(v) = a$ for $v \neq \hat{v}$ (rather than $0 \le H < G$,
$\hat{u} = 1$ or $H < G \le 0$, $\hat{u} = 0$). Also exhibits the discrepancies in the Eq. (A32)
integrand at $\hat{v} = 1/2$ and in the printed Eq. (A33) formula for $F(u, v)$. -/
theorem errata_exA2_a_regime_counterexample :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (η : Bool → ℝ),
      (Measurable η ∧ ∫ ω, η ω ∂P = 0 ∧ P {ω | η ω = 0} < 1) ∧
      (IsUniformlyBoundedPos (fun ω ↦ exA2Payoff 2 3 (2 / 5) (1 / 2) (η ω)) 1 4 ∧
        stabilityIndexD P (fun ω ↦ exA2Payoff 2 3 (2 / 5) (1 / 2) (η ω)) = 0 ∧
        0 < thirdOrderIndexG P (fun ω ↦ exA2Payoff 2 3 (2 / 5) (1 / 2) (η ω)) ∧
        thirdOrderIndexH P (fun ω ↦ exA2Payoff 2 3 (2 / 5) (1 / 2) (η ω)) < 0 ∧
        criticalThresholdU P (fun ω ↦ exA2Payoff 2 3 (2 / 5) (1 / 2) (η ω)) = 2 / 5 ∧
        bestReplyPhi P (fun ω ↦ exA2Payoff 2 3 (2 / 5) (1 / 2) (η ω)) (1 / 4) = 2 / 5) ∧
      (IsUniformlyBoundedPos (fun ω ↦ exA2Payoff 2 3 (3 / 4) (1 / 2) (η ω)) 1 4 ∧
        stabilityIndexD P (fun ω ↦ exA2Payoff 2 3 (3 / 4) (1 / 2) (η ω)) = 0 ∧
        0 < thirdOrderIndexG P (fun ω ↦ exA2Payoff 2 3 (3 / 4) (1 / 2) (η ω)) ∧
        thirdOrderIndexH P (fun ω ↦ exA2Payoff 2 3 (3 / 4) (1 / 2) (η ω)) < 0 ∧
        criticalThresholdU P (fun ω ↦ exA2Payoff 2 3 (3 / 4) (1 / 2) (η ω)) = 3 / 4 ∧
        bestReplyPhi P (fun ω ↦ exA2Payoff 2 3 (3 / 4) (1 / 2) (η ω)) (1 / 4) = 3 / 4) ∧
      (contrastPayoff (exA2Payoff 2 3 (2 / 5) (1 / 2) (1 / 5))) ^ 2 /
          (exA2Payoff 2 3 (2 / 5) (1 / 2) (1 / 5)).det ≠
        ((1 - 2 * (1 / 2 : ℝ)) ^ 2 / ((1 - 1 / 2) * 2 + (1 / 2) * 3)) * (1 / 5) ∧
      dQdu P (fun ω ↦ exA2Payoff 2 3 (2 / 5) (1 / 2) (η ω)) (2 / 5) (1 / 4) ≠
        (1 / 4 - 1 / 2 : ℝ) *
          ∫ ω, (η ω / ((1 / 4 - 1 / 2 : ℝ) * ((2 / 5 : ℝ) * (1 - 2 * (2 / 5)) - 2 / 5) * η ω +
            3 * (1 / 2) + 2 * (1 - 1 / 2))) ∂P := by
  let p : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩
  let P := boolBernoulliMeasure p
  let _ : IsProbabilityMeasure P := boolBernoulli_isProb p
  let η : Bool → ℝ := fun ω ↦ cond ω (1 / 5) (-1 / 5)
  have hηm : Measurable η := measurable_of_countable _
  have hmean : ∫ ω, η ω ∂P = 0 := by
    rw [integral_boolBernoulli]
    norm_num [p, η]
  have hnonconst : P {ω | η ω = 0} < 1 := by
    have hempty : {ω : Bool | η ω = 0} = ∅ := by
      ext ω
      cases ω <;> simp [η]
    rw [hempty, measure_empty]
    exact zero_lt_one
  have hη2 : 0 < ∫ ω, (η ω) ^ 2 ∂P := by
    rw [integral_boolBernoulli]
    norm_num [p, η]
  have hb : (0 : ℝ) < 2 := by norm_num
  have hc : (0 : ℝ) < 3 := by norm_num
  have hvHat : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have ha1 : (2 / 5 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have ha2 : (3 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hAb1 : IsUniformlyBoundedPos (fun ω ↦ exA2Payoff 2 3 (2 / 5) (1 / 2) (η ω)) 1 4 := by
    rw [isUniformlyBoundedPos_iff]
    refine ⟨zero_lt_one, fun ω i j ↦ ?_⟩
    cases ω <;> fin_cases i <;> fin_cases j <;>
      simp only [η, Bool.cond_true, Bool.cond_false]
    all_goals exact ⟨by norm_num, by norm_num⟩
  have hAb2 : IsUniformlyBoundedPos (fun ω ↦ exA2Payoff 2 3 (3 / 4) (1 / 2) (η ω)) 1 4 := by
    rw [isUniformlyBoundedPos_iff]
    refine ⟨zero_lt_one, fun ω i j ↦ ?_⟩
    cases ω <;> fin_cases i <;> fin_cases j <;>
      simp only [η, Bool.cond_true, Bool.cond_false]
    all_goals exact ⟨by norm_num, by norm_num⟩
  obtain ⟨_, _, hD1, hG1, hH1, hu1, hphi1⟩ :=
    exA2_analysis P hb hc ha1 hvHat hηm hAb1 hmean hnonconst
  obtain ⟨_, _, hD2, hG2, hH2, hu2, hphi2⟩ :=
    exA2_analysis P hb hc ha2 hvHat hηm hAb2 hmean hnonconst
  have hK_pos : 0 < (3 * (1 / 2 : ℝ) + 2 * (1 - 1 / 2)) ^ 2 := by positivity
  have hdet_ne :
      (contrastPayoff (exA2Payoff 2 3 (2 / 5) (1 / 2) (1 / 5))) ^ 2 /
          (exA2Payoff 2 3 (2 / 5) (1 / 2) (1 / 5)).det ≠
        ((1 - 2 * (1 / 2 : ℝ)) ^ 2 / ((1 - 1 / 2) * 2 + (1 / 2) * 3)) * (1 / 5) := by
    rw [exA2_contrastPayoff, exA2_det]
    norm_num
  have hA33_ne :
      dQdu P (fun ω ↦ exA2Payoff 2 3 (2 / 5) (1 / 2) (η ω)) (2 / 5) (1 / 4) ≠
        (1 / 4 - 1 / 2 : ℝ) *
          ∫ ω, (η ω / ((1 / 4 - 1 / 2 : ℝ) * ((2 / 5 : ℝ) * (1 - 2 * (2 / 5)) - 2 / 5) * η ω +
            3 * (1 / 2) + 2 * (1 - 1 / 2))) ∂P := by
    rw [exA2_dQdu_eq, integral_boolBernoulli, integral_boolBernoulli]
    norm_num [p, η]
  refine ⟨P, boolBernoulli_isProb p, η, ⟨hηm, hmean, hnonconst⟩,
    ⟨hAb1, hD1, ?_, ?_, hu1, hphi1 (1 / 4) (by norm_num) (by norm_num)⟩,
    ⟨hAb2, hD2, ?_, ?_, hu2, hphi2 (1 / 4) (by norm_num) (by norm_num)⟩,
    hdet_ne, hA33_ne⟩
  · rw [hG1]
    exact div_pos (mul_pos (by norm_num) hη2) hK_pos
  · rw [hH1]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hη2) hK_pos
  · rw [hG2]
    exact div_pos (mul_pos (by norm_num) hη2) hK_pos
  · rw [hH2]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hη2) hK_pos

end ErrataCounterexamples

end

end Papers.arxiv_2310_16501
