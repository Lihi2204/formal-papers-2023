module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Doyon, Friedrich Hübner, Takato
   Yoshimura, "Generalised $T\bar{T}$-deformations of classical free particles",
   arXiv:2312.14855 (v1), https://arxiv.org/abs/2312.14855. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14855.InfiniteVolumeTBA

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 5.3 and Theorem 2.3 Discrepancy Counterexamples for Local TBA

This module formalizes two explicit counterexamples to uncalibrated claims in Section 2.4 and
Section 5.3 of Doyon–Hübner–Yoshimura (`arXiv:2312.14855v1`) under standard Lean axioms:

1. `theoTBA2_bound_A_div_one_sub_A_counterexample`: an explicit interacting potential $\varphi > 0$
   and chemical potential $\beta$ with $A = 1/4$ (satisfying `\eqref{eq:boundCE}`) for which the
   limiting free energy $f$ violates the $A / (1 - A)$ numerator factor in
   `\eqref{eq:boundsolutionsummary}` of `Theorem \ref{thsummaryTBA}`.
2. `theoTBA2_nonuniqueness_counterexample`: a smooth compactly supported $\varphi \ge 0$ with
   $\varphi(0) > 0$ and a Lipschitz weight with $A < 1/10$ (satisfying `\eqref{eq:boundCE}`)
   exhibiting two distinct measurable integrable solutions $\varepsilon_1, \varepsilon_2$ to the
   local TBA equation `\eqref{pseudoenergydeflocal}` everywhere on $\mathbb{R}^2$ with distinct
   free energies ($\varepsilon_2$ violating $e^{-\varepsilon_2} \varphi_{\mathrm{tot}} < 2\pi$).

## Main declarations

- `theoTBA2_bound_A_div_one_sub_A_counterexample`, `theoTBA2_nonuniqueness_counterexample`

## Source correspondence

- `main.tex`, Section 2.4 (`Theorem \ref{thsummaryTBA}`,
  `\eqref{eq:boundsolutionsummary}`, lines 459–471), Section 5.3 (`Theorem \ref{theoTBA2}`,
  line 1320).

## Formalization notes

1. `Theorem \ref{thsummaryTBA}`, `\eqref{eq:boundsolutionsummary}` (`arXiv:2312.14855v1`,
   line 467): writes $-F/(2\pi) \cdot A/(1 - A) \le f \le 0$ instead of $-F/(2\pi)(1 - A)^{-1} \le
   f \le -F/(2\pi) \le 0$; refuted for $A = 1/4$ by
   `theoTBA2_bound_A_div_one_sub_A_counterexample`.
2. `Theorem \ref{thsummaryTBA}` (line 459) and `Theorem \ref{theoTBA2}` (line 1320): state
   unqualified uniqueness of the solution to `\eqref{pseudoenergydeflocal}`, omitting the uniform
   bound $e^{-\varepsilon} \varphi_{\mathrm{tot}} \le c < 2\pi$; refuted for $A < 1/10$ by
   `theoTBA2_nonuniqueness_counterexample`.
-/

public section
noncomputable section
namespace Papers.arxiv_2312_14855

open Filter Function MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Topology

/-! ### 1. Counterexample to the $A / (1 - A)$ Free-Energy Bound -/

/-- Counterexample refuting the $A / (1 - A)$ numerator factor in `\eqref{eq:boundsolutionsummary}`
of `Theorem \ref{thsummaryTBA}` (`arXiv:2312.14855v1`, line 467) under all hypotheses of
`Theorem \ref{theoTBA2}` and `Theorem \ref{thsummaryTBA}` (with $A = 1/4$). -/
theorem theoTBA2_bound_A_div_one_sub_A_counterexample :
    ∃ (P : BethePotential) (β : ℝ × ℝ → EReal),
      let Z := tracerLDAPartitionFunction (fun N ↦ asymptoticTheta (N := N) P) β
      let F := (boltzmannLIntegral β).toReal
      let A := tbaCoupling P β
      let f := ∫ p : ℝ × ℝ, (2 * Real.pi)⁻¹ * mbFreeEnergy (localTBAPseudoEnergy P β p)
      (∀ θ : ℝ, 0 < scatteringShift P θ) ∧ Integrable (scatteringShift P) ∧
        Measurable (fun q : ℝ × ℝ ↦ EReal.exp (-β q)) ∧
        UniformContinuous (fun q : ℝ × ℝ ↦ (EReal.exp (-β q)).toReal) ∧
        (∀ x₁ x₂ θ : ℝ,
          |(EReal.exp (-β (x₁, θ))).toReal - (EReal.exp (-β (x₂, θ))).toReal| ≤ |x₁ - x₂|) ∧
        boltzmannLIntegral β = ENNReal.ofReal (Real.pi ^ 2) ∧ boltzmannSup β = 1 ∧ A = 1 / 4 ∧
        A < (Real.exp 1 / 2) * (Real.sqrt (1 + 4 * Real.exp (-1)) - 1) ∧
        Tendsto (finiteVolFreeEnergy Z) atTop (𝓝 f) ∧
        f < -(F / (2 * Real.pi)) * (A / (1 - A)) ∧
        (F / (2 * Real.pi)) * (A / (1 - A)) < |f| := by
  obtain ⟨P, β, hφ_pos, hφ_int, hmβ, huc, hlip, hF_eq, hsup, hA, hCE, _, _, _⟩ :=
    theoTBA_bound_A_div_one_sub_A_counterexample
  have hF_lt : boltzmannLIntegral β < ⊤ := hF_eq ▸ ENNReal.ofReal_lt_top
  have hsup_lt : boltzmannSup β < ⊤ := hsup ▸ ENNReal.one_lt_top
  have hA_lt : tbaCoupling P β < 1 := by rw [hA]; norm_num
  have hD_ce : tbaCoupling P β <
      (Real.exp 1 / 2) * (Real.sqrt (1 + 4 * Real.exp (-1)) - 1) := by
    rw [tbaCoupling_def]
    have hmul := mul_lt_mul_of_pos_left hCE (by positivity : (0 : ℝ) < Real.exp 1 / (2 * Real.pi))
    calc Real.exp 1 * (boltzmannSup β).toReal * totalScatteringShift P / (2 * Real.pi)
      _ = (Real.exp 1 / (2 * Real.pi)) * ((boltzmannSup β).toReal * totalScatteringShift P) := by
          ring
      _ < (Real.exp 1 / (2 * Real.pi)) * (Real.pi * (Real.sqrt (1 + 4 * Real.exp (-1)) - 1)) :=
          hmul
      _ = (Real.exp 1 / 2) * (Real.sqrt (1 + 4 * Real.exp (-1)) - 1) := by
          field_simp [Real.pi_pos.ne']
  have hR : ∀ q ∉ (∅ : Set (ℝ × ℝ)), ∀ u₀ : ℝ,
      |(EReal.exp (-β (q.1 + u₀, q.2))).toReal - (EReal.exp (-β q)).toReal| ≤ |u₀| :=
    fun q _ u₀ ↦ by
      have := hlip (q.1 + u₀) q.1 q.2
      simpa [add_sub_cancel_left] using this
  have hloc := theoTBA2_local P hmβ hφ_int hF_lt hsup_lt hA_lt measure_empty
    (by simpa using continuous_abs.tendsto (0 : ℝ)) hR
  have hF_val : (boltzmannLIntegral β).toReal = Real.pi ^ 2 := by
    rw [hF_eq, ENNReal.toReal_ofReal (by positivity)]
  have hupper := hloc.2.2.2.2.2.2.1
  have hnp := hloc.2.2.2.2.2.2.2
  rw [hF_val, neg_div] at hupper
  have hf_lt : ∫ p : ℝ × ℝ, (2 * Real.pi)⁻¹ * mbFreeEnergy (localTBAPseudoEnergy P β p) <
      -((boltzmannLIntegral β).toReal / (2 * Real.pi)) *
        (tbaCoupling P β / (1 - tbaCoupling P β)) := by
    rw [hF_val, hA, show (1 / 4 : ℝ) / (1 - 1 / 4) = 1 / 3 by norm_num]
    have hpos : 0 < Real.pi ^ 2 / (2 * Real.pi) := by positivity
    linarith
  refine ⟨P, β, hφ_pos, hφ_int, hmβ, huc, hlip, hF_eq, hsup, hA, hD_ce, hloc.2.1, hf_lt, ?_⟩
  rw [abs_of_nonpos hnp]
  linarith

/-! ### 2. Counterexample to Unqualified Global TBA Uniqueness -/

private lemma measurable_if_Ico_of_monotoneOn {g : ℝ → ℝ} (hg : MonotoneOn g (Ico 0 1)) :
    Measurable fun x : ℝ ↦ if x ∈ Ico (0 : ℝ) 1 then g x else 0 := by
  refine measurable_of_Iic fun c ↦ ?_
  let A : Set ℝ := {x : ℝ | x ∈ Ico (0 : ℝ) 1 ∧ g x ≤ c}
  have hsplit : (fun x : ℝ ↦ if x ∈ Ico (0 : ℝ) 1 then g x else 0) ⁻¹' Iic c =
      A ∪ if (0 : ℝ) ≤ c then (Ico (0 : ℝ) 1)ᶜ else ∅ := by
    ext x
    simp only [mem_preimage, mem_Iic, mem_union, A, mem_ofPred_eq]
    split_ifs with hx hc <;> simp only [mem_compl_iff, mem_empty_iff_false] <;> tauto
  have hA_meas : MeasurableSet A := by
    by_cases hAne : A.Nonempty
    · let m : ℝ := sSup A
      have hm_bdd : BddAbove A := ⟨1, fun _ hx ↦ hx.1.2.le⟩
      have hsub : ∀ x ∈ Ico (0 : ℝ) 1, x < m → x ∈ A := fun x hx hxm ↦ by
        obtain ⟨a, haA, hxa⟩ := (lt_csSup_iff hm_bdd hAne).mp hxm
        exact ⟨hx, (hg hx haA.1 hxa.le).trans haA.2⟩
      by_cases hmA : m ∈ A
      · have hEq : A = Ico 0 1 ∩ Iic m := by
          ext x; refine ⟨fun hx ↦ ⟨hx.1, le_csSup hm_bdd hx⟩, fun ⟨hxI, hxm⟩ ↦ ?_⟩
          rcases lt_or_eq_of_le hxm with hlt | rfl
          · exact hsub x hxI hlt
          · exact hmA
        rw [hEq]; exact measurableSet_Ico.inter measurableSet_Iic
      · have hEq : A = Ico 0 1 ∩ Iio m := by
          ext x; refine ⟨fun hx ↦ ⟨hx.1, lt_of_le_of_ne (le_csSup hm_bdd hx)
            fun heq ↦ hmA (heq ▸ hx)⟩, fun ⟨hxI, hxm⟩ ↦ hsub x hxI hxm⟩
        rw [hEq]; exact measurableSet_Ico.inter measurableSet_Iio
    · rw [not_nonempty_iff_eq_empty.mp hAne]; exact MeasurableSet.empty
  rw [hsplit]
  by_cases hc : (0 : ℝ) ≤ c <;> simp [hc, hA_meas.union measurableSet_Ico.compl, hA_meas]

private lemma measurable_if_Ico_of_antitoneOn {g : ℝ → ℝ} (hg : AntitoneOn g (Ico 0 1)) :
    Measurable fun x : ℝ ↦ if x ∈ Ico (0 : ℝ) 1 then g x else 0 := by
  have heq : (fun x : ℝ ↦ if x ∈ Ico (0 : ℝ) 1 then g x else 0) =
      fun x : ℝ ↦ -(if x ∈ Ico (0 : ℝ) 1 then (-g) x else 0) := funext fun x ↦ by
    split_ifs <;> simp
  rw [heq]
  exact (measurable_if_Ico_of_monotoneOn (g := -g) hg.neg).neg

private lemma exp_one_le_256_div_81 : Real.exp 1 ≤ 256 / 81 := by
  have h1 : (3 / 4 : ℝ) ≤ Real.exp (-1 / 4) := by linarith [Real.add_one_le_exp (-1 / 4 : ℝ)]
  have h4 : (81 / 256 : ℝ) ≤ Real.exp (-1) := by
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 4) h1 4
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow; exact hpow
  have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 81 / 256) h4
  rw [Real.exp_neg, inv_inv] at hinv
  linarith

private lemma abs_max_sub_max_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · simp [ha, hb]
  · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb,
      abs_of_nonpos (by linarith)]; linarith
  · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha,
      abs_of_nonneg (by linarith)]; linarith
  · rw [max_eq_left ha, max_eq_left hb]

private lemma integral_tent_eq_one : (∫ r : ℝ, max (1 - |r|) 0) = 1 := by
  let t : ℝ → ℝ := fun r ↦ max (1 - |r|) 0
  have hsupp : (∫ r : ℝ, t r) = ∫ r in (-1 : ℝ)..1, t r := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← integral_Icc_eq_integral_Ioc]
    refine (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr ↦ ?_).symm
    rw [mem_Icc, not_and_or, not_le, not_le] at hr
    dsimp only [t]; rw [max_eq_right_iff, sub_nonpos]
    rcases hr with hlt | hgt
    · rw [abs_of_neg (hlt.trans (by norm_num))]; linarith
    · exact hgt.le.trans (le_abs_self r)
  have hcont : Continuous t := (continuous_const.sub continuous_abs).max continuous_const
  have hsplit : (∫ r in (-1 : ℝ)..1, t r) = (∫ r in (-1 : ℝ)..0, t r) + ∫ r in (0 : ℝ)..1, t r :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-1) 0) (hcont.intervalIntegrable 0 1)).symm
  have hL : (∫ r in (-1 : ℝ)..0, t r) = 1 / 2 := by
    rw [intervalIntegral.integral_congr (g := fun r ↦ 1 + r) fun r hr ↦ by
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0), mem_Icc] at hr
      dsimp only [t]; rw [abs_of_nonpos hr.2, sub_neg_eq_add]
      exact max_eq_left (by linarith [hr.1])]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r : ℝ ↦ r + r ^ 2 / 2)
      (f' := fun r : ℝ ↦ 1 + r) (fun r _ ↦
        ((hasDerivAt_id' r).fun_add ((hasDerivAt_pow 2 r).div_const 2)).congr_deriv (by norm_num))
      ((continuous_const.add continuous_id).intervalIntegrable (-1) 0)
    linarith [hftc]
  have hR : (∫ r in (0 : ℝ)..1, t r) = 1 / 2 := by
    rw [intervalIntegral.integral_congr (g := fun r ↦ 1 - r) fun r hr ↦ by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1), mem_Icc] at hr
      dsimp only [t]; rw [abs_of_nonneg hr.1]; exact max_eq_left (by linarith [hr.2])]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r : ℝ ↦ r - r ^ 2 / 2)
      (f' := fun r : ℝ ↦ 1 - r) (fun r _ ↦
        ((hasDerivAt_id' r).fun_sub ((hasDerivAt_pow 2 r).div_const 2)).congr_deriv (by norm_num))
      ((continuous_const.sub continuous_id).intervalIntegrable 0 1)
    linarith [hftc]
  rw [hsupp, hsplit, hL, hR]; norm_num

/-- Counterexample refuting unqualified global uniqueness in `Theorem \ref{theoTBA2}` (line 1320)
and `Theorem \ref{thsummaryTBA}` (line 459) of `arXiv:2312.14855v1`: for an explicit smooth
compactly supported $\varphi > 0$ near $0$ and Lipschitz weight with $A < 1/10$ satisfying all
hypotheses of `Theorem \ref{theoTBA2}`, there exist two distinct measurable integrable solutions
$\varepsilon_1, \varepsilon_2$ to `\eqref{pseudoenergydeflocal}` everywhere on $\mathbb{R}^2$
with distinct free energies (violating $e^{-\varepsilon_2} \varphi_{\mathrm{tot}} < 2\pi$). -/
theorem theoTBA2_nonuniqueness_counterexample :
    ∃ (P : BethePotential) (β ε₁ ε₂ : ℝ × ℝ → EReal),
      Integrable (scatteringShift P) ∧ (0 < scatteringShift P 0) ∧
      Measurable (fun q : ℝ × ℝ ↦ EReal.exp (-β q)) ∧
      UniformContinuous (fun q : ℝ × ℝ ↦ (EReal.exp (-β q)).toReal) ∧
      (∀ x₁ x₂ θ : ℝ,
        |(EReal.exp (-β (x₁, θ))).toReal - (EReal.exp (-β (x₂, θ))).toReal| ≤ |x₁ - x₂|) ∧
      boltzmannLIntegral β < ⊤ ∧ boltzmannSup β < ⊤ ∧
      tbaCoupling P β < 1 / 10 ∧
      tbaCoupling P β < (Real.exp 1 / 2) * (Real.sqrt (1 + 4 * Real.exp (-1)) - 1) ∧
      Measurable (fun p : ℝ × ℝ ↦ (EReal.exp (-ε₁ p)).toReal) ∧
      Measurable (fun p : ℝ × ℝ ↦ (EReal.exp (-ε₂ p)).toReal) ∧
      Integrable (fun p : ℝ × ℝ ↦ (2 * Real.pi)⁻¹ * mbFreeEnergy (ε₁ p)) ∧
      Integrable (fun p : ℝ × ℝ ↦ (2 * Real.pi)⁻¹ * mbFreeEnergy (ε₂ p)) ∧
      (∀ x θ : ℝ,
        Integrable (fun θ' : ℝ ↦
          (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) * mbFreeEnergy (ε₁ (x, θ'))) ∧
        ε₁ (x, θ) = β (x, θ) + ((∫ θ' : ℝ,
          (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) * mbFreeEnergy (ε₁ (x, θ')) : ℝ) : EReal)) ∧
      (∀ x θ : ℝ,
        Integrable (fun θ' : ℝ ↦
          (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) * mbFreeEnergy (ε₂ (x, θ'))) ∧
        ε₂ (x, θ) = β (x, θ) + ((∫ θ' : ℝ,
          (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) * mbFreeEnergy (ε₂ (x, θ')) : ℝ) : EReal)) ∧
      (∀ p : ℝ × ℝ, (EReal.exp (-ε₁ p)).toReal * totalScatteringShift P < 2 * Real.pi) ∧
      2 * Real.pi < (EReal.exp (-ε₂ (0, 0))).toReal * totalScatteringShift P ∧
      (∫ p : ℝ × ℝ, (2 * Real.pi)⁻¹ * mbFreeEnergy (ε₂ p)) <
        ∫ p : ℝ × ℝ, (2 * Real.pi)⁻¹ * mbFreeEnergy (ε₁ p) := by
  let c : ℝ := Real.pi / 100
  have hc_pos : 0 < c := by dsimp [c]; positivity
  let φ : ℝ → ℝ := fun θ ↦ c * Real.smoothTransition (3 - θ) * Real.smoothTransition (3 + θ)
  have hφ_cd : ContDiff ℝ 1 φ :=
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub contDiff_id))).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id))
  have hφ_nn : ∀ θ, 0 ≤ φ θ := fun θ ↦
    mul_nonneg (mul_nonneg hc_pos.le (Real.smoothTransition.nonneg _))
      (Real.smoothTransition.nonneg _)
  have hφ_even : ∀ θ, φ (-θ) = φ θ := fun θ ↦ by
    dsimp only [φ]
    rw [show (3 : ℝ) - -θ = 3 + θ by ring, show (3 : ℝ) + -θ = 3 - θ by ring]
    ring
  have hφ_on_two : ∀ {θ : ℝ}, |θ| ≤ 2 → φ θ = c := fun hθ ↦ by
    have ha := abs_le.mp hθ
    dsimp only [φ]
    rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), mul_one, mul_one]
  have hφ_le_c : ∀ θ, φ θ ≤ c := fun θ ↦ by
    dsimp only [φ]
    have h1 := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one (3 - θ)) hc_pos.le
    rw [mul_one] at h1
    have h2 := mul_le_mul h1 (Real.smoothTransition.le_one (3 + θ))
      (Real.smoothTransition.nonneg _) hc_pos.le
    linarith
  have hφ_zero : ∀ {θ : ℝ}, 3 ≤ |θ| → φ θ = 0 := fun {θ} hθ ↦ by
    dsimp only [φ]
    rcases le_total 0 θ with h0 | h0
    · rw [abs_of_nonneg h0] at hθ
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, zero_mul]
    · rw [abs_of_nonpos h0] at hθ
      rw [Real.smoothTransition.zero_of_nonpos (x := 3 + θ) (by linarith), mul_zero]
  let P := BethePotential.ofScatteringShift φ hφ_cd hφ_nn hφ_even 1 zero_lt_one
  have hPφ : scatteringShift P = φ :=
    BethePotential.scatteringShift_ofScatteringShift φ hφ_cd hφ_nn hφ_even 1 zero_lt_one
  have hφ_int : Integrable φ :=
    ((hφ_cd.continuous.continuousOn.integrableOn_Icc (a := -3)
      (b := 3)).integrable_of_forall_notMem_eq_zero) fun θ hθ ↦ hφ_zero (by
        rw [mem_Icc, not_and_or, not_le, not_le] at hθ
        rcases hθ with hlt | hgt
        · rw [abs_of_neg (hlt.trans (by norm_num))]; linarith
        · exact hgt.le.trans (le_abs_self θ))
  have hPφ_int : Integrable (scatteringShift P) := hPφ ▸ hφ_int
  have htot_lo : 4 * c ≤ totalScatteringShift P := by
    rw [totalScatteringShift_apply, hPφ]
    have hconst : (∫ _ in (-2 : ℝ)..2, c) = 4 * c := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hconst, intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
    have hle_set : (∫ θ in Ioc (-2 : ℝ) 2, c) ≤ ∫ θ in Ioc (-2 : ℝ) 2, φ θ :=
      setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        hφ_int.integrableOn measurableSet_Ioc
        fun θ hθ ↦ (hφ_on_two (abs_le.mpr ⟨hθ.1.le, hθ.2⟩)).ge
    exact hle_set.trans (MeasureTheory.setIntegral_le_integral hφ_int (Eventually.of_forall hφ_nn))
  have htot_hi : totalScatteringShift P ≤ 6 * c := by
    rw [totalScatteringShift_apply, hPφ]
    have hsupp : (∫ θ : ℝ, φ θ) = ∫ θ in Ioc (-3 : ℝ) 3, φ θ := by
      rw [← integral_Icc_eq_integral_Ioc]
      refine (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun θ hθ ↦ ?_).symm
      rw [mem_Icc, not_and_or, not_le, not_le] at hθ
      refine hφ_zero ?_
      rcases hθ with hlt | hgt
      · rw [abs_of_neg (hlt.trans (by norm_num))]; linarith
      · exact hgt.le.trans (le_abs_self θ)
    have hconst : (∫ _ in Ioc (-3 : ℝ) 3, c) = 6 * c := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (-3 : ℝ) ≤ 3),
        intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hsupp, ← hconst]
    exact setIntegral_mono_on hφ_int.integrableOn
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun θ _ ↦ hφ_le_c θ
  let tFun (r : ℝ) : ℝ := max (1 - |r|) 0
  let wFun (q : ℝ × ℝ) : ℝ := tFun q.1 * tFun q.2
  let β : ℝ × ℝ → EReal := fun q ↦ if wFun q = 0 then ⊤ else ((-Real.log (wFun q) : ℝ) : EReal)
  have ht_nn : ∀ r, 0 ≤ tFun r := fun r ↦ le_max_right _ _
  have ht_le1 : ∀ r, tFun r ≤ 1 := fun r ↦ max_le (by linarith [abs_nonneg r]) zero_le_one
  have hw_nn : ∀ q, 0 ≤ wFun q := fun q ↦ mul_nonneg (ht_nn q.1) (ht_nn q.2)
  have hw_le1 : ∀ q, wFun q ≤ 1 := fun q ↦
    by nlinarith [ht_nn q.1, ht_nn q.2, ht_le1 q.1, ht_le1 q.2]
  have hexp_β : ∀ q, EReal.exp (-β q) = ENNReal.ofReal (wFun q) := fun q ↦ by
    dsimp only [β]
    by_cases hw : wFun q = 0
    · simp [hw]
    · have hw_pos : 0 < wFun q := lt_of_le_of_ne (hw_nn q) (Ne.symm hw)
      rw [ite_eq_right hw, ← EReal.coe_neg, neg_neg, EReal.exp_coe, Real.exp_log hw_pos]
  have htoR_β : (fun q : ℝ × ℝ ↦ (EReal.exp (-β q)).toReal) = wFun := funext fun q ↦ by
    rw [hexp_β q, ENNReal.toReal_ofReal (hw_nn q)]
  have hw_cont : Continuous wFun :=
    ((continuous_const.sub continuous_fst.abs).max continuous_const).mul
      ((continuous_const.sub continuous_snd.abs).max continuous_const)
  have hm_w : Measurable fun q : ℝ × ℝ ↦ ENNReal.ofReal (wFun q) :=
    ENNReal.measurable_ofReal.comp hw_cont.measurable
  have hmβ : Measurable fun q : ℝ × ℝ ↦ EReal.exp (-β q) := (funext hexp_β).symm ▸ hm_w
  have hlip : ∀ x₁ x₂ θ : ℝ,
      |(EReal.exp (-β (x₁, θ))).toReal - (EReal.exp (-β (x₂, θ))).toReal| ≤ |x₁ - x₂| :=
    fun x₁ x₂ θ ↦ by
      rw [congrFun htoR_β (x₁, θ), congrFun htoR_β (x₂, θ)]
      dsimp only [wFun]
      rw [← sub_mul, abs_mul, abs_of_nonneg (ht_nn θ)]
      have h1 : |tFun x₁ - tFun x₂| ≤ |x₁ - x₂| := by
        dsimp only [tFun]
        refine (abs_max_sub_max_le _ _).trans ?_
        rw [show (1 - |x₁|) - (1 - |x₂|) = -(|x₁| - |x₂|) by ring, abs_neg]
        exact abs_abs_sub_abs_le_abs_sub x₁ x₂
      exact (mul_le_mul h1 (ht_le1 θ) (ht_nn θ) (abs_nonneg _)).trans_eq (mul_one _)
  have huc : UniformContinuous fun q : ℝ × ℝ ↦ (EReal.exp (-β q)).toReal := by
    rw [htoR_β]; refine Metric.uniformContinuous_iff.mpr fun ε₀ hε₀ ↦ ⟨ε₀ / 2, half_pos hε₀, ?_⟩
    intro p q hpq
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hpq
    rw [Real.dist_eq]
    have h1 := hlip p.1 q.1 p.2
    have h2 := hlip p.2 q.2 q.1
    rw [congrFun htoR_β (p.1, p.2), congrFun htoR_β (q.1, p.2)] at h1
    rw [congrFun htoR_β (p.2, q.1), congrFun htoR_β (q.2, q.1)] at h2
    have hswap1 : wFun (q.1, p.2) = wFun (p.2, q.1) := mul_comm _ _
    have hswap2 : wFun q = wFun (q.2, q.1) := mul_comm _ _
    rw [show wFun (p.1, p.2) = wFun p from rfl] at h1
    rw [← hswap1, ← hswap2] at h2
    have htri := abs_sub_le (wFun p) (wFun (q.1, p.2)) (wFun q)
    linarith [hpq.1, hpq.2]
  have ht_int : Integrable tFun :=
    ((Continuous.continuousOn ((continuous_const.sub continuous_abs).max
      continuous_const)).integrableOn_Icc (a := -1)
        (b := 1)).integrable_of_forall_notMem_eq_zero fun r hr ↦ by
        rw [mem_Icc, not_and_or, not_le, not_le] at hr
        dsimp only [tFun]; rw [max_eq_right_iff, sub_nonpos]
        rcases hr with hlt | hgt
        · rw [abs_of_neg (hlt.trans (by norm_num))]; linarith
        · exact hgt.le.trans (le_abs_self r)
  have hF_eq : boltzmannLIntegral β = 1 := by
    rw [boltzmannLIntegral_apply, funext hexp_β, Measure.volume_eq_prod (α := ℝ) (β := ℝ)]
    have hm_t : Measurable fun r : ℝ ↦ ENNReal.ofReal (tFun r) :=
      ENNReal.measurable_ofReal.comp ((continuous_const.sub continuous_abs).max
        continuous_const).measurable
    have hlin_t : (∫⁻ r : ℝ, ENNReal.ofReal (tFun r)) = 1 := by
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal ht_int (Eventually.of_forall ht_nn),
        integral_tent_eq_one, ENNReal.ofReal_one]
    rw [lintegral_prod _ hm_w.aemeasurable]
    have hin : ∀ x : ℝ, (∫⁻ y : ℝ, ENNReal.ofReal (wFun (x, y))) = ENNReal.ofReal (tFun x) :=
      fun x ↦ by
        simp_rw [show ∀ y : ℝ, ENNReal.ofReal (wFun (x, y)) =
          ENNReal.ofReal (tFun x) * ENNReal.ofReal (tFun y) from fun y ↦
          ENNReal.ofReal_mul (ht_nn x)]
        rw [lintegral_const_mul _ hm_t, hlin_t, mul_one]
    simp_rw [hin]; exact hlin_t
  have hsup_eq : boltzmannSup β = 1 := by
    rw [boltzmannSup_apply]
    exact le_antisymm
      (iSup_le fun q ↦ by
        rw [hexp_β q, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hw_le1 q))
      (by
        have h00 := le_iSup (fun q : ℝ × ℝ ↦ EReal.exp (-β q)) (0, 0)
        simpa [hexp_β (0, 0), wFun, tFun] using h00)
  have hA_lt_tenth : tbaCoupling P β < 1 / 10 := by
    rw [tbaCoupling_def, hsup_eq, ENNReal.toReal_one, mul_one]
    have h1 := mul_le_mul exp_one_le_256_div_81 htot_hi (totalScatteringShift_nonneg P)
      (by norm_num)
    have hdiv : Real.exp 1 * totalScatteringShift P / (2 * Real.pi) ≤
        ((256 / 81) * (6 * c)) / (2 * Real.pi) :=
      div_le_div_of_nonneg_right h1 (by positivity)
    have hval : ((256 / 81) * (6 * c)) / (2 * Real.pi) = 768 / 8100 := by
      dsimp [c]; field_simp [Real.pi_pos.ne']; ring
    linarith
  have hD_lt : tbaCoupling P β < (Real.exp 1 / 2) * (Real.sqrt (1 + 4 * Real.exp (-1)) - 1) := by
    have he_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he_neg_ge : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
      exact (inv_le_inv₀ (by positivity) (Real.exp_pos 1)).mpr
        (exp_one_le_256_div_81.trans (by norm_num))
    have hsq : (7 / 5 : ℝ) ≤ Real.sqrt (1 + 4 * Real.exp (-1)) :=
      Real.le_sqrt_of_sq_le (by linarith)
    have hgd : (2 / 5 : ℝ) ≤ (Real.exp 1 / 2) * (Real.sqrt (1 + 4 * Real.exp (-1)) - 1) := by
      nlinarith
    linarith
  let gL (y : ℝ) : ℝ := y * Real.exp (-y)
  have hgL_cont : Continuous gL := continuous_id.mul (Real.continuous_exp.comp continuous_neg)
  have hgL_mono : StrictMonoOn gL (Iic 1) :=
    strictMonoOn_of_deriv_pos (convex_Iic 1) hgL_cont.continuousOn fun y hy ↦ by
      rw [interior_Iic, mem_Iio] at hy
      have hd : HasDerivAt gL ((1 - y) * Real.exp (-y)) y :=
        ((hasDerivAt_id y).mul (hasDerivAt_neg y).exp).congr_deriv (by simp [id_eq]; ring)
      rw [hd.deriv]; exact mul_pos (sub_pos.mpr hy) (Real.exp_pos (-y))
  have hgL_anti : StrictAntiOn gL (Ici 1) :=
    strictAntiOn_of_deriv_neg (convex_Ici 1) hgL_cont.continuousOn fun y hy ↦ by
      rw [interior_Ici, mem_Ioi] at hy
      have hd : HasDerivAt gL ((1 - y) * Real.exp (-y)) y :=
        ((hasDerivAt_id y).mul (hasDerivAt_neg y).exp).congr_deriv (by simp [id_eq]; ring)
      rw [hd.deriv]; exact mul_neg_of_neg_of_pos (sub_neg.mpr hy) (Real.exp_pos (-y))
  let Bnd (α : ℝ) : ℝ := 2 * Real.log (5 / α)
  have hBnd_gt : ∀ {α : ℝ}, 0 < α → α ≤ 1 / 200 → 1 < Bnd α ∧ gL (Bnd α) < α := by
    intro α hα0 hα1
    have h5α : 1000 ≤ 5 / α := by
      rw [le_div_iff₀ hα0]; linarith
    have hexp2 : Real.exp 2 < 1000 := by
      have h1 : Real.exp 1 ≤ 4 := exp_one_le_256_div_81.trans (by norm_num)
      have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos (1 : ℝ)]
    have hlog2 : 2 < Real.log (5 / α) :=
      (Real.lt_log_iff_exp_lt (by linarith)).mpr (hexp2.trans_le h5α)
    have hB1 : 1 < Bnd α := by dsimp [Bnd]; linarith
    have hlog_le : Real.log (5 / α) ≤ 5 / α - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hg_eq : gL (Bnd α) = (2 * Real.log (5 / α)) / (5 / α) ^ 2 := by
      dsimp only [gL, Bnd]
      rw [Real.exp_neg, show (2 : ℝ) * Real.log (5 / α) = ((2 : ℕ) : ℝ) * Real.log (5 / α) by
        norm_num, Real.exp_nat_mul, Real.exp_log (by linarith)]
      ring
    have hnum : 2 * Real.log (5 / α) < 2 * (5 / α) := by linarith
    have hg_lt : gL (Bnd α) < 2 * α / 5 := by
      rw [hg_eq]
      calc (2 * Real.log (5 / α)) / (5 / α) ^ 2
        _ < (2 * (5 / α)) / (5 / α) ^ 2 :=
            div_lt_div_of_pos_right hnum (by positivity)
        _ = 2 * α / 5 := by field_simp [hα0.ne']
    exact ⟨hB1, hg_lt.trans (by linarith)⟩
  let K₁_val (α : ℝ) : ℝ := sInf {y : ℝ | 0 ≤ y ∧ y ≤ 1 ∧ α ≤ gL y}
  let K₂_val (α : ℝ) : ℝ := sSup {y : ℝ | 1 ≤ y ∧ α ≤ gL y}
  have he_inv_gt : (1 / 200 : ℝ) < gL 1 := by
    dsimp only [gL]; rw [one_mul, Real.exp_neg]
    exact (by norm_num : (1 / 200 : ℝ) < (256 / 81)⁻¹).trans_le
      ((inv_le_inv₀ (by norm_num) (Real.exp_pos 1)).mpr exp_one_le_256_div_81)
  have hK₁_prop : ∀ {α : ℝ}, 0 < α → α ≤ 1 / 200 →
      K₁_val α ∈ Ioo (0 : ℝ) 1 ∧ gL (K₁_val α) = α := by
    intro α hα0 hα1
    have hαe : α < gL 1 := hα1.trans_lt he_inv_gt
    have hivt := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hgL_cont.continuousOn
      (by simp only [gL, zero_mul, mem_Icc]; exact ⟨hα0.le, hαe.le⟩)
    obtain ⟨y₁, hy₁Icc, hy₁_eq⟩ := hivt
    have hy₁_gt0 : 0 < y₁ := lt_of_le_of_ne hy₁Icc.1 fun h0 ↦ by
      rw [← h0] at hy₁_eq; simp [gL] at hy₁_eq; linarith
    have hy₁_lt1 : y₁ < 1 := lt_of_le_of_ne hy₁Icc.2 fun h1 ↦ by
      rw [h1] at hy₁_eq; linarith
    have hmem : y₁ ∈ {y : ℝ | 0 ≤ y ∧ y ≤ 1 ∧ α ≤ gL y} :=
      ⟨hy₁Icc.1, hy₁Icc.2, hy₁_eq.ge⟩
    have hle : ∀ y ∈ {y : ℝ | 0 ≤ y ∧ y ≤ 1 ∧ α ≤ gL y}, y₁ ≤ y := fun y hy ↦ by
      by_contra hlt; push Not at hlt
      exact absurd (hgL_mono hy.2.1 hy₁Icc.2 hlt) (not_lt.mpr (hy₁_eq ▸ hy.2.2))
    have hsInf : K₁_val α = y₁ := le_antisymm (csInf_le ⟨0, fun _ h ↦ h.1⟩ hmem)
      (le_csInf ⟨y₁, hmem⟩ hle)
    rw [hsInf]; exact ⟨⟨hy₁_gt0, hy₁_lt1⟩, hy₁_eq⟩
  have hK₂_prop : ∀ {α : ℝ}, 0 < α → α ≤ 1 / 200 →
      K₂_val α ∈ Ioo 1 (Bnd α) ∧ gL (K₂_val α) = α := by
    intro α hα0 hα1
    obtain ⟨hB1, hgB_lt⟩ := hBnd_gt hα0 hα1
    have hαe : α < gL 1 := hα1.trans_lt he_inv_gt
    have hivt := intermediate_value_Icc' hB1.le hgL_cont.continuousOn
      (by simp only [mem_Icc]; exact ⟨hgB_lt.le, hαe.le⟩)
    obtain ⟨y₂, hy₂Icc, hy₂_eq⟩ := hivt
    have hy₂_gt1 : 1 < y₂ := lt_of_le_of_ne hy₂Icc.1 fun h1 ↦ by
      rw [← h1] at hy₂_eq; linarith
    have hy₂_ltB : y₂ < Bnd α := lt_of_le_of_ne hy₂Icc.2 fun hB ↦ by
      rw [hB] at hy₂_eq; linarith
    have hmem : y₂ ∈ {y : ℝ | 1 ≤ y ∧ α ≤ gL y} := ⟨hy₂Icc.1, hy₂_eq.ge⟩
    have hle : ∀ y ∈ {y : ℝ | 1 ≤ y ∧ α ≤ gL y}, y ≤ y₂ := fun y hy ↦ by
      by_contra hlt; push Not at hlt
      exact absurd (hgL_anti hy₂Icc.1 hy.1 hlt) (not_lt.mpr (hy₂_eq ▸ hy.2))
    have hbdd : BddAbove {y : ℝ | 1 ≤ y ∧ α ≤ gL y} := ⟨y₂, hle⟩
    have hsSup : K₂_val α = y₂ := le_antisymm (csSup_le ⟨y₂, hmem⟩ hle) (le_csSup hbdd hmem)
    rw [hsSup]; exact ⟨⟨hy₂_gt1, hy₂_ltB⟩, hy₂_eq⟩
  have hK₁_mono : MonotoneOn K₁_val (Ioc 0 (1 / 200)) := by
    intro α₁ hα₁ α₂ hα₂ hle
    refine csInf_le_csInf ⟨0, fun _ h ↦ h.1⟩ ?_ fun y hy ↦ ⟨hy.1, hy.2.1, hle.trans hy.2.2⟩
    exact ⟨1, zero_le_one, le_rfl, hα₂.2.trans he_inv_gt.le⟩
  have hK₂_anti : AntitoneOn K₂_val (Ioc 0 (1 / 200)) := by
    intro α₁ hα₁ α₂ hα₂ hle
    have hne : {y : ℝ | 1 ≤ y ∧ α₂ ≤ gL y}.Nonempty :=
      ⟨1, le_rfl, hα₂.2.trans he_inv_gt.le⟩
    obtain ⟨_, hK₁_eq⟩ := hK₂_prop hα₁.1 hα₁.2
    have hbdd₁ : BddAbove {y : ℝ | 1 ≤ y ∧ α₁ ≤ gL y} := ⟨K₂_val α₁, fun y hy ↦ by
      by_contra hlt; push Not at hlt
      have hgt : 1 ≤ K₂_val α₁ := (hK₂_prop hα₁.1 hα₁.2).1.1.le
      exact absurd (hgL_anti hgt hy.1 hlt) (not_lt.mpr (hK₁_eq.symm ▸ hy.2))⟩
    exact csSup_le_csSup hbdd₁ hne fun y hy ↦ ⟨hy.1, hle.trans hy.2⟩
  let K₁ (x : ℝ) : ℝ := if |x| ∈ Ico (0 : ℝ) 1 then K₁_val ((1 - |x|) / 200) else 0
  let K₂ (x : ℝ) : ℝ := if |x| ∈ Ico (0 : ℝ) 1 then K₂_val ((1 - |x|) / 200) else 0
  have hK₁_meas : Measurable K₁ := by
    have hanti : AntitoneOn (fun r : ℝ ↦ K₁_val ((1 - r) / 200)) (Ico 0 1) :=
      fun r₁ hr₁ r₂ hr₂ hle ↦ hK₁_mono
        ⟨by linarith [hr₂.2], by linarith [hr₂.1]⟩
        ⟨by linarith [hr₁.2], by linarith [hr₁.1]⟩
        (by linarith)
    exact (measurable_if_Ico_of_antitoneOn hanti).comp continuous_abs.measurable
  have hK₂_meas : Measurable K₂ := by
    have hmono : MonotoneOn (fun r : ℝ ↦ K₂_val ((1 - r) / 200)) (Ico 0 1) :=
      fun r₁ hr₁ r₂ hr₂ hle ↦ hK₂_anti
        ⟨by linarith [hr₂.2], by linarith [hr₂.1]⟩
        ⟨by linarith [hr₁.2], by linarith [hr₁.1]⟩
        (by linarith)
    exact (measurable_if_Ico_of_monotoneOn hmono).comp continuous_abs.measurable
  let ε₁ : ℝ × ℝ → EReal := fun p ↦ β p + (-K₁ p.1 : EReal)
  let ε₂ : ℝ × ℝ → EReal := fun p ↦ β p + (-K₂ p.1 : EReal)
  have hexp_ε : ∀ (K : ℝ → ℝ) (p : ℝ × ℝ),
      (EReal.exp (-(β p + (-K p.1 : EReal)))).toReal = wFun p * Real.exp (K p.1) := fun K p ↦ by
    by_cases hw : wFun p = 0
    · have hβ_top : β p = ⊤ := ite_eq_left hw
      simp [hβ_top, hw]
    · have hw_pos : 0 < wFun p := lt_of_le_of_ne (hw_nn p) (Ne.symm hw)
      have hβ_coe : β p = ((-Real.log (wFun p) : ℝ) : EReal) := ite_eq_right hw
      rw [hβ_coe, ← EReal.coe_neg (K p.1), ← EReal.coe_add, ← EReal.coe_neg, EReal.exp_coe,
        ENNReal.toReal_ofReal (Real.exp_pos _).le, neg_add, neg_neg, neg_neg, Real.exp_add,
        Real.exp_log hw_pos]
  have hm_exp₁ : Measurable fun p : ℝ × ℝ ↦ (EReal.exp (-ε₁ p)).toReal := by
    rw [funext (hexp_ε K₁)]
    exact hw_cont.measurable.mul
      (Real.continuous_exp.measurable.comp (hK₁_meas.comp measurable_fst))
  have hm_exp₂ : Measurable fun p : ℝ × ℝ ↦ (EReal.exp (-ε₂ p)).toReal := by
    rw [funext (hexp_ε K₂)]
    exact hw_cont.measurable.mul
      (Real.continuous_exp.measurable.comp (hK₂_meas.comp measurable_fst))
  have hsol_of_K : ∀ (K : ℝ → ℝ) (hK_eq : ∀ {x : ℝ}, |x| < 1 →
        (1 - |x|) / 200 = K x * Real.exp (-K x)) (x θ : ℝ),
      Integrable (fun θ' : ℝ ↦ (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) *
        mbFreeEnergy (β (x, θ') + (-K x : EReal))) ∧
      β (x, θ) + (-K x : EReal) = β (x, θ) + ((∫ θ' : ℝ,
        (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) *
          mbFreeEnergy (β (x, θ') + (-K x : EReal)) : ℝ) : EReal) := by
    intro K hK_eq x θ
    have hfn : (fun θ' : ℝ ↦ (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) *
        mbFreeEnergy (β (x, θ') + (-K x : EReal))) =
        fun θ' : ℝ ↦ -(2 * Real.pi)⁻¹ * (tFun x * Real.exp (K x)) *
          (φ (θ' - θ) * tFun θ') := funext fun θ' ↦ by
      rw [mbFreeEnergy_def, hexp_ε K (x, θ'), hPφ]; dsimp only [wFun]; ring
    have hint_sl : Integrable (fun θ' : ℝ ↦ -(2 * Real.pi)⁻¹ * (tFun x * Real.exp (K x)) *
        (φ (θ' - θ) * tFun θ')) :=
      (ht_int.bdd_mul ((hφ_cd.continuous.comp (continuous_id.sub
        continuous_const)).measurable.aestronglyMeasurable)
        (Eventually.of_forall fun θ' ↦ by
          dsimp only [Function.comp_def]
          rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nn _)]; exact hφ_le_c _)).const_mul _
    rw [hfn]
    refine ⟨hint_sl, ?_⟩
    by_cases hx1 : |x| < 1
    · by_cases hθ1 : |θ| < 1
      · have hI_val : (∫ θ' : ℝ, -(2 * Real.pi)⁻¹ * (tFun x * Real.exp (K x)) *
            (φ (θ' - θ) * tFun θ')) = -K x := by
          rw [integral_const_mul]
          have hφ_t : (∫ θ' : ℝ, φ (θ' - θ) * tFun θ') = c := by
            have heq : (fun θ' : ℝ ↦ φ (θ' - θ) * tFun θ') = fun θ' ↦ c * tFun θ' := by
              funext θ'
              by_cases hθ' : |θ'| < 1
              · rw [hφ_on_two ((abs_sub θ' θ).trans (by linarith [abs_lt.mp hθ', hθ1]))]
              · have ht0 : tFun θ' = 0 := by
                  dsimp only [tFun]; exact max_eq_right (sub_nonpos.mpr (not_lt.mp hθ'))
                rw [ht0, mul_zero, mul_zero]
            rw [heq, integral_const_mul, integral_tent_eq_one, mul_one]
          have hK_fp : (1 - |x|) * Real.exp (K x) = 200 * K x := by
            have hmul := congrArg (fun z ↦ 200 * (z * Real.exp (K x))) (hK_eq hx1)
            rw [mul_assoc (K x) (Real.exp (-K x)), ← Real.exp_add, neg_add_cancel,
              Real.exp_zero, mul_one] at hmul
            linarith
          have ht_eq : tFun x = 1 - |x| := max_eq_left (sub_nonneg.mpr hx1.le)
          rw [hφ_t, ht_eq, hK_fp]
          dsimp only [c]; field_simp [Real.pi_pos.ne']; ring
        rw [hI_val, EReal.coe_neg]
      · have hw0 : wFun (x, θ) = 0 := by
          dsimp only [wFun, tFun]; rw [max_eq_right (sub_nonpos.mpr (not_lt.mp hθ1)), mul_zero]
        have hβ_top : β (x, θ) = ⊤ := ite_eq_left hw0
        simp [hβ_top]
    · have hw0 : wFun (x, θ) = 0 := by
        dsimp only [wFun, tFun]; rw [max_eq_right (sub_nonpos.mpr (not_lt.mp hx1)), zero_mul]
      have hβ_top : β (x, θ) = ⊤ := ite_eq_left hw0
      simp [hβ_top]
  have hSol₁ := hsol_of_K K₁ (fun {x} hx ↦ by
    dsimp only [K₁]
    rw [ite_eq_left ⟨abs_nonneg x, hx⟩]
    exact (hK₁_prop (by linarith) (by linarith [abs_nonneg x])).2.symm)
  have hSol₂ := hsol_of_K K₂ (fun {x} hx ↦ by
    dsimp only [K₂]
    rw [ite_eq_left ⟨abs_nonneg x, hx⟩]
    exact (hK₂_prop (by linarith) (by linarith [abs_nonneg x])).2.symm)
  have hint_mb₁ : Integrable (fun p : ℝ × ℝ ↦ (2 * Real.pi)⁻¹ * mbFreeEnergy (ε₁ p)) := by
    have heq : (fun p : ℝ × ℝ ↦ (2 * Real.pi)⁻¹ * mbFreeEnergy (ε₁ p)) =
        fun p ↦ -(2 * Real.pi)⁻¹ * (wFun p * Real.exp (K₁ p.1)) := funext fun p ↦ by
      dsimp only [ε₁]; rw [mbFreeEnergy_def, hexp_ε K₁ p]; ring
    rw [heq]
    have hbd : Integrable (fun p : ℝ × ℝ ↦
        (2 * Real.pi)⁻¹ * Real.exp 1 * (EReal.exp (-β p)).toReal) :=
      (integrable_boltzmann_toReal hmβ (hF_eq ▸ ENNReal.one_lt_top)).const_mul _
    have hm_f : Measurable fun p : ℝ × ℝ ↦ -(2 * Real.pi)⁻¹ * (wFun p * Real.exp (K₁ p.1)) := by
      have heq' : (fun p : ℝ × ℝ ↦ -(2 * Real.pi)⁻¹ * (wFun p * Real.exp (K₁ p.1))) =
          fun p ↦ -(2 * Real.pi)⁻¹ * (EReal.exp (-ε₁ p)).toReal := funext fun p ↦ by
        dsimp only [ε₁]; rw [hexp_ε K₁ p]
      rw [heq']; exact measurable_const.mul hm_exp₁
    refine hbd.mono' hm_f.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹),
      abs_of_nonneg (mul_nonneg (hw_nn p) (Real.exp_pos _).le)]
    have hK₁_le : K₁ p.1 ≤ 1 := by
      dsimp only [K₁]
      split_ifs with h
      · exact (hK₁_prop (α := (1 - |p.1|) / 200) (by linarith [h.2]) (by linarith [h.1])).1.2.le
      · exact zero_le_one
    rw [congrFun htoR_β p]
    calc (2 * Real.pi)⁻¹ * (wFun p * Real.exp (K₁ p.1))
      _ ≤ (2 * Real.pi)⁻¹ * (wFun p * Real.exp 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hK₁_le) (hw_nn p)) (by positivity)
      _ = (2 * Real.pi)⁻¹ * Real.exp 1 * wFun p := by ring
  have hint_mb₂ : Integrable (fun p : ℝ × ℝ ↦ (2 * Real.pi)⁻¹ * mbFreeEnergy (ε₂ p)) := by
    have heq : (fun p : ℝ × ℝ ↦ (2 * Real.pi)⁻¹ * mbFreeEnergy (ε₂ p)) =
        fun p ↦ -(2 * Real.pi)⁻¹ * (wFun p * Real.exp (K₂ p.1)) := funext fun p ↦ by
      dsimp only [ε₂]; rw [mbFreeEnergy_def, hexp_ε K₂ p]; ring
    rw [heq]
    let logDom (x : ℝ) : ℝ :=
      if |x| < 1 then 400 * (Real.log 1000 - Real.log (1 - |x|)) else 0
    have hlogDom_int : Integrable logDom := by
      have hint01 : IntervalIntegrable (fun x : ℝ ↦ Real.log (1 - x)) volume 0 1 := by
        simpa using
          ((intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).comp_sub_left 1).symm
      have hint_m10 : IntervalIntegrable (fun x : ℝ ↦ Real.log (1 + x)) volume (-1) 0 := by
        simpa [add_comm] using
          (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).comp_add_right 1
      have hIoc01 : IntegrableOn (fun x : ℝ ↦ Real.log (1 - |x|)) (Ioc 0 1) := by
        have hon : IntegrableOn (fun x : ℝ ↦ Real.log (1 - x)) (Ioc 0 1) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp hint01
        refine hon.congr_fun (fun x hx ↦ ?_) measurableSet_Ioc
        dsimp only; rw [abs_of_pos hx.1]
      have hIoc_m10 : IntegrableOn (fun x : ℝ ↦ Real.log (1 - |x|)) (Ioc (-1) 0) := by
        have hon : IntegrableOn (fun x : ℝ ↦ Real.log (1 + x)) (Ioc (-1) 0) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 0)).mp hint_m10
        refine hon.congr_fun (fun x hx ↦ ?_) measurableSet_Ioc
        dsimp only; rw [abs_of_nonpos hx.2]; ring_nf
      have hIoc : IntegrableOn (fun x : ℝ ↦ Real.log (1 - |x|)) (Ioc (-1) 1) := by
        rw [← Ioc_union_Ioc_eq_Ioc (by norm_num : (-1 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1)]
        exact hIoc_m10.union hIoc01
      have hdom_on : IntegrableOn logDom (Ioo (-1) 1) := by
        have hc_on : IntegrableOn (fun _ : ℝ ↦ (400 : ℝ) * Real.log 1000) (Ioo (-1) 1) :=
          integrableOn_const (hs := measure_Ioo_lt_top.ne)
        have hsub_on := hc_on.sub ((hIoc.mono_set Ioo_subset_Ioc_self).const_mul 400)
        refine hsub_on.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
        dsimp only [logDom, Pi.sub_apply]
        rw [ite_eq_left (abs_lt.mpr hx)]; ring
      exact hdom_on.integrable_of_forall_notMem_eq_zero fun x hx ↦
        ite_eq_right fun h ↦ hx (abs_lt.mp h)
    have hprod_bd : Integrable (fun p : ℝ × ℝ ↦ (2 * Real.pi)⁻¹ * logDom p.1 * tFun p.2) := by
      rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ)]
      exact (hlogDom_int.const_mul (2 * Real.pi)⁻¹).mul_prod ht_int
    have hm_f₂ : Measurable fun p : ℝ × ℝ ↦ -(2 * Real.pi)⁻¹ * (wFun p * Real.exp (K₂ p.1)) := by
      have heq' : (fun p : ℝ × ℝ ↦ -(2 * Real.pi)⁻¹ * (wFun p * Real.exp (K₂ p.1))) =
          fun p ↦ -(2 * Real.pi)⁻¹ * (EReal.exp (-ε₂ p)).toReal := funext fun p ↦ by
        dsimp only [ε₂]; rw [hexp_ε K₂ p]
      rw [heq']; exact measurable_const.mul hm_exp₂
    refine hprod_bd.mono' hm_f₂.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹),
      abs_of_nonneg (mul_nonneg (hw_nn p) (Real.exp_pos _).le), mul_assoc ((2 * Real.pi)⁻¹)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    by_cases hx1 : |p.1| < 1
    · obtain ⟨hK₂_mem, hK₂_eq⟩ :=
        hK₂_prop (α := (1 - |p.1|) / 200) (by linarith) (by linarith [abs_nonneg p.1])
      have hK₂_val_eq : K₂ p.1 = K₂_val ((1 - |p.1|) / 200) := ite_eq_left ⟨abs_nonneg _, hx1⟩
      have hBnd_eq : Bnd ((1 - |p.1|) / 200) = 2 * (Real.log 1000 - Real.log (1 - |p.1|)) := by
        dsimp only [Bnd]
        rw [show 5 / ((1 - |p.1|) / 200) = 1000 / (1 - |p.1|) by
            field_simp [(by linarith : 1 - |p.1| ≠ 0)]; ring,
          Real.log_div (by norm_num) (by linarith)]
      have hK_fp : tFun p.1 * Real.exp (K₂ p.1) = 200 * K₂ p.1 := by
        have ht_eq : tFun p.1 = 1 - |p.1| := max_eq_left (by linarith)
        have h1 := congrArg (fun z ↦ 200 * (z * Real.exp (K₂ p.1))) hK₂_eq
        rw [← hK₂_val_eq, mul_assoc (K₂ p.1) (Real.exp (-K₂ p.1)), ← Real.exp_add, neg_add_cancel,
          Real.exp_zero, mul_one] at h1
        rw [ht_eq]; linarith
      have hK_le_dom : 200 * K₂ p.1 ≤ logDom p.1 := by
        dsimp only [logDom]; rw [ite_eq_left hx1]
        linarith [hK₂_mem.2, hK₂_val_eq, hBnd_eq]
      dsimp only [wFun]
      rw [mul_assoc (tFun p.1), mul_comm (tFun p.2), ← mul_assoc, hK_fp]
      exact mul_le_mul_of_nonneg_right hK_le_dom (ht_nn p.2)
    · have ht0 : tFun p.1 = 0 := max_eq_right (sub_nonpos.mpr (not_lt.mp hx1))
      dsimp only [wFun, logDom]
      rw [ht0, zero_mul, zero_mul, ite_eq_right hx1, zero_mul]
  have hB₁_strict : ∀ p : ℝ × ℝ,
      (EReal.exp (-ε₁ p)).toReal * totalScatteringShift P < 2 * Real.pi := fun p ↦ by
    dsimp only [ε₁]
    rw [hexp_ε K₁ p]
    have hK₁_le : K₁ p.1 ≤ 1 := by
      dsimp only [K₁]; split_ifs with h
      · exact (hK₁_prop (α := (1 - |p.1|) / 200) (by linarith [h.2]) (by linarith [h.1])).1.2.le
      · exact zero_le_one
    have hw_exp : wFun p * Real.exp (K₁ p.1) ≤ Real.exp 1 := by
      have := mul_le_mul (hw_le1 p) (Real.exp_le_exp.mpr hK₁_le) (Real.exp_pos _).le zero_le_one
      rwa [one_mul] at this
    calc (wFun p * Real.exp (K₁ p.1)) * totalScatteringShift P
      _ ≤ Real.exp 1 * totalScatteringShift P :=
          mul_le_mul_of_nonneg_right hw_exp (totalScatteringShift_nonneg P)
      _ ≤ (256 / 81) * (6 * c) :=
          mul_le_mul exp_one_le_256_div_81 htot_hi (totalScatteringShift_nonneg P) (by norm_num)
      _ < 2 * Real.pi := by dsimp [c]; linarith [Real.pi_pos]
  have hB₂_gt : 2 * Real.pi < (EReal.exp (-ε₂ (0, 0))).toReal * totalScatteringShift P := by
    dsimp only [ε₂]
    rw [hexp_ε K₂ (0, 0)]
    have hw00 : wFun (0, 0) = 1 := by simp [wFun, tFun]
    have hK₂_0 : 1 < K₂ 0 := by
      dsimp only [K₂]; rw [abs_zero, ite_eq_left ⟨le_rfl, zero_lt_one⟩]; norm_num
      exact (hK₂_prop (α := 1 / 200) (by norm_num) (by norm_num)).1.1
    have hK₂_fp : Real.exp (K₂ 0) = 200 * K₂ 0 := by
      have hval : K₂ 0 = K₂_val (1 / 200) := by
        dsimp only [K₂]; rw [abs_zero, ite_eq_left ⟨le_rfl, zero_lt_one⟩]; norm_num
      have hg := (hK₂_prop (α := 1 / 200) (by norm_num) le_rfl).2
      have h1 := congrArg (fun z ↦ 200 * (z * Real.exp (K₂ 0))) hg
      rw [← hval, mul_assoc (K₂ 0) (Real.exp (-K₂ 0)), ← Real.exp_add, neg_add_cancel,
        Real.exp_zero, mul_one] at h1
      linarith
    rw [hw00, one_mul, hK₂_fp]
    have hmul : 200 * (4 * c) < (200 * K₂ 0) * totalScatteringShift P := by
      nlinarith [htot_lo, hK₂_0, hc_pos]
    have h8pi : 2 * Real.pi < 200 * (4 * c) := by dsimp [c]; linarith [Real.pi_pos]
    exact h8pi.trans hmul
  have hf₂_lt_f₁ : (∫ p : ℝ × ℝ, (2 * Real.pi)⁻¹ * mbFreeEnergy (ε₂ p)) <
      ∫ p : ℝ × ℝ, (2 * Real.pi)⁻¹ * mbFreeEnergy (ε₁ p) := by
    have hpt_le : ∀ p : ℝ × ℝ, (2 * Real.pi)⁻¹ * mbFreeEnergy (ε₂ p) ≤
        (2 * Real.pi)⁻¹ * mbFreeEnergy (ε₁ p) := fun p ↦ by
      dsimp only [ε₁, ε₂]
      rw [mbFreeEnergy_def, mbFreeEnergy_def, hexp_ε K₂ p, hexp_ε K₁ p]
      have hK_le : K₁ p.1 ≤ K₂ p.1 := by
        dsimp only [K₁, K₂]
        split_ifs with h
        · have h1 :=
            (hK₁_prop (α := (1 - |p.1|) / 200) (by linarith [h.2]) (by linarith [h.1])).1.2
          have h2 :=
            (hK₂_prop (α := (1 - |p.1|) / 200) (by linarith [h.2]) (by linarith [h.1])).1.1
          linarith
        · exact le_rfl
      have hmul := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hK_le) (hw_nn p)
      linarith [mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹)]
    let diff (p : ℝ × ℝ) : ℝ :=
      (2 * Real.pi)⁻¹ * mbFreeEnergy (ε₁ p) - (2 * Real.pi)⁻¹ * mbFreeEnergy (ε₂ p)
    have hdiff_nn : ∀ p, 0 ≤ diff p := fun p ↦ sub_nonneg.mpr (hpt_le p)
    have hdiff_int : Integrable diff := hint_mb₁.sub hint_mb₂
    have hbox_pos : 0 < ∫ p in (Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2)), diff p := by
      let B₀ : Set (ℝ × ℝ) := Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2)
      let c₀ : ℝ := (2 * Real.pi)⁻¹ * 49
      have hB₀_meas : MeasurableSet B₀ := measurableSet_Ioo.prod measurableSet_Ioo
      have hvolB₀ : volume B₀ = 1 := by
        dsimp only [B₀]
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
          show (1 / 2 : ℝ) - (-1 / 2) = 1 by norm_num, ENNReal.ofReal_one, mul_one]
      have hmin : ∀ p ∈ B₀, c₀ ≤ diff p := by
        rintro ⟨x, θ⟩ ⟨hx, hθ⟩
        have hx_abs : |x| < 1 / 2 := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hθ_abs : |θ| < 1 / 2 := abs_lt.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        have hw_ge : 1 / 4 ≤ wFun (x, θ) := by
          dsimp only [wFun, tFun]
          have h1 : 1 / 2 ≤ max (1 - |x|) 0 := le_max_of_le_left (by linarith)
          have h2 : 1 / 2 ≤ max (1 - |θ|) 0 := le_max_of_le_left (by linarith)
          nlinarith
        have hx1 : |x| < 1 := by linarith
        have hK₁_lt : K₁ x < 1 := by
          dsimp only [K₁]
          rw [ite_eq_left ⟨abs_nonneg x, hx1⟩]
          exact (hK₁_prop (α := (1 - |x|) / 200) (by linarith) (by linarith [abs_nonneg x])).1.2
        have hK₂_gt : 1 < K₂ x := by
          dsimp only [K₂]
          rw [ite_eq_left ⟨abs_nonneg x, hx1⟩]
          exact (hK₂_prop (α := (1 - |x|) / 200) (by linarith) (by linarith [abs_nonneg x])).1.1
        have hK₂_eq : K₂ x * Real.exp (-K₂ x) = (1 - |x|) / 200 := by
          dsimp only [K₂]
          rw [ite_eq_left ⟨abs_nonneg x, hx1⟩]
          exact (hK₂_prop (α := (1 - |x|) / 200) (by linarith) (by linarith [abs_nonneg x])).2
        have hexpK₂ : Real.exp (K₂ x) = 200 * K₂ x / (1 - |x|) := by
          have h1x : 0 < 1 - |x| := by linarith
          have hmul := congrArg (fun z ↦ 200 * (z * Real.exp (K₂ x)) / (1 - |x|)) hK₂_eq
          rw [mul_assoc (K₂ x) (Real.exp (-K₂ x)), ← Real.exp_add, neg_add_cancel,
            Real.exp_zero, mul_one] at hmul
          field_simp [h1x.ne'] at hmul ⊢
          linarith
        have hexpK₂_gt : 200 < Real.exp (K₂ x) := by
          rw [hexpK₂]
          have h1x_pos : 0 < 1 - |x| := by linarith
          have h1x_le : 1 - |x| ≤ 1 := by linarith [abs_nonneg x]
          rw [lt_div_iff₀ h1x_pos]
          nlinarith
        have hexpK₁_le : Real.exp (K₁ x) ≤ 4 :=
          (Real.exp_le_exp.mpr hK₁_lt.le).trans (exp_one_le_256_div_81.trans (by norm_num))
        have hexp_gap : 196 ≤ Real.exp (K₂ x) - Real.exp (K₁ x) := by linarith
        have hdiff_eq : diff (x, θ) =
            (2 * Real.pi)⁻¹ * (wFun (x, θ) * (Real.exp (K₂ x) - Real.exp (K₁ x))) := by
          dsimp only [diff, ε₁, ε₂]
          rw [mbFreeEnergy_def, mbFreeEnergy_def, hexp_ε K₁ (x, θ), hexp_ε K₂ (x, θ)]
          ring
        rw [hdiff_eq]
        dsimp only [c₀]
        have hmul := mul_le_mul hw_ge hexp_gap (by norm_num) (by positivity)
        have : (1 / 4 : ℝ) * 196 = 49 := by norm_num
        rw [this] at hmul
        exact mul_le_mul_of_nonneg_left hmul (by positivity)
      have hc₀_int : IntegrableOn (fun _ : ℝ × ℝ ↦ c₀) B₀ :=
        integrableOn_const (C := c₀) (hs := by rw [hvolB₀]; exact ENNReal.one_ne_top)
      have hc₀_val : (∫ _ in B₀, c₀) = c₀ := by
        rw [setIntegral_const, Measure.real_def, hvolB₀, ENNReal.toReal_one, one_smul]
      have hmono := setIntegral_mono_on hc₀_int hdiff_int.integrableOn hB₀_meas hmin
      have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
      rw [hc₀_val] at hmono
      exact hc₀_pos.trans_le hmono
    have hle_int := MeasureTheory.setIntegral_le_integral
      (s := Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2))
      hdiff_int (Eventually.of_forall hdiff_nn)
    have hpos_sub : 0 < (∫ p : ℝ × ℝ, (2 * Real.pi)⁻¹ * mbFreeEnergy (ε₁ p)) -
        ∫ p : ℝ × ℝ, (2 * Real.pi)⁻¹ * mbFreeEnergy (ε₂ p) := by
      rw [← integral_sub hint_mb₁ hint_mb₂]
      exact hbox_pos.trans_le hle_int
    linarith
  refine ⟨P, β, ε₁, ε₂, hPφ_int, hPφ.symm ▸ (by rw [hφ_on_two (by norm_num)]; exact hc_pos),
    hmβ, huc, hlip, hF_eq ▸ ENNReal.one_lt_top, hsup_eq ▸ ENNReal.one_lt_top,
    hA_lt_tenth, hD_lt, hm_exp₁, hm_exp₂, hint_mb₁, hint_mb₂, hSol₁, hSol₂, hB₁_strict, hB₂_gt,
    hf₂_lt_f₁⟩

end Papers.arxiv_2312_14855
