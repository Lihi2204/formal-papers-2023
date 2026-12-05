module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nina Gantert, Fabian Michel, Guilherme Reis, "Interacting Edge-Reinforced Random Walks",
arXiv:2311.08796 (v1), https://arxiv.org/abs/2311.08796. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Probability.Density
public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2311_08796.Segment.AlternatingCLT
public import Papers.arxiv_2311_08796.Segment.AlternatingTailBound
public import Papers.arxiv_2311_08796.Segment.RandomRecursion
public import Papers.arxiv_2311_08796.Segment.RandomSelection

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# No-Atoms Theorem, Unscaled CLT Disproof, Open Conjectures, and Discrepancy Witnesses

Formalization of Theorem `thm:main-alternating` (iii) (`prob_altLimit_eq_zero_of_mem_Ioo`,
`prob_altLimit_eq_zero_zero`, `prob_altLimit_eq_one_zero`, `prob_altLimit_eq_zero`,
`measure_altLimit_eq_zero`, `not_ae_eq_const_altLimit`), the full bundled Theorem
`thm:main-alternating` (`altWalkersMain`, `altWalkersMain_canonical`), the three open conjectures
of Gantert--Michel--Reis (`arXiv:2311.08796v1`, `conj:two_pl_urn_limit`, `conj:limit_rand_atoms`,
`conj:two_pl_urn_limit_rand`), and compiling counterexample witnesses for the two localized
source discrepancies under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_08796.IsAlternatingSegmentERRW.prob_altLimit_eq_zero`:
  `ℙ(M_∞^{\mathrm{alt}} = a) = 0` for every `a ∈ [0, 1]` (`thm:main-alternating` (iii)).
* `Papers.arxiv_2311_08796.IsAlternatingSegmentERRW.not_ae_eq_const_altLimit`:
  `M_∞^{\mathrm{alt}}` is not almost surely constant (`thm:main-alternating` (iii)).
* `Papers.arxiv_2311_08796.IsAlternatingSegmentERRW.altWalkersMain` and
  `altWalkersMain_canonical`: bundled parts (i)--(iii) of Theorem `thm:main-alternating`.
* `Papers.arxiv_2311_08796.ConjectureTwoPlUrnLimitAlt`,
  `Papers.arxiv_2311_08796.ConjectureLimitRandAtoms`,
  `Papers.arxiv_2311_08796.ConjectureTwoPlUrnLimitRand`: formal `Prop` definitions for the three
  open conjectures of `arXiv:2311.08796v1` (`conj:two_pl_urn_limit`, `conj:limit_rand_atoms`,
  `conj:two_pl_urn_limit_rand`).
* `Papers.arxiv_2311_08796` discrepancy counterexamples:
  `not_tendstoInDistribution_sqrt_mul_leftProportion_sub_altLimit_half_canonical`
  and `extendPath_isOuterLeft_swap_witness`, witnessing the weak-limit variance factor
  discrepancy in `main.tex` (lines 771--774) and the `p_3`/`p_4` label swap in the proof of
  `lem:two_pl_urn_rand_recursion` (`main.tex`, lines 1508--1509, 1518).

## Formalization notes

1. In `main.tex` (lines 771--774), the unscaled-variance mixture limit
   `√n (N_n - M_∞^{\mathrm{alt}}) → 𝒩̄(0, (1 / 2) M_∞^{\mathrm{alt}} (1 - M_∞^{\mathrm{alt}}))`
   is disproved on `(multiCoord, alternatingSegmentMeasure)` by
   `not_tendstoInDistribution_sqrt_mul_leftProportion_sub_altLimit_half_canonical`; the true
   mixture variance is `2 M_∞^{\mathrm{alt}} (1 - M_∞^{\mathrm{alt}})`.
2. In `main.tex` (lines 1508--1509 and 1518), when `isOuterLeft ρ = true`, the return-side
   condition holds for `p_1, p_2, p_3` and fails for `p_4`, not `p_1, p_2, p_4`; witnessed
   explicitly on `ρ = [.w1Left, .w1Right] ∈ excursionPaths 1` by
   `extendPath_isOuterLeft_swap_witness`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory BoundedContinuousFunction
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2311_08796

/-! ### Non-Atomicity and Non-Degeneracy of `altLimit` (`thm:main-alternating` (iii)) -/

namespace IsAlternatingSegmentERRW

section Helpers

private lemma indA_range {Ω : Type*} {A : Set Ω} (ω : Ω) :
    0 ≤ A.indicator (fun _ ↦ (1 : ℝ)) ω ∧ A.indicator (fun _ ↦ (1 : ℝ)) ω ≤ 1 := by
  by_cases hω : ω ∈ A <;> simp [hω]

private lemma abs_condExp_indA_le_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Set Ω} (hA : MeasurableSet A)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) :
    ∀ᵐ ω ∂P, 0 ≤ P[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω ∧
      P[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω ≤ 1 := by
  have hint : Integrable (A.indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hA
  have h0 : ∀ᵐ ω ∂P, 0 ≤ P[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω :=
    condExp_nonneg (m := m) (μ := P) (.of_forall fun ω ↦ (indA_range (A := A) ω).1)
  have h1 := condExp_mono (m := m) (μ := P) hint (integrable_const (1 : ℝ))
    (.of_forall fun ω ↦ (indA_range (A := A) ω).2)
  rw [condExp_const hm (1 : ℝ)] at h1
  exact h0.and h1

private lemma ae_indicator_altLimit_eq_stronglyMeasurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {X : Fin 2 → ℕ → Ω → ℤ} {P : Measure Ω} [IsProbabilityMeasure P]
    {a : ℝ} (h : IsAlternatingSegmentERRW X P) :
    let ℱ := proportionSubfiltration X h.measurable_X
    let A : Set Ω := {ω | altLimit X ω = a}
    let indA : Ω → ℝ := A.indicator (fun _ ↦ 1)
    MeasurableSet A ∧ StronglyMeasurable[⨆ n, ℱ n] indA := by
  intro ℱ A indA
  have hm_sup : Measurable[⨆ n, ℱ n] (altLimit X) :=
    (stronglyMeasurable_altLimit_iSup_proportionSubfiltration h.measurable_X).measurable
  have hA_sup : MeasurableSet[⨆ n, ℱ n] A := hm_sup (measurableSet_singleton a)
  have hA : MeasurableSet A := iSup_le ℱ.le A hA_sup
  have hindA_sup : StronglyMeasurable[⨆ n, ℱ n] indA :=
    (stronglyMeasurable_const (b := (1 : ℝ))).indicator hA_sup
  exact ⟨hA, hindA_sup⟩

private lemma integrable_real_neg_half_mul_var {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {V : Ω → ℝ} (hV_meas : Measurable V) (hV_nn : ∀ ω, 0 ≤ V ω) :
    Integrable (fun ω ↦ Complex.exp (-(((V ω).toNNReal : ℂ) * ((1 : ℝ) : ℂ) ^ 2 / 2))) P := by
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (Complex.continuous_exp.measurable.comp ?_).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  · exact (((Complex.continuous_ofReal.comp NNReal.continuous_coe).measurable.comp
      (continuous_real_toNNReal.measurable.comp hV_meas)).mul
      measurable_const |>.div_const 2).neg
  · have hcast : ((Real.toNNReal (V ω) : ℝ≥0) : ℂ) = (V ω : ℂ) := by
      exact_mod_cast Real.coe_toNNReal (V ω) (hV_nn ω)
    rw [hcast, show -(((V ω : ℂ) * ((1 : ℝ) : ℂ) ^ 2 / 2)) = (((-(V ω / 2) : ℝ) : ℂ)) by
      push_cast; ring, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by linarith [hV_nn ω])

end Helpers

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {X : Fin 2 → ℕ → Ω → ℤ} {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- **Theorem `thm:main-alternating` (iii)** (interior case, `main.tex`, lines 942--982):
for every `a ∈ (0, 1)`, `ℙ(M_∞^{\mathrm{alt}} = a) = 0`. -/
theorem prob_altLimit_eq_zero_of_mem_Ioo (h : IsAlternatingSegmentERRW X P) {a : ℝ}
    (ha : a ∈ Set.Ioo 0 1) : P.real {ω | altLimit X ω = a} = 0 := by
  classical
  let ℱ := proportionSubfiltration X h.measurable_X
  let A : Set Ω := {ω | altLimit X ω = a}
  let indA : Ω → ℝ := A.indicator (fun _ ↦ 1)
  have ⟨hA, hindA_sup⟩ := ae_indicator_altLimit_eq_stronglyMeasurable (a := a) h
  have hindA_amb : Measurable[mΩ] indA := (hindA_sup.mono (iSup_le ℱ.le)).measurable
  have hindA_int : Integrable indA P := (integrable_const (1 : ℝ)).indicator hA
  let I_seq : ℕ → Ω → ℝ := fun n ↦ P[indA | ℱ n]
  have hI_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ I_seq n ω) atTop (𝓝 (indA ω)) := by
    have hmart := tendsto_ae_condExp (ℱ := ℱ) (μ := P) indA
    have hce : P[indA | ⨆ n, ℱ n] = indA :=
      condExp_of_stronglyMeasurable (iSup_le ℱ.le) hindA_sup hindA_int
    simpa only [hce] using hmart
  have hI_bd (n : ℕ) : ∀ᵐ ω' ∂P, |I_seq n ω'| ≤ 1 := by
    filter_upwards [abs_condExp_indA_le_one (P := P) hA (ℱ.le n)] with ω' ⟨h0, h1⟩
    exact abs_le.mpr ⟨by linarith, h1⟩
  let t : ℝ := 1
  let E_seq : ℕ → Ω → ℂ := fun n ω ↦
    Complex.exp (Complex.I * (t : ℂ) * ((Real.sqrt n * (altMartingale X n ω - altLimit X ω) : ℝ)
      : ℂ))
  let E_a : ℕ → Ω → ℂ := fun n ω ↦
    Complex.exp (Complex.I * (t : ℂ) * ((Real.sqrt n * (altMartingale X n ω - a) : ℝ) : ℂ))
  have hE_norm (n : ℕ) (ω : Ω) : ‖E_seq n ω‖ = 1 := by
    dsimp only [E_seq]
    rw [show Complex.I * (t : ℂ) *
        ((Real.sqrt n * (altMartingale X n ω - altLimit X ω) : ℝ) : ℂ) =
        ((t * (Real.sqrt n * (altMartingale X n ω - altLimit X ω)) : ℝ) : ℂ) *
          Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hE_meas (n : ℕ) : Measurable (E_seq n) :=
    Complex.continuous_exp.measurable.comp (measurable_const.mul (Complex.measurable_ofReal.comp
      (((measurable_altMartingale h.measurable_X n).sub
        (measurable_altLimit h.measurable_X)).const_mul _)))
  have hE_int (n : ℕ) : Integrable (E_seq n) P :=
    Integrable.of_bound (hE_meas n).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ (hE_norm n ω).le)
  have hE_lim := h.altWalkersCLT_subfiltration.tendsto_ae_condExp_exp_I_mul
    (fun n ↦ (((measurable_altMartingale h.measurable_X n).sub
      (measurable_altLimit h.measurable_X)).const_mul _).aemeasurable) t
  have hI_E_lim : ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ P[fun ω' ↦ (I_seq n ω' : ℂ) * E_seq n ω' | ℱ n] ω) atTop
      (𝓝 ((indA ω : ℂ) * Complex.exp (-(((altCLTVar X ω).toNNReal : ℂ) * (t : ℂ) ^ 2 / 2)))) := by
    have hpull (n : ℕ) :
        P[fun ω' ↦ (I_seq n ω' : ℂ) * E_seq n ω' | ℱ n] =ᵐ[P]
          fun ω' ↦ (I_seq n ω' : ℂ) * P[E_seq n | ℱ n] ω' := by
      have hsm_I : StronglyMeasurable[ℱ n] (I_seq n) := stronglyMeasurable_condExp
      have hsmul_int : Integrable (fun ω' ↦ (I_seq n ω' : ℂ) * E_seq n ω') P := by
        refine Integrable.mono' (integrable_const (1 : ℝ))
          ((Complex.continuous_ofReal.measurable.comp
            (hsm_I.mono (ℱ.le n)).measurable).aestronglyMeasurable.mul
            (hE_int n).aestronglyMeasurable) ?_
        filter_upwards [hI_bd n] with ω' hbd
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hE_norm n ω', mul_one]
        exact hbd
      have hmul := condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ)
        (Complex.continuous_ofReal.measurable.comp hsm_I.measurable).stronglyMeasurable
        hsmul_int (hE_int n)
      filter_upwards [hmul] with ω' hω'
      exact hω'
    filter_upwards [ae_all_iff.mpr hpull, hI_lim, hE_lim] with ω hpw hI hE
    have hE' : Tendsto (fun n ↦ P[E_seq n | ℱ n] ω) atTop
        (𝓝 (Complex.exp (-(((altCLTVar X ω).toNNReal : ℂ) * (t : ℂ) ^ 2 / 2)))) := by
      simpa only [charFun_gaussianKernel, altCLTVar_def] using hE
    have hprod := ((Complex.continuous_ofReal.tendsto _).comp hI).mul hE'
    exact hprod.congr fun n ↦ (hpw n).symm
  have hdiff_lim : ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ P[fun ω' ↦ ((indA ω' - I_seq n ω' : ℝ) : ℂ) * E_seq n ω' | ℱ n] ω)
      atTop (𝓝 0) := by
    have hY_meas (n : ℕ) :
        AEStronglyMeasurable (fun ω' ↦ ((indA ω' - I_seq n ω' : ℝ) : ℂ) * E_seq n ω') P := by
      have hm1 : Measurable (fun ω' ↦ indA ω' - I_seq n ω') :=
        hindA_amb.sub ((stronglyMeasurable_condExp.mono (ℱ.le n)).measurable)
      exact (Complex.continuous_ofReal.measurable.comp hm1 |>.mul
        (hE_meas n)).aestronglyMeasurable
    have hY_bd (n : ℕ) : ∀ᵐ ω' ∂P,
        ‖((indA ω' - I_seq n ω' : ℝ) : ℂ) * E_seq n ω'‖ ≤ (2 : ℝ) := by
      filter_upwards [hI_bd n] with ω' hbd
      have hind_bd : |indA ω'| ≤ 1 := by by_cases hmem : ω' ∈ A <;> simp [indA, hmem]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hE_norm n ω', mul_one]
      exact (abs_sub _ _).trans (by linarith)
    have hY_lim : ∀ᵐ ω' ∂P,
        Tendsto (fun n ↦ ((indA ω' - I_seq n ω' : ℝ) : ℂ) * E_seq n ω') atTop (𝓝 0) := by
      filter_upwards [hI_lim] with ω' hI'
      have hdiff0 : Tendsto (fun n ↦ indA ω' - I_seq n ω') atTop (𝓝 0) := by
        simpa only [sub_self] using (tendsto_const_nhds (x := indA ω')).sub hI'
      have hnorm0 : Tendsto (fun n ↦
          ‖((indA ω' - I_seq n ω' : ℝ) : ℂ) * E_seq n ω'‖) atTop (𝓝 0) := by
        have habs0 : Tendsto (fun n ↦ |indA ω' - I_seq n ω'|) atTop (𝓝 0) := by
          simpa only [abs_zero] using hdiff0.abs
        refine habs0.congr fun n ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hE_norm n ω', mul_one]
      exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0
    have hcdct := ae_tendsto_condExp_complex_of_dominated P (fun _ _ hij ↦ ℱ.mono hij) ℱ.le
      hY_meas hY_bd (integrable_const (2 : ℝ)) hY_lim
    have hzero_ce : P[(fun _ : Ω ↦ (0 : ℂ)) | ⨆ n, ℱ n] = (0 : Ω → ℂ) := by
      change P[(0 : Ω → ℂ) | ⨆ n, ℱ n] = 0
      exact condExp_zero
    filter_upwards [hcdct] with ω hω
    simpa only [hzero_ce, Pi.zero_apply] using hω
  have hcomb : ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ P[fun ω' ↦ (indA ω' : ℂ) * E_seq n ω' | ℱ n] ω) atTop
      (𝓝 ((indA ω : ℂ) * Complex.exp (-(((altCLTVar X ω).toNNReal : ℂ) * (t : ℂ) ^ 2 / 2)))) := by
    have hadd_ae (n : ℕ) :
        P[fun ω' ↦ (indA ω' : ℂ) * E_seq n ω' | ℱ n] =ᵐ[P]
          fun ω' ↦ P[fun ω'' ↦ ((indA ω'' - I_seq n ω'' : ℝ) : ℂ) * E_seq n ω'' | ℱ n] ω' +
            P[fun ω'' ↦ (I_seq n ω'' : ℂ) * E_seq n ω'' | ℱ n] ω' := by
      have hm1 : Integrable (fun ω'' ↦ ((indA ω'' - I_seq n ω'' : ℝ) : ℂ) * E_seq n ω'') P := by
        have hm : Measurable (fun ω' ↦ indA ω' - I_seq n ω') :=
          hindA_amb.sub ((stronglyMeasurable_condExp.mono (ℱ.le n)).measurable)
        refine Integrable.mono' (integrable_const (2 : ℝ))
          ((Complex.continuous_ofReal.measurable.comp hm |>.mul
            (hE_meas n)).aestronglyMeasurable) ?_
        filter_upwards [hI_bd n] with ω' hbd
        have hind_bd : |indA ω'| ≤ 1 := by by_cases hmem : ω' ∈ A <;> simp [indA, hmem]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hE_norm n ω', mul_one]
        exact (abs_sub _ _).trans (by linarith)
      have hm2 : Integrable (fun ω'' ↦ (I_seq n ω'' : ℂ) * E_seq n ω'') P := by
        have hm : Measurable (I_seq n) := (stronglyMeasurable_condExp.mono (ℱ.le n)).measurable
        refine Integrable.mono' (integrable_const (1 : ℝ))
          ((Complex.continuous_ofReal.measurable.comp hm |>.mul
            (hE_meas n)).aestronglyMeasurable) ?_
        filter_upwards [hI_bd n] with ω' hbd
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hE_norm n ω', mul_one]; exact hbd
      have hfun : (fun ω'' ↦ (indA ω'' : ℂ) * E_seq n ω'') =
          (fun ω'' ↦ ((indA ω'' - I_seq n ω'' : ℝ) : ℂ) * E_seq n ω'') +
            (fun ω'' ↦ (I_seq n ω'' : ℂ) * E_seq n ω'') := by
        ext ω''; simp only [Pi.add_apply]; push_cast; ring
      rw [hfun]; exact condExp_add hm1 hm2 (ℱ n)
    filter_upwards [ae_all_iff.mpr hadd_ae, hdiff_lim, hI_E_lim] with ω hadd hd hi
    have hsum := hd.add hi
    rw [zero_add] at hsum
    exact hsum.congr fun n ↦ (hadd n).symm
  have hEa_eq (n : ℕ) :
      P[fun ω' ↦ (indA ω' : ℂ) * E_seq n ω' | ℱ n] =ᵐ[P]
        fun ω' ↦ (I_seq n ω' : ℂ) * E_a n ω' := by
    have heq_fn : (fun ω' ↦ (indA ω' : ℂ) * E_seq n ω') =
        (fun ω' ↦ (indA ω' : ℂ) * E_a n ω') := by
      ext ω'
      by_cases hmem : ω' ∈ A
      · have hal : altLimit X ω' = a := hmem
        simp only [E_seq, E_a, hal]
      · simp [indA, hmem]
    rw [heq_fn]
    have hEa_meas : Measurable[ℱ n] (E_a n) := Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.measurable_ofReal.comp
        (((stronglyMeasurable_altMartingale_proportionSubfiltration
          h.measurable_X n).measurable.sub measurable_const).const_mul _)))
    have hEa_bd : ∀ ω', ‖E_a n ω'‖ = 1 := fun ω' ↦ by
      dsimp only [E_a]
      rw [show Complex.I * (t : ℂ) * ((Real.sqrt n * (altMartingale X n ω' - a) : ℝ) : ℂ) =
          ((t * (Real.sqrt n * (altMartingale X n ω' - a)) : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hEa_int : Integrable (fun ω' ↦ (indA ω' : ℂ) * E_a n ω') P := by
      refine Integrable.mono' (integrable_const (1 : ℝ))
        ((Complex.continuous_ofReal.measurable.comp hindA_amb |>.mul
          (hEa_meas.mono (ℱ.le n) le_rfl)).aestronglyMeasurable) (ae_of_all _ fun ω' ↦ ?_)
      have hind_bd : |indA ω'| ≤ 1 := by by_cases hmem : ω' ∈ A <;> simp [indA, hmem]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hEa_bd ω', mul_one]; exact hind_bd
    have hindC_int : Integrable (fun ω' ↦ (indA ω' : ℂ)) P :=
      Complex.ofRealCLM.integrable_comp hindA_int
    have hre_I : P[fun ω' ↦ (indA ω' : ℂ) | ℱ n] =ᵐ[P] fun ω' ↦ (I_seq n ω' : ℂ) :=
      (Complex.ofRealCLM.comp_condExp_comm (m := ℱ n) hindA_int).symm
    have hpull := condExp_bilin_of_aestronglyMeasurable_right
      (ContinuousLinearMap.mul ℝ ℂ)
      (f := fun ω' ↦ (indA ω' : ℂ)) (g := E_a n)
      hEa_meas.stronglyMeasurable.aestronglyMeasurable hEa_int hindC_int
    filter_upwards [hpull, hre_I] with ω' h1 h2
    change P[fun ω'' ↦ (indA ω'' : ℂ) * E_a n ω'' | ℱ n] ω' =
      (P[fun ω'' ↦ (indA ω'' : ℂ) | ℱ n] ω') * E_a n ω' at h1
    rw [h1, h2]
  have hnull : ∀ᵐ ω ∂P, ω ∉ A := by
    filter_upwards [hcomb, hI_lim, ae_all_iff.mpr hEa_eq] with ω hc hI hEa hωA
    have hal : altLimit X ω = a := hωA
    have hV_val : altCLTVar X ω = (1 / 2 : ℝ) * a * (1 - a) := by
      rw [altCLTVar_def, hal]
    have hV_pos : 0 < (1 / 2 : ℝ) * a * (1 - a) := by
      rcases ha with ⟨ha0, ha1⟩; nlinarith
    have hcast_nn : ((altCLTVar X ω).toNNReal : ℝ) = (1 / 2 : ℝ) * a * (1 - a) := by
      rw [hV_val, Real.coe_toNNReal _ hV_pos.le]
    have hlim_val :
        Complex.exp (-(((altCLTVar X ω).toNNReal : ℂ) * (t : ℂ) ^ 2 / 2)) =
          ((Real.exp (-((1 / 2 : ℝ) * a * (1 - a) / 2)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1
      have hcastC : (((altCLTVar X ω).toNNReal : ℝ≥0) : ℂ) =
          (((1 / 2 : ℝ) * a * (1 - a) : ℝ) : ℂ) := by
        exact_mod_cast hcast_nn
      rw [hcastC]; dsimp only [t]; push_cast; ring
    have hcA : Tendsto (fun n ↦ (I_seq n ω : ℂ) * E_a n ω) atTop
        (𝓝 ((Real.exp (-((1 / 2 : ℝ) * a * (1 - a) / 2)) : ℝ) : ℂ)) := by
      refine (hc.congr fun n ↦ hEa n).trans_eq ?_
      rw [show indA ω = 1 by simp [indA, hωA], Complex.ofReal_one, one_mul]
      exact congrArg 𝓝 (by simpa only [t, Complex.ofReal_one] using hlim_val)
    have hI1 : Tendsto (fun n ↦ (I_seq n ω : ℂ)) atTop (𝓝 (1 : ℂ)) := by
      have hI' : Tendsto (fun n ↦ I_seq n ω) atTop (𝓝 (1 : ℝ)) := by
        simpa [indA, hωA] using hI
      simpa only [Complex.ofReal_one, Function.comp_def] using
        (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp hI'
    have hc_norm : Tendsto (fun n ↦ ‖(I_seq n ω : ℂ) * E_a n ω‖) atTop
        (𝓝 ‖((Real.exp (-((1 / 2 : ℝ) * a * (1 - a) / 2)) : ℝ) : ℂ)‖) := hcA.norm
    have hc_norm' : Tendsto (fun n ↦ ‖(I_seq n ω : ℂ)‖) atTop (𝓝 (1 : ℝ)) := by
      simpa using hI1.norm
    have hE_norm_a : ∀ n, ‖(I_seq n ω : ℂ) * E_a n ω‖ = ‖(I_seq n ω : ℂ)‖ := fun n ↦ by
      have hE1 : ‖E_a n ω‖ = 1 := by
        dsimp only [E_a]
        rw [show Complex.I * (t : ℂ) * ((Real.sqrt n * (altMartingale X n ω - a) : ℝ) : ℂ) =
            ((t * (Real.sqrt n * (altMartingale X n ω - a)) : ℝ) : ℂ) * Complex.I by
            push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hE1, mul_one]
    have hEqNorm :
        ‖((Real.exp (-((1 / 2 : ℝ) * a * (1 - a) / 2)) : ℝ) : ℂ)‖ = 1 :=
      tendsto_nhds_unique (hc_norm.congr hE_norm_a) hc_norm'
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_eq_one_iff] at hEqNorm
    linarith
  have hzero : P A = 0 := by rw [ae_iff] at hnull; simpa using hnull
  simp [Measure.real, A, hzero]

/-- **Theorem `thm:main-alternating` (iii)** (left endpoint `a = 0`, `main.tex`,
lines 984--1003): `ℙ(M_∞^{\mathrm{alt}} = 0) = 0`. -/
theorem prob_altLimit_eq_zero_zero (h : IsAlternatingSegmentERRW X P) :
    P.real {ω | altLimit X ω = 0} = 0 := by
  classical
  let ℱ := proportionSubfiltration X h.measurable_X
  let A : Set Ω := {ω | altLimit X ω = 0}
  let indA : Ω → ℝ := A.indicator (fun _ ↦ 1)
  have ⟨hA, hindA_sup⟩ := ae_indicator_altLimit_eq_stronglyMeasurable (a := 0) h
  have hindA_amb : Measurable[mΩ] indA := (hindA_sup.mono (iSup_le ℱ.le)).measurable
  have hindA_int : Integrable indA P := (integrable_const (1 : ℝ)).indicator hA
  let I_seq : ℕ → Ω → ℝ := fun n ↦ P[indA | ℱ n]
  have hI_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ I_seq n ω) atTop (𝓝 (indA ω)) := by
    have hmart := tendsto_ae_condExp (ℱ := ℱ) (μ := P) indA
    have hce : P[indA | ⨆ n, ℱ n] = indA :=
      condExp_of_stronglyMeasurable (iSup_le ℱ.le) hindA_sup hindA_int
    simpa only [hce] using hmart
  have hI_nonneg (n : ℕ) : ∀ᵐ ω ∂P, 0 ≤ I_seq n ω :=
    (abs_condExp_indA_le_one (P := P) hA (ℱ.le n)).mono fun _ hω ↦ hω.1
  have hI_le_one (n : ℕ) : ∀ᵐ ω ∂P, I_seq n ω ≤ 1 :=
    (abs_condExp_indA_le_one (P := P) hA (ℱ.le n)).mono fun _ hω ↦ hω.2
  suffices hε_bound : ∀ ε : ℝ, 0 < ε → P.real A ≤ 9 * Real.sqrt ε by
    refine le_antisymm ?_ measureReal_nonneg
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let ε := (δ / 10) ^ 2
    have hε : 0 < ε := by positivity
    have hsq : 9 * Real.sqrt ε ≤ δ := by
      rw [show ε = (δ / 10) ^ 2 from rfl, Real.sqrt_sq (by positivity)]
      linarith
    exact (hε_bound ε hε).trans (by linarith)
  intro ε hε
  let g : ℝ →ᵇ ℝ :=
    { toFun := fun x ↦ max 0 (1 - |x| / ε)
      continuous_toFun := by fun_prop
      map_bounded' := ⟨1, fun x y ↦ by
        have hb (z : ℝ) : 0 ≤ max 0 (1 - |z| / ε) ∧ max 0 (1 - |z| / ε) ≤ 1 :=
          ⟨le_max_left _ _, max_le zero_le_one (sub_le_self 1 (by positivity))⟩
        rw [Real.dist_eq, abs_le]; constructor <;> linarith [hb x, hb y]⟩ }
  have hg_range (x : ℝ) : 0 ≤ g x ∧ g x ≤ 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (sub_le_self 1 (by positivity))⟩
  have hg_zero {x : ℝ} (hx : ε < x) : g x = 0 := by
    have hdiv : 1 ≤ |x| / ε := (one_le_div hε).mpr (hx.le.trans (le_abs_self x))
    change max 0 (1 - |x| / ε) = 0
    exact max_eq_left (by linarith)
  have hg0 : g 0 = 1 := by change max 0 (1 - |(0 : ℝ)| / ε) = 1; simp
  let Y : ℕ → Ω → ℝ := fun n ω ↦ Real.sqrt n * (altMartingale X n ω - altLimit X ω)
  have hY_meas (n : ℕ) : AEMeasurable (Y n) P :=
    (((measurable_altMartingale h.measurable_X n).sub
      (measurable_altLimit h.measurable_X)).const_mul _).aemeasurable
  have hgY_lim := h.altWalkersCLT_subfiltration.tendsto_ae_condExp_boundedContinuous hY_meas g
  let L : ℕ → Ω → ℝ := fun n ω ↦ 1 - g (Y n ω)
  have hL_range (n : ℕ) (ω : Ω) : 0 ≤ L n ω ∧ L n ω ≤ 1 :=
    ⟨sub_nonneg.mpr (hg_range _).2, sub_le_self 1 (hg_range _).1⟩
  have hL_meas (n : ℕ) : Measurable (L n) :=
    measurable_const.sub (g.continuous.measurable.comp
      (((measurable_altMartingale h.measurable_X n).sub
        (measurable_altLimit h.measurable_X)).const_mul _))
  have hL_int (n : ℕ) : Integrable (L n) P :=
    Integrable.of_bound (hL_meas n).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (hL_range n ω).1]; exact (hL_range n ω).2)
  have hce_L_lim : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ P[L n | ℱ n] ω) atTop
        (𝓝 (1 - ∫ x, g x ∂(gaussianKernel (altCLTVar X ω) : Measure ℝ))) := by
    have hce_eq (n : ℕ) : P[L n | ℱ n] =ᵐ[P] fun ω ↦ 1 - P[fun ω' ↦ g (Y n ω') | ℱ n] ω := by
      have hgY_int : Integrable (fun ω' ↦ g (Y n ω')) P :=
        Integrable.of_bound
          (g.continuous.measurable.comp_aemeasurable (hY_meas n)).aestronglyMeasurable
          1 (ae_of_all _ fun ω' ↦ by
            rw [Real.norm_of_nonneg (hg_range _).1]; exact (hg_range _).2)
      refine (condExp_sub (integrable_const (1 : ℝ)) hgY_int (ℱ n)).trans ?_
      rw [condExp_const (ℱ.le n) (1 : ℝ)]; rfl
    filter_upwards [ae_all_iff.mpr hce_eq, hgY_lim] with ω heq hlim
    have hlim' : Tendsto (fun n ↦ 1 - P[fun ω' ↦ g (Y n ω') | ℱ n] ω) atTop
        (𝓝 (1 - ∫ x, g x ∂(gaussianKernel (altCLTVar X ω) : Measure ℝ))) := by
      simpa only [altCLTVar_def] using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
    exact hlim'.congr fun n ↦ (heq n).symm
  have hI_L_lim : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ P[fun ω' ↦ I_seq n ω' * L n ω' | ℱ n] ω) atTop
        (𝓝 (indA ω * (1 - ∫ x, g x ∂(gaussianKernel (altCLTVar X ω) : Measure ℝ)))) := by
    have hpull (n : ℕ) : P[fun ω' ↦ I_seq n ω' * L n ω' | ℱ n] =ᵐ[P]
        fun ω' ↦ I_seq n ω' * P[L n | ℱ n] ω' := by
      have hIL_int : Integrable (fun ω' ↦ I_seq n ω' * L n ω') P := by
        refine Integrable.mono' (hL_int n)
          (((stronglyMeasurable_condExp.mono (ℱ.le n)).aestronglyMeasurable).mul
            (hL_meas n).aestronglyMeasurable) ?_
        filter_upwards [hI_nonneg n, hI_le_one n] with ω' h0 h1
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0, abs_of_nonneg (hL_range n ω').1]
        exact mul_le_of_le_one_left (hL_range n ω').1 h1
      exact condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp hIL_int (hL_int n)
    filter_upwards [ae_all_iff.mpr hpull, hI_lim, hce_L_lim] with ω heq hI hL
    exact (hI.mul hL).congr fun n ↦ (heq n).symm
  have hdiff_lim : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ P[fun ω' ↦ (indA ω' - I_seq n ω') * L n ω' | ℱ n] ω) atTop (𝓝 0) := by
    have hZ_meas (n : ℕ) : AEStronglyMeasurable (fun ω' ↦ (indA ω' - I_seq n ω') * L n ω') P :=
      ((hindA_amb.sub ((stronglyMeasurable_condExp.mono (ℱ.le n)).measurable)).mul
        (hL_meas n)).aestronglyMeasurable
    have hZ_bd (n : ℕ) : ∀ᵐ ω' ∂P, ‖(indA ω' - I_seq n ω') * L n ω'‖ ≤ (2 : ℝ) := by
      filter_upwards [hI_nonneg n, hI_le_one n] with ω' h0 h1
      have hind_bd : |indA ω'| ≤ 1 := by by_cases hmem : ω' ∈ A <;> simp [indA, hmem]
      have hI_bd : |I_seq n ω'| ≤ 1 := abs_le.mpr ⟨by linarith, h1⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hL_range n ω').1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hL_range n ω').2).trans
        ((abs_sub _ _).trans (by linarith))
    have hZ_lim : ∀ᵐ ω' ∂P,
        Tendsto (fun n ↦ (indA ω' - I_seq n ω') * L n ω') atTop (𝓝 0) := by
      filter_upwards [hI_lim] with ω' hI'
      have hd : Tendsto (fun n ↦ |indA ω' - I_seq n ω'|) atTop (𝓝 0) := by
        simpa only [sub_self, abs_zero] using ((tendsto_const_nhds (x := indA ω')).sub hI').abs
      exact squeeze_zero_norm (fun n ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hL_range n ω').1]
        exact mul_le_of_le_one_right (abs_nonneg _) (hL_range n ω').2) hd
    have hcdct := ae_tendsto_condExp_real_of_dominated P (fun _ _ hij ↦ ℱ.mono hij) ℱ.le
      hZ_meas hZ_bd (integrable_const (2 : ℝ)) hZ_lim
    have hzero_ce : P[(fun _ : Ω ↦ (0 : ℝ)) | ⨆ n, ℱ n] = (0 : Ω → ℝ) := by
      change P[(0 : Ω → ℝ) | ⨆ n, ℱ n] = 0
      exact condExp_zero
    filter_upwards [hcdct] with ω hω
    simpa only [hzero_ce, Pi.zero_apply] using hω
  have hindA_L_lim : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ P[fun ω' ↦ indA ω' * L n ω' | ℱ n] ω) atTop (𝓝 0) := by
    have hadd_ae (n : ℕ) : P[fun ω' ↦ indA ω' * L n ω' | ℱ n] =ᵐ[P]
        fun ω' ↦ P[fun ω'' ↦ (indA ω'' - I_seq n ω'') * L n ω'' | ℱ n] ω' +
          P[fun ω'' ↦ I_seq n ω'' * L n ω'' | ℱ n] ω' := by
      have hm1 : Integrable (fun ω'' ↦ (indA ω'' - I_seq n ω'') * L n ω'') P := by
        refine Integrable.mono' (integrable_const (2 : ℝ))
          (((hindA_amb.sub ((stronglyMeasurable_condExp.mono (ℱ.le n)).measurable)).mul
            (hL_meas n)).aestronglyMeasurable) ?_
        filter_upwards [hI_nonneg n, hI_le_one n] with ω' h0 h1
        have hind_bd : |indA ω'| ≤ 1 := by by_cases hmem : ω' ∈ A <;> simp [indA, hmem]
        have hI_bd : |I_seq n ω'| ≤ 1 := abs_le.mpr ⟨by linarith, h1⟩
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hL_range n ω').1]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hL_range n ω').2).trans
          ((abs_sub _ _).trans (by linarith))
      have hm2 : Integrable (fun ω'' ↦ I_seq n ω'' * L n ω'') P := by
        refine Integrable.mono' (hL_int n)
          (((stronglyMeasurable_condExp.mono (ℱ.le n)).aestronglyMeasurable).mul
            (hL_meas n).aestronglyMeasurable) ?_
        filter_upwards [hI_nonneg n, hI_le_one n] with ω' h0 h1
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0, abs_of_nonneg (hL_range n ω').1]
        exact mul_le_of_le_one_left (hL_range n ω').1 h1
      have hfun : (fun ω'' ↦ indA ω'' * L n ω'') =
          (fun ω'' ↦ (indA ω'' - I_seq n ω'') * L n ω'') +
            (fun ω'' ↦ I_seq n ω'' * L n ω'') := by
        ext ω''; simp only [Pi.add_apply]; ring
      rw [hfun]; exact condExp_add hm1 hm2 (ℱ n)
    filter_upwards [ae_all_iff.mpr hadd_ae, hdiff_lim, hI_L_lim] with ω heq hd hi
    have hlim_zero : indA ω * (1 - ∫ x, g x ∂(gaussianKernel (altCLTVar X ω) : Measure ℝ)) = 0 := by
      by_cases hωA : ω ∈ A
      · have hal : altLimit X ω = 0 := hωA
        have hV0 : altCLTVar X ω = 0 := by rw [altCLTVar_def, hal]; ring
        have hker : (gaussianKernel (altCLTVar X ω) : Measure ℝ) = Measure.dirac 0 := by
          rw [hV0, gaussianKernel_toMeasure, Real.toNNReal_zero, gaussianReal_zero_var]
        rw [hker, integral_dirac, hg0]; ring
      · simp [indA, hωA]
    rw [hlim_zero] at hi
    simpa only [zero_add] using (hd.add hi).congr fun n ↦ (heq n).symm
  have hE_ind_L : Tendsto (fun n : ℕ ↦ ∫ ω, indA ω * L n ω ∂P) atTop (𝓝 0) := by
    have heq (n : ℕ) : ∫ ω, indA ω * L n ω ∂P = ∫ ω, P[fun ω' ↦ indA ω' * L n ω' | ℱ n] ω ∂P :=
      (integral_condExp (ℱ.le n)).symm
    simp_rw [heq]
    have hbd (n : ℕ) : ∀ᵐ ω ∂P, ‖P[fun ω' ↦ indA ω' * L n ω' | ℱ n] ω‖ ≤ (1 : ℝ) := by
      have hm_int : Integrable (fun ω' ↦ indA ω' * L n ω') P :=
        Integrable.mono' (hL_int n) (hindA_amb.aestronglyMeasurable.mul
          (hL_meas n).aestronglyMeasurable) (ae_of_all _ fun ω' ↦ by
            have hind_nn : 0 ≤ indA ω' := (indA_range (A := A) ω').1
            have hind_le : indA ω' ≤ 1 := (indA_range (A := A) ω').2
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hind_nn, abs_of_nonneg (hL_range n ω').1]
            exact mul_le_of_le_one_left (hL_range n ω').1 hind_le)
      filter_upwards [condExp_nonneg (m := ℱ n) (.of_forall fun ω' ↦
          mul_nonneg (indA_range (A := A) ω').1 (hL_range n ω').1),
        condExp_mono (m := ℱ n) hm_int (integrable_const (1 : ℝ)) (.of_forall fun ω' ↦
          (mul_le_of_le_one_left (hL_range n ω').1 (indA_range (A := A) ω').2).trans
            (hL_range n ω').2)] with ω h0 h1
      rw [condExp_const (ℱ.le n) (1 : ℝ)] at h1
      rw [Real.norm_of_nonneg h0]; exact h1
    rw [show (0 : ℝ) = ∫ ω, (0 : ℝ) ∂P by simp]
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (stronglyMeasurable_condExp.mono (ℱ.le n)).aestronglyMeasurable)
      (integrable_const (1 : ℝ)) hbd hindA_L_lim
  have hgt_lim : Tendsto (fun n : ℕ ↦
      P.real (A ∩ {ω | ε / Real.sqrt n < altMartingale X n ω})) atTop (𝓝 0) := by
    have hle_int (n : ℕ) (hn : 1 ≤ n) :
        P.real (A ∩ {ω | ε / Real.sqrt n < altMartingale X n ω}) ≤
          ∫ ω, indA ω * L n ω ∂P := by
      let S_n : Set Ω := A ∩ {ω | ε / Real.sqrt n < altMartingale X n ω}
      have hS_n : MeasurableSet S_n :=
        hA.inter ((measurable_altMartingale h.measurable_X n) measurableSet_Ioi)
      have hS_ind : Integrable (S_n.indicator (fun _ ↦ (1 : ℝ))) P :=
        (integrable_const (1 : ℝ)).indicator hS_n
      have hm_int : Integrable (fun ω ↦ indA ω * L n ω) P :=
        Integrable.mono' (hL_int n) (hindA_amb.aestronglyMeasurable.mul
          (hL_meas n).aestronglyMeasurable) (ae_of_all _ fun ω ↦ by
            have hind_nn : 0 ≤ indA ω := (indA_range (A := A) ω).1
            have hind_le : indA ω ≤ 1 := (indA_range (A := A) ω).2
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hind_nn, abs_of_nonneg (hL_range n ω).1]
            exact mul_le_of_le_one_left (hL_range n ω).1 hind_le)
      calc P.real S_n
          = ∫ ω, S_n.indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
            rw [integral_indicator hS_n, setIntegral_const, smul_eq_mul, mul_one]
        _ ≤ ∫ ω, indA ω * L n ω ∂P := by
            refine integral_mono hS_ind hm_int fun ω ↦ ?_
            by_cases hmem : ω ∈ S_n
            · rcases hmem with ⟨hωA, hgt⟩
              have hal : altLimit X ω = 0 := hωA
              have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
              have hY_gt : ε < Y n ω := by
                dsimp only [Y]; rw [hal, sub_zero]
                exact ((div_lt_iff₀ hsqn_pos).mp hgt).trans_eq (mul_comm _ _)
              have hL1 : L n ω = 1 := by dsimp only [L]; rw [hg_zero hY_gt, sub_zero]
              rw [Set.indicator_of_mem (Set.mem_inter hωA hgt),
                show indA ω = 1 by simp [indA, hωA], hL1, mul_one]
            · simp only [Set.indicator_of_notMem hmem]
              exact mul_nonneg (indA_range (A := A) ω).1 (hL_range n ω).1
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      ((eventually_ge_atTop 1).mono fun n hn ↦ hle_int n hn) hE_ind_L
  have hle_sum (n : ℕ) : P.real A ≤
      P.real {ω | altMartingale X n ω ≤ ε / Real.sqrt n} +
        P.real (A ∩ {ω | ε / Real.sqrt n < altMartingale X n ω}) := by
    let B_n : Set Ω := {ω | altMartingale X n ω ≤ ε / Real.sqrt n}
    let C_n : Set Ω := A ∩ {ω | ε / Real.sqrt n < altMartingale X n ω}
    have hsub : A ⊆ B_n ∪ C_n := fun ω hω ↦ by
      by_cases hle : altMartingale X n ω ≤ ε / Real.sqrt n
      · exact Or.inl hle
      · exact Or.inr ⟨hω, lt_of_not_ge hle⟩
    exact (measureReal_mono hsub).trans (measureReal_union_le B_n C_n)
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hev1 : ∀ᶠ n : ℕ in atTop,
      P.real {ω | altMartingale X n ω ≤ ε / Real.sqrt n} ≤ 9 * Real.sqrt ε + δ / 2 :=
    h.eventually_prob_altMartingale_le_div_sqrt_le hε (by linarith)
  have hev2 : ∀ᶠ n : ℕ in atTop,
      P.real (A ∩ {ω | ε / Real.sqrt n < altMartingale X n ω}) ≤ δ / 2 :=
    (hgt_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 2))).mono fun _ hlt ↦
      hlt.le
  obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
  linarith [hle_sum n]

/-- **Theorem `thm:main-alternating` (iii)** (right endpoint `a = 1`, `main.tex`,
lines 938--940): `ℙ(M_∞^{\mathrm{alt}} = 1) = 0`. -/
theorem prob_altLimit_eq_one_zero (h : IsAlternatingSegmentERRW X P) :
    P.real {ω | altLimit X ω = 1} = 0 := by
  have heq : P {ω | altLimit X ω = 1} =
      P {ω | altLimit (fun i m ω' ↦ -X i m ω') ω = 0} := by
    refine measure_congr ?_
    filter_upwards [h.altLimit_neg_ae] with ω hneg
    simp only [hneg]
    exact ⟨fun h1 ↦ by linarith, fun h0 ↦ by linarith⟩
  simpa [Measure.real, heq] using h.neg.prob_altLimit_eq_zero_zero

/-- **Theorem `thm:main-alternating` (iii)** (`main.tex`, line 775):
`ℙ(M_∞^{\mathrm{alt}} = a) = 0` for every `a : ℝ` (and in particular every `a ∈ [0, 1]`). -/
theorem prob_altLimit_eq_zero (h : IsAlternatingSegmentERRW X P) (a : ℝ) :
    P.real {ω | altLimit X ω = a} = 0 := by
  by_cases h0 : a = 0
  · subst h0; exact h.prob_altLimit_eq_zero_zero
  · by_cases h1 : a = 1
    · subst h1; exact h.prob_altLimit_eq_one_zero
    · by_cases ha : a ∈ Set.Ioo 0 1
      · exact h.prob_altLimit_eq_zero_of_mem_Ioo ha
      · have hnull : {ω | altLimit X ω = a} = ∅ := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro hω
          have hlo := hω ▸ altLimit_nonneg X ω
          have hhi := hω ▸ altLimit_le_one X ω
          exact ha ⟨lt_of_le_of_ne hlo (Ne.symm h0), lt_of_le_of_ne hhi h1⟩
        simp [hnull]

/-- `ℝ≥0∞`-valued non-atomicity: `P {ω | altLimit X ω = a} = 0` for every `a : ℝ`. -/
theorem measure_altLimit_eq_zero (h : IsAlternatingSegmentERRW X P) (a : ℝ) :
    P {ω | altLimit X ω = a} = 0 := by
  have hreal := h.prob_altLimit_eq_zero a
  rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hreal
  rcases hreal with h0 | htop
  · exact h0
  · exact absurd htop (measure_ne_top P _)

/-- **Theorem `thm:main-alternating` (iii)** (`main.tex`, line 775):
`M_∞^{\mathrm{alt}}` is not deterministic (`¬ ∃ c : ℝ, altLimit X =ᵐ[P] fun _ ↦ c`). -/
theorem not_ae_eq_const_altLimit (h : IsAlternatingSegmentERRW X P) :
    ¬ ∃ c : ℝ, altLimit X =ᵐ[P] fun _ ↦ c := by
  rintro ⟨c, hc⟩
  have h1 : P {ω | altLimit X ω = c} = 1 :=
    (mem_ae_iff_prob_eq_one ((measurable_altLimit h.measurable_X) (measurableSet_singleton c))).mp
      hc
  have h0 : P {ω | altLimit X ω = c} = 0 := h.measure_altLimit_eq_zero c
  rw [h0] at h1; exact zero_ne_one h1

/-- Combined **Theorem `thm:main-alternating`** (`main.tex`, lines 759--777):
(i) `(M_n^{\mathrm{alt}})` is a bounded `[0, 1]`-valued martingale converging a.s. to `altLimit X`,
and `|N_n - M_∞^{\mathrm{alt}}| → 0` a.s.;
(ii) `√n (M_n^{\mathrm{alt}} - M_∞^{\mathrm{alt}}) → 𝒩(0, (1 / 2) M_∞^{\mathrm{alt}}
(1 - M_∞^{\mathrm{alt}}))` a.s. conditionally along `(𝒢_n)`, and
`√n (N_n - M_∞^{\mathrm{alt}})` converges in distribution to the rescaled Gaussian mixture
`gaussianMixture P (fun ω ↦ 2 * altLimit X ω * (1 - altLimit X ω))` (repairing the missing
factor of `4` in `main.tex`, lines 771--774);
(iii) `ℙ(M_∞^{\mathrm{alt}} = a) = 0` for all `a ∈ [0, 1]` and `M_∞^{\mathrm{alt}}` is not a.s.
constant. -/
theorem altWalkersMain (h : IsAlternatingSegmentERRW X P) :
    (Martingale (altMartingale X) (proportionSubfiltration X h.measurable_X) P ∧
      (∀ n ω, 0 ≤ altMartingale X n ω ∧ altMartingale X n ω ≤ 1) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ altMartingale X n ω) atTop (𝓝 (altLimit X ω))) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ |leftProportion X n ω - altLimit X ω|) atTop (𝓝 0))) ∧
    (AlmostSureCondConverges P (fun n ↦ proportionFiltration X h.measurable_X n)
        (proportionFiltration X h.measurable_X).le
        (fun n ω ↦ Real.sqrt n * (altMartingale X n ω - altLimit X ω))
        (fun ω ↦ gaussianKernel ((1 / 2 : ℝ) * altLimit X ω * (1 - altLimit X ω))) ∧
      @TendstoInDistribution ℕ ℝ ℝ (fun _ ↦ Ω) (fun _ ↦ mΩ) _ _ _ _
        (fun n ω ↦ Real.sqrt n * (leftProportion X n ω - altLimit X ω))
        atTop id (fun _ ↦ P) _
        (gaussianMixture P (fun ω ↦ 2 * altLimit X ω * (1 - altLimit X ω)))
        (isProbabilityMeasure_gaussianMixture P
          (((measurable_const.mul (measurable_altLimit h.measurable_X)).mul
            (measurable_const.sub (measurable_altLimit h.measurable_X))).aemeasurable))) ∧
    ((∀ a ∈ Set.Icc (0 : ℝ) 1, P.real {ω | altLimit X ω = a} = 0) ∧
      ¬ ∃ c : ℝ, altLimit X =ᵐ[P] fun _ ↦ c) :=
  ⟨h.altWalkersMartingaleMain,
    ⟨h.altWalkersCLT_proportionFiltration,
      h.tendstoInDistribution_sqrt_mul_leftProportion_sub_altLimit⟩,
    ⟨fun a _ ↦ h.prob_altLimit_eq_zero a, h.not_ae_eq_const_altLimit⟩⟩

end IsAlternatingSegmentERRW

/-! ### Unconditional Canonical Specializations on `(multiCoord, alternatingSegmentMeasure)` -/

/-- Unconditional canonical non-atomicity: `ℙ(M_∞^{\mathrm{alt}} = a) = 0` for all `a : ℝ`
under `alternatingSegmentMeasure` (`thm:main-alternating` (iii)). -/
theorem prob_altLimit_eq_zero_canonical (a : ℝ) :
    alternatingSegmentMeasure.real {ω | altLimit multiCoord ω = a} = 0 :=
  isAlternatingSegmentERRW_canonical.prob_altLimit_eq_zero a

/-- Unconditional canonical non-degeneracy: `altLimit multiCoord` is not a.s. constant under
`alternatingSegmentMeasure` (`thm:main-alternating` (iii)). -/
theorem not_ae_eq_const_altLimit_canonical :
    ¬ ∃ c : ℝ, altLimit multiCoord =ᵐ[alternatingSegmentMeasure] fun _ ↦ c :=
  isAlternatingSegmentERRW_canonical.not_ae_eq_const_altLimit

/-- Unconditional combined **Theorem `thm:main-alternating`** on
`(multiCoord, alternatingSegmentMeasure)`. -/
theorem altWalkersMain_canonical :
    (Martingale (altMartingale (multiCoord (K := 2)))
        (proportionSubfiltration (multiCoord (K := 2)) measurable_multiCoord)
        alternatingSegmentMeasure ∧
      (∀ n ω, 0 ≤ altMartingale multiCoord n ω ∧ altMartingale multiCoord n ω ≤ 1) ∧
      (∀ᵐ ω ∂alternatingSegmentMeasure,
        Tendsto (fun n ↦ altMartingale multiCoord n ω) atTop (𝓝 (altLimit multiCoord ω))) ∧
      (∀ᵐ ω ∂alternatingSegmentMeasure,
        Tendsto (fun n ↦ |leftProportion multiCoord n ω - altLimit multiCoord ω|) atTop (𝓝 0))) ∧
    (AlmostSureCondConverges alternatingSegmentMeasure
        (fun n ↦ proportionFiltration (multiCoord (K := 2)) measurable_multiCoord n)
        (proportionFiltration (multiCoord (K := 2)) measurable_multiCoord).le
        (fun n ω ↦ Real.sqrt n * (altMartingale multiCoord n ω - altLimit multiCoord ω))
        (fun ω ↦ gaussianKernel
          ((1 / 2 : ℝ) * altLimit multiCoord ω * (1 - altLimit multiCoord ω))) ∧
      @TendstoInDistribution ℕ ℝ ℝ (fun _ ↦ MultiPathSpace 2) (fun _ ↦ inferInstance) _ _ _ _
        (fun n ω ↦ Real.sqrt n * (leftProportion multiCoord n ω - altLimit multiCoord ω))
        atTop id (fun _ ↦ alternatingSegmentMeasure) _
        (gaussianMixture alternatingSegmentMeasure
          (fun ω ↦ 2 * altLimit multiCoord ω * (1 - altLimit multiCoord ω)))
        (isProbabilityMeasure_gaussianMixture alternatingSegmentMeasure
          (((measurable_const.mul (measurable_altLimit measurable_multiCoord)).mul
            (measurable_const.sub (measurable_altLimit measurable_multiCoord))).aemeasurable))) ∧
    ((∀ a ∈ Set.Icc (0 : ℝ) 1,
        alternatingSegmentMeasure.real {ω | altLimit multiCoord ω = a} = 0) ∧
      ¬ ∃ c : ℝ, altLimit multiCoord =ᵐ[alternatingSegmentMeasure] fun _ ↦ c) :=
  isAlternatingSegmentERRW_canonical.altWalkersMain

/-! ### Open Conjectures (`conj:two_pl_urn_limit`, `conj:limit_rand_atoms`,
    `conj:two_pl_urn_limit_rand`) -/

/-- **Conjecture `conj:two_pl_urn_limit`** (`main.tex`, lines 779--783):
for two alternating LERRW walkers on `P_3 = {-1, 0, 1}`, the limit proportion
`M_∞^{\mathrm{alt}} ∈ [0, 1]` has a probability density function with respect to Lebesgue measure
restricted to `[0, 1]`, and its distribution is not a `betaMeasure α β` for any `α, β > 0`. -/
def ConjectureTwoPlUrnLimitAlt : Prop :=
  HasPDF (altLimit (multiCoord (K := 2))) alternatingSegmentMeasure
    (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
  ∀ α β : ℝ, 0 < α → 0 < β →
    alternatingSegmentMeasure.map (altLimit (multiCoord (K := 2))) ≠ betaMeasure α β

/-- **Conjecture `conj:limit_rand_atoms`** (`main.tex`, lines 1546--1549):
the analogues of `thm:main-alternating` (ii) and (iii) (almost sure conditional CLT for
`√n (M_n^{\mathrm{rd}} - M_∞^{\mathrm{rd}})` along the proportion filtration and no atoms
`ℙ(M_∞^{\mathrm{rd}} = a) = 0` for `a ∈ [0, 1]`) hold for random walker selection. -/
def ConjectureLimitRandAtoms : Prop :=
  AlmostSureCondConverges randomSegmentMeasure
    (fun n ↦ proportionFiltration (multiCoord (K := 2)) measurable_multiCoord n)
    (proportionFiltration (multiCoord (K := 2)) measurable_multiCoord).le
    (fun n ω ↦ Real.sqrt n * (randMartingale multiCoord n ω - randLimit multiCoord ω))
    (fun ω ↦ gaussianKernel
      ((1 / 2 : ℝ) * randLimit multiCoord ω * (1 - randLimit multiCoord ω))) ∧
  (∀ a ∈ Set.Icc (0 : ℝ) 1,
    randomSegmentMeasure.real {ω | randLimit multiCoord ω = a} = 0) ∧
  ¬ ∃ c : ℝ, randLimit multiCoord =ᵐ[randomSegmentMeasure] fun _ ↦ c

/-- **Conjecture `conj:two_pl_urn_limit_rand`** (`main.tex`, lines 1558--1563):
for two LERRW walkers with random walker selection on `P_3`, the limit proportion
`M_∞^{\mathrm{rd}} ∈ [0, 1]` has a Lebesgue density on `[0, 1]`, is not Beta-distributed, and has
a different law from `M_∞^{\mathrm{alt}}`. -/
def ConjectureTwoPlUrnLimitRand : Prop :=
  HasPDF (randLimit (multiCoord (K := 2))) randomSegmentMeasure
    (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
  (∀ α β : ℝ, 0 < α → 0 < β →
    randomSegmentMeasure.map (randLimit (multiCoord (K := 2))) ≠ betaMeasure α β) ∧
  randomSegmentMeasure.map (randLimit (multiCoord (K := 2))) ≠
    alternatingSegmentMeasure.map (altLimit (multiCoord (K := 2)))

/-! ### Compiling Counterexample Witnesses for Source Discrepancies -/

/-- **Discrepancy 1 counterexample** (`main.tex`, lines 771--774): on the canonical alternating
two-walker LERRW `(multiCoord, alternatingSegmentMeasure)`, `√n (N_n - M_∞^{\mathrm{alt}})` does
not converge in distribution to `gaussianMixture alternatingSegmentMeasure
(fun ω ↦ (1 / 2) * altLimit multiCoord ω * (1 - altLimit multiCoord ω))`, because the true weak
limit has variance `2 * altLimit multiCoord ω * (1 - altLimit multiCoord ω)` and
`0 < altLimit multiCoord * (1 - altLimit multiCoord)` almost everywhere by non-atomicity at
`0` and `1`. -/
theorem not_tendstoInDistribution_sqrt_mul_leftProportion_sub_altLimit_half_canonical :
    let V : MultiPathSpace 2 → ℝ := fun ω ↦
      (1 / 2 : ℝ) * altLimit multiCoord ω * (1 - altLimit multiCoord ω)
    ¬ @TendstoInDistribution ℕ ℝ ℝ (fun _ ↦ MultiPathSpace 2) (fun _ ↦ inferInstance) _ _ _ _
      (fun n ω ↦ Real.sqrt n * (leftProportion multiCoord n ω - altLimit multiCoord ω))
      atTop id (fun _ ↦ alternatingSegmentMeasure) _
      (gaussianMixture alternatingSegmentMeasure V)
      (isProbabilityMeasure_gaussianMixture alternatingSegmentMeasure
        (((measurable_const.mul (measurable_altLimit measurable_multiCoord)).mul
          (measurable_const.sub (measurable_altLimit measurable_multiCoord))).aemeasurable)) := by
  intro V hfalse
  let P := alternatingSegmentMeasure
  let V2 : MultiPathSpace 2 → ℝ := fun ω ↦
    2 * altLimit multiCoord ω * (1 - altLimit multiCoord ω)
  have hV_ae : AEMeasurable V P :=
    ((measurable_const.mul (measurable_altLimit measurable_multiCoord)).mul
      (measurable_const.sub (measurable_altLimit measurable_multiCoord))).aemeasurable
  have hV2_ae : AEMeasurable V2 P :=
    ((measurable_const.mul (measurable_altLimit measurable_multiCoord)).mul
      (measurable_const.sub (measurable_altLimit measurable_multiCoord))).aemeasurable
  have _ : IsProbabilityMeasure (gaussianMixture P V) :=
    isProbabilityMeasure_gaussianMixture P hV_ae
  have _ : IsProbabilityMeasure (gaussianMixture P V2) :=
    isProbabilityMeasure_gaussianMixture P hV2_ae
  have hlaw_eq : gaussianMixture P V2 = gaussianMixture P V := by
    simpa [Measure.map_id] using tendstoInDistribution_unique
      (fun (n : ℕ) ω ↦ Real.sqrt n * (leftProportion multiCoord n ω - altLimit multiCoord ω))
      tendstoInDistribution_sqrt_mul_leftProportion_sub_altLimit_canonical hfalse
  have hcf := congrArg (fun μ : Measure ℝ ↦ (charFun μ 1).re) hlaw_eq
  rw [charFun_gaussianMixture P hV2_ae 1, charFun_gaussianMixture P hV_ae 1] at hcf
  let c2 : MultiPathSpace 2 → ℂ := fun ω ↦
    Complex.exp (-(((V2 ω).toNNReal : ℂ) * (1 : ℝ) ^ 2 / 2))
  let c1 : MultiPathSpace 2 → ℂ := fun ω ↦
    Complex.exp (-(((V ω).toNNReal : ℂ) * (1 : ℝ) ^ 2 / 2))
  let f2 : MultiPathSpace 2 → ℝ := fun ω ↦ Real.exp (-(V2 ω / 2))
  let f1 : MultiPathSpace 2 → ℝ := fun ω ↦ Real.exp (-(V ω / 2))
  have hV2_nn : ∀ ω, 0 ≤ V2 ω := fun ω ↦
    mul_nonneg (mul_nonneg (by norm_num) (altLimit_nonneg _ _))
      (sub_nonneg.mpr (altLimit_le_one _ _))
  have hV_nn : ∀ ω, 0 ≤ V ω := fun ω ↦
    mul_nonneg (mul_nonneg (by norm_num) (altLimit_nonneg _ _))
      (sub_nonneg.mpr (altLimit_le_one _ _))
  have hc2_re : ∀ ω, (c2 ω).re = f2 ω := fun ω ↦ by
    have hcast : ((Real.toNNReal (V2 ω) : ℝ≥0) : ℂ) = (V2 ω : ℂ) := by
      exact_mod_cast Real.coe_toNNReal (V2 ω) (hV2_nn ω)
    change (Complex.exp (-(((V2 ω).toNNReal : ℂ) * ((1 : ℝ) : ℂ) ^ 2 / 2))).re = f2 ω
    rw [hcast, show -(((V2 ω : ℂ) * ((1 : ℝ) : ℂ) ^ 2 / 2)) = (((-(V2 ω / 2) : ℝ) : ℂ)) by
      push_cast; ring, Complex.exp_ofReal_re]
  have hc1_re : ∀ ω, (c1 ω).re = f1 ω := fun ω ↦ by
    have hcast : ((Real.toNNReal (V ω) : ℝ≥0) : ℂ) = (V ω : ℂ) := by
      exact_mod_cast Real.coe_toNNReal (V ω) (hV_nn ω)
    change (Complex.exp (-(((V ω).toNNReal : ℂ) * ((1 : ℝ) : ℂ) ^ 2 / 2))).re = f1 ω
    rw [hcast, show -(((V ω : ℂ) * ((1 : ℝ) : ℂ) ^ 2 / 2)) = (((-(V ω / 2) : ℝ) : ℂ)) by
      push_cast; ring, Complex.exp_ofReal_re]
  have hint_c2 : Integrable c2 P :=
    IsAlternatingSegmentERRW.integrable_real_neg_half_mul_var
      ((measurable_const.mul (measurable_altLimit measurable_multiCoord)).mul
        (measurable_const.sub (measurable_altLimit measurable_multiCoord))) hV2_nn
  have hint_c1 : Integrable c1 P :=
    IsAlternatingSegmentERRW.integrable_real_neg_half_mul_var
      ((measurable_const.mul (measurable_altLimit measurable_multiCoord)).mul
        (measurable_const.sub (measurable_altLimit measurable_multiCoord))) hV_nn
  have hre2 := Complex.reCLM.integral_comp_comm hint_c2
  have hre1 := Complex.reCLM.integral_comp_comm hint_c1
  simp only [Complex.reCLM_apply] at hre2 hre1
  have hf2_eq_fun : f2 = fun ω ↦ (c2 ω).re := (funext hc2_re).symm
  have hf1_eq_fun : f1 = fun ω ↦ (c1 ω).re := (funext hc1_re).symm
  have hf2_int : Integrable f2 P := by
    rw [hf2_eq_fun]; exact Complex.reCLM.integrable_comp hint_c2
  have hf1_int : Integrable f1 P := by
    rw [hf1_eq_fun]; exact Complex.reCLM.integrable_comp hint_c1
  have hint_eq : ∫ ω, f2 ω ∂P = ∫ ω, f1 ω ∂P := by
    rw [hf2_eq_fun, hf1_eq_fun]
    exact hre2.trans (hcf.trans hre1.symm)
  have hle_pt : ∀ ω, f2 ω ≤ f1 ω := fun ω ↦ by
    refine Real.exp_le_exp.mpr ?_
    have hprod : 0 ≤ altLimit multiCoord ω * (1 - altLimit multiCoord ω) :=
      mul_nonneg (altLimit_nonneg _ _) (sub_nonneg.mpr (altLimit_le_one _ _))
    dsimp only [V2, V]; linarith
  have hae_eq : f2 =ᵐ[P] f1 :=
    (integral_eq_iff_of_ae_le hf2_int hf1_int (ae_of_all _ hle_pt)).mp hint_eq
  have hae_ne0 : ∀ᵐ ω ∂P, altLimit multiCoord ω ≠ 0 :=
    ae_iff.mpr <| by
      simpa [Set.compl_ofPred] using isAlternatingSegmentERRW_canonical.measure_altLimit_eq_zero 0
  have hae_ne1 : ∀ᵐ ω ∂P, altLimit multiCoord ω ≠ 1 :=
    ae_iff.mpr <| by
      simpa [Set.compl_ofPred] using isAlternatingSegmentERRW_canonical.measure_altLimit_eq_zero 1
  have hfalse_ae : ∀ᵐ ω ∂P, False := by
    filter_upwards [hae_eq, hae_ne0, hae_ne1] with ω hfeq h0 h1
    have hpos : 0 < altLimit multiCoord ω * (1 - altLimit multiCoord ω) := by
      have hlo := lt_of_le_of_ne (altLimit_nonneg _ _) (Ne.symm h0)
      have hhi := lt_of_le_of_ne (altLimit_le_one _ _) h1
      exact mul_pos hlo (sub_pos.mpr hhi)
    have hexp_eq : -(V2 ω / 2) = -(V ω / 2) := Real.exp_injective hfeq
    dsimp only [V2, V] at hexp_eq
    linarith
  obtain ⟨ω, hω⟩ := hfalse_ae.exists
  exact hω

/-- **Discrepancy 2 counterexample** (`main.tex`, lines 1508--1509 and 1518):
for `ρ = [.w1Left, .w1Right] ∈ excursionPaths 1` with `isOuterLeft ρ = true`, the paper's proof
claims the last walker to return comes from `-1` for `p_1, p_2, p_4` and fails for `p_3`, whereas
under the paper's definitions `extendPath 2 ρ = p_3(ρ)` returns from `-1` last (`true`) and
`extendPath 3 ρ = p_4(ρ)` returns from `+1` last (`false`). -/
theorem extendPath_isOuterLeft_swap_witness :
    let ρ : List SegmentStep := [.w1Left, .w1Right]
    ρ ∈ excursionPaths 1 ∧
    isOuterLeft ρ = true ∧
    isOuterLeft (extendPath 2 ρ) = true ∧
    isOuterLeft (extendPath 3 ρ) = false := by
  intro ρ
  have hρ : ρ ∈ excursionPaths 1 := by simp only [mem_excursionPaths]; decide
  refine ⟨hρ, by decide, ?_, ?_⟩
  · rw [isOuterLeft_extendPath hρ 2]; decide
  · exact isOuterLeft_extendPath hρ 3

end Papers.arxiv_2311_08796

end
