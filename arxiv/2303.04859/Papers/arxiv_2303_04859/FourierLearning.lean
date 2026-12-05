module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Heidari, Wojciech Szpankowski,
   "Agnostic PAC Learning of k-juntas Using L2-Polynomial Regression", arXiv:2303.04859 (v1),
   https://arxiv.org/abs/2303.04859v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04859.MMSEAndSign

import PaperLib.Probability.EmpiricalProcess.Generalization
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Fourier-Based Agnostic PAC Learning of k-Juntas (Theorem 2)

Formalization of the Boolean Fourier learning framework, local discrepancies with sharp
repairs, Algorithm 2 (`alg:fourier`), and Theorem 2 (`thm:Fourier PAC`) of `arXiv:2303.04859v1`:
1. **Fact 1 (`fact:Fourier`)**: `fact_boolean_fourier`, `fourierCoeff_eq_div_two_pow`.
2. **Lemma 1 (`lem:Fourier estimation err`)**: `lem_fourier_estimation_err_literal_false`
   (counterexample to `1/(2n)`) and sharp `2/n` repair `lem_fourier_estimation_err`.
3. **Lemma 4 (`lem:Fourier and loss`)**: `lem_fourier_and_loss`, `lem_fourier_and_loss_pos`.
4. **Lemma 5 (`lem:Fourier framework`)**: `abs_stochFourierJunta_le_one`,
   `lem_fourier_framework_literal_false` (missing `2^d`), and `lem_fourier_framework`.
5. **Corollary 2 (`cor:popt Fourier`)**: `two_pow_mul_cubeLpNorm_one_stochFourierJunta_eq`,
   `cor_popt_fourier_literal_false` (missing `2^d`), and `cor_popt_fourier`.
6. **Algorithm 2 & Theorem 2**: `IsAlgFourierOutput`, `exists_algFourierOutput`, `algFourierOutput`,
   `cubeLpNorm_two_stochFourierJunta_sub_empFourierJunta`, `thm_fourier_pac_sharp`,
   `thm_fourier_pac`.

## Source correspondence & formalization notes

- `FourierOrth.tex:12-18` (`fact:Fourier`), `49-71` (`lem:Fourier estimation err`), `78-106`
  (`alg:fourier`, `thm:Fourier PAC`).
- `Fourier_Proof.tex:5-21` (`lem:Fourier and loss`), `25-31` & `Proofs/proof_lem_norm2fourier.tex`
  (`lem:Fourier framework`), `34-40` (`cor:popt Fourier`), `42-89` (`thm:Fourier PAC`).
- See `Papers/arxiv_2303_04859/README.md` (`## Formalization Notes`) for local discrepancies in
  `FourierOrth.tex:52`, `Fourier_Proof.tex:28`, and `Fourier_Proof.tex:38`.
-/

public section
noncomputable section

namespace Papers.arxiv_2303_04859

open MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory Papers.arxiv_2303_04859

local notation "σ" => CommunicationComplexity.boolSign
local notation "Ω[" ι "]" => (ι → Bool)

/-! ### 1. Fact 1: Boolean Fourier Expansion -/

section FactOne

/-- Boolean Walsh–Fourier inversion formula on the discrete hypercube. -/
theorem fact_boolean_fourier {d : ℕ} (f : Ω[Fin d] → ℝ) (x : Ω[Fin d]) :
    f x = ∑ S : Finset (Fin d), BooleanFunction.fourierCoeff f S * BooleanFunction.walshChar S x :=
  BooleanFunction.fourier_inversion f x

/-- Explicit sum representation of the Walsh–Fourier coefficient on `Ω[Fin d]`. -/
theorem fourierCoeff_eq_div_two_pow {d : ℕ} (f : Ω[Fin d] → ℝ) (S : Finset (Fin d)) :
    BooleanFunction.fourierCoeff f S =
      (∑ x : Ω[Fin d], f x * BooleanFunction.walshChar S x) / (2 : ℝ) ^ d := by
  rw [BooleanFunction.fourierCoeff_def, BooleanFunction.cubeInner_def,
    BooleanFunction.cubeExpect_def, Fintype.card_fin]
  congr 1
  exact Finset.sum_congr (by ext x; simp [@Finset.mem_univ _ Pi.instFintype]) fun _ _ ↦ rfl

end FactOne

/-! ### 2. Lemma 1: Fourier Coefficient Estimation Error -/

section LemmaOne

private lemma measurable_snd_mul_walshChar {d : ℕ} (S : Finset (Fin d)) :
    Measurable (fun p : Ω[Fin d] × ℝ ↦ p.2 * BooleanFunction.walshChar S p.1) :=
  measurable_snd.mul ((Measurable.of_discrete (f := BooleanFunction.walshChar S)).comp
    measurable_fst)

private lemma integrable_snd_mul_walshChar {d : ℕ} (D : Measure (Ω[Fin d] × ℝ))
    [IsProbabilityMeasure D] (hD : IsBoolLabel D) (S : Finset (Fin d)) :
    Integrable (fun p : Ω[Fin d] × ℝ ↦ p.2 * BooleanFunction.walshChar S p.1) D := by
  refine (integrable_const (1 : ℝ)).mono' (measurable_snd_mul_walshChar S).aestronglyMeasurable ?_
  filter_upwards [hD.abs_ae_eq_one] with p hp
  rw [Real.norm_eq_abs, abs_mul, hp, BooleanFunction.abs_walshChar, mul_one]

private lemma measurable_empFourierCoeff {d n : ℕ} (S : Finset (Fin d)) :
    Measurable (fun sample : Fin n → Ω[Fin d] × ℝ ↦ empFourierCoeff sample S) := by
  rw [show (fun sample : Fin n → Ω[Fin d] × ℝ ↦ empFourierCoeff sample S) =
      fun sample ↦ (1 / (2 : ℝ) ^ d) * ((n : ℝ)⁻¹ *
        ∑ i : Fin n, (sample i).2 * BooleanFunction.walshChar S (sample i).1) from
    funext fun sample ↦ empFourierCoeff_def sample S]
  exact measurable_const.mul (measurable_const.mul (Finset.measurable_sum Finset.univ
    fun i _ ↦ (measurable_snd_mul_walshChar S).comp (measurable_pi_apply i)))

private lemma isBoolLabel_dirac {d : ℕ} (x : Ω[Fin d]) {y : ℝ} (hy : y = 1 ∨ y = -1) :
    IsBoolLabel (Measure.dirac (x, y)) := by
  rw [isBoolLabel_iff, ae_iff]
  have hs : MeasurableSet {p : Ω[Fin d] × ℝ | ¬ (p.2 = 1 ∨ p.2 = -1)} :=
    ((measurableSet_eq_fun measurable_snd measurable_const).union
      (measurableSet_eq_fun measurable_snd measurable_const)).compl
  rw [Measure.dirac_apply' _ hs, Set.indicator_apply]
  rcases hy with rfl | rfl <;> simp

/-- Counterexample: the literal estimation-error bound with factor `1 / (2 * n)` inside the
square root is false on `d = 1, n = 1, m = 1, δ = 1/2`. -/
theorem lem_fourier_estimation_err_literal_false :
    ¬ (∀ {d n m : ℕ}, 0 < n → 0 < m →
      ∀ (D : Measure (Ω[Fin d] × ℝ)) [IsProbabilityMeasure D], IsBoolLabel D →
      ∀ (S : Fin m → Finset (Fin d)) {δ : ℝ}, 0 < δ → δ < 1 →
        1 - δ ≤ (Measure.pi fun _ : Fin n ↦ D).real {sample | ∀ j : Fin m,
          |empFourierCoeff sample (S j) - stochFourierCoeff D (S j)| ≤
            (1 / (2 : ℝ) ^ d) * √((1 / (2 * (n : ℝ))) * Real.log (2 * (m : ℝ) / δ))}) := by
  intro hfalse
  let x0 : Ω[Fin 1] := fun _ ↦ true
  let D : Measure (Ω[Fin 1] × ℝ) := ((1 : ℝ≥0∞) / 2) • Measure.dirac (x0, (1 : ℝ)) +
    ((1 : ℝ≥0∞) / 2) • Measure.dirac (x0, (-1 : ℝ))
  have hprob : IsProbabilityMeasure D := ⟨by
    dsimp [D]
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one, ENNReal.add_halves]⟩
  have hbool : IsBoolLabel D := by
    rw [isBoolLabel_iff, ae_iff]
    have hs : MeasurableSet {p : Ω[Fin 1] × ℝ | ¬ (p.2 = 1 ∨ p.2 = -1)} :=
      ((measurableSet_eq_fun measurable_snd measurable_const).union
        (measurableSet_eq_fun measurable_snd measurable_const)).compl
    dsimp [D]
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hs, Set.indicator_apply, Set.mem_ofPred_eq]
    norm_num
  let S : Fin 1 → Finset (Fin 1) := fun _ ↦ ∅
  have hspec := hfalse (d := 1) (n := 1) (m := 1) one_pos one_pos D hbool S
    (δ := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hstoch0 : stochFourierCoeff D ∅ = 0 := by
    let φ : Ω[Fin 1] × ℝ → ℝ := fun p ↦ p.2 * BooleanFunction.walshChar ∅ p.1
    have hφ := (measurable_snd_mul_walshChar (d := 1) ∅).stronglyMeasurable
    have hc : ((1 : ℝ≥0∞) / 2) ≠ ⊤ := ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)
    have hint : ∫ p : Ω[Fin 1] × ℝ, φ p ∂D = 0 := by
      dsimp [D]
      rw [integral_add_measure ((integrable_dirac' hφ (by simp)).smul_measure hc)
          ((integrable_dirac' hφ (by simp)).smul_measure hc),
        integral_smul_measure, integral_smul_measure,
        integral_dirac' φ _ hφ, integral_dirac' φ _ hφ]
      simp [φ]
    rw [stochFourierCoeff_def]; change (1 / (2 : ℝ) ^ 1) * ∫ p, φ p ∂D = 0; rw [hint, mul_zero]
  have hrad_lt : (1 / (2 : ℝ) ^ 1) * √((1 / (2 * (1 : ℝ))) * Real.log (2 * (1 : ℝ) / (1 / 2))) <
      1 / 2 := by
    have hlog2 : Real.log 2 < 1 := by
      have h1 := Real.log_lt_log zero_lt_two
        (lt_trans (by norm_num : (2 : ℝ) < 2.7182818283) Real.exp_one_gt_d9)
      rwa [Real.log_exp] at h1
    rw [show (1 / (2 * (1 : ℝ))) * Real.log (2 * (1 : ℝ) / (1 / 2)) = Real.log 2 from by
      rw [show (2 * (1 : ℝ)) / (1 / 2) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring]
    have hsqrt_lt : √(Real.log 2) < 1 := (Real.sqrt_lt' (by norm_num)).mpr (by simpa using hlog2)
    nlinarith
  let Pn : Measure (Fin 1 → Ω[Fin 1] × ℝ) := Measure.pi fun _ : Fin 1 ↦ D
  have hgood_ae : ∀ᵐ sample ∂Pn, (sample 0).2 = 1 ∨ (sample 0).2 = -1 :=
    ae_of_ae_map (measurable_pi_apply 0).aemeasurable
      ((measurePreserving_eval (fun _ : Fin 1 ↦ D) 0).map_eq.symm ▸ isBoolLabel_iff.mp hbool)
  have hsub : {sample : Fin 1 → Ω[Fin 1] × ℝ | ∀ j : Fin 1,
      |empFourierCoeff sample (S j) - stochFourierCoeff D (S j)| ≤
        (1 / (2 : ℝ) ^ 1) * √((1 / (2 * (1 : ℝ))) * Real.log (2 * (1 : ℝ) / (1 / 2)))} ⊆
      {sample : Fin 1 → Ω[Fin 1] × ℝ | ¬ ((sample 0).2 = 1 ∨ (sample 0).2 = -1)} := by
    intro sample hsample hlab
    have h0 := hsample 0
    have hemp : empFourierCoeff sample (S 0) = (sample 0).2 / 2 := by
      rw [empFourierCoeff_def]; simp [S]; ring
    have habs : |empFourierCoeff sample (S 0) - stochFourierCoeff D (S 0)| = 1 / 2 := by
      change |empFourierCoeff sample ∅ - stochFourierCoeff D ∅| = 1 / 2
      rw [hemp, hstoch0, sub_zero, abs_div]
      rcases hlab with h | h <;> rw [h] <;> norm_num
    linarith [habs, hrad_lt]
  have hzero : Pn.real {sample | ¬ ((sample 0).2 = 1 ∨ (sample 0).2 = -1)} = 0 := by
    rw [Measure.real_def, ae_iff.mp hgood_ae, ENNReal.toReal_zero]
  linarith [(measureReal_mono hsub (μ := Pn)).trans_eq hzero]

/-- Repaired Lemma 1: simultaneous uniform concentration of `m` empirical Fourier coefficients
around their stochastic values with the sharp `2 / n` Hoeffding variance factor. -/
theorem lem_fourier_estimation_err {d n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (D : Measure (Ω[Fin d] × ℝ)) [IsProbabilityMeasure D] (hD : IsBoolLabel D)
    (S : Fin m → Finset (Fin d)) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ D).real {sample : Fin n → Ω[Fin d] × ℝ |
      ∀ j : Fin m, |empFourierCoeff sample (S j) - stochFourierCoeff D (S j)| ≤
        (1 / (2 : ℝ) ^ d) * √((2 / (n : ℝ)) * Real.log (2 * (m : ℝ) / δ))} := by
  let Pn : Measure (Fin n → Ω[Fin d] × ℝ) := Measure.pi fun _ : Fin n ↦ D
  let t : ℝ := (1 / (2 : ℝ) ^ d) * √((2 / (n : ℝ)) * Real.log (2 * (m : ℝ) / δ))
  let φ : Fin m → Ω[Fin d] × ℝ → ℝ := fun j p ↦ p.2 * BooleanFunction.walshChar (S j) p.1
  let Bad : Fin m → Set (Fin n → Ω[Fin d] × ℝ) := fun j ↦
    {sample | t < |empFourierCoeff sample (S j) - stochFourierCoeff D (S j)|}
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hBad_meas : ∀ j, MeasurableSet (Bad j) := fun j ↦ measurableSet_lt measurable_const
    (continuous_abs.measurable.comp ((measurable_empFourierCoeff (S j)).sub measurable_const))
  have hBad_le : ∀ j : Fin m, Pn.real (Bad j) ≤ δ / m := fun j ↦ by
    have hbdd : ∀ᵐ p ∂D, φ j p ∈ Set.Icc (-1 : ℝ) 1 := by
      filter_upwards [isBoolLabel_iff.mp hD] with p hp
      refine Set.mem_Icc.mpr (abs_le.mp ?_)
      dsimp [φ]; rw [abs_mul, BooleanFunction.abs_walshChar, mul_one]
      rcases hp with h | h <;> rw [h] <;> norm_num
    have hhoef := measureReal_abs_empiricalExpectation_sub_integral_le_ge_hoeffding (P := D) hn
      (measurable_snd_mul_walshChar (S j)) (a := (-1 : ℝ)) (b := (1 : ℝ)) (by norm_num) hbdd
      (δ := δ / m) (div_pos hδ hm_pos) (div_le_one_of_le₀ (hδ1.trans hm_ge1) hm_pos.le)
    have hrad_eq : (1 - (-1 : ℝ)) * √(Real.log (2 / (δ / (m : ℝ))) / (2 * (n : ℝ))) =
        √((2 / (n : ℝ)) * Real.log (2 * (m : ℝ) / δ)) := by
      rw [show (1 - (-1 : ℝ)) = √4 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num,
          show 2 / (δ / (m : ℝ)) = 2 * (m : ℝ) / δ by field_simp [hδ.ne', hm_pos.ne'],
          ← Real.sqrt_mul (by norm_num)]
      congr 1; ring
    have hscale : ∀ s : Fin n → Ω[Fin d] × ℝ,
        |empFourierCoeff s (S j) - stochFourierCoeff D (S j)| =
          (1 / (2 : ℝ) ^ d) * |empiricalExpectation s (φ j) - ∫ p, φ j p ∂D| := fun s ↦ by
      have h1 : empFourierCoeff s (S j) - stochFourierCoeff D (S j) =
          (1 / (2 : ℝ) ^ d) * (empiricalExpectation s (φ j) - ∫ p, φ j p ∂D) := by
        rw [empFourierCoeff_def, stochFourierCoeff_def, empiricalExpectation_def, Fintype.card_fin]
        change (1 / (2 : ℝ) ^ d) * ((n : ℝ)⁻¹ * ∑ i : Fin n, φ j (s i)) -
          (1 / (2 : ℝ) ^ d) * ∫ p, φ j p ∂D = _
        ring
      rw [h1, abs_mul, abs_of_nonneg (by positivity)]
    have heq_set : {sample : Fin n → Ω[Fin d] × ℝ |
        |empiricalExpectation sample (φ j) - ∫ p, φ j p ∂D| ≤
          (1 - (-1 : ℝ)) * √(Real.log (2 / (δ / (m : ℝ))) / (2 * (n : ℝ)))} = (Bad j)ᶜ := by
      ext sample
      simp only [Bad, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, hrad_eq, hscale]
      have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ d := by positivity
      exact ⟨fun h ↦ mul_le_mul_of_nonneg_left h hpos.le, fun h ↦ le_of_mul_le_mul_left h hpos⟩
    rw [heq_set, measureReal_compl (hBad_meas j), probReal_univ] at hhoef
    linarith
  have hUnion_le : Pn.real (⋃ j : Fin m, Bad j) ≤ δ :=
    (measureReal_iUnion_fintype_le Bad).trans <|
      (Finset.sum_le_sum fun j _ ↦ hBad_le j).trans_eq <| by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hm_pos.ne']
  have hcompl : (⋃ j : Fin m, Bad j)ᶜ = {sample : Fin n → Ω[Fin d] × ℝ | ∀ j : Fin m,
      |empFourierCoeff sample (S j) - stochFourierCoeff D (S j)| ≤ t} := by
    ext sample; simp [Bad]
  rw [← hcompl, measureReal_compl (MeasurableSet.iUnion hBad_meas), probReal_univ]
  linarith

end LemmaOne

/-! ### 3. Lemma 4: 0-1 Loss in the Fourier Domain -/

section LemmaFour

/-- Lemma 4: exact representation of 0-1 generalization loss of any Boolean-valued predictor
`g : Ω[Fin d] → {-1, 1}` in terms of stochastic and uniform Boolean Fourier coefficients. -/
theorem lem_fourier_and_loss {d : ℕ} (D : Measure (Ω[Fin d] × ℝ)) [IsProbabilityMeasure D]
    (hD : IsBoolLabel D) {g : Ω[Fin d] → ℝ} (hg : BooleanFunction.IsBoolValued g) :
    zeroOneLoss D g = 1 / 2 - (1 / 2 : ℝ) * (2 : ℝ) ^ d *
      ∑ S : Finset (Fin d), stochFourierCoeff D S * BooleanFunction.fourierCoeff g S := by
  rw [(eq_error_and_inner_prod D hD Measurable.of_discrete
    (isBoolFunc_iff_isBoolValued.mpr hg)).1, l2Inner_def]
  have hpt : (fun p : Ω[Fin d] × ℝ ↦ p.2 * (g ∘ Prod.fst) p) =
      fun p ↦ ∑ S : Finset (Fin d),
        BooleanFunction.fourierCoeff g S * (p.2 * BooleanFunction.walshChar S p.1) := by
    ext p; dsimp only [Function.comp_apply]
    rw [fact_boolean_fourier g p.1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ ↦ by ring
  have hint : ∀ S ∈ (Finset.univ : Finset (Finset (Fin d))),
      Integrable (fun p : Ω[Fin d] × ℝ ↦
        BooleanFunction.fourierCoeff g S * (p.2 * BooleanFunction.walshChar S p.1)) D := fun S _ ↦
    (integrable_snd_mul_walshChar D hD S).const_mul _
  rw [hpt, integral_finsetSum _ hint]
  have hsum :
      (∑ S : Finset (Fin d), ∫ p : Ω[Fin d] × ℝ,
          BooleanFunction.fourierCoeff g S * (p.2 * BooleanFunction.walshChar S p.1) ∂D) =
        (2 : ℝ) ^ d * ∑ S : Finset (Fin d),
          stochFourierCoeff D S * BooleanFunction.fourierCoeff g S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [integral_const_mul, stochFourierCoeff_def]
    have h2 : (2 : ℝ) ^ d ≠ 0 := by positivity
    field_simp [h2]
  rw [hsum]; ring

/-- Positive-dimension form (`1 ≤ d`) of `lem_fourier_and_loss` with `(2 : ℝ) ^ (d - 1)`. -/
theorem lem_fourier_and_loss_pos {d : ℕ} (hd : 1 ≤ d) (D : Measure (Ω[Fin d] × ℝ))
    [IsProbabilityMeasure D] (hD : IsBoolLabel D) {g : Ω[Fin d] → ℝ}
    (hg : BooleanFunction.IsBoolValued g) :
    zeroOneLoss D g = 1 / 2 - (2 : ℝ) ^ (d - 1) *
      ∑ S : Finset (Fin d), stochFourierCoeff D S * BooleanFunction.fourierCoeff g S := by
  have hpow : (1 / 2 : ℝ) * (2 : ℝ) ^ d = (2 : ℝ) ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
    ring
  rw [lem_fourier_and_loss D hD hg, hpow]

end LemmaFour

/-! ### 4. Lemma 5: Fourier Framework Bound (Counterexample & Repair) -/

section LemmaFive

private lemma sum_powerset_walshChar_mul {d : ℕ} (J : Finset (Fin d)) (y x : Ω[Fin d]) :
    ∑ S ∈ J.powerset, BooleanFunction.walshChar S y * BooleanFunction.walshChar S x =
      if restrictJ J y = restrictJ J x then (2 : ℝ) ^ J.card else 0 := by
  have hterm :
      ∑ S ∈ J.powerset, BooleanFunction.walshChar S y * BooleanFunction.walshChar S x =
        ∏ j ∈ J, (1 + σ (y j) * σ (x j)) := by
    rw [Finset.prod_one_add]
    exact Finset.sum_congr rfl fun S _ ↦ by
      simp_rw [BooleanFunction.walshChar_def, Finset.prod_mul_distrib]
  rw [hterm]
  split_ifs with heq
  · have h2 : ∀ j ∈ J, (1 + σ (y j) * σ (x j)) = (2 : ℝ) := fun j hj ↦ by
      have hxy : y j = x j := by simpa [restrictJ_apply] using congrFun heq ⟨j, hj⟩
      rw [hxy, CommunicationComplexity.boolSign_mul_self]; norm_num
    rw [Finset.prod_congr rfl h2, Finset.prod_const]
  · have hne : ∃ j ∈ J, y j ≠ x j := by
      by_contra! hall
      exact heq (funext fun j ↦ by simp only [restrictJ_apply]; exact hall j.1 j.2)
    obtain ⟨j, hjJ, hj_ne⟩ := hne
    refine Finset.prod_eq_zero hjJ ?_
    cases hy : y j <;> cases hx : x j <;>
      first
      | exact absurd (hy.trans hx.symm) hj_ne
      | norm_num [CommunicationComplexity.boolSign_false, CommunicationComplexity.boolSign_true]

private lemma stochFourierJunta_eq_integral_kernel {d : ℕ} (D : Measure (Ω[Fin d] × ℝ))
    [IsProbabilityMeasure D] (hD : IsBoolLabel D) (J : Finset (Fin d)) (x : Ω[Fin d]) :
    stochFourierJunta D J x =
      ((2 : ℝ) ^ J.card / (2 : ℝ) ^ d) *
        ∫ p : Ω[Fin d] × ℝ, (if restrictJ J p.1 = restrictJ J x then p.2 else 0) ∂D := by
  rw [stochFourierJunta_def]
  simp_rw [stochFourierCoeff_def]
  have hint : ∀ S ∈ J.powerset, Integrable (fun p : Ω[Fin d] × ℝ ↦
      ((1 / (2 : ℝ) ^ d) * BooleanFunction.walshChar S x) *
        (p.2 * BooleanFunction.walshChar S p.1)) D := fun S _ ↦
    (integrable_snd_mul_walshChar D hD S).const_mul _
  have h1 :
      (∑ S ∈ J.powerset, ((1 / (2 : ℝ) ^ d) *
          ∫ p : Ω[Fin d] × ℝ, p.2 * BooleanFunction.walshChar S p.1 ∂D) *
          BooleanFunction.walshChar S x) =
        ∑ S ∈ J.powerset, ∫ p : Ω[Fin d] × ℝ,
          ((1 / (2 : ℝ) ^ d) * BooleanFunction.walshChar S x) *
            (p.2 * BooleanFunction.walshChar S p.1) ∂D :=
    Finset.sum_congr rfl fun S _ ↦ by rw [integral_const_mul]; ring
  rw [h1, ← integral_finsetSum _ hint]
  have hpt :
      (fun p : Ω[Fin d] × ℝ ↦ ∑ S ∈ J.powerset,
          ((1 / (2 : ℝ) ^ d) * BooleanFunction.walshChar S x) *
            (p.2 * BooleanFunction.walshChar S p.1)) =
        fun p : Ω[Fin d] × ℝ ↦ ((2 : ℝ) ^ J.card / (2 : ℝ) ^ d) *
          (if restrictJ J p.1 = restrictJ J x then p.2 else 0) := by
    ext p
    have hsum :
        (∑ S ∈ J.powerset, ((1 / (2 : ℝ) ^ d) * BooleanFunction.walshChar S x) *
            (p.2 * BooleanFunction.walshChar S p.1)) =
          (1 / (2 : ℝ) ^ d) * p.2 *
            ∑ S ∈ J.powerset, BooleanFunction.walshChar S p.1 * BooleanFunction.walshChar S x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S _ ↦ by ring
    rw [hsum, sum_powerset_walshChar_mul]
    split_ifs <;> ring
  rw [hpt, integral_const_mul]

/-- Uniform pointwise bound `|stochFourierJunta D J x| ≤ 1` for every subset `J`. -/
lemma abs_stochFourierJunta_le_one {d : ℕ} (D : Measure (Ω[Fin d] × ℝ))
    [IsProbabilityMeasure D] (hD : IsBoolLabel D) (J : Finset (Fin d)) (x : Ω[Fin d]) :
    |stochFourierJunta D J x| ≤ 1 := by
  rw [stochFourierJunta_eq_integral_kernel D hD J x, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ J.card / (2 : ℝ) ^ d)]
  have hm : Measurable (fun p : Ω[Fin d] × ℝ ↦
      if restrictJ J p.1 = restrictJ J x then p.2 else 0) :=
    Measurable.ite (((measurable_restrictJ J).comp measurable_fst)
      (measurableSet_singleton (restrictJ J x))) measurable_snd measurable_const
  have hint : Integrable (fun p : Ω[Fin d] × ℝ ↦
      if restrictJ J p.1 = restrictJ J x then p.2 else 0) D := by
    refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [hD.abs_ae_eq_one] with p hp
    rw [Real.norm_eq_abs]; split_ifs <;> [exact hp.le; norm_num]
  have habs_int : |∫ p : Ω[Fin d] × ℝ,
      (if restrictJ J p.1 = restrictJ J x then p.2 else 0) ∂D| ≤ 1 := by
    calc |∫ p : Ω[Fin d] × ℝ, (if restrictJ J p.1 = restrictJ J x then p.2 else 0) ∂D|
        ≤ ∫ p : Ω[Fin d] × ℝ, |if restrictJ J p.1 = restrictJ J x then p.2 else 0| ∂D := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun p : Ω[Fin d] × ℝ ↦ if restrictJ J p.1 = restrictJ J x then p.2 else 0)
      _ ≤ ∫ _ : Ω[Fin d] × ℝ, (1 : ℝ) ∂D := by
          refine integral_mono_ae hint.abs (integrable_const (1 : ℝ)) ?_
          filter_upwards [hD.abs_ae_eq_one] with p hp
          split_ifs <;> [exact hp.le; norm_num]
      _ = 1 := by simp
  have hpow : (2 : ℝ) ^ J.card / (2 : ℝ) ^ d ≤ 1 :=
    (div_le_one (by positivity)).mpr <| pow_le_pow_right₀ (by norm_num)
      ((Finset.card_le_univ J).trans_eq (Fintype.card_fin d))
  calc ((2 : ℝ) ^ J.card / (2 : ℝ) ^ d) *
        |∫ p : Ω[Fin d] × ℝ, (if restrictJ J p.1 = restrictJ J x then p.2 else 0) ∂D|
      ≤ ((2 : ℝ) ^ J.card / (2 : ℝ) ^ d) * 1 := mul_le_mul_of_nonneg_left habs_int (by positivity)
    _ ≤ 1 := by linarith

/-- Counterexample: the literal main-text statement of Lemma 5 without the `2 ^ d`
scaling factor on `cubeLpNorm 1` and inside `U_poly` is false (`d = 3, J = ∅`). -/
theorem lem_fourier_framework_literal_false :
    ¬ (∀ {d : ℕ} (D : Measure (Ω[Fin d] × ℝ)) [IsProbabilityMeasure D], IsBoolLabel D →
      ∀ (J : Finset (Fin d)) (hJ : Ω[Fin d] → ℝ),
        BooleanFunction.DependsOnlyOn J hJ →
          zeroOneLoss D (fun x ↦ signPred (hJ x)) ≤
            (1 / 2 : ℝ) * (1 - BooleanFunction.cubeLpNorm 1 (stochFourierJunta D J)) +
              U_poly (BooleanFunction.cubeLpNorm 2 (fun x ↦ stochFourierJunta D J x - hJ x))) := by
  intro hfalse
  let x0 : Ω[Fin 3] := fun _ ↦ true
  let D : Measure (Ω[Fin 3] × ℝ) := Measure.dirac (x0, (1 : ℝ))
  let hJ : Ω[Fin 3] → ℝ := fun _ ↦ -1 / 8
  have hspec := hfalse D (isBoolLabel_dirac x0 (Or.inl rfl)) ∅ hJ (fun _ _ _ ↦ rfl)
  have hloss : zeroOneLoss D (fun x ↦ signPred (hJ x)) = 1 := by
    rw [zeroOneLoss_def, Measure.real_def]
    simp [D, hJ, signPred_of_neg (by norm_num : (-1 / 8 : ℝ) < 0),
      Measure.dirac_apply' _ (measurableSet_ne_pred measurable_const),
      Set.indicator_of_mem (by norm_num : (x0, (1 : ℝ)) ∈ {p : Ω[Fin 3] × ℝ | ¬p.2 = -1})]
  have hcoeff : stochFourierCoeff D (∅ : Finset (Fin 3)) = 1 / 8 := by
    let φ : Ω[Fin 3] × ℝ → ℝ := fun p ↦ p.2 * BooleanFunction.walshChar ∅ p.1
    rw [stochFourierCoeff_def]; change (1 / (2 : ℝ) ^ 3) * ∫ p, φ p ∂D = 1 / 8
    dsimp [D]; rw [integral_dirac' φ _ (measurable_snd_mul_walshChar ∅).stronglyMeasurable]
    simp [φ]; norm_num
  have hfJ : stochFourierJunta D ∅ = fun _ ↦ (1 / 8 : ℝ) := by
    ext x; rw [stochFourierJunta_def]; simp [hcoeff]
  have hnorm1 : BooleanFunction.cubeLpNorm 1 (stochFourierJunta D ∅) = 1 / 8 := by
    rw [hfJ, BooleanFunction.cubeLpNorm_const zero_lt_one]; norm_num
  have hnorm2 : BooleanFunction.cubeLpNorm 2 (fun x ↦ stochFourierJunta D ∅ x - hJ x) = 1 / 4 := by
    rw [show (fun x : Ω[Fin 3] ↦ stochFourierJunta D ∅ x - hJ x) = fun _ ↦ (1 / 4 : ℝ) from
        funext fun _ ↦ by rw [hfJ]; dsimp [hJ]; norm_num,
      BooleanFunction.cubeLpNorm_const zero_lt_two]
    norm_num
  rw [hloss, hnorm1, hnorm2, U_poly_apply] at hspec; norm_num at hspec

private lemma fourierCoeff_finset_walsh_sum {d : ℕ} (c : Finset (Fin d) → ℝ)
    (J S : Finset (Fin d)) :
    BooleanFunction.fourierCoeff
        (fun x ↦ ∑ T ∈ J.powerset, c T * BooleanFunction.walshChar T x) S =
      if S ∈ J.powerset then c S else 0 := by
  classical
  rw [BooleanFunction.fourierCoeff_sum]
  simp_rw [BooleanFunction.fourierCoeff_smul, BooleanFunction.fourierCoeff_walshChar]
  split_ifs with hS
  · rw [Finset.sum_eq_single S (fun T _ hTS ↦ by simp [hTS]) (fun hm ↦ absurd hS hm)]; simp
  · exact Finset.sum_eq_zero fun T hT ↦ by simp [show T ≠ S from fun h ↦ hS (h ▸ hT)]

private lemma u_poly_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : U_poly x ≤ U_poly y := by
  rw [U_poly_apply, U_poly_apply]
  linarith [pow_le_pow_left₀ hx hxy 2, pow_le_pow_left₀ hx hxy 3]

private lemma mul_u_poly_le {c x : ℝ} (hc : 1 ≤ c) (hx : 0 ≤ x) :
    c * U_poly x ≤ U_poly (c * x) := by
  rw [U_poly_apply, U_poly_apply]
  have hc2 : c ≤ c ^ 2 := by nlinarith
  have hc3 : c ≤ c ^ 3 := by nlinarith [pow_nonneg (by linarith : 0 ≤ c) 2]
  have h1 : c * x ^ 3 ≤ (c * x) ^ 3 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right hc3 (pow_nonneg hx 3)
  have h2 : c * x ^ 2 ≤ (c * x) ^ 2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right hc2 (sq_nonneg x)
  linarith

/-- Repaired Lemma 5 (`Proofs/proof_lem_norm2fourier.tex:9-61`): Fourier framework bound with
the `2 ^ d` normalization on both `cubeLpNorm 1 (stochFourierJunta D J)` and the `L2` error
inside `U_poly`. -/
theorem lem_fourier_framework {d : ℕ} (D : Measure (Ω[Fin d] × ℝ)) [IsProbabilityMeasure D]
    (hD : IsBoolLabel D) (J : Finset (Fin d)) {hJ : Ω[Fin d] → ℝ}
    (hhJ : BooleanFunction.DependsOnlyOn J hJ) :
    zeroOneLoss D (fun x ↦ signPred (hJ x)) ≤
      (1 / 2 : ℝ) * (1 - (2 : ℝ) ^ d * BooleanFunction.cubeLpNorm 1 (stochFourierJunta D J)) +
        U_poly ((2 : ℝ) ^ d * BooleanFunction.cubeLpNorm 2
          (fun x ↦ stochFourierJunta D J x - hJ x)) := by
  let fJ : Ω[Fin d] → ℝ := stochFourierJunta D J
  let g : Ω[Fin d] → ℝ := fun x ↦ signPred (hJ x)
  have hg_bool : BooleanFunction.IsBoolValued g := fun x ↦ signPred_eq_one_or_neg_one (hJ x)
  have hg_dep : BooleanFunction.DependsOnlyOn J g := fun _ _ hxy ↦ by dsimp [g]; rw [hhJ hxy]
  have hinner_eq :
      (∑ S : Finset (Fin d), stochFourierCoeff D S * BooleanFunction.fourierCoeff g S) =
        BooleanFunction.cubeInner fJ g := by
    rw [BooleanFunction.plancherel]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hfc : BooleanFunction.fourierCoeff fJ S =
        if S ∈ J.powerset then stochFourierCoeff D S else 0 := by
      rw [show fJ = fun x ↦ ∑ T ∈ J.powerset, stochFourierCoeff D T * BooleanFunction.walshChar T x
        from funext fun x ↦ stochFourierJunta_def D J x]
      exact fourierCoeff_finset_walsh_sum _ J S
    rw [hfc]; split_ifs with hS
    · rfl
    · simp [BooleanFunction.dependsOnlyOn_iff_fourierCoeff_eq_zero.mp hg_dep S
        (mt Finset.mem_powerset.mpr hS)]
  have hloss_inner : zeroOneLoss D g =
      1 / 2 - (1 / 2 : ℝ) * (2 : ℝ) ^ d * BooleanFunction.cubeInner fJ g := by
    rw [lem_fourier_and_loss D hD hg_bool, hinner_eq]
  have hpol : BooleanFunction.cubeLpNorm 2 (fun x ↦ fJ x - g x) ^ 2 =
      BooleanFunction.cubeLpNorm 2 fJ ^ 2 + 1 - 2 * BooleanFunction.cubeInner fJ g := by
    rw [BooleanFunction.cubeLpNorm_two_sq, BooleanFunction.cubeLpNorm_two_sq,
      BooleanFunction.cubeInner_def, show (fun x : Ω[Fin d] ↦ (fJ x - g x) ^ 2) =
        fun x ↦ (fJ x ^ 2 + 1) - 2 * (fJ x * g x) from funext fun x ↦ by
        dsimp [g]; rw [sub_sq, signPred_sq]; ring,
      BooleanFunction.cubeExpect_sub, BooleanFunction.cubeExpect_add,
      BooleanFunction.cubeExpect_const, BooleanFunction.cubeExpect_smul]
  let ε : ℝ := BooleanFunction.cubeLpNorm 2 (fun x ↦ fJ x - hJ x)
  let r : ℝ := BooleanFunction.cubeLpNorm 2 (fun x ↦ hJ x - g x)
  have hε_nn : 0 ≤ ε := BooleanFunction.cubeLpNorm_nonneg 2 _
  have hmink : BooleanFunction.cubeLpNorm 2 (fun x ↦ fJ x - g x) ≤ ε + r := by
    rw [show (fun x : Ω[Fin d] ↦ fJ x - g x) = (fun x ↦ fJ x - hJ x) + (fun x ↦ hJ x - g x)
      from funext fun _ ↦ (sub_add_sub_cancel _ _ _).symm]
    exact BooleanFunction.cubeLpNorm_add_le (by norm_num : (1 : ℝ) ≤ 2) _ _
  have hmink_sq : BooleanFunction.cubeLpNorm 2 (fun x ↦ fJ x - g x) ^ 2 ≤
      ε ^ 2 + r ^ 2 + 2 * ε * r :=
    (pow_le_pow_left₀ (BooleanFunction.cubeLpNorm_nonneg 2 _) hmink 2).trans_eq (by ring)
  have hr_sq : r ^ 2 = 1 + BooleanFunction.cubeLpNorm 2 hJ ^ 2 -
      2 * BooleanFunction.cubeLpNorm 1 hJ := by
    dsimp [r]
    rw [BooleanFunction.cubeLpNorm_two_sq, BooleanFunction.cubeLpNorm_two_sq,
      BooleanFunction.cubeLpNorm_one, show (fun x : Ω[Fin d] ↦ (hJ x - g x) ^ 2) =
        fun x ↦ (1 + hJ x ^ 2) - 2 * |hJ x| from funext fun x ↦ by
        dsimp [g]; rw [sub_sq, signPred_sq, mul_assoc, mul_signPred]; ring,
      BooleanFunction.cubeExpect_sub, BooleanFunction.cubeExpect_add,
      BooleanFunction.cubeExpect_const, BooleanFunction.cubeExpect_smul]
  have hf_l2_le_one : BooleanFunction.cubeLpNorm 2 fJ ≤ 1 := by
    have hsq : BooleanFunction.cubeLpNorm 2 fJ ^ 2 ≤ 1 := by
      rw [BooleanFunction.cubeLpNorm_two_sq]
      refine (BooleanFunction.cubeExpect_mono fun x ↦ ?_).trans_eq
        (BooleanFunction.cubeExpect_const 1)
      rw [← sq_abs]; nlinarith [abs_nonneg (fJ x), abs_stochFourierJunta_le_one D hD J x]
    exact (Real.sqrt_sq (BooleanFunction.cubeLpNorm_nonneg 2 fJ)).symm.trans_le
      (Real.sqrt_le_one.mpr hsq)
  have hf_sq_le_l1 : BooleanFunction.cubeLpNorm 2 fJ ^ 2 ≤ BooleanFunction.cubeLpNorm 1 fJ := by
    rw [BooleanFunction.cubeLpNorm_two_sq, BooleanFunction.cubeLpNorm_one]
    refine BooleanFunction.cubeExpect_mono fun x ↦ ?_
    rw [← sq_abs]; nlinarith [abs_nonneg (fJ x), abs_stochFourierJunta_le_one D hD J x]
  have hl1_diff : BooleanFunction.cubeLpNorm 1 fJ - BooleanFunction.cubeLpNorm 1 hJ ≤ ε := by
    have hdiff : BooleanFunction.cubeLpNorm 1 fJ - BooleanFunction.cubeLpNorm 1 hJ ≤
        BooleanFunction.cubeLpNorm 1 (fun x ↦ fJ x - hJ x) := by
      rw [BooleanFunction.cubeLpNorm_one, BooleanFunction.cubeLpNorm_one,
        BooleanFunction.cubeLpNorm_one, ← BooleanFunction.cubeExpect_sub]
      exact BooleanFunction.cubeExpect_mono fun x ↦ abs_sub_abs_le_abs_sub (fJ x) (hJ x)
    exact hdiff.trans (BooleanFunction.cubeLpNorm_mono zero_lt_one (by norm_num) _)
  have hh_le : BooleanFunction.cubeLpNorm 2 hJ ≤ BooleanFunction.cubeLpNorm 2 fJ + ε := by
    have hneg : BooleanFunction.cubeLpNorm 2 (fun x ↦ hJ x - fJ x) = ε := by
      dsimp [ε]; simp only [BooleanFunction.cubeLpNorm_def]; congr 2; ext x; rw [abs_sub_comm]
    conv_lhs =>
      rw [show hJ = fJ + (fun x ↦ hJ x - fJ x) from funext fun _ ↦ (add_sub_cancel _ _).symm]
    exact (BooleanFunction.cubeLpNorm_add_le (by norm_num : (1 : ℝ) ≤ 2) _ _).trans_eq
      (by rw [hneg])
  let L₁ : ℝ := 1 + 2 * ε ^ 2 + 2 * ε
  let L₂ : ℝ := ε ^ 2 + 2 * ε
  have hh2 := pow_le_pow_left₀ (BooleanFunction.cubeLpNorm_nonneg 2 _) hh_le 2
  have hf_sq1 : BooleanFunction.cubeLpNorm 2 fJ ^ 2 ≤ 1 := by
    nlinarith [BooleanFunction.cubeLpNorm_nonneg 2 fJ, hf_l2_le_one]
  have hr_sq_le : r ^ 2 ≤ L₁ := by
    have h4 : 0 ≤ BooleanFunction.cubeLpNorm 1 fJ := BooleanFunction.cubeLpNorm_nonneg 1 fJ
    have h2 : BooleanFunction.cubeLpNorm 2 hJ ^ 2 ≤
        2 * (BooleanFunction.cubeLpNorm 2 fJ ^ 2 + ε ^ 2) := by
      nlinarith [sq_nonneg (BooleanFunction.cubeLpNorm 2 fJ - ε)]
    dsimp [L₁]; linarith
  have hr_le : r ≤ L₁ := by
    rcases le_or_gt r 1 with hr1 | hr1
    · exact hr1.trans (by dsimp [L₁]; nlinarith [sq_nonneg ε])
    · exact (le_self_pow₀ hr1.le two_ne_zero).trans hr_sq_le
  have hIII : BooleanFunction.cubeLpNorm 2 hJ ^ 2 - BooleanFunction.cubeLpNorm 2 fJ ^ 2 ≤ L₂ := by
    dsimp [L₂]; nlinarith [BooleanFunction.cubeLpNorm_nonneg 2 fJ, hf_l2_le_one]
  have hinner_ge : BooleanFunction.cubeLpNorm 1 fJ - 2 * U_poly ε ≤
      BooleanFunction.cubeInner fJ g := by
    have hr_mul := mul_le_mul_of_nonneg_left hr_le (mul_nonneg zero_le_two hε_nn)
    have halg : 2 * BooleanFunction.cubeLpNorm 1 fJ - 2 * ε - L₂ - ε ^ 2 - 2 * ε * L₁ =
        2 * BooleanFunction.cubeLpNorm 1 fJ - 4 * U_poly ε := by
      dsimp [L₁, L₂]; rw [U_poly_apply]; ring
    linarith
  have h2d_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  calc zeroOneLoss D g
      = 1 / 2 - (1 / 2 : ℝ) * (2 : ℝ) ^ d * BooleanFunction.cubeInner fJ g := hloss_inner
    _ ≤ 1 / 2 - (1 / 2 : ℝ) * (2 : ℝ) ^ d * (BooleanFunction.cubeLpNorm 1 fJ - 2 * U_poly ε) := by
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ d by positivity]
    _ = (1 / 2 : ℝ) * (1 - (2 : ℝ) ^ d * BooleanFunction.cubeLpNorm 1 fJ) +
          (2 : ℝ) ^ d * U_poly ε := by ring
    _ ≤ (1 / 2 : ℝ) * (1 - (2 : ℝ) ^ d * BooleanFunction.cubeLpNorm 1 fJ) +
          U_poly ((2 : ℝ) ^ d * ε) :=
        add_le_add_right (mul_u_poly_le h2d_ge1 hε_nn) _

end LemmaFive

/-! ### 5. Corollary 2: Fourier Characterization of `kJuntaOpt` -/

section CorollaryTwo

private def cubeSplitEquiv {d : ℕ} (J : Finset (Fin d)) :
    Ω[Fin d] ≃ (J → Bool) × (↥(Finset.univ \ J) → Bool) where
  toFun x := (fun j ↦ x j.1, fun j ↦ x j.1)
  invFun uv i :=
    if hi : i ∈ J then uv.1 ⟨i, hi⟩
    else uv.2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
  left_inv x := funext fun i ↦ by dsimp; split_ifs <;> rfl
  right_inv uv := Prod.ext (funext fun ⟨j, hj⟩ ↦ by simp [hj])
    (funext fun ⟨j, hj⟩ ↦ by simp [(Finset.mem_sdiff.mp hj).2])

private lemma sum_cube_factor_restrictJ {d : ℕ} (J : Finset (Fin d)) (φ : (J → Bool) → ℝ) :
    ∑ x : Ω[Fin d], φ (restrictJ J x) = (2 : ℝ) ^ (d - J.card) * ∑ u : (J → Bool), φ u := by
  have h1 : (fun x : Ω[Fin d] ↦ φ (restrictJ J x)) = fun x ↦ φ (cubeSplitEquiv J x).1 :=
    funext fun x ↦ congrArg φ (funext fun j ↦ by rw [restrictJ_apply]; rfl)
  rw [h1, Equiv.sum_comp (cubeSplitEquiv J) (fun uv ↦ φ uv.1), Fintype.sum_prod_type]
  have hcard : Fintype.card (↥(Finset.univ \ J) → Bool) = 2 ^ (d - J.card) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
      Finset.card_sdiff_of_subset (Finset.subset_univ J), Finset.card_univ, Fintype.card_fin]
  simp_rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    ← Finset.mul_sum]

private lemma measurable_abs_projMMSE {d : ℕ} (D : Measure (Ω[Fin d] × ℝ)) (J : Finset (Fin d)) :
    Measurable (fun p : Ω[Fin d] × ℝ ↦ |projMMSE D J p.1|) := by
  rw [show (fun p : Ω[Fin d] × ℝ ↦ |projMMSE D J p.1|) =
      fun p ↦ |mmseFn (projMeasure D J) (restrictJ J p.1)| from funext fun p ↦ by rw [projMMSE_def]]
  exact continuous_abs.measurable.comp
    (((measurable_mmseFn (projMeasure D J)).comp (measurable_restrictJ J)).comp measurable_fst)

/-- Identity connecting the `2^d`-scaled uniform `L1` norm of `stochFourierJunta D J` with the
population `L1` norm of the projected MMSE predictor `projMMSE D J`. -/
lemma two_pow_mul_cubeLpNorm_one_stochFourierJunta_eq {d : ℕ} (D : Measure (Ω[Fin d] × ℝ))
    [IsProbabilityMeasure D] (hD : IsBoolLabel D) (J : Finset (Fin d)) :
    (2 : ℝ) ^ d * BooleanFunction.cubeLpNorm 1 (stochFourierJunta D J) =
      l1Norm D (fun p ↦ projMMSE D J p.1) := by
  have hnorm_sum : (2 : ℝ) ^ d * BooleanFunction.cubeLpNorm 1 (stochFourierJunta D J) =
      ∑ x : Ω[Fin d], |stochFourierJunta D J x| := by
    rw [BooleanFunction.cubeLpNorm_one, BooleanFunction.cubeExpect_def, Fintype.card_fin,
      mul_div_cancel₀ _ (by positivity : (2 : ℝ) ^ d ≠ 0)]
    exact Finset.sum_congr (by ext x; simp [@Finset.mem_univ _ Pi.instFintype]) fun _ _ ↦ rfl
  have hcond : ∀ u : (J → Bool),
      ∫ p : Ω[Fin d] × ℝ, (if restrictJ J p.1 = u then p.2 else 0) ∂D =
        ∫ p : Ω[Fin d] × ℝ, (if restrictJ J p.1 = u then projMMSE D J p.1 else 0) ∂D := fun u ↦ by
    let gu : (J → Bool) → ℝ := fun v ↦ if v = u then 1 else 0
    have hprobJ := isProbabilityMeasure_projMeasure D J
    have hmul := integral_snd_mul_eq_mmseFn_mul (projMeasure D J) (isBoolLabel_projMeasure hD J)
      (g := gu) Measurable.of_discrete (C := 1) fun v ↦ by dsimp [gu]; split_ifs <;> norm_num
    have hm : Measurable (fun p : Ω[Fin d] × ℝ ↦ (restrictJ J p.1, p.2)) :=
      ((measurable_restrictJ J).comp measurable_fst).prodMk measurable_snd
    have hf1 : Measurable (fun p : (J → Bool) × ℝ ↦ p.2 * gu p.1) :=
      measurable_snd.mul ((Measurable.of_discrete (f := gu)).comp measurable_fst)
    have hf2 : Measurable (fun p : (J → Bool) × ℝ ↦
        mmseFn (D.map fun q : Ω[Fin d] × ℝ ↦ (restrictJ J q.1, q.2)) p.1 * gu p.1) :=
      ((measurable_mmseFn _).comp measurable_fst).mul
        ((Measurable.of_discrete (f := gu)).comp measurable_fst)
    rw [projMeasure_def, integral_map hm.aemeasurable hf1.aestronglyMeasurable,
      integral_map hm.aemeasurable hf2.aestronglyMeasurable] at hmul
    simpa [gu, projMMSE_def, projMeasure_def, ite_mul, mul_ite] using hmul
  let φ : (J → Bool) → ℝ := fun u ↦
    |((2 : ℝ) ^ J.card / (2 : ℝ) ^ d) *
      ∫ p : Ω[Fin d] × ℝ, (if restrictJ J p.1 = u then p.2 else 0) ∂D|
  have hpt_abs : (fun x : Ω[Fin d] ↦ |stochFourierJunta D J x|) = fun x ↦ φ (restrictJ J x) :=
    funext fun x ↦ by dsimp [φ]; rw [stochFourierJunta_eq_integral_kernel D hD J x]
  have hpow_cancel : (2 : ℝ) ^ (d - J.card) * ((2 : ℝ) ^ J.card / (2 : ℝ) ^ d) = 1 := by
    have hJ_le : J.card ≤ d := (Finset.card_le_univ J).trans_eq (Fintype.card_fin d)
    rw [mul_div_assoc', ← pow_add, Nat.sub_add_cancel hJ_le, div_self (by positivity)]
  have hsum_u : ∑ u : (J → Bool), (2 : ℝ) ^ (d - J.card) * φ u =
      ∑ u : (J → Bool),
        |∫ p : Ω[Fin d] × ℝ, (if restrictJ J p.1 = u then projMMSE D J p.1 else 0) ∂D| := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    dsimp [φ]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ J.card / (2 : ℝ) ^ d),
      ← mul_assoc, hpow_cancel, one_mul, hcond u]
  have habs_int_u : ∀ u : (J → Bool),
      |∫ p : Ω[Fin d] × ℝ, (if restrictJ J p.1 = u then projMMSE D J p.1 else 0) ∂D| =
        ∫ p : Ω[Fin d] × ℝ, (if restrictJ J p.1 = u then |projMMSE D J p.1| else 0) ∂D := fun u ↦ by
    let c : ℝ := mmseFn (projMeasure D J) u
    rw [show (fun p : Ω[Fin d] × ℝ ↦ if restrictJ J p.1 = u then projMMSE D J p.1 else 0) =
        fun p ↦ c * (if restrictJ J p.1 = u then (1 : ℝ) else 0) from funext fun p ↦ by
          split_ifs with h <;> [rw [projMMSE_def, h]; simp]; dsimp [c]; ring,
      show (fun p : Ω[Fin d] × ℝ ↦ if restrictJ J p.1 = u then |projMMSE D J p.1| else 0) =
        fun p ↦ |c| * (if restrictJ J p.1 = u then (1 : ℝ) else 0) from funext fun p ↦ by
          split_ifs with h <;> [rw [projMMSE_def, h]; simp]; dsimp [c]; ring,
      integral_const_mul, integral_const_mul, abs_mul,
      abs_of_nonneg (integral_nonneg fun p ↦ by split_ifs <;> norm_num)]
  have hint_u : ∀ u ∈ (Finset.univ : Finset (J → Bool)),
      Integrable (fun p : Ω[Fin d] × ℝ ↦
        if restrictJ J p.1 = u then |projMMSE D J p.1| else 0) D := fun u _ ↦ by
    refine (integrable_const (1 : ℝ)).mono' (Measurable.ite
      (((measurable_restrictJ J).comp measurable_fst) (measurableSet_singleton u))
      (measurable_abs_projMMSE D J) measurable_const).aestronglyMeasurable (ae_of_all D fun p ↦ ?_)
    rw [Real.norm_eq_abs]; split_ifs <;> [rw [abs_abs, projMMSE_def]; norm_num]
    exact abs_mmseFn_le_one _ _
  rw [hnorm_sum, hpt_abs, sum_cube_factor_restrictJ, Finset.mul_sum, hsum_u]
  simp_rw [habs_int_u]
  rw [← integral_finsetSum _ hint_u, l1Norm_def]
  congr 1; ext p
  rw [Finset.sum_eq_single (restrictJ J p.1) (fun u _ hu ↦ by simp [hu.symm])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

/-- Counterexample: the literal statement of Corollary 2 without the `2 ^ d` factor
is false (`d = 1, k = 1`). -/
theorem cor_popt_fourier_literal_false :
    ¬ (∀ {d k : ℕ} (hk : k ≤ d),
      ∀ (D : Measure (Ω[Fin d] × ℝ)) [IsProbabilityMeasure D], IsBoolLabel D →
      let Jk := Finset.univ.filter (fun J : Finset (Fin d) ↦ J.card = k)
      kJuntaOpt D k = 1 / 2 - (1 / 2 : ℝ) * Jk.sup' (kSubsets_nonempty hk)
        (fun J ↦ BooleanFunction.cubeLpNorm 1 (stochFourierJunta D J))) := by
  intro hfalse
  let x0 : Ω[Fin 1] := fun _ ↦ true
  let D : Measure (Ω[Fin 1] × ℝ) := Measure.dirac (x0, (1 : ℝ))
  have hbool : IsBoolLabel D := isBoolLabel_dirac x0 (Or.inl rfl)
  have hopt0 : kJuntaOpt D 1 = 0 := by
    refine le_antisymm ?_ ?_
    · refine (kJuntaOpt_le D (const_one_mem_kJuntaSet 1 1)).trans_eq ?_
      rw [zeroOneLoss_def, Measure.real_def]
      simp [D, Measure.dirac_apply' _ (measurableSet_ne_pred measurable_const)]
    · rw [kJuntaOpt_def]
      exact Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ zeroOneLoss_nonneg D _
  have hnorm_le : ∀ J : Finset (Fin 1),
      BooleanFunction.cubeLpNorm 1 (stochFourierJunta D J) ≤ 1 / 2 := fun J ↦ by
    have heq := two_pow_mul_cubeLpNorm_one_stochFourierJunta_eq D hbool J
    have hl1_le : l1Norm D (fun p ↦ projMMSE D J p.1) ≤ 1 := by
      rw [l1Norm_def]
      refine (integral_mono_ae ?_ (integrable_const (1 : ℝ)) (ae_of_all D fun p ↦ ?_)).trans_eq
        (by simp)
      · exact (integrable_const (1 : ℝ)).mono' (measurable_abs_projMMSE D J).aestronglyMeasurable
          (ae_of_all D fun p ↦ by
            rw [Real.norm_eq_abs, abs_abs, projMMSE_def]; exact abs_mmseFn_le_one _ _)
      · rw [projMMSE_def]; exact abs_mmseFn_le_one _ _
    linarith
  have hspec := hfalse (d := 1) (k := 1) le_rfl D hbool
  dsimp only at hspec; rw [hopt0] at hspec
  have hsup_le := Finset.sup'_le (kSubsets_nonempty (le_rfl : 1 ≤ 1))
    (fun J : Finset (Fin 1) ↦ BooleanFunction.cubeLpNorm 1 (stochFourierJunta D J))
    fun J _ ↦ hnorm_le J
  linarith

/-- Repaired Corollary 2: exact characterization of `kJuntaOpt D k` via `2^d`-scaled `L1` norms of
stochastic Fourier projections. -/
theorem cor_popt_fourier {d k : ℕ} (hk : k ≤ d) (D : Measure (Ω[Fin d] × ℝ))
    [IsProbabilityMeasure D] (hD : IsBoolLabel D) :
    let Jk := Finset.univ.filter (fun J : Finset (Fin d) ↦ J.card = k)
    kJuntaOpt D k = 1 / 2 - (1 / 2 : ℝ) * Jk.sup' (kSubsets_nonempty hk)
      (fun J ↦ (2 : ℝ) ^ d * BooleanFunction.cubeLpNorm 1 (stochFourierJunta D J)) := by
  intro Jk
  rw [cor_kjunta_nonbinary hk D hD]
  congr 2
  exact Finset.sup'_congr (kSubsets_nonempty hk) rfl fun J _ ↦
    (two_pow_mul_cubeLpNorm_one_stochFourierJunta_eq D hD J).symm

end CorollaryTwo

/-! ### 6. Algorithm 2 and Theorem 2 (Fourier PAC Learning) -/

section AlgorithmAndTheoremTwo

/-- Output predicate for the stochastic Fourier learning algorithm (`Algorithm 2`): selects a
`k`-element coordinate subset `J` minimizing the empirical 0-1 loss of
`fun x ↦ signPred (empFourierJunta sample J x)` and returns that thresholded predictor. -/
def IsAlgFourierOutput {d n : ℕ} (k : ℕ) (sample : Fin n → Ω[Fin d] × ℝ)
    (g : Ω[Fin d] → ℝ) : Prop :=
  ∃ J : Finset (Fin d), J.card = k ∧
    (∀ J' : Finset (Fin d), J'.card = k →
      empiricalZeroOneLoss sample (fun x ↦ signPred (empFourierJunta sample J x)) ≤
        empiricalZeroOneLoss sample (fun x ↦ signPred (empFourierJunta sample J' x))) ∧
    g = fun x ↦ signPred (empFourierJunta sample J x)

/-- Definitional expansion of `IsAlgFourierOutput`. -/
lemma isAlgFourierOutput_def {d n : ℕ} (k : ℕ) (sample : Fin n → Ω[Fin d] × ℝ)
    (g : Ω[Fin d] → ℝ) :
    IsAlgFourierOutput k sample g =
      (∃ J : Finset (Fin d), J.card = k ∧
        (∀ J' : Finset (Fin d), J'.card = k →
          empiricalZeroOneLoss sample (fun x ↦ signPred (empFourierJunta sample J x)) ≤
            empiricalZeroOneLoss sample (fun x ↦ signPred (empFourierJunta sample J' x))) ∧
        g = fun x ↦ signPred (empFourierJunta sample J x)) := by rfl

/-- Characterization of `IsAlgFourierOutput`. -/
@[simp, grind =] lemma isAlgFourierOutput_iff {d n : ℕ} {k : ℕ}
    {sample : Fin n → Ω[Fin d] × ℝ} {g : Ω[Fin d] → ℝ} :
    IsAlgFourierOutput k sample g ↔
      ∃ J : Finset (Fin d), J.card = k ∧
        (∀ J' : Finset (Fin d), J'.card = k →
          empiricalZeroOneLoss sample (fun x ↦ signPred (empFourierJunta sample J x)) ≤
            empiricalZeroOneLoss sample (fun x ↦ signPred (empFourierJunta sample J' x))) ∧
        g = fun x ↦ signPred (empFourierJunta sample J x) := by
  rw [isAlgFourierOutput_def]

/-- Existence of a valid `IsAlgFourierOutput` predictor whenever `k ≤ d`. -/
theorem exists_algFourierOutput {d k n : ℕ} (hk : k ≤ d) (sample : Fin n → Ω[Fin d] × ℝ) :
    ∃ g : Ω[Fin d] → ℝ, IsAlgFourierOutput k sample g := by
  let Jk := Finset.univ.filter (fun J : Finset (Fin d) ↦ J.card = k)
  obtain ⟨J, hJ_mem, hJ_min⟩ := Finset.exists_mem_eq_inf' (kSubsets_nonempty hk)
    (fun J' ↦ empiricalZeroOneLoss sample (fun x ↦ signPred (empFourierJunta sample J' x)))
  refine ⟨fun x ↦ signPred (empFourierJunta sample J x),
    isAlgFourierOutput_iff.mpr ⟨J, (Finset.mem_filter.mp hJ_mem).2, fun J' hJ' ↦ ?_, rfl⟩⟩
  rw [← hJ_min]
  exact Finset.inf'_le (s := Jk) _ (Finset.mem_filter.mpr ⟨Finset.mem_univ J', hJ'⟩)

/-- Canonical `IsAlgFourierOutput` selector for `k ≤ d`. -/
def algFourierOutput {d k n : ℕ} (hk : k ≤ d) (sample : Fin n → Ω[Fin d] × ℝ) :
    Ω[Fin d] → ℝ :=
  (exists_algFourierOutput hk sample).choose

/-- `algFourierOutput hk sample` satisfies `IsAlgFourierOutput k sample`. -/
lemma isAlgFourierOutput_algFourierOutput {d k n : ℕ} (hk : k ≤ d)
    (sample : Fin n → Ω[Fin d] × ℝ) :
    IsAlgFourierOutput k sample (algFourierOutput hk sample) :=
  (exists_algFourierOutput hk sample).choose_spec

/-- Every `IsAlgFourierOutput k sample g` belongs to `kJuntaSet d k`. -/
lemma mem_kJuntaSet_of_isAlgFourierOutput {d k n : ℕ} {sample : Fin n → Ω[Fin d] × ℝ}
    {g : Ω[Fin d] → ℝ} (hg : IsAlgFourierOutput k sample g) : g ∈ kJuntaSet d k := by
  obtain ⟨J, hJk, _, rfl⟩ := isAlgFourierOutput_iff.mp hg
  refine mem_kJuntaSet_iff.mpr ⟨fun x ↦ signPred_eq_one_or_neg_one _, J, hJk.le, ?_⟩
  rw [signPred_comp_eq_boolRound]
  exact (dependsOnlyOn_empFourierJunta sample J).boolRound

/-- Parseval identity for the `L2` estimation error between `stochFourierJunta D J` and
`empFourierJunta sample J`. -/
lemma cubeLpNorm_two_stochFourierJunta_sub_empFourierJunta {d n : ℕ}
    (D : Measure (Ω[Fin d] × ℝ)) (sample : Fin n → Ω[Fin d] × ℝ) (J : Finset (Fin d)) :
    BooleanFunction.cubeLpNorm 2
        (fun x ↦ stochFourierJunta D J x - empFourierJunta sample J x) ^ 2 =
      ∑ S ∈ J.powerset, (stochFourierCoeff D S - empFourierCoeff sample S) ^ 2 := by
  rw [BooleanFunction.cubeLpNorm_two_sq, BooleanFunction.parseval]
  have hfc1 : ∀ S, BooleanFunction.fourierCoeff (stochFourierJunta D J) S =
      if S ∈ J.powerset then stochFourierCoeff D S else 0 := fun S ↦ by
    rw [show stochFourierJunta D J = fun x ↦
        ∑ T ∈ J.powerset, stochFourierCoeff D T * BooleanFunction.walshChar T x from
      funext fun x ↦ stochFourierJunta_def D J x]
    exact fourierCoeff_finset_walsh_sum _ J S
  have hfc2 : ∀ S, BooleanFunction.fourierCoeff (empFourierJunta sample J) S =
      if S ∈ J.powerset then empFourierCoeff sample S else 0 := fun S ↦ by
    rw [show empFourierJunta sample J = fun x ↦
        ∑ T ∈ J.powerset, empFourierCoeff sample T * BooleanFunction.walshChar T x from
      funext fun x ↦ empFourierJunta_def sample J x]
    exact fourierCoeff_finset_walsh_sum _ J S
  have hterm : ∀ S : Finset (Fin d),
      BooleanFunction.fourierCoeff
          (fun x ↦ stochFourierJunta D J x - empFourierJunta sample J x) S ^ 2 =
        if S ∈ J.powerset then (stochFourierCoeff D S - empFourierCoeff sample S) ^ 2 else 0 :=
    fun S ↦ by rw [BooleanFunction.fourierCoeff_sub, hfc1 S, hfc2 S]; split_ifs <;> simp
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  exact Finset.sum_congr (Finset.ext fun S ↦ by simp) fun _ _ ↦ rfl

private lemma exists_finset_eq_kJuntaSet_fourier {d k : ℕ} (hk : k ≤ d) :
    ∃ ℋ : Finset (Ω[Fin d] → ℝ), (ℋ : Set (Ω[Fin d] → ℝ)) = kJuntaSet d k ∧
      ℋ.card ≤ d.choose k * 2 ^ (2 ^ k) := by
  classical
  let Jk : Finset (Finset (Fin d)) := Finset.powersetCard k Finset.univ
  let liftJ : (J : Finset (Fin d)) → ((J → Bool) → Bool) → (Ω[Fin d] → ℝ) :=
    fun J b x ↦ if b (restrictJ J x) then 1 else -1
  let ℋ : Finset (Ω[Fin d] → ℝ) :=
    Jk.biUnion fun J ↦ (Finset.univ : Finset ((J → Bool) → Bool)).image (liftJ J)
  refine ⟨ℋ, Set.ext fun g ↦ ?_, ?_⟩
  · simp only [Finset.mem_coe, ℋ, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
      true_and, Jk, Finset.mem_powersetCard, Finset.subset_univ, mem_kJuntaSet_iff]
    constructor
    · rintro ⟨J, hJk, b, rfl⟩
      refine ⟨fun x ↦ by dsimp [liftJ]; split_ifs <;> simp, J, hJk.le, fun x y hxy ↦ by
        dsimp [liftJ]; rw [show restrictJ J x = restrictJ J y from funext fun j ↦ by
          simp only [restrictJ_apply]; exact hxy j.1 j.2]⟩
    · rintro ⟨hg_b, J₀, hJ₀_c, hJ₀_d⟩
      have hrem : k - J₀.card ≤ (Finset.univ \ J₀).card := by
        have hdisj := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin d)) J₀
        simp only [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at hdisj; omega
      obtain ⟨J₁, hJ₁_sub, hJ₁_c⟩ := Finset.exists_subset_card_eq hrem
      have hdisj : Disjoint J₀ J₁ :=
        Finset.disjoint_left.mpr fun i hi₀ hi₁ ↦ (Finset.mem_sdiff.mp (hJ₁_sub hi₁)).2 hi₀
      let J := J₀ ∪ J₁
      have hJ_c : J.card = k := by rw [Finset.card_union_of_disjoint hdisj, hJ₁_c]; omega
      let extJ : (J → Bool) → Ω[Fin d] := fun u i ↦ if hi : i ∈ J then u ⟨i, hi⟩ else false
      refine ⟨J, hJ_c, fun u ↦ decide (g (extJ u) = 1), funext fun x ↦ ?_⟩
      have hx_eq : g (extJ (restrictJ J x)) = g x := hJ₀_d fun i hi ↦ by
        dsimp [extJ]; split_ifs with h
        · rw [restrictJ_apply]
        · exact absurd (Finset.mem_union_left J₁ hi) h
      simp only [liftJ, hx_eq]
      rcases BooleanFunction.isBoolValued_iff.mp hg_b x with h1 | hm1
      · simp [h1]
      · simp [hm1]; norm_num
  · calc ℋ.card ≤ ∑ J ∈ Jk, ((Finset.univ : Finset ((J → Bool) → Bool)).image (liftJ J)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ J ∈ Jk, (Finset.univ : Finset ((J → Bool) → Bool)).card :=
          Finset.sum_le_sum fun J _ ↦ Finset.card_image_le
      _ = ∑ _J ∈ Jk, 2 ^ (2 ^ k) := Finset.sum_congr rfl fun J hJ ↦ by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_coe, (Finset.mem_powersetCard.mp hJ).2]
      _ = d.choose k * 2 ^ (2 ^ k) := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
            Fintype.card_fin]

private lemma ae_bool_sample_fourier {d : ℕ} (D : Measure (Ω[Fin d] × ℝ))
    [IsProbabilityMeasure D] (hD : IsBoolLabel D) (n : ℕ) :
    ∀ᵐ sample ∂(Measure.pi fun _ : Fin n ↦ D),
      ∀ i : Fin n, (sample i).2 = 1 ∨ (sample i).2 = -1 :=
  ae_all_iff.mpr fun i ↦ ae_of_ae_map (measurable_pi_apply i).aemeasurable
    ((measurePreserving_eval (fun _ : Fin n ↦ D) i).map_eq.symm ▸ isBoolLabel_iff.mp hD)

private lemma measureReal_inter_ae_ge_fourier {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {A B : Set Ω} (hB : ∀ᵐ ω ∂μ, ω ∈ B) : μ.real A ≤ μ.real (A ∩ B) := by
  classical
  have hsub : A ⊆ (A ∩ B) ∪ Bᶜ := fun ω hω ↦
    if hωB : ω ∈ B then Or.inl ⟨hω, hωB⟩ else Or.inr hωB
  have hB0 : μ.real Bᶜ = 0 := by
    rw [Measure.real_def, show Bᶜ = {ω | ¬ω ∈ B} from rfl, ae_iff.mp hB, ENNReal.toReal_zero]
  calc μ.real A ≤ μ.real ((A ∩ B) ∪ Bᶜ) := measureReal_mono hsub
    _ ≤ μ.real (A ∩ B) + μ.real Bᶜ := measureReal_union_le _ _
    _ = μ.real (A ∩ B) := by rw [hB0, add_zero]

/-- Sharp finite-sample agnostic PAC generalization bound for Algorithm 2 (`IsAlgFourierOutput`)
for all `k ≤ d`, `0 < n`, and `0 < δ ≤ 1`. -/
theorem thm_fourier_pac_sharp {d k n : ℕ} (hk : k ≤ d) (hn : 0 < n)
    (D : Measure (Ω[Fin d] × ℝ)) [IsProbabilityMeasure D] (hD : IsBoolLabel D)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (gSel : (Fin n → Ω[Fin d] × ℝ) → Ω[Fin d] → ℝ)
    (hg : ∀ sample, (∀ i, (sample i).2 = 1 ∨ (sample i).2 = -1) →
      IsAlgFourierOutput k sample (gSel sample)) :
    let K := (Finset.univ.filter (fun S : Finset (Fin d) ↦ S.card ≤ k)).card
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ D).real {sample |
      zeroOneLoss D (gSel sample) ≤ kJuntaOpt D k +
        U_poly (√((2 : ℝ) * 2 ^ k / n * Real.log (4 * (K : ℝ) / δ))) +
          2 * √(Real.log (4 * (d.choose k : ℝ) * (2 : ℝ) ^ (2 ^ k) / δ) / (2 * n))} := by
  classical
  intro K
  let Pn : Measure (Fin n → Ω[Fin d] × ℝ) := Measure.pi fun _ : Fin n ↦ D
  let sk : Finset (Finset (Fin d)) := Finset.univ.filter (fun S : Finset (Fin d) ↦ S.card ≤ k)
  have hK_pos : 0 < K :=
    Finset.card_pos.mpr ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, by simp⟩⟩
  let e : Fin K ≃ sk := sk.equivFin.symm
  let Sfun : Fin K → Finset (Fin d) := fun j ↦ (e j).1
  let rF : ℝ := (1 / (2 : ℝ) ^ d) * √((2 / (n : ℝ)) * Real.log (2 * (K : ℝ) / (δ / 2)))
  let A_F : Set (Fin n → Ω[Fin d] × ℝ) := {sample | ∀ j : Fin K,
    |empFourierCoeff sample (Sfun j) - stochFourierCoeff D (Sfun j)| ≤ rF}
  have hF_prob : 1 - δ / 2 ≤ Pn.real A_F :=
    lem_fourier_estimation_err hn hK_pos D hD Sfun (by linarith) (by linarith)
  have hAF_meas : MeasurableSet A_F := by
    rw [show A_F = ⋂ j : Fin K, {sample |
        |empFourierCoeff sample (Sfun j) - stochFourierCoeff D (Sfun j)| ≤ rF} from
      Set.ext fun _ ↦ by simp [A_F]]
    exact MeasurableSet.iInter fun j ↦ measurableSet_le (continuous_abs.measurable.comp
      ((measurable_empFourierCoeff (Sfun j)).sub measurable_const)) measurable_const
  obtain ⟨ℋ, hℋ_eq, hℋ_card⟩ := exists_finset_eq_kJuntaSet_fourier hk
  have hℋ_ne : ℋ.Nonempty := by
    obtain ⟨g₀, hg₀⟩ := kJuntaSet_nonempty d k
    exact ⟨g₀, Finset.mem_coe.mp (hℋ_eq ▸ hg₀)⟩
  have hcard_pos : (0 : ℝ) < (ℋ.card : ℝ) := Nat.cast_pos.mpr hℋ_ne.card_pos
  have hcard_ge1 : (1 : ℝ) ≤ (ℋ.card : ℝ) := by exact_mod_cast hℋ_ne.card_pos
  let tH : ℝ := √(Real.log (2 * (ℋ.card : ℝ) / (δ / 2)) / (2 * n))
  let lossInd : (Ω[Fin d] → ℝ) → (Ω[Fin d] × ℝ → ℝ) := fun h p ↦ if p.2 ≠ h p.1 then 1 else 0
  let Bad : (Ω[Fin d] → ℝ) → Set (Fin n → Ω[Fin d] × ℝ) :=
    fun h ↦ {sample | tH < |empiricalZeroOneLoss sample h - zeroOneLoss D h|}
  have hloss_meas : ∀ h : Ω[Fin d] → ℝ, Measurable (lossInd h) := fun h ↦
    Measurable.ite (measurableSet_ne_pred Measurable.of_discrete) measurable_const measurable_const
  have hBad_meas : ∀ h : Ω[Fin d] → ℝ, MeasurableSet (Bad h) := fun h ↦ by
    rw [show Bad h = {sample | tH < |empiricalExpectation sample (lossInd h) - zeroOneLoss D h|}
      from Set.ext fun _ ↦ by
        simp [Bad, empiricalExpectation_def, empiricalZeroOneLoss_def, lossInd]]
    exact measurableSet_lt measurable_const (continuous_abs.measurable.comp
      ((measurable_empiricalExpectation (hloss_meas h)).sub measurable_const))
  have hBad_le : ∀ h ∈ ℋ, Pn.real (Bad h) ≤ (δ / 2) / (ℋ.card : ℝ) := fun h _ ↦ by
    have hint : ∫ p, lossInd h p ∂D = zeroOneLoss D h := by
      have heq : lossInd h = ({p : Ω[Fin d] × ℝ | p.2 ≠ h p.1}).indicator (fun _ ↦ (1 : ℝ)) := by
        ext p; simp [lossInd, Set.indicator_apply]
      rw [heq, integral_indicator (measurableSet_ne_pred Measurable.of_discrete),
        setIntegral_const, smul_eq_mul, mul_one, ← zeroOneLoss_def]
    have hhoef := measureReal_abs_empiricalExpectation_sub_integral_le_ge_hoeffding (P := D) hn
      (hloss_meas h) (a := (0 : ℝ)) (b := (1 : ℝ)) zero_le_one
      (ae_of_all D fun p ↦ by dsimp [lossInd]; split_ifs <;> norm_num)
      (δ := (δ / 2) / (ℋ.card : ℝ)) (div_pos (by linarith) hcard_pos)
      (div_le_one_of_le₀ (by linarith) hcard_pos.le)
    have hlog_eq : 2 / ((δ / 2) / (ℋ.card : ℝ)) = 2 * (ℋ.card : ℝ) / (δ / 2) := by
      field_simp [hδ.ne', hcard_pos.ne']
    have heq_set : {sample : Fin n → Ω[Fin d] × ℝ |
        |empiricalExpectation sample (lossInd h) - ∫ z, lossInd h z ∂D| ≤
          (1 - 0) * √(Real.log (2 / ((δ / 2) / (ℋ.card : ℝ))) / (2 * (n : ℝ)))} = (Bad h)ᶜ := by
      ext sample
      simp only [Bad, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, sub_zero, one_mul, hlog_eq,
        hint, empiricalExpectation_def, Fintype.card_fin, empiricalZeroOneLoss_def, lossInd, tH]
    rw [heq_set, measureReal_compl (hBad_meas h), probReal_univ] at hhoef; linarith
  let A_H : Set (Fin n → Ω[Fin d] × ℝ) := (⋃ h ∈ ℋ, Bad h)ᶜ
  have hAH_meas : MeasurableSet A_H := (Finset.measurableSet_biUnion ℋ fun h _ ↦ hBad_meas h).compl
  have hH_prob : 1 - δ / 2 ≤ Pn.real A_H := by
    rw [show A_H = (⋃ h ∈ ℋ, Bad h)ᶜ from rfl,
      measureReal_compl (Finset.measurableSet_biUnion ℋ fun h _ ↦ hBad_meas h), probReal_univ]
    have hU : Pn.real (⋃ h ∈ ℋ, Bad h) ≤ δ / 2 := (measureReal_biUnion_finset_le ℋ Bad).trans <|
      (Finset.sum_le_sum hBad_le).trans_eq <| by
        rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos.ne']
    linarith
  have hBoth : 1 - δ ≤ Pn.real (A_F ∩ A_H) := by
    have huniv : Set.univ ⊆ (A_F ∩ A_H) ∪ (A_Fᶜ ∪ A_Hᶜ) := fun sample _ ↦ by
      by_cases h1 : sample ∈ A_F <;> by_cases h2 : sample ∈ A_H <;> simp [h1, h2]
    have hc1 : Pn.real A_Fᶜ ≤ δ / 2 := by rw [measureReal_compl hAF_meas, probReal_univ]; linarith
    have hc2 : Pn.real A_Hᶜ ≤ δ / 2 := by rw [measureReal_compl hAH_meas, probReal_univ]; linarith
    have hun : (1 : ℝ) ≤ Pn.real (A_F ∩ A_H) + (Pn.real A_Fᶜ + Pn.real A_Hᶜ) :=
      (probReal_univ (μ := Pn)).symm.le.trans ((measureReal_mono huniv).trans
        ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _))))
    linarith
  have hGood := hBoth.trans (measureReal_inter_ae_ge_fourier
    (B := {sample : Fin n → Ω[Fin d] × ℝ | ∀ i : Fin n, (sample i).2 = 1 ∨ (sample i).2 = -1})
    (ae_bool_sample_fourier D hD n))
  obtain ⟨Jstar, hJstar_mem, hJstar_sup⟩ := Finset.exists_mem_eq_sup' (kSubsets_nonempty hk)
    (fun J ↦ (2 : ℝ) ^ d * BooleanFunction.cubeLpNorm 1 (stochFourierJunta D J))
  have hJstar_card : Jstar.card = k := (Finset.mem_filter.mp hJstar_mem).2
  have hopt_star : kJuntaOpt D k = 1 / 2 - (1 / 2 : ℝ) * ((2 : ℝ) ^ d *
      BooleanFunction.cubeLpNorm 1 (stochFourierJunta D Jstar)) := by
    rw [cor_popt_fourier hk D hD, ← hJstar_sup]
  let ε₁ : ℝ := √((2 : ℝ) * 2 ^ k / n * Real.log (4 * (K : ℝ) / δ))
  have htH_le : tH ≤ √(Real.log (4 * (d.choose k : ℝ) * (2 : ℝ) ^ (2 ^ k) / δ) / (2 * n)) := by
    refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_)
      (by positivity))
    have hcard_r : (ℋ.card : ℝ) ≤ (d.choose k : ℝ) * (2 : ℝ) ^ (2 ^ k) := by exact_mod_cast hℋ_card
    calc 2 * (ℋ.card : ℝ) / (δ / 2) = 4 * (ℋ.card : ℝ) / δ := by ring
      _ ≤ 4 * ((d.choose k : ℝ) * (2 : ℝ) ^ (2 ^ k)) / δ :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcard_r (by norm_num)) hδ.le
      _ = 4 * (d.choose k : ℝ) * (2 : ℝ) ^ (2 ^ k) / δ := by ring
  refine hGood.trans (measureReal_mono ?_)
  rintro sample ⟨⟨hAF_s, hAH_s⟩, hbool_s⟩
  have hg_alg := hg sample hbool_s
  obtain ⟨Jhat, hJhat_card, hJhat_min, hg_eq⟩ := isAlgFourierOutput_iff.mp hg_alg
  have hg_mem : gSel sample ∈ ℋ :=
    Finset.mem_coe.mp (hℋ_eq ▸ mem_kJuntaSet_of_isAlgFourierOutput hg_alg)
  let gstar : Ω[Fin d] → ℝ := fun x ↦ signPred (empFourierJunta sample Jstar x)
  have hgstar_mem : gstar ∈ ℋ := by
    rw [← Finset.mem_coe, hℋ_eq]
    refine mem_kJuntaSet_iff.mpr ⟨fun x ↦ signPred_eq_one_or_neg_one _, Jstar, hJstar_card.le, ?_⟩
    dsimp only [gstar]; rw [signPred_comp_eq_boolRound]
    exact (dependsOnlyOn_empFourierJunta sample Jstar).boolRound
  have hg_close : zeroOneLoss D (gSel sample) ≤ empiricalZeroOneLoss sample (gSel sample) + tH :=
    by_contra fun h ↦ hAH_s <| Set.mem_iUnion₂.mpr ⟨gSel sample, hg_mem,
      (show tH < -(empiricalZeroOneLoss sample (gSel sample) - zeroOneLoss D (gSel sample)) by
        linarith).trans_le (neg_le_abs _)⟩
  have hgstar_close : empiricalZeroOneLoss sample gstar ≤ zeroOneLoss D gstar + tH :=
    by_contra fun h ↦ hAH_s <| Set.mem_iUnion₂.mpr ⟨gstar, hgstar_mem,
      (show tH < empiricalZeroOneLoss sample gstar - zeroOneLoss D gstar by
        linarith).trans_le (le_abs_self _)⟩
  have hemp_le : empiricalZeroOneLoss sample (gSel sample) ≤ empiricalZeroOneLoss sample gstar := by
    rw [hg_eq]; exact hJhat_min Jstar hJstar_card
  have hS_err : ∀ S ∈ Jstar.powerset,
      |stochFourierCoeff D S - empFourierCoeff sample S| ≤ rF := fun S hS ↦ by
    have hSsk : S ∈ sk := Finset.mem_filter.mpr ⟨Finset.mem_univ S,
      (Finset.card_le_card (Finset.mem_powerset.mp hS)).trans hJstar_card.le⟩
    rw [abs_sub_comm, show S = Sfun (e.symm ⟨S, hSsk⟩) by dsimp [Sfun]; rw [e.apply_symm_apply]]
    exact hAF_s (e.symm ⟨S, hSsk⟩)
  have hl2_le : (2 : ℝ) ^ d * BooleanFunction.cubeLpNorm 2
      (fun x ↦ stochFourierJunta D Jstar x - empFourierJunta sample Jstar x) ≤ ε₁ := by
    have hsq_le : BooleanFunction.cubeLpNorm 2
        (fun x ↦ stochFourierJunta D Jstar x - empFourierJunta sample Jstar x) ^ 2 ≤
        (2 : ℝ) ^ k * rF ^ 2 := by
      rw [cubeLpNorm_two_stochFourierJunta_sub_empFourierJunta]
      calc ∑ S ∈ Jstar.powerset, (stochFourierCoeff D S - empFourierCoeff sample S) ^ 2
          ≤ ∑ _S ∈ Jstar.powerset, rF ^ 2 := Finset.sum_le_sum fun S hS ↦ by
              rw [← sq_abs (stochFourierCoeff D S - empFourierCoeff sample S)]
              exact pow_le_pow_left₀ (abs_nonneg _) (hS_err S hS) 2
        _ = (2 : ℝ) ^ k * rF ^ 2 := by
            rw [Finset.sum_const, Finset.card_powerset, hJstar_card, nsmul_eq_mul,
              Nat.cast_pow, Nat.cast_ofNat]
    have hsqrt_le := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_sq (BooleanFunction.cubeLpNorm_nonneg 2 _), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity : 0 ≤ rF)] at hsqrt_le
    have hprod_le : (2 : ℝ) ^ d * BooleanFunction.cubeLpNorm 2
        (fun x ↦ stochFourierJunta D Jstar x - empFourierJunta sample Jstar x) ≤
        (2 : ℝ) ^ d * √((2 : ℝ) ^ k) * rF := by
      nlinarith [hsqrt_le, (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ d)]
    have hrhs_eq : (2 : ℝ) ^ d * √((2 : ℝ) ^ k) * rF = ε₁ := by
      dsimp [rF, ε₁]
      rw [show 2 * (K : ℝ) / (δ / 2) = 4 * (K : ℝ) / δ by ring,
        show (2 : ℝ) ^ d * √((2 : ℝ) ^ k) * ((1 / (2 : ℝ) ^ d) *
          √((2 / (n : ℝ)) * Real.log (4 * (K : ℝ) / δ))) =
          ((2 : ℝ) ^ d * (1 / (2 : ℝ) ^ d)) *
            (√((2 : ℝ) ^ k) * √((2 / (n : ℝ)) * Real.log (4 * (K : ℝ) / δ))) by ring,
        mul_one_div_cancel (by positivity), one_mul, ← Real.sqrt_mul (by positivity)]
      congr 1; ring
    exact hprod_le.trans_eq hrhs_eq
  have hfw := lem_fourier_framework D hD Jstar (dependsOnlyOn_empFourierJunta sample Jstar)
  have hu_le := u_poly_mono
    (mul_nonneg (by positivity) (BooleanFunction.cubeLpNorm_nonneg 2 _)) hl2_le
  change zeroOneLoss D (gSel sample) ≤ kJuntaOpt D k + U_poly ε₁ +
    2 * √(Real.log (4 * (d.choose k : ℝ) * (2 : ℝ) ^ (2 ^ k) / δ) / (2 * n))
  linarith [hfw, hu_le, hopt_star]

private lemma choose_mono_le_half {d a b : ℕ} (hab : a ≤ b) (hbd : b ≤ d / 2) :
    d.choose a ≤ d.choose b := by
  induction hab with
  | refl => exact le_rfl
  | @step m hm ih =>
    have hstep : d.choose m ≤ d.choose (m + 1) := Nat.le_of_mul_le_mul_right
      ((Nat.mul_le_mul_left _ (by omega : m + 1 ≤ d - m)).trans_eq
        (Nat.choose_succ_right_eq d m).symm) (Nat.succ_pos m)
    exact (ih (by omega)).trans hstep

private lemma factorial_le_pow_of_le {m d : ℕ} (hmd : m ≤ d) : m.factorial ≤ d ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, pow_succ']; exact Nat.mul_le_mul hmd (ih (Nat.le_of_succ_le hmd))

private lemma kJuntaOpt_nonneg {d : ℕ} (D : Measure (Ω[Fin d] × ℝ)) (k : ℕ) :
    0 ≤ kJuntaOpt D k := by
  rw [kJuntaOpt_def]; exact Real.sInf_nonneg fun _ ⟨_, _, heq⟩ ↦ heq ▸ zeroOneLoss_nonneg D _

/-- Theorem 2 (`thm:Fourier PAC`): there exists an absolute constant `C > 0` such that Algorithm 2
(`IsAlgFourierOutput`) agnostically PAC learns `k`-juntas for `k ≤ d / 2` with probability at
least `1 - δ` (`0 < δ ≤ 1/2`) and error `kJuntaOpt D k + C * √((2^k / n) * log(d^k / ((k-1)! δ)))`.
-/
theorem thm_fourier_pac :
    ∃ C : ℝ, 0 < C ∧
      ∀ {d k n : ℕ}, 0 < n → k ≤ d / 2 →
      ∀ (D : Measure (Ω[Fin d] × ℝ)) [IsProbabilityMeasure D], IsBoolLabel D →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 →
      ∀ gSel : (Fin n → Ω[Fin d] × ℝ) → Ω[Fin d] → ℝ,
        (∀ sample, (∀ i, (sample i).2 = 1 ∨ (sample i).2 = -1) →
          IsAlgFourierOutput k sample (gSel sample)) →
        1 - δ ≤ (Measure.pi fun _ : Fin n ↦ D).real {sample |
          zeroOneLoss D (gSel sample) ≤ kJuntaOpt D k +
            C * √((2 : ℝ) ^ k / n *
              Real.log ((d : ℝ) ^ k / ((Nat.factorial (k - 1) : ℝ) * δ)))} := by
  refine ⟨15, by norm_num, ?_⟩
  intro d k n hn hkd D _ hD δ hδ hδ12 gSel hg
  let M : ℝ := (d : ℝ) ^ k / (Nat.factorial (k - 1) : ℝ)
  let L : ℝ := Real.log (M / δ)
  let B : ℝ := √((2 : ℝ) ^ k / n * L)
  have hB_eq : √((2 : ℝ) ^ k / n *
      Real.log ((d : ℝ) ^ k / ((Nat.factorial (k - 1) : ℝ) * δ))) = B := by
    rw [show (d : ℝ) ^ k / ((Nat.factorial (k - 1) : ℝ) * δ) = M / δ by dsimp [M]; ring]
  simp_rw [hB_eq]
  have hfac_pos : (0 : ℝ) < (Nat.factorial (k - 1) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hM_ge1 : 1 ≤ M := by
    by_cases hk0 : k = 0
    · subst hk0; simp [M]
    · have hd2 : 2 ≤ d := by omega
      have h2fac : 2 * (k - 1).factorial ≤ d ^ k := calc
        2 * (k - 1).factorial ≤ d * (k - 1).factorial := Nat.mul_le_mul_right _ hd2
        _ ≤ d * d ^ (k - 1) := Nat.mul_le_mul_left _ (factorial_le_pow_of_le (by omega))
        _ = d ^ k := by conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      linarith [(le_div_iff₀ hfac_pos).mpr (by exact_mod_cast h2fac :
        (2 : ℝ) * (Nat.factorial (k - 1) : ℝ) ≤ (d : ℝ) ^ k)]
  have hMdelta_ge2 : 2 ≤ M / δ := by
    have hinv : (2 : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ).mpr (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hM_ge1 (by positivity : (0 : ℝ) ≤ 1 / δ),
      show M * (1 / δ) = M / δ by ring]
  have hL_ge_log2 : Real.log 2 ≤ L := Real.log_le_log zero_lt_two hMdelta_ge2
  have hL_nn : 0 ≤ L := (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)).trans hL_ge_log2
  by_cases hbig : 1 ≤ 15 * B
  · have huniv : {sample : Fin n → Ω[Fin d] × ℝ |
        zeroOneLoss D (gSel sample) ≤ kJuntaOpt D k + 15 * B} = Set.univ := by
      ext sample; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      linarith [zeroOneLoss_le_one D (gSel sample), kJuntaOpt_nonneg D k]
    change 1 - δ ≤ (Measure.pi fun _ : Fin n ↦ D).real
      {sample | zeroOneLoss D (gSel sample) ≤ kJuntaOpt D k + 15 * B}
    rw [huniv, probReal_univ]; linarith
  · have h3B_lt1 : 3 * B < 1 := by linarith
    have hk_le_d : k ≤ d := by omega
    let K := (Finset.univ.filter (fun S : Finset (Fin d) ↦ S.card ≤ k)).card
    have hK_le : (K : ℝ) ≤ 2 * M := by
      by_cases hk0 : k = 0
      · subst hk0
        have hK1 : K = 1 := by
          dsimp [K]
          rw [show Finset.univ.filter (fun S : Finset (Fin d) ↦ S.card ≤ 0) = {∅} from
            Finset.ext fun S ↦ by simp [Finset.card_eq_zero], Finset.card_singleton]
        rw [hK1]; norm_num; linarith
      · have hpart : (Finset.univ.filter (fun S : Finset (Fin d) ↦ S.card ≤ k)) =
            (Finset.range (k + 1)).biUnion
              (fun l ↦ (Finset.univ : Finset (Fin d)).powersetCard l) := by
          ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ, Nat.lt_succ_iff]
          exact ⟨fun h ↦ ⟨S.card, h, rfl⟩, fun ⟨_, h1, h2⟩ ↦ h2 ▸ h1⟩
        have hdisj : (↑(Finset.range (k + 1)) : Set ℕ).PairwiseDisjoint
            (fun l ↦ (Finset.univ : Finset (Fin d)).powersetCard l) := by
          intro a _ b _ hab; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro S ha hb
          exact hab ((Finset.mem_powersetCard.mp ha).2.symm.trans (Finset.mem_powersetCard.mp hb).2)
        have hK_sum : K = ∑ l ∈ Finset.range (k + 1), d.choose l := by
          dsimp [K]; rw [hpart, Finset.card_biUnion hdisj]
          exact Finset.sum_congr rfl fun l _ ↦ by
            rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        have hsum_le : K ≤ 1 + k * d.choose k := by
          rw [hK_sum, Finset.sum_range_succ', Nat.choose_zero_right]
          have hIco : ∑ l ∈ Finset.range k, d.choose (l + 1) ≤ k * d.choose k :=
            (Finset.sum_le_sum fun l hl ↦ choose_mono_le_half
              (Finset.mem_range.mp hl) hkd).trans_eq <| by
                rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
          omega
        have hkch_le : k * (k - 1).factorial * d.choose k ≤ d ^ k := by
          have hfac : k * (k - 1).factorial = k.factorial := by
            conv_rhs => rw [show k = (k - 1) + 1 by omega, Nat.factorial_succ,
              show k - 1 + 1 = k by omega]
          rw [hfac, ← Nat.descFactorial_eq_factorial_mul_choose]
          exact Nat.descFactorial_le_pow d k
        have hkch_r : ((k * d.choose k : ℕ) : ℝ) ≤ M := by
          rw [Nat.cast_mul, le_div_iff₀ hfac_pos]
          exact_mod_cast (by linarith [hkch_le] : k * d.choose k * (k - 1).factorial ≤ d ^ k)
        have hK_r : (K : ℝ) ≤ 1 + ((k * d.choose k : ℕ) : ℝ) := by exact_mod_cast hsum_le
        linarith
    have hchoose_le : (d.choose k : ℝ) ≤ M := by
      by_cases hk0 : k = 0
      · subst hk0; simp [M]
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hfac : k.factorial = k * (k - 1).factorial := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.factorial_succ,
            show k - 1 + 1 = k by omega]
        have hd := Nat.descFactorial_le_pow d k
        rw [Nat.descFactorial_eq_factorial_mul_choose, hfac] at hd
        exact (le_div_iff₀ hfac_pos).mpr (by exact_mod_cast ((Nat.le_mul_of_pos_left _ hk1).trans_eq
          (by ring) : d.choose k * (k - 1).factorial ≤ k * (k - 1).factorial * d.choose k).trans hd)
    have hlogK_le : Real.log (4 * (K : ℝ) / δ) ≤ 4 * L := by
      have hK_pos : 0 < K :=
        Finset.card_pos.mpr ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, by simp⟩⟩
      have h8 : (8 : ℝ) ≤ (M / δ) ^ 3 := by
        linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hMdelta_ge2 3]
      have harg_le : 4 * (K : ℝ) / δ ≤ (M / δ) ^ 4 := calc
        4 * (K : ℝ) / δ ≤ 4 * (2 * M) / δ :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hK_le (by norm_num)) hδ.le
        _ = 8 * (M / δ) := by ring
        _ ≤ (M / δ) ^ 3 * (M / δ) := mul_le_mul_of_nonneg_right h8 (by positivity)
        _ = (M / δ) ^ 4 := by ring
      refine (Real.log_le_log (by positivity) harg_le).trans_eq ?_
      rw [Real.log_pow]; push_cast; rfl
    have hlogC_le : Real.log (4 * (d.choose k : ℝ) * (2 : ℝ) ^ (2 ^ k) / δ) ≤
        4 * (2 : ℝ) ^ k * L := by
      have hcp : (0 : ℝ) < d.choose k := Nat.cast_pos.mpr (Nat.choose_pos hk_le_d)
      have harg_le : 4 * (d.choose k : ℝ) * (2 : ℝ) ^ (2 ^ k) / δ ≤
          4 * (2 : ℝ) ^ (2 ^ k) * (M / δ) := by
        rw [show 4 * (d.choose k : ℝ) * (2 : ℝ) ^ (2 ^ k) / δ =
          4 * (2 : ℝ) ^ (2 ^ k) * ((d.choose k : ℝ) / δ) by ring]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hchoose_le hδ.le) (by positivity)
      have hlog1 := Real.log_le_log
        (div_pos (mul_pos (mul_pos (by norm_num) hcp) (by positivity)) hδ) harg_le
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
        Real.log_pow] at hlog1
      have hlog4 : Real.log 4 ≤ 2 * L := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
      have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hpow_le : ((2 ^ k : ℕ) : ℝ) * Real.log 2 ≤ (2 : ℝ) ^ k * L := by
        push_cast; exact mul_le_mul_of_nonneg_left hL_ge_log2 (by positivity)
      change Real.log (4 * (d.choose k : ℝ) * (2 : ℝ) ^ (2 ^ k) / δ) ≤ _
      nlinarith [hlog1, hlog4, hpow_le]
    have hε1_le : √((2 : ℝ) * 2 ^ k / n * Real.log (4 * (K : ℝ) / δ)) ≤ 3 * B := by
      have harg : (2 : ℝ) * 2 ^ k / n * Real.log (4 * (K : ℝ) / δ) ≤
          9 * ((2 : ℝ) ^ k / n * L) := by
        have h1 := mul_le_mul_of_nonneg_left hlogK_le (by positivity : 0 ≤ (2 : ℝ) * 2 ^ k / n)
        have hnn : 0 ≤ (2 : ℝ) ^ k / n * L := by positivity
        have heq : (2 : ℝ) * 2 ^ k / n * (4 * L) = 8 * ((2 : ℝ) ^ k / n * L) := by ring
        linarith
      refine (Real.sqrt_le_sqrt harg).trans_eq ?_
      rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hε2_le : 2 * √(Real.log (4 * (d.choose k : ℝ) * (2 : ℝ) ^ (2 ^ k) / δ) / (2 * n)) ≤
        3 * B := by
      have h2eq : 2 * √(Real.log (4 * (d.choose k : ℝ) * (2 : ℝ) ^ (2 ^ k) / δ) / (2 * n)) =
          √(2 / n * Real.log (4 * (d.choose k : ℝ) * (2 : ℝ) ^ (2 ^ k) / δ)) := by
        have hsq4 : √(4 : ℝ) = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        calc 2 * √(Real.log (4 * (d.choose k : ℝ) * (2 : ℝ) ^ (2 ^ k) / δ) / (2 * n))
            = √(4 : ℝ) *
                √(Real.log (4 * (d.choose k : ℝ) * (2 : ℝ) ^ (2 ^ k) / δ) / (2 * n)) := by
                rw [hsq4]
          _ = √(4 * (Real.log (4 * (d.choose k : ℝ) * (2 : ℝ) ^ (2 ^ k) / δ) / (2 * n))) :=
                (Real.sqrt_mul (by norm_num) _).symm
          _ = √(2 / n * Real.log (4 * (d.choose k : ℝ) * (2 : ℝ) ^ (2 ^ k) / δ)) := by
                congr 1; ring
      have harg : 2 / n * Real.log (4 * (d.choose k : ℝ) * (2 : ℝ) ^ (2 ^ k) / δ) ≤
          9 * ((2 : ℝ) ^ k / n * L) := by
        have h1 := mul_le_mul_of_nonneg_left hlogC_le (by positivity : 0 ≤ (2 : ℝ) / n)
        have hnn : 0 ≤ (2 : ℝ) ^ k / n * L := by positivity
        have heq : (2 : ℝ) / n * (4 * (2 : ℝ) ^ k * L) = 8 * ((2 : ℝ) ^ k / n * L) := by ring
        linarith
      rw [h2eq]
      refine (Real.sqrt_le_sqrt harg).trans_eq ?_
      rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hu_le : U_poly (√((2 : ℝ) * 2 ^ k / n * Real.log (4 * (K : ℝ) / δ))) ≤ 12 * B := by
      let x := √((2 : ℝ) * 2 ^ k / n * Real.log (4 * (K : ℝ) / δ))
      have hx0 : 0 ≤ x := Real.sqrt_nonneg _
      have hx1 : x ≤ 1 := hε1_le.trans h3B_lt1.le
      have hx2 : x ^ 2 ≤ x := by nlinarith
      have hx3 : x ^ 3 ≤ x := by nlinarith [sq_nonneg x]
      have hu4 : U_poly x ≤ 4 * x := by rw [U_poly_apply]; linarith
      exact hu4.trans (by linarith)
    have hsharp := thm_fourier_pac_sharp hk_le_d hn D hD hδ (hδ12.trans (by norm_num)) gSel hg
    refine hsharp.trans (measureReal_mono fun sample hsample ↦ ?_)
    change zeroOneLoss D (gSel sample) ≤ kJuntaOpt D k + 15 * B
    change zeroOneLoss D (gSel sample) ≤ kJuntaOpt D k +
      U_poly (√((2 : ℝ) * 2 ^ k / n * Real.log (4 * (K : ℝ) / δ))) +
      2 * √(Real.log (4 * (d.choose k : ℝ) * (2 : ℝ) ^ (2 ^ k) / δ) / (2 * n)) at hsample
    linarith

end AlgorithmAndTheoremTwo

end Papers.arxiv_2303_04859
