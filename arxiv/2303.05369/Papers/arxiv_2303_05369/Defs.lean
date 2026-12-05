module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran, Abdellatif Zaidi,
   "Data-Dependent Generalization Bounds via Variable-Size Compressibility", arXiv:2303.05369,
   https://arxiv.org/abs/2303.05369, DOI: https://doi.org/10.1109/tit.2024.3414266. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.InformationTheory.Renyi.Divergence
public import Mathlib.Probability.Moments.SubGaussian

import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Variable-Size Compressibility: Shared Setup and Foundational Definitions

Shared setup, notation bridges, and foundational lemmas (proved under standard Lean axioms) for
Milad Sefidgaran and Abdellatif Zaidi, *Data-Dependent Generalization Bounds via Variable-Size
Compressibility*, `arXiv:2303.05369` (`main.tex`).

## Main declarations

* `Papers.«arxiv-2303.05369».popRisk`, `popRisk_def`, `popRisk_mem_Icc`,
  `empRisk`, `empRisk_def`, `empRisk_mem_Icc`, `measurable_empRisk`, `genError`, `genError_def`,
  `measurable_genError`, `abs_genError_le_of_mem_Icc`, `genError_hasSubgaussianMGF`,
  `genError_hasSubgaussianMGF_of_mem_Icc`.
* `Papers.«arxiv-2303.05369».trajGenError`, `trajGenError_def`,
  `trajGenError_eq_genError_avgLoss`, `abs_trajGenError_le_of_mem_Icc`,
  `trajGenError_hasSubgaussianMGF_of_mem_Icc`.
* `Papers.«arxiv-2303.05369».gDeltaSet`, `gDeltaSet_def`, `mem_gDeltaSet_iff`,
  `isProbabilityMeasure_of_mem_gDeltaSet`, `klDiv_le_of_mem_gDeltaSet`,
  `self_mem_gDeltaSet`, `klDiv_ne_top_of_mem_gDeltaSet`, `toReal_klDiv_le_of_mem_gDeltaSet`,
  `ac_of_mem_gDeltaSet`, `gDeltaSet_antitone`, `fst_mem_gDeltaSet`, `fSupportSet`,
  `fSupportSet_def`, `mem_fSupportSet_iff`, `fDeltaSet`, `fDeltaSet_def`, `mem_fDeltaSet_iff`,
  `fDeltaSet_subset_gDeltaSet`.
* `Papers.«arxiv-2303.05369».frakTEReal`, `frakTEReal_def`, `frakTEReal_of_ne_top`,
  `frakTEReal_of_eq_top`, `frakTRpowEReal`, `frakTRpowEReal_def`, `frakTRpowEReal_of_ne_top`,
  `frakTRpowEReal_of_eq_top`, `frakTRpowEReal_eq_frakTEReal`, `frakTEReal_one`.
* `Papers.«arxiv-2303.05369».rdDistortion`, `rdDistortion_def`, `rdGen`, `rdGen_def`,
  `rdGen_eq_top_of_empty`, `rdDistortionSup`, `rdDistortionSup_def`, `rdGenSup`, `rdGenSup_def`.
* `Papers.«arxiv-2303.05369».exists_nontrivial_defs_witness`.

## Source correspondence

* `\label{def:popRisk}` (`main.tex`, eq. `(1)`, l. 85): `popRisk`, `popRisk_def`, `popRisk_mem_Icc`.
* `\label{def:empRisk}` (`main.tex`, eq. `(2)`, l. 90): `empRisk`, `empRisk_def`, `empRisk_mem_Icc`.
* `\label{def:gen}` (`main.tex`, eq. `(3)`, l. 95): `genError`, `genError_def`,
  `abs_genError_le_of_mem_Icc`, `genError_hasSubgaussianMGF`,
  `genError_hasSubgaussianMGF_of_mem_Icc`.
* `\label{objective-function-intrinsic-dimension-optimization-trajectories}` (`main.tex`,
  eq. `(29)`, l. 411): `trajGenError`, `trajGenError_def`, `trajGenError_eq_genError_avgLoss`,
  `trajGenError_hasSubgaussianMGF_of_mem_Icc`.
* `\label{def:Gdelta}` (`main.tex`, eq. `(4)`, l. 114): `gDeltaSet`, `gDeltaSet_def`,
  `mem_gDeltaSet_iff`, `isProbabilityMeasure_of_mem_gDeltaSet`, `klDiv_le_of_mem_gDeltaSet`,
  `self_mem_gDeltaSet`, `klDiv_ne_top_of_mem_gDeltaSet`.
* `\label{def:fSupport}` (`main.tex`, eq. `(5)`, l. 115) & `\label{th:generalTail}` (l. 226):
  `fSupportSet`, `fSupportSet_def`, `mem_fSupportSet_iff`, `fDeltaSet`, `fDeltaSet_def`,
  `mem_fDeltaSet_iff`.
* `\label{def:T}` (`main.tex`, eq. `(14)`, l. 212): `frakTEReal`, `frakTEReal_def`,
  `frakTRpowEReal`, `frakTRpowEReal_def`, `frakTRpowEReal_of_eq_top`,
  `frakTRpowEReal_eq_frakTEReal`, `frakTEReal_one`.
* `\label{rate-distortion-function-generic-distribution-Q}` (`main.tex`, eq. `(9)`, ll. 144–148):
  `rdDistortion`, `rdDistortion_def`, `rdGen`, `rdGen_def`, `rdGen_eq_top_of_empty`,
  `rdDistortionSup`, `rdDistortionSup_def`, `rdGenSup`, `rdGenSup_def`.
-/

public section

namespace Papers.arxiv_2303_05369

open MeasureTheory InformationTheory ProbabilityTheory Set
open scoped ENNReal NNReal

section RiskAndGenError
variable {Z W : Type*}

/-- Population risk $\mathcal{L}(w) = \int \ell(z, w) \, d\mu(z)$. -/
noncomputable def popRisk [MeasurableSpace Z] (μ : Measure Z) (ℓ : Z → W → ℝ) (w : W) : ℝ :=
  ∫ z, ℓ z w ∂μ

/-- Definitional unfolding of `popRisk`. -/
theorem popRisk_def [MeasurableSpace Z] (μ : Measure Z) (ℓ : Z → W → ℝ) (w : W) :
    popRisk μ ℓ w = ∫ z, ℓ z w ∂μ := by rfl

/-- If `μ` is a probability measure and `z ↦ ℓ z w` is `μ`-almost-everywhere measurable and lies
in `[a, b]` `μ`-almost everywhere, then `popRisk μ ℓ w ∈ [a, b]`. -/
theorem popRisk_mem_Icc [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {ℓ : Z → W → ℝ} {w : W} {a b : ℝ}
    (hm : AEMeasurable (fun z ↦ ℓ z w) μ) (hb : ∀ᵐ z ∂μ, ℓ z w ∈ Set.Icc a b) :
    popRisk μ ℓ w ∈ Set.Icc a b := by
  have hint : Integrable (fun z ↦ ℓ z w) μ := Integrable.of_mem_Icc a b hm hb
  have ha : a ≤ ∫ z, ℓ z w ∂μ := by
    simpa using integral_mono_ae (integrable_const a) hint (hb.mono fun _ hz ↦ hz.1)
  have hb' : ∫ z, ℓ z w ∂μ ≤ b := by
    simpa using integral_mono_ae hint (integrable_const b) (hb.mono fun _ hz ↦ hz.2)
  exact ⟨ha, hb'⟩

/-- Empirical risk $\hat{\mathcal{L}}(s, w) = \frac{1}{n} \sum_{i=1}^n \ell(s_i, w)$. -/
noncomputable def empRisk {n : ℕ} (ℓ : Z → W → ℝ) (s : Fin n → Z) (w : W) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (s i) w

/-- Definitional unfolding of `empRisk`. -/
theorem empRisk_def {n : ℕ} (ℓ : Z → W → ℝ) (s : Fin n → Z) (w : W) :
    empRisk ℓ s w = (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (s i) w := by rfl

/-- For `1 ≤ n`, if `ℓ (s i) w ∈ [a, b]` for every `i : Fin n`, then `empRisk ℓ s w ∈ [a, b]`. -/
theorem empRisk_mem_Icc {n : ℕ} (hn : 1 ≤ n) {ℓ : Z → W → ℝ} {s : Fin n → Z} {w : W} {a b : ℝ}
    (hs : ∀ i : Fin n, ℓ (s i) w ∈ Set.Icc a b) : empRisk ℓ s w ∈ Set.Icc a b := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlo : ∑ _i : Fin n, a ≤ ∑ i : Fin n, ℓ (s i) w := Finset.sum_le_sum fun i _ ↦ (hs i).1
  have hhi : ∑ i : Fin n, ℓ (s i) w ≤ ∑ _i : Fin n, b := Finset.sum_le_sum fun i _ ↦ (hs i).2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlo hhi
  rw [empRisk_def]
  exact ⟨by have h := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hn_pos.le)
            rwa [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul] at h,
    by have h := mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hn_pos.le)
       rwa [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul] at h⟩

/-- Measurability of `s ↦ empRisk ℓ s w` when `z ↦ ℓ z w` is measurable. -/
theorem measurable_empRisk [MeasurableSpace Z] {n : ℕ} {ℓ : Z → W → ℝ} {w : W}
    (hℓ : Measurable (fun z ↦ ℓ z w)) : Measurable fun s : Fin n → Z ↦ empRisk ℓ s w := by
  simp_rw [empRisk_def]
  exact (Finset.measurable_sum _ fun i _ ↦ hℓ.comp (measurable_pi_apply i)).const_mul _

/-- Generalization error $\mathrm{gen}(s, w) = \mathcal{L}(w) - \hat{\mathcal{L}}(s, w)$. -/
noncomputable def genError [MeasurableSpace Z] {n : ℕ}
    (μ : Measure Z) (ℓ : Z → W → ℝ) (s : Fin n → Z) (w : W) : ℝ :=
  popRisk μ ℓ w - empRisk ℓ s w

/-- Definitional unfolding of `genError`. -/
theorem genError_def [MeasurableSpace Z] {n : ℕ}
    (μ : Measure Z) (ℓ : Z → W → ℝ) (s : Fin n → Z) (w : W) :
    genError μ ℓ s w = popRisk μ ℓ w - empRisk ℓ s w := by rfl

/-- Measurability of `s ↦ genError μ ℓ s w` when `z ↦ ℓ z w` is measurable. -/
theorem measurable_genError [MeasurableSpace Z] {n : ℕ} (μ : Measure Z)
    {ℓ : Z → W → ℝ} {w : W} (hℓ : Measurable (fun z ↦ ℓ z w)) :
    Measurable fun s : Fin n → Z ↦ genError μ ℓ s w := by
  simp_rw [genError_def]; exact measurable_const.sub (measurable_empRisk hℓ)

/-- If `μ` is a probability measure, `1 ≤ n`, `z ↦ ℓ z w` is `μ`-almost-everywhere measurable and
in `[a, b]` `μ`-almost everywhere, and `ℓ (s i) w ∈ [a, b]` for all `i : Fin n`, then
`|genError μ ℓ s w| ≤ b - a`. -/
theorem abs_genError_le_of_mem_Icc [MeasurableSpace Z] {n : ℕ}
    {μ : Measure Z} [IsProbabilityMeasure μ] (hn : 1 ≤ n)
    {ℓ : Z → W → ℝ} {s : Fin n → Z} {w : W} {a b : ℝ}
    (hm : AEMeasurable (fun z ↦ ℓ z w) μ) (hb : ∀ᵐ z ∂μ, ℓ z w ∈ Set.Icc a b)
    (hs : ∀ i : Fin n, ℓ (s i) w ∈ Set.Icc a b) : |genError μ ℓ s w| ≤ b - a := by
  have hp := popRisk_mem_Icc hm hb
  have he := empRisk_mem_Icc hn hs
  rw [genError_def, abs_le]
  exact ⟨by linarith [hp.1, he.2], by linarith [hp.2, he.1]⟩

/-- If `μ` is a probability measure, `1 ≤ n`, and `z ↦ ℓ z w - popRisk μ ℓ w` has a
`σSq`-sub-Gaussian MGF under `μ`, then `s ↦ genError μ ℓ s w` has a `(σSq / n)`-sub-Gaussian MGF
under `Measure.pi fun _ ↦ μ`. -/
theorem genError_hasSubgaussianMGF [MeasurableSpace Z] {n : ℕ}
    {μ : Measure Z} [IsProbabilityMeasure μ] (hn : 1 ≤ n)
    {ℓ : Z → W → ℝ} {w : W} {σSq : ℝ≥0}
    (hsubG : HasSubgaussianMGF (fun z ↦ ℓ z w - popRisk μ ℓ w) σSq μ) :
    HasSubgaussianMGF (fun s : Fin n → Z ↦ genError μ ℓ s w) (σSq / n)
      (Measure.pi fun _ : Fin n ↦ μ) := by
  have hindep : iIndepFun (fun (i : Fin n) (s : Fin n → Z) ↦ ℓ (s i) w - popRisk μ ℓ w)
      (Measure.pi fun _ : Fin n ↦ μ) := iIndepFun_pi (fun _ : Fin n ↦ hsubG.aemeasurable)
  have hcoord : ∀ i : Fin n, HasSubgaussianMGF (fun s : Fin n → Z ↦ ℓ (s i) w - popRisk μ ℓ w)
      σSq (Measure.pi fun _ : Fin n ↦ μ) := fun i ↦
    HasSubgaussianMGF.of_map (measurable_pi_apply i).aemeasurable
      (by rwa [(measurePreserving_eval (fun _ : Fin n ↦ μ) i).map_eq])
  have hmul := (HasSubgaussianMGF.sum_of_iIndepFun hindep (s := Finset.univ)
    (fun i _ ↦ hcoord i)).const_mul (-(n : ℝ)⁻¹)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne'
  have hparam : (⟨(-(n : ℝ)⁻¹) ^ 2, sq_nonneg _⟩ * ∑ _i : Fin n, σSq : ℝ≥0) = σSq / n := by
    refine NNReal.eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change (-(n : ℝ)⁻¹) ^ 2 * (((n : ℝ≥0) : ℝ) * (σSq : ℝ)) = (σSq : ℝ) / ((n : ℝ≥0) : ℝ)
    rw [NNReal.coe_natCast]; field_simp [hn_ne]
  have hfun : (fun s : Fin n → Z ↦ -(n : ℝ)⁻¹ * ∑ i : Fin n, (ℓ (s i) w - popRisk μ ℓ w)) =
      fun s : Fin n → Z ↦ genError μ ℓ s w := by
    ext s
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, neg_mul, neg_mul, sub_neg_eq_add,
      ← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul, add_comm, ← sub_eq_add_neg,
      ← empRisk_def, ← genError_def]
  rwa [hparam, hfun] at hmul

/-- If `μ` is a probability measure, `1 ≤ n`, and `z ↦ ℓ z w` is `μ`-almost-everywhere measurable
and lies in `[a, b]` `μ`-almost everywhere, then `s ↦ genError μ ℓ s w` has a
`((‖b - a‖₊ / 2) ^ 2 / n)`-sub-Gaussian MGF under `Measure.pi fun _ ↦ μ`. -/
theorem genError_hasSubgaussianMGF_of_mem_Icc [MeasurableSpace Z] {n : ℕ}
    {μ : Measure Z} [IsProbabilityMeasure μ] (hn : 1 ≤ n)
    {ℓ : Z → W → ℝ} {w : W} {a b : ℝ}
    (hm : AEMeasurable (fun z ↦ ℓ z w) μ) (hb : ∀ᵐ z ∂μ, ℓ z w ∈ Set.Icc a b) :
    HasSubgaussianMGF (fun s : Fin n → Z ↦ genError μ ℓ s w)
      ((‖b - a‖₊ / 2) ^ 2 / n) (Measure.pi fun _ : Fin n ↦ μ) :=
  genError_hasSubgaussianMGF hn (hasSubgaussianMGF_of_mem_Icc hm hb)

/-- Trajectory-averaged generalization error $\frac{1}{|T|} \sum_{t \in T} \mathrm{gen}(s, w_t)$. -/
noncomputable def trajGenError {ι : Type*} [MeasurableSpace Z] {n : ℕ}
    (μ : Measure Z) (ℓ : Z → W → ℝ) (s : Fin n → Z) (T : Finset ι) (w : ι → W) : ℝ :=
  (T.card : ℝ)⁻¹ * ∑ t ∈ T, genError μ ℓ s (w t)

/-- Definitional unfolding of `trajGenError`. -/
theorem trajGenError_def {ι : Type*} [MeasurableSpace Z] {n : ℕ}
    (μ : Measure Z) (ℓ : Z → W → ℝ) (s : Fin n → Z) (T : Finset ι) (w : ι → W) :
    trajGenError μ ℓ s T w = (T.card : ℝ)⁻¹ * ∑ t ∈ T, genError μ ℓ s (w t) := by rfl

/-- Rewriting `trajGenError` as `genError` for the trajectory-averaged loss when each
`z ↦ ℓ z (w t)` is `μ`-integrable (`t ∈ T`). -/
theorem trajGenError_eq_genError_avgLoss {ι : Type*} [MeasurableSpace Z] {n : ℕ}
    (μ : Measure Z) (ℓ : Z → W → ℝ) (s : Fin n → Z) (T : Finset ι) (w : ι → W)
    (hint : ∀ t ∈ T, Integrable (fun z ↦ ℓ z (w t)) μ) :
    trajGenError μ ℓ s T w =
      genError μ (fun z (_ : Unit) ↦ (T.card : ℝ)⁻¹ * ∑ t ∈ T, ℓ z (w t)) s () := by
  have hpop : popRisk μ (fun z (_ : Unit) ↦ (T.card : ℝ)⁻¹ * ∑ t ∈ T, ℓ z (w t)) () =
      (T.card : ℝ)⁻¹ * ∑ t ∈ T, popRisk μ ℓ (w t) := by
    rw [popRisk_def, integral_const_mul, integral_finsetSum T hint]; rfl
  have hemp : empRisk (fun z (_ : Unit) ↦ (T.card : ℝ)⁻¹ * ∑ t ∈ T, ℓ z (w t)) s () =
      (T.card : ℝ)⁻¹ * ∑ t ∈ T, empRisk ℓ s (w t) := by
    calc empRisk (fun z (_ : Unit) ↦ (T.card : ℝ)⁻¹ * ∑ t ∈ T, ℓ z (w t)) s ()
        = (n : ℝ)⁻¹ * ∑ i : Fin n, (T.card : ℝ)⁻¹ * ∑ t ∈ T, ℓ (s i) (w t) := by rfl
      _ = (T.card : ℝ)⁻¹ * ∑ t ∈ T, (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (s i) (w t) := by
            rw [← Finset.mul_sum, Finset.sum_comm, mul_left_comm, Finset.mul_sum]
      _ = (T.card : ℝ)⁻¹ * ∑ t ∈ T, empRisk ℓ s (w t) := by simp_rw [empRisk_def]
  rw [genError_def, hpop, hemp, ← mul_sub, ← Finset.sum_sub_distrib, trajGenError_def]
  simp_rw [genError_def]

/-- If `μ` is a probability measure, `1 ≤ n`, `T.Nonempty`, and each `ℓ · (w t)` (`t ∈ T`) is
`μ`-a.e. measurable, in `[a, b]` `μ`-a.e., and in `[a, b]` on all `s i`, then
`|trajGenError μ ℓ s T w| ≤ b - a`. -/
theorem abs_trajGenError_le_of_mem_Icc {ι : Type*} [MeasurableSpace Z] {n : ℕ}
    {μ : Measure Z} [IsProbabilityMeasure μ] (hn : 1 ≤ n)
    {ℓ : Z → W → ℝ} {s : Fin n → Z} {T : Finset ι} (hT : T.Nonempty) {w : ι → W} {a b : ℝ}
    (hm : ∀ t ∈ T, AEMeasurable (fun z ↦ ℓ z (w t)) μ)
    (hb : ∀ t ∈ T, ∀ᵐ z ∂μ, ℓ z (w t) ∈ Set.Icc a b)
    (hs : ∀ t ∈ T, ∀ i : Fin n, ℓ (s i) (w t) ∈ Set.Icc a b) :
    |trajGenError μ ℓ s T w| ≤ b - a := by
  have hcard_pos : (0 : ℝ) < T.card := Nat.cast_pos.mpr hT.card_pos
  have hsum_le : |∑ t ∈ T, genError μ ℓ s (w t)| ≤ ∑ _t ∈ T, (b - a) :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun t ht ↦ abs_genError_le_of_mem_Icc hn (hm t ht) (hb t ht) (hs t ht))
  rw [trajGenError_def, abs_mul, abs_of_pos (inv_pos.mpr hcard_pos)]
  have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcard_pos.le)
  simp only [Finset.sum_const, nsmul_eq_mul] at hmul
  rwa [← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul] at hmul

/-- If `μ` is a probability measure, `1 ≤ n`, `T.Nonempty`, and each `z ↦ ℓ z (w t)` (`t ∈ T`) is
`μ`-almost-everywhere measurable and lies in `[a, b]` `μ`-almost everywhere, then
`s ↦ trajGenError μ ℓ s T w` has a `((‖b - a‖₊ / 2) ^ 2 / n)`-sub-Gaussian MGF under
`Measure.pi fun _ ↦ μ`. -/
theorem trajGenError_hasSubgaussianMGF_of_mem_Icc {ι : Type*} [MeasurableSpace Z] {n : ℕ}
    {μ : Measure Z} [IsProbabilityMeasure μ] (hn : 1 ≤ n)
    {ℓ : Z → W → ℝ} {T : Finset ι} (hT : T.Nonempty) {w : ι → W} {a b : ℝ}
    (hm : ∀ t ∈ T, AEMeasurable (fun z ↦ ℓ z (w t)) μ)
    (hb : ∀ t ∈ T, ∀ᵐ z ∂μ, ℓ z (w t) ∈ Set.Icc a b) :
    HasSubgaussianMGF (fun s : Fin n → Z ↦ trajGenError μ ℓ s T w)
      ((‖b - a‖₊ / 2) ^ 2 / n) (Measure.pi fun _ : Fin n ↦ μ) := by
  have hint : ∀ t ∈ T, Integrable (fun z ↦ ℓ z (w t)) μ :=
    fun t ht ↦ Integrable.of_mem_Icc a b (hm t ht) (hb t ht)
  have hfun : (fun s : Fin n → Z ↦
        genError μ (fun z (_ : Unit) ↦ (T.card : ℝ)⁻¹ * ∑ t ∈ T, ℓ z (w t)) s ()) =
      fun s : Fin n → Z ↦ trajGenError μ ℓ s T w := by
    ext s; exact (trajGenError_eq_genError_avgLoss μ ℓ s T w hint).symm
  have hmeas : AEMeasurable (fun z ↦ (T.card : ℝ)⁻¹ * ∑ t ∈ T, ℓ z (w t)) μ := by
    simpa only [Finset.sum_apply] using (Finset.aemeasurable_sum T hm).const_mul (T.card : ℝ)⁻¹
  have hIcc_ae : ∀ᵐ z ∂μ, (T.card : ℝ)⁻¹ * ∑ t ∈ T, ℓ z (w t) ∈ Set.Icc a b := by
    have hcard_pos : (0 : ℝ) < T.card := Nat.cast_pos.mpr hT.card_pos
    filter_upwards [(ae_ball_iff T.countable_toSet).2 hb] with z hz
    have hlo : ∑ _t ∈ T, a ≤ ∑ t ∈ T, ℓ z (w t) := Finset.sum_le_sum fun t ht ↦ (hz t ht).1
    have hhi : ∑ t ∈ T, ℓ z (w t) ≤ ∑ _t ∈ T, b := Finset.sum_le_sum fun t ht ↦ (hz t ht).2
    simp only [Finset.sum_const, nsmul_eq_mul] at hlo hhi
    exact ⟨by have h := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hcard_pos.le)
              rwa [← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul] at h,
      by have h := mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hcard_pos.le)
         rwa [← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul] at h⟩
  have hsub := genError_hasSubgaussianMGF_of_mem_Icc (n := n) hn
    (ℓ := fun z (_ : Unit) ↦ (T.card : ℝ)⁻¹ * ∑ t ∈ T, ℓ z (w t)) (w := ()) hmeas hIcc_ae
  rwa [hfun] at hsub

end RiskAndGenError

section MeasureSets
variable {X : Type*} [MeasurableSpace X]

/-- KL $\delta$-vicinity set
$\mathcal{G}_X^\delta = \{ \nu \in \mathcal{P}_X \mid D_{\mathrm{KL}}(\nu \Vert P) \le
\log(1 / \delta) \}$. -/
noncomputable def gDeltaSet (P : Measure X) (δ : ℝ) : Set (Measure X) :=
  {ν : Measure X | IsProbabilityMeasure ν ∧ (klDiv ν P : EReal) ≤ Real.log (1 / δ)}

/-- Definitional unfolding of `gDeltaSet`. -/
theorem gDeltaSet_def (P : Measure X) (δ : ℝ) :
    gDeltaSet P δ =
      {ν : Measure X | IsProbabilityMeasure ν ∧ (klDiv ν P : EReal) ≤ Real.log (1 / δ)} := by rfl

/-- Membership characterization for `gDeltaSet`. -/
@[simp, grind =]
theorem mem_gDeltaSet_iff {P ν : Measure X} {δ : ℝ} :
    ν ∈ gDeltaSet P δ ↔ IsProbabilityMeasure ν ∧ (klDiv ν P : EReal) ≤ Real.log (1 / δ) :=
  Iff.rfl

/-- Every measure `ν ∈ gDeltaSet P δ` is a probability measure. -/
theorem isProbabilityMeasure_of_mem_gDeltaSet {P ν : Measure X} {δ : ℝ}
    (hν : ν ∈ gDeltaSet P δ) : IsProbabilityMeasure ν := hν.1

/-- Extended-real KL divergence bound for any `ν ∈ gDeltaSet P δ`. -/
theorem klDiv_le_of_mem_gDeltaSet {P ν : Measure X} {δ : ℝ} (hν : ν ∈ gDeltaSet P δ) :
    (klDiv ν P : EReal) ≤ Real.log (1 / δ) := hν.2

/-- For a probability measure `P` and `δ ∈ (0, 1]`, `P ∈ gDeltaSet P δ`. -/
theorem self_mem_gDeltaSet (P : Measure X) [IsProbabilityMeasure P] {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) : P ∈ gDeltaSet P δ := by
  refine ⟨inferInstance, ?_⟩
  rw [klDiv_self, ENNReal.toEReal_zero]
  exact EReal.coe_nonneg.2 (Real.log_nonneg ((one_le_div hδ0).2 hδ1))

/-- Every measure `ν ∈ gDeltaSet P δ` has finite KL divergence relative to `P`. -/
theorem klDiv_ne_top_of_mem_gDeltaSet {P ν : Measure X} {δ : ℝ} (hν : ν ∈ gDeltaSet P δ) :
    klDiv ν P ≠ ⊤ := fun htop ↦ by
  have hle := hν.2; rw [htop, EReal.coe_ennreal_top] at hle
  exact (lt_top_iff_ne_top.mpr (EReal.coe_ne_top _)).not_ge hle

/-- Real KL divergence bound for any `ν ∈ gDeltaSet P δ`. -/
theorem toReal_klDiv_le_of_mem_gDeltaSet {P ν : Measure X} {δ : ℝ} (hν : ν ∈ gDeltaSet P δ) :
    (klDiv ν P).toReal ≤ Real.log (1 / δ) := by
  have hle := hν.2
  rw [← ENNReal.ofReal_toReal (klDiv_ne_top_of_mem_gDeltaSet hν), EReal.coe_ennreal_ofReal,
    max_eq_left ENNReal.toReal_nonneg, EReal.coe_le_coe_iff] at hle
  exact hle

/-- Every measure `ν ∈ gDeltaSet P δ` is absolutely continuous with respect to `P`. -/
theorem ac_of_mem_gDeltaSet {P ν : Measure X} {δ : ℝ} (hν : ν ∈ gDeltaSet P δ) : ν ≪ P :=
  (klDiv_ne_top_iff.mp (klDiv_ne_top_of_mem_gDeltaSet hν)).1

/-- Antitonicity of `gDeltaSet P δ` for `0 < δ₁ ≤ δ₂`. -/
theorem gDeltaSet_antitone (P : Measure X) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂) :
    gDeltaSet P δ₂ ⊆ gDeltaSet P δ₁ := fun _ hν ↦
  ⟨hν.1, hν.2.trans (EReal.coe_le_coe_iff.mpr
    (Real.log_le_log (one_div_pos.mpr (hδ₁.trans_le hδ)) (one_div_le_one_div_of_le hδ₁ hδ)))⟩

/-- First-marginal projection of `gDeltaSet` on a product space under a finite reference `P`. -/
theorem fst_mem_gDeltaSet {S W : Type*} [MeasurableSpace S] [MeasurableSpace W]
    {P ν : Measure (S × W)} [IsFiniteMeasure P] {δ : ℝ} (hν : ν ∈ gDeltaSet P δ) :
    ν.fst ∈ gDeltaSet P.fst δ := by
  have : IsProbabilityMeasure ν := hν.1
  exact ⟨inferInstance, (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
    (klDiv_map_le ν P measurable_fst)).trans hν.2⟩

/-- Positive-support set
$\mathcal{S}_X(g) = \{ \nu \in \mathcal{P}_X \mid g > 0 \text{ a.e. } [\nu] \}$. -/
def fSupportSet (g : X → ℝ) : Set (Measure X) :=
  {ν : Measure X | IsProbabilityMeasure ν ∧ ∀ᵐ x ∂ν, 0 < g x}

/-- Definitional unfolding of `fSupportSet`. -/
theorem fSupportSet_def (g : X → ℝ) :
    fSupportSet g = {ν : Measure X | IsProbabilityMeasure ν ∧ ∀ᵐ x ∂ν, 0 < g x} := by rfl

/-- Membership characterization for `fSupportSet`. -/
@[simp, grind =]
theorem mem_fSupportSet_iff {g : X → ℝ} {ν : Measure X} :
    ν ∈ fSupportSet g ↔ IsProbabilityMeasure ν ∧ ∀ᵐ x ∂ν, 0 < g x := Iff.rfl

/-- Tail-event vicinity set
$\mathcal{F}_{S,W}^\delta = \mathcal{G}_{S,W}^\delta \cap \mathcal{S}_{S,W}(f - \Delta)$. -/
noncomputable def fDeltaSet {S W : Type*} [MeasurableSpace S] [MeasurableSpace W]
    (P : Measure (S × W)) (δ : ℝ) (f Δ : S → W → ℝ) : Set (Measure (S × W)) :=
  gDeltaSet P δ ∩ fSupportSet (fun p ↦ f p.1 p.2 - Δ p.1 p.2)

/-- Definitional unfolding of `fDeltaSet`. -/
theorem fDeltaSet_def {S W : Type*} [MeasurableSpace S] [MeasurableSpace W]
    (P : Measure (S × W)) (δ : ℝ) (f Δ : S → W → ℝ) :
    fDeltaSet P δ f Δ = gDeltaSet P δ ∩ fSupportSet (fun p ↦ f p.1 p.2 - Δ p.1 p.2) := by rfl

/-- Membership characterization for `fDeltaSet`. -/
@[simp, grind =]
theorem mem_fDeltaSet_iff {S W : Type*} [MeasurableSpace S] [MeasurableSpace W]
    {P ν : Measure (S × W)} {δ : ℝ} {f Δ : S → W → ℝ} :
    ν ∈ fDeltaSet P δ f Δ ↔
      IsProbabilityMeasure ν ∧ (klDiv ν P : EReal) ≤ Real.log (1 / δ) ∧
        ∀ᵐ p ∂ν, Δ p.1 p.2 < f p.1 p.2 := by
  simp only [fDeltaSet_def, Set.mem_inter_iff, mem_gDeltaSet_iff, mem_fSupportSet_iff, sub_pos]
  tauto

/-- Inclusion `fDeltaSet P δ f Δ ⊆ gDeltaSet P δ`. -/
theorem fDeltaSet_subset_gDeltaSet {S W : Type*} [MeasurableSpace S] [MeasurableSpace W]
    (P : Measure (S × W)) (δ : ℝ) (f Δ : S → W → ℝ) :
    fDeltaSet P δ f Δ ⊆ gDeltaSet P δ := Set.inter_subset_left

end MeasureSets

section FrakT
variable {S Wh : Type*} [MeasurableSpace S] [MeasurableSpace Wh]

/-- Extended-real variable-size compressibility functional $\mathfrak{T}_{\alpha, P}(\nu, p, q, g)$
in `EReal`, guarded so an infinite averaged divergence returns `⊤` without `⊤ + ⊥` cancellation. -/
noncomputable def frakTEReal (α : ℝ≥0∞) (P ν : Measure S) (p q : Kernel S Wh)
    (g : S → Wh → ℝ) : EReal :=
  if ∫⁻ s, renyiDiv α (p s) (q s) ∂ν = ⊤ then ⊤
  else ((∫⁻ s, renyiDiv α (p s) (q s) ∂ν : ℝ≥0∞) : EReal) +
    ENNReal.log (∫⁻ x : S × Wh, EReal.exp (g x.1 x.2 : EReal) ∂(P ⊗ₘ q))

/-- Definitional unfolding of `frakTEReal`. -/
theorem frakTEReal_def (α : ℝ≥0∞) (P ν : Measure S) (p q : Kernel S Wh) (g : S → Wh → ℝ) :
    frakTEReal α P ν p q g =
      if ∫⁻ s, renyiDiv α (p s) (q s) ∂ν = ⊤ then ⊤
      else ((∫⁻ s, renyiDiv α (p s) (q s) ∂ν : ℝ≥0∞) : EReal) +
        ENNReal.log (∫⁻ x : S × Wh, EReal.exp (g x.1 x.2 : EReal) ∂(P ⊗ₘ q)) := by rfl

/-- Evaluation of `frakTEReal` when the averaged Rényi divergence is finite. -/
theorem frakTEReal_of_ne_top {α : ℝ≥0∞} {P ν : Measure S} {p q : Kernel S Wh}
    (g : S → Wh → ℝ) (hdiv : ∫⁻ s, renyiDiv α (p s) (q s) ∂ν ≠ ⊤) :
    frakTEReal α P ν p q g = ((∫⁻ s, renyiDiv α (p s) (q s) ∂ν : ℝ≥0∞) : EReal) +
      ENNReal.log (∫⁻ x : S × Wh, EReal.exp (g x.1 x.2 : EReal) ∂(P ⊗ₘ q)) := by
  rw [frakTEReal_def, ite_eq_right_iff.mpr fun h ↦ (hdiv h).elim]

/-- Evaluation of `frakTEReal` when the averaged Rényi divergence is `⊤`. -/
theorem frakTEReal_of_eq_top {α : ℝ≥0∞} {P ν : Measure S} {p q : Kernel S Wh}
    (g : S → Wh → ℝ) (hdiv : ∫⁻ s, renyiDiv α (p s) (q s) ∂ν = ⊤) :
    frakTEReal α P ν p q g = ⊤ := by
  rw [frakTEReal_def, ite_eq_left_iff.mpr fun h ↦ (h hdiv).elim]

/-- Power-moment variant of `frakTEReal` using `ENNReal.ofReal (f x.1 x.2) ^ r` directly,
preserving exact `0 ^ r = 0` behavior without `Real.log 0 = 0` artifacts. -/
noncomputable def frakTRpowEReal (α : ℝ≥0∞) (P ν : Measure S) (p q : Kernel S Wh)
    (f : S → Wh → ℝ) (r : ℝ) : EReal :=
  if ∫⁻ s, renyiDiv α (p s) (q s) ∂ν = ⊤ then ⊤
  else ((∫⁻ s, renyiDiv α (p s) (q s) ∂ν : ℝ≥0∞) : EReal) +
    ENNReal.log (∫⁻ x : S × Wh, ENNReal.ofReal (f x.1 x.2) ^ r ∂(P ⊗ₘ q))

/-- Definitional unfolding of `frakTRpowEReal`. -/
theorem frakTRpowEReal_def (α : ℝ≥0∞) (P ν : Measure S) (p q : Kernel S Wh)
    (f : S → Wh → ℝ) (r : ℝ) :
    frakTRpowEReal α P ν p q f r =
      if ∫⁻ s, renyiDiv α (p s) (q s) ∂ν = ⊤ then ⊤
      else ((∫⁻ s, renyiDiv α (p s) (q s) ∂ν : ℝ≥0∞) : EReal) +
        ENNReal.log (∫⁻ x : S × Wh, ENNReal.ofReal (f x.1 x.2) ^ r ∂(P ⊗ₘ q)) := by rfl

/-- Evaluation of `frakTRpowEReal` when the averaged Rényi divergence is finite. -/
theorem frakTRpowEReal_of_ne_top {α : ℝ≥0∞} {P ν : Measure S} {p q : Kernel S Wh}
    (f : S → Wh → ℝ) (r : ℝ) (hdiv : ∫⁻ s, renyiDiv α (p s) (q s) ∂ν ≠ ⊤) :
    frakTRpowEReal α P ν p q f r = ((∫⁻ s, renyiDiv α (p s) (q s) ∂ν : ℝ≥0∞) : EReal) +
      ENNReal.log (∫⁻ x : S × Wh, ENNReal.ofReal (f x.1 x.2) ^ r ∂(P ⊗ₘ q)) := by
  rw [frakTRpowEReal_def, ite_eq_right_iff.mpr fun h ↦ (hdiv h).elim]

/-- Evaluation of `frakTRpowEReal` when the averaged Rényi divergence is `⊤`. -/
theorem frakTRpowEReal_of_eq_top {α : ℝ≥0∞} {P ν : Measure S} {p q : Kernel S Wh}
    (f : S → Wh → ℝ) (r : ℝ) (hdiv : ∫⁻ s, renyiDiv α (p s) (q s) ∂ν = ⊤) :
    frakTRpowEReal α P ν p q f r = ⊤ := by
  rw [frakTRpowEReal_def, ite_eq_left_iff.mpr fun h ↦ (h hdiv).elim]

/-- On strictly positive `f`, `frakTRpowEReal` agrees with `frakTEReal` at
`r * Real.log (f s w)`. -/
theorem frakTRpowEReal_eq_frakTEReal (α : ℝ≥0∞) (P ν : Measure S) (p q : Kernel S Wh)
    {f : S → Wh → ℝ} (hf : ∀ s w, 0 < f s w) (r : ℝ) :
    frakTRpowEReal α P ν p q f r =
      frakTEReal α P ν p q (fun s w ↦ r * Real.log (f s w)) := by
  have hint_eq : (∫⁻ x : S × Wh, ENNReal.ofReal (f x.1 x.2) ^ r ∂(P ⊗ₘ q)) =
      ∫⁻ x : S × Wh, EReal.exp (((r * Real.log (f x.1 x.2) : ℝ) : EReal)) ∂(P ⊗ₘ q) :=
    lintegral_congr fun x ↦ by
      rw [ENNReal.rpow_eq_exp_mul_log, ENNReal.log_ofReal_of_pos (hf x.1 x.2), ← EReal.coe_mul]
  rw [frakTRpowEReal_def, frakTEReal_def, hint_eq]

/-- At `α = 1`, for a finite measure `ν` and finite kernels `p, q` with
`CountableOrCountablyGenerated S Wh`, the averaged divergence in `frakTEReal 1` equals
`klDiv (ν ⊗ₘ p) (ν ⊗ₘ q)`. -/
theorem frakTEReal_one [MeasurableSpace.CountableOrCountablyGenerated S Wh]
    (P ν : Measure S) [IsFiniteMeasure ν] (p q : Kernel S Wh)
    [IsFiniteKernel p] [IsFiniteKernel q] (g : S → Wh → ℝ) :
    frakTEReal 1 P ν p q g =
      if klDiv (ν ⊗ₘ p) (ν ⊗ₘ q) = ⊤ then ⊤
      else (klDiv (ν ⊗ₘ p) (ν ⊗ₘ q) : EReal) +
        ENNReal.log (∫⁻ x : S × Wh, EReal.exp (g x.1 x.2 : EReal) ∂(P ⊗ₘ q)) := by
  have hdiv : ∫⁻ s, renyiDiv 1 (p s) (q s) ∂ν = klDiv (ν ⊗ₘ p) (ν ⊗ₘ q) := by
    simp_rw [renyiDiv_one]; exact TauCeti.klDiv_compProd_right.symm
  rw [frakTEReal_def, hdiv]

end FrakT

section RateDistortionGeneral
variable {S W Wh : Type*} [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace Wh]

/-- General rate-distortion function $\mathfrak{RD}(\varepsilon; Q, d)$ in `ℝ≥0∞` (empty feasible
sets evaluate to `⊤`). -/
noncomputable def rdDistortion (Q : Measure (S × W)) (d : S → W → Wh → ℝ) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (p : Kernel S Wh) (_ : IsMarkovKernel p)
    (_ : Integrable (fun z : (S × W) × Wh ↦ d z.1.1 z.1.2 z.2)
          (Q ⊗ₘ (p.comap Prod.fst measurable_fst)) ∧
        ∫ z : (S × W) × Wh, d z.1.1 z.1.2 z.2 ∂(Q ⊗ₘ (p.comap Prod.fst measurable_fst)) ≤ ε),
    mutualInfo (Q.fst ⊗ₘ p)

/-- Definitional unfolding of `rdDistortion`. -/
theorem rdDistortion_def (Q : Measure (S × W)) (d : S → W → Wh → ℝ) (ε : ℝ) :
    rdDistortion Q d ε =
      ⨅ (p : Kernel S Wh) (_ : IsMarkovKernel p)
        (_ : Integrable (fun z : (S × W) × Wh ↦ d z.1.1 z.1.2 z.2)
              (Q ⊗ₘ (p.comap Prod.fst measurable_fst)) ∧
            ∫ z : (S × W) × Wh, d z.1.1 z.1.2 z.2
              ∂(Q ⊗ₘ (p.comap Prod.fst measurable_fst)) ≤ ε),
        mutualInfo (Q.fst ⊗ₘ p) := by rfl

/-- Any feasible Markov kernel `p` gives an upper bound on `rdDistortion Q d ε`. -/
theorem rdDistortion_le_mutualInfo {Q : Measure (S × W)} {d : S → W → Wh → ℝ} {ε : ℝ}
    (p : Kernel S Wh) [IsMarkovKernel p]
    (hint : Integrable (fun z : (S × W) × Wh ↦ d z.1.1 z.1.2 z.2)
      (Q ⊗ₘ (p.comap Prod.fst measurable_fst)))
    (hle : ∫ z : (S × W) × Wh, d z.1.1 z.1.2 z.2
      ∂(Q ⊗ₘ (p.comap Prod.fst measurable_fst)) ≤ ε) :
    rdDistortion Q d ε ≤ mutualInfo (Q.fst ⊗ₘ p) :=
  iInf_le_of_le p (iInf_le_of_le inferInstance (iInf_le_of_le ⟨hint, hle⟩ le_rfl))

/-- Antitonicity of `rdDistortion Q d ε` in `ε`. -/
theorem rdDistortion_antitone (Q : Measure (S × W)) (d : S → W → Wh → ℝ)
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) : rdDistortion Q d ε₂ ≤ rdDistortion Q d ε₁ :=
  le_iInf fun p ↦ le_iInf fun hp ↦ le_iInf fun h ↦
    iInf_le_of_le p (iInf_le_of_le hp (iInf_le_of_le ⟨h.1, h.2.trans hε⟩ le_rfl))

/-- When no Markov kernel satisfies the distortion constraint, `rdDistortion Q d ε = ⊤`. -/
theorem rdDistortion_eq_top_of_empty {Q : Measure (S × W)} {d : S → W → Wh → ℝ} {ε : ℝ}
    (hempty : ∀ (p : Kernel S Wh), IsMarkovKernel p →
      ¬ (Integrable (fun z : (S × W) × Wh ↦ d z.1.1 z.1.2 z.2)
            (Q ⊗ₘ (p.comap Prod.fst measurable_fst)) ∧
          ∫ z : (S × W) × Wh, d z.1.1 z.1.2 z.2
            ∂(Q ⊗ₘ (p.comap Prod.fst measurable_fst)) ≤ ε)) :
    rdDistortion Q d ε = ⊤ :=
  eq_top_iff.2 (le_iInf fun p ↦ le_iInf fun hp ↦ le_iInf fun h ↦ absurd h (hempty p hp))

/-- Vicinity-supremum distortion rate-distortion function in `ℝ≥0∞`. -/
noncomputable def rdDistortionSup (P : Measure (S × W)) (d : S → W → Wh → ℝ) (δ ε : ℝ) : ℝ≥0∞ :=
  ⨆ (Q : Measure (S × W)) (_ : Q ∈ gDeltaSet P δ), rdDistortion Q d ε

/-- Definitional unfolding of `rdDistortionSup`. -/
theorem rdDistortionSup_def (P : Measure (S × W)) (d : S → W → Wh → ℝ) (δ ε : ℝ) :
    rdDistortionSup P d δ ε =
      ⨆ (Q : Measure (S × W)) (_ : Q ∈ gDeltaSet P δ), rdDistortion Q d ε := by rfl

/-- Every `Q ∈ gDeltaSet P δ` has `rdDistortion Q d ε ≤ rdDistortionSup P d δ ε`. -/
theorem rdDistortion_le_rdDistortionSup {P Q : Measure (S × W)} {d : S → W → Wh → ℝ} {δ ε : ℝ}
    (hQ : Q ∈ gDeltaSet P δ) : rdDistortion Q d ε ≤ rdDistortionSup P d δ ε :=
  le_iSup_of_le Q (le_iSup_of_le hQ le_rfl)

/-- Antitonicity of `rdDistortionSup P d δ ε` in `ε`. -/
theorem rdDistortionSup_antitone_eps (P : Measure (S × W)) (d : S → W → Wh → ℝ)
    (δ : ℝ) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) : rdDistortionSup P d δ ε₂ ≤ rdDistortionSup P d δ ε₁ :=
  iSup₂_le fun Q hQ ↦ (rdDistortion_antitone Q d hε).trans (rdDistortion_le_rdDistortionSup hQ)

/-- Antitonicity of `rdDistortionSup P d δ ε` for `0 < δ₁ ≤ δ₂`. -/
theorem rdDistortionSup_antitone_delta (P : Measure (S × W)) (d : S → W → Wh → ℝ)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂) (ε : ℝ) :
    rdDistortionSup P d δ₂ ε ≤ rdDistortionSup P d δ₁ ε :=
  iSup₂_le fun _ hQ ↦ rdDistortion_le_rdDistortionSup (gDeltaSet_antitone P hδ₁ hδ hQ)

end RateDistortionGeneral

section RateDistortionGen
variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W] {n : ℕ}

/-- Generalization-error rate-distortion function $\mathfrak{RD}(\varepsilon; Q)$ in `ℝ≥0∞`. -/
noncomputable def rdGen (Q : Measure ((Fin n → Z) × W)) (μ : Measure Z)
    (ℓ : Z → W → ℝ) (ε : ℝ) : ℝ≥0∞ :=
  rdDistortion Q (fun s w wh ↦ genError μ ℓ s w - genError μ ℓ s wh) ε

/-- Definitional unfolding of `rdGen`. -/
theorem rdGen_def (Q : Measure ((Fin n → Z) × W)) (μ : Measure Z)
    (ℓ : Z → W → ℝ) (ε : ℝ) :
    rdGen Q μ ℓ ε = rdDistortion Q (fun s w wh ↦ genError μ ℓ s w - genError μ ℓ s wh) ε := by rfl

/-- Any feasible Markov kernel `p` gives an upper bound on `rdGen Q μ ℓ ε`. -/
theorem rdGen_le_mutualInfo {Q : Measure ((Fin n → Z) × W)} {μ : Measure Z}
    {ℓ : Z → W → ℝ} {ε : ℝ} (p : Kernel (Fin n → Z) W) [IsMarkovKernel p]
    (hint : Integrable
      (fun z : ((Fin n → Z) × W) × W ↦ genError μ ℓ z.1.1 z.1.2 - genError μ ℓ z.1.1 z.2)
      (Q ⊗ₘ (p.comap Prod.fst measurable_fst)))
    (hle : ∫ z : ((Fin n → Z) × W) × W, genError μ ℓ z.1.1 z.1.2 - genError μ ℓ z.1.1 z.2
      ∂(Q ⊗ₘ (p.comap Prod.fst measurable_fst)) ≤ ε) :
    rdGen Q μ ℓ ε ≤ mutualInfo (Q.fst ⊗ₘ p) := rdDistortion_le_mutualInfo p hint hle

/-- Antitonicity of `rdGen Q μ ℓ ε` in `ε`. -/
theorem rdGen_antitone (Q : Measure ((Fin n → Z) × W)) (μ : Measure Z)
    (ℓ : Z → W → ℝ) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) : rdGen Q μ ℓ ε₂ ≤ rdGen Q μ ℓ ε₁ :=
  rdDistortion_antitone Q _ hε

/-- When no Markov kernel satisfies the generalization-distortion constraint,
`rdGen Q μ ℓ ε = ⊤`. -/
theorem rdGen_eq_top_of_empty {Q : Measure ((Fin n → Z) × W)} {μ : Measure Z}
    {ℓ : Z → W → ℝ} {ε : ℝ}
    (hempty : ∀ (p : Kernel (Fin n → Z) W), IsMarkovKernel p →
      ¬ (Integrable
            (fun z : ((Fin n → Z) × W) × W ↦ genError μ ℓ z.1.1 z.1.2 - genError μ ℓ z.1.1 z.2)
            (Q ⊗ₘ (p.comap Prod.fst measurable_fst)) ∧
          ∫ z : ((Fin n → Z) × W) × W, genError μ ℓ z.1.1 z.1.2 - genError μ ℓ z.1.1 z.2
            ∂(Q ⊗ₘ (p.comap Prod.fst measurable_fst)) ≤ ε)) :
    rdGen Q μ ℓ ε = ⊤ :=
  rdDistortion_eq_top_of_empty hempty

/-- Vicinity-supremum generalization-error rate-distortion function
$R(\delta, \varepsilon) = \sup_{Q \in \mathcal{G}_{S,W}^\delta} \mathfrak{RD}(\varepsilon; Q)$
in `ℝ≥0∞`. -/
noncomputable def rdGenSup (P : Measure ((Fin n → Z) × W)) (μ : Measure Z)
    (ℓ : Z → W → ℝ) (δ ε : ℝ) : ℝ≥0∞ :=
  rdDistortionSup P (fun s w wh ↦ genError μ ℓ s w - genError μ ℓ s wh) δ ε

/-- Definitional unfolding of `rdGenSup`. -/
theorem rdGenSup_def (P : Measure ((Fin n → Z) × W)) (μ : Measure Z)
    (ℓ : Z → W → ℝ) (δ ε : ℝ) :
    rdGenSup P μ ℓ δ ε =
      rdDistortionSup P (fun s w wh ↦ genError μ ℓ s w - genError μ ℓ s wh) δ ε := by rfl

/-- Every `Q ∈ gDeltaSet P δ` has `rdGen Q μ ℓ ε ≤ rdGenSup P μ ℓ δ ε`. -/
theorem rdGen_le_rdGenSup {P Q : Measure ((Fin n → Z) × W)} {μ : Measure Z}
    {ℓ : Z → W → ℝ} {δ ε : ℝ} (hQ : Q ∈ gDeltaSet P δ) : rdGen Q μ ℓ ε ≤ rdGenSup P μ ℓ δ ε :=
  rdDistortion_le_rdDistortionSup hQ

/-- Antitonicity of `rdGenSup P μ ℓ δ ε` in `ε`. -/
theorem rdGenSup_antitone_eps (P : Measure ((Fin n → Z) × W)) (μ : Measure Z)
    (ℓ : Z → W → ℝ) (δ : ℝ) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    rdGenSup P μ ℓ δ ε₂ ≤ rdGenSup P μ ℓ δ ε₁ := rdDistortionSup_antitone_eps P _ δ hε

/-- Antitonicity of `rdGenSup P μ ℓ δ ε` for `0 < δ₁ ≤ δ₂`. -/
theorem rdGenSup_antitone_delta (P : Measure ((Fin n → Z) × W)) (μ : Measure Z)
    (ℓ : Z → W → ℝ) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂) (ε : ℝ) :
    rdGenSup P μ ℓ δ₂ ε ≤ rdGenSup P μ ℓ δ₁ ε := rdDistortionSup_antitone_delta P _ hδ₁ hδ ε

end RateDistortionGen

section Witness

private lemma uniformBool_prod_singleton (a b : Bool) :
    (uniformBoolMeasure.prod uniformBoolMeasure) {(a, b)} = (4 : ℝ≥0∞)⁻¹ := by
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, uniformBoolMeasure_singleton,
    uniformBoolMeasure_singleton, ← ENNReal.mul_inv (by simp) (by simp)]
  norm_num

private lemma lintegral_uniformBool_prod (g : Bool → Bool → ℝ≥0∞) :
    ∫⁻ x : Bool × Bool, g x.1 x.2 ∂(uniformBoolMeasure.prod uniformBoolMeasure) =
      (g false false + g false true + g true false + g true true) * (4 : ℝ≥0∞)⁻¹ := by
  rw [lintegral_fintype]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, uniformBool_prod_singleton]; ring

private lemma renyiDiv_two_dirac_uniformBool (s : Bool) :
    renyiDiv 2 (Measure.dirac s) uniformBoolMeasure = ENNReal.ofReal (Real.log 2) := by
  have hac : Measure.dirac s ≪ uniformBoolMeasure := Measure.AbsolutelyContinuous.mk fun A _ hA ↦ by
    by_cases hsA : s ∈ A
    · have h0 := measure_mono_null (Set.singleton_subset_iff.2 hsA) hA
      rw [uniformBoolMeasure_singleton] at h0; simp at h0
    · simp [Measure.dirac_apply' _ MeasurableSet.of_discrete, hsA]
  have hH : hellingerIntegral 2 (Measure.dirac s) uniformBoolMeasure = 2 := by
    rw [hellingerIntegral_fintype_of_ac (by norm_num) hac]
    have hfilt : Finset.univ.filter (fun x : Bool ↦ 0 < uniformBoolMeasure {x}) = Finset.univ := by
      ext x; simp [uniformBoolMeasure_singleton]
    rw [hfilt, Fintype.sum_bool, show (1 - 2 : ℝ) = -1 by norm_num,
      ENNReal.rpow_neg_one, ENNReal.rpow_neg_one]
    cases s <;> simp [uniformBoolMeasure_singleton]
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, renyiDiv_ofReal (by norm_num) (by norm_num),
    hH, ENNReal.log_pos_real two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat]
  norm_num

private lemma witness_frakT :
    let p : Kernel Bool Bool := Kernel.id
    let q : Kernel Bool Bool := Kernel.const Bool uniformBoolMeasure
    let P : Measure Bool := uniformBoolMeasure
    let f : Bool → Bool → ℝ := fun s w ↦ if s = w then 2 else 1
    let f₀ : Bool → Bool → ℝ := fun s w ↦ if s = w then 1 else 0
    frakTRpowEReal 2 P P p q f 2 = frakTEReal 2 P P p q (fun s w ↦ 2 * Real.log (f s w)) ∧
      frakTRpowEReal 2 P P p q f 2 ≠ ⊤ ∧ frakTRpowEReal 2 P P p q f 2 ≠ ⊥ ∧
      frakTRpowEReal 2 P P p q f₀ 2 <
        frakTEReal 2 P P p q (fun s w ↦ 2 * Real.log (f₀ s w)) := by
  intro p q P f f₀
  have hdiv_int : ∫⁻ s, renyiDiv 2 (p s) (q s) ∂P = ENNReal.ofReal (Real.log 2) := by
    dsimp only [p, q]
    simp_rw [Kernel.id_apply, Kernel.const_apply, renyiDiv_two_dirac_uniformBool]
    rw [lintegral_const, measure_univ, mul_one]
  have hPq : P ⊗ₘ q = uniformBoolMeasure.prod uniformBoolMeasure := by
    rw [show q = Kernel.const Bool uniformBoolMeasure from rfl, Measure.compProd_const]
  have hf_int : ∫⁻ x : Bool × Bool, ENNReal.ofReal (f x.1 x.2) ^ (2 : ℝ) ∂(P ⊗ₘ q) = 5 / 2 := by
    rw [hPq, lintegral_uniformBool_prod (fun a b ↦ ENNReal.ofReal (f a b) ^ (2 : ℝ))]
    simp only [f]; norm_num
    rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (by simp) (by simp))
      (ENNReal.div_ne_top (by simp) (by simp)), ENNReal.toReal_mul, ENNReal.toReal_div]; norm_num
  have hf0_lhs : ∫⁻ x : Bool × Bool, ENNReal.ofReal (f₀ x.1 x.2) ^ (2 : ℝ) ∂(P ⊗ₘ q) = 1 / 2 := by
    rw [hPq, lintegral_uniformBool_prod (fun a b ↦ ENNReal.ofReal (f₀ a b) ^ (2 : ℝ))]
    simp only [f₀]; norm_num
    rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (by simp) (by simp)) (by simp),
      ENNReal.toReal_mul]; norm_num
  have hf0_rhs : ∫⁻ x : Bool × Bool, EReal.exp (((2 * Real.log (f₀ x.1 x.2) : ℝ) : EReal))
      ∂(P ⊗ₘ q) = 1 := by
    have hc : ∀ x : Bool × Bool, EReal.exp (((2 * Real.log (f₀ x.1 x.2) : ℝ) : EReal)) = 1 :=
      fun ⟨b₁, b₂⟩ ↦ by cases b₁ <;> cases b₂ <;> simp [f₀]
    simp_rw [hc]; rw [lintegral_const, measure_univ, mul_one]
  refine ⟨frakTRpowEReal_eq_frakTEReal 2 P P p q (fun s w ↦ by dsimp [f]; split_ifs <;> norm_num) 2,
    ?_, ?_, ?_⟩
  · rw [frakTRpowEReal_of_ne_top _ _ (hdiv_int.trans_ne ENNReal.ofReal_ne_top), hdiv_int, hf_int]
    exact EReal.add_ne_top (EReal.coe_ne_top _)
      (mt ENNReal.log_eq_top_iff.mp (ENNReal.div_ne_top (by simp) (by simp)))
  · rw [frakTRpowEReal_of_ne_top _ _ (hdiv_int.trans_ne ENNReal.ofReal_ne_top), hdiv_int, hf_int]
    exact EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, mt ENNReal.log_eq_bot_iff.mp (by norm_num)⟩
  · rw [frakTRpowEReal_of_ne_top _ _ (hdiv_int.trans_ne ENNReal.ofReal_ne_top),
      frakTEReal_of_ne_top _ (hdiv_int.trans_ne ENNReal.ofReal_ne_top), hdiv_int, hf0_lhs, hf0_rhs,
      ENNReal.log_one, EReal.coe_ennreal_ofReal, max_eq_left (Real.log_nonneg (by norm_num))]
    exact EReal.add_lt_add_left_coe (ENNReal.log_lt_zero_iff.mpr (by norm_num)) (Real.log 2)

private lemma witness_rdGen :
    let ℓ : Bool → Bool → ℝ := fun z w ↦ if z = w then 0 else 1
    let μ : Measure Bool := uniformBoolMeasure
    let Q : Measure ((Fin 1 → Bool) × Bool) :=
      diagonalBoolMeasure.map (Prod.map (fun (b : Bool) (_ : Fin 1) ↦ b) id)
    rdGen Q μ ℓ 0 < ⊤ ∧ rdGen Q μ ℓ (1 / 2) = 0 ∧
      rdGen Q μ ℓ (-3) = ⊤ ∧ rdGen Q μ ℓ 0 ≤ rdGenSup Q μ ℓ (1 / 2) 0 := by
  intro ℓ μ Q
  have : IsProbabilityMeasure Q := inferInstance
  have hpop : ∀ b : Bool, popRisk μ ℓ b = 1 / 2 := fun b ↦ by
    rw [popRisk_def, integral_fintype Integrable.of_finite, Fintype.sum_bool]
    cases b <;> simp [ℓ, μ, Measure.real, smul_eq_mul]
  have hQ_map : Q = uniformBoolMeasure.map (fun b : Bool ↦ ((fun _ : Fin 1 ↦ b), b)) := by
    dsimp only [Q]; rw [diagonalBoolMeasure_def, Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  have hp₀ : rdGen Q μ ℓ 0 < ⊤ := by
    let p₀ : Kernel (Fin 1 → Bool) Bool :=
      Kernel.deterministic (fun s : Fin 1 → Bool ↦ s 0) (measurable_pi_apply 0)
    have hae : (fun z : ((Fin 1 → Bool) × Bool) × Bool ↦
          genError μ ℓ z.1.1 z.1.2 - genError μ ℓ z.1.1 z.2) =ᵐ[
        Q ⊗ₘ (p₀.comap Prod.fst measurable_fst)] 0 := by
      rw [Filter.EventuallyEq, Measure.ae_compProd_iff MeasurableSet.of_discrete, hQ_map,
        ae_map_iff (by fun_prop) MeasurableSet.of_discrete]
      exact ae_of_all _ fun b ↦ by simp [p₀, Kernel.comap_apply, Kernel.deterministic_apply]
    have hle : ∫ z : ((Fin 1 → Bool) × Bool) × Bool,
        genError μ ℓ z.1.1 z.1.2 - genError μ ℓ z.1.1 z.2
        ∂(Q ⊗ₘ (p₀.comap Prod.fst measurable_fst)) ≤ 0 := by rw [integral_congr_ae hae]; simp
    have hQfst : Q.fst = uniformBoolMeasure.map (fun (b : Bool) (_ : Fin 1) ↦ b) := by
      rw [Measure.fst, hQ_map, Measure.map_map measurable_fst (by fun_prop)]; rfl
    have hQp₀ : Q.fst ⊗ₘ p₀ = Q := by
      ext s _
      rw [Measure.compProd_apply MeasurableSet.of_discrete, hQfst,
        lintegral_map (Kernel.measurable_kernel_prodMk_left (κ := p₀) MeasurableSet.of_discrete)
          (by fun_prop)]
      simp_rw [p₀, Kernel.deterministic_apply,
        Measure.dirac_apply' _ (measurable_prodMk_left MeasurableSet.of_discrete)]
      rw [hQ_map, Measure.map_apply (by fun_prop) MeasurableSet.of_discrete,
        ← lintegral_indicator_one MeasurableSet.of_discrete]; rfl
    have hrd : rdGen Q μ ℓ 0 ≤ mutualInfo Q := by
      simpa [hQp₀] using rdGen_le_mutualInfo p₀ Integrable.of_finite hle
    have hmi : mutualInfo Q ≤ ENNReal.ofReal (Real.log 2) := by
      rw [← mutualInfo_diagonalBoolMeasure]
      exact mutualInfo_map_prodMap_le diagonalBoolMeasure (by fun_prop) measurable_id
    exact (hrd.trans hmi).trans_lt ENNReal.ofReal_lt_top
  have hhalf : rdGen Q μ ℓ (1 / 2) = 0 := by
    let pconst : Kernel (Fin 1 → Bool) Bool := Kernel.const _ (Measure.dirac false)
    have hle : ∫ z : ((Fin 1 → Bool) × Bool) × Bool,
        genError μ ℓ z.1.1 z.1.2 - genError μ ℓ z.1.1 z.2
        ∂(Q ⊗ₘ (pconst.comap Prod.fst measurable_fst)) ≤ 1 / 2 := by
      rw [Measure.integral_compProd Integrable.of_finite]
      simp only [Kernel.comap_apply, Kernel.const_apply, integral_dirac, pconst]
      rw [hQ_map, integral_map (by fun_prop) Measurable.of_discrete.aestronglyMeasurable,
        integral_fintype Integrable.of_finite, Fintype.sum_bool]
      simp [genError_def, hpop, empRisk_def, ℓ, Measure.real, smul_eq_mul]
    have hrd := rdGen_le_mutualInfo pconst Integrable.of_finite hle
    have : IsProbabilityMeasure Q.fst := inferInstance
    rw [show pconst = Kernel.const _ (Measure.dirac false) from rfl, Measure.compProd_const,
      mutualInfo_prod] at hrd
    exact le_antisymm hrd zero_le
  have hinfeas : rdGen Q μ ℓ (-3) = ⊤ := by
    refine rdDistortion_eq_top_of_empty fun p hp ⟨hint, hle⟩ ↦ ?_
    have : IsProbabilityMeasure (Q ⊗ₘ (p.comap Prod.fst measurable_fst)) := inferInstance
    have hIcc : ∀ z w : Bool, ℓ z w ∈ Set.Icc (0 : ℝ) 1 := fun z w ↦ by
      cases z <;> cases w <;> simp [ℓ]
    have hge : ∀ z : ((Fin 1 → Bool) × Bool) × Bool,
        (-2 : ℝ) ≤ genError μ ℓ z.1.1 z.1.2 - genError μ ℓ z.1.1 z.2 := fun z ↦ by
      have h1 : |genError μ ℓ z.1.1 z.1.2| ≤ 1 - 0 := abs_genError_le_of_mem_Icc (n := 1) le_rfl
        Measurable.of_discrete.aemeasurable (ae_of_all _ fun b ↦ hIcc b _) (fun i ↦ hIcc _ _)
      have h2 : |genError μ ℓ z.1.1 z.2| ≤ 1 - 0 := abs_genError_le_of_mem_Icc (n := 1) le_rfl
        Measurable.of_discrete.aemeasurable (ae_of_all _ fun b ↦ hIcc b _) (fun i ↦ hIcc _ _)
      have h1' := (abs_le.mp h1).1; have h2' := (abs_le.mp h2).2; linarith
    have hInt_ge : (-2 : ℝ) ≤ ∫ z : ((Fin 1 → Bool) × Bool) × Bool,
        genError μ ℓ z.1.1 z.1.2 - genError μ ℓ z.1.1 z.2
        ∂(Q ⊗ₘ (p.comap Prod.fst measurable_fst)) := by
      simpa using integral_mono_ae (integrable_const (-2 : ℝ)) hint (ae_of_all _ hge)
    linarith
  exact ⟨hp₀, hhalf, hinfeas, rdGen_le_rdGenSup (self_mem_gDeltaSet Q (by norm_num) (by norm_num))⟩

/-- Explicit witness on `Bool` evaluating every definition in this module across positive, zero,
boundary, and infeasible regimes. -/
theorem exists_nontrivial_defs_witness :
    Nontrivial Bool ∧
      (let ℓ : Bool → Bool → ℝ := fun z w ↦ if z = w then 0 else 1
       let μ : Measure Bool := uniformBoolMeasure
       let s0 : Fin 2 → Bool := fun _ ↦ false
       popRisk μ ℓ false = 1 / 2 ∧ empRisk ℓ s0 false = 0 ∧
         genError μ ℓ s0 false = 1 / 2 ∧
         trajGenError μ ℓ s0 Finset.univ (fun _ : Fin 2 ↦ false) = 1 / 2 ∧
         HasSubgaussianMGF (fun s : Fin 2 → Bool ↦ genError μ ℓ s false)
           ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 / 2) (Measure.pi fun _ : Fin 2 ↦ μ)) ∧
      (let P : Measure (Bool × Bool) := uniformBoolMeasure.prod uniformBoolMeasure
       let f : Bool → Bool → ℝ := fun p₁ p₂ ↦ if p₁ = p₂ then 1 else 0
       let Δ : Bool → Bool → ℝ := fun _ _ ↦ 1 / 2
       diagonalBoolMeasure ∈ gDeltaSet P (1 / 2) ∧ diagonalBoolMeasure ∉ gDeltaSet P (3 / 4) ∧
         diagonalBoolMeasure ∈ fDeltaSet P (1 / 2) f Δ ∧ P ∉ fDeltaSet P (1 / 2) f Δ) ∧
      (let p : Kernel Bool Bool := Kernel.id
       let q : Kernel Bool Bool := Kernel.const Bool uniformBoolMeasure
       let P : Measure Bool := uniformBoolMeasure
       let f : Bool → Bool → ℝ := fun s w ↦ if s = w then 2 else 1
       let f₀ : Bool → Bool → ℝ := fun s w ↦ if s = w then 1 else 0
       frakTRpowEReal 2 P P p q f 2 = frakTEReal 2 P P p q (fun s w ↦ 2 * Real.log (f s w)) ∧
         frakTRpowEReal 2 P P p q f 2 ≠ ⊤ ∧ frakTRpowEReal 2 P P p q f 2 ≠ ⊥ ∧
         frakTRpowEReal 2 P P p q f₀ 2 <
           frakTEReal 2 P P p q (fun s w ↦ 2 * Real.log (f₀ s w))) ∧
      (let ℓ : Bool → Bool → ℝ := fun z w ↦ if z = w then 0 else 1
       let μ : Measure Bool := uniformBoolMeasure
       let Q : Measure ((Fin 1 → Bool) × Bool) :=
         diagonalBoolMeasure.map (Prod.map (fun (b : Bool) (_ : Fin 1) ↦ b) id)
       rdGen Q μ ℓ 0 < ⊤ ∧ rdGen Q μ ℓ (1 / 2) = 0 ∧
         rdGen Q μ ℓ (-3) = ⊤ ∧ rdGen Q μ ℓ 0 ≤ rdGenSup Q μ ℓ (1 / 2) 0) := by
  refine ⟨inferInstance, ?_, ?_, witness_frakT, witness_rdGen⟩
  · intro ℓ μ s0
    have hpop : popRisk μ ℓ false = 1 / 2 := by
      rw [popRisk_def, integral_fintype Integrable.of_finite, Fintype.sum_bool]
      simp [ℓ, μ, Measure.real, smul_eq_mul]
    have hemp : empRisk ℓ s0 false = 0 := by simp [empRisk_def, ℓ, s0]
    have hgen : genError μ ℓ s0 false = 1 / 2 := by rw [genError_def, hpop, hemp, sub_zero]
    have htraj : trajGenError μ ℓ s0 Finset.univ (fun _ : Fin 2 ↦ false) = 1 / 2 := by
      rw [trajGenError_def]; simp [hgen]
    refine ⟨hpop, hemp, hgen, htraj, ?_⟩
    exact genError_hasSubgaussianMGF_of_mem_Icc (n := 2) (by decide)
      Measurable.of_discrete.aemeasurable (ae_of_all _ fun z ↦ by cases z <;> simp [ℓ])
  · intro P f Δ
    have hkl : klDiv diagonalBoolMeasure P = ENNReal.ofReal (Real.log 2) := by
      simpa [mutualInfo_def, fst_diagonalBoolMeasure, snd_diagonalBoolMeasure] using
        mutualInfo_diagonalBoolMeasure
    have hmem1 : diagonalBoolMeasure ∈ gDeltaSet P (1 / 2) := by
      rw [mem_gDeltaSet_iff, hkl, EReal.coe_ennreal_ofReal,
        max_eq_left (Real.log_nonneg (by norm_num))]
      exact ⟨inferInstance, by norm_num⟩
    have hmem2 : diagonalBoolMeasure ∉ gDeltaSet P (3 / 4) := by
      intro hmem; have hle := hmem.2
      rw [hkl, EReal.coe_ennreal_ofReal, max_eq_left (Real.log_nonneg (by norm_num)),
        EReal.coe_le_coe_iff, Real.log_le_log_iff (by norm_num) (by norm_num)] at hle
      norm_num at hle
    have hmem3 : diagonalBoolMeasure ∈ fDeltaSet P (1 / 2) f Δ := by
      refine ⟨hmem1, inferInstance, ae_iff.mpr ?_⟩
      have hsub : {p : Bool × Bool | ¬ 0 < f p.1 p.2 - Δ p.1 p.2} ⊆
          {(false, true), (true, false)} := by
        rintro ⟨b₁, b₂⟩ hb; cases b₁ <;> cases b₂ <;> simp [f, Δ] at hb ⊢ <;> norm_num at hb
      refine measure_mono_null hsub ?_; rw [Set.insert_eq, measure_union_null_iff]; simp
    have hmem4 : P ∉ fDeltaSet P (1 / 2) f Δ := by
      intro hmem
      have h0 : P {(false, true)} = 0 := by
        refine measure_mono_null ?_ (ae_iff.mp (mem_fDeltaSet_iff.mp hmem).2.2)
        intro x hx; simp only [Set.mem_singleton_iff] at hx; subst hx; simp [f, Δ]
      rw [uniformBool_prod_singleton] at h0; simp at h0
    exact ⟨hmem1, hmem2, hmem3, hmem4⟩

end Witness

end Papers.arxiv_2303_05369
