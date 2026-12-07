module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Ghattassi, Nader Masmoudi, Eliot
   Pacherie, "Stability Analysis of a Non-Separable Mean-Field Games for Pedestrian Flow in
   Large Corridors", arXiv:2310.06449, https://arxiv.org/abs/2310.06449. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_06449.Defs

import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic

/-!
# Weighted Fourier Banach Algebra and Japanese-Bracket Convolutions

Forward-backward weighted $L^\infty(\mathbb{R}^2)$ Fourier algebra and Japanese-bracket convolution
estimates on $\mathbb{R}^2$ for Ghattassi, Masmoudi, and Pacherie (`arXiv:2310.06449v2`).

## Main declarations

* `HasPointwiseWeightedBound`, `integrable_of_weightedFourierENorm_lt_top`,
  `memLp_two_of_weightedFourierENorm_lt_top`, `japaneseConvConst`, `exists_japanese_conv_bound`.
* `fbSplitWeight`, `fbDecayWeight_mul_le`, `fbSplitWeight_mul_le`, `freqConv`,
  `weightedFourierNorm_freqConv_le`, `weightedFourierNorm_fourierHat_mul_le`,
  `weightedFourierNorm_five_freqConv_le`.

## Source correspondence

Corresponds to `PaperStabGMP.tex` (`arXiv:2310.06449v2`), Sections
3.2, 3.3.3 (`1091-1098`), and 4.2 (`1367-1389`).

## Formalization Notes

In line 1096, $\min(\varepsilon_1, \varepsilon_2)$ vanishes when
$\varepsilon_2 = 0 < \varepsilon_1$; `fbSplitWeight_mul_le` uses $\varepsilon_1 + \varepsilon_2$
($\varepsilon_1, \varepsilon_2 \ge 0$).
-/

public section
noncomputable section
namespace Papers.arxiv_2310_06449
open Complex Filter MeasureTheory Metric Real Set
open scoped Convolution ENNReal NNReal Real Topology

/-! ### Pointwise vs essential-supremum API for `weightedFourierENorm` and `weightedFourierNorm` -/

/-- Pointwise bound $(1 + \|\xi\|)^k \|F(\xi, t)\| \le M w_{c, T}(\xi, t)$ on $[0, T]$. -/
def HasPointwiseWeightedBound (c T : ℝ) (k : ℕ) {E : Type*} [NormedAddCommGroup E]
    (F : Plane → ℝ → E) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ t ∈ Icc 0 T, ∀ ξ : Plane, (1 + ‖ξ‖) ^ k * ‖F ξ t‖ ≤ M * fbDecayWeight c T ξ t
/-- Logical characterization of `HasPointwiseWeightedBound`. -/
theorem hasPointwiseWeightedBound_iff (c T : ℝ) (k : ℕ) {E : Type*} [NormedAddCommGroup E]
    (F : Plane → ℝ → E) (M : ℝ) : HasPointwiseWeightedBound c T k F M ↔
      0 ≤ M ∧ ∀ t ∈ Icc 0 T, ∀ ξ : Plane, (1 + ‖ξ‖) ^ k * ‖F ξ t‖ ≤ M * fbDecayWeight c T ξ t :=
  Iff.rfl

private theorem one_add_norm_pos (ξ : Plane) : 0 < 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
private theorem one_add_norm_pow_pos (ξ : Plane) (k : ℕ) : 0 < (1 + ‖ξ‖) ^ k :=
  pow_pos (one_add_norm_pos ξ) k
/-- Continuity of $\xi \mapsto w_{c, T}(\xi, t)$ on $\mathbb{R}^2$. -/
theorem continuous_fbDecayWeight (c T t : ℝ) :
    Continuous (fun ξ : Plane ↦ fbDecayWeight c T ξ t) := by simp_rw [fbDecayWeight_def]; fun_prop

section WeightedNormAPI
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private theorem norm_weighted_slice_eq (c T : ℝ) (k : ℕ) (F : Plane → ℝ → E) (ξ : Plane) (t : ℝ) :
    ‖((1 + ‖ξ‖) ^ k / fbDecayWeight c T ξ t) • F ξ t‖ =
      (1 + ‖ξ‖) ^ k * ‖F ξ t‖ / fbDecayWeight c T ξ t := by
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg (one_add_norm_pow_pos ξ k).le
    (fbDecayWeight_pos c T ξ t).le), div_mul_eq_mul_div]
private theorem aestronglyMeasurable_weighted_slice {c T : ℝ} {k : ℕ} {F : Plane → ℝ → E} {t : ℝ}
    (hFm : AEStronglyMeasurable (fun ξ ↦ F ξ t) volume) :
    AEStronglyMeasurable
      (fun ξ : Plane ↦ ((1 + ‖ξ‖) ^ k / fbDecayWeight c T ξ t) • F ξ t) volume :=
  (((continuous_const.add continuous_norm).pow k).div (continuous_fbDecayWeight c T t)
    fun ξ ↦ (fbDecayWeight_pos c T ξ t).ne').aestronglyMeasurable.smul hFm

/-- Characterization of `weightedFourierENorm c T k F ≤ L` by slicewise $L^\infty$ bounds. -/
theorem weightedFourierENorm_le_iff (c T : ℝ) (k : ℕ) (F : Plane → ℝ → E) (L : ℝ≥0∞) :
    weightedFourierENorm c T k F ≤ L ↔ ∀ t ∈ Icc (0 : ℝ) T,
      eLpNorm (fun ξ : Plane ↦ ((1 + ‖ξ‖) ^ k / fbDecayWeight c T ξ t) • F ξ t) ∞ volume ≤ L := by
  rw [weightedFourierENorm_def, iSup₂_le_iff]

private theorem slice_eLpNorm_le_weightedFourierENorm (c T : ℝ) (k : ℕ) (F : Plane → ℝ → E)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    eLpNorm (fun ξ : Plane ↦ ((1 + ‖ξ‖) ^ k / fbDecayWeight c T ξ t) • F ξ t) ∞ volume ≤
      weightedFourierENorm c T k F := by
  rw [weightedFourierENorm_def]
  exact le_biSup (fun s ↦
    eLpNorm (fun ξ : Plane ↦ ((1 + ‖ξ‖) ^ k / fbDecayWeight c T ξ s) • F ξ s) ∞ volume) ht

/-- Automatic a.e. strong measurability of $F(\cdot, t)$ from `weightedFourierENorm c T k F < ⊤`. -/
theorem aestronglyMeasurable_of_weightedFourierENorm_lt_top {c T : ℝ} {k : ℕ} {F : Plane → ℝ → E}
    (hF : weightedFourierENorm c T k F < ⊤) {t : ℝ} (ht : t ∈ Icc 0 T) :
    AEStronglyMeasurable (fun ξ ↦ F ξ t) volume := by
  have hm := aestronglyMeasurable_of_eLpNorm_ne_top
    ((slice_eLpNorm_le_weightedFourierENorm c T k F ht).trans_lt hF).ne
  have hinv : Continuous (fun ξ : Plane ↦ fbDecayWeight c T ξ t / (1 + ‖ξ‖) ^ k) :=
    (continuous_fbDecayWeight c T t).div ((continuous_const.add continuous_norm).pow k)
      fun ξ ↦ (one_add_norm_pow_pos ξ k).ne'
  refine (hinv.aestronglyMeasurable.smul hm).congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
  change (fbDecayWeight c T ξ t / (1 + ‖ξ‖) ^ k) •
    (((1 + ‖ξ‖) ^ k / fbDecayWeight c T ξ t) • F ξ t) = F ξ t
  rw [smul_smul, div_mul_div_cancel₀ (one_add_norm_pow_pos ξ k).ne',
    div_self (fbDecayWeight_pos c T ξ t).ne', one_smul]

/-- Essential-supremum bound on `weightedFourierENorm` from almost-everywhere slice bounds. -/
theorem weightedFourierENorm_le_of_ae_bound {c T : ℝ} {k : ℕ} {F : Plane → ℝ → E} {M : ℝ}
    (hFm : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun ξ ↦ F ξ t) volume)
    (h : ∀ t ∈ Icc 0 T, ∀ᵐ ξ ∂volume, (1 + ‖ξ‖) ^ k * ‖F ξ t‖ ≤ M * fbDecayWeight c T ξ t) :
    weightedFourierENorm c T k F ≤ ENNReal.ofReal M := by
  rw [weightedFourierENorm_le_iff]; intro t ht
  rw [eLpNorm_exponent_top (aestronglyMeasurable_weighted_slice (hFm t ht))]
  refine eLpNormEssSup_le_of_ae_bound ?_
  filter_upwards [h t ht] with ξ hξ
  rwa [norm_weighted_slice_eq, div_le_iff₀ (fbDecayWeight_pos c T ξ t)]

/-- Real-valued `weightedFourierNorm` bound from almost-everywhere frequency bounds on $[0, T]$. -/
theorem weightedFourierNorm_le_of_ae_bound {c T : ℝ} {k : ℕ} {F : Plane → ℝ → E} {M : ℝ}
    (hM : 0 ≤ M) (hFm : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun ξ ↦ F ξ t) volume)
    (h : ∀ t ∈ Icc 0 T, ∀ᵐ ξ ∂volume, (1 + ‖ξ‖) ^ k * ‖F ξ t‖ ≤ M * fbDecayWeight c T ξ t) :
    weightedFourierNorm c T k F ≤ M := by
  rw [weightedFourierNorm_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (weightedFourierENorm_le_of_ae_bound hFm h)).trans (le_of_eq (ENNReal.toReal_ofReal hM))

/-- Pointwise weighted bounds control `weightedFourierENorm` for measurable frequency slices. -/
theorem weightedFourierENorm_le_of_pointwise {c T : ℝ} {k : ℕ} {F : Plane → ℝ → E} {M : ℝ}
    (hFm : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun ξ ↦ F ξ t) volume)
    (h : HasPointwiseWeightedBound c T k F M) : weightedFourierENorm c T k F ≤ ENNReal.ofReal M :=
  weightedFourierENorm_le_of_ae_bound hFm fun t ht ↦ Filter.Eventually.of_forall (h.2 t ht)

/-- Pointwise weighted bounds imply finiteness of `weightedFourierENorm`. -/
theorem weightedFourierENorm_lt_top_of_pointwise {c T : ℝ} {k : ℕ} {F : Plane → ℝ → E} {M : ℝ}
    (hFm : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun ξ ↦ F ξ t) volume)
    (h : HasPointwiseWeightedBound c T k F M) : weightedFourierENorm c T k F < ⊤ :=
  (weightedFourierENorm_le_of_pointwise hFm h).trans_lt ENNReal.ofReal_lt_top

/-- Pointwise weighted bounds control `weightedFourierNorm` for measurable frequency slices. -/
theorem weightedFourierNorm_le_of_pointwise {c T : ℝ} {k : ℕ} {F : Plane → ℝ → E} {M : ℝ}
    (hFm : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun ξ ↦ F ξ t) volume)
    (h : HasPointwiseWeightedBound c T k F M) : weightedFourierNorm c T k F ≤ M :=
  weightedFourierNorm_le_of_ae_bound h.1 hFm fun t ht ↦ Filter.Eventually.of_forall (h.2 t ht)

/-- Almost-everywhere slicewise bound extracted from `weightedFourierENorm c T k F < ⊤`. -/
theorem ae_bound_of_weightedFourierENorm_lt_top {c T : ℝ} {k : ℕ} {F : Plane → ℝ → E}
    (hF : weightedFourierENorm c T k F < ⊤) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ᵐ ξ ∂volume,
      (1 + ‖ξ‖) ^ k * ‖F ξ t‖ ≤ weightedFourierNorm c T k F * fbDecayWeight c T ξ t := by
  have hslice := (eLpNormEssSup_le_eLpNorm_top
    (f := fun ξ : Plane ↦ ((1 + ‖ξ‖) ^ k / fbDecayWeight c T ξ t) • F ξ t) (μ := volume)).trans
    (slice_eLpNorm_le_weightedFourierENorm c T k F ht)
  filter_upwards [ae_le_eLpNormEssSup
    (f := fun ξ : Plane ↦ ((1 + ‖ξ‖) ^ k / fbDecayWeight c T ξ t) • F ξ t) (μ := volume)] with ξ hξ
  have hto := ENNReal.toReal_mono hF.ne (hξ.trans hslice)
  rwa [eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm, ← weightedFourierNorm_def,
    norm_weighted_slice_eq, div_le_iff₀ (fbDecayWeight_pos c T ξ t)] at hto

/-- Everywhere frequency bound for continuous slices when `weightedFourierENorm c T k F < ⊤`. -/
theorem pointwise_bound_of_continuous_of_weightedFourierENorm_lt_top {c T : ℝ} {k : ℕ}
    {F : Plane → ℝ → E} (hF : weightedFourierENorm c T k F < ⊤) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hcont : Continuous (fun ξ ↦ F ξ t)) (ξ : Plane) :
    (1 + ‖ξ‖) ^ k * ‖F ξ t‖ ≤ weightedFourierNorm c T k F * fbDecayWeight c T ξ t := by
  by_contra hlt; push Not at hlt
  let U := {ν : Plane | weightedFourierNorm c T k F * fbDecayWeight c T ν t <
    (1 + ‖ν‖) ^ k * ‖F ν t‖}
  have hU_open : IsOpen U := isOpen_lt (continuous_const.mul (continuous_fbDecayWeight c T t))
    (((continuous_const.add continuous_norm).pow k).mul hcont.norm)
  have hU_zero : volume U = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_bound_of_weightedFourierENorm_lt_top hF ht] with ν hν using not_lt.mpr hν
  exact (hU_open.measure_pos volume ⟨ξ, hlt⟩).ne' hU_zero

/-- Continuous slices upgrade `weightedFourierENorm c T k F < ⊤` to `HasPointwiseWeightedBound`. -/
theorem hasPointwiseWeightedBound_of_continuous {c T : ℝ} {k : ℕ} {F : Plane → ℝ → E}
    (hF : weightedFourierENorm c T k F < ⊤) (hcont : ∀ t ∈ Icc 0 T, Continuous (fun ξ ↦ F ξ t)) :
    HasPointwiseWeightedBound c T k F (weightedFourierNorm c T k F) :=
  ⟨weightedFourierNorm_nonneg c T k F, fun t ht ξ ↦
    pointwise_bound_of_continuous_of_weightedFourierENorm_lt_top hF ht (hcont t ht) ξ⟩

/-- Extended weighted Fourier norm of the zero profile. -/
@[simp] theorem weightedFourierENorm_zero (c T : ℝ) (k : ℕ) :
    weightedFourierENorm c T k (0 : Plane → ℝ → E) = 0 := by simp [weightedFourierENorm_def]
/-- Real weighted Fourier norm of the zero profile. -/
@[simp] theorem weightedFourierNorm_zero (c T : ℝ) (k : ℕ) :
    weightedFourierNorm c T k (0 : Plane → ℝ → E) = 0 := by simp [weightedFourierNorm_def]
/-- Negation invariance of `weightedFourierENorm`. -/
@[simp] theorem weightedFourierENorm_neg (c T : ℝ) (k : ℕ) (F : Plane → ℝ → E) :
    weightedFourierENorm c T k (-F) = weightedFourierENorm c T k F := by
  simp only [weightedFourierENorm_def, Pi.neg_apply, smul_neg]; congr! 3 with t _
  exact eLpNorm_neg (fun ξ : Plane ↦ ((1 + ‖ξ‖) ^ k / fbDecayWeight c T ξ t) • F ξ t) ∞ volume
/-- Negation invariance of `weightedFourierNorm`. -/
@[simp] theorem weightedFourierNorm_neg (c T : ℝ) (k : ℕ) (F : Plane → ℝ → E) :
    weightedFourierNorm c T k (-F) = weightedFourierNorm c T k F := by
  simp [weightedFourierNorm_def]

/-- Triangle inequality for `weightedFourierENorm`. -/
theorem weightedFourierENorm_add_le (c T : ℝ) (k : ℕ) (F G : Plane → ℝ → E) :
    weightedFourierENorm c T k (F + G) ≤
      weightedFourierENorm c T k F + weightedFourierENorm c T k G := by
  rw [weightedFourierENorm_le_iff]; intro t ht
  refine (le_of_eq ?_).trans ((eLpNorm_add_le le_top).trans (add_le_add
    (slice_eLpNorm_le_weightedFourierENorm c T k F ht)
    (slice_eLpNorm_le_weightedFourierENorm c T k G ht)))
  congr 1; ext ξ; simp [smul_add]

/-- Subadditivity of `weightedFourierNorm` under finite `weightedFourierENorm`. -/
theorem weightedFourierNorm_add_le {c T : ℝ} {k : ℕ} {F G : Plane → ℝ → E}
    (hF : weightedFourierENorm c T k F < ⊤) (hG : weightedFourierENorm c T k G < ⊤) :
    weightedFourierNorm c T k (F + G) ≤
      weightedFourierNorm c T k F + weightedFourierNorm c T k G := by
  rw [weightedFourierNorm_def, weightedFourierNorm_def, weightedFourierNorm_def,
    ← ENNReal.toReal_add hF.ne hG.ne]
  exact ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hF, hG⟩).ne
    (weightedFourierENorm_add_le c T k F G)

/-- Monotonicity of `weightedFourierENorm` in the Japanese-bracket exponent $k_1 \le k_2$. -/
theorem weightedFourierENorm_le_of_le (c T : ℝ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (F : Plane → ℝ → E) :
    weightedFourierENorm c T k₁ F ≤ weightedFourierENorm c T k₂ F := by
  by_cases htop : weightedFourierENorm c T k₂ F = ⊤
  · rw [htop]; exact le_top
  rw [weightedFourierENorm_le_iff]; intro t ht
  refine (eLpNorm_mono (g := fun ξ : Plane ↦ ((1 + ‖ξ‖) ^ k₂ / fbDecayWeight c T ξ t) • F ξ t)
    (aestronglyMeasurable_weighted_slice (aestronglyMeasurable_of_weightedFourierENorm_lt_top
      (lt_top_iff_ne_top.mpr htop) ht)) fun ξ ↦ ?_).trans
    (slice_eLpNorm_le_weightedFourierENorm c T k₂ F ht)
  rw [norm_weighted_slice_eq, norm_weighted_slice_eq]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith [norm_nonneg ξ]) hk) (norm_nonneg _))
    (fbDecayWeight_nonneg c T ξ t)

/-- Monotonicity of `weightedFourierNorm` in $k_1 \le k_2$ when the higher norm is finite. -/
theorem weightedFourierNorm_le_of_le {c T : ℝ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {F : Plane → ℝ → E}
    (hF : weightedFourierENorm c T k₂ F < ⊤) :
    weightedFourierNorm c T k₁ F ≤ weightedFourierNorm c T k₂ F := by
  rw [weightedFourierNorm_def, weightedFourierNorm_def]
  exact ENNReal.toReal_mono hF.ne (weightedFourierENorm_le_of_le c T hk F)
end WeightedNormAPI

/-! ### Two-dimensional Japanese-bracket integrability and $L^1 \cap L^2$ slice regularity -/

/-- Integrability of $(1 + \|\nu\|)^{-k}$ on $\mathbb{R}^2$ for every $k \ge 3$. -/
theorem integrable_inv_one_add_norm_pow {k : ℕ} (hk : 3 ≤ k) :
    Integrable (fun ν : Plane ↦ 1 / (1 + ‖ν‖) ^ k) volume := by
  have hfin : (Module.finrank ℝ Plane : ℝ) < (k : ℝ) := by
    rw [finrank_euclideanSpace_fin]; exact_mod_cast (by omega : 2 < k)
  refine (integrable_one_add_norm (E := Plane) (μ := volume) hfin).congr
    (Filter.Eventually.of_forall fun ν ↦ ?_)
  dsimp only; rw [Real.rpow_neg (one_add_norm_pos ν).le, Real.rpow_natCast, one_div]

/-- Square-integrability of $(1 + \|\nu\|)^{-k}$ on $\mathbb{R}^2$ for every $k \ge 2$. -/
theorem memLp_two_inv_one_add_norm_pow {k : ℕ} (hk : 2 ≤ k) :
    MemLp (fun ν : Plane ↦ 1 / (1 + ‖ν‖) ^ k) 2 volume := by
  have hfin : (Module.finrank ℝ Plane : ℝ) < 2 * (k : ℝ) := by
    rw [finrank_euclideanSpace_fin]; norm_num; linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk]
  refine (TauCeti.memLp_two_one_add_norm_rpow_neg (V := Plane) volume hfin).ae_eq
    (Filter.Eventually.of_forall fun ν ↦ ?_)
  dsimp only; rw [Real.rpow_neg (one_add_norm_pos ν).le, Real.rpow_natCast, one_div]

/-- Strict positivity of $\int_{\mathbb{R}^2} (1 + \|\nu\|)^{-k}\,d\nu > 0$ for $k \ge 3$. -/
theorem integral_inv_one_add_norm_pow_pos {k : ℕ} (hk : 3 ≤ k) :
    0 < ∫ ν : Plane, 1 / (1 + ‖ν‖) ^ k := by
  rw [integral_pos_iff_support_of_nonneg (fun ν ↦ by positivity)
    (integrable_inv_one_add_norm_pow hk)]
  have hsupp : Function.support (fun ν : Plane ↦ 1 / (1 + ‖ν‖) ^ k) = univ := by
    ext ν; simp [(one_add_norm_pow_pos ν k).ne']
  rw [hsupp]; exact isOpen_univ.measure_pos volume ⟨0, mem_univ 0⟩

private theorem ae_norm_le_two_div_pow {c T : ℝ} (hc : 0 ≤ c) {k : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Plane → ℝ → E}
    (hF : weightedFourierENorm c T k F < ⊤) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ᵐ ξ ∂volume, ‖F ξ t‖ ≤ 2 * weightedFourierNorm c T k F * (1 / (1 + ‖ξ‖) ^ k) := by
  filter_upwards [ae_bound_of_weightedFourierENorm_lt_top hF ht] with ξ hξ
  have hstep : (1 + ‖ξ‖) ^ k * ‖F ξ t‖ ≤ 2 * weightedFourierNorm c T k F := by
    linarith [mul_le_mul_of_nonneg_left (fbDecayWeight_le_two hc ξ ht)
      (weightedFourierNorm_nonneg c T k F)]
  rw [← le_div_iff₀' (one_add_norm_pow_pos ξ k)] at hstep; rwa [mul_one_div]

/-- Frequency $L^1(\mathbb{R}^2)$ integrability from `weightedFourierENorm < ⊤` ($k \ge 3$). -/
theorem integrable_of_weightedFourierENorm_lt_top {c T : ℝ} (hc : 0 ≤ c) {k : ℕ} (hk : 3 ≤ k)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Plane → ℝ → E}
    (hF : weightedFourierENorm c T k F < ⊤) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (fun ξ ↦ F ξ t) volume :=
  ((integrable_inv_one_add_norm_pow hk).const_mul (2 * weightedFourierNorm c T k F)).mono'
    (aestronglyMeasurable_of_weightedFourierENorm_lt_top hF ht) (ae_norm_le_two_div_pow hc hF ht)

/-- Frequency $L^2(\mathbb{R}^2)$ membership from `weightedFourierENorm < ⊤` ($k \ge 3$). -/
theorem memLp_two_of_weightedFourierENorm_lt_top {c T : ℝ} (hc : 0 ≤ c) {k : ℕ} (hk : 3 ≤ k)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Plane → ℝ → E}
    (hF : weightedFourierENorm c T k F < ⊤) {t : ℝ} (ht : t ∈ Icc 0 T) :
    MemLp (fun ξ ↦ F ξ t) 2 volume :=
  MemLp.mono' ((memLp_two_inv_one_add_norm_pow (by omega : 2 ≤ k)).const_mul
    (2 * weightedFourierNorm c T k F)) (aestronglyMeasurable_of_weightedFourierENorm_lt_top hF ht)
    (ae_norm_le_two_div_pow hc hF ht)

/-! ### Japanese-bracket self-convolution inequality on $\mathbb{R}^2$ -/

/-- Constant $K_k = 2^{k + 1} \int_{\mathbb{R}^2} (1 + \|\nu\|)^{-k}\,d\nu$. -/
def japaneseConvConst (k : ℕ) : ℝ := (2 : ℝ) ^ (k + 1) * ∫ ν : Plane, 1 / (1 + ‖ν‖) ^ k

/-- Unfolding equation for `japaneseConvConst`. -/
theorem japaneseConvConst_def (k : ℕ) :
    japaneseConvConst k = (2 : ℝ) ^ (k + 1) * ∫ ν : Plane, 1 / (1 + ‖ν‖) ^ k := by rfl
/-- Strict positivity of `japaneseConvConst k` for $k \ge 3$. -/
theorem japaneseConvConst_pos {k : ℕ} (hk : 3 ≤ k) : 0 < japaneseConvConst k :=
  mul_pos (by positivity) (integral_inv_one_add_norm_pow_pos hk)

private theorem japanese_conv_pointwise_le (k : ℕ) (ξ ν : Plane) :
    1 / ((1 + ‖ν‖) ^ k * (1 + ‖ξ - ν‖) ^ k) ≤
      ((2 : ℝ) ^ k / (1 + ‖ξ‖) ^ k) * (1 / (1 + ‖ξ - ν‖) ^ k + 1 / (1 + ‖ν‖) ^ k) := by
  have htri : ‖ξ‖ ≤ ‖ν‖ + ‖ξ - ν‖ := by simpa [add_sub_cancel] using norm_add_le ν (ξ - ν)
  have haux (a b : Plane) (ha : ‖ξ‖ / 2 ≤ ‖a‖) : 1 / ((1 + ‖a‖) ^ k * (1 + ‖b‖) ^ k) ≤
      ((2 : ℝ) ^ k / (1 + ‖ξ‖) ^ k) * (1 / (1 + ‖b‖) ^ k + 1 / (1 + ‖a‖) ^ k) := by
    have hpow : 1 / (1 + ‖a‖) ^ k ≤ (2 : ℝ) ^ k / (1 + ‖ξ‖) ^ k := by
      rw [div_le_div_iff₀ (one_add_norm_pow_pos a k) (one_add_norm_pow_pos ξ k), one_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) k
    rw [show 1 / ((1 + ‖a‖) ^ k * (1 + ‖b‖) ^ k) = (1 / (1 + ‖a‖) ^ k) * (1 / (1 + ‖b‖) ^ k)
      by ring]
    exact (mul_le_mul_of_nonneg_right hpow (by positivity)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))
  rcases le_total (‖ξ‖ / 2) ‖ν‖ with hν | hξν
  · exact haux ν (ξ - ν) hν
  · simpa [mul_comm, add_comm] using haux (ξ - ν) ν (by linarith)

/-- Integrability of $\nu \mapsto (1 + \|\nu\|)^{-k} (1 + \|\xi - \nu\|)^{-k}$ for $k \ge 3$. -/
theorem integrable_japanese_conv {k : ℕ} (hk : 3 ≤ k) (ξ : Plane) :
    Integrable (fun ν : Plane ↦ 1 / ((1 + ‖ν‖) ^ k * (1 + ‖ξ - ν‖) ^ k)) volume := by
  have hint := integrable_inv_one_add_norm_pow hk
  have hcont : Continuous (fun ν : Plane ↦ 1 / ((1 + ‖ν‖) ^ k * (1 + ‖ξ - ν‖) ^ k)) :=
    continuous_const.div (((continuous_const.add continuous_norm).pow k).mul
      ((continuous_const.add (continuous_const.sub continuous_id).norm).pow k)) fun ν ↦
      mul_ne_zero (one_add_norm_pow_pos ν k).ne' (one_add_norm_pow_pos (ξ - ν) k).ne'
  refine (((hint.comp_sub_left ξ).add hint).const_mul ((2 : ℝ) ^ k / (1 + ‖ξ‖) ^ k)).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ν ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]; exact japanese_conv_pointwise_le k ξ ν

/-- Explicit Japanese-bracket convolution inequality on $\mathbb{R}^2$ for $k \ge 3$. -/
theorem japanese_conv_le {k : ℕ} (hk : 3 ≤ k) (ξ : Plane) :
    (∫ ν : Plane, 1 / ((1 + ‖ν‖) ^ k * (1 + ‖ξ - ν‖) ^ k)) ≤
      japaneseConvConst k / (1 + ‖ξ‖) ^ k := by
  have hint := integrable_inv_one_add_norm_pow hk
  have hint_sub : Integrable (fun ν : Plane ↦ 1 / (1 + ‖ξ - ν‖) ^ k) volume := hint.comp_sub_left ξ
  refine (integral_mono (integrable_japanese_conv hk ξ)
    (by simpa [Pi.add_apply] using ((hint_sub.add hint).const_mul ((2 : ℝ) ^ k / (1 + ‖ξ‖) ^ k)))
    (japanese_conv_pointwise_le k ξ)).trans_eq ?_
  rw [integral_const_mul, integral_add hint_sub hint,
    integral_sub_left_eq_self (fun ν : Plane ↦ 1 / (1 + ‖ν‖) ^ k) volume ξ,
    japaneseConvConst_def, pow_succ]; ring

/-- Existence form of the Japanese-bracket convolution inequality on $\mathbb{R}^2$ ($k \ge 3$). -/
theorem exists_japanese_conv_bound {k : ℕ} (hk : 3 ≤ k) :
    ∃ K > 0, ∀ ξ : Plane,
      (∫ ν : Plane, 1 / ((1 + ‖ν‖) ^ k * (1 + ‖ξ - ν‖) ^ k)) ≤ K / (1 + ‖ξ‖) ^ k :=
  ⟨japaneseConvConst k, japaneseConvConst_pos hk, japanese_conv_le hk⟩

/-! ### Exponential forward-backward weight submultiplicativity -/

/-- $(\varepsilon_1, \varepsilon_2)$-separated forward-backward exponential decay weight. -/
def fbSplitWeight (c T ε₁ ε₂ : ℝ) (ξ : Plane) (t : ℝ) : ℝ :=
  ε₁ * Real.exp (-c * ‖ξ‖ * t) + ε₂ * Real.exp (-c * ‖ξ‖ * (T - t))
/-- Pointwise evaluation rule for `fbSplitWeight`. -/
theorem fbSplitWeight_apply (c T ε₁ ε₂ : ℝ) (ξ : Plane) (t : ℝ) :
    fbSplitWeight c T ε₁ ε₂ ξ t =
      ε₁ * Real.exp (-c * ‖ξ‖ * t) + ε₂ * Real.exp (-c * ‖ξ‖ * (T - t)) := by rfl
/-- Unit-coefficient specialization `fbSplitWeight c T 1 1 = fbDecayWeight c T`. -/
theorem fbSplitWeight_one_one (c T : ℝ) (ξ : Plane) (t : ℝ) :
    fbSplitWeight c T 1 1 ξ t = fbDecayWeight c T ξ t := by
      simp [fbSplitWeight_apply, fbDecayWeight_def]
/-- Nonnegativity of `fbSplitWeight` for $\varepsilon_1, \varepsilon_2 \ge 0$. -/
theorem fbSplitWeight_nonneg {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (c T : ℝ) (ξ : Plane)
    (t : ℝ) : 0 ≤ fbSplitWeight c T ε₁ ε₂ ξ t := by rw [fbSplitWeight_apply]; positivity

private theorem exp_neg_mul_norm_conv_le {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) (ν ξ : Plane) :
    Real.exp (-c * ‖ν‖ * s) * Real.exp (-c * ‖ξ - ν‖ * s) ≤ Real.exp (-c * ‖ξ‖ * s) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_nonneg hc hs, show ‖ξ‖ ≤ ‖ν‖ + ‖ξ - ν‖ by
    simpa [add_sub_cancel] using norm_add_le ν (ξ - ν)]

/-- Refined $(\varepsilon_1, \varepsilon_2)$-separated forward-backward weight bound on $[0, T]$. -/
theorem fbSplitWeight_mul_le {c T ε₁ ε₂ : ℝ} (hc : 0 ≤ c) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    {t : ℝ} (ht : t ∈ Icc 0 T) (ν ξ : Plane) :
    fbSplitWeight c T ε₁ ε₂ ν t * fbSplitWeight c T ε₁ ε₂ (ξ - ν) t ≤
      2 * (ε₁ + ε₂) * fbSplitWeight c T ε₁ ε₂ ξ t := by
  have hdiag1 := exp_neg_mul_norm_conv_le hc ht.1 ν ξ
  have hdiag2 := exp_neg_mul_norm_conv_le hc (sub_nonneg.mpr ht.2) ν ξ
  let E₁ : ℝ := Real.exp (-c * ‖ξ‖ * t); let E₂ : ℝ := Real.exp (-c * ‖ξ‖ * (T - t))
  have hE₁ : 0 ≤ E₁ := (Real.exp_pos _).le; have hE₂ : 0 ≤ E₂ := (Real.exp_pos _).le
  have hexp : fbSplitWeight c T ε₁ ε₂ ν t * fbSplitWeight c T ε₁ ε₂ (ξ - ν) t =
      ε₁ ^ 2 * (Real.exp (-c * ‖ν‖ * t) * Real.exp (-c * ‖ξ - ν‖ * t)) +
        ε₂ ^ 2 * (Real.exp (-c * ‖ν‖ * (T - t)) * Real.exp (-c * ‖ξ - ν‖ * (T - t))) +
        ε₁ * ε₂ * (Real.exp (-c * ‖ν‖ * t) * Real.exp (-c * ‖ξ - ν‖ * (T - t)) +
          Real.exp (-c * ‖ν‖ * (T - t)) * Real.exp (-c * ‖ξ - ν‖ * t)) := by
    rw [fbSplitWeight_apply, fbSplitWeight_apply]; ring
  rw [hexp, fbSplitWeight_apply]; change _ ≤ 2 * (ε₁ + ε₂) * (ε₁ * E₁ + ε₂ * E₂)
  rcases le_total t (T / 2) with hmid | hmid
  · have hc_le (a : Plane) : Real.exp (-c * ‖a‖ * (T - t)) ≤ Real.exp (-c * ‖a‖ * t) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hc (norm_nonneg a)])
    nlinarith [sq_nonneg ε₁, sq_nonneg ε₂, mul_nonneg hε₁ hε₂,
      (mul_le_mul_of_nonneg_left (hc_le (ξ - ν)) (Real.exp_pos _).le).trans hdiag1,
      (mul_le_mul_of_nonneg_right (hc_le ν) (Real.exp_pos _).le).trans hdiag1]
  · have hc_le (a : Plane) : Real.exp (-c * ‖a‖ * t) ≤ Real.exp (-c * ‖a‖ * (T - t)) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hc (norm_nonneg a)])
    nlinarith [sq_nonneg ε₁, sq_nonneg ε₂, mul_nonneg hε₁ hε₂,
      (mul_le_mul_of_nonneg_right (hc_le ν) (Real.exp_pos _).le).trans hdiag2,
      (mul_le_mul_of_nonneg_left (hc_le (ξ - ν)) (Real.exp_pos _).le).trans hdiag2]

/-- Submultiplicativity $w_{c, T}(\nu, t) w_{c, T}(\xi - \nu, t) \le 4 w_{c, T}(\xi, t)$. -/
theorem fbDecayWeight_mul_le {c T : ℝ} (hc : 0 ≤ c) {t : ℝ} (ht : t ∈ Icc 0 T) (ν ξ : Plane) :
    fbDecayWeight c T ν t * fbDecayWeight c T (ξ - ν) t ≤ 4 * fbDecayWeight c T ξ t := by
  have h := fbSplitWeight_mul_le (T := T) hc zero_le_one zero_le_one ht ν ξ
  rw [fbSplitWeight_one_one, fbSplitWeight_one_one, fbSplitWeight_one_one] at h; linarith

/-! ### Frequency convolution, Banach algebra bounds, Lipschitz differences, and tame Moser bound -/

/-- Slicewise frequency convolution $\int_{\mathbb{R}^2} F(\nu, t) G(\xi - \nu, t)\,d\nu$. -/
def freqConv (F G : Plane → ℝ → ℂ) (ξ : Plane) (t : ℝ) : ℂ := ∫ ν : Plane, F ν t * G (ξ - ν) t
/-- Pointwise evaluation rule for `freqConv`. -/
theorem freqConv_apply (F G : Plane → ℝ → ℂ) (ξ : Plane) (t : ℝ) :
    freqConv F G ξ t = ∫ ν : Plane, F ν t * G (ξ - ν) t := by rfl

/-- Integrability of `ξ ↦ freqConv F G ξ t` when both frequency slices are integrable. -/
theorem integrable_freqConv {F G : Plane → ℝ → ℂ} {t : ℝ}
    (hF : Integrable (fun ξ ↦ F ξ t) volume) (hG : Integrable (fun ξ ↦ G ξ t) volume) :
    Integrable (fun ξ ↦ freqConv F G ξ t) volume :=
  (hF.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hG).congr
    (Filter.Eventually.of_forall fun ξ ↦ by simp [freqConv_apply, MeasureTheory.convolution])

/-- Almost-everywhere strong measurability of `ξ ↦ freqConv F G ξ t` from slice integrability. -/
theorem aestronglyMeasurable_freqConv {F G : Plane → ℝ → ℂ} {t : ℝ}
    (hF : Integrable (fun ξ ↦ F ξ t) volume) (hG : Integrable (fun ξ ↦ G ξ t) volume) :
    AEStronglyMeasurable (fun ξ ↦ freqConv F G ξ t) volume :=
  (integrable_freqConv hF hG).aestronglyMeasurable

private theorem ae_sub_left_of_ae {P : Plane → Prop} (ξ : Plane)
    (h : ∀ᵐ μ ∂(volume : Measure Plane), P μ) : ∀ᵐ ν ∂(volume : Measure Plane), P (ξ - ν) :=
  (Measure.measurePreserving_sub_left (volume : Measure Plane) ξ).quasiMeasurePreserving.ae h

private theorem integrable_freqConv_integrand_of_split {c T ε₁ ε₂ : ℝ} (hc : 0 ≤ c)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) {k : ℕ} (hk : 3 ≤ k) {F G : Plane → ℝ → ℂ} {MF MG : ℝ}
    (hMF : 0 ≤ MF) (hMG : 0 ≤ MG) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hFm : AEStronglyMeasurable (fun ξ ↦ F ξ t) volume)
    (hGm : AEStronglyMeasurable (fun ξ ↦ G ξ t) volume)
    (hF : ∀ᵐ ξ ∂volume, (1 + ‖ξ‖) ^ k * ‖F ξ t‖ ≤ MF * fbSplitWeight c T ε₁ ε₂ ξ t)
    (hG : ∀ᵐ ξ ∂volume, (1 + ‖ξ‖) ^ k * ‖G ξ t‖ ≤ MG * fbSplitWeight c T ε₁ ε₂ ξ t) (ξ : Plane) :
    Integrable (fun ν : Plane ↦ F ν t * G (ξ - ν) t) volume ∧
      (1 + ‖ξ‖) ^ k * ‖freqConv F G ξ t‖ ≤
        2 * japaneseConvConst k * (ε₁ + ε₂) * MF * MG * fbSplitWeight c T ε₁ ε₂ ξ t := by
  have hGm_sub := hGm.comp_quasiMeasurePreserving
    (Measure.measurePreserving_sub_left (volume : Measure Plane) ξ).quasiMeasurePreserving
  let Cξ : ℝ := 2 * (ε₁ + ε₂) * MF * MG * fbSplitWeight c T ε₁ ε₂ ξ t
  have hCξ : 0 ≤ Cξ := by have := fbSplitWeight_nonneg hε₁ hε₂ c T ξ t; positivity
  have hae : ∀ᵐ ν ∂volume,
      ‖F ν t * G (ξ - ν) t‖ ≤ Cξ * (1 / ((1 + ‖ν‖) ^ k * (1 + ‖ξ - ν‖) ^ k)) := by
    filter_upwards [hF, ae_sub_left_of_ae ξ hG] with ν hν hξν
    have hm := mul_le_mul hν hξν (by positivity)
      (mul_nonneg hMF (fbSplitWeight_nonneg hε₁ hε₂ c T ν t))
    have hw := mul_le_mul_of_nonneg_left (fbSplitWeight_mul_le hc hε₁ hε₂ ht ν ξ)
      (mul_nonneg hMF hMG)
    have hprod : ((1 + ‖ν‖) ^ k * (1 + ‖ξ - ν‖) ^ k) * ‖F ν t * G (ξ - ν) t‖ ≤ Cξ := by
      rw [norm_mul]; dsimp [Cξ]; nlinarith
    rw [← le_div_iff₀' (mul_pos (one_add_norm_pow_pos ν k) (one_add_norm_pow_pos (ξ - ν) k))]
      at hprod
    simpa [div_eq_mul_inv, one_div] using hprod
  have hint_prod := ((integrable_japanese_conv hk ξ).const_mul Cξ).mono' (hFm.mul hGm_sub) hae
  refine ⟨hint_prod, ?_⟩
  have hnorm_le : ‖freqConv F G ξ t‖ ≤ Cξ * japaneseConvConst k / (1 + ‖ξ‖) ^ k :=
    ((norm_integral_le_integral_norm _).trans
      (integral_mono_ae hint_prod.norm ((integrable_japanese_conv hk ξ).const_mul Cξ) hae)).trans
      (by rw [integral_const_mul, mul_div_assoc]
          exact mul_le_mul_of_nonneg_left (japanese_conv_le hk ξ) hCξ)
  rw [le_div_iff₀' (one_add_norm_pow_pos ξ k)] at hnorm_le
  exact hnorm_le.trans_eq (by dsimp [Cξ]; ring)

/-- $(\varepsilon_1, \varepsilon_2)$-separated frequency convolution bound on $[0, T]$. -/
theorem freqConv_fbSplitWeight_le {c T ε₁ ε₂ : ℝ} (hc : 0 ≤ c) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    {k : ℕ} (hk : 3 ≤ k) {F G : Plane → ℝ → ℂ} {MF MG : ℝ} (hMF : 0 ≤ MF) (hMG : 0 ≤ MG)
    {t : ℝ} (ht : t ∈ Icc 0 T) (hFm : AEStronglyMeasurable (fun ξ ↦ F ξ t) volume)
    (hGm : AEStronglyMeasurable (fun ξ ↦ G ξ t) volume)
    (hF : ∀ᵐ ξ ∂volume, (1 + ‖ξ‖) ^ k * ‖F ξ t‖ ≤ MF * fbSplitWeight c T ε₁ ε₂ ξ t)
    (hG : ∀ᵐ ξ ∂volume, (1 + ‖ξ‖) ^ k * ‖G ξ t‖ ≤ MG * fbSplitWeight c T ε₁ ε₂ ξ t) (ξ : Plane) :
    (1 + ‖ξ‖) ^ k * ‖freqConv F G ξ t‖ ≤
      2 * japaneseConvConst k * (ε₁ + ε₂) * MF * MG * fbSplitWeight c T ε₁ ε₂ ξ t :=
  (integrable_freqConv_integrand_of_split hc hε₁ hε₂ hk hMF hMG ht hFm hGm hF hG ξ).2

private theorem integrable_and_bound_freqConv_of_lt_top {c T : ℝ} (hc : 0 ≤ c) {k : ℕ}
    (hk : 3 ≤ k) {F G : Plane → ℝ → ℂ} (hF : weightedFourierENorm c T k F < ⊤)
    (hG : weightedFourierENorm c T k G < ⊤) {t : ℝ} (ht : t ∈ Icc 0 T) (ξ : Plane) :
    Integrable (fun ν : Plane ↦ F ν t * G (ξ - ν) t) volume ∧
      (1 + ‖ξ‖) ^ k * ‖freqConv F G ξ t‖ ≤
        4 * japaneseConvConst k * weightedFourierNorm c T k F * weightedFourierNorm c T k G *
          fbDecayWeight c T ξ t := by
  obtain ⟨hi, hb⟩ := integrable_freqConv_integrand_of_split (ε₁ := 1) (ε₂ := 1) hc zero_le_one
    zero_le_one hk (weightedFourierNorm_nonneg c T k F) (weightedFourierNorm_nonneg c T k G) ht
    (aestronglyMeasurable_of_weightedFourierENorm_lt_top hF ht)
    (aestronglyMeasurable_of_weightedFourierENorm_lt_top hG ht)
    (by filter_upwards [ae_bound_of_weightedFourierENorm_lt_top hF ht] with ν hν
        rwa [fbSplitWeight_one_one])
    (by filter_upwards [ae_bound_of_weightedFourierENorm_lt_top hG ht] with ν hν
        rwa [fbSplitWeight_one_one]) ξ
  rw [fbSplitWeight_one_one] at hb; exact ⟨hi, by linarith⟩

/-- Pointwise `HasPointwiseWeightedBound` stability under `freqConv` for $k \ge 3$ and $c \ge 0$. -/
theorem hasPointwiseWeightedBound_freqConv {c T : ℝ} (hc : 0 ≤ c) {k : ℕ} (hk : 3 ≤ k)
    {F G : Plane → ℝ → ℂ} {MF MG : ℝ}
    (hFm : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun ξ ↦ F ξ t) volume)
    (hGm : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun ξ ↦ G ξ t) volume)
    (hF : HasPointwiseWeightedBound c T k F MF) (hG : HasPointwiseWeightedBound c T k G MG) :
    HasPointwiseWeightedBound c T k (freqConv F G) (4 * japaneseConvConst k * MF * MG) := by
  refine ⟨by have := japaneseConvConst_pos hk; have := hF.1; have := hG.1; positivity, fun t ht ξ ↦
    by have h := freqConv_fbSplitWeight_le (ε₁ := 1) (ε₂ := 1) hc zero_le_one zero_le_one hk hF.1
         hG.1 ht (hFm t ht) (hGm t ht)
         (Filter.Eventually.of_forall fun ν ↦ by rw [fbSplitWeight_one_one]; exact hF.2 t ht ν)
         (Filter.Eventually.of_forall fun ν ↦ by rw [fbSplitWeight_one_one]; exact hG.2 t ht ν) ξ
       rw [fbSplitWeight_one_one] at h; linarith⟩

/-- Continuity in $t \in [0, T]$ of `freqConv F G ξ` for each frequency $\xi \in \mathbb{R}^2$. -/
theorem continuousOn_freqConv {c T : ℝ} (hc : 0 ≤ c) {k : ℕ} (hk : 3 ≤ k)
    {F G : Plane → ℝ → ℂ} {MF MG : ℝ}
    (hFm : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun ξ ↦ F ξ t) volume)
    (hGm : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun ξ ↦ G ξ t) volume)
    (hFc : ∀ ξ : Plane, ContinuousOn (F ξ) (Icc 0 T))
    (hGc : ∀ ξ : Plane, ContinuousOn (G ξ) (Icc 0 T))
    (hF : HasPointwiseWeightedBound c T k F MF) (hG : HasPointwiseWeightedBound c T k G MG)
    (ξ : Plane) : ContinuousOn (freqConv F G ξ) (Icc 0 T) := by
  refine continuousOn_of_dominated
    (bound := fun ν : Plane ↦ (4 * MF * MG) * (1 / ((1 + ‖ν‖) ^ k * (1 + ‖ξ - ν‖) ^ k)))
    (fun t ht ↦ (hFm t ht).mul ((hGm t ht).comp_quasiMeasurePreserving
      (Measure.measurePreserving_sub_left (volume : Measure Plane) ξ).quasiMeasurePreserving))
    (fun t ht ↦ Filter.Eventually.of_forall fun ν ↦ ?_)
    ((integrable_japanese_conv hk ξ).const_mul _)
    (Filter.Eventually.of_forall fun ν ↦ (hFc ν).mul (hGc (ξ - ν)))
  have hm := mul_le_mul (hF.2 t ht ν) (hG.2 t ht (ξ - ν)) (by positivity)
    (mul_nonneg hF.1 (fbDecayWeight_nonneg c T ν t))
  have hw : fbDecayWeight c T ν t * fbDecayWeight c T (ξ - ν) t ≤ 4 := by
    nlinarith [fbDecayWeight_le_two hc ν ht, fbDecayWeight_le_two hc (ξ - ν) ht,
      fbDecayWeight_nonneg c T ν t, fbDecayWeight_nonneg c T (ξ - ν) t]
  have hprod : ((1 + ‖ν‖) ^ k * (1 + ‖ξ - ν‖) ^ k) * ‖F ν t * G (ξ - ν) t‖ ≤ 4 * MF * MG := by
    rw [norm_mul]; linarith [mul_le_mul_of_nonneg_left hw (mul_nonneg hF.1 hG.1)]
  rw [← le_div_iff₀' (mul_pos (one_add_norm_pow_pos ν k) (one_add_norm_pow_pos (ξ - ν) k))]
    at hprod; simpa [div_eq_mul_inv, one_div] using hprod

/-- Pointwise everywhere bound on `freqConv F G` from finite `weightedFourierENorm` ($k \ge 3$). -/
theorem hasPointwiseWeightedBound_freqConv_of_lt_top {c T : ℝ} (hc : 0 ≤ c) {k : ℕ} (hk : 3 ≤ k)
    {F G : Plane → ℝ → ℂ} (hF : weightedFourierENorm c T k F < ⊤)
    (hG : weightedFourierENorm c T k G < ⊤) : HasPointwiseWeightedBound c T k (freqConv F G)
      (4 * japaneseConvConst k * weightedFourierNorm c T k F * weightedFourierNorm c T k G) :=
  ⟨by have := japaneseConvConst_pos hk
      positivity [weightedFourierNorm_nonneg c T k F, weightedFourierNorm_nonneg c T k G],
   fun _ ht ξ ↦ (integrable_and_bound_freqConv_of_lt_top hc hk hF hG ht ξ).2⟩

/-- Finiteness of `weightedFourierENorm` for `freqConv F G` when $k \ge 3$ and $c \ge 0$. -/
theorem weightedFourierENorm_freqConv_lt_top {c T : ℝ} (hc : 0 ≤ c) {k : ℕ} (hk : 3 ≤ k)
    {F G : Plane → ℝ → ℂ} (hF : weightedFourierENorm c T k F < ⊤)
    (hG : weightedFourierENorm c T k G < ⊤) : weightedFourierENorm c T k (freqConv F G) < ⊤ :=
  weightedFourierENorm_lt_top_of_pointwise (fun _ ht ↦ aestronglyMeasurable_freqConv
      (integrable_of_weightedFourierENorm_lt_top hc hk hF ht)
      (integrable_of_weightedFourierENorm_lt_top hc hk hG ht))
    (hasPointwiseWeightedBound_freqConv_of_lt_top hc hk hF hG)

/-- Frequency-side weighted Banach algebra bound $\|F * G\|_k \le 4 K_k \|F\|_k \|G\|_k$. -/
theorem weightedFourierNorm_freqConv_le {c T : ℝ} (hc : 0 ≤ c) {k : ℕ} (hk : 3 ≤ k)
    {F G : Plane → ℝ → ℂ} (hF : weightedFourierENorm c T k F < ⊤)
    (hG : weightedFourierENorm c T k G < ⊤) : weightedFourierNorm c T k (freqConv F G) ≤
      4 * japaneseConvConst k * weightedFourierNorm c T k F * weightedFourierNorm c T k G :=
  weightedFourierNorm_le_of_pointwise (fun _ ht ↦ aestronglyMeasurable_freqConv
      (integrable_of_weightedFourierENorm_lt_top hc hk hF ht)
      (integrable_of_weightedFourierENorm_lt_top hc hk hG ht))
    (hasPointwiseWeightedBound_freqConv_of_lt_top hc hk hF hG)

/-- Exact Fourier transform of $\check{F} \cdot \check{G}$ on $L^1 \cap L^2$. -/
theorem fourierHat_fourierInvHat_mul {F G : Plane → ℂ} (hF₁ : Integrable F volume)
    (hF₂ : MemLp F 2 volume) (hG_cont : Continuous G)
    (hG_bdd : BddAbove (range fun ξ : Plane ↦ ‖G ξ‖)) (hG₁ : Integrable G volume)
    (hG₂ : MemLp G 2 volume) (ξ : Plane) : fourierHat
      (fun x ↦ fourierInvHat F x * fourierInvHat G x) ξ = ∫ ν : Plane, F ν * G (ξ - ν) := by
  let H : Plane → ℂ := convolution F G (ContinuousLinearMap.mul ℂ ℂ) volume
  have hH_cont :=
    hG_bdd.continuous_convolution_right_of_integrable (ContinuousLinearMap.mul ℂ ℂ) hF₁ hG_cont
  have hinvF₂ : MemLp (fourierInvHat F) 2 volume := by
    rw [MemLp, eLpNorm_fourierInvHat_two hF₁ hF₂]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF₂
  have hinvG₂ : MemLp (fourierInvHat G) 2 volume := by
    rw [MemLp, eLpNorm_fourierInvHat_two hG₁ hG₂]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG₂
  have hprod_eq : (fun x : Plane ↦ fourierInvHat F x * fourierInvHat G x) = fourierInvHat H := by
    ext x; exact fourierInvHat_mul_eq_conv hF₁ hG₁ x
  rw [hprod_eq, fourierHat_fourierInvHat hH_cont
    (hF₁.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hG₁)
    (by rw [← hprod_eq]; exact hinvF₂.integrable_mul hinvG₂) ξ]; simp [convolution]

/-- Physical-space weighted Fourier Banach algebra bound for products on $[0, T]$. -/
theorem weightedFourierNorm_fourierHat_mul_le {c T : ℝ} (hc : 0 ≤ c) {f g : Plane → ℝ → ℂ}
    (hf_cont : ∀ t ∈ Icc 0 T, Continuous (fun x ↦ f x t))
    (hf_int : ∀ t ∈ Icc 0 T, Integrable (fun x ↦ f x t) volume)
    (hg_cont : ∀ t ∈ Icc 0 T, Continuous (fun x ↦ g x t))
    (hg_int : ∀ t ∈ Icc 0 T, Integrable (fun x ↦ g x t) volume)
    (hF : weightedFourierENorm c T 3 (fun ξ t ↦ fourierHat (fun x ↦ f x t) ξ) < ⊤)
    (hG : weightedFourierENorm c T 3 (fun ξ t ↦ fourierHat (fun x ↦ g x t) ξ) < ⊤) :
    weightedFourierNorm c T 3 (fun ξ t ↦ fourierHat (fun x ↦ f x t * g x t) ξ) ≤
      4 * japaneseConvConst 3 *
        weightedFourierNorm c T 3 (fun ξ t ↦ fourierHat (fun x ↦ f x t) ξ) *
        weightedFourierNorm c T 3 (fun ξ t ↦ fourierHat (fun x ↦ g x t) ξ) := by
  let F : Plane → ℝ → ℂ := fun ξ t ↦ fourierHat (fun x ↦ f x t) ξ
  let G : Plane → ℝ → ℂ := fun ξ t ↦ fourierHat (fun x ↦ g x t) ξ
  have heq : ∀ t ∈ Icc 0 T, ∀ ξ : Plane,
      fourierHat (fun x ↦ f x t * g x t) ξ = freqConv F G ξ t := fun t ht ξ ↦ by
    have hF₁ := integrable_of_weightedFourierENorm_lt_top hc le_rfl hF ht
    have hG₁ := integrable_of_weightedFourierENorm_lt_top hc le_rfl hG ht
    have hG_cont : Continuous (fun μ ↦ G μ t) := continuous_fourierHat (hg_int t ht)
    have hG_bdd : BddAbove (range fun μ : Plane ↦ ‖G μ t‖) := ⟨2 * weightedFourierNorm c T 3 G, by
      rintro _ ⟨μ, rfl⟩
      have hpt := pointwise_bound_of_continuous_of_weightedFourierENorm_lt_top hG ht hG_cont μ
      nlinarith [one_le_pow₀ (n := 3) (by linarith [norm_nonneg μ] : 1 ≤ 1 + ‖μ‖),
        fbDecayWeight_le_two hc μ ht, norm_nonneg (G μ t), weightedFourierNorm_nonneg c T 3 G]⟩
    have hmul : (fun x ↦ f x t * g x t) =
        fun x ↦ fourierInvHat (fun μ ↦ F μ t) x * fourierInvHat (fun μ ↦ G μ t) x := by
      ext x; rw [← fourierInvHat_fourierHat (hf_cont t ht) (hf_int t ht) hF₁ x,
        ← fourierInvHat_fourierHat (hg_cont t ht) (hg_int t ht) hG₁ x]
    rw [hmul, fourierHat_fourierInvHat_mul hF₁
      (memLp_two_of_weightedFourierENorm_lt_top hc le_rfl hF ht) hG_cont hG_bdd hG₁
      (memLp_two_of_weightedFourierENorm_lt_top hc le_rfl hG ht) ξ, freqConv_apply]
  have hpt := hasPointwiseWeightedBound_freqConv_of_lt_top hc le_rfl hF hG
  refine weightedFourierNorm_le_of_pointwise (fun t ht ↦ (aestronglyMeasurable_freqConv
      (integrable_of_weightedFourierENorm_lt_top hc le_rfl hF ht)
      (integrable_of_weightedFourierENorm_lt_top hc le_rfl hG ht)).congr
      (Filter.Eventually.of_forall fun ξ ↦ (heq t ht ξ).symm)) ⟨hpt.1, fun t ht ξ ↦ ?_⟩
  dsimp only; rw [heq t ht ξ]; exact hpt.2 t ht ξ

/-- Bilinear difference (Lipschitz) estimate for `freqConv` in `weightedFourierNorm` ($k \ge 3$). -/
theorem weightedFourierNorm_freqConv_sub_le {c T : ℝ} (hc : 0 ≤ c) {k : ℕ} (hk : 3 ≤ k)
    {F₁ F₂ G₁ G₂ : Plane → ℝ → ℂ}
    (hF₁ : weightedFourierENorm c T k F₁ < ⊤) (hF₂ : weightedFourierENorm c T k F₂ < ⊤)
    (hG₁ : weightedFourierENorm c T k G₁ < ⊤) (hG₂ : weightedFourierENorm c T k G₂ < ⊤) :
    weightedFourierNorm c T k (freqConv F₁ G₁ - freqConv F₂ G₂) ≤ 4 * japaneseConvConst k *
      (weightedFourierNorm c T k (F₁ - F₂) * weightedFourierNorm c T k G₁ +
        weightedFourierNorm c T k F₂ * weightedFourierNorm c T k (G₁ - G₂)) := by
  have hFsub : weightedFourierENorm c T k (F₁ - F₂) < ⊤ := by
    rw [sub_eq_add_neg]; exact (weightedFourierENorm_add_le c T k F₁ (-F₂)).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hF₁, by simpa using hF₂⟩)
  have hGsub : weightedFourierENorm c T k (G₁ - G₂) < ⊤ := by
    rw [sub_eq_add_neg]; exact (weightedFourierENorm_add_le c T k G₁ (-G₂)).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hG₁, by simpa using hG₂⟩)
  have hpt1 := hasPointwiseWeightedBound_freqConv_of_lt_top hc hk hFsub hG₁
  have hpt2 := hasPointwiseWeightedBound_freqConv_of_lt_top hc hk hF₂ hGsub
  refine weightedFourierNorm_le_of_pointwise (fun t ht ↦ (aestronglyMeasurable_freqConv
      (integrable_of_weightedFourierENorm_lt_top hc hk hF₁ ht)
      (integrable_of_weightedFourierENorm_lt_top hc hk hG₁ ht)).sub (aestronglyMeasurable_freqConv
      (integrable_of_weightedFourierENorm_lt_top hc hk hF₂ ht)
      (integrable_of_weightedFourierENorm_lt_top hc hk hG₂ ht)))
    ⟨by linarith [hpt1.1, hpt2.1], fun t ht ξ ↦ ?_⟩
  have hdecomp : (freqConv F₁ G₁ - freqConv F₂ G₂) ξ t =
      freqConv (F₁ - F₂) G₁ ξ t + freqConv F₂ (G₁ - G₂) ξ t := by
    rw [Pi.sub_apply, Pi.sub_apply, freqConv_apply, freqConv_apply, freqConv_apply, freqConv_apply,
      ← integral_sub (integrable_and_bound_freqConv_of_lt_top hc hk hF₁ hG₁ ht ξ).1
        (integrable_and_bound_freqConv_of_lt_top hc hk hF₂ hG₂ ht ξ).1,
      ← integral_add (integrable_and_bound_freqConv_of_lt_top hc hk hFsub hG₁ ht ξ).1
        (integrable_and_bound_freqConv_of_lt_top hc hk hF₂ hGsub ht ξ).1]
    congr 1; ext ν; simp only [Pi.sub_apply]; ring
  rw [hdecomp]; linarith [hpt1.2 t ht ξ, hpt2.2 t ht ξ,
    mul_le_mul_of_nonneg_left (norm_add_le (freqConv (F₁ - F₂) G₁ ξ t) (freqConv F₂ (G₁ - G₂) ξ t))
      (one_add_norm_pow_pos ξ k).le]

/-- Iterated cubic frequency convolution norm bound for `freqConv F (freqConv G H)`. -/
theorem weightedFourierNorm_freqConv_cubic_le {c T : ℝ} (hc : 0 ≤ c) {k : ℕ} (hk : 3 ≤ k)
    {F G H : Plane → ℝ → ℂ} (hF : weightedFourierENorm c T k F < ⊤)
    (hG : weightedFourierENorm c T k G < ⊤) (hH : weightedFourierENorm c T k H < ⊤) :
    weightedFourierNorm c T k (freqConv F (freqConv G H)) ≤ (4 * japaneseConvConst k) ^ 2 *
      weightedFourierNorm c T k F * weightedFourierNorm c T k G * weightedFourierNorm c T k H := by
  have h1 := weightedFourierNorm_freqConv_le hc hk hF
    (weightedFourierENorm_freqConv_lt_top hc hk hG hH)
  have hpos : 0 ≤ 4 * japaneseConvConst k * weightedFourierNorm c T k F := by
    have := japaneseConvConst_pos hk; positivity [weightedFourierNorm_nonneg c T k F]
  linarith [mul_le_mul_of_nonneg_left (weightedFourierNorm_freqConv_le hc hk hG hH) hpos,
    show 4 * japaneseConvConst k * weightedFourierNorm c T k F *
      (4 * japaneseConvConst k * weightedFourierNorm c T k G * weightedFourierNorm c T k H) =
      (4 * japaneseConvConst k) ^ 2 * weightedFourierNorm c T k F *
      weightedFourierNorm c T k G * weightedFourierNorm c T k H by ring]

/-- Iterated quartic frequency convolution norm bound. -/
theorem weightedFourierNorm_freqConv_quartic_le {c T : ℝ} (hc : 0 ≤ c) {k : ℕ} (hk : 3 ≤ k)
    {F₁ F₂ F₃ F₄ : Plane → ℝ → ℂ}
    (hF₁ : weightedFourierENorm c T k F₁ < ⊤) (hF₂ : weightedFourierENorm c T k F₂ < ⊤)
    (hF₃ : weightedFourierENorm c T k F₃ < ⊤) (hF₄ : weightedFourierENorm c T k F₄ < ⊤) :
    weightedFourierNorm c T k (freqConv F₁ (freqConv F₂ (freqConv F₃ F₄))) ≤
      (4 * japaneseConvConst k) ^ 3 * weightedFourierNorm c T k F₁ *
        weightedFourierNorm c T k F₂ * weightedFourierNorm c T k F₃ *
        weightedFourierNorm c T k F₄ := by
  have h1 := weightedFourierNorm_freqConv_cubic_le hc hk hF₁ hF₂
    (weightedFourierENorm_freqConv_lt_top hc hk hF₃ hF₄)
  have hpos : 0 ≤ (4 * japaneseConvConst k) ^ 2 * weightedFourierNorm c T k F₁ *
      weightedFourierNorm c T k F₂ := by
    have := japaneseConvConst_pos hk
    positivity [weightedFourierNorm_nonneg c T k F₁, weightedFourierNorm_nonneg c T k F₂]
  linarith [mul_le_mul_of_nonneg_left (weightedFourierNorm_freqConv_le hc hk hF₃ hF₄) hpos,
    show (4 * japaneseConvConst k) ^ 2 * weightedFourierNorm c T k F₁ *
      weightedFourierNorm c T k F₂ *
      (4 * japaneseConvConst k * weightedFourierNorm c T k F₃ * weightedFourierNorm c T k F₄) =
      (4 * japaneseConvConst k) ^ 3 * weightedFourierNorm c T k F₁ *
      weightedFourierNorm c T k F₂ * weightedFourierNorm c T k F₃ *
      weightedFourierNorm c T k F₄ by ring]

private theorem one_add_norm_pow_le_two_pow_mul_add (k : ℕ) (ξ ν : Plane) :
    (1 + ‖ξ‖) ^ k ≤ (2 : ℝ) ^ k * ((1 + ‖ν‖) ^ k + (1 + ‖ξ - ν‖) ^ k) := by
  have htri : 1 + ‖ξ‖ ≤ (1 + ‖ν‖) + (1 + ‖ξ - ν‖) := by
    linarith [show ‖ξ‖ ≤ ‖ν‖ + ‖ξ - ν‖ by simpa [add_sub_cancel] using norm_add_le ν (ξ - ν)]
  have haux (u v : ℝ) (hv : 0 ≤ v) (h : 1 + ‖ξ‖ ≤ 2 * u) :
      (1 + ‖ξ‖) ^ k ≤ (2 : ℝ) ^ k * (u ^ k + v ^ k) :=
    ((pow_le_pow_left₀ (by positivity) h k).trans_eq (mul_pow 2 u k)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hv k)) (by positivity))
  rcases le_total (1 + ‖ν‖) (1 + ‖ξ - ν‖) with hle | hle
  · simpa [add_comm] using haux (1 + ‖ξ - ν‖) (1 + ‖ν‖) (by positivity) (by linarith)
  · exact haux (1 + ‖ν‖) (1 + ‖ξ - ν‖) (by positivity) (by linarith)

private theorem tame_term_bound {a b d₁ d₂ M₁ M₂ w₁ w₂ W : ℝ}
    (hb : 0 ≤ b) (hd₂ : 0 < d₂) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hw₁ : 0 ≤ w₁)
    (h₁ : d₁ * a ≤ M₁ * w₁) (h₂ : d₂ * b ≤ M₂ * w₂) (hw : w₁ * w₂ ≤ 4 * W) :
    d₁ * a * b ≤ 4 * W * M₁ * M₂ * (1 / d₂) := by
  have hm := mul_le_mul h₁ h₂ (mul_nonneg hd₂.le hb) (mul_nonneg hM₁ hw₁)
  have hle : d₂ * (d₁ * a * b) ≤ 4 * W * M₁ * M₂ := by
    linarith [mul_le_mul_of_nonneg_left hw (mul_nonneg hM₁ hM₂)]
  rw [← le_div_iff₀' hd₂] at hle; simpa [div_eq_mul_inv, one_div] using hle

/-- Tame Moser product estimate $\|F * G\|_5 \le K (\|F\|_5 \|G\|_3 + \|F\|_3 \|G\|_5)$. -/
theorem weightedFourierNorm_five_freqConv_le {c T : ℝ} (hc : 0 ≤ c) {F G : Plane → ℝ → ℂ}
    (hF5 : weightedFourierENorm c T 5 F < ⊤) (hG5 : weightedFourierENorm c T 5 G < ⊤) :
    weightedFourierNorm c T 5 (freqConv F G) ≤ (128 * ∫ ν : Plane, 1 / (1 + ‖ν‖) ^ 3) *
      (weightedFourierNorm c T 5 F * weightedFourierNorm c T 3 G +
        weightedFourierNorm c T 3 F * weightedFourierNorm c T 5 G) := by
  have hF3 := (weightedFourierENorm_le_of_le c T (by omega : 3 ≤ 5) F).trans_lt hF5
  have hG3 := (weightedFourierENorm_le_of_le c T (by omega : 3 ≤ 5) G).trans_lt hG5
  have hI3_pos : 0 < ∫ ν : Plane, 1 / (1 + ‖ν‖) ^ 3 := integral_inv_one_add_norm_pow_pos le_rfl
  refine weightedFourierNorm_le_of_pointwise (fun _ ht ↦ aestronglyMeasurable_freqConv
      (integrable_of_weightedFourierENorm_lt_top hc le_rfl hF3 ht)
      (integrable_of_weightedFourierENorm_lt_top hc le_rfl hG3 ht))
    ⟨by positivity [weightedFourierNorm_nonneg c T 5 F, weightedFourierNorm_nonneg c T 3 G,
          weightedFourierNorm_nonneg c T 3 F, weightedFourierNorm_nonneg c T 5 G],
      fun t ht ξ ↦ ?_⟩
  have hae : ∀ᵐ ν ∂volume, (1 + ‖ξ‖) ^ 5 * ‖F ν t * G (ξ - ν) t‖ ≤ 128 * fbDecayWeight c T ξ t *
      (weightedFourierNorm c T 5 F * weightedFourierNorm c T 3 G * (1 / (1 + ‖ξ - ν‖) ^ 3) +
        weightedFourierNorm c T 3 F * weightedFourierNorm c T 5 G * (1 / (1 + ‖ν‖) ^ 3)) := by
    filter_upwards [ae_bound_of_weightedFourierENorm_lt_top hF5 ht,
      ae_bound_of_weightedFourierENorm_lt_top hF3 ht,
      ae_sub_left_of_ae ξ (ae_bound_of_weightedFourierENorm_lt_top hG5 ht),
      ae_sub_left_of_ae ξ (ae_bound_of_weightedFourierENorm_lt_top hG3 ht)] with
      ν hF5ν hF3ν hG5ν hG3ν
    have hw := fbDecayWeight_mul_le hc ht ν ξ
    have ht1 := tame_term_bound (norm_nonneg _) (one_add_norm_pow_pos (ξ - ν) 3)
      (weightedFourierNorm_nonneg c T 5 F) (weightedFourierNorm_nonneg c T 3 G)
      (fbDecayWeight_nonneg c T ν t) hF5ν hG3ν hw
    have ht2 := tame_term_bound (norm_nonneg _) (one_add_norm_pow_pos ν 3)
      (weightedFourierNorm_nonneg c T 5 G) (weightedFourierNorm_nonneg c T 3 F)
      (fbDecayWeight_nonneg c T (ξ - ν) t) hG5ν hF3ν (by rwa [mul_comm] at hw)
    rw [norm_mul]
    have hsplit := mul_le_mul_of_nonneg_right (one_add_norm_pow_le_two_pow_mul_add 5 ξ ν)
      (mul_nonneg (norm_nonneg (F ν t)) (norm_nonneg (G (ξ - ν) t)))
    rw [show (2 : ℝ) ^ 5 = 32 by norm_num] at hsplit; linarith
  have hint_prod := (integrable_and_bound_freqConv_of_lt_top hc le_rfl hF3 hG3 ht ξ).1
  have hint3 := integrable_inv_one_add_norm_pow le_rfl
  have hint3_sub : Integrable (fun ν : Plane ↦ 1 / (1 + ‖ξ - ν‖) ^ 3) volume :=
    hint3.comp_sub_left ξ
  have hstep1 : (1 + ‖ξ‖) ^ 5 * ‖freqConv F G ξ t‖ ≤
      ∫ ν : Plane, (1 + ‖ξ‖) ^ 5 * ‖F ν t * G (ξ - ν) t‖ := by
    rw [integral_const_mul]; gcongr; exact norm_integral_le_integral_norm _
  refine (hstep1.trans (integral_mono_ae (hint_prod.norm.const_mul _)
    (by simpa [Pi.add_apply] using
      (((hint3_sub.const_mul (weightedFourierNorm c T 5 F * weightedFourierNorm c T 3 G)).add
        (hint3.const_mul (weightedFourierNorm c T 3 F * weightedFourierNorm c T 5 G))).const_mul
        (128 * fbDecayWeight c T ξ t))) hae)).trans_eq ?_
  rw [integral_const_mul, integral_add (hint3_sub.const_mul _) (hint3.const_mul _),
    integral_const_mul, integral_const_mul,
    integral_sub_left_eq_self (fun ν : Plane ↦ 1 / (1 + ‖ν‖) ^ 3) volume ξ]; ring

end Papers.arxiv_2310_06449
