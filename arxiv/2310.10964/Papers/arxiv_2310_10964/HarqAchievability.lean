module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiahui Feng, Zheng Shi, Yaru Fu, Hong Wang,
   Guanghua Yang, Shaodan Ma, "Spectral-Efficiency and Energy-Efficiency of Variable-Length
   XP-HARQ", arXiv:2310.10964 (v1), https://arxiv.org/abs/2310.10964. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import Papers.arxiv_2310_10964.ChannelModel
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import PaperLib.Probability.Distributions.MonotonePushforward

/-!
# Gaussian Codebook and Typical-Set Decoding Proof of Two-Round HARQ Achievability

This module proves the two-round variable-length cross-packet HARQ (VL-XP-HARQ) achievability
theorem from Appendix A, Lemma 1 (`\label{the:num_bits}`, Eqs. `\eqref{eqn:inf_theory}` and
`\eqref{ineqn:dep}`) of `arXiv:2310.10964v1` under standard Lean axioms, using circularly
symmetric complex Gaussian codebooks (`TauCeti.Probability.properComplexGaussianMeasure`),
differential-entropy joint typicality, the continuous Gaussian packing lemma, Chebyshev
atypicality bounds, and deterministic codebook expurgation.

## Main Declarations

* `TwoRoundHarqCode`, `IsUnitPowerHarqCode`, `twoRoundErrorProb`: deterministic two-round
  VL-XP-HARQ code carrier, per-codeword unit average symbol-power predicate, and per-message
  decoding error probability over `receivedCodeword` under `properComplexGaussianMeasure`.
* `gaussianJointTypicalSet`, `properComplexGaussianMeasure_map_receivedCodeword`,
  `gaussianJointTypicalSet_packing_le`, `gaussianJointTypicalSet_compl_prob_le`:
  differential-entropy joint typicality, marginal output Gaussian law, continuous Gaussian packing
  lemma, and Chebyshev atypicality bound on `properComplexGaussianMeasure`.
* `typicalSetDecoder`, `typicalSetHarqCode`, `gaussianCodebookMeasure`,
  `twoRoundEnsembleError_le`, `exists_twoRoundHarqCode_maxErrorProb_lt`: random Gaussian codebook
  ensemble error bound and deterministic existence of a unit-power two-round HARQ code with
  uniformly small per-message error.

## Source Correspondence

* Appendix A (`\label{app_out_for}`): Lemma 1 (`\label{the:num_bits}`), Eqs.
  `\eqref{eqn:inf_theory}` and `\eqref{ineqn:dep}` (`lines 1193–1239` of
  `variable_length_HARQ.tex`).
-/

public section
noncomputable section
open MeasureTheory ProbabilityTheory TauCeti.Probability Set Real Filter
open scoped ENNReal NNReal Topology Matrix ComplexOrder
namespace Papers.arxiv_2310_10964

/-! ### Internal Coordinate-Product Bridge for Proper Complex Gaussian Measures -/

private def complexGaussianPDF (μ : ℂ) (v : ℝ) (z : ℂ) : ℝ :=
  gaussianPDFReal μ.re (Real.toNNReal (v / 2)) z.re *
    gaussianPDFReal μ.im (Real.toNNReal (v / 2)) z.im
private theorem complexGaussianPDF_def (μ : ℂ) (v : ℝ) (z : ℂ) : complexGaussianPDF μ v z =
    gaussianPDFReal μ.re (Real.toNNReal (v / 2)) z.re *
      gaussianPDFReal μ.im (Real.toNNReal (v / 2)) z.im := rfl
private theorem complexGaussianPDF_nonneg (μ : ℂ) (v : ℝ) (z : ℂ) : 0 ≤ complexGaussianPDF μ v z :=
  mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)
@[local fun_prop] private theorem measurable_uncurry_complexGaussianPDF (v : ℝ) :
    Measurable (fun p : ℂ × ℂ ↦ complexGaussianPDF p.1 v p.2) := by
  unfold complexGaussianPDF; fun_prop
@[local fun_prop] private theorem measurable_complexGaussianPDF (μ : ℂ) (v : ℝ) :
    Measurable (complexGaussianPDF μ v) := by unfold complexGaussianPDF; fun_prop
private theorem norm_sq_eq_re_sq_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
private theorem complexGaussianPDF_eq_exp (μ : ℂ) {v : ℝ} (hv : 0 < v) (z : ℂ) :
    complexGaussianPDF μ v z = (Real.pi * v)⁻¹ * Real.exp (-‖z - μ‖ ^ 2 / v) := by
  have hcoe : (Real.toNNReal (v / 2) : ℝ) = v / 2 := Real.coe_toNNReal _ (by positivity)
  have hnorm : ‖z - μ‖ ^ 2 = (z.re - μ.re) ^ 2 + (z.im - μ.im) ^ 2 := by
    rw [norm_sq_eq_re_sq_add_im_sq, Complex.sub_re, Complex.sub_im]
  rw [complexGaussianPDF_def]; simp only [gaussianPDFReal_def]
  rw [show 2 * Real.pi * (Real.toNNReal (v / 2) : ℝ) = Real.pi * v by rw [hcoe]; ring,
    show 2 * (Real.toNNReal (v / 2) : ℝ) = v by rw [hcoe]; ring, mul_mul_mul_comm, ← mul_inv,
    Real.mul_self_sqrt (by positivity), ← Real.exp_add, hnorm]; ring_nf
private theorem complexGaussianPDF_sub_zero (v : ℝ) (z w : ℂ) :
    complexGaussianPDF 0 v (z - w) = complexGaussianPDF w v z := by
  rw [complexGaussianPDF_def, complexGaussianPDF_def, Complex.zero_re, Complex.zero_im,
    Complex.sub_re, Complex.sub_im, gaussianPDFReal_sub, gaussianPDFReal_sub, zero_add, zero_add]
private def complexGaussianMeasure (μ : ℂ) (v : ℝ≥0) : Measure ℂ :=
  ((gaussianReal μ.re (v / 2)).prod (gaussianReal μ.im (v / 2))).map Complex.equivRealProdCLM.symm
private theorem complexGaussianMeasure_def (μ : ℂ) (v : ℝ≥0) : complexGaussianMeasure μ v =
    ((gaussianReal μ.re (v / 2)).prod (gaussianReal μ.im (v / 2))).map
      Complex.equivRealProdCLM.symm := rfl
private instance instIsProbabilityMeasureComplexGaussian (μ : ℂ) (v : ℝ≥0) :
    IsProbabilityMeasure (complexGaussianMeasure μ v) := by
  rw [complexGaussianMeasure_def]; infer_instance
private theorem map_withDensity_measurableEquiv {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν)
    {g : β → ℝ≥0∞} (hg : Measurable g) : (ν.withDensity g).map e.symm = μ.withDensity (g ∘ e) := by
  ext s hs
  rw [Measure.map_apply e.symm.measurable hs, withDensity_apply _ (e.symm.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator (e.symm.measurable hs), ← he.map_eq,
    lintegral_map (hg.indicator (e.symm.measurable hs)) e.measurable, ← lintegral_indicator hs]
  congr 1 with x; by_cases hx : x ∈ s <;> simp [hx]
private theorem complexGaussianMeasure_eq_withDensity (μ : ℂ) {v : ℝ≥0} (hv : v ≠ 0) :
    complexGaussianMeasure μ v =
      volume.withDensity (fun z ↦ ENNReal.ofReal (complexGaussianPDF μ v z)) := by
  have hv2 : v / 2 ≠ 0 := div_ne_zero hv two_ne_zero
  have htoNNReal : Real.toNNReal ((v : ℝ) / 2) = v / 2 := by
    ext; simp [Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ (v : ℝ) / 2)]
  have hprod : (gaussianReal μ.re (v / 2)).prod (gaussianReal μ.im (v / 2)) =
      (volume : Measure (ℝ × ℝ)).withDensity
        (fun p ↦ gaussianPDF μ.re (v / 2) p.1 * gaussianPDF μ.im (v / 2) p.2) := by
    rw [gaussianReal_of_var_ne_zero _ hv2, gaussianReal_of_var_ne_zero _ hv2,
      Measure.volume_eq_prod]
    exact prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _)
  rw [complexGaussianMeasure_def, hprod, show (Complex.equivRealProdCLM.symm : ℝ × ℝ → ℂ) =
    Complex.measurableEquivRealProd.symm from rfl, map_withDensity_measurableEquiv
    Complex.measurableEquivRealProd Complex.volume_preserving_equiv_real_prod (by fun_prop)]
  congr 1 with z; simp only [Function.comp_apply, Complex.measurableEquivRealProd_apply,
    gaussianPDF_def, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), complexGaussianPDF_def,
    htoNNReal]
private theorem integrable_complexGaussianPDF (μ : ℂ) {v : ℝ} (hv : 0 < v) :
    Integrable (complexGaussianPDF μ v) volume := by
  let vn : ℝ≥0 := ⟨v, hv.le⟩; have hvn : vn ≠ 0 := fun h ↦ hv.ne' (congrArg NNReal.toReal h)
  have h1 : Integrable (fun _ : ℂ ↦ (1 : ℝ)) (complexGaussianMeasure μ vn) := integrable_const 1
  rw [complexGaussianMeasure_eq_withDensity μ hvn, show (vn : ℝ) = v from rfl,
    TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_complexGaussianPDF μ v).aemeasurable
      (ae_of_all _ (complexGaussianPDF_nonneg μ v))] at h1
  simpa using h1
private theorem integral_complexGaussianPDF_eq_one (μ : ℂ) {v : ℝ} (hv : 0 < v) :
    ∫ z, complexGaussianPDF μ v z = 1 := by
  let vn : ℝ≥0 := ⟨v, hv.le⟩; have hvn : vn ≠ 0 := fun h ↦ hv.ne' (congrArg NNReal.toReal h)
  have hprob : (complexGaussianMeasure μ vn).real Set.univ = 1 := probReal_univ
  rw [complexGaussianMeasure_eq_withDensity μ hvn, show (vn : ℝ) = v from rfl,
    measureReal_def, withDensity_apply _ MeasurableSet.univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_complexGaussianPDF μ hv).integrableOn
      (ae_of_all _ (complexGaussianPDF_nonneg μ v)),
    ENNReal.toReal_ofReal (integral_nonneg (complexGaussianPDF_nonneg μ v)),
    Measure.restrict_univ] at hprob
  exact hprob
private def complexGaussianVecPDF (n : ℕ) (v : ℝ) (x : Fin n → ℂ) : ℝ :=
  ∏ i : Fin n, complexGaussianPDF 0 v (x i)
private theorem complexGaussianVecPDF_def (n : ℕ) (v : ℝ) (x : Fin n → ℂ) :
    complexGaussianVecPDF n v x = ∏ i : Fin n, complexGaussianPDF 0 v (x i) := rfl
private theorem complexGaussianVecPDF_nonneg (n : ℕ) (v : ℝ) (x : Fin n → ℂ) :
    0 ≤ complexGaussianVecPDF n v x := Finset.prod_nonneg fun _ _ ↦ complexGaussianPDF_nonneg 0 v _
@[local fun_prop] private theorem measurable_complexGaussianVecPDF (n : ℕ) (v : ℝ) :
    Measurable (complexGaussianVecPDF n v) := by unfold complexGaussianVecPDF; fun_prop
private def complexGaussianVecMeasure (n : ℕ) (v : ℝ≥0) : Measure (Fin n → ℂ) :=
  Measure.pi fun _ : Fin n ↦ complexGaussianMeasure 0 v
private theorem complexGaussianVecMeasure_def (n : ℕ) (v : ℝ≥0) :
    complexGaussianVecMeasure n v = Measure.pi fun _ : Fin n ↦ complexGaussianMeasure 0 v := rfl
private instance instIsProbabilityMeasureComplexGaussianVec (n : ℕ) (v : ℝ≥0) :
    IsProbabilityMeasure (complexGaussianVecMeasure n v) := by
  rw [complexGaussianVecMeasure_def]; infer_instance
private theorem pi_withDensity_ofReal {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, SigmaFinite (μ i)] {ρ : ι → α → ℝ}
    (hnn : ∀ i x, 0 ≤ ρ i x) (hint : ∀ i, Integrable (ρ i) (μ i)) :
    Measure.pi (fun i ↦ (μ i).withDensity (fun x ↦ ENNReal.ofReal (ρ i x))) =
      (Measure.pi μ).withDensity (fun x ↦ ENNReal.ofReal (∏ i, ρ i (x i))) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod_dep hint).restrict
      (ae_of_all _ fun x ↦ Finset.prod_nonneg fun i _ ↦ hnn i (x i)),
    Measure.restrict_pi_pi, integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ integral_nonneg (hnn i))]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [withDensity_apply _ (hs i),
      ofReal_integral_eq_lintegral_ofReal (hint i).restrict (ae_of_all _ (hnn i))]
private theorem complexGaussianVecMeasure_eq_withDensity (n : ℕ) {v : ℝ≥0} (hv : v ≠ 0) :
    complexGaussianVecMeasure n v =
      volume.withDensity (fun x ↦ ENNReal.ofReal (complexGaussianVecPDF n v x)) := by
  rw [complexGaussianVecMeasure_def]; simp_rw [complexGaussianMeasure_eq_withDensity 0 hv]
  exact pi_withDensity_ofReal (fun _ ↦ volume) (fun _ ↦ complexGaussianPDF_nonneg 0 v)
    (fun _ ↦ integrable_complexGaussianPDF 0 (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)))
private theorem measurePreserving_scale_complexGaussian (v : ℝ≥0) :
    MeasurePreserving (fun z : ℂ ↦ (Real.sqrt v : ℂ) * z)
      (complexGaussianMeasure 0 1) (complexGaussianMeasure 0 v) := by
  refine ⟨by fun_prop, ?_⟩
  let c : ℝ := Real.sqrt v
  have hreal : (gaussianReal 0 (1 / 2)).map (c * ·) = gaussianReal 0 (v / 2) := by
    rw [gaussianReal_map_const_mul, mul_zero]; congr 1; ext
    change (c ^ 2) * (1 / 2 : ℝ) = (v : ℝ) / 2
    dsimp [c]; rw [Real.sq_sqrt (NNReal.coe_nonneg v)]; ring
  have hprod_map : ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))).map
      (Prod.map (c * ·) (c * ·)) = (gaussianReal 0 (v / 2)).prod (gaussianReal 0 (v / 2)) := by
    rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), hreal]
  rw [complexGaussianMeasure_def, complexGaussianMeasure_def, Complex.zero_re, Complex.zero_im,
    Measure.map_map (by fun_prop) Complex.equivRealProdCLM.symm.continuous.measurable,
    ← hprod_map, Measure.map_map Complex.equivRealProdCLM.symm.continuous.measurable (by fun_prop)]
  congr 1 with p; apply Complex.ext <;> simp [c, Complex.equivRealProdCLM_symm_apply]
private theorem stdComplexGaussianMeasure_eq_complexGaussianMeasure :
    stdComplexGaussianMeasure = complexGaussianMeasure 0 1 := by
  have h := congrArg (fun μ ↦ μ.map Complex.equivRealProdCLM.symm)
    map_re_im_stdComplexGaussianMeasure
  rw [Measure.map_map Complex.equivRealProdCLM.symm.continuous.measurable (by fun_prop),
    show (Complex.equivRealProdCLM.symm ∘ fun z : ℂ ↦ (z.re, z.im)) = id by
      ext z; apply Complex.ext <;> simp [Complex.equivRealProdCLM_symm_apply],
    Measure.map_id] at h
  simpa [complexGaussianMeasure_def, one_div] using h
private theorem properComplexGaussianMeasure_one_eq (n : ℕ) :
    properComplexGaussianMeasure (0 : Fin n → ℂ) (1 : Matrix (Fin n) (Fin n) ℂ) =
      complexGaussianVecMeasure n 1 := by
  rw [properComplexGaussianMeasure_zero_one_eq_pi (Fin n),
    stdComplexGaussianMeasure_eq_complexGaussianMeasure, complexGaussianVecMeasure_def]
private theorem properComplexGaussianMeasure_scalar_eq (n : ℕ) (v : ℝ≥0) :
    properComplexGaussianMeasure (0 : Fin n → ℂ) (((v : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) =
      complexGaussianVecMeasure n v := by
  let L : Matrix (Fin n) (Fin n) ℂ := ((Real.sqrt v : ℝ) : ℂ) • 1
  have haff := map_affine_properComplexGaussianMeasure (0 : Fin n → ℂ)
    (Matrix.PosSemidef.one (n := Fin n) (R := ℂ)) L 0
  have hL : L * 1 * Lᴴ = (((v : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    ext i j; suffices (Real.sqrt v : ℂ) * ((Real.sqrt v : ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ) i j) =
        (v : ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ) i j by simpa [L]
    rw [← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt v.coe_nonneg]
  have hmp := (measurePreserving_scale_complexGaussian v).map_eq
  have : SigmaFinite ((complexGaussianMeasure 0 1).map fun z : ℂ ↦ (Real.sqrt v : ℂ) * z) := by
    rw [hmp]; infer_instance
  rw [Matrix.mulVec_zero, add_zero, hL, properComplexGaussianMeasure_one_eq] at haff
  rw [← haff, show (fun z : Fin n → ℂ ↦ L *ᵥ z + 0) =
      fun z i ↦ (Real.sqrt v : ℂ) * z i by
        ext z i; simp [L, Matrix.smul_mulVec, Matrix.one_mulVec],
    complexGaussianVecMeasure_def, complexGaussianVecMeasure_def,
    Measure.pi_map_pi fun _ ↦ (by fun_prop)]
  simp_rw [hmp]

/-! ### Two-Round VL-XP-HARQ Code Carrier and Per-Message Decoding Error Probability -/

/-- A deterministic two-round VL-XP-HARQ code with message-set sizes `M₁, M₂` and round
blocklengths `N₁, N₂`. -/
structure TwoRoundHarqCode (M₁ M₂ N₁ N₂ : ℕ) where
  /-- First-round encoder mapping `m₁` to an `N₁`-symbol complex codeword. -/
  enc1 : Fin M₁ → Fin N₁ → ℂ
  /-- Second-round cross-packet encoder mapping `(m₁, m₂)` to an `N₂`-symbol complex codeword. -/
  enc2 : Fin M₁ → Fin M₂ → Fin N₂ → ℂ
  /-- Joint two-round decoder mapping received vectors `(y₁, y₂)` to `(m̂₁, m̂₂)`. -/
  dec : (Fin N₁ → ℂ) → (Fin N₂ → ℂ) → Fin M₁ × Fin M₂
/-- Per-codeword unit average symbol-power constraint on a deterministic two-round HARQ code,
matching the channel normalization `receivedCodeword P_k h_k x_k z_k = √P_k * h_k * x_k + z_k`
at average transmit power at most `P_k`. -/
def IsUnitPowerHarqCode {M₁ M₂ N₁ N₂ : ℕ} (c : TwoRoundHarqCode M₁ M₂ N₁ N₂) : Prop :=
  (∀ m₁ : Fin M₁, ∑ i : Fin N₁, ‖c.enc1 m₁ i‖ ^ 2 ≤ (N₁ : ℝ)) ∧
    (∀ (m₁ : Fin M₁) (m₂ : Fin M₂), ∑ i : Fin N₂, ‖c.enc2 m₁ m₂ i‖ ^ 2 ≤ (N₂ : ℝ))
theorem isUnitPowerHarqCode_def {M₁ M₂ N₁ N₂ : ℕ} (c : TwoRoundHarqCode M₁ M₂ N₁ N₂) :
    IsUnitPowerHarqCode c = ((∀ m₁ : Fin M₁, ∑ i : Fin N₁, ‖c.enc1 m₁ i‖ ^ 2 ≤ (N₁ : ℝ)) ∧
      (∀ (m₁ : Fin M₁) (m₂ : Fin M₂), ∑ i : Fin N₂, ‖c.enc2 m₁ m₂ i‖ ^ 2 ≤ (N₂ : ℝ))) := by rfl
@[simp, grind =] theorem isUnitPowerHarqCode_iff {M₁ M₂ N₁ N₂ : ℕ}
    {c : TwoRoundHarqCode M₁ M₂ N₁ N₂} : IsUnitPowerHarqCode c ↔
      (∀ m₁ : Fin M₁, ∑ i : Fin N₁, ‖c.enc1 m₁ i‖ ^ 2 ≤ (N₁ : ℝ)) ∧
      (∀ (m₁ : Fin M₁) (m₂ : Fin M₂), ∑ i : Fin N₂, ‖c.enc2 m₁ m₂ i‖ ^ 2 ≤ (N₂ : ℝ)) := Iff.rfl
/-- Per-message decoding error probability of `c` on `(m₁, m₂)` over the two-round complex AWGN
block-fading channel with transmit powers `P₁, P₂`, channel gains `h₁, h₂`, and circularly
symmetric complex Gaussian noise `properComplexGaussianMeasure 0 ((σ_sq : ℂ) • 1)`. -/
def twoRoundErrorProb {M₁ M₂ N₁ N₂ : ℕ} (c : TwoRoundHarqCode M₁ M₂ N₁ N₂)
    (P₁ P₂ : ℝ) (h₁ h₂ : ℂ) (σ_sq : ℝ) (m₁ : Fin M₁) (m₂ : Fin M₂) : ℝ :=
  ((properComplexGaussianMeasure (0 : Fin N₁ → ℂ)
      ((σ_sq : ℂ) • (1 : Matrix (Fin N₁) (Fin N₁) ℂ))).prod
    (properComplexGaussianMeasure (0 : Fin N₂ → ℂ)
      ((σ_sq : ℂ) • (1 : Matrix (Fin N₂) (Fin N₂) ℂ)))).real
    {z | c.dec (receivedCodeword P₁ h₁ (c.enc1 m₁) z.1)
      (receivedCodeword P₂ h₂ (c.enc2 m₁ m₂) z.2) ≠ (m₁, m₂)}
theorem twoRoundErrorProb_def {M₁ M₂ N₁ N₂ : ℕ} (c : TwoRoundHarqCode M₁ M₂ N₁ N₂)
    (P₁ P₂ : ℝ) (h₁ h₂ : ℂ) (σ_sq : ℝ) (m₁ : Fin M₁) (m₂ : Fin M₂) :
    twoRoundErrorProb c P₁ P₂ h₁ h₂ σ_sq m₁ m₂ =
      ((properComplexGaussianMeasure (0 : Fin N₁ → ℂ)
          ((σ_sq : ℂ) • (1 : Matrix (Fin N₁) (Fin N₁) ℂ))).prod
        (properComplexGaussianMeasure (0 : Fin N₂ → ℂ)
          ((σ_sq : ℂ) • (1 : Matrix (Fin N₂) (Fin N₂) ℂ)))).real
        {z | c.dec (receivedCodeword P₁ h₁ (c.enc1 m₁) z.1)
          (receivedCodeword P₂ h₂ (c.enc2 m₁ m₂) z.2) ≠ (m₁, m₂)} := by rfl
theorem twoRoundErrorProb_nonneg {M₁ M₂ N₁ N₂ : ℕ} (c : TwoRoundHarqCode M₁ M₂ N₁ N₂)
    (P₁ P₂ : ℝ) (h₁ h₂ : ℂ) (σ_sq : ℝ) (m₁ : Fin M₁) (m₂ : Fin M₂) :
    0 ≤ twoRoundErrorProb c P₁ P₂ h₁ h₂ σ_sq m₁ m₂ := measureReal_nonneg
theorem twoRoundErrorProb_le_one {M₁ M₂ N₁ N₂ : ℕ} (c : TwoRoundHarqCode M₁ M₂ N₁ N₂)
    (P₁ P₂ : ℝ) (h₁ h₂ : ℂ) (σ_sq : ℝ) (m₁ : Fin M₁) (m₂ : Fin M₂) :
    twoRoundErrorProb c P₁ P₂ h₁ h₂ σ_sq m₁ m₂ ≤ 1 := measureReal_le_one
private theorem twoRoundErrorProb_eq_vec {M₁ M₂ N₁ N₂ : ℕ} (c : TwoRoundHarqCode M₁ M₂ N₁ N₂)
    (P₁ P₂ : ℝ) (h₁ h₂ : ℂ) (σn : ℝ≥0) (m₁ : Fin M₁) (m₂ : Fin M₂) :
    twoRoundErrorProb c P₁ P₂ h₁ h₂ (σn : ℝ) m₁ m₂ =
      ((complexGaussianVecMeasure N₁ σn).prod (complexGaussianVecMeasure N₂ σn)).real
        {z | c.dec (receivedCodeword P₁ h₁ (c.enc1 m₁) z.1)
          (receivedCodeword P₂ h₂ (c.enc2 m₁ m₂) z.2) ≠ (m₁, m₂)} := by
  rw [twoRoundErrorProb_def, properComplexGaussianMeasure_scalar_eq,
    properComplexGaussianMeasure_scalar_eq]

/-! ### Differential-Entropy Joint Typicality, Completing the Square, and Packing Lemma -/

/-- Differential-entropy jointly typical set $A_\varepsilon^{\star N}$ for an `N`-symbol complex
AWGN block-fading channel `y = √P_k h_k x + z` with unit-variance Gaussian input and noise
variance `σ_sq`. -/
def gaussianJointTypicalSet (N : ℕ) (P_k : ℝ) (h_k : ℂ) (σ_sq ε : ℝ) :
    Set ((Fin N → ℂ) × (Fin N → ℂ)) :=
  {xy | |(∑ i : Fin N, ‖xy.1 i‖ ^ 2) - (N : ℝ)| ≤ (N : ℝ) * ε * Real.log 2 ∧
    |(∑ i : Fin N, ‖xy.2 i‖ ^ 2 / (σ_sq + ‖(Real.sqrt P_k : ℂ) * h_k‖ ^ 2)) - (N : ℝ)| ≤
      (N : ℝ) * ε * Real.log 2 ∧
    |(∑ i : Fin N, (‖xy.1 i‖ ^ 2 + ‖xy.2 i - (Real.sqrt P_k : ℂ) * h_k * xy.1 i‖ ^ 2 / σ_sq)) -
      2 * (N : ℝ)| ≤ (N : ℝ) * ε * Real.log 2}
@[simp, grind =] theorem mem_gaussianJointTypicalSet {N : ℕ} {P_k : ℝ} {h_k : ℂ} {σ_sq ε : ℝ}
    {xy : (Fin N → ℂ) × (Fin N → ℂ)} : xy ∈ gaussianJointTypicalSet N P_k h_k σ_sq ε ↔
      |(∑ i : Fin N, ‖xy.1 i‖ ^ 2) - (N : ℝ)| ≤ (N : ℝ) * ε * Real.log 2 ∧
      |(∑ i : Fin N, ‖xy.2 i‖ ^ 2 / (σ_sq + ‖(Real.sqrt P_k : ℂ) * h_k‖ ^ 2)) - (N : ℝ)| ≤
        (N : ℝ) * ε * Real.log 2 ∧
      |(∑ i : Fin N, (‖xy.1 i‖ ^ 2 + ‖xy.2 i - (Real.sqrt P_k : ℂ) * h_k * xy.1 i‖ ^ 2 / σ_sq)) -
        2 * (N : ℝ)| ≤ (N : ℝ) * ε * Real.log 2 := Iff.rfl
theorem measurableSet_gaussianJointTypicalSet (N : ℕ) (P_k : ℝ) (h_k : ℂ) (σ_sq ε : ℝ) :
    MeasurableSet (gaussianJointTypicalSet N P_k h_k σ_sq ε) := by
  refine ((measurableSet_le ?_ (measurable_const : Measurable fun _ : (Fin N → ℂ) × (Fin N → ℂ) ↦
      (N : ℝ) * ε * Real.log 2)).inter
    ((measurableSet_le ?_ (measurable_const : Measurable fun _ : (Fin N → ℂ) × (Fin N → ℂ) ↦
      (N : ℝ) * ε * Real.log 2)).inter
      (measurableSet_le ?_ (measurable_const : Measurable fun _ : (Fin N → ℂ) × (Fin N → ℂ) ↦
        (N : ℝ) * ε * Real.log 2)))) <;> fun_prop
private def complexGaussianJointVecPDF (N : ℕ) (P_k : ℝ) (h_k : ℂ) (σ_sq : ℝ)
    (xy : (Fin N → ℂ) × (Fin N → ℂ)) : ℝ :=
  ∏ i : Fin N, complexGaussianPDF 0 1 (xy.1 i) *
    complexGaussianPDF ((Real.sqrt P_k : ℂ) * h_k * xy.1 i) σ_sq (xy.2 i)
private theorem complexGaussianJointVecPDF_def (N : ℕ) (P_k : ℝ) (h_k : ℂ) (σ_sq : ℝ)
    (xy : (Fin N → ℂ) × (Fin N → ℂ)) : complexGaussianJointVecPDF N P_k h_k σ_sq xy =
      ∏ i : Fin N, complexGaussianPDF 0 1 (xy.1 i) *
        complexGaussianPDF ((Real.sqrt P_k : ℂ) * h_k * xy.1 i) σ_sq (xy.2 i) := rfl
private theorem complexGaussianJointVecPDF_nonneg (N : ℕ) (P_k : ℝ) (h_k : ℂ) (σ_sq : ℝ)
    (xy : (Fin N → ℂ) × (Fin N → ℂ)) : 0 ≤ complexGaussianJointVecPDF N P_k h_k σ_sq xy :=
  Finset.prod_nonneg fun _ _ ↦
    mul_nonneg (complexGaussianPDF_nonneg _ _ _) (complexGaussianPDF_nonneg _ _ _)
@[local fun_prop] private theorem measurable_complexGaussianJointVecPDF
    (N : ℕ) (P_k : ℝ) (h_k : ℂ) (σ_sq : ℝ) :
    Measurable (complexGaussianJointVecPDF N P_k h_k σ_sq) := by
  unfold complexGaussianJointVecPDF; fun_prop
private theorem complexGaussianPDF_mul_channel_eq (α x y : ℂ) {σ_sq : ℝ} (hσ : 0 < σ_sq) :
    let S := σ_sq + ‖α‖ ^ 2
    complexGaussianPDF 0 1 x * complexGaussianPDF (α * x) σ_sq y =
      complexGaussianPDF 0 S y * complexGaussianPDF ((S⁻¹ : ℝ) • (star α * y)) (σ_sq / S) x := by
  intro S; have hS : 0 < S := by dsimp [S]; positivity
  rw [complexGaussianPDF_eq_exp 0 zero_lt_one x, complexGaussianPDF_eq_exp (α * x) hσ y,
    complexGaussianPDF_eq_exp 0 hS y,
    complexGaussianPDF_eq_exp ((S⁻¹ : ℝ) • (star α * y)) (div_pos hσ hS) x, sub_zero, sub_zero]
  have hpref : (Real.pi * 1)⁻¹ * (Real.pi * σ_sq)⁻¹ =
      (Real.pi * S)⁻¹ * (Real.pi * (σ_sq / S))⁻¹ := by field_simp [Real.pi_ne_zero, hσ.ne', hS.ne']
  have hexp : -‖x‖ ^ 2 / 1 + -‖y - α * x‖ ^ 2 / σ_sq =
      -‖y‖ ^ 2 / S + -‖x - (S⁻¹ : ℝ) • (star α * y)‖ ^ 2 / (σ_sq / S) := by
    have hS_eq : S = σ_sq + (α.re ^ 2 + α.im ^ 2) := by dsimp [S]; rw [norm_sq_eq_re_sq_add_im_sq]
    simp only [norm_sq_eq_re_sq_add_im_sq, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.real_smul, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      add_zero, Complex.star_def, Complex.conj_re, Complex.conj_im]
    field_simp [hσ.ne', hS.ne']; rw [hS_eq]; ring
  rw [mul_mul_mul_comm, hpref, ← Real.exp_add, hexp, Real.exp_add, mul_mul_mul_comm]
private def receivedShearEquiv (N : ℕ) (P_k : ℝ) (h_k : ℂ) :
    (Fin N → ℂ) × (Fin N → ℂ) ≃ᵐ (Fin N → ℂ) × (Fin N → ℂ) where
  toFun xz := (xz.1, xz.2 - fun i ↦ (Real.sqrt P_k : ℂ) * h_k * xz.1 i)
  invFun xy := (xy.1, receivedCodeword P_k h_k xy.1 xy.2)
  left_inv _ := Prod.ext rfl (funext fun _ ↦ by simp [receivedCodeword_apply])
  right_inv _ := Prod.ext rfl (funext fun _ ↦ by simp [receivedCodeword_apply])
  measurable_toFun := Measurable.prodMk measurable_fst
    (measurable_snd.sub (measurable_pi_iff.mpr fun _ ↦ by fun_prop))
  measurable_invFun := Measurable.prodMk measurable_fst
    (measurable_pi_iff.mpr fun _ ↦ by simp only [receivedCodeword_apply]; fun_prop)
private theorem volume_preserving_receivedShearEquiv (N : ℕ) (P_k : ℝ) (h_k : ℂ) :
    MeasurePreserving (receivedShearEquiv N P_k h_k) volume volume := by
  refine ⟨(receivedShearEquiv N P_k h_k).measurable, Measure.ext_of_lintegral _ fun φ hφ ↦ ?_⟩
  rw [lintegral_map hφ (receivedShearEquiv N P_k h_k).measurable,
    Measure.volume_eq_prod (Fin N → ℂ) (Fin N → ℂ)]
  let μ : Measure (Fin N → ℂ) := volume
  change ∫⁻ xz, (φ ∘ receivedShearEquiv N P_k h_k) xz ∂(μ.prod μ) = ∫⁻ xy, φ xy ∂(μ.prod μ)
  rw [lintegral_prod _ (hφ.comp (receivedShearEquiv N P_k h_k).measurable).aemeasurable,
    lintegral_prod _ hφ.aemeasurable]
  exact lintegral_congr fun x ↦ by
    simpa [receivedShearEquiv, sub_eq_add_neg, add_comm] using
      lintegral_add_left_eq_self (fun y : Fin N → ℂ ↦ φ (x, y))
        (-(fun i ↦ (Real.sqrt P_k : ℂ) * h_k * x i))
private theorem prod_complexGaussianVecMeasure_eq_withDensity (N : ℕ) {v : ℝ≥0} (hv : v ≠ 0) :
    (complexGaussianVecMeasure N 1).prod (complexGaussianVecMeasure N v) =
      (volume : Measure ((Fin N → ℂ) × (Fin N → ℂ))).withDensity (fun xy ↦
        ENNReal.ofReal (complexGaussianVecPDF N 1 xy.1 * complexGaussianVecPDF N v xy.2)) := by
  rw [complexGaussianVecMeasure_eq_withDensity N one_ne_zero,
    complexGaussianVecMeasure_eq_withDensity N hv, Measure.volume_eq_prod (Fin N → ℂ) (Fin N → ℂ)]
  change ((volume : Measure (Fin N → ℂ)).withDensity
      (fun x ↦ ENNReal.ofReal (complexGaussianVecPDF N 1 x))).prod
    ((volume : Measure (Fin N → ℂ)).withDensity
      (fun y ↦ ENNReal.ofReal (complexGaussianVecPDF N v y))) = _
  rw [prod_withDensity (by fun_prop) (by fun_prop)]
  congr 1 with xy; exact (ENNReal.ofReal_mul (complexGaussianVecPDF_nonneg N 1 xy.1)).symm
private theorem complexGaussianVecMeasure_joint_receivedCodeword_eq_withDensity
    (N : ℕ) (P_k : ℝ) (h_k : ℂ) {σ_sq : ℝ} (hσ : 0 < σ_sq) :
    ((complexGaussianVecMeasure N 1).prod (complexGaussianVecMeasure N ⟨σ_sq, hσ.le⟩)).map
      (fun xz ↦ (xz.1, receivedCodeword P_k h_k xz.1 xz.2)) =
      volume.withDensity
        (fun xy ↦ ENNReal.ofReal (complexGaussianJointVecPDF N P_k h_k σ_sq xy)) := by
  let σn : ℝ≥0 := ⟨σ_sq, hσ.le⟩
  have hσ_ne : σn ≠ 0 := fun h ↦ hσ.ne' (congrArg NNReal.toReal h)
  have hsymm : (fun xz : (Fin N → ℂ) × (Fin N → ℂ) ↦ (xz.1, receivedCodeword P_k h_k xz.1 xz.2)) =
      (receivedShearEquiv N P_k h_k).symm := rfl
  change ((complexGaussianVecMeasure N 1).prod (complexGaussianVecMeasure N σn)).map
      (fun xz ↦ (xz.1, receivedCodeword P_k h_k xz.1 xz.2)) = _
  rw [prod_complexGaussianVecMeasure_eq_withDensity N hσ_ne, show (σn : ℝ) = σ_sq from rfl, hsymm,
    map_withDensity_measurableEquiv (receivedShearEquiv N P_k h_k)
      (volume_preserving_receivedShearEquiv N P_k h_k) (by fun_prop)]
  congr 1 with xy
  simp only [Function.comp_apply, receivedShearEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
    complexGaussianVecPDF_def, complexGaussianJointVecPDF_def, ← Finset.prod_mul_distrib,
    Pi.sub_apply, complexGaussianPDF_sub_zero]
private theorem complexGaussianVecMeasure_map_receivedCodeword
    (N : ℕ) (P_k : ℝ) (h_k : ℂ) {σ_sq : ℝ} (hσ : 0 < σ_sq) :
    ((complexGaussianVecMeasure N 1).prod (complexGaussianVecMeasure N ⟨σ_sq, hσ.le⟩)).map
      (fun xz ↦ receivedCodeword P_k h_k xz.1 xz.2) =
      complexGaussianVecMeasure N ⟨σ_sq + ‖(Real.sqrt P_k : ℂ) * h_k‖ ^ 2, by positivity⟩ := by
  let α : ℂ := (Real.sqrt P_k : ℂ) * h_k
  let S : ℝ := σ_sq + ‖α‖ ^ 2
  have hS : 0 < S := by dsimp [S]; positivity
  let Sn : ℝ≥0 := ⟨S, hS.le⟩
  have hS_ne : Sn ≠ 0 := fun h ↦ hS.ne' (congrArg NNReal.toReal h)
  have hm_joint : Measurable fun xz : (Fin N → ℂ) × (Fin N → ℂ) ↦
      (xz.1, receivedCodeword P_k h_k xz.1 xz.2) := (receivedShearEquiv N P_k h_k).symm.measurable
  change ((complexGaussianVecMeasure N 1).prod (complexGaussianVecMeasure N ⟨σ_sq, hσ.le⟩)).map
      (Prod.snd ∘ fun xz ↦ (xz.1, receivedCodeword P_k h_k xz.1 xz.2)) =
    complexGaussianVecMeasure N Sn
  rw [← Measure.map_map measurable_snd hm_joint,
    complexGaussianVecMeasure_joint_receivedCodeword_eq_withDensity N P_k h_k hσ,
    complexGaussianVecMeasure_eq_withDensity N hS_ne, show (Sn : ℝ) = S from rfl]
  ext s hs
  rw [Measure.map_apply measurable_snd hs, withDensity_apply _ (measurable_snd hs),
    withDensity_apply _ hs, show (Prod.snd ⁻¹' s : Set ((Fin N → ℂ) × (Fin N → ℂ))) =
      Set.univ ×ˢ s by ext; simp, Measure.volume_eq_prod (Fin N → ℂ) (Fin N → ℂ),
    ← Measure.prod_restrict Set.univ s, Measure.restrict_univ, lintegral_prod_symm _ (by fun_prop)]
  refine setLIntegral_congr_fun hs fun y _ ↦ ?_
  have hx_int : ∀ i : Fin N, Integrable (fun z : ℂ ↦
      complexGaussianPDF 0 1 z * complexGaussianPDF (α * z) σ_sq (y i)) volume := fun i ↦ by
    simp_rw [complexGaussianPDF_mul_channel_eq α _ (y i) hσ]
    exact (integrable_complexGaussianPDF _ (div_pos hσ hS)).const_mul _
  have hprod_int : Integrable
      (fun x : Fin N → ℂ ↦ complexGaussianJointVecPDF N P_k h_k σ_sq (x, y)) volume :=
    Integrable.fintype_prod_dep hx_int
  rw [← ofReal_integral_eq_lintegral_ofReal hprod_int
    (ae_of_all _ fun x ↦ complexGaussianJointVecPDF_nonneg N P_k h_k σ_sq (x, y))]
  congr 1
  calc
    ∫ x : Fin N → ℂ, complexGaussianJointVecPDF N P_k h_k σ_sq (x, y)
      = ∏ i : Fin N, ∫ z : ℂ, complexGaussianPDF 0 1 z * complexGaussianPDF (α * z) σ_sq (y i) := by
        simp_rw [complexGaussianJointVecPDF_def, α]
        exact integral_fintype_prod_volume_eq_prod
          fun (i : Fin N) (z : ℂ) ↦ complexGaussianPDF 0 1 z * complexGaussianPDF (α * z) σ_sq (y i)
    _ = ∏ i : Fin N, complexGaussianPDF 0 S (y i) := Finset.prod_congr rfl fun i _ ↦ by
        simp_rw [complexGaussianPDF_mul_channel_eq α _ (y i) hσ]
        rw [integral_const_mul, integral_complexGaussianPDF_eq_one _ (div_pos hσ hS), mul_one]
    _ = complexGaussianVecPDF N S y := rfl
/-- Marginal law of `Y = receivedCodeword P_k h_k X Z` for independent
`X ~ properComplexGaussianMeasure 0 1` and
`Z ~ properComplexGaussianMeasure 0 ((σ_sq : ℂ) • 1)`: `Y` has distribution
`properComplexGaussianMeasure 0 (((σ_sq + ‖(Real.sqrt P_k : ℂ) * h_k‖ ^ 2 : ℝ) : ℂ) • 1)`. -/
theorem properComplexGaussianMeasure_map_receivedCodeword
    (N : ℕ) (P_k : ℝ) (h_k : ℂ) {σ_sq : ℝ} (hσ : 0 < σ_sq) :
    ((properComplexGaussianMeasure (0 : Fin N → ℂ) (1 : Matrix (Fin N) (Fin N) ℂ)).prod
      (properComplexGaussianMeasure (0 : Fin N → ℂ)
        ((σ_sq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)))).map
      (fun xz ↦ receivedCodeword P_k h_k xz.1 xz.2) =
      properComplexGaussianMeasure (0 : Fin N → ℂ)
        (((σ_sq + ‖(Real.sqrt P_k : ℂ) * h_k‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
  let σn : ℝ≥0 := ⟨σ_sq, hσ.le⟩
  let Sn : ℝ≥0 := ⟨σ_sq + ‖(Real.sqrt P_k : ℂ) * h_k‖ ^ 2, by positivity⟩
  rw [properComplexGaussianMeasure_one_eq, show (σ_sq : ℂ) = ((σn : ℝ) : ℂ) from rfl,
    properComplexGaussianMeasure_scalar_eq N σn,
    show ((σ_sq + ‖(Real.sqrt P_k : ℂ) * h_k‖ ^ 2 : ℝ) : ℂ) = ((Sn : ℝ) : ℂ) from rfl,
    properComplexGaussianMeasure_scalar_eq N Sn]
  exact complexGaussianVecMeasure_map_receivedCodeword N P_k h_k hσ
private theorem output_var_div_noise_eq_one_add_roundSNR {P_k σ_sq : ℝ} (hP : 0 ≤ P_k)
    (hσ : 0 < σ_sq) (h_k : ℂ) :
    (σ_sq + ‖(Real.sqrt P_k : ℂ) * h_k‖ ^ 2) / σ_sq = 1 + roundSNR P_k σ_sq (‖h_k‖ ^ 2) := by
  have hgain : ‖(Real.sqrt P_k : ℂ) * h_k‖ ^ 2 = ‖h_k‖ ^ 2 * P_k := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg P_k), mul_pow,
      Real.sq_sqrt hP, mul_comm]
  rw [hgain, add_div, div_self hσ.ne', ← roundSNR_def]
private theorem complexGaussianVecPDF_mul_le_joint_of_mem_typicalSet
    {N : ℕ} {P_k σ_sq ε : ℝ} {h_k : ℂ} (hP : 0 ≤ P_k) (hσ : 0 < σ_sq)
    {xy : (Fin N → ℂ) × (Fin N → ℂ)} (hxy : xy ∈ gaussianJointTypicalSet N P_k h_k σ_sq ε) :
    let S := σ_sq + ‖(Real.sqrt P_k : ℂ) * h_k‖ ^ 2
    complexGaussianVecPDF N 1 xy.1 * complexGaussianVecPDF N S xy.2 ≤
      (2 : ℝ) ^ (3 * (N : ℝ) * ε - roundMutualInfo (N : ℝ) (roundSNR P_k σ_sq (‖h_k‖ ^ 2))) *
        complexGaussianJointVecPDF N P_k h_k σ_sq xy := by
  intro S
  let α : ℂ := (Real.sqrt P_k : ℂ) * h_k
  have hS : 0 < S := by dsimp [S]; positivity
  obtain ⟨ht1, ht2, ht3⟩ := mem_gaussianJointTypicalSet.mp hxy
  have hvec : ∀ {v : ℝ}, 0 < v → ∀ w : Fin N → ℂ, complexGaussianVecPDF N v w =
      (Real.pi * v)⁻¹ ^ N * Real.exp (-(∑ i : Fin N, ‖w i‖ ^ 2 / v)) := fun hv w ↦ by
    rw [complexGaussianVecPDF_def]
    simp_rw [complexGaussianPDF_eq_exp 0 hv, sub_zero, neg_div]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, Finset.sum_neg_distrib]
  have hX : complexGaussianVecPDF N 1 xy.1 =
      Real.pi⁻¹ ^ N * Real.exp (-(∑ i : Fin N, ‖xy.1 i‖ ^ 2)) := by
    simpa [mul_one, div_one] using hvec zero_lt_one xy.1
  have hY := hvec hS xy.2
  have hXY : complexGaussianJointVecPDF N P_k h_k σ_sq xy =
      (Real.pi⁻¹ ^ N * (Real.pi * σ_sq)⁻¹ ^ N) *
        Real.exp (-(∑ i : Fin N, (‖xy.1 i‖ ^ 2 + ‖xy.2 i - α * xy.1 i‖ ^ 2 / σ_sq))) := by
    rw [complexGaussianJointVecPDF_def]
    have hterm : ∀ i : Fin N, complexGaussianPDF 0 1 (xy.1 i) *
          complexGaussianPDF ((Real.sqrt P_k : ℂ) * h_k * xy.1 i) σ_sq (xy.2 i) =
        (Real.pi⁻¹ * (Real.pi * σ_sq)⁻¹) *
          Real.exp (-(‖xy.1 i‖ ^ 2 + ‖xy.2 i - α * xy.1 i‖ ^ 2 / σ_sq)) := fun i ↦ by
      rw [complexGaussianPDF_eq_exp 0 zero_lt_one,
        complexGaussianPDF_eq_exp ((Real.sqrt P_k : ℂ) * h_k * xy.1 i) hσ,
        sub_zero, mul_one, neg_div, div_one, neg_div]
      change Real.pi⁻¹ * rexp (-‖xy.1 i‖ ^ 2) *
          ((Real.pi * σ_sq)⁻¹ * rexp (-(‖xy.2 i - α * xy.1 i‖ ^ 2 / σ_sq))) = _
      rw [mul_mul_mul_comm, ← Real.exp_add, neg_add]
    simp_rw [hterm]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      mul_pow, ← Real.exp_sum, Finset.sum_neg_distrib]
  have hsnr := (output_var_div_noise_eq_one_add_roundSNR hP hσ h_k).symm
  have hrpow_mi :
      (2 : ℝ) ^ (-roundMutualInfo (N : ℝ) (roundSNR P_k σ_sq (‖h_k‖ ^ 2))) = (σ_sq / S) ^ N := by
    rw [roundMutualInfo_def,
      show -((N : ℝ) * Real.logb 2 (1 + roundSNR P_k σ_sq (‖h_k‖ ^ 2))) =
        Real.logb 2 (S / σ_sq) * -(N : ℝ) by rw [hsnr]; ring,
      Real.rpow_mul zero_le_two, Real.rpow_logb zero_lt_two (by norm_num) (div_pos hS hσ),
      Real.rpow_neg (div_nonneg hS.le hσ.le), Real.rpow_natCast, ← inv_pow, inv_div]
  have hpref : Real.pi⁻¹ ^ N * (Real.pi * S)⁻¹ ^ N =
      (σ_sq / S) ^ N * (Real.pi⁻¹ ^ N * (Real.pi * σ_sq)⁻¹ ^ N) := by
    have hbase : (Real.pi * S)⁻¹ = (σ_sq / S) * (Real.pi * σ_sq)⁻¹ := by
      field_simp [Real.pi_ne_zero, hσ.ne', hS.ne']
    rw [hbase, mul_pow]; ring
  have hexp_diff : -(∑ i : Fin N, ‖xy.1 i‖ ^ 2) + -(∑ i : Fin N, ‖xy.2 i‖ ^ 2 / S) ≤
      3 * (N : ℝ) * ε * Real.log 2 +
        -(∑ i : Fin N, (‖xy.1 i‖ ^ 2 + ‖xy.2 i - α * xy.1 i‖ ^ 2 / σ_sq)) := by
    linarith [(abs_le.mp ht1).1, (abs_le.mp ht2).1, (abs_le.mp ht3).2]
  have h2pow_eps : Real.exp (3 * (N : ℝ) * ε * Real.log 2) = (2 : ℝ) ^ (3 * (N : ℝ) * ε) := by
    rw [Real.rpow_def_of_pos zero_lt_two]; congr 1; ring
  rw [hX, hY, hXY]
  calc
    Real.pi⁻¹ ^ N * rexp (-(∑ i : Fin N, ‖xy.1 i‖ ^ 2)) *
        ((Real.pi * S)⁻¹ ^ N * rexp (-(∑ i : Fin N, ‖xy.2 i‖ ^ 2 / S)))
      = (Real.pi⁻¹ ^ N * (Real.pi * S)⁻¹ ^ N) *
          rexp (-(∑ i : Fin N, ‖xy.1 i‖ ^ 2) + -(∑ i : Fin N, ‖xy.2 i‖ ^ 2 / S)) := by
      rw [Real.exp_add]; ring
    _ ≤ ((σ_sq / S) ^ N * (Real.pi⁻¹ ^ N * (Real.pi * σ_sq)⁻¹ ^ N)) *
          rexp (3 * (N : ℝ) * ε * Real.log 2 +
            -(∑ i : Fin N, (‖xy.1 i‖ ^ 2 + ‖xy.2 i - α * xy.1 i‖ ^ 2 / σ_sq))) := by
      rw [hpref]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_diff) (by positivity)
    _ = ((2 : ℝ) ^ (3 * (N : ℝ) * ε) *
          (2 : ℝ) ^ (-roundMutualInfo (N : ℝ) (roundSNR P_k σ_sq (‖h_k‖ ^ 2)))) *
          ((Real.pi⁻¹ ^ N * (Real.pi * σ_sq)⁻¹ ^ N) *
            rexp (-(∑ i : Fin N, (‖xy.1 i‖ ^ 2 + ‖xy.2 i - α * xy.1 i‖ ^ 2 / σ_sq)))) := by
      rw [Real.exp_add, h2pow_eps, ← hrpow_mi]; ring
    _ = (2 : ℝ) ^ (3 * (N : ℝ) * ε - roundMutualInfo (N : ℝ) (roundSNR P_k σ_sq (‖h_k‖ ^ 2))) *
          ((Real.pi⁻¹ ^ N * (Real.pi * σ_sq)⁻¹ ^ N) *
            rexp (-(∑ i : Fin N, (‖xy.1 i‖ ^ 2 + ‖xy.2 i - α * xy.1 i‖ ^ 2 / σ_sq)))) := by
      rw [← Real.rpow_add zero_lt_two, sub_eq_add_neg]
private theorem gaussianJointTypicalSet_packing_le_vec (N : ℕ) {P_k σ_sq : ℝ} (h_k : ℂ) (ε : ℝ)
    (hP : 0 ≤ P_k) (hσ : 0 < σ_sq) :
    ((complexGaussianVecMeasure N 1).prod (complexGaussianVecMeasure N
      ⟨σ_sq + ‖(Real.sqrt P_k : ℂ) * h_k‖ ^ 2, by positivity⟩)).real
      (gaussianJointTypicalSet N P_k h_k σ_sq ε) ≤
      (2 : ℝ) ^ (3 * (N : ℝ) * ε - roundMutualInfo (N : ℝ) (roundSNR P_k σ_sq (‖h_k‖ ^ 2))) := by
  let S : ℝ := σ_sq + ‖(Real.sqrt P_k : ℂ) * h_k‖ ^ 2
  have hS : 0 < S := by dsimp [S]; positivity
  let Sn : ℝ≥0 := ⟨S, hS.le⟩; let σn : ℝ≥0 := ⟨σ_sq, hσ.le⟩
  have hS_ne : Sn ≠ 0 := fun h ↦ hS.ne' (congrArg NNReal.toReal h)
  let C := (2 : ℝ) ^ (3 * (N : ℝ) * ε - roundMutualInfo (N : ℝ) (roundSNR P_k σ_sq (‖h_k‖ ^ 2)))
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  let T := gaussianJointTypicalSet N P_k h_k σ_sq ε
  have hT : MeasurableSet T := measurableSet_gaussianJointTypicalSet N P_k h_k σ_sq ε
  have hm_joint : Measurable fun xz : (Fin N → ℂ) × (Fin N → ℂ) ↦
      (xz.1, receivedCodeword P_k h_k xz.1 xz.2) := (receivedShearEquiv N P_k h_k).symm.measurable
  have hjoint_le_one : (((complexGaussianVecMeasure N 1).prod (complexGaussianVecMeasure N σn)).map
      (fun xz ↦ (xz.1, receivedCodeword P_k h_k xz.1 xz.2))) T ≤ 1 :=
    (measure_mono (Set.subset_univ T)).trans_eq
      ((Measure.map_apply hm_joint MeasurableSet.univ).trans measure_univ)
  have hbound_enn : ((complexGaussianVecMeasure N 1).prod (complexGaussianVecMeasure N Sn)) T ≤
      ENNReal.ofReal C := by
    calc ((complexGaussianVecMeasure N 1).prod (complexGaussianVecMeasure N Sn)) T
      _ = ∫⁻ xy in T, ENNReal.ofReal (complexGaussianVecPDF N 1 xy.1 *
            complexGaussianVecPDF N S xy.2) ∂(volume : Measure ((Fin N → ℂ) × (Fin N → ℂ))) := by
        rw [prod_complexGaussianVecMeasure_eq_withDensity N hS_ne,
          show (Sn : ℝ) = S from rfl, withDensity_apply _ hT]
      _ ≤ ∫⁻ xy in T, (ENNReal.ofReal C * ENNReal.ofReal
            (complexGaussianJointVecPDF N P_k h_k σ_sq xy))
            ∂(volume : Measure ((Fin N → ℂ) × (Fin N → ℂ))) :=
        setLIntegral_mono' hT fun xy hxy ↦ (ENNReal.ofReal_mul hC_nn) ▸
          ENNReal.ofReal_le_ofReal (complexGaussianVecPDF_mul_le_joint_of_mem_typicalSet hP hσ hxy)
      _ = ENNReal.ofReal C * (((complexGaussianVecMeasure N 1).prod
            (complexGaussianVecMeasure N σn)).map
              (fun xz ↦ (xz.1, receivedCodeword P_k h_k xz.1 xz.2))) T := by
        rw [lintegral_const_mul _ (by fun_prop), ← withDensity_apply _ hT,
          ← complexGaussianVecMeasure_joint_receivedCodeword_eq_withDensity N P_k h_k hσ]
      _ ≤ ENNReal.ofReal C * 1 := mul_le_mul_of_nonneg_left hjoint_le_one zero_le
      _ = ENNReal.ofReal C := mul_one _
  change ((complexGaussianVecMeasure N 1).prod (complexGaussianVecMeasure N Sn)).real T ≤ C
  rw [Measure.real, ← ENNReal.toReal_ofReal hC_nn]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound_enn
/-- Continuous Gaussian Packing Lemma: for independent `X̃ ~ properComplexGaussianMeasure 0 1` and
`Y ~ properComplexGaussianMeasure 0 (((σ_sq + ‖(Real.sqrt P_k : ℂ) * h_k‖ ^ 2 : ℝ) : ℂ) • 1)`,
the probability that `(X̃, Y)` falls in `gaussianJointTypicalSet N P_k h_k σ_sq ε` is at most
`2 ^ (3 * N * ε - roundMutualInfo N (roundSNR P_k σ_sq ‖h_k‖^2))`. -/
theorem gaussianJointTypicalSet_packing_le (N : ℕ) {P_k σ_sq : ℝ} (h_k : ℂ) (ε : ℝ)
    (hP : 0 ≤ P_k) (hσ : 0 < σ_sq) :
    ((properComplexGaussianMeasure (0 : Fin N → ℂ) (1 : Matrix (Fin N) (Fin N) ℂ)).prod
      (properComplexGaussianMeasure (0 : Fin N → ℂ)
        (((σ_sq + ‖(Real.sqrt P_k : ℂ) * h_k‖ ^ 2 : ℝ) : ℂ) •
          (1 : Matrix (Fin N) (Fin N) ℂ)))).real
      (gaussianJointTypicalSet N P_k h_k σ_sq ε) ≤
      (2 : ℝ) ^ (3 * (N : ℝ) * ε - roundMutualInfo (N : ℝ) (roundSNR P_k σ_sq (‖h_k‖ ^ 2))) := by
  let Sn : ℝ≥0 := ⟨σ_sq + ‖(Real.sqrt P_k : ℂ) * h_k‖ ^ 2, by positivity⟩
  rw [properComplexGaussianMeasure_one_eq,
    show ((σ_sq + ‖(Real.sqrt P_k : ℂ) * h_k‖ ^ 2 : ℝ) : ℂ) = ((Sn : ℝ) : ℂ) from rfl,
    properComplexGaussianMeasure_scalar_eq N Sn]
  exact gaussianJointTypicalSet_packing_le_vec N h_k ε hP hσ

/-! ### Empirical Power Variance and Chebyshev $E_0$ Typicality Bound -/

private theorem norm_sq_scale_div {v : ℝ≥0} (hv : v ≠ 0) (z : ℂ) :
    ‖(Real.sqrt v : ℂ) * z‖ ^ 2 / (v : ℝ) = ‖z‖ ^ 2 := by
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt hv_pos.le, mul_div_cancel_left₀ _ hv_pos.ne']
private theorem map_norm_sq_div_complexGaussian {v : ℝ≥0} (hv : v ≠ 0) :
    (complexGaussianMeasure 0 v).map (fun z : ℂ ↦ ‖z‖ ^ 2 / (v : ℝ)) = expMeasure 1 := by
  rw [← (measurePreserving_scale_complexGaussian v).map_eq,
    Measure.map_map (by fun_prop) (by fun_prop),
    show ((fun z : ℂ ↦ ‖z‖ ^ 2 / (v : ℝ)) ∘ fun z : ℂ ↦ (Real.sqrt v : ℂ) * z) =
      fun z ↦ ‖z‖ ^ 2 by ext z; exact norm_sq_scale_div hv z,
    ← stdComplexGaussianMeasure_eq_complexGaussianMeasure, map_norm_sq_stdComplexGaussianMeasure]
private theorem memLp_norm_sq_div_complexGaussian {v : ℝ≥0} (hv : v ≠ 0) :
    MemLp (fun z : ℂ ↦ ‖z‖ ^ 2 / (v : ℝ)) 2 (complexGaussianMeasure 0 v) := by
  have h := memLp_id_expMeasure zero_lt_one
  rwa [← map_norm_sq_div_complexGaussian hv,
    memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)] at h
private theorem integral_norm_sq_div_complexGaussian {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ z : ℂ, ‖z‖ ^ 2 / (v : ℝ) ∂complexGaussianMeasure 0 v = 1 := by
  have h := integral_id_expMeasure zero_lt_one
  rw [inv_one, ← map_norm_sq_div_complexGaussian hv,
    integral_map (f := fun x : ℝ ↦ x) (by fun_prop) aestronglyMeasurable_id] at h
  exact h
private theorem variance_norm_sq_div_complexGaussian {v : ℝ≥0} (hv : v ≠ 0) :
    Var[fun z : ℂ ↦ ‖z‖ ^ 2 / (v : ℝ); complexGaussianMeasure 0 v] = 1 := by
  have h := variance_id_expMeasure zero_lt_one
  rw [one_pow, inv_one, ← map_norm_sq_div_complexGaussian hv,
    variance_map aemeasurable_id (by fun_prop)] at h
  exact h
private theorem chebyshev_complexGaussianVecMeasure (N : ℕ) {v : ℝ≥0} (hv : v ≠ 0) {c : ℝ}
    (hc : 0 < c) :
    (complexGaussianVecMeasure N v).real
      {w : Fin N → ℂ | c ≤ |(∑ i : Fin N, ‖w i‖ ^ 2 / (v : ℝ)) - (N : ℝ)|} ≤ (N : ℝ) / c ^ 2 := by
  let g : ℂ → ℝ := fun z ↦ ‖z‖ ^ 2 / (v : ℝ)
  let S_N : (Fin N → ℂ) → ℝ := ∑ i : Fin N, fun w ↦ g (w i)
  have hS_apply : ∀ w : Fin N → ℂ, S_N w = ∑ i : Fin N, ‖w i‖ ^ 2 / (v : ℝ) :=
    fun w ↦ Finset.sum_apply w Finset.univ fun i w' ↦ g (w' i)
  have hm_coord : ∀ i : Fin N, MemLp (fun w : Fin N → ℂ ↦ g (w i)) 2
      (complexGaussianVecMeasure N v) := fun i ↦
    (memLp_norm_sq_div_complexGaussian hv).comp_measurePreserving (measurePreserving_eval _ i)
  have hm : MemLp S_N 2 (complexGaussianVecMeasure N v) :=
    memLp_finsetSum' Finset.univ fun i _ ↦ hm_coord i
  have hmean : ∫ w, S_N w ∂complexGaussianVecMeasure N v = (N : ℝ) := by
    rw [funext hS_apply,
      integral_finsetSum Finset.univ fun i _ ↦ (hm_coord i).integrable one_le_two]
    have hterm : ∀ i : Fin N, ∫ w : Fin N → ℂ, g (w i) ∂complexGaussianVecMeasure N v = 1 :=
      fun i ↦ by
        rw [complexGaussianVecMeasure_def,
          integral_comp_eval (memLp_norm_sq_div_complexGaussian hv).aestronglyMeasurable,
          integral_norm_sq_div_complexGaussian hv]
    simp [hterm]
  have hvar : Var[S_N; complexGaussianVecMeasure N v] = (N : ℝ) := by
    rw [complexGaussianVecMeasure_def,
      variance_sum_pi fun _ ↦ memLp_norm_sq_div_complexGaussian hv]
    simp [variance_norm_sq_div_complexGaussian hv]
  have hcheb := meas_ge_le_variance_div_sq hm hc
  rw [hmean, hvar] at hcheb
  rw [Measure.real, show {w : Fin N → ℂ | c ≤ |(∑ i : Fin N, ‖w i‖ ^ 2 / (v : ℝ)) - (N : ℝ)|} =
      {w : Fin N → ℂ | c ≤ |S_N w - (N : ℝ)|} by ext; simp [hS_apply],
    ← ENNReal.toReal_ofReal (div_nonneg (Nat.cast_nonneg N) (sq_nonneg c))]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
private theorem measureReal_preimage_chebyshev {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : ℕ} {v : ℝ≥0} (hv : v ≠ 0) {c : ℝ} (hc : 0 < c) {g : Ω → Fin N → ℂ}
    (hg : MeasurePreserving g μ (complexGaussianVecMeasure N v)) :
    μ.real {ω | c ≤ |(∑ i : Fin N, ‖g ω i‖ ^ 2 / (v : ℝ)) - (N : ℝ)|} ≤ (N : ℝ) / c ^ 2 := by
  have hm : MeasurableSet
      {w : Fin N → ℂ | c ≤ |(∑ i : Fin N, ‖w i‖ ^ 2 / (v : ℝ)) - (N : ℝ)|} :=
    measurableSet_le measurable_const (by fun_prop)
  rw [show {ω | c ≤ |(∑ i : Fin N, ‖g ω i‖ ^ 2 / (v : ℝ)) - (N : ℝ)|} =
      g ⁻¹' {w : Fin N → ℂ | c ≤ |(∑ i : Fin N, ‖w i‖ ^ 2 / (v : ℝ)) - (N : ℝ)|} from rfl,
    measureReal_def, hg.measure_preimage hm.nullMeasurableSet, ← measureReal_def]
  exact chebyshev_complexGaussianVecMeasure N hv hc

private theorem gaussianJointTypicalSet_compl_prob_le_vec {N : ℕ} (hN : 1 ≤ N) {P_k σ_sq ε : ℝ}
    (h_k : ℂ) (hσ : 0 < σ_sq) (hε : 0 < ε) :
    ((complexGaussianVecMeasure N 1).prod (complexGaussianVecMeasure N ⟨σ_sq, hσ.le⟩)).real
      {xz : (Fin N → ℂ) × (Fin N → ℂ) |
        (xz.1, receivedCodeword P_k h_k xz.1 xz.2) ∉ gaussianJointTypicalSet N P_k h_k σ_sq ε} ≤
      9 / ((N : ℝ) * (ε * Real.log 2) ^ 2) := by
  let σn : ℝ≥0 := ⟨σ_sq, hσ.le⟩
  let μ_XZ := (complexGaussianVecMeasure N 1).prod (complexGaussianVecMeasure N σn)
  let S : ℝ := σ_sq + ‖(Real.sqrt P_k : ℂ) * h_k‖ ^ 2
  have hS : 0 < S := by dsimp [S]; positivity
  let Sn : ℝ≥0 := ⟨S, hS.le⟩
  have hS_ne : Sn ≠ 0 := fun h ↦ hS.ne' (congrArg NNReal.toReal h)
  have hσ_ne : σn ≠ 0 := fun h ↦ hσ.ne' (congrArg NNReal.toReal h)
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast hN
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let t : ℝ := (N : ℝ) * ε * Real.log 2
  have ht : 0 < t := by dsimp [t]; positivity
  let F1 : Set ((Fin N → ℂ) × (Fin N → ℂ)) :=
    {xz | t / 2 ≤ |(∑ i : Fin N, ‖xz.1 i‖ ^ 2 / ((1 : ℝ≥0) : ℝ)) - (N : ℝ)|}
  let F2 : Set ((Fin N → ℂ) × (Fin N → ℂ)) :=
    {xz | t ≤ |(∑ i : Fin N, ‖receivedCodeword P_k h_k xz.1 xz.2 i‖ ^ 2 / (Sn : ℝ)) - (N : ℝ)|}
  let F3 : Set ((Fin N → ℂ) × (Fin N → ℂ)) :=
    {xz | t / 2 ≤ |(∑ i : Fin N, ‖xz.2 i‖ ^ 2 / (σn : ℝ)) - (N : ℝ)|}
  have hsub : {xz : (Fin N → ℂ) × (Fin N → ℂ) |
        (xz.1, receivedCodeword P_k h_k xz.1 xz.2) ∉ gaussianJointTypicalSet N P_k h_k σ_sq ε} ⊆
      (F1 ∪ F2) ∪ F3 := by
    intro xz hxz; by_contra hnot
    have hn1 : |(∑ i : Fin N, ‖xz.1 i‖ ^ 2) - (N : ℝ)| < t / 2 := by
      have h : |(∑ i : Fin N, ‖xz.1 i‖ ^ 2 / ((1 : ℝ≥0) : ℝ)) - (N : ℝ)| < t / 2 :=
        not_le.mp fun h ↦ hnot (Or.inl (Or.inl h))
      simpa only [NNReal.coe_one, div_one] using h
    have hn2 : |(∑ i : Fin N, ‖receivedCodeword P_k h_k xz.1 xz.2 i‖ ^ 2 / S) - (N : ℝ)| < t :=
      not_le.mp fun h ↦ hnot (Or.inl (Or.inr h))
    have hn3 : |(∑ i : Fin N, ‖xz.2 i‖ ^ 2 / σ_sq) - (N : ℝ)| < t / 2 :=
      not_le.mp fun h ↦ hnot (Or.inr h)
    apply hxz; rw [mem_gaussianJointTypicalSet]; refine ⟨by linarith, hn2.le, ?_⟩
    have hdiff : ∀ i : Fin N,
        receivedCodeword P_k h_k xz.1 xz.2 i - (Real.sqrt P_k : ℂ) * h_k * xz.1 i = xz.2 i :=
      fun i ↦ by simp [receivedCodeword_apply]
    simp_rw [hdiff, Finset.sum_add_distrib]
    rw [show ((∑ i : Fin N, ‖xz.1 i‖ ^ 2) + ∑ i : Fin N, ‖xz.2 i‖ ^ 2 / σ_sq) - 2 * (N : ℝ) =
        ((∑ i : Fin N, ‖xz.1 i‖ ^ 2) - (N : ℝ)) + ((∑ i : Fin N, ‖xz.2 i‖ ^ 2 / σ_sq) - (N : ℝ))
      by ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hF1 : μ_XZ.real F1 ≤ 4 / ((N : ℝ) * (ε * Real.log 2) ^ 2) :=
    (measureReal_preimage_chebyshev one_ne_zero (half_pos ht) measurePreserving_fst).trans_eq
      (by dsimp [t]; field_simp [hN_pos.ne', hε.ne', hlog2.ne']; norm_num)
  have hF2 : μ_XZ.real F2 ≤ 1 / ((N : ℝ) * (ε * Real.log 2) ^ 2) :=
    (measureReal_preimage_chebyshev hS_ne ht
      ⟨measurable_snd.comp (receivedShearEquiv N P_k h_k).symm.measurable,
        complexGaussianVecMeasure_map_receivedCodeword N P_k h_k hσ⟩).trans_eq
      (by dsimp [t]; field_simp [hN_pos.ne', hε.ne', hlog2.ne'])
  have hF3 : μ_XZ.real F3 ≤ 4 / ((N : ℝ) * (ε * Real.log 2) ^ 2) :=
    (measureReal_preimage_chebyshev hσ_ne (half_pos ht) measurePreserving_snd).trans_eq
      (by dsimp [t]; field_simp [hN_pos.ne', hε.ne', hlog2.ne']; norm_num)
  calc
    μ_XZ.real {xz | (xz.1, receivedCodeword P_k h_k xz.1 xz.2) ∉
        gaussianJointTypicalSet N P_k h_k σ_sq ε}
      ≤ μ_XZ.real ((F1 ∪ F2) ∪ F3) := measureReal_mono hsub (measure_ne_top μ_XZ _)
    _ ≤ (μ_XZ.real F1 + μ_XZ.real F2) + μ_XZ.real F3 :=
      (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
    _ ≤ 4 / ((N : ℝ) * (ε * Real.log 2) ^ 2) + 1 / ((N : ℝ) * (ε * Real.log 2) ^ 2) +
          4 / ((N : ℝ) * (ε * Real.log 2) ^ 2) := by gcongr
    _ = 9 / ((N : ℝ) * (ε * Real.log 2) ^ 2) := by ring
/-- Chebyshev atypicality bound ($E_0$ bound): for `1 ≤ N`, `0 < σ_sq`, and `0 < ε`, under
independent `X ~ properComplexGaussianMeasure 0 1` and
`Z ~ properComplexGaussianMeasure 0 ((σ_sq : ℂ) • 1)`, the probability that
`(X, receivedCodeword P_k h_k X Z)` fails to be jointly typical is at most
`9 / ((N : ℝ) * (ε * Real.log 2) ^ 2)`. -/
theorem gaussianJointTypicalSet_compl_prob_le {N : ℕ} (hN : 1 ≤ N) {P_k σ_sq ε : ℝ} (h_k : ℂ)
    (hσ : 0 < σ_sq) (hε : 0 < ε) :
    ((properComplexGaussianMeasure (0 : Fin N → ℂ) (1 : Matrix (Fin N) (Fin N) ℂ)).prod
      (properComplexGaussianMeasure (0 : Fin N → ℂ)
        ((σ_sq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)))).real
      {xz : (Fin N → ℂ) × (Fin N → ℂ) |
        (xz.1, receivedCodeword P_k h_k xz.1 xz.2) ∉ gaussianJointTypicalSet N P_k h_k σ_sq ε} ≤
      9 / ((N : ℝ) * (ε * Real.log 2) ^ 2) := by
  let σn : ℝ≥0 := ⟨σ_sq, hσ.le⟩
  rw [properComplexGaussianMeasure_one_eq, show (σ_sq : ℂ) = ((σn : ℝ) : ℂ) from rfl,
    properComplexGaussianMeasure_scalar_eq N σn]
  exact gaussianJointTypicalSet_compl_prob_le_vec hN h_k hσ hε

/-! ### Random Gaussian Codebook Ensemble Bound and Deterministic Expurgation (Lemma 1) -/

/-- Simultaneous two-round joint typicality of candidate message pair `p` with `(y₁, y₂)`. -/
def IsJointlyTypicalPair {M₁ M₂ N₁ N₂ : ℕ} (P₁ P₂ : ℝ) (h₁ h₂ : ℂ) (σ_sq ε : ℝ)
    (enc1 : Fin M₁ → Fin N₁ → ℂ) (enc2 : Fin M₁ → Fin M₂ → Fin N₂ → ℂ)
    (y₁ : Fin N₁ → ℂ) (y₂ : Fin N₂ → ℂ) (p : Fin M₁ × Fin M₂) : Prop :=
  (enc1 p.1, y₁) ∈ gaussianJointTypicalSet N₁ P₁ h₁ σ_sq ε ∧
    (enc2 p.1 p.2, y₂) ∈ gaussianJointTypicalSet N₂ P₂ h₂ σ_sq ε

/-- Joint-typicality decoder for a two-round codebook `(enc1, enc2)`: returns the unique message
pair `(m₁, m₂)` whose codewords are simultaneously jointly typical with `(y₁, y₂)` in
`gaussianJointTypicalSet`; otherwise returns a default pair `(0, 0)`. -/
def typicalSetDecoder {M₁ M₂ N₁ N₂ : ℕ} [NeZero M₁] [NeZero M₂]
    (P₁ P₂ : ℝ) (h₁ h₂ : ℂ) (σ_sq ε : ℝ)
    (enc1 : Fin M₁ → Fin N₁ → ℂ) (enc2 : Fin M₁ → Fin M₂ → Fin N₂ → ℂ)
    (y₁ : Fin N₁ → ℂ) (y₂ : Fin N₂ → ℂ) : Fin M₁ × Fin M₂ :=
  @dite _ (∃ p : Fin M₁ × Fin M₂, IsJointlyTypicalPair P₁ P₂ h₁ h₂ σ_sq ε enc1 enc2 y₁ y₂ p ∧
      ∀ q : Fin M₁ × Fin M₂, IsJointlyTypicalPair P₁ P₂ h₁ h₂ σ_sq ε enc1 enc2 y₁ y₂ q → q = p)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ (0, 0))
private lemma typicalSetDecoder_eq_of_unique {M₁ M₂ N₁ N₂ : ℕ} [NeZero M₁] [NeZero M₂]
    {P₁ P₂ : ℝ} {h₁ h₂ : ℂ} {σ_sq ε : ℝ}
    {enc1 : Fin M₁ → Fin N₁ → ℂ} {enc2 : Fin M₁ → Fin M₂ → Fin N₂ → ℂ}
    {y₁ : Fin N₁ → ℂ} {y₂ : Fin N₂ → ℂ} {m₁ : Fin M₁} {m₂ : Fin M₂}
    (hm_in : IsJointlyTypicalPair P₁ P₂ h₁ h₂ σ_sq ε enc1 enc2 y₁ y₂ (m₁, m₂))
    (hm_uniq : ∀ p : Fin M₁ × Fin M₂, p ≠ (m₁, m₂) →
      ¬IsJointlyTypicalPair P₁ P₂ h₁ h₂ σ_sq ε enc1 enc2 y₁ y₂ p) :
    typicalSetDecoder P₁ P₂ h₁ h₂ σ_sq ε enc1 enc2 y₁ y₂ = (m₁, m₂) := by
  have hex : ∃ p : Fin M₁ × Fin M₂, IsJointlyTypicalPair P₁ P₂ h₁ h₂ σ_sq ε enc1 enc2 y₁ y₂ p ∧
      ∀ q : Fin M₁ × Fin M₂, IsJointlyTypicalPair P₁ P₂ h₁ h₂ σ_sq ε enc1 enc2 y₁ y₂ q → q = p :=
    ⟨(m₁, m₂), hm_in, fun q hq ↦ by by_contra hne; exact hm_uniq q hne hq⟩
  dsimp only [typicalSetDecoder]; rw [dite_eq_left hex]
  exact ((Classical.choose_spec hex).2 (m₁, m₂) hm_in).symm
private lemma typicalSetDecoder_eq_iff_unique {M₁ M₂ N₁ N₂ : ℕ} [NeZero M₁] [NeZero M₂]
    {P₁ P₂ : ℝ} {h₁ h₂ : ℂ} {σ_sq ε : ℝ}
    {enc1 : Fin M₁ → Fin N₁ → ℂ} {enc2 : Fin M₁ → Fin M₂ → Fin N₂ → ℂ}
    {y₁ : Fin N₁ → ℂ} {y₂ : Fin N₂ → ℂ} {m₁ : Fin M₁} {m₂ : Fin M₂}
    (hm0 : (m₁, m₂) ≠ (0, 0)) :
    typicalSetDecoder P₁ P₂ h₁ h₂ σ_sq ε enc1 enc2 y₁ y₂ = (m₁, m₂) ↔
      IsJointlyTypicalPair P₁ P₂ h₁ h₂ σ_sq ε enc1 enc2 y₁ y₂ (m₁, m₂) ∧
      ∀ p : Fin M₁ × Fin M₂, p ≠ (m₁, m₂) →
        ¬IsJointlyTypicalPair P₁ P₂ h₁ h₂ σ_sq ε enc1 enc2 y₁ y₂ p := by
  refine ⟨fun heq ↦ ?_, fun ⟨h1, h2⟩ ↦ typicalSetDecoder_eq_of_unique h1 h2⟩
  dsimp only [typicalSetDecoder] at heq
  by_cases hex : ∃ p : Fin M₁ × Fin M₂, IsJointlyTypicalPair P₁ P₂ h₁ h₂ σ_sq ε enc1 enc2 y₁ y₂ p ∧
      ∀ q : Fin M₁ × Fin M₂, IsJointlyTypicalPair P₁ P₂ h₁ h₂ σ_sq ε enc1 enc2 y₁ y₂ q → q = p
  · rw [dite_eq_left hex] at heq
    obtain ⟨hin, huniq⟩ := Classical.choose_spec hex
    rw [heq] at hin huniq; exact ⟨hin, fun p hne hp ↦ hne (huniq p hp)⟩
  · rw [dite_eq_right hex] at heq; exact absurd heq.symm hm0
/-- Two-round HARQ code pairing encoders `(enc1, enc2)` with `typicalSetDecoder`. -/
def typicalSetHarqCode {M₁ M₂ N₁ N₂ : ℕ} [NeZero M₁] [NeZero M₂]
    (P₁ P₂ : ℝ) (h₁ h₂ : ℂ) (σ_sq ε : ℝ)
    (enc1 : Fin M₁ → Fin N₁ → ℂ) (enc2 : Fin M₁ → Fin M₂ → Fin N₂ → ℂ) :
    TwoRoundHarqCode M₁ M₂ N₁ N₂ :=
  ⟨enc1, enc2, typicalSetDecoder P₁ P₂ h₁ h₂ σ_sq ε enc1 enc2⟩
/-- Product probability measure of an i.i.d. complex Gaussian two-round codebook `(Φ₁, Φ₂)` with
unit per-symbol variance (`properComplexGaussianMeasure 0 1`). -/
def gaussianCodebookMeasure (M₁ M₂ N₁ N₂ : ℕ) :
    Measure ((Fin M₁ → Fin N₁ → ℂ) × (Fin M₁ × Fin M₂ → Fin N₂ → ℂ)) :=
  (Measure.pi fun _ : Fin M₁ ↦
      properComplexGaussianMeasure (0 : Fin N₁ → ℂ) (1 : Matrix (Fin N₁) (Fin N₁) ℂ)).prod
    (Measure.pi fun _ : Fin M₁ × Fin M₂ ↦
      properComplexGaussianMeasure (0 : Fin N₂ → ℂ) (1 : Matrix (Fin N₂) (Fin N₂) ℂ))
theorem gaussianCodebookMeasure_def (M₁ M₂ N₁ N₂ : ℕ) :
    gaussianCodebookMeasure M₁ M₂ N₁ N₂ =
      (Measure.pi fun _ : Fin M₁ ↦
          properComplexGaussianMeasure (0 : Fin N₁ → ℂ) (1 : Matrix (Fin N₁) (Fin N₁) ℂ)).prod
        (Measure.pi fun _ : Fin M₁ × Fin M₂ ↦
          properComplexGaussianMeasure (0 : Fin N₂ → ℂ) (1 : Matrix (Fin N₂) (Fin N₂) ℂ)) := by rfl
instance instIsProbabilityMeasureGaussianCodebook (M₁ M₂ N₁ N₂ : ℕ) :
    IsProbabilityMeasure (gaussianCodebookMeasure M₁ M₂ N₁ N₂) := by
  rw [gaussianCodebookMeasure_def]; infer_instance
private theorem gaussianCodebookMeasure_eq_vec (M₁ M₂ N₁ N₂ : ℕ) :
    gaussianCodebookMeasure M₁ M₂ N₁ N₂ =
      (Measure.pi fun _ : Fin M₁ ↦ complexGaussianVecMeasure N₁ 1).prod
        (Measure.pi fun _ : Fin M₁ × Fin M₂ ↦ complexGaussianVecMeasure N₂ 1) := by
  rw [gaussianCodebookMeasure_def]; simp_rw [properComplexGaussianMeasure_one_eq]
private lemma map_prod_eval_indep {ι : Type*} [Fintype ι] {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {a b : ι} (hab : a ≠ b) :
    (Measure.pi fun _ : ι ↦ μ).map (fun f ↦ (f a, f b)) = μ.prod μ := by
  have hi := iIndepFun_pi (μ := fun _ : ι ↦ μ) (X := fun _ x ↦ x) (fun _ ↦ aemeasurable_id)
  have hind := hi.indepFun hab
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply a).aemeasurable
      (measurable_pi_apply b).aemeasurable] at hind
  simpa only [(measurePreserving_eval (fun _ : ι ↦ μ) a).map_eq,
    (measurePreserving_eval (fun _ : ι ↦ μ) b).map_eq] using hind
private lemma measurePreserving_interleave {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (μA : Measure A) (μB : Measure B) (μC : Measure C) (μD : Measure D)
    [IsProbabilityMeasure μA] [IsProbabilityMeasure μB]
    [IsProbabilityMeasure μC] [IsProbabilityMeasure μD] :
    MeasurePreserving (fun q : (A × B) × (C × D) ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2)))
      ((μA.prod μB).prod (μC.prod μD)) ((μA.prod μC).prod (μB.prod μD)) := by
  let f : (A × B) × (C × D) → (A × C) × (B × D) := fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))
  refine ⟨by fun_prop, (Measure.prod_eq fun s t hs ht ↦ ?_).symm⟩
  have hpre : MeasurableSet (f ⁻¹' (s ×ˢ t)) := (hs.prod ht).preimage (by fun_prop)
  rw [Measure.map_apply (by fun_prop) (hs.prod ht),
    show ((μA.prod μB).prod (μC.prod μD)) (f ⁻¹' (s ×ˢ t)) =
      ∫⁻ _ in f ⁻¹' (s ×ˢ t), (1 : ℝ≥0∞) ∂((μA.prod μB).prod (μC.prod μD)) by
      simp [lintegral_const],
    ← lintegral_indicator hpre (fun _ ↦ (1 : ℝ≥0∞))]
  have hl : ∀ q : (A × B) × (C × D), (f ⁻¹' (s ×ˢ t)).indicator (fun _ ↦ (1 : ℝ≥0∞)) q =
      s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (q.1.1, q.2.1) *
        t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (q.1.2, q.2.2) := fun q ↦ by
    by_cases hqs : (q.1.1, q.2.1) ∈ s <;> by_cases hqt : (q.1.2, q.2.2) ∈ t <;> simp [f, hqs, hqt]
  simp_rw [hl]; rw [lintegral_prod _ (by fun_prop)]
  have h_in : ∀ ab : A × B,
      (∫⁻ cd : C × D, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ab.1, cd.1) *
          t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ab.2, cd.2) ∂(μC.prod μD)) =
        (∫⁻ c : C, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ab.1, c) ∂μC) *
          (∫⁻ d : D, t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ab.2, d) ∂μD) := fun ab ↦
    lintegral_prod_mul
      ((measurable_const.indicator hs).comp (measurable_const.prodMk measurable_id)).aemeasurable
      ((measurable_const.indicator ht).comp (measurable_const.prodMk measurable_id)).aemeasurable
  simp_rw [h_in]
  rw [lintegral_prod_mul (measurable_const.indicator hs).lintegral_prod_right'.aemeasurable
      (measurable_const.indicator ht).lintegral_prod_right'.aemeasurable,
    ← lintegral_prod _ (measurable_const.indicator hs).aemeasurable,
    ← lintegral_prod _ (measurable_const.indicator ht).aemeasurable,
    lintegral_indicator hs, lintegral_indicator ht]
  simp [lintegral_const]
private lemma measurePreserving_receivedChannel_pair (N : ℕ) (P_k : ℝ) (h_k : ℂ) (σn Sn : ℝ≥0)
    (hσ : 0 < (σn : ℝ)) (hS : (Sn : ℝ) = (σn : ℝ) + ‖(Real.sqrt P_k : ℂ) * h_k‖ ^ 2) :
    MeasurePreserving
      (fun q : (Fin N → ℂ) × ((Fin N → ℂ) × (Fin N → ℂ)) ↦
        (q.1, receivedCodeword P_k h_k q.2.1 q.2.2))
      ((complexGaussianVecMeasure N 1).prod
        ((complexGaussianVecMeasure N 1).prod (complexGaussianVecMeasure N σn)))
      ((complexGaussianVecMeasure N 1).prod (complexGaussianVecMeasure N Sn)) := by
  have hm_rec : Measurable fun xz : (Fin N → ℂ) × (Fin N → ℂ) ↦
      receivedCodeword P_k h_k xz.1 xz.2 := by
    rw [measurable_pi_iff]; intro i; simp only [receivedCodeword_apply]; fun_prop
  have hSn_eq : Sn = ⟨(σn : ℝ) + ‖(Real.sqrt P_k : ℂ) * h_k‖ ^ 2, by positivity⟩ := NNReal.eq hS
  have hmp_rec : MeasurePreserving
      (fun xz : (Fin N → ℂ) × (Fin N → ℂ) ↦ receivedCodeword P_k h_k xz.1 xz.2)
      ((complexGaussianVecMeasure N 1).prod (complexGaussianVecMeasure N σn))
      (complexGaussianVecMeasure N Sn) := by
    rw [hSn_eq]; exact ⟨hm_rec, complexGaussianVecMeasure_map_receivedCodeword N P_k h_k hσ⟩
  exact (MeasurePreserving.id (complexGaussianVecMeasure N 1)).prod hmp_rec
private lemma measureReal_preimage_atypical_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : ℕ} (hN : 1 ≤ N) (P_k : ℝ) {σ_sq : ℝ} (h_k : ℂ) (ε : ℝ) (hσ : 0 < σ_sq) (hε : 0 < ε)
    {φ : Ω → (Fin N → ℂ) × (Fin N → ℂ)} (hφ : MeasurePreserving φ μ
      ((complexGaussianVecMeasure N 1).prod (complexGaussianVecMeasure N ⟨σ_sq, hσ.le⟩))) :
    μ.real {ω | ((φ ω).1, receivedCodeword P_k h_k (φ ω).1 (φ ω).2) ∉
      gaussianJointTypicalSet N P_k h_k σ_sq ε} ≤ 9 / ((N : ℝ) * (ε * Real.log 2) ^ 2) := by
  let B : Set ((Fin N → ℂ) × (Fin N → ℂ)) :=
    {xz | (xz.1, receivedCodeword P_k h_k xz.1 xz.2) ∉ gaussianJointTypicalSet N P_k h_k σ_sq ε}
  have hB : MeasurableSet B := ((receivedShearEquiv N P_k h_k).symm.measurable
    (measurableSet_gaussianJointTypicalSet N P_k h_k σ_sq ε)).compl
  rw [show {ω | ((φ ω).1, receivedCodeword P_k h_k (φ ω).1 (φ ω).2) ∉
      gaussianJointTypicalSet N P_k h_k σ_sq ε} = φ ⁻¹' B from rfl,
    measureReal_def, hφ.measure_preimage hB.nullMeasurableSet, ← measureReal_def]
  exact gaussianJointTypicalSet_compl_prob_le_vec hN h_k hσ hε
/-- Random Gaussian codebook ensemble error bound (Appendix A, Eq. `\eqref{ineqn:dep}`):
for any message `(m₁, m₂)` in a codebook of size `M₁ × M₂` and round blocklengths `N₁, N₂ ≥ 1`,
the expected decoding error probability under `gaussianCodebookMeasure M₁ M₂ N₁ N₂` and i.i.d.
`properComplexGaussianMeasure` AWGN is bounded by the Chebyshev atypicality term plus the three
union-bound packing terms. -/
theorem twoRoundEnsembleError_le {M₁ M₂ N₁ N₂ : ℕ} [NeZero M₁] [NeZero M₂]
    (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) {P₁ P₂ σ_sq ε : ℝ} (h₁ h₂ : ℂ)
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hσ : 0 < σ_sq) (hε : 0 < ε) (m₁ : Fin M₁) (m₂ : Fin M₂) :
    ((gaussianCodebookMeasure M₁ M₂ N₁ N₂).prod
      ((properComplexGaussianMeasure (0 : Fin N₁ → ℂ)
          ((σ_sq : ℂ) • (1 : Matrix (Fin N₁) (Fin N₁) ℂ))).prod
        (properComplexGaussianMeasure (0 : Fin N₂ → ℂ)
          ((σ_sq : ℂ) • (1 : Matrix (Fin N₂) (Fin N₂) ℂ))))).real
      {ωz | let enc2 := fun i j ↦ ωz.1.2 (i, j)
        typicalSetDecoder P₁ P₂ h₁ h₂ σ_sq ε ωz.1.1 enc2
          (receivedCodeword P₁ h₁ (ωz.1.1 m₁) ωz.2.1)
          (receivedCodeword P₂ h₂ (enc2 m₁ m₂) ωz.2.2) ≠ (m₁, m₂)} ≤
      9 / ((N₁ : ℝ) * (ε * Real.log 2) ^ 2) + 9 / ((N₂ : ℝ) * (ε * Real.log 2) ^ 2) +
        (M₁ : ℝ) * (M₂ : ℝ) *
          ((2 : ℝ) ^ (3 * (N₁ : ℝ) * ε - roundMutualInfo (N₁ : ℝ) (roundSNR P₁ σ_sq (‖h₁‖ ^ 2))) *
           (2 : ℝ) ^ (3 * (N₂ : ℝ) * ε - roundMutualInfo (N₂ : ℝ) (roundSNR P₂ σ_sq (‖h₂‖ ^ 2)))) +
        (M₁ : ℝ) *
          ((2 : ℝ) ^ (3 * (N₁ : ℝ) * ε - roundMutualInfo (N₁ : ℝ) (roundSNR P₁ σ_sq (‖h₁‖ ^ 2))) *
           (2 : ℝ) ^ (3 * (N₂ : ℝ) * ε - roundMutualInfo (N₂ : ℝ) (roundSNR P₂ σ_sq (‖h₂‖ ^ 2)))) +
        (M₂ : ℝ) * (2 : ℝ) ^
          (3 * (N₂ : ℝ) * ε - roundMutualInfo (N₂ : ℝ) (roundSNR P₂ σ_sq (‖h₂‖ ^ 2))) := by
  classical
  let σn : ℝ≥0 := ⟨σ_sq, hσ.le⟩
  rw [show (σ_sq : ℂ) = ((σn : ℝ) : ℂ) from rfl, properComplexGaussianMeasure_scalar_eq N₁ σn,
    properComplexGaussianMeasure_scalar_eq N₂ σn]
  let μ₁ := complexGaussianVecMeasure N₁ 1; let μ₂ := complexGaussianVecMeasure N₂ 1
  let ν₁ := complexGaussianVecMeasure N₁ σn; let ν₂ := complexGaussianVecMeasure N₂ σn
  let S₁n : ℝ≥0 := ⟨σ_sq + ‖(Real.sqrt P₁ : ℂ) * h₁‖ ^ 2, by positivity⟩
  let S₂n : ℝ≥0 := ⟨σ_sq + ‖(Real.sqrt P₂ : ℂ) * h₂‖ ^ 2, by positivity⟩
  let Ω := ((Fin M₁ → Fin N₁ → ℂ) × (Fin M₁ × Fin M₂ → Fin N₂ → ℂ)) ×
    ((Fin N₁ → ℂ) × (Fin N₂ → ℂ))
  let μ_all := (gaussianCodebookMeasure M₁ M₂ N₁ N₂).prod (ν₁.prod ν₂)
  let y₁ : Ω → Fin N₁ → ℂ := fun ωz ↦ receivedCodeword P₁ h₁ (ωz.1.1 m₁) ωz.2.1
  let y₂ : Ω → Fin N₂ → ℂ := fun ωz ↦ receivedCodeword P₂ h₂ (ωz.1.2 (m₁, m₂)) ωz.2.2
  let T₁ := gaussianJointTypicalSet N₁ P₁ h₁ σ_sq ε
  let T₂ := gaussianJointTypicalSet N₂ P₂ h₂ σ_sq ε
  let E₀₁ : Set Ω := {ωz | (ωz.1.1 m₁, y₁ ωz) ∉ T₁}
  let E₀₂ : Set Ω := {ωz | (ωz.1.2 (m₁, m₂), y₂ ωz) ∉ T₂}
  let E₁ : Set Ω := ⋃ p ∈ (Finset.univ.filter fun p : Fin M₁ × Fin M₂ ↦ p.1 ≠ m₁ ∧ p.2 ≠ m₂),
    {ωz : Ω | (ωz.1.1 p.1, y₁ ωz) ∈ T₁ ∧ (ωz.1.2 p, y₂ ωz) ∈ T₂}
  let E₂ : Set Ω := ⋃ j ∈ (Finset.univ.filter fun j : Fin M₁ ↦ j ≠ m₁),
    {ωz : Ω | (ωz.1.1 j, y₁ ωz) ∈ T₁ ∧ (ωz.1.2 (j, m₂), y₂ ωz) ∈ T₂}
  let E₃ : Set Ω := ⋃ k ∈ (Finset.univ.filter fun k : Fin M₂ ↦ k ≠ m₂),
    {ωz : Ω | (ωz.1.2 (m₁, k), y₂ ωz) ∈ T₂}
  have hsub : {ωz : Ω | let enc2 := fun i j ↦ ωz.1.2 (i, j)
        typicalSetDecoder P₁ P₂ h₁ h₂ σ_sq ε ωz.1.1 enc2 (y₁ ωz) (y₂ ωz) ≠ (m₁, m₂)} ⊆
      (((E₀₁ ∪ E₀₂) ∪ E₁) ∪ E₂) ∪ E₃ := by
    intro ωz hωz; by_contra hnot
    have ha1 : (ωz.1.1 m₁, y₁ ωz) ∈ T₁ := by
      by_contra h; exact hnot (Or.inl (Or.inl (Or.inl (Or.inl h))))
    have ha2 : (ωz.1.2 (m₁, m₂), y₂ ωz) ∈ T₂ := by
      by_contra h; exact hnot (Or.inl (Or.inl (Or.inl (Or.inr h))))
    apply hωz; refine typicalSetDecoder_eq_of_unique ⟨ha1, ha2⟩ fun p hp ⟨hp1, hp2⟩ ↦ ?_
    by_cases hp1_eq : p.1 = m₁
    · have hp2_ne : p.2 ≠ m₂ := fun h2 ↦ hp (Prod.ext hp1_eq h2)
      exact hnot (Or.inr (Set.mem_iUnion₂.mpr
        ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2_ne⟩, by rwa [← hp1_eq]⟩))
    · by_cases hp2_eq : p.2 = m₂
      · exact hnot (Or.inl (Or.inr (Set.mem_iUnion₂.mpr
          ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1_eq⟩, ⟨hp1, hp2_eq ▸ hp2⟩⟩)))
      · exact hnot (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr
          ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1_eq, hp2_eq⟩, ⟨hp1, hp2⟩⟩))))
  let C₁ := (2 : ℝ) ^ (3 * (N₁ : ℝ) * ε - roundMutualInfo (N₁ : ℝ) (roundSNR P₁ σ_sq (‖h₁‖ ^ 2)))
  let C₂ := (2 : ℝ) ^ (3 * (N₂ : ℝ) * ε - roundMutualInfo (N₂ : ℝ) (roundSNR P₂ σ_sq (‖h₂‖ ^ 2)))
  have hC₁_nn : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂_nn : 0 ≤ C₂ := by dsimp [C₂]; positivity
  have hT₁ : MeasurableSet T₁ := measurableSet_gaussianJointTypicalSet N₁ P₁ h₁ σ_sq ε
  have hT₂ : MeasurableSet T₂ := measurableSet_gaussianJointTypicalSet N₂ P₂ h₂ σ_sq ε
  have hfst_cb : MeasurePreserving Prod.fst (gaussianCodebookMeasure M₁ M₂ N₁ N₂)
      (Measure.pi fun _ : Fin M₁ ↦ μ₁) := by
    rw [gaussianCodebookMeasure_eq_vec]; exact measurePreserving_fst
  have hsnd_cb : MeasurePreserving Prod.snd (gaussianCodebookMeasure M₁ M₂ N₁ N₂)
      (Measure.pi fun _ : Fin M₁ × Fin M₂ ↦ μ₂) := by
    rw [gaussianCodebookMeasure_eq_vec]; exact measurePreserving_snd
  have hE₀₁ : μ_all.real E₀₁ ≤ 9 / ((N₁ : ℝ) * (ε * Real.log 2) ^ 2) :=
    (measureReal_preimage_atypical_le hN₁ P₁ h₁ ε hσ hε
      (((measurePreserving_eval (fun _ : Fin M₁ ↦ μ₁) m₁).comp hfst_cb).prod
        (measurePreserving_fst (μ := ν₁) (ν := ν₂))) : _)
  have hE₀₂ : μ_all.real E₀₂ ≤ 9 / ((N₂ : ℝ) * (ε * Real.log 2) ^ 2) :=
    (measureReal_preimage_atypical_le hN₂ P₂ h₂ ε hσ hε
      (((measurePreserving_eval (fun _ : Fin M₁ × Fin M₂ ↦ μ₂) (m₁, m₂)).comp hsnd_cb).prod
        (measurePreserving_snd (μ := ν₁) (ν := ν₂))) : _)
  have hsingle_pair : ∀ (j : Fin M₁) (p : Fin M₁ × Fin M₂), j ≠ m₁ → p ≠ (m₁, m₂) →
      μ_all.real {ωz : Ω | (ωz.1.1 j, y₁ ωz) ∈ T₁ ∧ (ωz.1.2 p, y₂ ωz) ∈ T₂} ≤ C₁ * C₂ := by
    intro j p hj hp
    let f₁ : (Fin M₁ → Fin N₁ → ℂ) → (Fin N₁ → ℂ) × (Fin N₁ → ℂ) := fun f ↦ (f j, f m₁)
    let f₂ : (Fin M₁ × Fin M₂ → Fin N₂ → ℂ) → (Fin N₂ → ℂ) × (Fin N₂ → ℂ) :=
      fun g ↦ (g p, g (m₁, m₂))
    have hf₁ : Measurable f₁ := (measurable_pi_apply j).prodMk (measurable_pi_apply m₁)
    have hf₂ : Measurable f₂ := (measurable_pi_apply p).prodMk (measurable_pi_apply (m₁, m₂))
    have hφ₁ : MeasurePreserving (Prod.map f₁ f₂) (gaussianCodebookMeasure M₁ M₂ N₁ N₂)
        ((μ₁.prod μ₁).prod (μ₂.prod μ₂)) := ⟨hf₁.prodMap hf₂, by
      rw [gaussianCodebookMeasure_eq_vec, ← Measure.map_prod_map _ _ hf₁ hf₂,
        map_prod_eval_indep hj, map_prod_eval_indep hp]⟩
    have hmp : MeasurePreserving (fun ωz : Ω ↦ ((ωz.1.1 j, y₁ ωz), (ωz.1.2 p, y₂ ωz))) μ_all
        ((μ₁.prod (complexGaussianVecMeasure N₁ S₁n)).prod
          (μ₂.prod (complexGaussianVecMeasure N₂ S₂n))) :=
      ((((measurePreserving_receivedChannel_pair N₁ P₁ h₁ σn S₁n hσ rfl).prod
          (measurePreserving_receivedChannel_pair N₂ P₂ h₂ σn S₂n hσ rfl)).comp
        ((measurePreserving_prodAssoc μ₁ μ₁ ν₁).prod (measurePreserving_prodAssoc μ₂ μ₂ ν₂))).comp
        ((measurePreserving_interleave (μ₁.prod μ₁) (μ₂.prod μ₂) ν₁ ν₂).comp
          (hφ₁.prod (MeasurePreserving.id (ν₁.prod ν₂)))) : _)
    rw [show {ωz : Ω | (ωz.1.1 j, y₁ ωz) ∈ T₁ ∧ (ωz.1.2 p, y₂ ωz) ∈ T₂} =
        (fun ωz : Ω ↦ ((ωz.1.1 j, y₁ ωz), (ωz.1.2 p, y₂ ωz))) ⁻¹' (T₁ ×ˢ T₂) from rfl,
      measureReal_def, hmp.measure_preimage (hT₁.prod hT₂).nullMeasurableSet,
      Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    exact mul_le_mul (gaussianJointTypicalSet_packing_le_vec N₁ h₁ ε hP₁ hσ)
      (gaussianJointTypicalSet_packing_le_vec N₂ h₂ ε hP₂ hσ) measureReal_nonneg hC₁_nn
  have hE₁ : μ_all.real E₁ ≤ (M₁ : ℝ) * (M₂ : ℝ) * (C₁ * C₂) := by
    have hc := Finset.card_filter_le (Finset.univ : Finset (Fin M₁ × Fin M₂))
      (fun p ↦ p.1 ≠ m₁ ∧ p.2 ≠ m₂)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hc
    refine (measureReal_biUnion_finset_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (C₁ * C₂) fun p hp ↦ ?_).trans ?_)
    · have hp1 := (Finset.mem_filter.mp hp).2.1
      exact hsingle_pair p.1 p hp1 fun heq ↦ hp1 (congrArg Prod.fst heq)
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (mul_nonneg hC₁_nn hC₂_nn)
  have hE₂ : μ_all.real E₂ ≤ (M₁ : ℝ) * (C₁ * C₂) := by
    have hc := Finset.card_filter_le (Finset.univ : Finset (Fin M₁)) (fun j ↦ j ≠ m₁)
    rw [Finset.card_univ, Fintype.card_fin] at hc
    refine (measureReal_biUnion_finset_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (C₁ * C₂) fun j hj ↦ ?_).trans ?_)
    · have hj_ne := (Finset.mem_filter.mp hj).2
      exact hsingle_pair j (j, m₂) hj_ne fun heq ↦ hj_ne (congrArg Prod.fst heq)
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (mul_nonneg hC₁_nn hC₂_nn)
  have hE₃ : μ_all.real E₃ ≤ (M₂ : ℝ) * C₂ := by
    have hc := Finset.card_filter_le (Finset.univ : Finset (Fin M₂)) (fun k ↦ k ≠ m₂)
    rw [Finset.card_univ, Fintype.card_fin] at hc
    refine (measureReal_biUnion_finset_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ C₂ fun k hk ↦ ?_).trans ?_)
    · have hk_ne := (Finset.mem_filter.mp hk).2
      have h_cb : MeasurePreserving
          (fun ω : (Fin M₁ → Fin N₁ → ℂ) × (Fin M₁ × Fin M₂ → Fin N₂ → ℂ) ↦
            (ω.2 (m₁, k), ω.2 (m₁, m₂)))
          (gaussianCodebookMeasure M₁ M₂ N₁ N₂) (μ₂.prod μ₂) := ⟨by fun_prop, by
        rw [show (fun ω : (Fin M₁ → Fin N₁ → ℂ) × (Fin M₁ × Fin M₂ → Fin N₂ → ℂ) ↦
            (ω.2 (m₁, k), ω.2 (m₁, m₂))) =
          (fun g : Fin M₁ × Fin M₂ → Fin N₂ → ℂ ↦ (g (m₁, k), g (m₁, m₂))) ∘ Prod.snd from rfl,
          ← Measure.map_map (by fun_prop) measurable_snd, hsnd_cb.map_eq]
        exact map_prod_eval_indep fun heq ↦ hk_ne (congrArg Prod.snd heq)⟩
      have h_chan : MeasurePreserving (fun ωz : Ω ↦ (ωz.1.2 (m₁, k), y₂ ωz)) μ_all
          (μ₂.prod (complexGaussianVecMeasure N₂ S₂n)) :=
        ((measurePreserving_receivedChannel_pair N₂ P₂ h₂ σn S₂n hσ rfl).comp
          ((measurePreserving_prodAssoc μ₂ μ₂ ν₂).comp
            (h_cb.prod (measurePreserving_snd (μ := ν₁) (ν := ν₂)))) : _)
      rw [show {ωz : Ω | (ωz.1.2 (m₁, k), y₂ ωz) ∈ T₂} =
          (fun ωz : Ω ↦ (ωz.1.2 (m₁, k), y₂ ωz)) ⁻¹' T₂ from rfl,
        measureReal_def, h_chan.measure_preimage hT₂.nullMeasurableSet, ← measureReal_def]
      exact gaussianJointTypicalSet_packing_le_vec N₂ h₂ ε hP₂ hσ
    · rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hC₂_nn
  have hmono : μ_all.real {ωz : Ω | let enc2 := fun i j ↦ ωz.1.2 (i, j)
      typicalSetDecoder P₁ P₂ h₁ h₂ σ_sq ε ωz.1.1 enc2 (y₁ ωz) (y₂ ωz) ≠ (m₁, m₂)} ≤
      ((((μ_all.real E₀₁ + μ_all.real E₀₂) + μ_all.real E₁) + μ_all.real E₂) + μ_all.real E₃) :=
    (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
      (add_le_add ((measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans
        (add_le_add (measureReal_union_le _ _) le_rfl)) le_rfl)) le_rfl))
  change μ_all.real {ωz : Ω | let enc2 := fun i j ↦ ωz.1.2 (i, j)
      typicalSetDecoder P₁ P₂ h₁ h₂ σ_sq ε ωz.1.1 enc2 (y₁ ωz) (y₂ ωz) ≠ (m₁, m₂)} ≤
    9 / ((N₁ : ℝ) * (ε * Real.log 2) ^ 2) + 9 / ((N₂ : ℝ) * (ε * Real.log 2) ^ 2) +
      (M₁ : ℝ) * (M₂ : ℝ) * (C₁ * C₂) + (M₁ : ℝ) * (C₁ * C₂) + (M₂ : ℝ) * C₂
  linarith [hmono, hE₀₁, hE₀₂, hE₁, hE₂, hE₃]
private lemma measurableSet_typicalSet_error {M₁ M₂ N₁ N₂ : ℕ} [NeZero M₁] [NeZero M₂]
    (P₁ P₂ : ℝ) (h₁ h₂ : ℂ) (σ_sq ε : ℝ) (m₁ : Fin M₁) (m₂ : Fin M₂) (hm0 : (m₁, m₂) ≠ (0, 0)) :
    MeasurableSet {ωz : ((Fin M₁ → Fin N₁ → ℂ) × (Fin M₁ × Fin M₂ → Fin N₂ → ℂ)) ×
          ((Fin N₁ → ℂ) × (Fin N₂ → ℂ)) |
        let enc2 := fun i j ↦ ωz.1.2 (i, j)
        typicalSetDecoder P₁ P₂ h₁ h₂ σ_sq ε ωz.1.1 enc2
          (receivedCodeword P₁ h₁ (ωz.1.1 m₁) ωz.2.1)
          (receivedCodeword P₂ h₂ (enc2 m₁ m₂) ωz.2.2) ≠ (m₁, m₂)} := by
  classical
  let Ω := ((Fin M₁ → Fin N₁ → ℂ) × (Fin M₁ × Fin M₂ → Fin N₂ → ℂ)) ×
    ((Fin N₁ → ℂ) × (Fin N₂ → ℂ))
  let y₁ : Ω → Fin N₁ → ℂ := fun ωz ↦ receivedCodeword P₁ h₁ (ωz.1.1 m₁) ωz.2.1
  let y₂ : Ω → Fin N₂ → ℂ := fun ωz ↦ receivedCodeword P₂ h₂ (ωz.1.2 (m₁, m₂)) ωz.2.2
  let T₁ := gaussianJointTypicalSet N₁ P₁ h₁ σ_sq ε
  let T₂ := gaussianJointTypicalSet N₂ P₂ h₂ σ_sq ε
  have hy₁ : Measurable y₁ := by
    rw [measurable_pi_iff]; intro i; simp only [y₁, receivedCodeword_apply]; fun_prop
  have hy₂ : Measurable y₂ := by
    rw [measurable_pi_iff]; intro i; simp only [y₂, receivedCodeword_apply]; fun_prop
  have hmem : ∀ p : Fin M₁ × Fin M₂, MeasurableSet
      {ωz : Ω | (ωz.1.1 p.1, y₁ ωz) ∈ T₁ ∧ (ωz.1.2 p, y₂ ωz) ∈ T₂} := fun p ↦
    ((measurableSet_gaussianJointTypicalSet N₁ P₁ h₁ σ_sq ε).preimage
      (((measurable_pi_apply p.1).comp (measurable_fst.comp measurable_fst)).prodMk hy₁)).inter
      ((measurableSet_gaussianJointTypicalSet N₂ P₂ h₂ σ_sq ε).preimage
        (((measurable_pi_apply p).comp (measurable_snd.comp measurable_fst)).prodMk hy₂))
  have h_eq : {ωz : Ω | let enc2 := fun i j ↦ ωz.1.2 (i, j)
        typicalSetDecoder P₁ P₂ h₁ h₂ σ_sq ε ωz.1.1 enc2 (y₁ ωz) (y₂ ωz) ≠ (m₁, m₂)} =
      ({ωz : Ω | (ωz.1.1 m₁, y₁ ωz) ∈ T₁ ∧ (ωz.1.2 (m₁, m₂), y₂ ωz) ∈ T₂} ∩
        (⋂ p ∈ Finset.univ.filter (fun p : Fin M₁ × Fin M₂ ↦ p ≠ (m₁, m₂)),
          {ωz : Ω | (ωz.1.1 p.1, y₁ ωz) ∈ T₁ ∧ (ωz.1.2 p, y₂ ωz) ∈ T₂}ᶜ))ᶜ := by
    ext ωz; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_iInter,
      Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
    exact not_congr (typicalSetDecoder_eq_iff_unique hm0)
  rw [h_eq]; exact ((hmem (m₁, m₂)).inter (MeasurableSet.biInter (Finset.countable_toSet _)
    fun p _ ↦ (hmem p).compl)).compl
private lemma mul_rpow_sub_le {M c b a I : ℝ} (hM : M ≤ c * (2 : ℝ) ^ b) :
    M * (2 : ℝ) ^ (a - I) ≤ c * ((2 : ℝ) ^ a * (2 : ℝ) ^ (b - I)) := by
  calc M * (2 : ℝ) ^ (a - I)
    _ ≤ (c * (2 : ℝ) ^ b) * (2 : ℝ) ^ (a - I) := mul_le_mul_of_nonneg_right hM (by positivity)
    _ = c * ((2 : ℝ) ^ b * (2 : ℝ) ^ (a - I)) := by ring
    _ = c * (2 : ℝ) ^ (a + (b - I)) := by rw [← Real.rpow_add zero_lt_two]; congr 2; ring
    _ = c * ((2 : ℝ) ^ a * (2 : ℝ) ^ (b - I)) := by rw [Real.rpow_add zero_lt_two]
private lemma expurgate_halving {k : ℕ} {f : Fin (2 * k) → ℝ} (hf_nn : ∀ i, 0 ≤ f i) {B : ℝ}
    (hB : 0 < B) (hsum : ∑ i : Fin (2 * k), f i < (2 * k : ℕ) * B) :
    ∃ e : Fin k ↪ Fin (2 * k), ∀ i : Fin k, f (e i) < 2 * B := by
  classical
  let good : Finset (Fin (2 * k)) := Finset.univ.filter fun i ↦ f i < 2 * B
  have hcard : k ≤ good.card := by
    by_contra hlt
    have hbad_card : k + 1 ≤ (Finset.univ \ good).card := by
      have htot := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin (2 * k))) good
      simp only [Finset.univ_inter, Finset.card_fin] at htot; omega
    have hbad_le : ((Finset.univ \ good).card : ℝ) * (2 * B) ≤ ∑ i : Fin (2 * k), f i :=
      (by simp : ((Finset.univ \ good).card : ℝ) * (2 * B) = ∑ _ ∈ Finset.univ \ good, (2 * B)) ▸
      (Finset.sum_le_sum fun i hi ↦ by
        have hni := (Finset.mem_sdiff.mp hi).2
        simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hni; exact hni
      ).trans (Finset.sum_le_univ_sum_of_nonneg hf_nn)
    have hk1 : (k : ℝ) + 1 ≤ ((Finset.univ \ good).card : ℝ) := by exact_mod_cast hbad_card
    have hmul := mul_le_mul_of_nonneg_right hk1 (by positivity : 0 ≤ 2 * B)
    push_cast at hsum; nlinarith
  obtain ⟨sub, hsub, hsub_card⟩ := Finset.exists_subset_card_eq hcard
  exact ⟨(sub.orderEmbOfFin hsub_card).toEmbedding, fun i ↦
    (Finset.mem_filter.mp (hsub (Finset.orderEmbOfFin_mem sub hsub_card i))).2⟩
private lemma expurgate_matrix_halving {M₁ M₂ : ℕ} (hM₂ : 0 < M₂)
    {f : Fin (2 * M₁) → Fin (2 * M₂) → ℝ} (hf_nn : ∀ i j, 0 ≤ f i j) {δ' : ℝ} (hδ' : 0 < δ')
    (hsum : ∑ p : Fin (2 * M₁) × Fin (2 * M₂), f p.1 p.2 <
      ((2 * M₁ : ℕ) : ℝ) * ((2 * M₂ : ℕ) : ℝ) * (δ' / 4)) :
    ∃ (e₁ : Fin M₁ ↪ Fin (2 * M₁)) (e₂ : Fin M₁ → Fin M₂ ↪ Fin (2 * M₂)),
      ∀ (m₁ : Fin M₁) (m₂ : Fin M₂), f (e₁ m₁) (e₂ m₁ m₂) < δ' := by
  let row_avg : Fin (2 * M₁) → ℝ := fun i ↦ (∑ j : Fin (2 * M₂), f i j) / (2 * M₂ : ℕ)
  have h2M₂_pos : (0 : ℝ) < (2 * M₂ : ℕ) := by exact_mod_cast Nat.mul_pos two_pos hM₂
  have htot_row : ∑ i : Fin (2 * M₁), row_avg i < (2 * M₁ : ℕ) * (δ' / 4) := by
    rw [show (∑ i : Fin (2 * M₁), row_avg i) =
        (∑ i : Fin (2 * M₁), ∑ j : Fin (2 * M₂), f i j) / (2 * M₂ : ℕ) from
      (Finset.sum_div _ _ _).symm, div_lt_iff₀ h2M₂_pos, ← Fintype.sum_prod_type']; linarith
  obtain ⟨e₁, he₁_good⟩ := expurgate_halving
    (fun i ↦ div_nonneg (Finset.sum_nonneg fun j _ ↦ hf_nn i j) (Nat.cast_nonneg _))
    (show 0 < δ' / 4 by positivity) htot_row
  have hex_col : ∀ i : Fin M₁, ∃ e₂ : Fin M₂ ↪ Fin (2 * M₂),
      ∀ j : Fin M₂, f (e₁ i) (e₂ j) < δ' := fun i ↦ by
    have hrow_sum : ∑ j : Fin (2 * M₂), f (e₁ i) j < (2 * M₂ : ℕ) * (δ' / 2) := by
      linarith [(div_lt_iff₀ h2M₂_pos).mp (he₁_good i)]
    obtain ⟨e₂, he₂⟩ := expurgate_halving (fun j ↦ hf_nn (e₁ i) j) (half_pos hδ') hrow_sum
    exact ⟨e₂, fun j ↦ (he₂ j).trans_eq (by ring)⟩
  choose e₂ he₂ using hex_col; exact ⟨e₁, e₂, he₂⟩
private lemma integrable_and_integral_typicalSetError_le
    {M₁' M₂' L N₁ N₂ : ℕ} [NeZero M₁'] [NeZero M₂'] {b₁ b₂ P₁' P₂' σ_sq ε : ℝ} (h₁ h₂ : ℂ)
    (hL_ge_1 : 1 ≤ L) (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) (hP₁' : 0 ≤ P₁') (hP₂' : 0 ≤ P₂')
    (hσ : 0 < σ_sq) (hε : 0 < ε) (hcheb : 18 / (ε * (ε * Real.log 2) ^ 2) ≤ (L : ℝ))
    (hpack_L : twoRoundPackingErrorBound ((L : ℝ) * b₁) ((L : ℝ) * b₂)
      ((L : ℝ) * roundMutualInfo (N₁ : ℝ) (roundSNR P₁' σ_sq (‖h₁‖ ^ 2)))
      ((L : ℝ) * roundMutualInfo (N₂ : ℝ) (roundSNR P₂' σ_sq (‖h₂‖ ^ 2)))
      ((L : ℝ) * (N₁ : ℝ)) ((L : ℝ) * (N₂ : ℝ)) ε ≤ 4 * ε)
    (hM₁'_le : (M₁' : ℝ) ≤ 3 * (2 : ℝ) ^ ((L : ℝ) * b₁))
    (hM₂'_le : (M₂' : ℝ) ≤ 3 * (2 : ℝ) ^ ((L : ℝ) * b₂))
    (i : Fin M₁') (j : Fin M₂') (hij : (i, j) ≠ (0, 0)) :
    let err := fun ω : (Fin M₁' → Fin (L * N₁) → ℂ) × (Fin M₁' × Fin M₂' → Fin (L * N₂) → ℂ) ↦
      twoRoundErrorProb (typicalSetHarqCode P₁' P₂' h₁ h₂ σ_sq ε ω.1 (fun a b ↦ ω.2 (a, b)))
        P₁' P₂' h₁ h₂ σ_sq i j
    Integrable err (gaussianCodebookMeasure M₁' M₂' (L * N₁) (L * N₂)) ∧
      ∫ ω, err ω ∂(gaussianCodebookMeasure M₁' M₂' (L * N₁) (L * N₂)) ≤ 9 * (4 * ε) := by
  intro err
  have hL_pos_real : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_ge_1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let σn : ℝ≥0 := ⟨σ_sq, hσ.le⟩
  let μ_cb := gaussianCodebookMeasure M₁' M₂' (L * N₁) (L * N₂)
  let μ_z := (complexGaussianVecMeasure (L * N₁) σn).prod (complexGaussianVecMeasure (L * N₂) σn)
  let Ω := ((Fin M₁' → Fin (L * N₁) → ℂ) × (Fin M₁' × Fin M₂' → Fin (L * N₂) → ℂ)) ×
    ((Fin (L * N₁) → ℂ) × (Fin (L * N₂) → ℂ))
  let S : Set Ω := {ωz | let enc2 := fun a b ↦ ωz.1.2 (a, b)
    typicalSetDecoder P₁' P₂' h₁ h₂ σ_sq ε ωz.1.1 enc2
      (receivedCodeword P₁' h₁ (ωz.1.1 i) ωz.2.1)
      (receivedCodeword P₂' h₂ (enc2 i j) ωz.2.2) ≠ (i, j)}
  have hS : MeasurableSet S := measurableSet_typicalSet_error P₁' P₂' h₁ h₂ σ_sq ε i j hij
  have hint_ind : Integrable (S.indicator (1 : Ω → ℝ)) (μ_cb.prod μ_z) :=
    (integrable_const (1 : ℝ)).indicator hS
  have herr_eq : err = fun ω ↦ ∫ z, (S.indicator (1 : Ω → ℝ)) (ω, z) ∂μ_z := by
    ext ω; have hsec : MeasurableSet (Prod.mk ω ⁻¹' S) :=
      hS.preimage (measurable_const.prodMk measurable_id)
    dsimp only [err]; rw [show σ_sq = (σn : ℝ) from rfl, twoRoundErrorProb_eq_vec]
    change μ_z.real (Prod.mk ω ⁻¹' S) = _; rw [← integral_indicator_one hsec]; rfl
  refine ⟨herr_eq ▸ hint_ind.integral_prod_left, ?_⟩
  rw [herr_eq, ← integral_prod (S.indicator (1 : Ω → ℝ)) hint_ind, integral_indicator_one hS]
  have hens := twoRoundEnsembleError_le (Nat.mul_pos hL_ge_1 hN₁) (Nat.mul_pos hL_ge_1 hN₂)
    h₁ h₂ hP₁' hP₂' hσ hε i j
  rw [show (σ_sq : ℂ) = ((σn : ℝ) : ℂ) from rfl,
    properComplexGaussianMeasure_scalar_eq (L * N₁) σn,
    properComplexGaussianMeasure_scalar_eq (L * N₂) σn] at hens
  have hcheb_bnd : 9 / ((L * N₁ : ℕ) * (ε * Real.log 2) ^ 2) +
      9 / ((L * N₂ : ℕ) * (ε * Real.log 2) ^ 2) ≤ ε := by
    have hden : 0 < (L : ℝ) * (ε * Real.log 2) ^ 2 := by positivity
    have hb_N : ∀ N : ℕ, 1 ≤ N → 9 / ((L * N : ℕ) * (ε * Real.log 2) ^ 2) ≤
        9 / ((L : ℝ) * (ε * Real.log 2) ^ 2) := fun N hN ↦
      div_le_div_of_nonneg_left (by norm_num) hden (mul_le_mul_of_nonneg_right
        (by push_cast; exact le_mul_of_one_le_right hL_pos_real.le (by exact_mod_cast hN))
        (sq_nonneg _))
    have h18 : 18 / ((L : ℝ) * (ε * Real.log 2) ^ 2) ≤ ε := by
      rw [div_le_iff₀ hden]
      have hmul := mul_le_mul_of_nonneg_right hcheb (by positivity : 0 ≤ ε * (ε * Real.log 2) ^ 2)
      have hcan : (18 / (ε * (ε * Real.log 2) ^ 2)) * (ε * (ε * Real.log 2) ^ 2) = 18 := by
        field_simp [hε.ne', hlog2.ne']
      linarith
    exact (add_le_add (hb_N N₁ hN₁) (hb_N N₂ hN₂)).trans ((by ring :
      9 / ((L : ℝ) * (ε * Real.log 2) ^ 2) + 9 / ((L : ℝ) * (ε * Real.log 2) ^ 2) =
        18 / ((L : ℝ) * (ε * Real.log 2) ^ 2)).trans_le h18)
  let I₁ := roundMutualInfo (N₁ : ℝ) (roundSNR P₁' σ_sq (‖h₁‖ ^ 2))
  let I₂ := roundMutualInfo (N₂ : ℝ) (roundSNR P₂' σ_sq (‖h₂‖ ^ 2))
  have hmi1 : roundMutualInfo ((L * N₁ : ℕ) : ℝ) (roundSNR P₁' σ_sq (‖h₁‖ ^ 2)) = (L : ℝ) * I₁ := by
    dsimp only [I₁]; rw [roundMutualInfo_def, roundMutualInfo_def, Nat.cast_mul]; ring
  have hmi2 : roundMutualInfo ((L * N₂ : ℕ) : ℝ) (roundSNR P₂' σ_sq (‖h₂‖ ^ 2)) = (L : ℝ) * I₂ := by
    dsimp only [I₂]; rw [roundMutualInfo_def, roundMutualInfo_def, Nat.cast_mul]; ring
  have hsum_rpow : (2 : ℝ) ^ (3 * ((L * N₁ : ℕ) : ℝ) * ε - (L : ℝ) * I₁) *
        (2 : ℝ) ^ (3 * ((L * N₂ : ℕ) : ℝ) * ε - (L : ℝ) * I₂) =
      (2 : ℝ) ^ (3 * ((L : ℝ) * (N₁ : ℝ) + (L : ℝ) * (N₂ : ℝ)) * ε -
        ((L : ℝ) * I₁ + (L : ℝ) * I₂)) := by
    simp only [← Real.rpow_add zero_lt_two, Nat.cast_mul]; congr 1; ring
  have hM12 : (M₁' : ℝ) * (M₂' : ℝ) ≤ 9 * (2 : ℝ) ^ ((L : ℝ) * b₁ + (L : ℝ) * b₂) :=
    (mul_le_mul hM₁'_le hM₂'_le (by positivity) (by positivity)).trans_eq
      (by rw [Real.rpow_add zero_lt_two]; ring)
  have ht1 : (M₁' : ℝ) * (M₂' : ℝ) * ((2 : ℝ) ^ (3 * ((L * N₁ : ℕ) : ℝ) * ε - (L : ℝ) * I₁) *
        (2 : ℝ) ^ (3 * ((L * N₂ : ℕ) : ℝ) * ε - (L : ℝ) * I₂)) ≤
      9 * ((2 : ℝ) ^ (3 * ((L : ℝ) * (N₁ : ℝ) + (L : ℝ) * (N₂ : ℝ)) * ε) *
        (2 : ℝ) ^ ((L : ℝ) * b₁ + (L : ℝ) * b₂ - ((L : ℝ) * I₁ + (L : ℝ) * I₂))) := by
    rw [hsum_rpow]; exact mul_rpow_sub_le hM12
  have ht2 : (M₁' : ℝ) * ((2 : ℝ) ^ (3 * ((L * N₁ : ℕ) : ℝ) * ε - (L : ℝ) * I₁) *
        (2 : ℝ) ^ (3 * ((L * N₂ : ℕ) : ℝ) * ε - (L : ℝ) * I₂)) ≤
      9 * ((2 : ℝ) ^ (3 * ((L : ℝ) * (N₁ : ℝ) + (L : ℝ) * (N₂ : ℝ)) * ε) *
        (2 : ℝ) ^ ((L : ℝ) * b₁ - ((L : ℝ) * I₁ + (L : ℝ) * I₂))) := by
    rw [hsum_rpow]; exact mul_rpow_sub_le
      (hM₁'_le.trans (by nlinarith [Real.rpow_pos_of_pos zero_lt_two ((L : ℝ) * b₁)]))
  have ht3 : (M₂' : ℝ) * (2 : ℝ) ^ (3 * ((L * N₂ : ℕ) : ℝ) * ε - (L : ℝ) * I₂) ≤
      9 * ((2 : ℝ) ^ (3 * ((L : ℝ) * (N₂ : ℝ)) * ε) *
        (2 : ℝ) ^ ((L : ℝ) * b₂ - (L : ℝ) * I₂)) := by
    rw [Nat.cast_mul]; exact mul_rpow_sub_le
      (hM₂'_le.trans (by nlinarith [Real.rpow_pos_of_pos zero_lt_two ((L : ℝ) * b₂)]))
  refine hens.trans ?_; rw [hmi1, hmi2]; rw [twoRoundPackingErrorBound_def] at hpack_L
  dsimp only [I₁, I₂] at ht1 ht2 ht3 hpack_L ⊢; linarith
private lemma scale_expurgated_typicalSetHarqCode
    {M₁ M₂ LN₁ LN₂ : ℕ} (hM₁_pos : 0 < M₁) (hM₂_pos : 0 < M₂)
    {P₁ P₂ t ε δ : ℝ} (σn : ℝ≥0) (ht_pos : 0 < t)
    (ht_eps : t * (1 + ε * Real.log 2) ≤ 1) (h₁ h₂ : ℂ)
    (ω : (Fin (2 * M₁ + 1) → Fin LN₁ → ℂ) × (Fin (2 * M₁ + 1) × Fin (2 * M₂ + 1) → Fin LN₂ → ℂ))
    (e₁ : Fin M₁ ↪ Fin (2 * M₁)) (e₂ : Fin M₁ → Fin M₂ ↪ Fin (2 * M₂))
    (he₂ : ∀ (m₁ : Fin M₁) (m₂ : Fin M₂),
      twoRoundErrorProb
        (typicalSetHarqCode (t * P₁) (t * P₂) h₁ h₂ (σn : ℝ) ε ω.1 (fun a b ↦ ω.2 (a, b)))
        (t * P₁) (t * P₂) h₁ h₂ (σn : ℝ) (e₁ m₁).succ (e₂ m₁ m₂).succ < min δ (1 / 2)) :
    ∃ c : TwoRoundHarqCode M₁ M₂ LN₁ LN₂, IsUnitPowerHarqCode c ∧
      ∀ (m₁ : Fin M₁) (m₂ : Fin M₂), twoRoundErrorProb c P₁ P₂ h₁ h₂ (σn : ℝ) m₁ m₂ < δ := by
  let enc1_exp : Fin M₁ → Fin LN₁ → ℂ := fun i ↦ ω.1 (e₁ i).succ
  let enc2_exp : Fin M₁ → Fin M₂ → Fin LN₂ → ℂ := fun i j ↦ ω.2 ((e₁ i).succ, (e₂ i j).succ)
  let raw_dec :=
    (typicalSetHarqCode (t * P₁) (t * P₂) h₁ h₂ (σn : ℝ) ε ω.1 fun a b ↦ ω.2 (a, b)).dec
  let dec_exp : (Fin LN₁ → ℂ) → (Fin LN₂ → ℂ) → Fin M₁ × Fin M₂ := fun y₁ y₂ ↦
    let raw := raw_dec y₁ y₂
    @dite _ (∃ p : Fin M₁ × Fin M₂, ((e₁ p.1).succ, (e₂ p.1 p.2).succ) = raw)
      (Classical.propDecidable _) (fun h ↦ Classical.choose h)
      (fun _ ↦ (⟨0, hM₁_pos⟩, ⟨0, hM₂_pos⟩))
  have htyp_pair : ∀ (m₁ : Fin M₁) (m₂ : Fin M₂),
      (∑ i : Fin LN₁, ‖enc1_exp m₁ i‖ ^ 2 ≤ (LN₁ : ℝ) * (1 + ε * Real.log 2)) ∧
      (∑ i : Fin LN₂, ‖enc2_exp m₁ m₂ i‖ ^ 2 ≤ (LN₂ : ℝ) * (1 + ε * Real.log 2)) := by
    intro m₁ m₂
    have hlt1 := (he₂ m₁ m₂).trans_le
      ((min_le_right δ (1 / 2)).trans (by norm_num : (1 : ℝ) / 2 ≤ 1))
    rw [twoRoundErrorProb_eq_vec] at hlt1
    obtain ⟨z, hz⟩ : ∃ z : (Fin LN₁ → ℂ) × (Fin LN₂ → ℂ),
        raw_dec (receivedCodeword (t * P₁) h₁ (enc1_exp m₁) z.1)
          (receivedCodeword (t * P₂) h₂ (enc2_exp m₁ m₂) z.2) =
          ((e₁ m₁).succ, (e₂ m₁ m₂).succ) := by
      by_contra hno; push Not at hno
      have huniv : {z : (Fin LN₁ → ℂ) × (Fin LN₂ → ℂ) |
          raw_dec (receivedCodeword (t * P₁) h₁ (enc1_exp m₁) z.1)
            (receivedCodeword (t * P₂) h₂ (enc2_exp m₁ m₂) z.2) ≠
            ((e₁ m₁).succ, (e₂ m₁ m₂).succ)} = Set.univ := Set.eq_univ_of_forall hno
      dsimp only [typicalSetHarqCode, raw_dec, enc1_exp, enc2_exp] at hlt1 huniv
      change ((complexGaussianVecMeasure LN₁ σn).prod
        (complexGaussianVecMeasure LN₂ σn)).real _ < 1 at hlt1
      rw [huniv, probReal_univ] at hlt1; linarith
    have hm0 : ((e₁ m₁).succ, (e₂ m₁ m₂).succ) ≠ (0, 0) :=
      fun h ↦ Fin.succ_ne_zero (e₁ m₁) (congrArg Prod.fst h)
    obtain ⟨⟨ht₁, _, _⟩, ⟨ht₂, _, _⟩⟩ := ((typicalSetDecoder_eq_iff_unique hm0).mp hz).1
    exact ⟨by linarith [(abs_le.mp ht₁).2], by linarith [(abs_le.mp ht₂).2]⟩
  let enc1_sc : Fin M₁ → Fin LN₁ → ℂ := fun m₁ i ↦ (Real.sqrt t : ℂ) * enc1_exp m₁ i
  let enc2_sc : Fin M₁ → Fin M₂ → Fin LN₂ → ℂ :=
    fun m₁ m₂ i ↦ (Real.sqrt t : ℂ) * enc2_exp m₁ m₂ i
  have hscale_norm : ∀ {N : ℕ} (x : Fin N → ℂ),
      ∑ i : Fin N, ‖x i‖ ^ 2 ≤ (N : ℝ) * (1 + ε * Real.log 2) →
      ∑ i : Fin N, ‖(Real.sqrt t : ℂ) * x i‖ ^ 2 ≤ (N : ℝ) := fun {N} x hx ↦ by
    have hpt : ∀ i : Fin N, ‖(Real.sqrt t : ℂ) * x i‖ ^ 2 = t * ‖x i‖ ^ 2 := fun i ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg t), mul_pow,
        Real.sq_sqrt ht_pos.le]
    simp_rw [hpt, ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hx ht_pos.le).trans ((by ring :
      t * ((N : ℝ) * (1 + ε * Real.log 2)) = (N : ℝ) * (t * (1 + ε * Real.log 2))).trans_le
      ((mul_le_mul_of_nonneg_left ht_eps (Nat.cast_nonneg N)).trans_eq (mul_one _)))
  have hscale_rec : ∀ {N : ℕ} (P_k : ℝ) (h_k : ℂ) (x z : Fin N → ℂ),
      receivedCodeword P_k h_k (fun i ↦ (Real.sqrt t : ℂ) * x i) z =
        receivedCodeword (t * P_k) h_k x z := fun P_k h_k x z ↦ by
    ext i; simp only [receivedCodeword_apply]
    rw [Real.sqrt_mul ht_pos.le P_k, Complex.ofReal_mul]; ring
  refine ⟨⟨enc1_sc, enc2_sc, dec_exp⟩, ⟨fun m₁ ↦ hscale_norm _ (htyp_pair m₁ ⟨0, hM₂_pos⟩).1,
    fun m₁ m₂ ↦ hscale_norm _ (htyp_pair m₁ m₂).2⟩, fun m₁ m₂ ↦ ?_⟩
  have hdec_imp : ∀ z : (Fin LN₁ → ℂ) × (Fin LN₂ → ℂ),
      raw_dec (receivedCodeword (t * P₁) h₁ (enc1_exp m₁) z.1)
          (receivedCodeword (t * P₂) h₂ (enc2_exp m₁ m₂) z.2) = ((e₁ m₁).succ, (e₂ m₁ m₂).succ) →
        dec_exp (receivedCodeword (t * P₁) h₁ (enc1_exp m₁) z.1)
          (receivedCodeword (t * P₂) h₂ (enc2_exp m₁ m₂) z.2) = (m₁, m₂) := fun z hz ↦ by
    have hex : ∃ p : Fin M₁ × Fin M₂, ((e₁ p.1).succ, (e₂ p.1 p.2).succ) =
        raw_dec (receivedCodeword (t * P₁) h₁ (enc1_exp m₁) z.1)
          (receivedCodeword (t * P₂) h₂ (enc2_exp m₁ m₂) z.2) := ⟨(m₁, m₂), hz.symm⟩
    dsimp only [dec_exp]; rw [dite_eq_left hex]
    have hspec := (Classical.choose_spec hex).trans hz
    have h1 : (Classical.choose hex).1 = m₁ :=
      e₁.injective (Fin.succ_inj.mp (congrArg Prod.fst hspec))
    have hsnd := Fin.succ_inj.mp (congrArg Prod.snd hspec)
    rw [h1] at hsnd; exact Prod.ext h1 ((e₂ m₁).injective hsnd)
  have hsub_exp : {z : (Fin LN₁ → ℂ) × (Fin LN₂ → ℂ) |
        dec_exp (receivedCodeword P₁ h₁ (enc1_sc m₁) z.1)
          (receivedCodeword P₂ h₂ (enc2_sc m₁ m₂) z.2) ≠ (m₁, m₂)} ⊆
      {z | raw_dec (receivedCodeword (t * P₁) h₁ (ω.1 (e₁ m₁).succ) z.1)
        (receivedCodeword (t * P₂) h₂ (ω.2 ((e₁ m₁).succ, (e₂ m₁ m₂).succ)) z.2) ≠
        ((e₁ m₁).succ, (e₂ m₁ m₂).succ)} := fun z hz heq ↦
    hz (by simpa only [enc1_sc, enc2_sc, hscale_rec] using hdec_imp z heq)
  exact (((twoRoundErrorProb_def ..).trans_le
    (measureReal_mono hsub_exp (measure_ne_top _ _))).trans_lt
      ((twoRoundErrorProb_def ..).symm.trans_lt (he₂ m₁ m₂))).trans_le (min_le_left δ (1 / 2))
private lemma exists_prod_sum_lt_of_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    {g : Fin k₁ → Fin k₂ → α → ℝ} (hg_int : ∀ i j, Integrable (g i j) μ)
    {B C : ℝ} (hBC : B < C) (hg_le : ∀ i j, ∫ ω, g i j ω ∂μ ≤ B) :
    ∃ ω, ∑ p : Fin k₁ × Fin k₂, g p.1 p.2 ω < (k₁ : ℝ) * (k₂ : ℝ) * C := by
  have hint : Integrable (fun ω ↦ ∑ p : Fin k₁ × Fin k₂, g p.1 p.2 ω) μ :=
    integrable_finsetSum Finset.univ fun p _ ↦ hg_int p.1 p.2
  have hle : ∫ ω, (∑ p : Fin k₁ × Fin k₂, g p.1 p.2 ω) ∂μ ≤ (k₁ : ℝ) * (k₂ : ℝ) * B := by
    rw [integral_finsetSum Finset.univ fun p _ ↦ hg_int p.1 p.2]
    refine (Finset.sum_le_card_nsmul _ _ B fun p _ ↦ hg_le p.1 p.2).trans_eq ?_
    simp [Fintype.card_prod, Fintype.card_fin, mul_assoc]
  have hpos : (0 : ℝ) < (k₁ : ℝ) * (k₂ : ℝ) := mul_pos (Nat.cast_pos.mpr hk₁) (Nat.cast_pos.mpr hk₂)
  have hlt := hle.trans_lt (mul_lt_mul_of_pos_left hBC hpos)
  by_contra! hge
  have hmono := integral_mono (integrable_const ((k₁ : ℝ) * (k₂ : ℝ) * C)) hint hge
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at hmono; linarith
private lemma exists_expurgated_unitPower_code
    {M₁ M₂ L N₁ N₂ : ℕ} (hM₁_pos : 0 < M₁) (hM₂_pos : 0 < M₂)
    {b₁ b₂ P₁ P₂ t σ_sq ε δ : ℝ} (h₁ h₂ : ℂ)
    (hL_ge_1 : 1 ≤ L) (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) (ht_pos : 0 < t)
    (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hσ : 0 < σ_sq) (hε : 0 < ε) (hδ : 0 < δ)
    (h4ε : 4 * ε < min δ (1 / 2) / 36) (ht_eps : t * (1 + ε * Real.log 2) ≤ 1)
    (hcheb : 18 / (ε * (ε * Real.log 2) ^ 2) ≤ (L : ℝ))
    (hpack_L : twoRoundPackingErrorBound ((L : ℝ) * b₁) ((L : ℝ) * b₂)
      ((L : ℝ) * roundMutualInfo (N₁ : ℝ) (roundSNR (t * P₁) σ_sq (‖h₁‖ ^ 2)))
      ((L : ℝ) * roundMutualInfo (N₂ : ℝ) (roundSNR (t * P₂) σ_sq (‖h₂‖ ^ 2)))
      ((L : ℝ) * (N₁ : ℝ)) ((L : ℝ) * (N₂ : ℝ)) ε ≤ 4 * ε)
    (hM₁'_le : ((2 * M₁ + 1 : ℕ) : ℝ) ≤ 3 * (2 : ℝ) ^ ((L : ℝ) * b₁))
    (hM₂'_le : ((2 * M₂ + 1 : ℕ) : ℝ) ≤ 3 * (2 : ℝ) ^ ((L : ℝ) * b₂)) :
    ∃ c : TwoRoundHarqCode M₁ M₂ (L * N₁) (L * N₂), IsUnitPowerHarqCode c ∧
      ∀ (m₁ : Fin M₁) (m₂ : Fin M₂), twoRoundErrorProb c P₁ P₂ h₁ h₂ σ_sq m₁ m₂ < δ := by
  have herr := fun (i : Fin (2 * M₁)) (j : Fin (2 * M₂)) ↦
    integrable_and_integral_typicalSetError_le h₁ h₂ hL_ge_1 hN₁ hN₂ (mul_pos ht_pos hP₁).le
      (mul_pos ht_pos hP₂).le hσ hε hcheb hpack_L hM₁'_le hM₂'_le i.succ j.succ
      (fun h ↦ Fin.succ_ne_zero i (congrArg Prod.fst h))
  have hBC : 9 * (4 * ε) < min δ (1 / 2) / 4 := by linarith
  obtain ⟨ω, hω⟩ := exists_prod_sum_lt_of_integral_le (Nat.mul_pos two_pos hM₁_pos)
    (Nat.mul_pos two_pos hM₂_pos) (fun i j ↦ (herr i j).1) hBC (fun i j ↦ (herr i j).2)
  obtain ⟨e₁, e₂, he₂⟩ := expurgate_matrix_halving hM₂_pos
    (fun i j ↦ twoRoundErrorProb_nonneg
      (typicalSetHarqCode (t * P₁) (t * P₂) h₁ h₂ σ_sq ε ω.1 (fun a b ↦ ω.2 (a, b)))
      (t * P₁) (t * P₂) h₁ h₂ σ_sq i.succ j.succ)
    (lt_min hδ (by norm_num)) hω
  exact scale_expurgated_typicalSetHarqCode hM₁_pos hM₂_pos ⟨σ_sq, hσ.le⟩ ht_pos ht_eps
    h₁ h₂ ω e₁ e₂ he₂

/-- **Appendix A, Lemma 1 (`\label{the:num_bits}`, Eqs. `\eqref{eqn:inf_theory}` and
`\eqref{ineqn:dep}`)**: Under strict interior rate inequalities `b₁ + b₂ < I₁ + I₂`, `b₂ < I₂`,
and `b₁ < I₁ + I₂` (with `0 ≤ b₁`, `0 ≤ b₂`, `1 ≤ N₁`, `1 ≤ N₂`, `0 < P₁`, `0 < P₂`, and
`0 < σ_sq`), for every tolerance `0 < δ`, there exists a threshold blocklength scale `L₀ ≥ 1`
such that for all `L ≥ L₀`, setting `M₁ = max 1 ⌊2 ^ (L * b₁)⌋₊` and
`M₂ = max 1 ⌊2 ^ (L * b₂)⌋₊`, there exists a deterministic unit-power two-round VL-XP-HARQ code
`c : TwoRoundHarqCode M₁ M₂ (L * N₁) (L * N₂)` (`IsUnitPowerHarqCode c`) whose per-message
decoding error probability `twoRoundErrorProb c P₁ P₂ h₁ h₂ σ_sq m₁ m₂` is strictly less than
`δ` for every message pair `(m₁, m₂) : Fin M₁ × Fin M₂`. -/
theorem exists_twoRoundHarqCode_maxErrorProb_lt
    {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂)
    {P₁ P₂ σ_sq : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hσ : 0 < σ_sq) (h₁ h₂ : ℂ) {δ : ℝ} (hδ : 0 < δ)
    (h₁₂ : b₁ + b₂ < roundMutualInfo (N₁ : ℝ) (roundSNR P₁ σ_sq (‖h₁‖ ^ 2)) +
      roundMutualInfo (N₂ : ℝ) (roundSNR P₂ σ_sq (‖h₂‖ ^ 2)))
    (h₂_lt : b₂ < roundMutualInfo (N₂ : ℝ) (roundSNR P₂ σ_sq (‖h₂‖ ^ 2)))
    (h₁_lt : b₁ < roundMutualInfo (N₁ : ℝ) (roundSNR P₁ σ_sq (‖h₁‖ ^ 2)) +
      roundMutualInfo (N₂ : ℝ) (roundSNR P₂ σ_sq (‖h₂‖ ^ 2))) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
      let M₁ := max 1 (Nat.floor ((2 : ℝ) ^ ((L : ℝ) * b₁)))
      let M₂ := max 1 (Nat.floor ((2 : ℝ) ^ ((L : ℝ) * b₂)))
      ∃ c : TwoRoundHarqCode M₁ M₂ (L * N₁) (L * N₂), IsUnitPowerHarqCode c ∧
        ∀ (m₁ : Fin M₁) (m₂ : Fin M₂), twoRoundErrorProb c P₁ P₂ h₁ h₂ σ_sq m₁ m₂ < δ := by
  obtain ⟨t, ht_pos, ht_lt, h₁₂', h₂_lt', h₁_lt'⟩ :=
    exists_power_scale_lt_one_twoRoundRate (by exact_mod_cast hN₁) (by exact_mod_cast hN₂)
      hP₁ hP₂ hσ h₁ h₂ h₁₂ h₂_lt h₁_lt
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1t_pos : 0 < 1 / t - 1 := sub_pos.mpr ((lt_div_iff₀ ht_pos).mpr (by linarith))
  obtain ⟨ε, hε, h4ε_min, L₀_real, _, hpack⟩ :=
    exists_blocklength_scale_twoRoundPackingErrorBound_lt h₁₂' h₂_lt' h₁_lt'
      (Nat.cast_nonneg N₁) (Nat.cast_nonneg N₂)
      (lt_min (show (0 : ℝ) < min δ (1 / 2) / 36 by positivity)
        (show (0 : ℝ) < 4 * ((1 / t - 1) / Real.log 2) by positivity))
  have h4ε : 4 * ε < min δ (1 / 2) / 36 := h4ε_min.trans_le (min_le_left _ _)
  have ht_eps : t * (1 + ε * Real.log 2) ≤ 1 := by
    have h1 : ε < (1 / t - 1) / Real.log 2 := by linarith [h4ε_min.trans_le (min_le_right _ _)]
    have h2 := mul_le_mul_of_nonneg_left
      (show 1 + ε * Real.log 2 ≤ 1 / t by linarith [((lt_div_iff₀ hlog2).mp h1).le]) ht_pos.le
    rwa [mul_one_div_cancel ht_pos.ne'] at h2
  let L_cheb : ℝ := 18 / (ε * (ε * Real.log 2) ^ 2)
  let L₀ : ℕ := max 1 (Nat.ceil (max L₀_real L_cheb))
  refine ⟨L₀, le_max_left _ _, fun L hL ↦ ?_⟩; intro M₁ M₂
  have hL_ge_1 : 1 ≤ L := (le_max_left 1 _).trans hL
  have hL_pos_real : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_ge_1
  have hM'_bnd : ∀ b : ℝ, 0 ≤ b →
      ((2 * max 1 (Nat.floor ((2 : ℝ) ^ ((L : ℝ) * b))) + 1 : ℕ) : ℝ) ≤
        3 * (2 : ℝ) ^ ((L : ℝ) * b) := fun b hb ↦ by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((L : ℝ) * b) :=
      Real.one_le_rpow (by norm_num) (mul_nonneg hL_pos_real.le hb)
    have hfl : ((max 1 (Nat.floor ((2 : ℝ) ^ ((L : ℝ) * b))) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ((L : ℝ) * b) := by push_cast; exact max_le h1 (Nat.floor_le (by positivity))
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; linarith
  have hcheb : L_cheb ≤ (L : ℝ) :=
    (le_max_right _ _).trans ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans hL))
  have hL_real : L₀_real ≤ (L : ℝ) :=
    (le_max_left _ _).trans ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans hL))
  exact exists_expurgated_unitPower_code (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
    (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) h₁ h₂ hL_ge_1 hN₁ hN₂ ht_pos hP₁ hP₂ hσ
    hε hδ h4ε ht_eps hcheb (hpack (L : ℝ) hL_real) (hM'_bnd b₁ hb₁) (hM'_bnd b₂ hb₂)

end Papers.arxiv_2310_10964
