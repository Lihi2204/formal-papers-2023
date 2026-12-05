module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi C. Huang, "On plurisubharmonic Gaussian
   correlation of Barthe and Cordero-Erausquin", arXiv:2304.12970,
   https://arxiv.org/abs/2304.12970v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
public import TauCeti.Analysis.Complex.Wirtinger.LeviForm
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Complex Gaussian Measure, Wirtinger Calculus, and Complex Hessian Criterion

This module formalizes the standard complex Gaussian probability measure on `Fin n → ℂ`,
polynomial-growth regularity classes (`HasPolyGrowth`, `HasCkPolyGrowth`), circular symmetry
(`IsCircularSymmetric`), coordinate Wirtinger calculus, the Hermitian complex Hessian
$D^2_{\mathbb{C}} h$, and the $C^2$ plurisubharmonicity criterion and trace-positivity input
used in `IntegrationByParts.lean` and `CorrelationInequality.lean`.

## Main declarations

- `Papers.arxiv_2304_12970.stdComplexGaussian`: standard complex Gaussian probability measure
  $d\gamma(w) = \pi^{-n} e^{-|w|^2}\,d\ell(w)$ on `Fin n → ℂ`.
- `Papers.arxiv_2304_12970.HasPolyGrowth`, `Papers.arxiv_2304_12970.HasCkPolyGrowth`,
  `Papers.arxiv_2304_12970.HasC1PolyGrowth`–`HasC4PolyGrowth`,
  `Papers.arxiv_2304_12970.HasSmoothPolyGrowth`: polynomial-growth regularity hierarchy and
  Fernique `MemLp` / Bochner integrability under `stdComplexGaussian`.
- `Papers.arxiv_2304_12970.IsCircularSymmetric`: phase invariance under $w \mapsto e^{i\theta} w$.
- `Papers.arxiv_2304_12970.wirtingerCoord`, `Papers.arxiv_2304_12970.conjWirtingerCoord`,
  `Papers.arxiv_2304_12970.wirtingerGrad`, `Papers.arxiv_2304_12970.conjWirtingerGrad`,
  `Papers.arxiv_2304_12970.mixedWirtinger`, `Papers.arxiv_2304_12970.complexHessian`:
  coordinate Wirtinger derivatives, gradients, mixed derivatives, and Hermitian complex Hessian.
- `Papers.arxiv_2304_12970.isPlurisubharmonicOn_iff_forall_posSemidef_complexHessian`,
  `Papers.arxiv_2304_12970.isPlurisubharmonicOn_iff_sum_mixedWirtinger_nonneg`,
  `Papers.arxiv_2304_12970.sum_mul_eq_trace_mul`,
  `Papers.arxiv_2304_12970.trace_mul_nonneg_of_posSemidef`: Levi criterion and trace positivity.

## Source correspondence

In `Hua-ComplexGaussCorr.ltx` (`arXiv:2304.12970v1`):
- Section 1, lines 340–349 ($C^2$ plurisubharmonicity criterion, Wirtinger derivatives, circular
  symmetry, and standard complex Gaussian measure $d\gamma$).
- Section 3, line 415 (Hermitian complex Hessian matrix $D^2_{\mathbb{C}} h$).

## Formalization Notes

None.
-/

@[expose] public section

open Complex ComplexConjugate MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ComplexOrder ContDiff ENNReal InnerProductSpace Matrix MatrixOrder NNReal

namespace Papers.arxiv_2304_12970

/-! ### 1. Standard Complex Gaussian Measure and Polynomial-Growth Integrability -/

/-- The standard complex Gaussian probability measure $d\gamma(w) = \pi^{-n} e^{-|w|^2} d\ell(w)$
on `Fin n → ℂ`, defined as `TauCeti.Probability.properComplexGaussianMeasure 0 1`. -/
noncomputable def stdComplexGaussian (n : ℕ) : Measure (Fin n → ℂ) :=
  properComplexGaussianMeasure 0 (1 : Matrix (Fin n) (Fin n) ℂ)

theorem stdComplexGaussian_def (n : ℕ) :
    stdComplexGaussian n = properComplexGaussianMeasure 0 (1 : Matrix (Fin n) (Fin n) ℂ) := rfl

/-- `stdComplexGaussian n` is a probability measure on `Fin n → ℂ`. -/
instance instIsProbabilityMeasureStdComplexGaussian (n : ℕ) :
    IsProbabilityMeasure (stdComplexGaussian n) := by
  rw [stdComplexGaussian_def]; infer_instance

/-- `stdComplexGaussian n` is a real Gaussian measure on `Fin n → ℂ`. -/
instance instIsGaussianStdComplexGaussian (n : ℕ) :
    IsGaussian (stdComplexGaussian n) := by
  rw [stdComplexGaussian_def]; infer_instance

/-- Density representation $d\gamma(w) = \pi^{-n} e^{-\sum_j |w_j|^2}\,d\ell(w)$ of
`stdComplexGaussian n` with respect to product Lebesgue volume on `Fin n → ℂ`. -/
theorem stdComplexGaussian_eq_withDensity (n : ℕ) :
    stdComplexGaussian n =
      volume.withDensity (fun w : Fin n → ℂ ↦
        ENNReal.ofReal ((Real.pi : ℝ) ^ (-(n : ℤ)) * Real.exp (-∑ j : Fin n, ‖w j‖ ^ 2))) := by
  rw [stdComplexGaussian_def, properComplexGaussianMeasure_eq_withDensity 0 Matrix.PosDef.one]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  rw [properComplexGaussianPDF_eq_ofReal]; dsimp only
  rw [properComplexGaussianPDFReal_of_posDef 0 w Matrix.PosDef.one]
  congr 1
  simp only [sub_zero, inv_one, Matrix.one_mulVec, Fintype.card_fin, Matrix.det_one,
    Complex.one_re, mul_one, zpow_neg, zpow_natCast, div_eq_inv_mul]
  congr 2; rw [neg_inj]
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h := congrArg Complex.re (Complex.conj_mul' (w j))
  rw [← Complex.ofReal_pow, Complex.ofReal_re] at h; exact h

/-- Phase-rotation invariance of `stdComplexGaussian n` for $\|u\| = 1$. -/
theorem stdComplexGaussian_map_unit_smul (n : ℕ) {u : ℂ} (hu : ‖u‖ = 1) :
    (stdComplexGaussian n).map (fun w ↦ u • w) = stdComplexGaussian n :=
  properComplexGaussianMeasure_centered_rotation (1 : Matrix (Fin n) (Fin n) ℂ) hu

/-- Phase-rotation invariance of `stdComplexGaussian n` for $u = e^{i\theta}$. -/
@[simp]
theorem stdComplexGaussian_map_circle_smul (n : ℕ) (θ : ℝ) :
    (stdComplexGaussian n).map (fun w ↦ Complex.exp (θ * Complex.I) • w) =
      stdComplexGaussian n :=
  stdComplexGaussian_map_unit_smul n (Complex.norm_exp_ofReal_mul_I θ)

/-- Real split-coordinate law of `stdComplexGaussian n`: under `complexToRealEuclidean (Fin n)`,
it is the centered multivariate Gaussian on $\mathbb{R}^{2n}$ with covariance $\frac{1}{2} I$. -/
theorem map_complexToRealEuclidean_stdComplexGaussian (n : ℕ) :
    (stdComplexGaussian n).map (complexToRealEuclidean (Fin n)) =
      multivariateGaussian 0 ((2⁻¹ : ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) := by
  rw [stdComplexGaussian_def, map_complexToRealEuclidean_properComplexGaussianMeasure]
  simp only [map_zero]; congr 1; ext i j
  cases i <;> cases j <;> simp only [complexGaussianRealCovariance_inl_inl,
    complexGaussianRealCovariance_inl_inr, complexGaussianRealCovariance_inr_inl,
    complexGaussianRealCovariance_inr_inr, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] <;>
    split_ifs <;> simp_all [div_eq_inv_mul]

/-- Product-of-1D-real-Gaussians representation of `stdComplexGaussian n` in split real and
imaginary coordinates `Fin n ⊕ Fin n → ℝ`, each coordinate having law
`gaussianReal 0 (2⁻¹ : ℝ≥0)`. -/
theorem map_complexToRealPi_stdComplexGaussian (n : ℕ) :
    (stdComplexGaussian n).map (complexToRealPi (Fin n)) =
      Measure.pi (fun _ : Fin n ⊕ Fin n ↦ gaussianReal 0 (2⁻¹ : ℝ≥0)) := by
  let ι := Fin n ⊕ Fin n
  have hpi1 : multivariateGaussian (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) =
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map (WithLp.toLp 2) := by
    simpa using multivariateGaussian_one_eq_map_pi (0 : EuclideanSpace ℝ ι)
  have hscale := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ ι)
    Matrix.PosSemidef.one 0 (Real.sqrt (2⁻¹ : ℝ))
  have hsq : Real.sqrt (2⁻¹ : ℝ) ^ 2 = (2⁻¹ : ℝ) := Real.sq_sqrt (by positivity)
  rw [smul_zero, add_zero, hsq] at hscale
  have h1d : (gaussianReal 0 1).map (fun t : ℝ ↦ Real.sqrt (2⁻¹ : ℝ) * t) =
      gaussianReal 0 (2⁻¹ : ℝ≥0) := by
    have h := gaussianReal_map_const_add_const_mul 0 1 0 (Real.sqrt (2⁻¹ : ℝ))
    simp only [mul_zero, add_zero, zero_add, mul_one] at h
    exact h.trans (congrArg (gaussianReal 0) (NNReal.coe_injective hsq))
  have hprod : (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map
      (fun x : ι → ℝ ↦ fun i ↦ Real.sqrt (2⁻¹ : ℝ) * x i) =
      Measure.pi (fun _ : ι ↦ gaussianReal 0 (2⁻¹ : ℝ≥0)) := by
    rw [Measure.pi_map_pi (fun _ ↦ by fun_prop)]
    exact congrArg Measure.pi (funext fun _ ↦ h1d)
  have hmv : (multivariateGaussian 0 ((2⁻¹ : ℝ) • (1 : Matrix ι ι ℝ))).map
      (EuclideanSpace.equiv ι ℝ) =
      Measure.pi (fun _ : ι ↦ gaussianReal 0 (2⁻¹ : ℝ≥0)) := by
    rw [← hscale, hpi1, Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop), ← hprod]
    exact congrArg (Measure.map · _) (funext fun x ↦ by ext i; simp)
  have hcomp : (complexToRealPi (Fin n) : (Fin n → ℂ) → (ι → ℝ)) =
      (EuclideanSpace.equiv ι ℝ) ∘ (complexToRealEuclidean (Fin n)) := by
    funext z; ext i; simp [complexToRealPi_apply, complexToRealEuclidean_apply]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    map_complexToRealEuclidean_stdComplexGaussian, hmv]

section PolyGrowthBasic

variable {n : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Polynomial growth on `Fin n → ℂ`: $\|f(z)\| \le C (1 + \sum_j \|z_j\|)^m$ for all $z$. -/
def HasPolyGrowth (f : (Fin n → ℂ) → E) : Prop :=
  ∃ C : ℝ, ∃ m : ℕ, 0 ≤ C ∧ ∀ z : Fin n → ℂ, ‖f z‖ ≤ C * (1 + ∑ j : Fin n, ‖z j‖) ^ m

theorem hasPolyGrowth_def (f : (Fin n → ℂ) → E) :
    HasPolyGrowth f =
      (∃ C : ℝ, ∃ m : ℕ, 0 ≤ C ∧ ∀ z : Fin n → ℂ, ‖f z‖ ≤ C * (1 + ∑ j : Fin n, ‖z j‖) ^ m) :=
  rfl

@[grind =]
theorem hasPolyGrowth_iff (f : (Fin n → ℂ) → E) :
    HasPolyGrowth f ↔
      ∃ C : ℝ, ∃ m : ℕ, 0 ≤ C ∧ ∀ z : Fin n → ℂ, ‖f z‖ ≤ C * (1 + ∑ j : Fin n, ‖z j‖) ^ m :=
  Iff.rfl

private lemma one_le_one_add_sum_norm (z : Fin n → ℂ) :
    1 ≤ 1 + ∑ j : Fin n, ‖z j‖ :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

theorem hasPolyGrowth_const (c : E) : HasPolyGrowth (fun _ : Fin n → ℂ ↦ c) :=
  ⟨‖c‖, 0, norm_nonneg c, fun _ ↦ by simp⟩

@[simp]
theorem hasPolyGrowth_zero : HasPolyGrowth (0 : (Fin n → ℂ) → E) :=
  hasPolyGrowth_const 0

theorem hasPolyGrowth_coord (j : Fin n) : HasPolyGrowth (fun z : Fin n → ℂ ↦ z j) := by
  refine ⟨1, 1, zero_le_one, fun z ↦ ?_⟩
  rw [one_mul, pow_one]
  exact (Finset.single_le_sum (fun i _ ↦ norm_nonneg (z i)) (Finset.mem_univ j)).trans
    (le_add_of_nonneg_left zero_le_one)

theorem hasPolyGrowth_conj_coord (j : Fin n) :
    HasPolyGrowth (fun z : Fin n → ℂ ↦ star (z j)) := by
  refine ⟨1, 1, zero_le_one, fun z ↦ ?_⟩
  rw [norm_star, one_mul, pow_one]
  exact (Finset.single_le_sum (fun i _ ↦ norm_nonneg (z i)) (Finset.mem_univ j)).trans
    (le_add_of_nonneg_left zero_le_one)

theorem HasPolyGrowth.mono {f : (Fin n → ℂ) → E} {g : (Fin n → ℂ) → F}
    (hf : HasPolyGrowth f) (h : ∀ z, ‖g z‖ ≤ ‖f z‖) : HasPolyGrowth g := by
  obtain ⟨C, m, hC, hfb⟩ := hf; exact ⟨C, m, hC, fun z ↦ (h z).trans (hfb z)⟩

theorem HasPolyGrowth.neg {f : (Fin n → ℂ) → E} (hf : HasPolyGrowth f) :
    HasPolyGrowth (fun z ↦ -f z) :=
  hf.mono fun z ↦ by simp

theorem HasPolyGrowth.add {f g : (Fin n → ℂ) → E} (hf : HasPolyGrowth f)
    (hg : HasPolyGrowth g) : HasPolyGrowth (fun z ↦ f z + g z) := by
  obtain ⟨Cf, mf, hCf, hfb⟩ := hf; obtain ⟨Cg, mg, hCg, hgb⟩ := hg
  refine ⟨Cf + Cg, max mf mg, add_nonneg hCf hCg, fun z ↦ ?_⟩
  have h1 := one_le_one_add_sum_norm z
  have hf' : ‖f z‖ ≤ Cf * (1 + ∑ j, ‖z j‖) ^ max mf mg :=
    (hfb z).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_left _ _)) hCf)
  have hg' : ‖g z‖ ≤ Cg * (1 + ∑ j, ‖z j‖) ^ max mf mg :=
    (hgb z).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_right _ _)) hCg)
  have hmul := add_mul Cf Cg ((1 + ∑ j, ‖z j‖) ^ max mf mg)
  calc ‖f z + g z‖ ≤ ‖f z‖ + ‖g z‖ := norm_add_le _ _
    _ ≤ (Cf + Cg) * (1 + ∑ j, ‖z j‖) ^ max mf mg := by linarith

theorem HasPolyGrowth.sub {f g : (Fin n → ℂ) → E} (hf : HasPolyGrowth f)
    (hg : HasPolyGrowth g) : HasPolyGrowth (fun z ↦ f z - g z) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem HasPolyGrowth.sum {ι : Type*} (s : Finset ι) {f : ι → (Fin n → ℂ) → E}
    (hf : ∀ i ∈ s, HasPolyGrowth (f i)) :
    HasPolyGrowth (fun z ↦ ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using hasPolyGrowth_const (0 : E)
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem HasPolyGrowth.const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    (c : 𝕜) {f : (Fin n → ℂ) → E} (hf : HasPolyGrowth f) :
    HasPolyGrowth (fun z ↦ c • f z) := by
  obtain ⟨C, m, hC, hfb⟩ := hf
  refine ⟨‖c‖ * C, m, mul_nonneg (norm_nonneg c) hC, fun z ↦ ?_⟩
  rw [norm_smul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hfb z) (norm_nonneg c)

theorem HasPolyGrowth.mul {f g : (Fin n → ℂ) → ℂ} (hf : HasPolyGrowth f)
    (hg : HasPolyGrowth g) : HasPolyGrowth (fun z ↦ f z * g z) := by
  obtain ⟨Cf, mf, hCf, hfb⟩ := hf; obtain ⟨Cg, mg, hCg, hgb⟩ := hg
  refine ⟨Cf * Cg, mf + mg, mul_nonneg hCf hCg, fun z ↦ ?_⟩
  rw [norm_mul, pow_add]
  calc ‖f z‖ * ‖g z‖ ≤ (Cf * (1 + ∑ j, ‖z j‖) ^ mf) * (Cg * (1 + ∑ j, ‖z j‖) ^ mg) :=
        mul_le_mul (hfb z) (hgb z) (norm_nonneg _) (by positivity)
    _ = (Cf * Cg) * ((1 + ∑ j, ‖z j‖) ^ mf * (1 + ∑ j, ‖z j‖) ^ mg) := by ring

theorem HasPolyGrowth.conj {f : (Fin n → ℂ) → ℂ} (hf : HasPolyGrowth f) :
    HasPolyGrowth (fun z ↦ star (f z)) :=
  hf.mono fun z ↦ (norm_star (f z)).le

theorem HasPolyGrowth.ofReal {f : (Fin n → ℂ) → ℝ} (hf : HasPolyGrowth f) :
    HasPolyGrowth (fun z ↦ (f z : ℂ)) :=
  hf.mono fun z ↦ by simp

theorem HasPolyGrowth.comp_unit_smul {f : (Fin n → ℂ) → E} (hf : HasPolyGrowth f)
    {u : ℂ} (hu : ‖u‖ = 1) : HasPolyGrowth (fun z ↦ f (u • z)) := by
  obtain ⟨C, m, hC, hfb⟩ := hf
  exact ⟨C, m, hC, fun z ↦ by simpa [Pi.smul_apply, norm_smul, hu] using hfb (u • z)⟩

/-- Every `AEStronglyMeasurable` function with `HasPolyGrowth` belongs to
`MemLp f p (stdComplexGaussian n)` for every finite exponent `p ≠ ⊤` (by Fernique's theorem). -/
theorem HasPolyGrowth.memLp {f : (Fin n → ℂ) → E} (hf : HasPolyGrowth f)
    (hmeas : AEStronglyMeasurable f (stdComplexGaussian n)) {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    MemLp f p (stdComplexGaussian n) := by
  obtain ⟨C, m, hC, hfb⟩ := hf
  have hsum_le (z : Fin n → ℂ) : 1 + ∑ j : Fin n, ‖z j‖ ≤ 1 + (n : ℝ) * ‖z‖ := by
    have hle : ∑ j : Fin n, ‖z j‖ ≤ ∑ _ : Fin n, ‖z‖ :=
      Finset.sum_le_sum fun j _ ↦ norm_le_pi_norm z j
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hle
    exact add_le_add_right hle 1
  have hid_mem (q : ℝ≥0∞) (hq : q ≠ ⊤) :
      MemLp (fun z : Fin n → ℂ ↦ (1 : ℝ) + (n : ℝ) * ‖z‖) q (stdComplexGaussian n) :=
    (memLp_const (1 : ℝ)).add
      ((IsGaussian.memLp_id (stdComplexGaussian n) q hq).norm.const_mul (n : ℝ))
  have hpow_mem : ∀ k : ℕ, ∀ q : ℝ≥0∞, q ≠ ⊤ →
      MemLp (fun z : Fin n → ℂ ↦ (1 + (n : ℝ) * ‖z‖) ^ k) q (stdComplexGaussian n) := by
    intro k; induction k with
    | zero => intro q _; simpa using memLp_const (1 : ℝ)
    | succ k ih =>
      intro q hq
      have h2q : 2 * q ≠ ⊤ := ENNReal.mul_ne_top (by simp) hq
      have hholder : ENNReal.HolderTriple (2 * q) (2 * q) q := ⟨by
        rcases eq_or_ne q 0 with rfl | _
        · simp
        · rw [ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), ← two_mul,
            ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩
      simpa only [pow_succ] using (ih (2 * q) h2q).fun_mul (hid_mem (2 * q) h2q) (hpqr := hholder)
  exact MemLp.mono' ((hpow_mem m p hp).const_mul C) hmeas (ae_of_all _ fun z ↦
    (hfb z).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (hsum_le z) m) hC))

theorem HasPolyGrowth.memLp_of_continuous {f : (Fin n → ℂ) → E} (hf : HasPolyGrowth f)
    (hcont : Continuous f) {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    MemLp f p (stdComplexGaussian n) :=
  hf.memLp hcont.aestronglyMeasurable hp

theorem HasPolyGrowth.integrable {f : (Fin n → ℂ) → E} (hf : HasPolyGrowth f)
    (hmeas : AEStronglyMeasurable f (stdComplexGaussian n)) :
    Integrable f (stdComplexGaussian n) :=
  (hf.memLp hmeas ENNReal.one_ne_top).integrable le_rfl

theorem HasPolyGrowth.integrable_of_continuous {f : (Fin n → ℂ) → E} (hf : HasPolyGrowth f)
    (hcont : Continuous f) : Integrable f (stdComplexGaussian n) :=
  hf.integrable hcont.aestronglyMeasurable

end PolyGrowthBasic

section PolyGrowthSpace

variable {n : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem HasPolyGrowth.comp_clm {f : (Fin n → ℂ) → E} (L : E →L[ℝ] F) (hf : HasPolyGrowth f) :
    HasPolyGrowth (fun z ↦ L (f z)) := by
  obtain ⟨C, m, hC, hfb⟩ := hf
  refine ⟨‖L‖ * C, m, mul_nonneg (norm_nonneg L) hC, fun z ↦ ?_⟩
  calc ‖L (f z)‖ ≤ ‖L‖ * ‖f z‖ := L.le_opNorm (f z)
    _ ≤ ‖L‖ * (C * (1 + ∑ j, ‖z j‖) ^ m) := mul_le_mul_of_nonneg_left (hfb z) (norm_nonneg L)
    _ = (‖L‖ * C) * (1 + ∑ j, ‖z j‖) ^ m := (mul_assoc _ _ _).symm

/-- Order-`k` `C^k` polynomial-growth regularity on `Fin n → ℂ`: `f` is `C^k` over `ℝ` and all
iterated real Fréchet derivatives of order `≤ k` have polynomial growth. -/
def HasCkPolyGrowth (k : ℕ) (f : (Fin n → ℂ) → E) : Prop :=
  ContDiff ℝ k f ∧ ∀ m ≤ k, HasPolyGrowth (iteratedFDeriv ℝ m f)

theorem hasCkPolyGrowth_def (k : ℕ) (f : (Fin n → ℂ) → E) :
    HasCkPolyGrowth k f = (ContDiff ℝ k f ∧ ∀ m ≤ k, HasPolyGrowth (iteratedFDeriv ℝ m f)) := rfl

@[simp, grind =]
theorem hasCkPolyGrowth_iff (k : ℕ) (f : (Fin n → ℂ) → E) :
    HasCkPolyGrowth k f ↔ ContDiff ℝ k f ∧ ∀ m ≤ k, HasPolyGrowth (iteratedFDeriv ℝ m f) :=
  Iff.rfl

/-- `C¹` polynomial-growth regularity (`HasCkPolyGrowth 1`). -/
def HasC1PolyGrowth (f : (Fin n → ℂ) → E) : Prop := HasCkPolyGrowth 1 f
/-- `C²` polynomial-growth regularity (`HasCkPolyGrowth 2`). -/
def HasC2PolyGrowth (f : (Fin n → ℂ) → E) : Prop := HasCkPolyGrowth 2 f
/-- `C³` polynomial-growth regularity (`HasCkPolyGrowth 3`). -/
def HasC3PolyGrowth (f : (Fin n → ℂ) → E) : Prop := HasCkPolyGrowth 3 f
/-- `C⁴` polynomial-growth regularity (`HasCkPolyGrowth 4`). -/
def HasC4PolyGrowth (f : (Fin n → ℂ) → E) : Prop := HasCkPolyGrowth 4 f
/-- Smooth (`C^∞`) polynomial-growth regularity: `HasCkPolyGrowth k f` for all `k : ℕ`. -/
def HasSmoothPolyGrowth (f : (Fin n → ℂ) → E) : Prop := ∀ k : ℕ, HasCkPolyGrowth k f

theorem hasC1PolyGrowth_def (f : (Fin n → ℂ) → E) : HasC1PolyGrowth f = HasCkPolyGrowth 1 f := rfl
theorem hasC2PolyGrowth_def (f : (Fin n → ℂ) → E) : HasC2PolyGrowth f = HasCkPolyGrowth 2 f := rfl
theorem hasC3PolyGrowth_def (f : (Fin n → ℂ) → E) : HasC3PolyGrowth f = HasCkPolyGrowth 3 f := rfl
theorem hasC4PolyGrowth_def (f : (Fin n → ℂ) → E) : HasC4PolyGrowth f = HasCkPolyGrowth 4 f := rfl
theorem hasSmoothPolyGrowth_def (f : (Fin n → ℂ) → E) :
    HasSmoothPolyGrowth f = ∀ k : ℕ, HasCkPolyGrowth k f := rfl

@[simp, grind =]
theorem hasC1PolyGrowth_iff (f : (Fin n → ℂ) → E) :
    HasC1PolyGrowth f ↔ ContDiff ℝ 1 f ∧ ∀ m ≤ 1, HasPolyGrowth (iteratedFDeriv ℝ m f) := Iff.rfl

@[simp, grind =]
theorem hasC2PolyGrowth_iff (f : (Fin n → ℂ) → E) :
    HasC2PolyGrowth f ↔ ContDiff ℝ 2 f ∧ ∀ m ≤ 2, HasPolyGrowth (iteratedFDeriv ℝ m f) := Iff.rfl

@[simp, grind =]
theorem hasC3PolyGrowth_iff (f : (Fin n → ℂ) → E) :
    HasC3PolyGrowth f ↔ ContDiff ℝ 3 f ∧ ∀ m ≤ 3, HasPolyGrowth (iteratedFDeriv ℝ m f) := Iff.rfl

@[simp, grind =]
theorem hasC4PolyGrowth_iff (f : (Fin n → ℂ) → E) :
    HasC4PolyGrowth f ↔ ContDiff ℝ 4 f ∧ ∀ m ≤ 4, HasPolyGrowth (iteratedFDeriv ℝ m f) := Iff.rfl

@[simp, grind =]
theorem hasSmoothPolyGrowth_iff (f : (Fin n → ℂ) → E) :
    HasSmoothPolyGrowth f ↔ ∀ k : ℕ, HasCkPolyGrowth k f := Iff.rfl

theorem HasCkPolyGrowth.of_le {j k : ℕ} {f : (Fin n → ℂ) → E} (hjk : j ≤ k)
    (hf : HasCkPolyGrowth k f) : HasCkPolyGrowth j f :=
  ⟨hf.1.of_le (by exact_mod_cast hjk), fun m hm ↦ hf.2 m (hm.trans hjk)⟩

theorem HasCkPolyGrowth.contDiff {k : ℕ} {f : (Fin n → ℂ) → E} (hf : HasCkPolyGrowth k f) :
    ContDiff ℝ k f := hf.1

theorem HasCkPolyGrowth.continuous {k : ℕ} {f : (Fin n → ℂ) → E} (hf : HasCkPolyGrowth k f) :
    Continuous f := hf.1.continuous

theorem HasCkPolyGrowth.hasPolyGrowth {k : ℕ} {f : (Fin n → ℂ) → E} (hf : HasCkPolyGrowth k f) :
    HasPolyGrowth f :=
  (hf.2 0 (Nat.zero_le k)).mono fun z ↦ by rw [norm_iteratedFDeriv_zero]

theorem HasCkPolyGrowth.hasPolyGrowth_fderiv {k : ℕ} {f : (Fin n → ℂ) → E} (hk : 1 ≤ k)
    (hf : HasCkPolyGrowth k f) : HasPolyGrowth (fderiv ℝ f) :=
  (hf.2 1 hk).mono fun z ↦ by rw [norm_iteratedFDeriv_one]

theorem HasCkPolyGrowth.comp_clm {k : ℕ} {f : (Fin n → ℂ) → E} (L : E →L[ℝ] F)
    (hf : HasCkPolyGrowth k f) : HasCkPolyGrowth k (fun z ↦ L (f z)) := by
  refine ⟨L.contDiff.comp hf.1, fun m hm ↦ ((hf.2 m hm).const_smul ‖L‖).mono fun z ↦ ?_⟩
  have hcomp := L.iteratedFDeriv_comp_left (i := m) hf.1.contDiffAt (x := z) (by exact_mod_cast hm)
  rw [show (fun z ↦ L (f z)) = L ∘ f from rfl, hcomp, norm_smul,
    Real.norm_of_nonneg (norm_nonneg L)]
  exact L.norm_compContinuousMultilinearMap_le _

theorem HasCkPolyGrowth.fderiv_right {k : ℕ} {f : (Fin n → ℂ) → E}
    (hf : HasCkPolyGrowth (k + 1) f) : HasCkPolyGrowth k (fderiv ℝ f) :=
  ⟨hf.1.fderiv_right (by push_cast; exact le_rfl), fun m hm ↦
    (hf.2 (m + 1) (Nat.add_le_add_right hm 1)).mono fun _ ↦ norm_iteratedFDeriv_fderiv.le⟩

theorem HasCkPolyGrowth.clm_apply_const {k : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] E}
    (hf : HasCkPolyGrowth k f) (v : Fin n → ℂ) :
    HasCkPolyGrowth k (fun z ↦ f z v) :=
  hf.comp_clm (ContinuousLinearMap.apply ℝ E v)

theorem HasCkPolyGrowth.fderiv_apply_const {k : ℕ} {f : (Fin n → ℂ) → E}
    (hf : HasCkPolyGrowth (k + 1) f) (v : Fin n → ℂ) :
    HasCkPolyGrowth k (fun z ↦ fderiv ℝ f z v) :=
  hf.fderiv_right.clm_apply_const v

theorem HasCkPolyGrowth.add {k : ℕ} {f g : (Fin n → ℂ) → E}
    (hf : HasCkPolyGrowth k f) (hg : HasCkPolyGrowth k g) :
    HasCkPolyGrowth k (fun z ↦ f z + g z) := by
  refine ⟨hf.1.add hg.1, fun m hm ↦ ((hf.2 m hm).add (hg.2 m hm)).mono fun z ↦ ?_⟩
  have h := iteratedFDeriv_add_apply (x := z) (i := m)
    ((hf.1.contDiffAt (x := z)).of_le (by exact_mod_cast hm))
    ((hg.1.contDiffAt (x := z)).of_le (by exact_mod_cast hm))
  rw [show (fun z ↦ f z + g z) = f + g from rfl, h]

theorem HasCkPolyGrowth.neg {k : ℕ} {f : (Fin n → ℂ) → E} (hf : HasCkPolyGrowth k f) :
    HasCkPolyGrowth k (fun z ↦ -f z) :=
  hf.comp_clm (-ContinuousLinearMap.id ℝ E)

theorem HasCkPolyGrowth.sub {k : ℕ} {f g : (Fin n → ℂ) → E}
    (hf : HasCkPolyGrowth k f) (hg : HasCkPolyGrowth k g) :
    HasCkPolyGrowth k (fun z ↦ f z - g z) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem hasCkPolyGrowth_const (k : ℕ) (c : E) : HasCkPolyGrowth k (fun _ : Fin n → ℂ ↦ c) := by
  refine ⟨contDiff_const, fun m _ ↦ ?_⟩
  rcases m with _ | m
  · exact (hasPolyGrowth_const c).mono fun z ↦ by rw [norm_iteratedFDeriv_zero]
  · exact ⟨0, 0, le_rfl, fun z ↦ by simp [iteratedFDeriv_succ_const]⟩

theorem HasCkPolyGrowth.sum {k : ℕ} {ι : Type*} (s : Finset ι) {f : ι → (Fin n → ℂ) → E}
    (hf : ∀ i ∈ s, HasCkPolyGrowth k (f i)) :
    HasCkPolyGrowth k (fun z ↦ ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (hasCkPolyGrowth_const (n := n) k (0 : E))
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem HasCkPolyGrowth.mul {k : ℕ} {f g : (Fin n → ℂ) → ℂ}
    (hf : HasCkPolyGrowth k f) (hg : HasCkPolyGrowth k g) :
    HasCkPolyGrowth k (fun z ↦ f z * g z) := by
  refine ⟨hf.1.mul hg.1, fun m hm ↦ ?_⟩
  have hsum : HasPolyGrowth (fun z ↦ ∑ i ∈ Finset.range (m + 1),
      (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i f z‖ * ‖iteratedFDeriv ℝ (m - i) g z‖) := by
    refine HasPolyGrowth.sum (Finset.range (m + 1)) fun i hi ↦ ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    obtain ⟨C1, m1, hC1, hb1⟩ := (hf.2 i (him.trans hm)).mono
      (g := fun z ↦ ‖iteratedFDeriv ℝ i f z‖) fun z ↦ (Real.norm_of_nonneg (norm_nonneg _)).le
    obtain ⟨C2, m2, hC2, hb2⟩ := (hg.2 (m - i) ((Nat.sub_le m i).trans hm)).mono
      (g := fun z ↦ ‖iteratedFDeriv ℝ (m - i) g z‖) fun z ↦
        (Real.norm_of_nonneg (norm_nonneg _)).le
    refine ⟨(m.choose i : ℝ) * C1 * C2, m1 + m2, by positivity, fun z ↦ ?_⟩
    rw [Real.norm_of_nonneg (by positivity), pow_add]
    have h1 := hb1 z; have h2 := hb2 z
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1 h2
    calc (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i f z‖ * ‖iteratedFDeriv ℝ (m - i) g z‖
        ≤ (m.choose i : ℝ) * (C1 * (1 + ∑ j, ‖z j‖) ^ m1) *
            (C2 * (1 + ∑ j, ‖z j‖) ^ m2) := by gcongr
      _ = ((m.choose i : ℝ) * C1 * C2) *
            ((1 + ∑ j, ‖z j‖) ^ m1 * (1 + ∑ j, ‖z j‖) ^ m2) := by ring
  refine hsum.mono fun z ↦ ?_
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ by positivity)]
  exact norm_iteratedFDeriv_mul_le hf.1 hg.1 z (by exact_mod_cast hm)

theorem hasCkPolyGrowth_clm (k : ℕ) (L : (Fin n → ℂ) →L[ℝ] E) :
    HasCkPolyGrowth k (fun z ↦ L z) := by
  refine ⟨L.contDiff, fun m _ ↦ ?_⟩
  rcases m with _ | _ | m
  · refine ⟨‖L‖, 1, norm_nonneg L, fun z ↦ ?_⟩
    rw [norm_iteratedFDeriv_zero, pow_one]
    calc ‖L z‖ ≤ ‖L‖ * ‖z‖ := L.le_opNorm z
      _ ≤ ‖L‖ * (1 + ∑ j, ‖z j‖) := mul_le_mul_of_nonneg_left
          ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦
            (Finset.single_le_sum (fun i _ ↦ norm_nonneg (z i)) (Finset.mem_univ j)).trans
              (le_add_of_nonneg_left zero_le_one))
          (norm_nonneg L)
  · exact ⟨‖L‖, 0, norm_nonneg L, fun z ↦ by rw [norm_iteratedFDeriv_one, pow_zero, mul_one,
      L.fderiv]⟩
  · refine ⟨0, 0, le_rfl, fun z ↦ ?_⟩
    have h1 : fderiv ℝ (fun w ↦ L w) = fun _ ↦ L := funext fun _ ↦ L.fderiv
    have h2 : iteratedFDeriv ℝ (m + 2) (fun w ↦ L w) z = 0 := by
      rw [show m + 2 = (m + 1) + 1 from rfl, iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
        h1, iteratedFDeriv_succ_const]
      simp
    simp [h2]

theorem hasCkPolyGrowth_coord (k : ℕ) (j : Fin n) :
    HasCkPolyGrowth k (fun z : Fin n → ℂ ↦ z j) :=
  hasCkPolyGrowth_clm k (ContinuousLinearMap.proj j)

theorem hasCkPolyGrowth_conj_coord (k : ℕ) (j : Fin n) :
    HasCkPolyGrowth k (fun z : Fin n → ℂ ↦ star (z j)) :=
  (hasCkPolyGrowth_coord k j).comp_clm Complex.conjCLE.toContinuousLinearMap

theorem HasCkPolyGrowth.conj {k : ℕ} {f : (Fin n → ℂ) → ℂ} (hf : HasCkPolyGrowth k f) :
    HasCkPolyGrowth k (fun z ↦ star (f z)) :=
  hf.comp_clm Complex.conjCLE.toContinuousLinearMap

theorem HasCkPolyGrowth.ofReal {k : ℕ} {f : (Fin n → ℂ) → ℝ} (hf : HasCkPolyGrowth k f) :
    HasCkPolyGrowth k (fun z ↦ (f z : ℂ)) :=
  hf.comp_clm Complex.ofRealCLM

end PolyGrowthSpace

/-! ### 2. Circular Symmetry, Wirtinger Derivatives, and the Complex Hessian -/

section CircularAndWirtinger

variable {n : ℕ}

/-- Circular symmetry on `Fin n → ℂ`: $f(e^{i\theta} w) = f(w)$ for all $\theta \in [-\pi, \pi]$
and $w \in \mathbb{C}^n$. -/
def IsCircularSymmetric {α : Type*} (f : (Fin n → ℂ) → α) : Prop :=
  ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, ∀ w : Fin n → ℂ,
    f (Complex.exp (θ * Complex.I) • w) = f w

theorem isCircularSymmetric_def {α : Type*} (f : (Fin n → ℂ) → α) :
    IsCircularSymmetric f =
      ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, ∀ w : Fin n → ℂ,
        f (Complex.exp (θ * Complex.I) • w) = f w := rfl

@[simp, grind =]
theorem isCircularSymmetric_iff {α : Type*} (f : (Fin n → ℂ) → α) :
    IsCircularSymmetric f ↔
      ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, ∀ w : Fin n → ℂ,
        f (Complex.exp (θ * Complex.I) • w) = f w := Iff.rfl

theorem isCircularSymmetric_iff_unit_smul {α : Type*} (f : (Fin n → ℂ) → α) :
    IsCircularSymmetric f ↔ ∀ u : ℂ, ‖u‖ = 1 → ∀ w : Fin n → ℂ, f (u • w) = f w := by
  refine ⟨fun hf u hu w ↦ ?_, fun h θ _ w ↦ h _ (Complex.norm_exp_ofReal_mul_I θ) w⟩
  obtain ⟨θ, hθ, rfl⟩ := Complex.norm_eq_one_iff'.mp hu
  exact hf θ ⟨hθ.1.le, hθ.2⟩ w

theorem isCircularSymmetric_iff_forall_real {α : Type*} (f : (Fin n → ℂ) → α) :
    IsCircularSymmetric f ↔ ∀ θ : ℝ, ∀ w : Fin n → ℂ,
      f (Complex.exp (θ * Complex.I) • w) = f w := by
  rw [isCircularSymmetric_iff_unit_smul]
  refine ⟨fun h θ w ↦ h _ (Complex.norm_exp_ofReal_mul_I θ) w, fun h u hu w ↦ ?_⟩
  obtain ⟨θ, _, rfl⟩ := Complex.norm_eq_one_iff'.mp hu
  exact h θ w

theorem IsCircularSymmetric.unit_smul {α : Type*} {f : (Fin n → ℂ) → α}
    (hf : IsCircularSymmetric f) {u : ℂ} (hu : ‖u‖ = 1) (w : Fin n → ℂ) :
    f (u • w) = f w :=
  (isCircularSymmetric_iff_unit_smul f).mp hf u hu w

theorem IsCircularSymmetric.circle_smul {α : Type*} {f : (Fin n → ℂ) → α}
    (hf : IsCircularSymmetric f) (θ : ℝ) (w : Fin n → ℂ) :
    f (Complex.exp (θ * Complex.I) • w) = f w :=
  (isCircularSymmetric_iff_forall_real f).mp hf θ w

/-- Standard complex coordinate basis vector $e_j \in \mathbb{C}^n$. -/
def coordBasis (n : ℕ) (j : Fin n) : Fin n → ℂ := Pi.single j 1

theorem coordBasis_def (n : ℕ) (j : Fin n) : coordBasis n j = Pi.single j 1 := rfl

@[simp, grind =]
theorem coordBasis_apply_same (j : Fin n) : coordBasis n j j = 1 := Pi.single_eq_same j 1

theorem coordBasis_apply_of_ne {j k : Fin n} (hjk : k ≠ j) : coordBasis n j k = 0 :=
  Pi.single_eq_of_ne hjk 1

@[simp, grind =]
theorem coordBasis_apply (j k : Fin n) :
    coordBasis n j k = if k = j then 1 else 0 := Pi.single_apply j 1 k

/-- Real partial derivative $\partial_{x_j} f(z) = D f(z)(e_j)$. -/
noncomputable def realPartCoord (f : (Fin n → ℂ) → ℂ) (j : Fin n) (z : Fin n → ℂ) : ℂ :=
  fderiv ℝ f z (coordBasis n j)

/-- Imaginary partial derivative $\partial_{y_j} f(z) = D f(z)(i e_j)$. -/
noncomputable def imagPartCoord (f : (Fin n → ℂ) → ℂ) (j : Fin n) (z : Fin n → ℂ) : ℂ :=
  fderiv ℝ f z (Complex.I • coordBasis n j)

theorem realPartCoord_def (f : (Fin n → ℂ) → ℂ) (j : Fin n) (z : Fin n → ℂ) :
    realPartCoord f j z = fderiv ℝ f z (coordBasis n j) := rfl

theorem imagPartCoord_def (f : (Fin n → ℂ) → ℂ) (j : Fin n) (z : Fin n → ℂ) :
    imagPartCoord f j z = fderiv ℝ f z (Complex.I • coordBasis n j) := rfl

/-- Holomorphic Wirtinger coordinate derivative
$\partial_{z_j} f(z) = \frac{1}{2}(\partial_{x_j} - i \partial_{y_j}) f(z)$. -/
noncomputable def wirtingerCoord (f : (Fin n → ℂ) → ℂ) (j : Fin n) (z : Fin n → ℂ) : ℂ :=
  TauCeti.wirtingerDeriv f z (coordBasis n j)

/-- Antiholomorphic (conjugate) Wirtinger coordinate derivative
$\partial_{\overline{z_j}} f(z) = \frac{1}{2}(\partial_{x_j} + i \partial_{y_j}) f(z)$. -/
noncomputable def conjWirtingerCoord (f : (Fin n → ℂ) → ℂ) (j : Fin n) (z : Fin n → ℂ) : ℂ :=
  TauCeti.conjWirtingerDeriv f z (coordBasis n j)

/-- Vectorial holomorphic Wirtinger gradient $\partial_z f$. -/
noncomputable def wirtingerGrad (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : Fin n → ℂ :=
  fun j ↦ wirtingerCoord f j z

/-- Vectorial conjugate Wirtinger gradient $\partial_{\overline{z}} f$. -/
noncomputable def conjWirtingerGrad (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : Fin n → ℂ :=
  fun j ↦ conjWirtingerCoord f j z

theorem wirtingerCoord_def (f : (Fin n → ℂ) → ℂ) (j : Fin n) (z : Fin n → ℂ) :
    wirtingerCoord f j z = TauCeti.wirtingerDeriv f z (coordBasis n j) := rfl

theorem conjWirtingerCoord_def (f : (Fin n → ℂ) → ℂ) (j : Fin n) (z : Fin n → ℂ) :
    conjWirtingerCoord f j z = TauCeti.conjWirtingerDeriv f z (coordBasis n j) := rfl

theorem wirtingerGrad_def (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    wirtingerGrad f z = fun j ↦ wirtingerCoord f j z := rfl

theorem conjWirtingerGrad_def (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    conjWirtingerGrad f z = fun j ↦ conjWirtingerCoord f j z := rfl

@[simp, grind =]
theorem wirtingerGrad_apply (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) (j : Fin n) :
    wirtingerGrad f z j = wirtingerCoord f j z := rfl

@[simp, grind =]
theorem conjWirtingerGrad_apply (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) (j : Fin n) :
    conjWirtingerGrad f z j = conjWirtingerCoord f j z := rfl

theorem wirtingerCoord_eq_realPart_sub_imagPart (f : (Fin n → ℂ) → ℂ) (j : Fin n)
    (z : Fin n → ℂ) :
    wirtingerCoord f j z =
      (2 : ℂ)⁻¹ * (realPartCoord f j z - Complex.I * imagPartCoord f j z) := by
  rw [wirtingerCoord_def, TauCeti.wirtingerDeriv_apply]; rfl

theorem conjWirtingerCoord_eq_realPart_add_imagPart (f : (Fin n → ℂ) → ℂ) (j : Fin n)
    (z : Fin n → ℂ) :
    conjWirtingerCoord f j z =
      (2 : ℂ)⁻¹ * (realPartCoord f j z + Complex.I * imagPartCoord f j z) := by
  rw [conjWirtingerCoord_def, TauCeti.conjWirtingerDeriv_apply]; rfl

theorem wirtingerCoord_conj (f : (Fin n → ℂ) → ℂ) (j : Fin n) (z : Fin n → ℂ) :
    wirtingerCoord (fun w ↦ star (f w)) j z = star (conjWirtingerCoord f j z) := by
  let e : ℂ ≃L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearEquiv
  have he : (fun w ↦ star (f w)) = ⇑e ∘ f := rfl
  have he_apply (c : ℂ) : (e : ℂ →L[ℝ] ℂ) c = (starRingEnd ℂ) c := rfl
  rw [wirtingerCoord_def, conjWirtingerCoord_def, TauCeti.wirtingerDeriv_apply,
    TauCeti.conjWirtingerDeriv_apply, he, e.comp_fderiv]
  simp only [ContinuousLinearMap.comp_apply, he_apply, Complex.star_def, smul_eq_mul, map_mul,
    map_add, map_inv₀, map_ofNat, Complex.conj_I]
  ring

theorem conjWirtingerCoord_conj (f : (Fin n → ℂ) → ℂ) (j : Fin n) (z : Fin n → ℂ) :
    conjWirtingerCoord (fun w ↦ star (f w)) j z = star (wirtingerCoord f j z) := by
  simpa only [star_star] using
    (congrArg star (wirtingerCoord_conj (fun w ↦ star (f w)) j z)).symm

theorem conjWirtingerCoord_ofReal (f : (Fin n → ℂ) → ℝ) (j : Fin n) (z : Fin n → ℂ) :
    conjWirtingerCoord (fun w ↦ (f w : ℂ)) j z =
      star (wirtingerCoord (fun w ↦ (f w : ℂ)) j z) :=
  TauCeti.conjWirtingerDeriv_ofReal_comp_apply f z (coordBasis n j)

theorem wirtingerCoord_mul {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (j : Fin n) :
    wirtingerCoord (fun w ↦ f w * g w) j z =
      f z * wirtingerCoord g j z + wirtingerCoord f j z * g z :=
  TauCeti.wirtingerDeriv_smul_apply hf hg (coordBasis n j)

theorem conjWirtingerCoord_mul {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (j : Fin n) :
    conjWirtingerCoord (fun w ↦ f w * g w) j z =
      f z * conjWirtingerCoord g j z + conjWirtingerCoord f j z * g z :=
  TauCeti.conjWirtingerDeriv_smul_apply hf hg (coordBasis n j)

theorem wirtingerCoord_add {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (j : Fin n) :
    wirtingerCoord (fun w ↦ f w + g w) j z = wirtingerCoord f j z + wirtingerCoord g j z := by
  change TauCeti.wirtingerDeriv (f + g) z (coordBasis n j) = _
  rw [TauCeti.wirtingerDeriv_add hf hg]; rfl

theorem wirtingerCoord_sub {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (j : Fin n) :
    wirtingerCoord (fun w ↦ f w - g w) j z = wirtingerCoord f j z - wirtingerCoord g j z := by
  change TauCeti.wirtingerDeriv (f - g) z (coordBasis n j) = _
  rw [TauCeti.wirtingerDeriv_sub hf hg]; rfl

theorem conjWirtingerCoord_add {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (j : Fin n) :
    conjWirtingerCoord (fun w ↦ f w + g w) j z =
      conjWirtingerCoord f j z + conjWirtingerCoord g j z := by
  change TauCeti.conjWirtingerDeriv (f + g) z (coordBasis n j) = _
  rw [TauCeti.conjWirtingerDeriv_add hf hg]; rfl

theorem conjWirtingerCoord_sub {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (j : Fin n) :
    conjWirtingerCoord (fun w ↦ f w - g w) j z =
      conjWirtingerCoord f j z - conjWirtingerCoord g j z := by
  change TauCeti.conjWirtingerDeriv (f - g) z (coordBasis n j) = _
  rw [TauCeti.conjWirtingerDeriv_sub hf hg]; rfl

theorem wirtingerCoord_sum {ι : Type*} (s : Finset ι) {f : ι → (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) z) (j : Fin n) :
    wirtingerCoord (fun w ↦ ∑ a ∈ s, f a w) j z = ∑ a ∈ s, wirtingerCoord (f a) j z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wirtingerCoord_def, TauCeti.wirtingerDeriv_apply]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [wirtingerCoord_add (hf a (Finset.mem_insert_self a s))
      (DifferentiableAt.fun_sum fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)),
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

theorem conjWirtingerCoord_sum {ι : Type*} (s : Finset ι) {f : ι → (Fin n → ℂ) → ℂ}
    {z : Fin n → ℂ} (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) z) (j : Fin n) :
    conjWirtingerCoord (fun w ↦ ∑ a ∈ s, f a w) j z = ∑ a ∈ s, conjWirtingerCoord (f a) j z := by
  simpa [conjWirtingerCoord_def] using
    congr($(TauCeti.conjWirtingerDeriv_fun_sum hf) (coordBasis n j))

@[simp]
theorem wirtingerCoord_coord (k j : Fin n) (z : Fin n → ℂ) :
    wirtingerCoord (fun w : Fin n → ℂ ↦ w k) j z = if k = j then 1 else 0 := by
  let L : (Fin n → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) k
  rw [show (fun w : Fin n → ℂ ↦ w k) = ⇑L from rfl, wirtingerCoord_def,
    (L.differentiableAt (x := z)).wirtingerDeriv_eq_fderiv, L.fderiv]
  simp [L, coordBasis_apply]

@[simp]
theorem conjWirtingerCoord_coord (k j : Fin n) (z : Fin n → ℂ) :
    conjWirtingerCoord (fun w : Fin n → ℂ ↦ w k) j z = 0 := by
  rw [conjWirtingerCoord_def, (differentiableAt_apply (𝕜 := ℂ) k z).conjWirtingerDeriv_eq_zero]; rfl

theorem wirtingerCoord_conj_coord (k j : Fin n) (z : Fin n → ℂ) :
    wirtingerCoord (fun w : Fin n → ℂ ↦ star (w k)) j z = 0 := by
  rw [wirtingerCoord_conj, conjWirtingerCoord_coord, star_zero]

theorem conjWirtingerCoord_conj_coord (k j : Fin n) (z : Fin n → ℂ) :
    conjWirtingerCoord (fun w : Fin n → ℂ ↦ star (w k)) j z = if k = j then 1 else 0 := by
  rw [conjWirtingerCoord_conj, wirtingerCoord_coord]; split_ifs <;> simp

theorem HasCkPolyGrowth.wirtingerCoord {k : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : HasCkPolyGrowth (k + 1) f) (j : Fin n) :
    HasCkPolyGrowth k (wirtingerCoord f j) := by
  have h1 := hf.fderiv_apply_const (coordBasis n j)
  have h2 := (hf.fderiv_apply_const (Complex.I • coordBasis n j)).comp_clm
    (ContinuousLinearMap.mulLeftRight ℝ ℂ Complex.I 1)
  convert (h1.sub h2).comp_clm (ContinuousLinearMap.mulLeftRight ℝ ℂ (2 : ℂ)⁻¹ 1) using 1
  ext z; simp [wirtingerCoord_eq_realPart_sub_imagPart, realPartCoord_def, imagPartCoord_def]

theorem HasCkPolyGrowth.conjWirtingerCoord {k : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : HasCkPolyGrowth (k + 1) f) (j : Fin n) :
    HasCkPolyGrowth k (conjWirtingerCoord f j) := by
  have h1 := hf.fderiv_apply_const (coordBasis n j)
  have h2 := (hf.fderiv_apply_const (Complex.I • coordBasis n j)).comp_clm
    (ContinuousLinearMap.mulLeftRight ℝ ℂ Complex.I 1)
  convert (h1.add h2).comp_clm (ContinuousLinearMap.mulLeftRight ℝ ℂ (2 : ℂ)⁻¹ 1) using 1
  ext z; simp [conjWirtingerCoord_eq_realPart_add_imagPart, realPartCoord_def, imagPartCoord_def]

theorem contDiffAt_wirtingerCoord {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} {m : ℕ}
    (hf : ContDiffAt ℝ (m + 1 : ℕ) f z) (j : Fin n) :
    ContDiffAt ℝ m (wirtingerCoord f j) z := by
  have h (w : Fin n → ℂ) : ContDiffAt ℝ m (fun y ↦ fderiv ℝ f y w) z :=
    (hf.fderiv_right (by push_cast; exact le_rfl)).clm_apply contDiffAt_const
  rw [show wirtingerCoord f j = fun y ↦ (2 : ℂ)⁻¹ • (fderiv ℝ f y (coordBasis n j) -
      Complex.I • fderiv ℝ f y (Complex.I • coordBasis n j)) from
    funext fun y ↦ TauCeti.wirtingerDeriv_apply f y (coordBasis n j)]
  exact ((h _).sub ((h _).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹

theorem contDiffAt_conjWirtingerCoord {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} {m : ℕ}
    (hf : ContDiffAt ℝ (m + 1 : ℕ) f z) (j : Fin n) :
    ContDiffAt ℝ m (conjWirtingerCoord f j) z :=
  hf.conjWirtingerDeriv_apply (by push_cast; exact le_rfl) (coordBasis n j)

/-- Mixed second Wirtinger coordinate derivative
$\partial^2_{z_j \overline{z_k}} f(z) = \partial_{z_j} (\partial_{\overline{z_k}} f)(z)$. -/
noncomputable def mixedWirtinger (f : (Fin n → ℂ) → ℂ) (j k : Fin n) (z : Fin n → ℂ) : ℂ :=
  wirtingerCoord (conjWirtingerCoord f k) j z

theorem mixedWirtinger_def (f : (Fin n → ℂ) → ℂ) (j k : Fin n) (z : Fin n → ℂ) :
    mixedWirtinger f j k z = wirtingerCoord (conjWirtingerCoord f k) j z := rfl

theorem HasCkPolyGrowth.mixedWirtinger {m : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : HasCkPolyGrowth (m + 2) f) (j k : Fin n) :
    HasCkPolyGrowth m (mixedWirtinger f j k) :=
  (hf.conjWirtingerCoord k).wirtingerCoord j

private lemma hasFDerivAt_wirtingerDeriv_apply {g : (Fin n → ℂ) → ℂ} {x : Fin n → ℂ}
    (hg : ContDiffAt ℝ 2 g x) (u : Fin n → ℂ) :
    HasFDerivAt (fun y ↦ TauCeti.wirtingerDeriv g y u)
      ((2 : ℂ)⁻¹ • ((fderiv ℝ (fderiv ℝ g) x).flip u -
        Complex.I • (fderiv ℝ (fderiv ℝ g) x).flip (Complex.I • u))) x := by
  have hD : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  refine (((hD.hasFDerivAt.clm_apply (hasFDerivAt_const u x)).sub
    ((hD.hasFDerivAt.clm_apply (hasFDerivAt_const (Complex.I • u) x)).const_smul
      Complex.I)).const_smul (2 : ℂ)⁻¹).congr_of_eventuallyEq
        (.of_forall fun y ↦ TauCeti.wirtingerDeriv_apply _ y u) |>.congr_fderiv ?_
  ext a; simp

theorem wirtingerCoord_conjWirtingerCoord_comm {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : ContDiffAt ℝ 2 f z) (j k : Fin n) :
    wirtingerCoord (conjWirtingerCoord f k) j z =
      conjWirtingerCoord (wirtingerCoord f j) k z := by
  have hsymm := hf.isSymmSndFDerivAt (by simp)
  rw [wirtingerCoord_def, conjWirtingerCoord_def, TauCeti.wirtingerDeriv_apply,
    TauCeti.conjWirtingerDeriv_apply,
    show conjWirtingerCoord f k =
      fun y ↦ TauCeti.conjWirtingerDeriv f y (coordBasis n k) from rfl,
    show wirtingerCoord f j = fun y ↦ TauCeti.wirtingerDeriv f y (coordBasis n j) from rfl,
    (hf.hasFDerivAt_conjWirtingerDeriv_apply (coordBasis n k)).fderiv,
    (hasFDerivAt_wirtingerDeriv_apply hf (coordBasis n j)).fderiv]
  simp only [smul_apply, add_apply, sub_apply, ContinuousLinearMap.flip_apply, smul_eq_mul,
    hsymm (coordBasis n j) (coordBasis n k),
    hsymm (Complex.I • coordBasis n j) (coordBasis n k),
    hsymm (coordBasis n j) (Complex.I • coordBasis n k),
    hsymm (Complex.I • coordBasis n j) (Complex.I • coordBasis n k)]
  ring

theorem wirtingerCoord_wirtingerCoord_comm {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : ContDiffAt ℝ 2 f z) (j k : Fin n) :
    wirtingerCoord (wirtingerCoord f k) j z =
      wirtingerCoord (wirtingerCoord f j) k z := by
  have hsymm := hf.isSymmSndFDerivAt (by simp)
  rw [wirtingerCoord_def, wirtingerCoord_def, TauCeti.wirtingerDeriv_apply,
    TauCeti.wirtingerDeriv_apply,
    show wirtingerCoord f k = fun y ↦ TauCeti.wirtingerDeriv f y (coordBasis n k) from rfl,
    show wirtingerCoord f j = fun y ↦ TauCeti.wirtingerDeriv f y (coordBasis n j) from rfl,
    (hasFDerivAt_wirtingerDeriv_apply hf (coordBasis n k)).fderiv,
    (hasFDerivAt_wirtingerDeriv_apply hf (coordBasis n j)).fderiv]
  simp only [smul_apply, sub_apply, ContinuousLinearMap.flip_apply, smul_eq_mul,
    hsymm (coordBasis n j) (coordBasis n k),
    hsymm (Complex.I • coordBasis n j) (coordBasis n k),
    hsymm (coordBasis n j) (Complex.I • coordBasis n k),
    hsymm (Complex.I • coordBasis n j) (Complex.I • coordBasis n k)]
  ring

theorem conjWirtingerCoord_conjWirtingerCoord_comm {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : ContDiffAt ℝ 2 f z) (j k : Fin n) :
    conjWirtingerCoord (conjWirtingerCoord f k) j z =
      conjWirtingerCoord (conjWirtingerCoord f j) k z :=
  TauCeti.conjWirtingerDeriv_conjWirtingerDeriv_comm hf (coordBasis n k) (coordBasis n j)

theorem mixedWirtinger_diag_eq_quarter_fderiv_fderiv {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : ContDiffAt ℝ 2 f z) (j : Fin n) :
    mixedWirtinger f j j z =
      (4 : ℂ)⁻¹ * (fderiv ℝ (fderiv ℝ f) z (coordBasis n j) (coordBasis n j) +
        fderiv ℝ (fderiv ℝ f) z (Complex.I • coordBasis n j) (Complex.I • coordBasis n j)) := by
  have hsymm := hf.isSymmSndFDerivAt (by simp) (coordBasis n j) (Complex.I • coordBasis n j)
  rw [mixedWirtinger_def, wirtingerCoord_def, TauCeti.wirtingerDeriv_apply,
    show conjWirtingerCoord f j =
      fun y ↦ TauCeti.conjWirtingerDeriv f y (coordBasis n j) from rfl,
    (hf.hasFDerivAt_conjWirtingerDeriv_apply (coordBasis n j)).fderiv]
  simp only [smul_apply, add_apply, ContinuousLinearMap.flip_apply, smul_eq_mul, hsymm]
  linear_combination
    -(4 : ℂ)⁻¹ * fderiv ℝ (fderiv ℝ f) z (Complex.I • coordBasis n j)
      (Complex.I • coordBasis n j) * Complex.I_sq

theorem mixedWirtinger_conj {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : ContDiffAt ℝ 2 f z) (j k : Fin n) :
    mixedWirtinger (fun w ↦ star (f w)) j k z = star (mixedWirtinger f k j z) := by
  rw [mixedWirtinger_def, show conjWirtingerCoord (fun w ↦ star (f w)) k =
      fun w ↦ star (wirtingerCoord f k w) from funext fun w ↦ conjWirtingerCoord_conj f k w,
    wirtingerCoord_conj, ← wirtingerCoord_conjWirtingerCoord_comm hf k j, mixedWirtinger_def]

/-- The Hermitian complex Hessian matrix
$D^2_{\mathbb{C}} h(z) = (\partial^2_{z_j \overline{z_k}} h(z))_{1 \le j, k \le n}$ of a
real-valued function $h \colon \mathbb{C}^n \to \mathbb{R}$. -/
noncomputable def complexHessian (h : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j k ↦ mixedWirtinger (fun w ↦ (h w : ℂ)) j k z

theorem complexHessian_def (h : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) :
    complexHessian h z = Matrix.of fun j k ↦ mixedWirtinger (fun w ↦ (h w : ℂ)) j k z := rfl

@[simp, grind =]
theorem complexHessian_apply (h : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) (j k : Fin n) :
    complexHessian h z j k = mixedWirtinger (fun w ↦ (h w : ℂ)) j k z := rfl

theorem complexHessian_apply_eq_leviForm {h : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ}
    (hh : ContDiffAt ℝ 2 h z) (j k : Fin n) :
    complexHessian h z j k = TauCeti.leviForm h z (coordBasis n k) (coordBasis n j) :=
  TauCeti.wirtingerDeriv_conjWirtingerDeriv_eq_leviForm hh (coordBasis n k) (coordBasis n j)

theorem isHermitian_complexHessian {h : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ}
    (hh : ContDiffAt ℝ 2 h z) : (complexHessian h z).IsHermitian := by
  ext j k
  rw [Matrix.conjTranspose_apply, complexHessian_apply_eq_leviForm hh k j,
    complexHessian_apply_eq_leviForm hh j k, Complex.star_def]
  exact (TauCeti.isSymm_leviForm hh).eq (coordBasis n j) (coordBasis n k)

theorem leviForm_eq_sum_complexHessian {h : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ}
    (hh : ContDiffAt ℝ 2 h z) (w : Fin n → ℂ) :
    TauCeti.leviForm h z w w =
      ∑ j : Fin n, ∑ k : Fin n, complexHessian h z j k * w j * star (w k) := by
  have hw : w = ∑ j : Fin n, w j • coordBasis n j := by ext i; simp [coordBasis_apply]
  conv_lhs => rw [hw]
  rw [map_sum]
  simp only [LinearMap.sum_apply, map_sum, LinearMap.map_smulₛₗ, map_smul, LinearMap.smul_apply,
    Finset.mul_sum, smul_eq_mul, Complex.star_def]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [complexHessian_apply_eq_leviForm hh j k]; ring

theorem dotProduct_transpose_complexHessian_mulVec {h : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ}
    (hh : ContDiffAt ℝ 2 h z) (w : Fin n → ℂ) :
    star w ⬝ᵥ ((complexHessian h z)ᵀ *ᵥ w) = TauCeti.leviForm h z w w := by
  rw [leviForm_eq_sum_complexHessian hh w]
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- A real-valued $C^2$ function $h \colon \mathbb{C}^n \to \mathbb{R}$ is plurisubharmonic on
$\mathbb{C}^n$ if and only if its Hermitian complex Hessian $D^2_{\mathbb{C}} h(z)$ is positive
semidefinite at every point $z \in \mathbb{C}^n$. -/
theorem isPlurisubharmonicOn_iff_forall_posSemidef_complexHessian {h : (Fin n → ℂ) → ℝ}
    (hh : ContDiff ℝ 2 h) :
    Complex.IsPlurisubharmonicOn (fun z ↦ (h z : EReal)) Set.univ ↔
      ∀ z : Fin n → ℂ, (complexHessian h z).PosSemidef := by
  rw [Complex.isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_univ hh.contDiffOn]
  constructor
  · intro hpsh z
    have hHT : (complexHessian h z)ᵀ.IsHermitian :=
      (isHermitian_complexHessian (hh.contDiffAt (x := z))).transpose
    have hpsdT : (complexHessian h z)ᵀ.PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHT fun w ↦ ?_
      rw [dotProduct_transpose_complexHessian_mulVec (hh.contDiffAt (x := z)) w, Complex.nonneg_iff]
      refine ⟨hpsh z (Set.mem_univ z) w, ?_⟩
      rw [TauCeti.leviForm_apply_self (hh.contDiffAt (x := z)) w]
      exact (Complex.ofReal_im _).symm
    simpa using hpsdT.transpose
  · intro hpsd z _ w
    have hnn := (hpsd z).transpose.dotProduct_mulVec_nonneg w
    rw [dotProduct_transpose_complexHessian_mulVec (hh.contDiffAt (x := z)) w,
      Complex.nonneg_iff] at hnn
    exact hnn.1

theorem posSemidef_complexHessian_iff_isPlurisubharmonicOn {h : (Fin n → ℂ) → ℝ}
    (hh : ContDiff ℝ 2 h) :
    (∀ z : Fin n → ℂ, (complexHessian h z).PosSemidef) ↔
      Complex.IsPlurisubharmonicOn (fun z ↦ (h z : EReal)) Set.univ :=
  (isPlurisubharmonicOn_iff_forall_posSemidef_complexHessian hh).symm

/-- Pointwise quadratic-form criterion for $C^2$ plurisubharmonicity:
$h \colon \mathbb{C}^n \to \mathbb{R}$ is plurisubharmonic on $\mathbb{C}^n$ if and only if
$\sum_{j,k} \partial^2_{z_j \overline{z_k}} h(z)\,w_j \overline{w_k} \ge 0$ in `ℂ` for all
$z, w \in \mathbb{C}^n$. -/
theorem isPlurisubharmonicOn_iff_sum_mixedWirtinger_nonneg {h : (Fin n → ℂ) → ℝ}
    (hh : ContDiff ℝ 2 h) :
    Complex.IsPlurisubharmonicOn (fun z ↦ (h z : EReal)) Set.univ ↔
      ∀ z w : Fin n → ℂ,
        (0 : ℂ) ≤ ∑ j : Fin n, ∑ k : Fin n,
          mixedWirtinger (fun y ↦ (h y : ℂ)) j k z * w j * star (w k) := by
  rw [Complex.isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_univ hh.contDiffOn]
  have hsum_eq (z w : Fin n → ℂ) :
      (∑ j : Fin n, ∑ k : Fin n, mixedWirtinger (fun y ↦ (h y : ℂ)) j k z * w j * star (w k)) =
        TauCeti.leviForm h z w w :=
    (leviForm_eq_sum_complexHessian (hh.contDiffAt (x := z)) w).symm
  constructor
  · intro hpsh z w
    rw [hsum_eq z w, Complex.nonneg_iff]
    refine ⟨hpsh z (Set.mem_univ z) w, ?_⟩
    rw [TauCeti.leviForm_apply_self (hh.contDiffAt (x := z)) w]
    exact (Complex.ofReal_im _).symm
  · intro hsum z _ w
    have hnn := hsum z w; rw [hsum_eq z w, Complex.nonneg_iff] at hnn; exact hnn.1

/-- Entrywise product sum identity $\sum_{j,k} A_{j,k} B_{k,j} = \mathrm{Tr}(A B)$. -/
theorem sum_mul_eq_trace_mul (A B : Matrix (Fin n) (Fin n) ℂ) :
    (∑ j : Fin n, ∑ k : Fin n, A j k * B k j) = (A * B).trace := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]

/-- If $A, B \in M_n(\mathbb{C})$ are Hermitian positive semidefinite, then $\mathrm{Tr}(A B) \ge 0$
in `ℂ` (real and nonnegative). -/
theorem trace_mul_nonneg_of_posSemidef {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (0 : ℂ) ≤ (A * B).trace := by
  rw [← hB.trace_sqrt_mul_mul_sqrt A]
  have hsqrt_herm : (CFC.sqrt B).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
  have hsand : (CFC.sqrt B * A * CFC.sqrt B).PosSemidef := by
    simpa only [hsqrt_herm.eq] using hA.conjTranspose_mul_mul_same (CFC.sqrt B)
  exact hsand.trace_nonneg

/-- Nonnegativity of the real part of $\mathrm{Tr}(A B)$ for Hermitian positive semidefinite
matrices $A, B$. -/
theorem nonneg_re_trace_mul_of_posSemidef {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re :=
  (Complex.nonneg_iff.mp (trace_mul_nonneg_of_posSemidef hA hB)).1

theorem im_trace_mul_eq_zero_of_posSemidef {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (A * B).trace.im = 0 :=
  (Complex.nonneg_iff.mp (trace_mul_nonneg_of_posSemidef hA hB)).2.symm

theorem trace_mul_eq_ofReal_re_of_posSemidef {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A * B).trace = ((A * B).trace.re : ℂ) := by
  apply Complex.ext
  · simp
  · rw [Complex.ofReal_im]; exact im_trace_mul_eq_zero_of_posSemidef hA hB

end CircularAndWirtinger

end Papers.arxiv_2304_12970
