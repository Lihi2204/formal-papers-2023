module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Lexing Ying, "Solving
   high-dimensional Fokker-Planck equation with functional hierarchical tensor",
   arXiv:2312.07455, https://arxiv.org/abs/2312.07455. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2312_07455.Bipartition
public import Papers.arxiv_2312_07455.FokkerPlanck

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Ginzburg-Landau Potentials, Sine-Cosine Fourier Truncation, Sketch Families, and Correlations

Formalization of the continuum and discretized Ginzburg-Landau models, the real sine-cosine
Fourier basis and truncated spectral projection on $[-B, B]^d$, the Fourier-monomial and
renormalization-group coarse-grained sketch families, the two-point correlation function, and the
missing marginal denominator counterexample from Xun Tang and Lexing Ying, *Solving
high-dimensional Fokker-Planck equation with functional hierarchical tensor* (`arXiv:2312.07455`),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_07455.unitSquare2D`, `Papers.arxiv_2312_07455.glContinuousPotential2D`:
  continuum 2D Ginzburg-Landau potential, nonnegativity, $\mathbb{Z}_2$ reflection symmetry, ground
  states $x \equiv \pm 1$, and zero-field energy $1 / (4\lambda)$.
* `Papers.arxiv_2312_07455.fourierSinCosBasis`, `Papers.arxiv_2312_07455.fourierSignedFreq`,
  `Papers.arxiv_2312_07455.integral_fourierSinCosBasis_mul`,
  `Papers.arxiv_2312_07455.spectralCoeffTensor`, `Papers.arxiv_2312_07455.spectralTruncation`,
  `Papers.arxiv_2312_07455.integral_sub_functionalTensorEval_sq`:
  orthonormal sine-cosine Fourier basis on $[-B, B]$ and $L^2([-B, B]^d)$ Pythagorean error
  decomposition of $\mathcal{P}_q p^\star$.
* `Papers.arxiv_2312_07455.fourierMonomialSketch`, `Papers.arxiv_2312_07455.coarseGrainSketch`,
  `Papers.arxiv_2312_07455.coarseGrainSineSketch`:
  Fourier monomial and coarse-grained cluster sketch functions and their product-basis expansions.
* `Papers.arxiv_2312_07455.glGridPotential`, `Papers.arxiv_2312_07455.glPotential1D`,
  `Papers.arxiv_2312_07455.glPotential2D`, `Papers.arxiv_2312_07455.glPotential3D`,
  `Papers.arxiv_2312_07455.glDyadicGibbsFHT`, `Papers.arxiv_2312_07455.gl1DPaperBenchmark`,
  `Papers.arxiv_2312_07455.gl2DPaperBenchmark`, `Papers.arxiv_2312_07455.gl3DPaperBenchmark`:
  discretized 1D, 2D, and 3D Dirichlet Ginzburg-Landau potentials, quartic coercivity, Gibbs
  integrability, Fokker-Planck stationarity, and bit-interleaved FHT representations.
* `Papers.arxiv_2312_07455.twoPointCorr`, `Papers.arxiv_2312_07455.abs_twoPointCorr_le_one`,
  `Papers.arxiv_2312_07455.prefixMarginal_ne_seqConditionalDensity_witness`:
  two-point correlation Cauchy-Schwarz bound and sequential conditioning denominator witness.

## Source correspondence

* Section 1 (`\eqref{eqn: GL potential infinite}`, `\eqref{eqn: 2D GZ model}`):
  `unitSquare2D`, `glContinuousPotential2D`, `glPotential2D`.
* Section 3, Application II (`main.tex` line 398):
  `prefixMarginal_ne_seqConditionalDensity_witness`.
* Section 4 (`\eqref{eqn: spectral representation}`, `main.tex` lines 468-506):
  `fourierSinCosBasis`, `fourierSignedFreq`, `spectralCoeffTensor`, `spectralTruncation`,
  `integral_sub_functionalTensorEval_sq`, `fourierMonomialSketch`, `coarseGrainSketch`.
* Sections 4.1-4.3 (`\eqref{eqn: 1D GZ model}`-`\eqref{eqn: 3D GZ model}`, `main.tex` lines
  511-580): `glGridPotential`, `glPotential1D`, `glPotential2D`, `glPotential3D`,
  `glDyadicGibbsFHT`, `gl1DPaperBenchmark`, `gl2DPaperBenchmark`, `gl3DPaperBenchmark`,
  `twoPointCorr`.

## Formalization Notes

* Section 3, Application II (`main.tex` line 398): the displayed Dirac-delta expectation writes the
  joint prefix marginal `p_j(a_1, ..., a_{k-1}, x)` in place of the conditional density
  `p_j(a_1, ..., a_{k-1}, x) / p_j(a_1, ..., a_{k-1})`; see
  `prefixMarginal_ne_seqConditionalDensity_witness`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Real Interval

namespace Papers.arxiv_2312_07455

/-! ### 1. Continuum 2D Ginzburg-Landau Energy Functional -/

section ContinuumGinzburgLandau

/-- The closed two-dimensional unit square $[0, 1]^2 \subset \mathbb{R}^2$. -/
def unitSquare2D : Set (EuclideanSpace ℝ (Fin 2)) := {a | ∀ i : Fin 2, a i ∈ Set.Icc (0 : ℝ) 1}
/-- Definitional formula for `unitSquare2D`. -/
theorem unitSquare2D_def : unitSquare2D = {a | ∀ i : Fin 2, a i ∈ Set.Icc (0 : ℝ) 1} := rfl
/-- Membership characterization for `unitSquare2D`. -/
@[simp, grind =] theorem mem_unitSquare2D (a : EuclideanSpace ℝ (Fin 2)) :
    a ∈ unitSquare2D ↔ ∀ i : Fin 2, a i ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl
/-- Lebesgue volume of `unitSquare2D` equals `1`. -/
theorem volume_unitSquare2D : volume unitSquare2D = 1 := by
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  have he : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  let s : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1
  have hpre : e ⁻¹' s = unitSquare2D := by
    ext a; simp only [Set.mem_preimage, s, Set.mem_univ_pi, mem_unitSquare2D]; rfl
  have hs : MeasurableSet s := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  rw [← hpre, he.measure_preimage hs.nullMeasurableSet]
  change (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) s = 1
  rw [Measure.pi_pi]; simp [Real.volume_Icc]

/-- Continuum two-dimensional Ginzburg-Landau potential functional
$V(x) = \frac{\lambda}{2} \int_{[0, 1]^2} \|\nabla x(a)\|^2 \, da +
\frac{1}{4\lambda} \int_{[0, 1]^2} (1 - x(a)^2)^2 \, da$. -/
def glContinuousPotential2D (lam : ℝ) (x : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  (lam / 2) * (∫ a in unitSquare2D, ‖ProbabilityTheory.eucGrad x a‖ ^ 2) +
    (1 / (4 * lam)) * (∫ a in unitSquare2D, (1 - (x a) ^ 2) ^ 2)
/-- Definitional formula for `glContinuousPotential2D`. -/
theorem glContinuousPotential2D_def (lam : ℝ) :
    glContinuousPotential2D lam = fun x ↦
      (lam / 2) * (∫ a in unitSquare2D, ‖ProbabilityTheory.eucGrad x a‖ ^ 2) +
        (1 / (4 * lam)) * (∫ a in unitSquare2D, (1 - (x a) ^ 2) ^ 2) := rfl
/-- Evaluation formula for `glContinuousPotential2D`. -/
@[simp, grind =] theorem glContinuousPotential2D_apply (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin 2) → ℝ) :
    glContinuousPotential2D lam x =
      (lam / 2) * (∫ a in unitSquare2D, ‖ProbabilityTheory.eucGrad x a‖ ^ 2) +
        (1 / (4 * lam)) * (∫ a in unitSquare2D, (1 - (x a) ^ 2) ^ 2) := rfl
/-- Nonnegativity of `glContinuousPotential2D` for positive coupling `0 < lam`. -/
theorem glContinuousPotential2D_nonneg {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin 2) → ℝ) : 0 ≤ glContinuousPotential2D lam x := by
  rw [glContinuousPotential2D_apply]
  have h₁ : 0 ≤ ∫ a in unitSquare2D, ‖eucGrad x a‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have h₂ : 0 ≤ ∫ a in unitSquare2D, (1 - (x a) ^ 2) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  positivity
/-- Exact $\mathbb{Z}_2$ reflection symmetry $V(-x) = V(x)$ of `glContinuousPotential2D`. -/
theorem glContinuousPotential2D_neg (lam : ℝ) (x : EuclideanSpace ℝ (Fin 2) → ℝ) :
    glContinuousPotential2D lam (fun a ↦ -x a) = glContinuousPotential2D lam x := by
  rw [glContinuousPotential2D_apply, glContinuousPotential2D_apply]
  have hgrad : (fun a ↦ ‖eucGrad (fun b ↦ -x b) a‖ ^ 2) = fun a ↦ ‖eucGrad x a‖ ^ 2 := by
    ext a; rw [norm_eucGrad, norm_eucGrad]
    change ‖fderiv ℝ (-x) a‖ ^ 2 = ‖fderiv ℝ x a‖ ^ 2; rw [fderiv_neg, norm_neg]
  have hpot : (fun a ↦ (1 - (-x a) ^ 2) ^ 2) = fun a ↦ (1 - (x a) ^ 2) ^ 2 := by ext a; ring
  rw [hgrad, hpot]
/-- Zero Ginzburg-Landau energy at the constant ground state $x \equiv 1$. -/
theorem glContinuousPotential2D_const_one (lam : ℝ) :
    glContinuousPotential2D lam (fun _ ↦ 1) = 0 := by simp [glContinuousPotential2D_apply]
/-- Zero Ginzburg-Landau energy at the reflected constant ground state $x \equiv -1$. -/
theorem glContinuousPotential2D_const_neg_one (lam : ℝ) :
    glContinuousPotential2D lam (fun _ ↦ -1) = 0 :=
  (glContinuousPotential2D_neg lam (fun _ ↦ 1)).trans (glContinuousPotential2D_const_one lam)
/-- Exact energy $1 / (4\lambda)$ at the zero field $x \equiv 0$. -/
theorem glContinuousPotential2D_zero_eq (lam : ℝ) :
    glContinuousPotential2D lam (fun _ ↦ 0) = 1 / (4 * lam) := by
  rw [glContinuousPotential2D_apply]
  simp only [eucGrad_const, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    integral_zero, mul_zero, sub_zero, one_pow, zero_add]
  rw [setIntegral_const, Measure.real_def, volume_unitSquare2D, ENNReal.toReal_one, smul_eq_mul]
  ring
/-- Strict positivity of `glContinuousPotential2D` at the unstable zero state for `0 < lam`. -/
theorem glContinuousPotential2D_zero_pos {lam : ℝ} (hlam : 0 < lam) :
    0 < glContinuousPotential2D lam (fun _ ↦ 0) := by
  rw [glContinuousPotential2D_zero_eq]; positivity

end ContinuumGinzburgLandau

/-! ### 2. Real Sine-Cosine Fourier Basis on `[-B, B]` and Spectral Projection -/

section FourierSpectralProjection

/-- Real sine-cosine Fourier basis of size `2 * q + 1` on `[-B, B]`:
index `0` is `(2 * B)⁻¹.sqrt`, indices `1 .. q` are `B⁻¹.sqrt * sin(k π t / B)`, and indices
`q + 1 .. 2q` are `B⁻¹.sqrt * cos(k π t / B)`. -/
def fourierSinCosBasis (B : ℝ) (q : ℕ) (i : Fin (2 * q + 1)) (t : ℝ) : ℝ :=
  if i.1 = 0 then ((2 * B)⁻¹).sqrt
  else if i.1 ≤ q then B⁻¹.sqrt * Real.sin ((i.1 : ℝ) * Real.pi * t / B)
  else B⁻¹.sqrt * Real.cos (((i.1 - q : ℕ) : ℝ) * Real.pi * t / B)
/-- Definitional formula for `fourierSinCosBasis`. -/
theorem fourierSinCosBasis_def (B : ℝ) (q : ℕ) (i : Fin (2 * q + 1)) (t : ℝ) :
    fourierSinCosBasis B q i t =
      if i.1 = 0 then ((2 * B)⁻¹).sqrt
      else if i.1 ≤ q then B⁻¹.sqrt * Real.sin ((i.1 : ℝ) * Real.pi * t / B)
      else B⁻¹.sqrt * Real.cos (((i.1 - q : ℕ) : ℝ) * Real.pi * t / B) := rfl
/-- Evaluation of the constant `0`-mode of `fourierSinCosBasis`. -/
@[simp, grind =] theorem fourierSinCosBasis_zero (B : ℝ) (q : ℕ) (t : ℝ) :
    fourierSinCosBasis B q 0 t = ((2 * B)⁻¹).sqrt := by simp [fourierSinCosBasis_def]
/-- Evaluation of the `k`-th sine mode (`1 ≤ k ≤ q`) of `fourierSinCosBasis`. -/
theorem fourierSinCosBasis_sin (B : ℝ) (q : ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hkq : k ≤ q) (t : ℝ) :
    fourierSinCosBasis B q ⟨k, by omega⟩ t = B⁻¹.sqrt * Real.sin ((k : ℝ) * Real.pi * t / B) := by
  rw [fourierSinCosBasis_def]; simp only [ite_eq_right (show k ≠ 0 by omega), ite_eq_left hkq]
/-- Evaluation of the `k`-th cosine mode (`1 ≤ k ≤ q`) of `fourierSinCosBasis`. -/
theorem fourierSinCosBasis_cos (B : ℝ) (q : ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hkq : k ≤ q) (t : ℝ) :
    fourierSinCosBasis B q ⟨q + k, by omega⟩ t =
      B⁻¹.sqrt * Real.cos ((k : ℝ) * Real.pi * t / B) := by
  rw [fourierSinCosBasis_def]
  simp only [ite_eq_right (show q + k ≠ 0 by omega), ite_eq_right (show ¬ (q + k ≤ q) by omega),
    Nat.add_sub_cancel_left]

/-- Signed integer frequency in `{-q, ..., q}` associated to basis index `i : Fin (2 * q + 1)`. -/
def fourierSignedFreq (q : ℕ) (i : Fin (2 * q + 1)) : ℤ :=
  if i.1 = 0 then 0 else if i.1 ≤ q then (i.1 : ℤ) else -((i.1 - q : ℕ) : ℤ)
/-- Definitional formula for `fourierSignedFreq`. -/
theorem fourierSignedFreq_def (q : ℕ) (i : Fin (2 * q + 1)) :
    fourierSignedFreq q i =
      if i.1 = 0 then 0 else if i.1 ≤ q then (i.1 : ℤ) else -((i.1 - q : ℕ) : ℤ) := rfl
/-- The constant mode `0` has signed frequency `0`. -/
@[simp, grind =] theorem fourierSignedFreq_zero (q : ℕ) : fourierSignedFreq q 0 = 0 := by
  simp [fourierSignedFreq_def]
/-- Every `fourierSignedFreq q i` lies in `Finset.Icc (-(q : ℤ)) q`. -/
theorem mem_Icc_fourierSignedFreq (q : ℕ) (i : Fin (2 * q + 1)) :
    fourierSignedFreq q i ∈ Finset.Icc (-(q : ℤ)) q := by
  rw [Finset.mem_Icc, fourierSignedFreq_def]; have hi := i.2; split_ifs <;> omega
/-- Absolute-value bound `(fourierSignedFreq q i).natAbs ≤ q`. -/
theorem natAbs_fourierSignedFreq_le (q : ℕ) (i : Fin (2 * q + 1)) :
    (fourierSignedFreq q i).natAbs ≤ q := by
  have hm := Finset.mem_Icc.mp (mem_Icc_fourierSignedFreq q i); omega

/-- Raw natural-number index associated to a signed frequency `z : ℤ`. -/
def fourierFreqInvNat (q : ℕ) (z : ℤ) : ℕ :=
  if z = 0 then 0 else if 0 < z then z.toNat else q + (-z).toNat
/-- Inverse frequency-to-index map sending `m ∈ [-q, q]` to `Fin (2 * q + 1)`. -/
def fourierFreqInv (q : ℕ) (m : Finset.Icc (-(q : ℤ)) q) : Fin (2 * q + 1) :=
  ⟨fourierFreqInvNat q m.1, by
    have hz := Finset.mem_Icc.mp m.2; unfold fourierFreqInvNat; split_ifs <;> omega⟩
/-- Explicit equivalence between `Fin (2 * q + 1)` and `Finset.Icc (-(q : ℤ)) q`. -/
def fourierSignedFreqEquiv (q : ℕ) : Fin (2 * q + 1) ≃ Finset.Icc (-(q : ℤ)) q where
  toFun i := ⟨fourierSignedFreq q i, mem_Icc_fourierSignedFreq q i⟩
  invFun := fourierFreqInv q
  left_inv i := by
    ext; have hi := i.2; dsimp only [fourierFreqInv, fourierFreqInvNat]
    rw [fourierSignedFreq_def]; split_ifs <;> omega
  right_inv m := by
    ext; have hm := Finset.mem_Icc.mp m.2; dsimp only [fourierFreqInv]
    rw [fourierSignedFreq_def]; dsimp only [fourierFreqInvNat]; split_ifs <;> omega
/-- `fourierSignedFreq q` maps `Fin (2 * q + 1)` bijectively onto `Finset.Icc (-(q : ℤ)) q`. -/
theorem bijective_fourierSignedFreq (q : ℕ) :
    Function.Bijective (fun i : Fin (2 * q + 1) ↦
      (⟨fourierSignedFreq q i, mem_Icc_fourierSignedFreq q i⟩ : Finset.Icc (-(q : ℤ)) q)) :=
  (fourierSignedFreqEquiv q).bijective
/-- Image of `Finset.univ` under `fourierSignedFreq q` equals `Finset.Icc (-(q : ℤ)) q`. -/
@[simp] theorem image_fourierSignedFreq (q : ℕ) :
    Finset.univ.image (fourierSignedFreq q) = Finset.Icc (-(q : ℤ)) q := by
  ext m; rw [Finset.mem_image]
  refine ⟨fun ⟨i, _, hm⟩ ↦ hm ▸ mem_Icc_fourierSignedFreq q i, fun hm ↦ ?_⟩
  refine ⟨(fourierSignedFreqEquiv q).symm ⟨m, hm⟩, Finset.mem_univ _, ?_⟩
  exact congrArg Subtype.val ((fourierSignedFreqEquiv q).apply_symm_apply ⟨m, hm⟩)

/-- Restricted Lebesgue measure on the one-dimensional interval `[-B, B]`. -/
def boxMeasure1D (B : ℝ) : Measure ℝ := volume.restrict (Set.Icc (-B) B)
/-- Definitional formula for `boxMeasure1D`. -/
theorem boxMeasure1D_def (B : ℝ) : boxMeasure1D B = volume.restrict (Set.Icc (-B) B) := rfl
/-- Product Lebesgue measure on the `d`-dimensional hypercube `[-B, B]^d`. -/
def boxMeasure (d : ℕ) (B : ℝ) : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ boxMeasure1D B
/-- Definitional formula for `boxMeasure`. -/
theorem boxMeasure_def (d : ℕ) (B : ℝ) :
    boxMeasure d B = Measure.pi fun _ : Fin d ↦ boxMeasure1D B := rfl
/-- `boxMeasure1D B` is a finite measure for every `B : ℝ`. -/
instance instIsFiniteMeasureBoxMeasure1D (B : ℝ) : IsFiniteMeasure (boxMeasure1D B) := by
  rw [boxMeasure1D_def]; infer_instance
/-- `boxMeasure d B` is a finite measure for every `d : ℕ` and `B : ℝ`. -/
instance instIsFiniteMeasureBoxMeasure (d : ℕ) (B : ℝ) : IsFiniteMeasure (boxMeasure d B) := by
  rw [boxMeasure_def]; infer_instance

/-- Continuity of each univariate Fourier basis function `fourierSinCosBasis B q i`. -/
theorem continuous_fourierSinCosBasis (B : ℝ) (q : ℕ) (i : Fin (2 * q + 1)) :
    Continuous (fourierSinCosBasis B q i) := by
  unfold fourierSinCosBasis; split_ifs <;> fun_prop
private lemma norm_fourierSinCosBasis_le (B : ℝ) (q : ℕ) (i : Fin (2 * q + 1)) (t : ℝ) :
    ‖fourierSinCosBasis B q i t‖ ≤ max ((2 * B)⁻¹).sqrt B⁻¹.sqrt := by
  rw [fourierSinCosBasis_def]; split_ifs
  · rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]; exact le_max_left _ _
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)).trans
      (le_max_right _ _)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)).trans
      (le_max_right _ _)
/-- Every univariate basis function `fourierSinCosBasis B q i` belongs to `L^2([-B, B])`. -/
theorem memLp_fourierSinCosBasis (B : ℝ) (q : ℕ) (i : Fin (2 * q + 1)) :
    MemLp (fourierSinCosBasis B q i) 2 (boxMeasure1D B) :=
  MemLp.of_bound (continuous_fourierSinCosBasis B q i).aestronglyMeasurable
    (max ((2 * B)⁻¹).sqrt B⁻¹.sqrt)
    (Filter.Eventually.of_forall (norm_fourierSinCosBasis_le B q i))

private lemma integral_boxMeasure1D_eq_intervalIntegral {B : ℝ} (hB : 0 ≤ B) {f : ℝ → ℝ} :
    ∫ t, f t ∂(boxMeasure1D B) = ∫ t in (-B)..B, f t := by
  rw [boxMeasure1D_def, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by linarith)]
private lemma intervalIntegral_odd {B : ℝ} {f : ℝ → ℝ} (hf : ∀ t, f (-t) = -f t) :
    ∫ t in (-B)..B, f t = 0 := by
  have h1 : ∫ t in (-B)..B, f (-t) = ∫ t in (-B)..B, f t := by
    simp [intervalIntegral.integral_comp_neg]
  have h2 : (∫ t in (-B)..B, f (-t)) = -∫ t in (-B)..B, f t := by
    simp_rw [hf, intervalIntegral.integral_neg]
  linarith
private lemma intervalIntegral_cos_int_freq {B : ℝ} (hB : 0 < B) (m : ℤ) :
    ∫ t in (-B)..B, Real.cos ((m : ℝ) * Real.pi * t / B) = if m = 0 then 2 * B else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, zero_mul, zero_div, Real.cos_zero, ↓reduceIte,
      intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
  · rw [ite_eq_right hm]
    let c : ℝ := (m : ℝ) * Real.pi / B
    have hc : c ≠ 0 := div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hm) Real.pi_ne_zero) hB.ne'
    have hcongr : (fun t : ℝ ↦ Real.cos ((m : ℝ) * Real.pi * t / B)) =
        fun t ↦ Real.cos (c * t) := by ext t; dsimp [c]; ring_nf
    rw [hcongr]
    have hderiv : ∀ t ∈ Set.uIcc (-B) B,
        HasDerivAt (fun s : ℝ ↦ Real.sin (c * s) / c) (Real.cos (c * t)) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
        simpa using (hasDerivAt_id t).const_mul c
      have h2 := HasDerivAt.comp t (Real.hasDerivAt_sin (c * t)) h1
      change HasDerivAt (fun s : ℝ ↦ Real.sin (c * s)) (Real.cos (c * t) * c) t at h2
      simpa [mul_div_cancel_right₀ _ hc] using h2.div_const c
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    have hcB : c * B = (m : ℝ) * Real.pi := by dsimp [c]; field_simp [hB.ne']
    rw [hcB, show c * (-B) = -((m : ℝ) * Real.pi) by rw [mul_neg, hcB], Real.sin_neg,
      Real.sin_int_mul_pi]; simp
private lemma sin_mul_sin_eq (a b : ℝ) :
    Real.sin a * Real.sin b = (Real.cos (a - b) - Real.cos (a + b)) / 2 := by
  linarith [Real.cos_sub a b, Real.cos_add a b]
private lemma cos_mul_cos_eq (a b : ℝ) :
    Real.cos a * Real.cos b = (Real.cos (a - b) + Real.cos (a + b)) / 2 := by
  linarith [Real.cos_sub a b, Real.cos_add a b]
private lemma intervalIntegral_cos_pm {B : ℝ} (hB : 0 < B) {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k)
    (sgn : ℝ) :
    ∫ t in (-B)..B, (B⁻¹ / 2) *
        (Real.cos (((j : ℝ) - (k : ℝ)) * Real.pi * t / B) +
          sgn * Real.cos (((j : ℝ) + (k : ℝ)) * Real.pi * t / B)) =
      if j = k then 1 else 0 := by
  let m1 : ℤ := (j : ℤ) - (k : ℤ)
  let m2 : ℤ := (j : ℤ) + (k : ℤ)
  let f1 : ℝ → ℝ := fun t ↦ Real.cos ((m1 : ℝ) * Real.pi * t / B)
  let f2 : ℝ → ℝ := fun t ↦ sgn * Real.cos ((m2 : ℝ) * Real.pi * t / B)
  have hf1 : IntervalIntegrable f1 volume (-B) B :=
    (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const B)).intervalIntegrable
      _ _
  have hf2 : IntervalIntegrable f2 volume (-B) B :=
    (continuous_const.mul (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).div_const B))).intervalIntegrable _ _
  have heq : (fun t ↦ (B⁻¹ / 2) * (Real.cos (((j : ℝ) - (k : ℝ)) * Real.pi * t / B) +
        sgn * Real.cos (((j : ℝ) + (k : ℝ)) * Real.pi * t / B))) =
      fun t ↦ (B⁻¹ / 2) * (f1 t + f2 t) := by
    ext t; dsimp [f1, f2, m1, m2]; push_cast; rfl
  rw [heq, intervalIntegral.integral_const_mul, intervalIntegral.integral_add hf1 hf2]
  change (B⁻¹ / 2) * ((∫ t in (-B)..B, Real.cos ((m1 : ℝ) * Real.pi * t / B)) +
    ∫ t in (-B)..B, sgn * Real.cos ((m2 : ℝ) * Real.pi * t / B)) = _
  rw [intervalIntegral.integral_const_mul, intervalIntegral_cos_int_freq hB m1,
    intervalIntegral_cos_int_freq hB m2, ite_eq_right (show m2 ≠ 0 by omega), mul_zero, add_zero]
  by_cases hjk : j = k
  · subst hjk; simp [m1]; field_simp [hB.ne']
  · simp [hjk, show m1 ≠ 0 by omega]
private lemma integral_fourierZero_mul_ne {B : ℝ} (hB : 0 < B) (q : ℕ) {j : Fin (2 * q + 1)}
    (hj0 : j.1 ≠ 0) :
    ∫ t in (-B)..B, fourierSinCosBasis B q 0 t * fourierSinCosBasis B q j t = 0 := by
  by_cases hjq : j.1 ≤ q
  · refine intervalIntegral_odd fun t ↦ ?_
    simp only [fourierSinCosBasis_def, Fin.val_zero, ↓reduceIte, hj0, hjq, mul_neg, neg_div,
      Real.sin_neg]
  · have hfn : (fun t ↦ fourierSinCosBasis B q 0 t * fourierSinCosBasis B q j t) =
        fun t ↦ (((2 * B)⁻¹).sqrt * B⁻¹.sqrt) *
          Real.cos ((((j.1 - q : ℕ) : ℤ) : ℝ) * Real.pi * t / B) := by
      ext t; simp only [fourierSinCosBasis_def, Fin.val_zero, ↓reduceIte, hj0, hjq]
      push_cast; ring
    rw [hfn, intervalIntegral.integral_const_mul, intervalIntegral_cos_int_freq hB,
      ite_eq_right (by omega), mul_zero]

/-- Genuine $L^2([-B, B])$ orthonormality of `fourierSinCosBasis B q` (`0 < B`). -/
theorem integral_fourierSinCosBasis_mul {B : ℝ} (hB : 0 < B) (q : ℕ)
    (i j : Fin (2 * q + 1)) :
    ∫ t, fourierSinCosBasis B q i t * fourierSinCosBasis B q j t ∂(boxMeasure1D B) =
      if i = j then 1 else 0 := by
  rw [integral_boxMeasure1D_eq_intervalIntegral hB.le]
  have hBinv : 0 ≤ B⁻¹ := by positivity
  by_cases hi0 : i.1 = 0
  · have hi_eq : i = 0 := Fin.ext hi0; subst hi_eq
    by_cases hj0 : j.1 = 0
    · have hj_eq : j = 0 := Fin.ext hj0; subst hj_eq
      simp only [↓reduceIte, fourierSinCosBasis_zero, intervalIntegral.integral_const, smul_eq_mul,
        Real.mul_self_sqrt (by positivity : 0 ≤ (2 * B)⁻¹)]
      field_simp [hB.ne']; ring
    · rw [ite_eq_right (fun h : (0 : Fin (2 * q + 1)) = j ↦ hj0 (congrArg Fin.val h).symm)]
      exact integral_fourierZero_mul_ne hB q hj0
  · by_cases hj0 : j.1 = 0
    · have hj_eq : j = 0 := Fin.ext hj0; subst hj_eq
      rw [ite_eq_right (fun h : i = 0 ↦ hi0 (congrArg Fin.val h))]
      simpa only [mul_comm] using integral_fourierZero_mul_ne hB q hi0
    · by_cases hiq : i.1 ≤ q
      · by_cases hjq : j.1 ≤ q
        · have hfn : (fun t ↦ fourierSinCosBasis B q i t * fourierSinCosBasis B q j t) =
              fun t ↦ (B⁻¹ / 2) *
                (Real.cos (((i.1 : ℝ) - (j.1 : ℝ)) * Real.pi * t / B) +
                  (-1) * Real.cos (((i.1 : ℝ) + (j.1 : ℝ)) * Real.pi * t / B)) := by
            ext t; simp only [fourierSinCosBasis_def, hi0, hiq, hj0, hjq, ↓reduceIte]
            calc _ = (B⁻¹.sqrt * B⁻¹.sqrt) * (Real.sin ((i.1 : ℝ) * Real.pi * t / B) *
                    Real.sin ((j.1 : ℝ) * Real.pi * t / B)) := by ring
              _ = _ := by
                rw [Real.mul_self_sqrt hBinv, sin_mul_sin_eq,
                  show (i.1 : ℝ) * Real.pi * t / B - (j.1 : ℝ) * Real.pi * t / B =
                    ((i.1 : ℝ) - (j.1 : ℝ)) * Real.pi * t / B by ring,
                  show (i.1 : ℝ) * Real.pi * t / B + (j.1 : ℝ) * Real.pi * t / B =
                    ((i.1 : ℝ) + (j.1 : ℝ)) * Real.pi * t / B by ring]; ring
          rw [hfn, intervalIntegral_cos_pm hB (by omega) (by omega) (-1)]; simp [Fin.ext_iff]
        · rw [ite_eq_right (fun h : i = j ↦ hjq (h ▸ hiq))]
          refine intervalIntegral_odd fun t ↦ ?_
          simp only [fourierSinCosBasis_def, hi0, hiq, hj0, hjq, ↓reduceIte, mul_neg, neg_mul,
            neg_div, Real.sin_neg, Real.cos_neg]
      · by_cases hjq : j.1 ≤ q
        · rw [ite_eq_right (fun h : i = j ↦ hiq (h.symm ▸ hjq))]
          refine intervalIntegral_odd fun t ↦ ?_
          simp only [fourierSinCosBasis_def, hi0, hiq, hj0, hjq, ↓reduceIte, mul_neg, neg_div,
            Real.sin_neg, Real.cos_neg]
        · let ki : ℕ := i.1 - q
          let kj : ℕ := j.1 - q
          have hfn : (fun t ↦ fourierSinCosBasis B q i t * fourierSinCosBasis B q j t) =
              fun t ↦ (B⁻¹ / 2) *
                (Real.cos (((ki : ℝ) - (kj : ℝ)) * Real.pi * t / B) +
                  1 * Real.cos (((ki : ℝ) + (kj : ℝ)) * Real.pi * t / B)) := by
            ext t; simp only [fourierSinCosBasis_def, hi0, hiq, hj0, hjq, ↓reduceIte, ki, kj]
            calc _ = (B⁻¹.sqrt * B⁻¹.sqrt) * (Real.cos ((ki : ℝ) * Real.pi * t / B) *
                    Real.cos ((kj : ℝ) * Real.pi * t / B)) := by ring
              _ = _ := by
                rw [Real.mul_self_sqrt hBinv, cos_mul_cos_eq,
                  show (ki : ℝ) * Real.pi * t / B - (kj : ℝ) * Real.pi * t / B =
                    ((ki : ℝ) - (kj : ℝ)) * Real.pi * t / B by ring,
                  show (ki : ℝ) * Real.pi * t / B + (kj : ℝ) * Real.pi * t / B =
                    ((ki : ℝ) + (kj : ℝ)) * Real.pi * t / B by ring]; ring
          rw [hfn, intervalIntegral_cos_pm hB (by omega) (by omega) 1]
          by_cases hij : i = j
          · subst hij; simp [ki, kj]
          · simp [hij, show ki ≠ kj by intro h; exact hij (Fin.ext (by omega))]

/-- Every multidimensional Fourier product mode belongs to `L^2([-B, B]^d)`. -/
theorem memLp_tensorBasisProd_fourierSinCosBasis {d : ℕ} (B : ℝ) (q : ℕ)
    (I : Fin d → Fin (2 * q + 1)) :
    MemLp (tensorBasisProd (fourierSinCosBasis B q) I) 2 (boxMeasure d B) := by
  have hcont : Continuous (tensorBasisProd (fourierSinCosBasis B q) I) := by
    rw [show tensorBasisProd (fourierSinCosBasis B q) I =
        fun x : Fin d → ℝ ↦ ∏ j : Fin d, fourierSinCosBasis B q (I j) (x j) from
      funext (tensorBasisProd_def _ I)]
    have hc : ∀ j : Fin d, Continuous (fun x : Fin d → ℝ ↦ fourierSinCosBasis B q (I j) (x j)) :=
      fun j ↦ (continuous_fourierSinCosBasis B q (I j)).comp (continuous_apply j)
    fun_prop
  refine MemLp.of_bound hcont.aestronglyMeasurable
    ((max ((2 * B)⁻¹).sqrt B⁻¹.sqrt) ^ d) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [tensorBasisProd_apply, Real.norm_eq_abs, Finset.abs_prod]
  calc ∏ j : Fin d, |fourierSinCosBasis B q (I j) (x j)|
      ≤ ∏ _j : Fin d, max ((2 * B)⁻¹).sqrt B⁻¹.sqrt := by
        gcongr with j; simpa [Real.norm_eq_abs] using norm_fourierSinCosBasis_le B q (I j) (x j)
    _ = (max ((2 * B)⁻¹).sqrt B⁻¹.sqrt) ^ d := by simp
/-- Every Fourier functional tensor belongs to `L^2([-B, B]^d)`. -/
theorem memLp_functionalTensorEval_fourierSinCosBasis {d : ℕ} (B : ℝ) (q : ℕ)
    (C : (Fin d → Fin (2 * q + 1)) → ℝ) :
    MemLp (functionalTensorEval (fourierSinCosBasis B q) C) 2 (boxMeasure d B) := by
  rw [show functionalTensorEval (fourierSinCosBasis B q) C =
      fun x ↦ ∑ I : Fin d → Fin (2 * q + 1), C I * tensorBasisProd (fourierSinCosBasis B q) I x from
    funext (functionalTensorEval_def _ C)]
  have hsum : ∀ s : Finset (Fin d → Fin (2 * q + 1)),
      MemLp (fun x ↦ ∑ I ∈ s, C I * tensorBasisProd (fourierSinCosBasis B q) I x) 2
        (boxMeasure d B) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert I s hI ih =>
      have hadd : (fun x ↦ ∑ J ∈ insert I s,
            C J * tensorBasisProd (fourierSinCosBasis B q) J x) =
          (fun x ↦ C I * tensorBasisProd (fourierSinCosBasis B q) I x) +
            (fun x ↦ ∑ J ∈ s, C J * tensorBasisProd (fourierSinCosBasis B q) J x) := by
        ext x; rw [Finset.sum_insert hI, Pi.add_apply]
      rw [hadd]; exact ((memLp_tensorBasisProd_fourierSinCosBasis B q I).const_mul (C I)).add ih
  exact hsum Finset.univ
/-- Multidimensional $L^2([-B, B]^d)$ orthonormality of product modes over
`fourierSinCosBasis B q`. -/
theorem integral_tensorBasisProd_fourierSinCosBasis_mul {d : ℕ} {B : ℝ} (hB : 0 < B) (q : ℕ)
    (I J : Fin d → Fin (2 * q + 1)) :
    ∫ x, tensorBasisProd (fourierSinCosBasis B q) I x *
        tensorBasisProd (fourierSinCosBasis B q) J x ∂(boxMeasure d B) =
      if I = J then 1 else 0 := by
  rw [boxMeasure_def]; exact integral_tensorBasisProd_mul (integral_fourierSinCosBasis_mul hB q) I J

/-- Truncated Fourier coefficient tensor
$C^\star_I = \langle p^\star, \Psi_I \rangle_{L^2([-B, B]^d)}$ on `[-B, B]^d`. -/
def spectralCoeffTensor {d : ℕ} (B : ℝ) (q : ℕ) (pStar : (Fin d → ℝ) → ℝ)
    (I : Fin d → Fin (2 * q + 1)) : ℝ :=
  ∫ x, pStar x * tensorBasisProd (fourierSinCosBasis B q) I x ∂(boxMeasure d B)
/-- Definitional formula for `spectralCoeffTensor`. -/
theorem spectralCoeffTensor_def {d : ℕ} (B : ℝ) (q : ℕ) (pStar : (Fin d → ℝ) → ℝ) :
    spectralCoeffTensor B q pStar = fun I ↦
      ∫ x, pStar x * tensorBasisProd (fourierSinCosBasis B q) I x ∂(boxMeasure d B) := rfl
/-- Evaluation formula for `spectralCoeffTensor`. -/
@[simp, grind =] theorem spectralCoeffTensor_apply {d : ℕ} (B : ℝ) (q : ℕ) (pStar : (Fin d → ℝ) → ℝ)
    (I : Fin d → Fin (2 * q + 1)) :
    spectralCoeffTensor B q pStar I =
      ∫ x, pStar x * tensorBasisProd (fourierSinCosBasis B q) I x ∂(boxMeasure d B) := rfl
/-- Degree-`q` Fourier spectral projection $\mathcal{P}_q p^\star$ on `[-B, B]^d`. -/
def spectralTruncation {d : ℕ} (B : ℝ) (q : ℕ) (pStar : (Fin d → ℝ) → ℝ) : (Fin d → ℝ) → ℝ :=
  functionalTensorEval (fourierSinCosBasis B q) (spectralCoeffTensor B q pStar)
/-- Definitional formula for `spectralTruncation`. -/
theorem spectralTruncation_def {d : ℕ} (B : ℝ) (q : ℕ) (pStar : (Fin d → ℝ) → ℝ) :
    spectralTruncation B q pStar =
      functionalTensorEval (fourierSinCosBasis B q) (spectralCoeffTensor B q pStar) := rfl
/-- Pointwise evaluation formula for `spectralTruncation`. -/
@[simp, grind =] theorem spectralTruncation_apply {d : ℕ} (B : ℝ) (q : ℕ) (pStar : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) :
    spectralTruncation B q pStar x =
      functionalTensorEval (fourierSinCosBasis B q) (spectralCoeffTensor B q pStar) x := rfl

/-- Exact coefficient recovery on any degree-`q` Fourier functional tensor (`0 < B`). -/
@[simp] theorem spectralCoeffTensor_functionalTensorEval {d : ℕ} {B : ℝ} (hB : 0 < B) (q : ℕ)
    (C : (Fin d → Fin (2 * q + 1)) → ℝ) :
    spectralCoeffTensor B q (functionalTensorEval (fourierSinCosBasis B q) C) = C := by
  ext I; rw [spectralCoeffTensor_apply]
  let δI : (Fin d → Fin (2 * q + 1)) → ℝ := fun J ↦ if J = I then 1 else 0
  have hbasis : ∀ x, tensorBasisProd (fourierSinCosBasis B q) I x =
      functionalTensorEval (fourierSinCosBasis B q) δI x := fun x ↦ by
    rw [functionalTensorEval_def]; simp [δI]
  simp_rw [hbasis]
  rw [boxMeasure_def, integral_functionalTensorEval_mul (memLp_fourierSinCosBasis B q)
    (integral_fourierSinCosBasis_mul hB q)]
  simp [δI]
/-- `spectralTruncation B q` fixes every degree-`q` Fourier functional tensor (`0 < B`). -/
@[simp] theorem spectralTruncation_functionalTensorEval {d : ℕ} {B : ℝ} (hB : 0 < B) (q : ℕ)
    (C : (Fin d → Fin (2 * q + 1)) → ℝ) :
    spectralTruncation B q (functionalTensorEval (fourierSinCosBasis B q) C) =
      functionalTensorEval (fourierSinCosBasis B q) C := by
  rw [spectralTruncation_def, spectralCoeffTensor_functionalTensorEval hB q C]
/-- Idempotence $\mathcal{P}_q (\mathcal{P}_q p^\star) = \mathcal{P}_q p^\star$ (`0 < B`). -/
@[simp] theorem spectralTruncation_idem {d : ℕ} {B : ℝ} (hB : 0 < B) (q : ℕ)
    (pStar : (Fin d → ℝ) → ℝ) :
    spectralTruncation B q (spectralTruncation B q pStar) = spectralTruncation B q pStar :=
  spectralTruncation_functionalTensorEval hB q (spectralCoeffTensor B q pStar)

/-- Orthogonality of `pStar - spectralTruncation B q pStar` to every Fourier product mode. -/
theorem integral_sub_spectralTruncation_mul_tensorBasisProd {d : ℕ} {B : ℝ} (hB : 0 < B) (q : ℕ)
    {pStar : (Fin d → ℝ) → ℝ} (hp : MemLp pStar 2 (boxMeasure d B))
    (I : Fin d → Fin (2 * q + 1)) :
    ∫ x, (pStar x - spectralTruncation B q pStar x) *
        tensorBasisProd (fourierSinCosBasis B q) I x ∂(boxMeasure d B) = 0 := by
  have hbas := memLp_tensorBasisProd_fourierSinCosBasis B q I
  have htrunc := memLp_functionalTensorEval_fourierSinCosBasis B q (spectralCoeffTensor B q pStar)
  have hi1 : Integrable (fun x ↦ pStar x * tensorBasisProd (fourierSinCosBasis B q) I x)
      (boxMeasure d B) := hp.integrable_mul hbas
  have hi2 : Integrable (fun x ↦ functionalTensorEval (fourierSinCosBasis B q)
      (spectralCoeffTensor B q pStar) x * tensorBasisProd (fourierSinCosBasis B q) I x)
      (boxMeasure d B) := htrunc.integrable_mul hbas
  simp_rw [sub_mul, spectralTruncation_apply]
  rw [integral_sub hi1 hi2, ← spectralCoeffTensor_apply, ← spectralCoeffTensor_apply,
    spectralCoeffTensor_functionalTensorEval hB q, sub_self]
/-- Orthogonality of `pStar - spectralTruncation B q pStar` to all degree-`q` functional tensors. -/
theorem integral_sub_spectralTruncation_mul_functionalTensorEval {d : ℕ} {B : ℝ} (hB : 0 < B)
    (q : ℕ) {pStar : (Fin d → ℝ) → ℝ} (hp : MemLp pStar 2 (boxMeasure d B))
    (C : (Fin d → Fin (2 * q + 1)) → ℝ) :
    ∫ x, (pStar x - spectralTruncation B q pStar x) *
        functionalTensorEval (fourierSinCosBasis B q) C x ∂(boxMeasure d B) = 0 := by
  have hres : MemLp (fun x ↦ pStar x - spectralTruncation B q pStar x) 2 (boxMeasure d B) :=
    hp.sub (memLp_functionalTensorEval_fourierSinCosBasis B q _)
  have hterm : ∀ I ∈ (Finset.univ : Finset (Fin d → Fin (2 * q + 1))),
      Integrable (fun x ↦ C I * ((pStar x - spectralTruncation B q pStar x) *
        tensorBasisProd (fourierSinCosBasis B q) I x)) (boxMeasure d B) := fun I _ ↦ by
    have hm : Integrable (fun x ↦ (pStar x - spectralTruncation B q pStar x) *
        tensorBasisProd (fourierSinCosBasis B q) I x) (boxMeasure d B) :=
      hres.integrable_mul (memLp_tensorBasisProd_fourierSinCosBasis B q I)
    exact hm.const_mul (C I)
  have hexp : (fun x ↦ (pStar x - spectralTruncation B q pStar x) *
        functionalTensorEval (fourierSinCosBasis B q) C x) =
      fun x ↦ ∑ I : Fin d → Fin (2 * q + 1), C I * ((pStar x - spectralTruncation B q pStar x) *
        tensorBasisProd (fourierSinCosBasis B q) I x) := by
    ext x; rw [functionalTensorEval_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp, integral_finsetSum _ hterm]; refine Finset.sum_eq_zero fun I _ ↦ ?_
  rw [integral_const_mul, integral_sub_spectralTruncation_mul_tensorBasisProd hB q hp I, mul_zero]
/-- Exact $L^2([-B, B]^d)$ Pythagorean decomposition of the functional tensor approximation error:
$\|p^\star - p_C\|_{L^2}^2 = \|p^\star - \mathcal{P}_q p^\star\|_{L^2}^2 + \|C^\star - C\|_2^2$. -/
theorem integral_sub_functionalTensorEval_sq {d : ℕ} {B : ℝ} (hB : 0 < B) (q : ℕ)
    {pStar : (Fin d → ℝ) → ℝ} (hp : MemLp pStar 2 (boxMeasure d B))
    (C : (Fin d → Fin (2 * q + 1)) → ℝ) :
    ∫ x, (pStar x - functionalTensorEval (fourierSinCosBasis B q) C x) ^ 2 ∂(boxMeasure d B) =
      ∫ x, (pStar x - spectralTruncation B q pStar x) ^ 2 ∂(boxMeasure d B) +
        ∑ I : Fin d → Fin (2 * q + 1), (spectralCoeffTensor B q pStar I - C I) ^ 2 := by
  let r : (Fin d → ℝ) → ℝ := fun x ↦ pStar x - spectralTruncation B q pStar x
  let δ := functionalTensorEval (fourierSinCosBasis B q) (spectralCoeffTensor B q pStar - C)
  have hr_lp : MemLp r 2 (boxMeasure d B) :=
    hp.sub (memLp_functionalTensorEval_fourierSinCosBasis B q _)
  have hδ_lp : MemLp δ 2 (boxMeasure d B) := memLp_functionalTensorEval_fourierSinCosBasis B q _
  have hr_sq : Integrable (fun x ↦ r x ^ 2) (boxMeasure d B) := hr_lp.integrable_sq
  have hδ_sq : Integrable (fun x ↦ δ x ^ 2) (boxMeasure d B) := hδ_lp.integrable_sq
  have hrδ : Integrable (fun x ↦ 2 * (r x * δ x)) (boxMeasure d B) := by
    have hm : Integrable (fun x ↦ r x * δ x) (boxMeasure d B) := hr_lp.integrable_mul hδ_lp
    exact hm.const_mul 2
  have hr_add : Integrable (fun x ↦ r x ^ 2 + 2 * (r x * δ x)) (boxMeasure d B) := hr_sq.add hrδ
  have hsplit : (fun x ↦ (pStar x - functionalTensorEval (fourierSinCosBasis B q) C x) ^ 2) =
      fun x ↦ (r x ^ 2 + 2 * (r x * δ x)) + δ x ^ 2 := by
    ext x; dsimp [r, δ]
    rw [functionalTensorEval_sub (fourierSinCosBasis B q) (spectralCoeffTensor B q pStar) C x,
      ← spectralTruncation_apply]; ring
  rw [hsplit, integral_add hr_add hδ_sq, integral_add hr_sq hrδ, integral_const_mul]
  have horth : ∫ x, r x * δ x ∂(boxMeasure d B) = 0 :=
    integral_sub_spectralTruncation_mul_functionalTensorEval hB q hp
      (spectralCoeffTensor B q pStar - C)
  have hnorm : ∫ x, δ x ^ 2 ∂(boxMeasure d B) =
      ∑ I : Fin d → Fin (2 * q + 1), (spectralCoeffTensor B q pStar I - C I) ^ 2 := by
    dsimp [δ]; rw [boxMeasure_def]; exact integral_functionalTensorEval_sq
      (memLp_fourierSinCosBasis B q) (integral_fourierSinCosBasis_mul hB q) _
  rw [horth, hnorm, mul_zero, add_zero]
/-- Best $L^2([-B, B]^d)$ approximation property of `spectralTruncation B q pStar`. -/
theorem spectralTruncation_best_L2_approx {d : ℕ} {B : ℝ} (hB : 0 < B) (q : ℕ)
    {pStar : (Fin d → ℝ) → ℝ} (hp : MemLp pStar 2 (boxMeasure d B))
    (C : (Fin d → Fin (2 * q + 1)) → ℝ) :
    ∫ x, (pStar x - spectralTruncation B q pStar x) ^ 2 ∂(boxMeasure d B) ≤
      ∫ x, (pStar x - functionalTensorEval (fourierSinCosBasis B q) C x) ^ 2 ∂(boxMeasure d B) := by
  rw [integral_sub_functionalTensorEval_sq hB q hp C]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

end FourierSpectralProjection

/-! ### 3. Low-Degree Fourier Monomial and Coarse-Grained Cluster Sketch Families -/

section SketchFunctionFamilies

/-- Low-degree Fourier monomial sketch function on coordinate block `a : Finset (Fin d)`. -/
def fourierMonomialSketch (B : ℝ) (q : ℕ) {d : ℕ} (a : Finset (Fin d))
    (idx : a → Fin (2 * q + 1)) (x_a : a → ℝ) : ℝ :=
  ∏ j : a, fourierSinCosBasis B q (idx j) (x_a j)
/-- Definitional formula for `fourierMonomialSketch`. -/
theorem fourierMonomialSketch_def (B : ℝ) (q : ℕ) {d : ℕ} (a : Finset (Fin d))
    (idx : a → Fin (2 * q + 1)) :
    fourierMonomialSketch B q a idx =
      fun x_a ↦ ∏ j : a, fourierSinCosBasis B q (idx j) (x_a j) := rfl
/-- Evaluation formula for `fourierMonomialSketch`. -/
@[simp, grind =] theorem fourierMonomialSketch_apply (B : ℝ) (q : ℕ) {d : ℕ} (a : Finset (Fin d))
    (idx : a → Fin (2 * q + 1)) (x_a : a → ℝ) :
    fourierMonomialSketch B q a idx x_a = ∏ j : a, fourierSinCosBasis B q (idx j) (x_a j) := rfl
/-- Total Fourier degree $\mathrm{deg}(f) = \sum_{j \in a} |\omega(\mathrm{idx}(j))|$. -/
def fourierMonomialDegree (q : ℕ) {d : ℕ} (a : Finset (Fin d)) (idx : a → Fin (2 * q + 1)) : ℕ :=
  ∑ j : a, (fourierSignedFreq q (idx j)).natAbs
/-- Definitional formula for `fourierMonomialDegree`. -/
theorem fourierMonomialDegree_def (q : ℕ) {d : ℕ} (a : Finset (Fin d)) :
    fourierMonomialDegree q a = fun idx ↦ ∑ j : a, (fourierSignedFreq q (idx j)).natAbs := rfl
/-- Evaluation formula for `fourierMonomialDegree`. -/
@[simp, grind =] theorem fourierMonomialDegree_apply (q : ℕ) {d : ℕ} (a : Finset (Fin d))
    (idx : a → Fin (2 * q + 1)) :
    fourierMonomialDegree q a idx = ∑ j : a, (fourierSignedFreq q (idx j)).natAbs := rfl
/-- The constant all-zero Fourier monomial has total degree `0`. -/
theorem fourierMonomialDegree_zero (q : ℕ) {d : ℕ} (a : Finset (Fin d)) :
    fourierMonomialDegree q a (fun _ ↦ 0) = 0 := by simp
/-- Total degree of any Fourier monomial on `a` is bounded by `a.card * q`. -/
theorem fourierMonomialDegree_le (q : ℕ) {d : ℕ} (a : Finset (Fin d))
    (idx : a → Fin (2 * q + 1)) : fourierMonomialDegree q a idx ≤ a.card * q := by
  rw [fourierMonomialDegree_apply]
  exact (Finset.sum_le_sum fun j _ ↦ natAbs_fourierSignedFreq_le q (idx j)).trans_eq (by simp)
/-- Delta coefficient tensor representing `fourierMonomialSketch B q a idx` in the product basis. -/
def fourierMonomialSketchCoeff (q : ℕ) {d : ℕ} (a : Finset (Fin d))
    (idx m : a → Fin (2 * q + 1)) : ℝ := if m = idx then 1 else 0
/-- Definitional formula for `fourierMonomialSketchCoeff`. -/
theorem fourierMonomialSketchCoeff_def (q : ℕ) {d : ℕ} (a : Finset (Fin d))
    (idx m : a → Fin (2 * q + 1)) :
    fourierMonomialSketchCoeff q a idx m = if m = idx then 1 else 0 := rfl
/-- Explicit product-basis expansion of `fourierMonomialSketch`. -/
theorem fourierMonomialSketch_eq_sum_prod (B : ℝ) (q : ℕ) {d : ℕ} (a : Finset (Fin d))
    (idx : a → Fin (2 * q + 1)) (x_a : a → ℝ) :
    fourierMonomialSketch B q a idx x_a = ∑ m : a → Fin (2 * q + 1),
      fourierMonomialSketchCoeff q a idx m * ∏ j : a, fourierSinCosBasis B q (m j) (x_a j) := by
  simp [fourierMonomialSketchCoeff_def]
/-- Renormalization-group coarse-grained cluster sketch $g_{h, i}(x_a)$. -/
def coarseGrainSketch (B : ℝ) (q : ℕ) {d : ℕ} (a h : Finset (Fin d))
    (i : Fin (2 * q + 1)) (x_a : a → ℝ) : ℝ :=
  (h.card : ℝ)⁻¹ * ∑ j : a, if (j : Fin d) ∈ h then fourierSinCosBasis B q i (x_a j) else 0
/-- Definitional formula for `coarseGrainSketch`. -/
theorem coarseGrainSketch_def (B : ℝ) (q : ℕ) {d : ℕ} (a h : Finset (Fin d)) (i : Fin (2 * q + 1)) :
    coarseGrainSketch B q a h i = fun x_a ↦ (h.card : ℝ)⁻¹ *
      ∑ j : a, if (j : Fin d) ∈ h then fourierSinCosBasis B q i (x_a j) else 0 := rfl
/-- Evaluation formula for `coarseGrainSketch`. -/
@[simp, grind =] theorem coarseGrainSketch_apply (B : ℝ) (q : ℕ) {d : ℕ} (a h : Finset (Fin d))
    (i : Fin (2 * q + 1)) (x_a : a → ℝ) : coarseGrainSketch B q a h i x_a = (h.card : ℝ)⁻¹ *
      ∑ j : a, if (j : Fin d) ∈ h then fourierSinCosBasis B q i (x_a j) else 0 := rfl
/-- Unnormalized first-sine cluster average $|h|^{-1} \sum_{j \in a \cap h} \sin(\pi x_j / B)$. -/
def coarseGrainSineSketch (B : ℝ) {d : ℕ} (a h : Finset (Fin d)) (x_a : a → ℝ) : ℝ :=
  (h.card : ℝ)⁻¹ * ∑ j : a, if (j : Fin d) ∈ h then Real.sin (Real.pi * x_a j / B) else 0
/-- Definitional formula for `coarseGrainSineSketch`. -/
theorem coarseGrainSineSketch_def (B : ℝ) {d : ℕ} (a h : Finset (Fin d)) :
    coarseGrainSineSketch B a h = fun x_a ↦
      (h.card : ℝ)⁻¹ * ∑ j : a, if (j : Fin d) ∈ h then Real.sin (Real.pi * x_a j / B) else 0 := rfl
/-- Evaluation formula for `coarseGrainSineSketch`. -/
@[simp, grind =] theorem coarseGrainSineSketch_apply (B : ℝ) {d : ℕ} (a h : Finset (Fin d))
    (x_a : a → ℝ) : coarseGrainSineSketch B a h x_a =
      (h.card : ℝ)⁻¹ * ∑ j : a, if (j : Fin d) ∈ h then Real.sin (Real.pi * x_a j / B) else 0 := rfl
/-- Exact scaling relation between `coarseGrainSketch` at mode `1` and `coarseGrainSineSketch`. -/
theorem coarseGrainSketch_first_sine_eq (B : ℝ) {q : ℕ} (hq : 1 ≤ q) {d : ℕ}
    (a h : Finset (Fin d)) (x_a : a → ℝ) :
    coarseGrainSketch B q a h ⟨1, by omega⟩ x_a = B⁻¹.sqrt * coarseGrainSineSketch B a h x_a := by
  rw [coarseGrainSketch_apply, coarseGrainSineSketch_apply]
  have hsum :
      (∑ j : a, if (j : Fin d) ∈ h then fourierSinCosBasis B q ⟨1, by omega⟩ (x_a j) else 0) =
        B⁻¹.sqrt * ∑ j : a, if (j : Fin d) ∈ h then Real.sin (Real.pi * x_a j / B) else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : (j : Fin d) ∈ h
    · simp only [hj, ↓reduceIte, fourierSinCosBasis_sin B q le_rfl hq, Nat.cast_one, one_mul]
    · simp [hj]
  rw [hsum]; ring
/-- Inverse scaling relation for `coarseGrainSineSketch` (`0 < B`). -/
theorem coarseGrainSineSketch_eq_sqrt_mul {B : ℝ} (hB : 0 < B) {q : ℕ} (hq : 1 ≤ q) {d : ℕ}
    (a h : Finset (Fin d)) (x_a : a → ℝ) :
    coarseGrainSineSketch B a h x_a = B.sqrt * coarseGrainSketch B q a h ⟨1, by omega⟩ x_a := by
  rw [coarseGrainSketch_first_sine_eq B hq a h x_a, ← mul_assoc, ← Real.sqrt_mul hB.le,
    mul_inv_cancel₀ hB.ne', Real.sqrt_one, one_mul]
/-- Coefficient tensor representing `coarseGrainSketch` in the product Fourier basis on `a`. -/
def coarseGrainSketchCoeff (B : ℝ) (q : ℕ) {d : ℕ} (a h : Finset (Fin d))
    (i : Fin (2 * q + 1)) (m : a → Fin (2 * q + 1)) : ℝ :=
  (h.card : ℝ)⁻¹ * (Real.sqrt (2 * B)) ^ (a.card - 1) *
    ∑ j₀ : a, if (j₀ : Fin d) ∈ h ∧ m = (fun j ↦ if j = j₀ then i else 0) then 1 else 0
/-- Definitional formula for `coarseGrainSketchCoeff`. -/
theorem coarseGrainSketchCoeff_def (B : ℝ) (q : ℕ) {d : ℕ} (a h : Finset (Fin d))
    (i : Fin (2 * q + 1)) (m : a → Fin (2 * q + 1)) : coarseGrainSketchCoeff B q a h i m =
      (h.card : ℝ)⁻¹ * (Real.sqrt (2 * B)) ^ (a.card - 1) *
        ∑ j₀ : a, if (j₀ : Fin d) ∈ h ∧ m = (fun j ↦ if j = j₀ then i else 0) then 1 else 0 := rfl
/-- Exact product-Fourier-basis coefficient representation of `coarseGrainSketch` (`0 < B`). -/
theorem coarseGrainSketch_eq_sum_prod {B : ℝ} (hB : 0 < B) (q : ℕ) {d : ℕ}
    (a h : Finset (Fin d)) (i : Fin (2 * q + 1)) (x_a : a → ℝ) :
    coarseGrainSketch B q a h i x_a = ∑ m : a → Fin (2 * q + 1),
      coarseGrainSketchCoeff B q a h i m * ∏ j : a, fourierSinCosBasis B q (m j) (x_a j) := by
  have hsingle (j₀ : a) :
      (Real.sqrt (2 * B)) ^ (a.card - 1) *
          (∏ j : a, fourierSinCosBasis B q (if j = j₀ then i else 0) (x_a j)) =
        fourierSinCosBasis B q i (x_a j₀) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]; simp only [↓reduceIte]
    have herase : (∏ j ∈ Finset.univ.erase j₀,
          fourierSinCosBasis B q (if j = j₀ then i else 0) (x_a j)) =
          (((2 * B)⁻¹).sqrt) ^ (a.card - 1) := by
      calc _ = ∏ _j ∈ Finset.univ.erase j₀, ((2 * B)⁻¹).sqrt :=
            Finset.prod_congr rfl fun j hj ↦ by
              rw [ite_eq_right (Finset.ne_of_mem_erase hj), fourierSinCosBasis_zero]
        _ = (((2 * B)⁻¹).sqrt) ^ (a.card - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j₀),
              Finset.card_univ, Fintype.card_coe]
    rw [herase, mul_left_comm, ← mul_pow, ← Real.sqrt_mul (by positivity),
      mul_inv_cancel₀ (by positivity), Real.sqrt_one, one_pow, mul_one]
  simp only [coarseGrainSketchCoeff_def, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, coarseGrainSketch_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
  have hinner :
      (∑ x : a → Fin (2 * q + 1),
        ((h.card : ℝ)⁻¹ * (Real.sqrt (2 * B)) ^ (a.card - 1) *
          (if (j₀ : Fin d) ∈ h ∧ x = (fun j ↦ if j = j₀ then i else 0) then 1 else 0)) *
          ∏ j : a, fourierSinCosBasis B q (x j) (x_a j)) =
      (h.card : ℝ)⁻¹ * ∑ x : a → Fin (2 * q + 1),
        (if (j₀ : Fin d) ∈ h ∧ x = (fun j ↦ if j = j₀ then i else 0) then (1 : ℝ) else 0) *
          ((Real.sqrt (2 * B)) ^ (a.card - 1) *
            ∏ j : a, fourierSinCosBasis B q (x j) (x_a j)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hinner]
  by_cases hj₀ : (j₀ : Fin d) ∈ h
  · simp only [hj₀, true_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, hsingle j₀]
  · simp [hj₀]

end SketchFunctionFamilies

/-! ### 4. Discretized 1D, 2D, and 3D Ginzburg-Landau Models, Gibbs Solutions, and FHT -/

section DiscretizedGinzburgLandau

/-- Recursive helper constructing the row-major bijection `(Fin Δ → Fin m) ≃ Fin (m ^ Δ)`. -/
def gridIndexEquivAux (m : ℕ) : (Δ : ℕ) → (Fin Δ → Fin m) ≃ Fin (m ^ Δ)
  | 0 =>
    { toFun := fun _ ↦ ⟨0, by rw [pow_zero]; exact Nat.one_pos⟩
      invFun := fun _ δ ↦ Fin.elim0 δ
      left_inv := fun _ ↦ funext fun δ ↦ Fin.elim0 δ
      right_inv := fun idx ↦ Fin.ext (by
        have h := idx.2; have h1 : m ^ 0 = 1 := pow_zero m; omega) }
  | Δ + 1 =>
    (Fin.consEquiv (fun _ : Fin (Δ + 1) ↦ Fin m)).symm
      |>.trans (Equiv.prodCongr (Equiv.refl (Fin m)) (gridIndexEquivAux m Δ))
      |>.trans finProdFinEquiv
      |>.trans (finCongr (pow_succ' m Δ).symm)
/-- Row-major lexicographic bijection `(Fin Δ → Fin m) ≃ Fin (m ^ Δ)`. -/
def gridIndexEquiv (Δ m : ℕ) : (Fin Δ → Fin m) ≃ Fin (m ^ Δ) := gridIndexEquivAux m Δ
/-- For `Δ = 1`, `gridIndexEquiv 1 m u` has value `(u 0).1`. -/
@[simp] theorem gridIndexEquiv_one_val {m : ℕ} (u : Fin 1 → Fin m) :
    (gridIndexEquiv 1 m u).1 = (u 0).1 := by
  simp [gridIndexEquiv, gridIndexEquivAux, finProdFinEquiv, finCongr]; rfl

/-- Zero-Dirichlet padded grid field on $Q = \{0, \ldots, m + 1\}^\Delta$: equals `x` at interior
points $\{1, \ldots, m\}^\Delta$ and `0` whenever any coordinate equals `0` or `m + 1`. -/
def glGridPadded {Δ m : ℕ} (x : EuclideanSpace ℝ (Fin (m ^ Δ)))
    (q : Fin Δ → Fin (m + 2)) : ℝ :=
  if h : ∀ δ : Fin Δ, 1 ≤ (q δ).1 ∧ (q δ).1 ≤ m then
    x (gridIndexEquiv Δ m fun δ ↦ ⟨(q δ).1 - 1, by have := (h δ).1; have := (h δ).2; omega⟩)
  else 0
/-- Definitional formula for `glGridPadded`. -/
theorem glGridPadded_def {Δ m : ℕ} (x : EuclideanSpace ℝ (Fin (m ^ Δ)))
    (q : Fin Δ → Fin (m + 2)) :
    glGridPadded x q =
      if h : ∀ δ : Fin Δ, 1 ≤ (q δ).1 ∧ (q δ).1 ≤ m then
        x (gridIndexEquiv Δ m fun δ ↦ ⟨(q δ).1 - 1, by have := (h δ).1; have := (h δ).2; omega⟩)
      else 0 := rfl
/-- Boundary vanishing of `glGridPadded` when some coordinate is `0` or `m + 1`. -/
theorem glGridPadded_of_boundary {Δ m : ℕ} (x : EuclideanSpace ℝ (Fin (m ^ Δ)))
    {q : Fin Δ → Fin (m + 2)} (hb : ∃ δ : Fin Δ, (q δ).1 = 0 ∨ (q δ).1 = m + 1) :
    glGridPadded x q = 0 := by
  rw [glGridPadded_def, dite_eq_right]; rintro hall; obtain ⟨δ, hδ⟩ := hb; have := hall δ; omega
/-- Negation equivariance of `glGridPadded`. -/
@[simp] theorem glGridPadded_neg {Δ m : ℕ} (x : EuclideanSpace ℝ (Fin (m ^ Δ)))
    (q : Fin Δ → Fin (m + 2)) : glGridPadded (-x) q = -glGridPadded x q := by
  rw [glGridPadded_def, glGridPadded_def]
  by_cases h : ∀ δ : Fin Δ, 1 ≤ (q δ).1 ∧ (q δ).1 ≤ m <;> simp [h]

/-- Clamped forward unit step along axis `δ` on `Fin Δ → Fin (m + 2)` (fixing `q δ = m + 1`). -/
def glGridStep {Δ m : ℕ} (q : Fin Δ → Fin (m + 2)) (δ : Fin Δ) : Fin Δ → Fin (m + 2) :=
  if hq : (q δ).1 ≤ m then Function.update q δ ⟨(q δ).1 + 1, by omega⟩ else q
/-- General $\Delta$-dimensional Cartesian grid Dirichlet Ginzburg-Landau potential on
`EuclideanSpace ℝ (Fin (m ^ Δ))` with grid spacing $h = 1 / (m + 1)$ and zero Dirichlet boundary
on $\{0, \ldots, m + 1\}^\Delta$. -/
def glGridPotential (Δ m : ℕ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin (m ^ Δ))) : ℝ :=
  (lam / 2) * (∑ δ : Fin Δ, ∑ q : Fin Δ → Fin (m + 2),
      ((glGridPadded x (glGridStep q δ) - glGridPadded x q) / (1 / ((m : ℝ) + 1))) ^ 2) +
    (1 / (4 * lam)) * ∑ v : Fin (m ^ Δ), (1 - (x v) ^ 2) ^ 2
/-- Definitional formula for `glGridPotential`. -/
theorem glGridPotential_def (Δ m : ℕ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin (m ^ Δ))) :
    glGridPotential Δ m lam x =
      (lam / 2) * (∑ δ : Fin Δ, ∑ q : Fin Δ → Fin (m + 2),
          ((glGridPadded x (glGridStep q δ) - glGridPadded x q) / (1 / ((m : ℝ) + 1))) ^ 2) +
        (1 / (4 * lam)) * ∑ v : Fin (m ^ Δ), (1 - (x v) ^ 2) ^ 2 := rfl

/-- Zero-Dirichlet padded 1D field on `{0, ..., m + 1}`. -/
def glPadded1D {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (i : ℕ) : ℝ :=
  if h : 1 ≤ i ∧ i ≤ m then x ⟨i - 1, by omega⟩ else 0
/-- Explicit 1D discretized Dirichlet Ginzburg-Landau potential on `EuclideanSpace ℝ (Fin m)`. -/
def glPotential1D (m : ℕ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (lam / 2) * (∑ i : Fin (m + 1),
      ((glPadded1D x (i.1 + 1) - glPadded1D x i.1) / (1 / ((m : ℝ) + 1))) ^ 2) +
    (1 / (4 * lam)) * ∑ i : Fin m, (1 - (x i) ^ 2) ^ 2
/-- Definitional formula for `glPotential1D`. -/
theorem glPotential1D_def (m : ℕ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    glPotential1D m lam x =
      (lam / 2) * (∑ i : Fin (m + 1),
          ((glPadded1D x (i.1 + 1) - glPadded1D x i.1) / (1 / ((m : ℝ) + 1))) ^ 2) +
        (1 / (4 * lam)) * ∑ i : Fin m, (1 - (x i) ^ 2) ^ 2 := rfl

/-- Zero-Dirichlet padded 2D field on `{0, ..., m + 1}^2`. -/
def glPadded2D {m : ℕ} (x : EuclideanSpace ℝ (Fin (m ^ 2))) (i j : Fin (m + 2)) : ℝ :=
  if h : (1 ≤ i.1 ∧ i.1 ≤ m) ∧ (1 ≤ j.1 ∧ j.1 ≤ m) then
    x (gridIndexEquiv 2 m ![⟨i.1 - 1, by omega⟩, ⟨j.1 - 1, by omega⟩])
  else 0
/-- Explicit 2D Dirichlet Ginzburg-Landau potential on `EuclideanSpace ℝ (Fin (m ^ 2))`. -/
def glPotential2D (m : ℕ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin (m ^ 2))) : ℝ :=
  let h : ℝ := 1 / ((m : ℝ) + 1)
  (lam / 2) * ((∑ i : Fin (m + 1), ∑ j : Fin (m + 2),
        ((glPadded2D x ⟨i.1 + 1, by omega⟩ j - glPadded2D x ⟨i.1, by omega⟩ j) / h) ^ 2) +
      (∑ i : Fin (m + 2), ∑ j : Fin (m + 1),
        ((glPadded2D x i ⟨j.1 + 1, by omega⟩ - glPadded2D x i ⟨j.1, by omega⟩) / h) ^ 2)) +
    (1 / (4 * lam)) * ∑ v : Fin (m ^ 2), (1 - (x v) ^ 2) ^ 2
/-- Definitional formula for `glPotential2D`. -/
theorem glPotential2D_def (m : ℕ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin (m ^ 2))) :
    glPotential2D m lam x = let h : ℝ := 1 / ((m : ℝ) + 1)
      (lam / 2) * ((∑ i : Fin (m + 1), ∑ j : Fin (m + 2),
            ((glPadded2D x ⟨i.1 + 1, by omega⟩ j - glPadded2D x ⟨i.1, by omega⟩ j) / h) ^ 2) +
          (∑ i : Fin (m + 2), ∑ j : Fin (m + 1),
            ((glPadded2D x i ⟨j.1 + 1, by omega⟩ - glPadded2D x i ⟨j.1, by omega⟩) / h) ^ 2)) +
        (1 / (4 * lam)) * ∑ v : Fin (m ^ 2), (1 - (x v) ^ 2) ^ 2 := rfl

/-- Zero-Dirichlet padded 3D field on `{0, ..., m + 1}^3`. -/
def glPadded3D {m : ℕ} (x : EuclideanSpace ℝ (Fin (m ^ 3))) (i j k : Fin (m + 2)) : ℝ :=
  if h : (1 ≤ i.1 ∧ i.1 ≤ m) ∧ (1 ≤ j.1 ∧ j.1 ≤ m) ∧ (1 ≤ k.1 ∧ k.1 ≤ m) then
    x (gridIndexEquiv 3 m ![⟨i.1 - 1, by omega⟩, ⟨j.1 - 1, by omega⟩, ⟨k.1 - 1, by omega⟩])
  else 0
/-- Explicit 3D Dirichlet Ginzburg-Landau potential on `EuclideanSpace ℝ (Fin (m ^ 3))`. -/
def glPotential3D (m : ℕ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin (m ^ 3))) : ℝ :=
  let h : ℝ := 1 / ((m : ℝ) + 1)
  (lam / 2) * ((∑ i : Fin (m + 1), ∑ j : Fin (m + 2), ∑ k : Fin (m + 2),
        ((glPadded3D x ⟨i.1 + 1, by omega⟩ j k - glPadded3D x ⟨i.1, by omega⟩ j k) / h) ^ 2) +
      (∑ i : Fin (m + 2), ∑ j : Fin (m + 1), ∑ k : Fin (m + 2),
        ((glPadded3D x i ⟨j.1 + 1, by omega⟩ k - glPadded3D x i ⟨j.1, by omega⟩ k) / h) ^ 2) +
      (∑ i : Fin (m + 2), ∑ j : Fin (m + 2), ∑ k : Fin (m + 1),
        ((glPadded3D x i j ⟨k.1 + 1, by omega⟩ - glPadded3D x i j ⟨k.1, by omega⟩) / h) ^ 2)) +
    (1 / (4 * lam)) * ∑ v : Fin (m ^ 3), (1 - (x v) ^ 2) ^ 2
/-- Definitional formula for `glPotential3D`. -/
theorem glPotential3D_def (m : ℕ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin (m ^ 3))) :
    glPotential3D m lam x = let h : ℝ := 1 / ((m : ℝ) + 1)
      (lam / 2) * ((∑ i : Fin (m + 1), ∑ j : Fin (m + 2), ∑ k : Fin (m + 2),
            ((glPadded3D x ⟨i.1 + 1, by omega⟩ j k - glPadded3D x ⟨i.1, by omega⟩ j k) / h) ^ 2) +
          (∑ i : Fin (m + 2), ∑ j : Fin (m + 1), ∑ k : Fin (m + 2),
            ((glPadded3D x i ⟨j.1 + 1, by omega⟩ k - glPadded3D x i ⟨j.1, by omega⟩ k) / h) ^ 2) +
          (∑ i : Fin (m + 2), ∑ j : Fin (m + 2), ∑ k : Fin (m + 1),
            ((glPadded3D x i j ⟨k.1 + 1, by omega⟩ - glPadded3D x i j ⟨k.1, by omega⟩) / h) ^ 2)) +
        (1 / (4 * lam)) * ∑ v : Fin (m ^ 3), (1 - (x v) ^ 2) ^ 2 := rfl

private lemma glGridStep_last_self {Δ m : ℕ} (q : Fin Δ → Fin (m + 2)) (δ : Fin Δ)
    (hq : q δ = Fin.last (m + 1)) : glGridStep q δ = q := by simp [glGridStep, hq]

/-- Exact equivalence of `glGridPotential 1 m lam` and `glPotential1D m lam` under `m ^ 1 = m`. -/
theorem glGridPotential_one_eq (m : ℕ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin (m ^ 1))) :
    glGridPotential 1 m lam x =
      glPotential1D m lam (WithLp.toLp 2 fun i : Fin m ↦ x (finCongr (pow_one m).symm i)) := by
  let x' : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 fun i : Fin m ↦ x (finCongr (pow_one m).symm i)
  have hpad (q : Fin 1 → Fin (m + 2)) : glGridPadded x q = glPadded1D x' (q 0).1 := by
    rw [glGridPadded_def, glPadded1D]
    have hiff : (∀ δ : Fin 1, 1 ≤ (q δ).1 ∧ (q δ).1 ≤ m) ↔ 1 ≤ (q 0).1 ∧ (q 0).1 ≤ m :=
      ⟨fun h ↦ h 0, fun h δ ↦ by fin_cases δ; exact h⟩
    by_cases h0 : 1 ≤ (q 0).1 ∧ (q 0).1 ≤ m
    · rw [dite_eq_left (hiff.mpr h0), dite_eq_left h0]
      exact congrArg (fun idx ↦ x idx) (Fin.ext (by simp))
    · rw [dite_eq_right (mt hiff.mp h0), dite_eq_right h0]
  rw [glGridPotential_def, glPotential1D_def]; congr 1
  · congr 1
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    let e1 : Fin (m + 2) ≃ (Fin 1 → Fin (m + 2)) := (Equiv.funUnique (Fin 1) (Fin (m + 2))).symm
    rw [← e1.sum_comp, Fin.sum_univ_castSucc,
      glGridStep_last_self (e1 (Fin.last (m + 1))) 0 rfl, sub_self, zero_div, sq, zero_mul,
      add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hstep : glGridStep (e1 i.castSucc) 0 = e1 i.succ := by
      ext δ; fin_cases δ; simp [glGridStep, e1, Fin.val_castSucc, show i.1 ≤ m by omega]
    rw [hstep, hpad, hpad]; rfl
  · congr 1
    exact ((finCongr (pow_one m).symm).sum_comp fun v : Fin (m ^ 1) ↦ (1 - (x v) ^ 2) ^ 2).symm

private lemma glGridPadded_two_eq {m : ℕ} (x : EuclideanSpace ℝ (Fin (m ^ 2)))
    (i j : Fin (m + 2)) : glGridPadded x ![i, j] = glPadded2D x i j := by
  rw [glGridPadded_def, glPadded2D]
  have hiff : (∀ δ : Fin 2, 1 ≤ (![i, j] δ).1 ∧ (![i, j] δ).1 ≤ m) ↔
      (1 ≤ i.1 ∧ i.1 ≤ m) ∧ (1 ≤ j.1 ∧ j.1 ≤ m) :=
    ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨hi, hj⟩ δ ↦ by fin_cases δ <;> assumption⟩
  by_cases h : (1 ≤ i.1 ∧ i.1 ≤ m) ∧ (1 ≤ j.1 ∧ j.1 ≤ m)
  · rw [dite_eq_left (hiff.mpr h), dite_eq_left h]
    exact congrArg (fun idx ↦ x idx) (congrArg (gridIndexEquiv 2 m) (by ext δ; fin_cases δ <;> rfl))
  · rw [dite_eq_right (mt hiff.mp h), dite_eq_right h]
/-- Exact equality of `glGridPotential 2 m lam` and the explicit 2D potential `glPotential2D`. -/
theorem glGridPotential_two_eq (m : ℕ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin (m ^ 2))) :
    glGridPotential 2 m lam x = glPotential2D m lam x := by
  rw [glGridPotential_def, glPotential2D_def]; dsimp only; congr 2; rw [Fin.sum_univ_two]
  let eqv : Fin (m + 2) × Fin (m + 2) ≃ (Fin 2 → Fin (m + 2)) :=
    { toFun := fun p ↦ ![p.1, p.2], invFun := fun q ↦ (q 0, q 1),
      left_inv := fun _ ↦ rfl, right_inv := fun q ↦ by ext δ; fin_cases δ <;> rfl }
  have heqv (p : Fin (m + 2) × Fin (m + 2)) : eqv p = ![p.1, p.2] := rfl
  congr 1
  · rw [← eqv.sum_comp, Fintype.sum_prod_type]; simp_rw [heqv]; rw [Fin.sum_univ_castSucc]
    have h0 : ∀ j : Fin (m + 2), glGridStep ![Fin.last (m + 1), j] 0 = ![Fin.last (m + 1), j] :=
      fun _ ↦ glGridStep_last_self _ 0 rfl
    simp_rw [h0, sub_self, zero_div, sq, zero_mul, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show glGridStep ![i.castSucc, j] 0 = ![⟨i.1 + 1, by omega⟩, j] by
      ext δ; fin_cases δ <;> simp [glGridStep, Fin.val_castSucc, show i.1 ≤ m by omega],
      glGridPadded_two_eq, glGridPadded_two_eq]; rfl
  · rw [← eqv.sum_comp, Fintype.sum_prod_type]; simp_rw [heqv]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_castSucc, glGridStep_last_self ![i, Fin.last (m + 1)] 1 rfl, sub_self,
      zero_div, sq, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show glGridStep ![i, j.castSucc] 1 = ![i, ⟨j.1 + 1, by omega⟩] by
      ext δ; fin_cases δ <;> simp [glGridStep, Fin.val_castSucc, show j.1 ≤ m by omega],
      glGridPadded_two_eq, glGridPadded_two_eq]; rfl

private lemma glGridPadded_three_eq {m : ℕ} (x : EuclideanSpace ℝ (Fin (m ^ 3)))
    (i j k : Fin (m + 2)) : glGridPadded x ![i, j, k] = glPadded3D x i j k := by
  rw [glGridPadded_def, glPadded3D]
  have hiff : (∀ δ : Fin 3, 1 ≤ (![i, j, k] δ).1 ∧ (![i, j, k] δ).1 ≤ m) ↔
      (1 ≤ i.1 ∧ i.1 ≤ m) ∧ (1 ≤ j.1 ∧ j.1 ≤ m) ∧ (1 ≤ k.1 ∧ k.1 ≤ m) :=
    ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨hi, hj, hk⟩ δ ↦ by fin_cases δ <;> assumption⟩
  by_cases h : (1 ≤ i.1 ∧ i.1 ≤ m) ∧ (1 ≤ j.1 ∧ j.1 ≤ m) ∧ (1 ≤ k.1 ∧ k.1 ≤ m)
  · rw [dite_eq_left (hiff.mpr h), dite_eq_left h]
    exact congrArg (fun idx ↦ x idx) (congrArg (gridIndexEquiv 3 m) (by ext δ; fin_cases δ <;> rfl))
  · rw [dite_eq_right (mt hiff.mp h), dite_eq_right h]
/-- Exact equality of `glGridPotential 3 m lam` and the explicit 3D potential `glPotential3D`. -/
theorem glGridPotential_three_eq (m : ℕ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin (m ^ 3))) :
    glGridPotential 3 m lam x = glPotential3D m lam x := by
  rw [glGridPotential_def, glPotential3D_def]; dsimp only; congr 2; rw [Fin.sum_univ_three]
  let eqv3 : Fin (m + 2) × Fin (m + 2) × Fin (m + 2) ≃ (Fin 3 → Fin (m + 2)) :=
    { toFun := fun p ↦ ![p.1, p.2.1, p.2.2], invFun := fun q ↦ (q 0, q 1, q 2),
      left_inv := fun _ ↦ rfl, right_inv := fun q ↦ by ext δ; fin_cases δ <;> rfl }
  have heqv3 (p : Fin (m + 2) × Fin (m + 2) × Fin (m + 2)) : eqv3 p = ![p.1, p.2.1, p.2.2] := rfl
  congr 1
  · congr 1
    · rw [← eqv3.sum_comp, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, heqv3]
      rw [Fin.sum_univ_castSucc]
      have h0 : ∀ j k : Fin (m + 2),
          glGridStep ![Fin.last (m + 1), j, k] 0 = ![Fin.last (m + 1), j, k] :=
        fun _ _ ↦ glGridStep_last_self _ 0 rfl
      simp_rw [h0, sub_self, zero_div, sq, zero_mul, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show glGridStep ![i.castSucc, j, k] 0 = ![⟨i.1 + 1, by omega⟩, j, k] by
        ext δ; fin_cases δ <;> simp [glGridStep, Fin.val_castSucc, show i.1 ≤ m by omega],
        glGridPadded_three_eq, glGridPadded_three_eq]; rfl
    · rw [← eqv3.sum_comp, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, heqv3]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.sum_univ_castSucc]
      have h1 : ∀ k : Fin (m + 2),
          glGridStep ![i, Fin.last (m + 1), k] 1 = ![i, Fin.last (m + 1), k] :=
        fun _ ↦ glGridStep_last_self _ 1 rfl
      simp_rw [h1, sub_self, zero_div, sq, zero_mul, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show glGridStep ![i, j.castSucc, k] 1 = ![i, ⟨j.1 + 1, by omega⟩, k] by
        ext δ; fin_cases δ <;> simp [glGridStep, Fin.val_castSucc, show j.1 ≤ m by omega],
        glGridPadded_three_eq, glGridPadded_three_eq]; rfl
  · rw [← eqv3.sum_comp, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, heqv3]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_castSucc, glGridStep_last_self ![i, j, Fin.last (m + 1)] 2 rfl, sub_self,
      zero_div, sq, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show glGridStep ![i, j, k.castSucc] 2 = ![i, j, ⟨k.1 + 1, by omega⟩] by
      ext δ; fin_cases δ <;> simp [glGridStep, Fin.val_castSucc, show k.1 ≤ m by omega],
      glGridPadded_three_eq, glGridPadded_three_eq]; rfl

/-- Smoothness (`ContDiff ℝ ⊤`) of `glGridPadded` at every grid node `q`. -/
theorem contDiff_glGridPadded (Δ m : ℕ) (q : Fin Δ → Fin (m + 2)) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin (m ^ Δ)) ↦ glGridPadded x q) := by
  by_cases h : ∀ δ : Fin Δ, 1 ≤ (q δ).1 ∧ (q δ).1 ≤ m
  · let idx := gridIndexEquiv Δ m fun δ ↦ ⟨(q δ).1 - 1, by have := h δ; omega⟩
    let proj : EuclideanSpace ℝ (Fin (m ^ Δ)) →L[ℝ] ℝ :=
      PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (m ^ Δ) ↦ ℝ) idx
    have hfn : (fun x : EuclideanSpace ℝ (Fin (m ^ Δ)) ↦ glGridPadded x q) = proj := by
      ext x; simp [glGridPadded_def, h, proj, idx]
    rw [hfn]; exact proj.contDiff
  · have hfn : (fun x : EuclideanSpace ℝ (Fin (m ^ Δ)) ↦ glGridPadded x q) = fun _ ↦ 0 := by
      ext x; simp [glGridPadded_def, h]
    rw [hfn]; exact contDiff_const
/-- `glGridPotential Δ m lam` is $C^\infty$-smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_glGridPotential (Δ m : ℕ) (lam : ℝ) :
    ContDiff ℝ ⊤ (glGridPotential Δ m lam) := by
  rw [show glGridPotential Δ m lam = fun x ↦ glGridPotential Δ m lam x from rfl]
  simp only [glGridPotential_def]
  refine (contDiff_const.mul (ContDiff.sum fun δ _ ↦ ContDiff.sum fun q _ ↦
    (((contDiff_glGridPadded Δ m (glGridStep q δ)).sub
      (contDiff_glGridPadded Δ m q)).div_const _).pow 2)).add
    (contDiff_const.mul (ContDiff.sum fun v _ ↦ ?_))
  let proj : EuclideanSpace ℝ (Fin (m ^ Δ)) →L[ℝ] ℝ :=
    PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (m ^ Δ) ↦ ℝ) v
  exact (contDiff_const.sub (proj.contDiff.pow 2)).pow 2

/-- Quartic on-site lower bound `glGridPotential Δ m lam x ≥ (1 / (4 * lam)) * ∑ v, (1 - x_v^2)^2`
for `0 < lam`. -/
theorem quartic_le_glGridPotential (Δ m : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin (m ^ Δ))) :
    (1 / (4 * lam)) * (∑ v : Fin (m ^ Δ), (1 - (x v) ^ 2) ^ 2) ≤
      glGridPotential Δ m lam x := by
  rw [glGridPotential_def]
  have hedge : 0 ≤ (lam / 2) * ∑ δ : Fin Δ, ∑ q : Fin Δ → Fin (m + 2),
      ((glGridPadded x (glGridStep q δ) - glGridPadded x q) / (1 / ((m : ℝ) + 1))) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      sq_nonneg _)
  linarith
/-- Nonnegativity of `glGridPotential Δ m lam` for `0 < lam`. -/
theorem glGridPotential_nonneg (Δ m : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin (m ^ Δ))) : 0 ≤ glGridPotential Δ m lam x :=
  le_trans (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (quartic_le_glGridPotential Δ m hlam x)
/-- $\mathbb{Z}_2$ reflection invariance `glGridPotential Δ m lam (-x) = glGridPotential Δ m lam x`.
-/
@[simp] theorem glGridPotential_neg (Δ m : ℕ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin (m ^ Δ))) :
    glGridPotential Δ m lam (-x) = glGridPotential Δ m lam x := by
  rw [glGridPotential_def, glGridPotential_def]; congr 1
  · congr 1; refine Finset.sum_congr rfl fun δ _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [glGridPadded_neg, glGridPadded_neg]; ring
  · congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by simp
/-- Global quadratic coercivity lower bound for `glGridPotential`:
`glGridPotential Δ m lam x ≥ (1 / (4 * lam)) * ‖x‖ ^ 2 - (m ^ Δ : ℝ) / (2 * lam)` (`0 < lam`). -/
theorem norm_sq_le_glGridPotential (Δ m : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin (m ^ Δ))) :
    (1 / (4 * lam)) * ‖x‖ ^ 2 - ((m ^ Δ : ℝ) / (2 * lam)) ≤ glGridPotential Δ m lam x := by
  have hpt (v : Fin (m ^ Δ)) : (x v) ^ 2 - 2 ≤ (1 - (x v) ^ 2) ^ 2 := by
    have hsq : 0 ≤ ((x v) ^ 2 - 3 / 2) ^ 2 := sq_nonneg _; nlinarith
  have hsum : ‖x‖ ^ 2 - 2 * (m ^ Δ : ℝ) ≤ ∑ v : Fin (m ^ Δ), (1 - (x v) ^ 2) ^ 2 := by
    calc ‖x‖ ^ 2 - 2 * (m ^ Δ : ℝ)
        = (∑ v : Fin (m ^ Δ), (x v) ^ 2) - ∑ _v : Fin (m ^ Δ), (2 : ℝ) := by
          rw [EuclideanSpace.real_norm_sq_eq]; simp [mul_comm]
      _ = ∑ v : Fin (m ^ Δ), ((x v) ^ 2 - 2) := (Finset.sum_sub_distrib _ _).symm
      _ ≤ ∑ v : Fin (m ^ Δ), (1 - (x v) ^ 2) ^ 2 := Finset.sum_le_sum fun v _ ↦ hpt v
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (4 * lam))
  have hlin : (1 / (4 * lam)) * (‖x‖ ^ 2 - 2 * (m ^ Δ : ℝ)) =
      (1 / (4 * lam)) * ‖x‖ ^ 2 - ((m ^ Δ : ℝ) / (2 * lam)) := by ring
  exact (hlin ▸ hmul).trans (quartic_le_glGridPotential Δ m hlam x)

private lemma integrable_exp_neg_norm_sq {d : ℕ} {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-a * ‖x‖ ^ 2)) := by
  have he := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hprod : (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-a * ‖x‖ ^ 2)) =
      fun x ↦ (fun y : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (-a * (y i) ^ 2))
        ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm x) := by
    ext x; rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun _ _ ↦ by simp
  rw [hprod]
  exact (he.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding).mpr
    (Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq ha)
/-- Global Lebesgue integrability of `gibbsUnnormalizedDensity (glGridPotential Δ m lam) β`
for all `0 < lam` and `0 < β`. -/
theorem integrable_gibbsUnnormalizedDensity_glGridPotential (Δ m : ℕ) {lam β : ℝ}
    (hlam : 0 < lam) (hβ : 0 < β) :
    Integrable (gibbsUnnormalizedDensity (glGridPotential Δ m lam) β) := by
  let a : ℝ := β / (4 * lam)
  let c : ℝ := Real.exp (β * ((m ^ Δ : ℝ) / (2 * lam)))
  have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin (m ^ Δ)) ↦ c * Real.exp (-a * ‖x‖ ^ 2)) :=
    (integrable_exp_neg_norm_sq (by positivity)).const_mul c
  have hcont : Continuous (gibbsUnnormalizedDensity (glGridPotential Δ m lam) β) := by
    rw [gibbsUnnormalizedDensity_def]
    exact Real.continuous_exp.comp
      (continuous_const.mul (contDiff_glGridPotential Δ m lam).continuous)
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (gibbsUnnormalizedDensity_pos _ _ x),
    gibbsUnnormalizedDensity_apply]
  have hcoerc := norm_sq_le_glGridPotential Δ m hlam x
  have hexp : -β * glGridPotential Δ m lam x ≤
      β * ((m ^ Δ : ℝ) / (2 * lam)) + (-a * ‖x‖ ^ 2) := by
    have hmul := mul_le_mul_of_nonpos_left hcoerc (by linarith : -β ≤ 0)
    dsimp [a]
    linarith [show -β * ((1 / (4 * lam)) * ‖x‖ ^ 2 - (m ^ Δ : ℝ) / (2 * lam)) =
      β * ((m ^ Δ : ℝ) / (2 * lam)) - (β / (4 * lam)) * ‖x‖ ^ 2 by ring]
  exact (Real.exp_le_exp.mpr hexp).trans_eq (Real.exp_add _ _)
/-- Strict positivity of the Ginzburg-Landau Gibbs partition function for `0 < lam` and `0 < β`. -/
theorem gibbsPartition_glGridPotential_pos (Δ m : ℕ) {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β) :
    0 < ∫ x, gibbsUnnormalizedDensity (glGridPotential Δ m lam) β x :=
  gibbsPartition_pos (contDiff_glGridPotential Δ m lam).continuous β
    (integrable_gibbsUnnormalizedDensity_glGridPotential Δ m hlam hβ)

/-- Bit-interleaved leaf-to-grid coordinate map sending `y : Fin (2 ^ (μ * Δ)) → ℝ` to the
corresponding interior grid state in `EuclideanSpace ℝ (Fin ((2 ^ μ) ^ Δ))`. -/
def bitInterleaveToGridVec (Δ μ : ℕ) (y : Fin (2 ^ (μ * Δ)) → ℝ) :
    EuclideanSpace ℝ (Fin ((2 ^ μ) ^ Δ)) :=
  WithLp.toLp 2 fun idx ↦ y (bitInterleaveEquiv Δ μ ((gridIndexEquiv Δ (2 ^ μ)).symm idx))
/-- Bit-interleaved Gibbs probability density on `Fin (2 ^ (μ * Δ)) → ℝ`. -/
def glInterleavedGibbsDensity (Δ μ : ℕ) (lam β : ℝ) (y : Fin (2 ^ (μ * Δ)) → ℝ) : ℝ :=
  gibbsDensity (glGridPotential Δ (2 ^ μ) lam) β (bitInterleaveToGridVec Δ μ y)
/-- Definitional formula for `glInterleavedGibbsDensity`. -/
theorem glInterleavedGibbsDensity_def (Δ μ : ℕ) (lam β : ℝ) (y : Fin (2 ^ (μ * Δ)) → ℝ) :
    glInterleavedGibbsDensity Δ μ lam β y =
      gibbsDensity (glGridPotential Δ (2 ^ μ) lam) β (bitInterleaveToGridVec Δ μ y) := rfl

/-- Exact dyadic unfolding rank profile `(l, k) ↦ rank(C(I_k^{(l+1)}; \overline{I_k^{(l+1)}}))`. -/
def dyadicUnfoldingRankProfile {L n : ℕ} (C : (Fin (2 ^ L) → Fin n) → ℝ)
    (l : Fin L) (k : Fin (2 ^ (l.1 + 1))) : ℕ :=
  (bipartitionUnfold (dyadicBlock L (l.1 + 1) l.2 k) C).rank
/-- Maximum bond dimension $\max_{l, k} r_{l, k}$ of a tree rank profile `r`. -/
def maxBondRank {L : ℕ} (r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ) : ℕ :=
  Finset.univ.sup fun l : Fin L ↦ Finset.univ.sup fun k : Fin (2 ^ (l.1 + 1)) ↦ r l k
/-- Every node bond rank `r l k` is bounded by `maxBondRank r`. -/
theorem le_maxBondRank {L : ℕ} (r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ)
    (l : Fin L) (k : Fin (2 ^ (l.1 + 1))) : r l k ≤ maxBondRank r :=
  le_trans (Finset.le_sup (f := fun k' ↦ r l k') (Finset.mem_univ k))
    (Finset.le_sup (f := fun l' ↦ Finset.univ.sup fun k' ↦ r l' k') (Finset.mem_univ l))
/-- Maximum dyadic unfolding rank $r_{\max}(C) = \max_{l, k} r_{l, k}(C)$ of a tensor `C`. -/
abbrev maxUnfoldingRank {L n : ℕ} (C : (Fin (2 ^ L) → Fin n) → ℝ) : ℕ :=
  maxBondRank (dyadicUnfoldingRankProfile C)
/-- Every node bond rank in `dyadicUnfoldingRankProfile C` is bounded by `maxUnfoldingRank C`. -/
theorem dyadicUnfoldingRankProfile_le_max {L n : ℕ} (C : (Fin (2 ^ L) → Fin n) → ℝ)
    (l : Fin L) (k : Fin (2 ^ (l.1 + 1))) :
    dyadicUnfoldingRankProfile C l k ≤ maxUnfoldingRank C :=
  le_maxBondRank (dyadicUnfoldingRankProfile C) l k

/-- `glInterleavedGibbsDensity Δ μ lam β` belongs to `L^2([-B, B]^(2 ^ (μ * Δ)))`. -/
theorem memLp_glInterleavedGibbsDensity (Δ μ : ℕ) {lam β : ℝ} (hlam : 0 < lam)
    (hβ : 0 < β) (B : ℝ) :
    MemLp (glInterleavedGibbsDensity Δ μ lam β) 2 (boxMeasure (2 ^ (μ * Δ)) B) := by
  let V := glGridPotential Δ (2 ^ μ) lam
  have hZ : 0 < ∫ z, gibbsUnnormalizedDensity V β z :=
    gibbsPartition_glGridPotential_pos Δ (2 ^ μ) hlam hβ
  have hcont_map : Continuous (bitInterleaveToGridVec Δ μ) := by
    unfold bitInterleaveToGridVec
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_apply _)
  have hcont : Continuous (glInterleavedGibbsDensity Δ μ lam β) := by
    have hg : Continuous (gibbsDensity V β) := by
      rw [gibbsDensity_def]
      exact (Real.continuous_exp.comp
        (continuous_const.mul (contDiff_glGridPotential Δ (2 ^ μ) lam).continuous)).div_const _
    exact hg.comp hcont_map
  refine MemLp.of_bound hcont.aestronglyMeasurable
    (1 / ∫ z, gibbsUnnormalizedDensity V β z) (Filter.Eventually.of_forall fun y ↦ ?_)
  have hpos := gibbsDensity_pos (contDiff_glGridPotential Δ (2 ^ μ) lam).continuous β
    (integrable_gibbsUnnormalizedDensity_glGridPotential Δ (2 ^ μ) hlam hβ)
    (bitInterleaveToGridVec Δ μ y)
  rw [Real.norm_eq_abs, glInterleavedGibbsDensity_def, abs_of_pos hpos, gibbsDensity_apply,
    gibbsUnnormalizedDensity_apply]
  refine div_le_div_of_nonneg_right ?_ hZ.le
  exact Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (glGridPotential_nonneg Δ (2 ^ μ) hlam _))

/-- **Master Dyadic Ginzburg-Landau Fokker-Planck & FHT Theorem**:
for any `Δ ≥ 1`, `m = 2 ^ μ` (`μ ≥ 1`), `0 < lam`, `0 < β`, `0 ≤ T`, `0 < B`, and `q : ℕ`,
`gibbsDensity` solves `IsFokkerPlanckSolution` on `[0, T]`, its bit-interleaved density integrates
to `1`, and its optimal $L^2([-B, B]^d)$ degree-`q` Fourier truncation admits an exact
`HierarchicalTensorNetwork` representation with `O(d r^3)` parameter bound. -/
theorem glDyadicGibbsFHT {Δ μ : ℕ} (hΔ : 0 < Δ) (hμ : 0 < μ)
    {lam β T B : ℝ} (hlam : 0 < lam) (hβ : 0 < β) (hT : 0 ≤ T) (hB : 0 < B) (q : ℕ) :
    let V := glGridPotential Δ (2 ^ μ) lam
    let pInter := glInterleavedGibbsDensity Δ μ lam β
    let CStar := spectralCoeffTensor B q pInter
    (∀ x, 0 < gibbsDensity V β x) ∧ Integrable (gibbsDensity V β) ∧
    (∫ x, gibbsDensity V β x = 1) ∧
    IsFokkerPlanckSolution V β T (fun _ x ↦ gibbsDensity V β x) ∧
    Integrable pInter ∧ (∫ y, pInter y = 1) ∧
    (∀ C, ∫ y, (pInter y - spectralTruncation B q pInter y) ^ 2 ∂(boxMeasure (2 ^ (μ * Δ)) B) ≤
      ∫ y, (pInter y - functionalTensorEval (fourierSinCosBasis B q) C y) ^ 2
        ∂(boxMeasure (2 ^ (μ * Δ)) B)) ∧
    ∃ htn : HierarchicalTensorNetwork (μ * Δ) (2 * q + 1) (dyadicUnfoldingRankProfile CStar),
      htn.contractTensor = CStar ∧
      htn.evalFHT (fourierSinCosBasis B q) = spectralTruncation B q pInter ∧
      htn.paramCount ≤
        2 ^ (μ * Δ) * (2 * q + 1) * maxUnfoldingRank CStar +
          2 ^ (μ * Δ) * (maxUnfoldingRank CStar) ^ 3 := by
  intro V pInter CStar
  let pGibbs := gibbsDensity V β
  have hV_cd : ContDiff ℝ 2 V := (contDiff_glGridPotential Δ (2 ^ μ) lam).of_le le_top
  have hV_cont : Continuous V := hV_cd.continuous
  have hint_unnorm : Integrable (gibbsUnnormalizedDensity V β) :=
    integrable_gibbsUnnormalizedDensity_glGridPotential Δ (2 ^ μ) hlam hβ
  let perm : Fin ((2 ^ μ) ^ Δ) ≃ Fin (2 ^ (μ * Δ)) :=
    (gridIndexEquiv Δ (2 ^ μ)).symm.trans (bitInterleaveEquiv Δ μ)
  let meqv : (Fin (2 ^ (μ * Δ)) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin ((2 ^ μ) ^ Δ)) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin ((2 ^ μ) ^ Δ) ↦ ℝ) perm.symm).trans
      (MeasurableEquiv.toLp 2 (Fin ((2 ^ μ) ^ Δ) → ℝ))
  have hmp : MeasurePreserving meqv volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : Fin ((2 ^ μ) ^ Δ) ↦ ℝ) perm.symm).trans
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin ((2 ^ μ) ^ Δ))).symm
  have hmeqv_eq : ∀ y, bitInterleaveToGridVec Δ μ y = meqv y := fun y ↦ by
    apply (WithLp.equiv 2 (Fin ((2 ^ μ) ^ Δ) → ℝ)).injective; ext idx
    change y (perm idx) =
      ((MeasurableEquiv.piCongrLeft (fun _ : Fin ((2 ^ μ) ^ Δ) ↦ ℝ) perm.symm) y) idx
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]; simp
  have hpInter_eq : ∀ y, pInter y = pGibbs (meqv y) := fun y ↦ by
    change glInterleavedGibbsDensity Δ μ lam β y = gibbsDensity V β (meqv y)
    rw [glInterleavedGibbsDensity_def, hmeqv_eq]
  have hpGibbs_int : Integrable pGibbs := integrable_gibbsDensity β hint_unnorm
  have hpInter_int : Integrable pInter := by
    rw [show pInter = pGibbs ∘ meqv from funext hpInter_eq]
    exact (hmp.integrable_comp_emb meqv.measurableEmbedding).mpr hpGibbs_int
  have hpInter_one : ∫ y, pInter y = 1 := by
    simp_rw [hpInter_eq]
    rw [hmp.integral_comp meqv.measurableEmbedding, integral_gibbsDensity hV_cont β hint_unnorm]
  obtain ⟨htn, hhtn⟩ := exists_hierarchicalTensorNetwork_of_rank_le (Nat.mul_pos hμ hΔ)
    (dyadicUnfoldingRankProfile CStar) CStar (fun _ _ ↦ le_rfl)
  refine ⟨gibbsDensity_pos hV_cont β hint_unnorm, hpGibbs_int,
    integral_gibbsDensity hV_cont β hint_unnorm,
    isFokkerPlanckSolution_gibbsDensity hV_cd hβ hT,
    hpInter_int, hpInter_one,
    spectralTruncation_best_L2_approx hB q (memLp_glInterleavedGibbsDensity Δ μ hlam hβ B),
    htn, hhtn, ?_, htn.paramCount_le (dyadicUnfoldingRankProfile_le_max CStar)⟩
  ext y; rw [htn.evalFHT_def, hhtn, spectralTruncation_apply]

private lemma glBenchmarkOfEq {Δ μ : ℕ} (hΔ : 0 < Δ) (hμ : 0 < μ) {lam β T B : ℝ}
    (hlam : 0 < lam) (hβ : 0 < β) (hT : 0 ≤ T) (hB : 0 < B) (q : ℕ)
    {V : EuclideanSpace ℝ (Fin ((2 ^ μ) ^ Δ)) → ℝ} (hV : glGridPotential Δ (2 ^ μ) lam = V) :
    let pInter := glInterleavedGibbsDensity Δ μ lam β
    let CStar := spectralCoeffTensor B q pInter
    (∀ x, 0 < gibbsDensity V β x) ∧ Integrable (gibbsDensity V β) ∧ (∫ x, gibbsDensity V β x = 1) ∧
    IsFokkerPlanckSolution V β T (fun _ x ↦ gibbsDensity V β x) ∧
    (∀ C, ∫ y, (pInter y - spectralTruncation B q pInter y) ^ 2 ∂(boxMeasure (2 ^ (μ * Δ)) B) ≤
      ∫ y, (pInter y - functionalTensorEval (fourierSinCosBasis B q) C y) ^ 2
        ∂(boxMeasure (2 ^ (μ * Δ)) B)) ∧
    ∃ htn : HierarchicalTensorNetwork (μ * Δ) (2 * q + 1) (dyadicUnfoldingRankProfile CStar),
      htn.evalFHT (fourierSinCosBasis B q) = spectralTruncation B q pInter ∧
      htn.paramCount ≤
        2 ^ (μ * Δ) * (2 * q + 1) * maxUnfoldingRank CStar +
          2 ^ (μ * Δ) * (maxUnfoldingRank CStar) ^ 3 := by
  subst hV
  obtain ⟨hpos, hint, hone, hfp, _, _, hbest, htn, _, heval, hparam⟩ :=
    glDyadicGibbsFHT hΔ hμ hlam hβ hT hB q
  exact ⟨hpos, hint, hone, hfp, hbest, htn, heval, hparam⟩

/-- **1D Ginzburg-Landau Benchmark Theorem** (`m = 256, d = 256 = 2^8, lam = 1/100, β = 1/8,
B = 5/2`). -/
theorem gl1DPaperBenchmark {T : ℝ} (hT : 0 ≤ T) (q : ℕ) :
    let V1 := glPotential1D 256 (1 / 100)
    let pInter := glInterleavedGibbsDensity 1 8 (1 / 100) (1 / 8)
    let CStar := spectralCoeffTensor (5 / 2) q pInter
    (∀ x, 0 < gibbsDensity V1 (1 / 8) x) ∧ Integrable (gibbsDensity V1 (1 / 8)) ∧
    (∫ x, gibbsDensity V1 (1 / 8) x = 1) ∧
    IsFokkerPlanckSolution V1 (1 / 8) T (fun _ x ↦ gibbsDensity V1 (1 / 8) x) ∧
    (∀ C, ∫ y, (pInter y - spectralTruncation (5 / 2) q pInter y) ^ 2 ∂(boxMeasure 256 (5 / 2)) ≤
      ∫ y, (pInter y - functionalTensorEval (fourierSinCosBasis (5 / 2) q) C y) ^ 2
        ∂(boxMeasure 256 (5 / 2))) ∧
    ∃ htn : HierarchicalTensorNetwork 8 (2 * q + 1) (dyadicUnfoldingRankProfile CStar),
      htn.evalFHT (fourierSinCosBasis (5 / 2) q) = spectralTruncation (5 / 2) q pInter ∧
      htn.paramCount ≤
        256 * (2 * q + 1) * maxUnfoldingRank CStar + 256 * (maxUnfoldingRank CStar) ^ 3 :=
  glBenchmarkOfEq (Δ := 1) (μ := 8) (by decide) (by decide) (by norm_num) (by norm_num) hT
    (by norm_num) q <| funext fun x ↦ (glGridPotential_one_eq 256 (1 / 100) x).trans <|
      congrArg (glPotential1D 256 (1 / 100)) (by ext i; rfl)

/-- **2D Ginzburg-Landau Benchmark Theorem** (`m = 16, d = 256 = 2^8, lam = 3/100, β = 1/5,
B = 5/2`). -/
theorem gl2DPaperBenchmark {T : ℝ} (hT : 0 ≤ T) (q : ℕ) :
    let V2 := glPotential2D 16 (3 / 100)
    let pInter := glInterleavedGibbsDensity 2 4 (3 / 100) (1 / 5)
    let CStar := spectralCoeffTensor (5 / 2) q pInter
    (∀ x, 0 < gibbsDensity V2 (1 / 5) x) ∧ Integrable (gibbsDensity V2 (1 / 5)) ∧
    (∫ x, gibbsDensity V2 (1 / 5) x = 1) ∧
    IsFokkerPlanckSolution V2 (1 / 5) T (fun _ x ↦ gibbsDensity V2 (1 / 5) x) ∧
    (∀ C, ∫ y, (pInter y - spectralTruncation (5 / 2) q pInter y) ^ 2 ∂(boxMeasure 256 (5 / 2)) ≤
      ∫ y, (pInter y - functionalTensorEval (fourierSinCosBasis (5 / 2) q) C y) ^ 2
        ∂(boxMeasure 256 (5 / 2))) ∧
    ∃ htn : HierarchicalTensorNetwork 8 (2 * q + 1) (dyadicUnfoldingRankProfile CStar),
      htn.evalFHT (fourierSinCosBasis (5 / 2) q) = spectralTruncation (5 / 2) q pInter ∧
      htn.paramCount ≤
        256 * (2 * q + 1) * maxUnfoldingRank CStar + 256 * (maxUnfoldingRank CStar) ^ 3 :=
  glBenchmarkOfEq (Δ := 2) (μ := 4) (by decide) (by decide) (by norm_num) (by norm_num) hT
    (by norm_num) q (funext (glGridPotential_two_eq 16 (3 / 100)))

/-- **3D Ginzburg-Landau Benchmark Theorem** (`m = 8, d = 512 = 2^9, lam = 1/100, β = 1/10,
B = 5/2`). -/
theorem gl3DPaperBenchmark {T : ℝ} (hT : 0 ≤ T) (q : ℕ) :
    let V3 := glPotential3D 8 (1 / 100)
    let pInter := glInterleavedGibbsDensity 3 3 (1 / 100) (1 / 10)
    let CStar := spectralCoeffTensor (5 / 2) q pInter
    (∀ x, 0 < gibbsDensity V3 (1 / 10) x) ∧ Integrable (gibbsDensity V3 (1 / 10)) ∧
    (∫ x, gibbsDensity V3 (1 / 10) x = 1) ∧
    IsFokkerPlanckSolution V3 (1 / 10) T (fun _ x ↦ gibbsDensity V3 (1 / 10) x) ∧
    (∀ C, ∫ y, (pInter y - spectralTruncation (5 / 2) q pInter y) ^ 2 ∂(boxMeasure 512 (5 / 2)) ≤
      ∫ y, (pInter y - functionalTensorEval (fourierSinCosBasis (5 / 2) q) C y) ^ 2
        ∂(boxMeasure 512 (5 / 2))) ∧
    ∃ htn : HierarchicalTensorNetwork 9 (2 * q + 1) (dyadicUnfoldingRankProfile CStar),
      htn.evalFHT (fourierSinCosBasis (5 / 2) q) = spectralTruncation (5 / 2) q pInter ∧
      htn.paramCount ≤
        512 * (2 * q + 1) * maxUnfoldingRank CStar + 512 * (maxUnfoldingRank CStar) ^ 3 :=
  glBenchmarkOfEq (Δ := 3) (μ := 3) (by decide) (by decide) (by norm_num) (by norm_num) hT
    (by norm_num) q (funext (glGridPotential_three_eq 8 (1 / 100)))

end DiscretizedGinzburgLandau

/-! ### 5. Two-Point Correlation Function -/

section TwoPointCorrelation

/-- Normalized two-point Pearson correlation function
$\mathrm{Corr}_\mu(x_u, x_v) = \mathrm{Cov}_\mu(x_u, x_v) / (\sigma_\mu(x_u)\,\sigma_\mu(x_v))$
between coordinates `u` and `v` under a measure `μ` on `Fin d → ℝ`. -/
def twoPointCorr {d : ℕ} (μ : Measure (Fin d → ℝ)) (u v : Fin d) : ℝ :=
  covariance (fun x ↦ x u) (fun x ↦ x v) μ /
    (Real.sqrt (variance (fun x ↦ x u) μ) * Real.sqrt (variance (fun x ↦ x v) μ))
/-- Definitional formula for `twoPointCorr`. -/
theorem twoPointCorr_def {d : ℕ} (μ : Measure (Fin d → ℝ)) :
    twoPointCorr μ = fun u v ↦
      covariance (fun x ↦ x u) (fun x ↦ x v) μ /
        (Real.sqrt (variance (fun x ↦ x u) μ) * Real.sqrt (variance (fun x ↦ x v) μ)) := rfl
/-- Evaluation formula for `twoPointCorr`. -/
@[simp, grind =] theorem twoPointCorr_apply {d : ℕ} (μ : Measure (Fin d → ℝ)) (u v : Fin d) :
    twoPointCorr μ u v =
      covariance (fun x ↦ x u) (fun x ↦ x v) μ /
        (Real.sqrt (variance (fun x ↦ x u) μ) * Real.sqrt (variance (fun x ↦ x v) μ)) := rfl
/-- Symmetry of the two-point correlation function: `twoPointCorr μ u v = twoPointCorr μ v u`. -/
theorem twoPointCorr_comm {d : ℕ} (μ : Measure (Fin d → ℝ)) (u v : Fin d) :
    twoPointCorr μ u v = twoPointCorr μ v u := by
  rw [twoPointCorr_apply, twoPointCorr_apply, covariance_comm, mul_comm (Real.sqrt _)]
/-- Unit self-correlation `twoPointCorr μ u u = 1` whenever coordinate `u` has positive variance. -/
theorem twoPointCorr_self {d : ℕ} (μ : Measure (Fin d → ℝ)) (u : Fin d)
    (hvar : 0 < variance (fun x ↦ x u) μ) : twoPointCorr μ u u = 1 := by
  rw [twoPointCorr_apply, covariance_self (measurable_pi_apply u).aemeasurable,
    Real.mul_self_sqrt (variance_nonneg _ _), div_self hvar.ne']

/-- Cauchy-Schwarz inequality `(cov[X, Y; μ]) ^ 2 ≤ Var[X; μ] * Var[Y; μ]` on finite measures. -/
theorem sq_covariance_le_variance_mul_variance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    (covariance X Y μ) ^ 2 ≤ variance X μ * variance Y μ := by
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * variance X μ + 2 * t * covariance X Y μ + variance Y μ := by
    have hnn : 0 ≤ variance (t • X + Y) μ := variance_nonneg _ _
    rw [variance_add (hX.const_smul t) hY, variance_smul, covariance_smul_left] at hnn; linarith
  by_cases hvx : variance X μ = 0
  · by_cases hcov : covariance X Y μ = 0
    · simp [hvx, hcov]
    · exfalso
      have hq := hquad (-(variance Y μ + 1) / (2 * covariance X Y μ))
      rw [hvx, mul_zero, zero_add] at hq
      have hsim : 2 * (-(variance Y μ + 1) / (2 * covariance X Y μ)) * covariance X Y μ =
          -(variance Y μ + 1) := by field_simp [hcov]
      linarith
  · have hvx_pos : 0 < variance X μ := lt_of_le_of_ne (variance_nonneg X μ) (Ne.symm hvx)
    have hmul := mul_nonneg (hquad (-covariance X Y μ / variance X μ)) hvx_pos.le
    have hident : ((-covariance X Y μ / variance X μ) ^ 2 * variance X μ +
        2 * (-covariance X Y μ / variance X μ) * covariance X Y μ + variance Y μ) * variance X μ =
        variance X μ * variance Y μ - (covariance X Y μ) ^ 2 := by field_simp [hvx]; ring
    linarith
/-- Cauchy-Schwarz bound `|twoPointCorr μ u v| ≤ 1` for any probability measure `μ` on `Fin d → ℝ`
with finite second moments at coordinates `u` and `v`. -/
theorem abs_twoPointCorr_le_one {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    {u v : Fin d} (hu : MemLp (fun x ↦ x u) 2 μ) (hv : MemLp (fun x ↦ x v) 2 μ) :
    |twoPointCorr μ u v| ≤ 1 := by
  rw [twoPointCorr_apply, abs_div]
  set D := Real.sqrt (variance (fun x ↦ x u) μ) * Real.sqrt (variance (fun x ↦ x v) μ)
  have hD_nonneg : 0 ≤ D := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [abs_of_nonneg hD_nonneg]
  by_cases hD0 : D = 0
  · rw [hD0, div_zero]; exact zero_le_one
  · rw [div_le_one (lt_of_le_of_ne hD_nonneg (Ne.symm hD0))]
    have hcs := sq_covariance_le_variance_mul_variance hu hv
    have hD_sq : D ^ 2 = variance (fun x ↦ x u) μ * variance (fun x ↦ x v) μ := by
      dsimp [D]
      rw [mul_pow, Real.sq_sqrt (variance_nonneg _ _), Real.sq_sqrt (variance_nonneg _ _)]
    rw [← hD_sq] at hcs; exact abs_le.mpr (abs_le_of_sq_le_sq' hcs hD_nonneg)

end TwoPointCorrelation

/-! ### 6. Missing Marginal Denominator Counterexample in Sequential Conditioning -/

section MarginalDenominatorCounterexample

/-- Standard univariate Gaussian density $(2\pi)^{-1/2} \exp(-t^2 / 2)$. -/
def gaussianDensity1DWitness (t : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * t ^ 2)
/-- Smooth normalized 2D isotropic Gaussian density
$p(x_1, x_2) = (2\pi)^{-1} \exp(-(x_1^2 + x_2^2) / 2)$ on `Fin 2 → ℝ`. -/
def gaussianDensity2DWitness (x : Fin 2 → ℝ) : ℝ :=
  gaussianDensity1DWitness (x 0) * gaussianDensity1DWitness (x 1)

/-- Counterexample witness for the omitted marginal denominator in sequential conditional sampling:
`gaussianDensity2DWitness` is smooth, nonnegative, globally integrable, and integrates to `1`, yet
at `a₁ = 0` its 1-coordinate marginal `prefixMarginal p 1 _ ![0] = (2 * π)⁻¹.sqrt` lies in
`(0, 1)`, so `x₂ ↦ prefixMarginal p 2 _ ![0, x₂]` integrates to `prefixMarginal p 1 _ ![0] ≠ 1`
and differs from `seqConditionalDensity p 1 _ ![0]`. -/
theorem prefixMarginal_ne_seqConditionalDensity_witness :
    let p := gaussianDensity2DWitness
    let a₁ : ℝ := 0
    ContDiff ℝ ⊤ p ∧ (∀ x, 0 ≤ p x) ∧ Integrable p ∧ (∫ x, p x = 1) ∧
    0 < prefixMarginal p 1 (by decide) ![a₁] ∧ prefixMarginal p 1 (by decide) ![a₁] ≠ 1 ∧
    (∫ x₂ : ℝ, prefixMarginal p 2 (le_refl 2) ![a₁, x₂]) =
      prefixMarginal p 1 (by decide) ![a₁] ∧
    (∫ x₂ : ℝ, prefixMarginal p 2 (le_refl 2) ![a₁, x₂]) ≠ 1 ∧
    (fun x₂ : ℝ ↦ prefixMarginal p 2 (le_refl 2) ![a₁, x₂]) ≠
      seqConditionalDensity p 1 (le_refl 2) ![a₁] ∧
    (∫ x₂ : ℝ, seqConditionalDensity p 1 (le_refl 2) ![a₁] x₂ = 1) ∧
    (∀ x : Fin 2 → ℝ,
      ∏ k : Fin 2, seqConditionalDensity p k.1 k.isLt
        (fun i : Fin k.1 ↦ x ⟨i.1, by omega⟩) (x k) = p x) := by
  intro p a₁
  have h2π : 0 < 2 * Real.pi := Real.two_pi_pos
  have hφ_pos : ∀ t, 0 < gaussianDensity1DWitness t := fun t ↦ by
    unfold gaussianDensity1DWitness; positivity
  have hφ_cd : ContDiff ℝ ⊤ gaussianDensity1DWitness := by
    unfold gaussianDensity1DWitness
    exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.pow 2)))
  have hφ_int : Integrable gaussianDensity1DWitness := by
    unfold gaussianDensity1DWitness
    exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  have hφ_one : ∫ t : ℝ, gaussianDensity1DWitness t = 1 := by
    unfold gaussianDensity1DWitness
    rw [integral_const_mul, integral_gaussian (1 / 2 : ℝ),
      show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring, inv_mul_cancel₀ (by positivity)]
  have hp_prod : p = fun x : Fin 2 → ℝ ↦ ∏ i : Fin 2, gaussianDensity1DWitness (x i) := by
    ext x; simp [p, gaussianDensity2DWitness, Fin.prod_univ_two]
  let proj0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  let proj1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  have hp_cd : ContDiff ℝ ⊤ p := (hφ_cd.comp proj0.contDiff).mul (hφ_cd.comp proj1.contDiff)
  have hp_pos : ∀ x, 0 < p x := fun x ↦ mul_pos (hφ_pos (x 0)) (hφ_pos (x 1))
  have hp_int : Integrable p := by rw [hp_prod]; exact Integrable.fintype_prod fun _ ↦ hφ_int
  have hp_one : ∫ x, p x = 1 := by
    rw [hp_prod, integral_fintype_prod_volume_eq_pow, hφ_one, one_pow]
  have hmarg1 : ∀ y : ℝ, prefixMarginal p 1 (by decide) ![y] = gaussianDensity1DWitness y := by
    intro y; rw [prefixMarginal_def]
    have hslice : (fun b : Fin (2 - 1) → ℝ ↦ p (combinePrefixSuffix (by decide) ![y] b)) =
        fun b : Fin 1 → ℝ ↦ gaussianDensity1DWitness y *
          ∏ i : Fin 1, gaussianDensity1DWitness (b i) := by
      ext b; simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]; rfl
    rw [hslice, integral_const_mul, integral_fintype_prod_volume_eq_pow, hφ_one, one_pow, mul_one]
  have ha₁_val : prefixMarginal p 1 (by decide) ![a₁] = (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [hmarg1 a₁]; simp [gaussianDensity1DWitness, a₁]
  have ha₁_pos : 0 < prefixMarginal p 1 (by decide) ![a₁] := by rw [ha₁_val]; positivity
  have ha₁_ne_one : prefixMarginal p 1 (by decide) ![a₁] ≠ 1 := by
    rw [ha₁_val]; exact ne_of_lt <| inv_lt_one_of_one_lt₀ <|
      Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.two_le_pi])
  have hsnoc_eq : ∀ x₂ : ℝ, Fin.snoc ![a₁] x₂ = ![a₁, x₂] := fun x₂ ↦ by ext i; fin_cases i <;> rfl
  have hint_joint : ∫ x₂ : ℝ, prefixMarginal p 2 (le_refl 2) ![a₁, x₂] =
      prefixMarginal p 1 (by decide) ![a₁] := by
    simp_rw [← hsnoc_eq]
    exact (integral_prefixMarginal_snoc (integrable_slice_of_prefixMarginal_ne_zero ha₁_pos.ne')).2
  have hcond_one : ∫ x₂ : ℝ, seqConditionalDensity p 1 (le_refl 2) ![a₁] x₂ = 1 :=
    integral_seqConditionalDensity_eq_one (le_refl 2) ha₁_pos.ne'
  have hfun_ne : (fun x₂ : ℝ ↦ prefixMarginal p 2 (le_refl 2) ![a₁, x₂]) ≠
      seqConditionalDensity p 1 (le_refl 2) ![a₁] := fun heq ↦ by
    have hint_eq := congrArg (fun f : ℝ → ℝ ↦ ∫ x₂ : ℝ, f x₂) heq
    rw [hint_joint, hcond_one] at hint_eq; exact ha₁_ne_one hint_eq
  refine ⟨hp_cd, fun x ↦ (hp_pos x).le, hp_int, hp_one, ha₁_pos, ha₁_ne_one, hint_joint,
    hint_joint.trans_ne ha₁_ne_one, hfun_ne, hcond_one, fun x ↦ ?_⟩
  refine prod_seqConditionalDensity_eq hp_one fun k hk ↦ ?_
  interval_cases k
  · rw [show (fun i : Fin 0 ↦ x ⟨i.1, by omega⟩) = ![] from funext fun i ↦ Fin.elim0 i,
      prefixMarginal_zero, hp_one]; exact one_ne_zero
  · rw [show (fun i : Fin 1 ↦ x ⟨i.1, by omega⟩) = ![x 0] from funext fun i ↦ by fin_cases i; rfl,
      hmarg1 (x 0)]; exact (hφ_pos (x 0)).ne'

end MarginalDenominatorCounterexample

end Papers.arxiv_2312_07455
