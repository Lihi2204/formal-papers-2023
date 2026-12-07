module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuanle Zhao, Yue Sun, Tielin Zhang, Bo Xu,
   "Enhancing Solutions for Complex PDEs: Introducing Complementary Convolution and Equivariant
   Attention in Fourier Neural Operators", arXiv:2311.12902 (v2),
   https://arxiv.org/abs/2311.12902v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12902.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.SpecialFunctions.Erf.Basic

/-!
# Hierarchical AE-FNO Architecture, Discrete Equivariance, and PDE Benchmarks (`arXiv:2311.12902v2`)

Formalizes the GELU activation identities, 2D discrete periodic translation equivariance of the
CBAM attention and convolutional-residual Fourier blocks, 4-scale hierarchical AE-FNO
instantiation, normalized MSE metric properties, and PDE benchmark bounds and classical solution
witnesses from Zhao, Sun, Zhang, and Xu (`arXiv:2311.12902v2`), using standard Lean axioms:

1. **GELU activation properties (`main.tex:353`)**:
   `gelu_zero`, `gelu_eq_erf`, `gelu_sub_gelu_neg`, `hasDerivAt_gelu`, and `contDiff_gelu`.
2. **2D discrete periodic translation equivariance (`main.tex:318, 350-366`, Eqs. (9)-(10),
   `figures/fig2.pdf`)**:
   `gridShift2D_zero`, `gridShift2D_add`, `gap2D_gridShift2D`, `channelAttention2D_gridShift2D`,
   `conv2DCirc_gridShift2D`, `spatialAttention2D_gridShift2D`, `cbamAttentionBlock_gridShift2D`,
   `pointwiseMLP2D_gridShift2D`, and `convResidualFourierBlock2D_gridShift2D`.
3. **4-scale hierarchical AE-FNO architecture (`appendix.tex:172-225`, Table 6, Eqs. (22)-(23),
   `figures/fig2.pdf`)**:
   `maxPool2D_le`, `bilinearInterp2D_const`, and `hierarchicalAEFNO4_witness`.
4. **Evaluation metric `normalizedMSE` (`main.tex:407-409`, Eq. (11))**:
   `normalizedMSE_nonneg`, `normalizedMSE_self`, `normalizedMSE_eq_zero_iff`,
   `normalizedMSE_smul`, and `exists_normalizedMSE_witness`.
5. **PDE benchmark bounds and classical solution witnesses (`main.tex:422-498`,
   `appendix.tex:13-60`, Eqs. (12)-(16))**:
   `trigMultiscaleCoeff_bounds`, `twoPhaseCoeff_mem_range`, `exists_ellipticDarcy_witness`,
   `exists_vorticityNS2D_witness`, `exists_elastodynamics_witness`,
   `isClassicalPipeFlowOn_iff_navierStokes`, and `exists_pipeFlow_witness`.

## Main declarations

* `gelu_zero`, `gelu_eq_erf`, `gelu_sub_gelu_neg`, `hasDerivAt_gelu`, `contDiff_gelu`
* `gap2D_gridShift2D`, `channelAttention2D_gridShift2D`, `conv2DCirc_gridShift2D`,
  `spatialAttention2D_gridShift2D`, `cbamAttentionBlock_gridShift2D`,
  `pointwiseMLP2D_gridShift2D`, `convResidualFourierBlock2D_gridShift2D`
* `maxPool2D_le`, `bilinearInterp2D_const`, `hierarchicalAEFNO4_witness`
* `normalizedMSE_nonneg`, `normalizedMSE_self`, `normalizedMSE_eq_zero_iff`,
  `normalizedMSE_smul`, `exists_normalizedMSE_witness`
* `trigMultiscaleCoeff_bounds`, `twoPhaseCoeff_mem_range`, `exists_ellipticDarcy_witness`,
  `exists_vorticityNS2D_witness`, `exists_elastodynamics_witness`,
  `isClassicalPipeFlowOn_iff_navierStokes`, `exists_pipeFlow_witness`

## Source correspondence

* `main.tex:353` (GELU activation): `gelu_zero`, `gelu_eq_erf`, `gelu_sub_gelu_neg`,
  `hasDerivAt_gelu`, `contDiff_gelu`.
* `main.tex:318, 350-366` (Equations (9)-(10) and `figures/fig2.pdf`): `gridShift2D_zero`,
  `gridShift2D_add`, `gap2D_gridShift2D`, `channelAttention2D_gridShift2D`,
  `conv2DCirc_gridShift2D`, `spatialAttention2D_gridShift2D`, `cbamAttentionBlock_gridShift2D`,
  `pointwiseMLP2D_gridShift2D`, `convResidualFourierBlock2D_gridShift2D`.
* `appendix.tex:172-225` (Table 6 and Equations (22)-(23), `figures/fig2.pdf`): `maxPool2D_le`,
  `bilinearInterp2D_const`, `hierarchicalAEFNO4_witness`.
* `main.tex:407-409` (Equation (11)): `normalizedMSE_nonneg`, `normalizedMSE_self`,
  `normalizedMSE_eq_zero_iff`, `normalizedMSE_smul`, `exists_normalizedMSE_witness`.
* `main.tex:422-498` and `appendix.tex:13-60` (Equations (12)-(16)): `trigMultiscaleCoeff_bounds`,
  `twoPhaseCoeff_mem_range`, `exists_ellipticDarcy_witness`, `exists_vorticityNS2D_witness`,
  `exists_elastodynamics_witness`, `isClassicalPipeFlowOn_iff_navierStokes`,
  `exists_pipeFlow_witness`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory Real Set
open scoped FourierTransform InnerProductSpace Matrix

namespace Papers.arxiv_2311_12902

/-! ### GELU Activation Properties -/

section GeluProperties

/-- `GELU(0) = 0` (`main.tex:353`). -/
theorem gelu_zero : gelu 0 = 0 := by
  rw [gelu_apply, zero_mul]

/-- Error-function representation `GELU(x) = x * (1 + erf(x / √2)) / 2` (`main.tex:353`). -/
theorem gelu_eq_erf (x : ℝ) :
    gelu x = x * (1 + TauCeti.Real.erf (x / Real.sqrt 2)) / 2 := by
  rw [gelu_apply, TauCeti.Probability.cdf_gaussianReal_zero_one, mul_div_assoc]

/-- Odd-part identity `GELU(x) - GELU(-x) = x` following from `Φ(-x) = 1 - Φ(x)`. -/
theorem gelu_sub_gelu_neg (x : ℝ) : gelu x - gelu (-x) = x := by
  rw [gelu_apply, gelu_apply, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  ring

/-- Derivative of `GELU(x) = x * Φ(x)`: `GELU'(x) = Φ(x) + x * φ(x)` where `φ` is the standard
normal density (`main.tex:353`). -/
theorem hasDerivAt_gelu (x : ℝ) :
    HasDerivAt gelu
      (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x +
        x * ProbabilityTheory.gaussianPDFReal 0 1 x) x := by
  have hfn : gelu = fun y ↦ y * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) y :=
    funext gelu_apply
  rw [hfn]
  simpa only [one_mul] using
    (hasDerivAt_id' x).fun_mul (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x)

/-- Smoothness (`C^∞`) of the GELU activation function (`main.tex:353`). -/
theorem contDiff_gelu : ContDiff ℝ (⊤ : ℕ∞) gelu := by
  have herf : ContDiff ℝ (⊤ : ℕ∞) TauCeti.Real.erf := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨TauCeti.Real.differentiable_erf, ?_⟩
    rw [TauCeti.Real.deriv_erf]
    exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_id.pow 2).neg)
  have hfn : gelu = fun x ↦ x * (1 + TauCeti.Real.erf (x / Real.sqrt 2)) / 2 :=
    funext gelu_eq_erf
  rw [hfn]
  exact (contDiff_id.mul
    (contDiff_const.add (herf.comp (contDiff_id.div_const (Real.sqrt 2))))).div_const 2

end GeluProperties

/-! ### 2D Discrete Periodic Translation Equivariance -/

section DiscreteEquivariance

/-- Shifting a 2D feature grid by `(0, 0)` leaves it unchanged. -/
@[simp]
theorem gridShift2D_zero {H W C : ℕ} [NeZero H] [NeZero W] (X : Fin H → Fin W → Fin C → ℝ) :
    gridShift2D (0, 0) X = X := by
  funext i j c
  simp [gridShift2D_apply]

/-- Composition law for 2D periodic grid shifts. -/
theorem gridShift2D_add {H W C : ℕ} (s₁ s₂ : Fin H × Fin W) (X : Fin H → Fin W → Fin C → ℝ) :
    gridShift2D (s₁.1 + s₂.1, s₁.2 + s₂.2) X = gridShift2D s₁ (gridShift2D s₂ X) := by
  rcases H with _ | H
  · exact Fin.elim0 s₁.1
  rcases W with _ | W
  · exact Fin.elim0 s₁.2
  funext i j c
  simp [gridShift2D_apply, sub_sub]

/-- Global Average Pooling (`gap2D`) is invariant under 2D periodic translations
(`main.tex:318`). -/
theorem gap2D_gridShift2D {H W C : ℕ} (s : Fin H × Fin W)
    (X : Fin H → Fin W → Fin C → ℝ) :
    gap2D (gridShift2D s X) = gap2D X := by
  rcases H with _ | H
  · exact Fin.elim0 s.1
  rcases W with _ | W
  · exact Fin.elim0 s.2
  funext c
  simp only [gap2D_apply, gridShift2D_apply]
  congr 1
  have hrow : ∀ i : Fin (H + 1),
      (∑ j : Fin (W + 1), X (i - s.1) (j - s.2) c) =
        ∑ j : Fin (W + 1), X (i - s.1) j c :=
    fun i ↦ Equiv.sum_comp (Equiv.subRight s.2) (fun j ↦ X (i - s.1) j c)
  simp_rw [hrow]
  exact Equiv.sum_comp (Equiv.subRight s.1) (fun i ↦ ∑ j : Fin (W + 1), X i j c)

/-- Squeeze-and-Excitation channel attention (`channelAttention2D`) is invariant under 2D periodic
translations (`main.tex:318, 361`). -/
theorem channelAttention2D_gridShift2D {H W C C_hid : ℕ}
    (W1 : Matrix (Fin C_hid) (Fin C) ℝ) (b1 : Fin C_hid → ℝ)
    (W2 : Matrix (Fin C) (Fin C_hid) ℝ) (b2 : Fin C → ℝ)
    (s : Fin H × Fin W) (X : Fin H → Fin W → Fin C → ℝ) :
    channelAttention2D W1 b1 W2 b2 (gridShift2D s X) = channelAttention2D W1 b1 W2 b2 X := by
  funext c
  simp only [channelAttention2D_apply, gap2D_gridShift2D]

/-- 2D circular multi-channel convolution (`conv2DCirc`) is equivariant under 2D periodic
translations (`main.tex:318, 351`). -/
theorem conv2DCirc_gridShift2D {H W C_in C_out K_h K_w : ℕ} [NeZero H] [NeZero W]
    (weight : Fin C_out → Fin C_in → Fin K_h → Fin K_w → ℝ) (bias : Fin C_out → ℝ)
    (s : Fin H × Fin W) (X : Fin H → Fin W → Fin C_in → ℝ) :
    conv2DCirc weight bias (gridShift2D s X) = gridShift2D s (conv2DCirc weight bias X) := by
  funext i j c_out
  simp only [conv2DCirc_apply, gridShift2D_apply, sub_add_eq_add_sub]

/-- Spatial attention (`spatialAttention2D`) is equivariant under 2D periodic translations
(`main.tex:318, 362`). -/
theorem spatialAttention2D_gridShift2D {H W C K_h K_w : ℕ} [NeZero H] [NeZero W]
    (weight : Fin 1 → Fin C → Fin K_h → Fin K_w → ℝ) (bias : Fin 1 → ℝ)
    (s : Fin H × Fin W) (X : Fin H → Fin W → Fin C → ℝ) (i : Fin H) (j : Fin W) :
    spatialAttention2D weight bias (gridShift2D s X) i j =
      spatialAttention2D weight bias X (i - s.1) (j - s.2) := by
  simp only [spatialAttention2D_apply, conv2DCirc_gridShift2D, gridShift2D_apply]

/-- Serial CBAM channel-spatial attention block (`cbamAttentionBlock`) is equivariant under 2D
periodic translations (`main.tex:360-366`, Eq. (10), `figures/fig2.pdf`). -/
theorem cbamAttentionBlock_gridShift2D {H W C C_hid K_h K_w : ℕ} [NeZero H] [NeZero W]
    (W1 : Matrix (Fin C_hid) (Fin C) ℝ) (b1 : Fin C_hid → ℝ)
    (W2 : Matrix (Fin C) (Fin C_hid) ℝ) (b2 : Fin C → ℝ)
    (spatialW : Fin 1 → Fin C → Fin K_h → Fin K_w → ℝ) (spatialB : Fin 1 → ℝ)
    (s : Fin H × Fin W) (a : Fin H → Fin W → Fin C → ℝ) :
    cbamAttentionBlock W1 b1 W2 b2 spatialW spatialB (gridShift2D s a) =
      gridShift2D s (cbamAttentionBlock W1 b1 W2 b2 spatialW spatialB a) := by
  funext i j c
  simp only [cbamAttentionBlock_apply, gridShift2D_apply, channelAttention2D_gridShift2D]
  have hshift :
      (fun p q ch ↦ channelAttention2D W1 b1 W2 b2 a ch * a (p - s.1) (q - s.2) ch) =
        gridShift2D s (fun p q ch ↦ channelAttention2D W1 b1 W2 b2 a ch * a p q ch) := by
    funext p q ch
    simp [gridShift2D_apply]
  rw [hshift, spatialAttention2D_gridShift2D]

/-- Pointwise channel-mixing MLP (`pointwiseMLP2D`) is equivariant under 2D periodic translations
(`figures/fig2.pdf`). -/
theorem pointwiseMLP2D_gridShift2D {H W C_in C_hid C_out : ℕ}
    (W1 : Matrix (Fin C_hid) (Fin C_in) ℝ) (b1 : Fin C_hid → ℝ)
    (W2 : Matrix (Fin C_out) (Fin C_hid) ℝ) (b2 : Fin C_out → ℝ)
    (s : Fin H × Fin W) (X : Fin H → Fin W → Fin C_in → ℝ) :
    pointwiseMLP2D W1 b1 W2 b2 (gridShift2D s X) =
      gridShift2D s (pointwiseMLP2D W1 b1 W2 b2 X) := by
  funext i j c
  simp only [pointwiseMLP2D_apply, gridShift2D_apply]

/-- Convolutional-Residual 2D Fourier Layer (`convResidualFourierBlock2D`) is equivariant under 2D
periodic translations (`main.tex:351`, Eq. (10), `figures/fig2.pdf`). -/
theorem convResidualFourierBlock2D_gridShift2D {H W C K_h K_w : ℕ} [NeZero H] [NeZero W]
    (convW : Fin C → Fin C → Fin K_h → Fin K_w → ℝ) (convB : Fin C → ℝ)
    (specR : Fin C → Fin C → Fin H × Fin W → ℂ)
    (s : Fin H × Fin W) (v : Fin H → Fin W → Fin C → ℝ) :
    convResidualFourierBlock2D convW convB specR (gridShift2D s v) =
      gridShift2D s (convResidualFourierBlock2D convW convB specR v) := by
  funext i j c_out
  simp only [convResidualFourierBlock2D_apply, conv2DCirc_gridShift2D, gridShift2D_apply]
  congr 2
  set Y : Fin H × Fin W → ℂ := fun k ↦
    ∑ c_in : Fin C, specR c_out c_in k *
      (Matrix.unitaryDFT2D H W *ᵥ (fun p : Fin H × Fin W ↦ (v p.1 p.2 c_in : ℂ))) k
  set Z : Fin H × Fin W → ℂ := (Matrix.unitaryDFT2D H W)ᴴ *ᵥ Y
  have hY :
      (fun k ↦ ∑ c_in : Fin C, specR c_out c_in k *
        (Matrix.unitaryDFT2D H W *ᵥ
          (fun p : Fin H × Fin W ↦ (v (p.1 - s.1) (p.2 - s.2) c_in : ℂ))) k) =
        Matrix.unitaryDFT2D H W *ᵥ Matrix.circShift2D s Z := by
    ext k
    rw [Matrix.unitaryDFT2D_mulVec_circShift2D, Matrix.unitaryDFT2D_mulVec_conjTranspose_self]
    simp only [Y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c_in _ ↦ ?_
    have hshift : (fun p : Fin H × Fin W ↦ (v (p.1 - s.1) (p.2 - s.2) c_in : ℂ)) =
        Matrix.circShift2D s (fun p : Fin H × Fin W ↦ (v p.1 p.2 c_in : ℂ)) := by
      ext p
      simp [Matrix.circShift2D_apply]
    rw [hshift, Matrix.unitaryDFT2D_mulVec_circShift2D]
    ring
  rw [hY, Matrix.unitaryDFT2D_conjTranspose_mulVec_self, Matrix.circShift2D_apply]

end DiscreteEquivariance

/-! ### 4-Scale Hierarchical AE-FNO Architecture -/

section HierarchicalArchitecture

/-- Top-left pointwise lower bound for `2 × 2` stride-2 max pooling (`appendix.tex:195, 211`). -/
theorem maxPool2D_le {H W C : ℕ} (X : Fin (2 * H) → Fin (2 * W) → Fin C → ℝ)
    (i : Fin H) (j : Fin W) (c : Fin C) :
    X ⟨2 * i.1, by omega⟩ ⟨2 * j.1, by omega⟩ c ≤ maxPool2D X i j c := by
  rw [maxPool2D_apply]
  exact le_trans (le_max_left _ _) (le_max_left _ _)

/-- Bilinear `2×` upsampling preserves spatially constant feature maps (`appendix.tex:220, 225`). -/
theorem bilinearInterp2D_const {H W C : ℕ} (v : Fin C → ℝ)
    (i : Fin (2 * H)) (j : Fin (2 * W)) (c : Fin C) :
    bilinearInterp2D (fun _ _ c' ↦ v c') i j c = v c := by
  rw [bilinearInterp2D_apply]
  ring

private def constCh0 {H W C : ℕ} [NeZero C] (val : ℝ) : Fin H → Fin W → Fin C → ℝ :=
  fun _ _ c ↦ if c = 0 then val else 0

private def unitDownW (C_in C_out : ℕ) [NeZero C_in] [NeZero C_out] :
    Fin C_out → Fin C_in → Fin 1 → Fin 1 → ℝ :=
  fun cOut cIn _ _ ↦ if cOut = 0 ∧ cIn = 0 then 1 else 0

private def unitUpW (C_hi C_lo C_out : ℕ) [NeZero (C_hi + C_lo)] [NeZero C_out] :
    Fin C_out → Fin (C_hi + C_lo) → Fin 1 → Fin 1 → ℝ :=
  fun cOut cIn _ _ ↦ if cOut = 0 ∧ cIn = 0 then 1 else 0

private def unitMlpW (R C : ℕ) [NeZero R] [NeZero C] : Matrix (Fin R) (Fin C) ℝ :=
  Matrix.of fun r c ↦ if r = 0 ∧ c = 0 then 1 else 0

private def unitSpatialW (C : ℕ) [NeZero C] : Fin 1 → Fin C → Fin 1 → Fin 1 → ℝ :=
  fun _ c _ _ ↦ if c = 0 then 1 else 0

private def unitSpecR (H W C : ℕ) [NeZero H] [NeZero W] [NeZero C] (dLow : ℕ) :
    Fin C → Fin C → Fin H × Fin W → ℂ :=
  fun cOut cIn k ↦
    if k.1.1 < dLow ∧ k.2.1 < dLow ∧ cOut = 0 ∧ cIn = 0 ∧ k = (0, 0) then 1 else 0

private lemma downsample2D_constCh0 {H W C_in C_out : ℕ}
    [NeZero H] [NeZero W] [NeZero C_in] [NeZero C_out] (val : ℝ) :
    downsample2D (unitDownW C_in C_out) 0
      (constCh0 (H := 2 * H) (W := 2 * W) (C := C_in) val) =
      constCh0 (H := H) (W := W) (C := C_out) val := by
  funext i j cOut
  simp only [downsample2D_apply, conv2DCirc_apply, maxPool2D_apply, constCh0, unitDownW,
    Pi.zero_apply, add_zero, max_self, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton]
  by_cases hc : cOut = 0
  · subst hc
    simp
  · simp [hc]

private lemma scaleBlock2D_constCh0 {H W C C_hid : ℕ}
    [NeZero H] [NeZero W] [NeZero C] [NeZero C_hid]
    {dLow : ℕ} (hdLow : 0 < dLow) {val : ℝ} (hval : 0 < val) :
    ∃ val' : ℝ, 0 < val' ∧
      pointwiseMLP2D (unitMlpW C_hid C) 0 (unitMlpW C C_hid) 0
        (convResidualFourierBlock2D (unitDownW C C) 0 (unitSpecR H W C dLow)
          (cbamAttentionBlock (unitMlpW C_hid C) 0 (unitMlpW C C_hid) 0
            (unitSpatialW C) 0 (constCh0 (H := H) (W := W) (C := C) val))) =
        constCh0 (H := H) (W := W) (C := C) val' := by
  have hHW : ((H * W : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mul_ne_zero (NeZero.ne H) (NeZero.ne W))
  have hgap :
      gap2D (constCh0 (H := H) (W := W) (C := C) val) = fun c ↦ if c = 0 then val else 0 := by
    funext c
    simp only [gap2D_apply, constCh0, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
    rw [← mul_assoc, mul_div_cancel_left₀ _ (by exact_mod_cast hHW)]
  have hca : channelAttention2D (unitMlpW C_hid C) 0 (unitMlpW C C_hid) 0
      (constCh0 (H := H) (W := W) (C := C) val) 0 = Real.sigmoid (gelu val) := by
    rw [channelAttention2D_apply, hgap]
    simp [unitMlpW]
  set val₁ : ℝ := Real.sigmoid (gelu val) * val
  have hval₁ : 0 < val₁ := mul_pos (Real.sigmoid_pos _) hval
  have hac :
      (fun p q ch ↦
        channelAttention2D (unitMlpW C_hid C) 0 (unitMlpW C C_hid) 0
          (constCh0 (H := H) (W := W) (C := C) val) ch *
        constCh0 (H := H) (W := W) (C := C) val p q ch) =
      constCh0 (H := H) (W := W) (C := C) val₁ := by
    funext p q ch
    by_cases hch : ch = 0
    · subst hch
      rw [hca]
      simp [constCh0, val₁]
    · simp [constCh0, hch]
  have hsa : ∀ i j,
      spatialAttention2D (unitSpatialW C) 0 (constCh0 (H := H) (W := W) (C := C) val₁) i j =
        Real.sigmoid val₁ := by
    intro i j
    simp [spatialAttention2D_apply, conv2DCirc_apply, unitSpatialW, constCh0]
  set val₂ : ℝ := Real.sigmoid val₁ * val₁ + val
  have hval₂ : 0 < val₂ := add_pos (mul_pos (Real.sigmoid_pos _) hval₁) hval
  have hcbam :
      cbamAttentionBlock (unitMlpW C_hid C) 0 (unitMlpW C C_hid) 0
        (unitSpatialW C) 0 (constCh0 (H := H) (W := W) (C := C) val) =
      constCh0 (H := H) (W := W) (C := C) val₂ := by
    funext i j c
    rw [cbamAttentionBlock_apply, hac, hsa]
    by_cases hc : c = 0
    · subst hc
      rw [hca]
      simp [constCh0, val₁, val₂]
    · simp [constCh0, hc]
  set val₃ : ℝ := gelu (val₂ + val₂)
  have hval₃ : 0 < val₃ := by
    dsimp only [val₃]
    rw [gelu_apply]
    exact mul_pos (add_pos hval₂ hval₂)
      (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _)
  have hconvR :
      convResidualFourierBlock2D (unitDownW C C) 0 (unitSpecR H W C dLow)
        (constCh0 (H := H) (W := W) (C := C) val₂) =
      constCh0 (H := H) (W := W) (C := C) val₃ := by
    funext i j cOut
    rw [convResidualFourierBlock2D_apply]
    by_cases hc : cOut = 0
    · subst hc
      have hconv :
          conv2DCirc (unitDownW C C) 0 (constCh0 (H := H) (W := W) (C := C) val₂) i j 0 = val₂ := by
        simp [conv2DCirc_apply, unitDownW, constCh0]
      have hsqrtHW :
          (Real.sqrt ((H * W : ℕ) : ℝ) : ℂ) = (Real.sqrt H : ℂ) * (Real.sqrt W : ℂ) := by
        rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg H), Complex.ofReal_mul]
      have hH0 : (Real.sqrt H : ℂ) ≠ 0 := by
        rw [ne_eq, Complex.ofReal_eq_zero, Real.sqrt_eq_zero (Nat.cast_nonneg H)]
        exact Nat.cast_ne_zero.mpr (NeZero.ne H)
      have hW0 : (Real.sqrt W : ℂ) ≠ 0 := by
        rw [ne_eq, Complex.ofReal_eq_zero, Real.sqrt_eq_zero (Nat.cast_nonneg W)]
        exact Nat.cast_ne_zero.mpr (NeZero.ne W)
      have hsqH : (Real.sqrt H : ℂ) * (Real.sqrt H : ℂ) = (H : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg H), Complex.ofReal_natCast]
      have hsqW : (Real.sqrt W : ℂ) * (Real.sqrt W : ℂ) = (W : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg W), Complex.ofReal_natCast]
      have hdft0 :
          (Matrix.unitaryDFT2D H W *ᵥ
            (fun p : Fin H × Fin W ↦
              (constCh0 (H := H) (W := W) (C := C) val₂ p.1 p.2 0 : ℂ))) (0, 0) =
          (Real.sqrt ((H * W : ℕ) : ℝ) : ℂ) * (val₂ : ℂ) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.unitaryDFT2D_apply, Matrix.unitaryDFT1D_apply,
          Fin.val_zero, Nat.cast_zero, mul_zero, zero_mul, neg_zero, zero_div, Complex.exp_zero,
          mul_one, constCh0, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, nsmul_eq_mul]
        rw [Nat.cast_mul, hsqrtHW, ← hsqH, ← hsqW]
        field_simp [hH0, hW0]
      have hspec :
          (fun k : Fin H × Fin W ↦ ∑ c_in : Fin C, unitSpecR H W C dLow 0 c_in k *
            (Matrix.unitaryDFT2D H W *ᵥ
              (fun p : Fin H × Fin W ↦
                (constCh0 (H := H) (W := W) (C := C) val₂ p.1 p.2 c_in : ℂ))) k) =
          fun k : Fin H × Fin W ↦
            if k = (0, 0) then (Real.sqrt ((H * W : ℕ) : ℝ) : ℂ) * (val₂ : ℂ) else 0 := by
        ext k
        by_cases hk : k = (0, 0)
        · subst hk
          simp [unitSpecR, hdLow, hdft0]
        · simp [unitSpecR, hk]
      have hfout :
          (((Matrix.unitaryDFT2D H W)ᴴ *ᵥ (fun k : Fin H × Fin W ↦
            if k = (0, 0) then (Real.sqrt ((H * W : ℕ) : ℝ) : ℂ) * (val₂ : ℂ) else 0))
              (i, j)).re = val₂ := by
        rw [Matrix.mulVec, dotProduct,
          Fintype.sum_eq_single (0, 0) (fun k hk ↦ by simp [hk])]
        simp only [Matrix.conjTranspose_apply, Matrix.unitaryDFT2D_apply,
          Matrix.unitaryDFT1D_apply, Fin.val_zero, Nat.cast_zero, mul_zero, zero_mul,
          neg_zero, zero_div, Complex.exp_zero, mul_one, star_mul', star_inv₀,
          Complex.star_def, Complex.conj_ofReal, ↓reduceIte]
        have hcancel :
            ((Real.sqrt H : ℂ)⁻¹ * (Real.sqrt W : ℂ)⁻¹) *
              ((Real.sqrt ((H * W : ℕ) : ℝ) : ℂ) * (val₂ : ℂ)) = (val₂ : ℂ) := by
          rw [hsqrtHW]
          field_simp [hH0, hW0]
        rw [hcancel, Complex.ofReal_re]
      rw [hconv, hspec, hfout]
      simp [constCh0, val₃]
    · have hconv :
          conv2DCirc (unitDownW C C) 0 (constCh0 (H := H) (W := W) (C := C) val₂) i j cOut = 0 := by
        simp [conv2DCirc_apply, unitDownW, hc]
      have hspec :
          (fun k : Fin H × Fin W ↦ ∑ c_in : Fin C, unitSpecR H W C dLow cOut c_in k *
            (Matrix.unitaryDFT2D H W *ᵥ
              (fun p : Fin H × Fin W ↦
                (constCh0 (H := H) (W := W) (C := C) val₂ p.1 p.2 c_in : ℂ))) k) =
          0 := by
        ext k
        simp [unitSpecR, hc]
      rw [hconv, hspec, Matrix.mulVec_zero, Pi.zero_apply, Complex.zero_re, add_zero, gelu_zero]
      simp [constCh0, hc]
  set val₄ : ℝ := gelu val₃
  have hval₄ : 0 < val₄ := by
    dsimp only [val₄]
    rw [gelu_apply]
    exact mul_pos hval₃ (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _)
  refine ⟨val₄, hval₄, ?_⟩
  rw [hcbam, hconvR]
  funext i j c
  by_cases hc : c = 0
  · subst hc
    simp [pointwiseMLP2D_apply, unitMlpW, constCh0, val₄]
  · simp [pointwiseMLP2D_apply, unitMlpW, constCh0, hc]

private lemma upsample2D_constCh0 {H W C_hi C_lo C_out : ℕ}
    [NeZero (2 * H)] [NeZero (2 * W)] [NeZero C_hi] [NeZero C_lo]
    [NeZero (C_hi + C_lo)] [NeZero C_out]
    (wNext wCurr : ℝ) :
    upsample2D (unitUpW C_hi C_lo C_out) 0
      (constCh0 (H := H) (W := W) (C := C_hi) wNext)
      (constCh0 (H := 2 * H) (W := 2 * W) (C := C_lo) wCurr) =
    constCh0 (H := 2 * H) (W := 2 * W) (C := C_out) wNext := by
  funext i j cOut
  have hinterp : bilinearInterp2D (constCh0 (H := H) (W := W) (C := C_hi) wNext) =
      constCh0 (H := 2 * H) (W := 2 * W) (C := C_hi) wNext := by
    funext p q c
    exact bilinearInterp2D_const (fun c' ↦ if c' = 0 then wNext else 0) p q c
  have hzero : (0 : Fin (C_hi + C_lo)) = Fin.castAdd C_lo (0 : Fin C_hi) := by
    ext
    rfl
  simp only [upsample2D_apply, conv2DCirc_apply, hinterp, unitUpW, Pi.zero_apply, add_zero,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  by_cases hc : cOut = 0
  · subst hc
    simp [concatChannels2D_apply, hzero, constCh0]
  · simp [constCh0, hc]

/-- Non-vacuous 4-scale hierarchical AE-FNO witness (`K = 4`, downsampling ratio `r = 2`,
low-frequency modes `(24, 12, 6, 3)`, and channel widths `(32, 64, 128, 128)`) instantiated on a
non-zero `64 × 64` input grid (`64 × 64 → 32 × 32 → 16 × 16 → 8 × 8`, so every truncation cutoff
satisfies `24 < 64`, `12 < 32`, `6 < 16`, `3 < 8` with genuinely active high-frequency zeroing and
non-zero low-frequency modes), with independent post-Fourier MLP weights, producing a non-zero
output (`appendix.tex:187-225`, Table 6, Eqs. (22)-(23), `figures/fig2.pdf`). -/
theorem hierarchicalAEFNO4_witness :
    ∃ (a₁ : Fin 64 → Fin 64 → Fin 32 → ℝ)
      (downW₁ : Fin 64 → Fin 32 → Fin 1 → Fin 1 → ℝ)
      (downW₂ : Fin 128 → Fin 64 → Fin 1 → Fin 1 → ℝ)
      (downW₃ : Fin 128 → Fin 128 → Fin 1 → Fin 1 → ℝ)
      (caW1₁ : Matrix (Fin 8) (Fin 32) ℝ) (caW2₁ : Matrix (Fin 32) (Fin 8) ℝ)
      (spW₁ : Fin 1 → Fin 32 → Fin 1 → Fin 1 → ℝ)
      (convW₁ : Fin 32 → Fin 32 → Fin 1 → Fin 1 → ℝ)
      (specR₁ : Fin 32 → Fin 32 → Fin 64 × Fin 64 → ℂ)
      (mlpW1₁ : Matrix (Fin 8) (Fin 32) ℝ) (mlpW2₁ : Matrix (Fin 32) (Fin 8) ℝ)
      (caW1₂ : Matrix (Fin 16) (Fin 64) ℝ) (caW2₂ : Matrix (Fin 64) (Fin 16) ℝ)
      (spW₂ : Fin 1 → Fin 64 → Fin 1 → Fin 1 → ℝ)
      (convW₂ : Fin 64 → Fin 64 → Fin 1 → Fin 1 → ℝ)
      (specR₂ : Fin 64 → Fin 64 → Fin 32 × Fin 32 → ℂ)
      (mlpW1₂ : Matrix (Fin 16) (Fin 64) ℝ) (mlpW2₂ : Matrix (Fin 64) (Fin 16) ℝ)
      (caW1₃ : Matrix (Fin 32) (Fin 128) ℝ) (caW2₃ : Matrix (Fin 128) (Fin 32) ℝ)
      (spW₃ : Fin 1 → Fin 128 → Fin 1 → Fin 1 → ℝ)
      (convW₃ : Fin 128 → Fin 128 → Fin 1 → Fin 1 → ℝ)
      (specR₃ : Fin 128 → Fin 128 → Fin 16 × Fin 16 → ℂ)
      (mlpW1₃ : Matrix (Fin 32) (Fin 128) ℝ) (mlpW2₃ : Matrix (Fin 128) (Fin 32) ℝ)
      (caW1₄ : Matrix (Fin 32) (Fin 128) ℝ) (caW2₄ : Matrix (Fin 128) (Fin 32) ℝ)
      (spW₄ : Fin 1 → Fin 128 → Fin 1 → Fin 1 → ℝ)
      (convW₄ : Fin 128 → Fin 128 → Fin 1 → Fin 1 → ℝ)
      (specR₄ : Fin 128 → Fin 128 → Fin 8 × Fin 8 → ℂ)
      (mlpW1₄ : Matrix (Fin 32) (Fin 128) ℝ) (mlpW2₄ : Matrix (Fin 128) (Fin 32) ℝ)
      (upW₃ : Fin 128 → Fin (128 + 128) → Fin 1 → Fin 1 → ℝ)
      (upW₂ : Fin 64 → Fin (128 + 64) → Fin 1 → Fin 1 → ℝ)
      (upW₁ : Fin 32 → Fin (64 + 32) → Fin 1 → Fin 1 → ℝ),
      a₁ ≠ 0 ∧
      specR₁ 0 0 (0, 0) ≠ 0 ∧
      specR₂ 0 0 (0, 0) ≠ 0 ∧
      specR₃ 0 0 (0, 0) ≠ 0 ∧
      specR₄ 0 0 (0, 0) ≠ 0 ∧
      (∀ cOut cIn k, ¬ (k.1.1 < 24 ∧ k.2.1 < 24) → specR₁ cOut cIn k = 0) ∧
      (∀ cOut cIn k, ¬ (k.1.1 < 12 ∧ k.2.1 < 12) → specR₂ cOut cIn k = 0) ∧
      (∀ cOut cIn k, ¬ (k.1.1 < 6 ∧ k.2.1 < 6) → specR₃ cOut cIn k = 0) ∧
      (∀ cOut cIn k, ¬ (k.1.1 < 3 ∧ k.2.1 < 3) → specR₄ cOut cIn k = 0) ∧
      let a₂ : Fin 32 → Fin 32 → Fin 64 → ℝ := downsample2D downW₁ 0 a₁
      let a₃ : Fin 16 → Fin 16 → Fin 128 → ℝ := downsample2D downW₂ 0 a₂
      let a₄ : Fin 8 → Fin 8 → Fin 128 → ℝ := downsample2D downW₃ 0 a₃
      let uTilde1 := pointwiseMLP2D mlpW1₁ 0 mlpW2₁ 0
        (convResidualFourierBlock2D convW₁ 0 specR₁
          (cbamAttentionBlock caW1₁ 0 caW2₁ 0 spW₁ 0 a₁))
      let uTilde2 := pointwiseMLP2D mlpW1₂ 0 mlpW2₂ 0
        (convResidualFourierBlock2D convW₂ 0 specR₂
          (cbamAttentionBlock caW1₂ 0 caW2₂ 0 spW₂ 0 a₂))
      let uTilde3 := pointwiseMLP2D mlpW1₃ 0 mlpW2₃ 0
        (convResidualFourierBlock2D convW₃ 0 specR₃
          (cbamAttentionBlock caW1₃ 0 caW2₃ 0 spW₃ 0 a₃))
      let uTilde4 := pointwiseMLP2D mlpW1₄ 0 mlpW2₄ 0
        (convResidualFourierBlock2D convW₄ 0 specR₄
          (cbamAttentionBlock caW1₄ 0 caW2₄ 0 spW₄ 0 a₄))
      let uHat3 : Fin 16 → Fin 16 → Fin 128 → ℝ := upsample2D upW₃ 0 uTilde4 uTilde3
      let uHat2 : Fin 32 → Fin 32 → Fin 64 → ℝ := upsample2D upW₂ 0 uHat3 uTilde2
      let uHat1 : Fin 64 → Fin 64 → Fin 32 → ℝ := upsample2D upW₁ 0 uHat2 uTilde1
      uHat1 ≠ 0 := by
  refine ⟨constCh0 (H := 64) (W := 64) 1,
    unitDownW 32 64, unitDownW 64 128, unitDownW 128 128,
    unitMlpW 8 32, unitMlpW 32 8, unitSpatialW 32, unitDownW 32 32, unitSpecR 64 64 32 24,
    unitMlpW 8 32, unitMlpW 32 8,
    unitMlpW 16 64, unitMlpW 64 16, unitSpatialW 64, unitDownW 64 64, unitSpecR 32 32 64 12,
    unitMlpW 16 64, unitMlpW 64 16,
    unitMlpW 32 128, unitMlpW 128 32, unitSpatialW 128, unitDownW 128 128, unitSpecR 16 16 128 6,
    unitMlpW 32 128, unitMlpW 128 32,
    unitMlpW 32 128, unitMlpW 128 32, unitSpatialW 128, unitDownW 128 128, unitSpecR 8 8 128 3,
    unitMlpW 32 128, unitMlpW 128 32,
    unitUpW 128 128 128, unitUpW 128 64 64, unitUpW 64 32 32,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have h00 := congrFun (congrFun (congrFun h0 0) 0) 0
    simp [constCh0] at h00
  · simp [unitSpecR]
  · simp [unitSpecR]
  · simp [unitSpecR]
  · simp [unitSpecR]
  · intro cOut cIn k hk
    simp [unitSpecR]
    tauto
  · intro cOut cIn k hk
    simp [unitSpecR]
    tauto
  · intro cOut cIn k hk
    simp [unitSpecR]
    tauto
  · intro cOut cIn k hk
    simp [unitSpecR]
    tauto
  · dsimp only
    rw [downsample2D_constCh0 (H := 32) (W := 32) 1,
      downsample2D_constCh0 (H := 16) (W := 16) 1,
      downsample2D_constCh0 (H := 8) (W := 8) 1]
    obtain ⟨w₁, _, hw₁⟩ := scaleBlock2D_constCh0 (H := 64) (W := 64) (C := 32) (C_hid := 8)
      (by decide : 0 < 24) zero_lt_one
    obtain ⟨w₂, _, hw₂⟩ := scaleBlock2D_constCh0 (H := 32) (W := 32) (C := 64) (C_hid := 16)
      (by decide : 0 < 12) zero_lt_one
    obtain ⟨w₃, _, hw₃⟩ := scaleBlock2D_constCh0 (H := 16) (W := 16) (C := 128) (C_hid := 32)
      (by decide : 0 < 6) zero_lt_one
    obtain ⟨w₄, hw₄_pos, hw₄⟩ := scaleBlock2D_constCh0 (H := 8) (W := 8) (C := 128) (C_hid := 32)
      (by decide : 0 < 3) zero_lt_one
    rw [hw₁, hw₂, hw₃, hw₄,
      upsample2D_constCh0 (H := 8) (W := 8) w₄ w₃,
      upsample2D_constCh0 (H := 16) (W := 16) w₄ w₂,
      upsample2D_constCh0 (H := 32) (W := 32) w₄ w₁]
    intro h0
    have h00 := congrFun (congrFun (congrFun h0 0) 0) 0
    simp [constCh0] at h00
    linarith

end HierarchicalArchitecture

/-! ### Normalized MSE Evaluation Metric -/

section NormalizedMSEProperties

/-- Non-negativity of `normalizedMSE` (`main.tex:407-409`, Eq. (11)). -/
theorem normalizedMSE_nonneg {B n : ℕ} (uHat u : Fin B → EuclideanSpace ℝ (Fin n)) :
    0 ≤ normalizedMSE uHat u := by
  rw [normalizedMSE_apply]
  exact div_nonneg
    (Finset.sum_nonneg fun i _ ↦ div_nonneg (norm_nonneg _) (norm_nonneg _))
    (Nat.cast_nonneg B)

/-- `normalizedMSE` vanishes when the prediction equals the ground truth (`main.tex:407-409`). -/
theorem normalizedMSE_self {B n : ℕ} (u : Fin B → EuclideanSpace ℝ (Fin n)) :
    normalizedMSE u u = 0 := by
  simp [normalizedMSE_apply]

/-- Definiteness of `normalizedMSE` for a non-empty batch of non-zero predictions
(`main.tex:407-409`, Eq. (11)). -/
theorem normalizedMSE_eq_zero_iff {B n : ℕ} (hB : 0 < B)
    {uHat u : Fin B → EuclideanSpace ℝ (Fin n)} (huHat : ∀ i : Fin B, uHat i ≠ 0) :
    normalizedMSE uHat u = 0 ↔ uHat = u := by
  constructor
  · intro h
    rw [normalizedMSE_apply, div_eq_zero_iff] at h
    have hB0 : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
    have hsum : ∑ i : Fin B, ‖uHat i - u i‖ / ‖uHat i‖ = 0 := h.resolve_right hB0
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin B)), ‖uHat i - u i‖ / ‖uHat i‖ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        div_nonneg (norm_nonneg _) (norm_nonneg _)).mp hsum
    funext i
    have hi := hterm i (Finset.mem_univ i)
    rw [div_eq_zero_iff] at hi
    have hnorm : ‖uHat i - u i‖ = 0 := hi.resolve_right (norm_ne_zero_iff.mpr (huHat i))
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  · rintro rfl
    exact normalizedMSE_self uHat

/-- Scale invariance of `normalizedMSE` under non-zero scalar rescaling (`main.tex:408`). -/
theorem normalizedMSE_smul {B n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (uHat u : Fin B → EuclideanSpace ℝ (Fin n)) :
    normalizedMSE (fun i ↦ c • uHat i) (fun i ↦ c • u i) = normalizedMSE uHat u := by
  rw [normalizedMSE_apply, normalizedMSE_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← smul_sub, norm_smul, norm_smul, Real.norm_eq_abs,
    mul_div_mul_left _ _ (abs_ne_zero.mpr hc)]

/-- Concrete non-vacuous witness (`B = 2`, `n = 2`) with non-zero predictions, distinct ground
truth, and `normalizedMSE uHat u = 1 / 2`. -/
theorem exists_normalizedMSE_witness :
    ∃ uHat u : Fin 2 → EuclideanSpace ℝ (Fin 2),
      (∀ i : Fin 2, uHat i ≠ 0) ∧ uHat ≠ u ∧ normalizedMSE uHat u = 1 / 2 := by
  let uHat : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![Elasticity.planarRealVecMk 2 0, Elasticity.planarRealVecMk 0 2]
  let u : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![Elasticity.planarRealVecMk 1 0, Elasticity.planarRealVecMk 0 1]
  have hnorm_two_0 : ‖Elasticity.planarRealVecMk 2 0‖ = 2 := by
    have hsq : ‖Elasticity.planarRealVecMk 2 0‖ ^ 2 = 2 ^ 2 := by
      rw [Elasticity.norm_sq_planarRealVecMk]
      norm_num
    nlinarith [norm_nonneg (Elasticity.planarRealVecMk 2 0)]
  have hnorm_two_1 : ‖Elasticity.planarRealVecMk 0 2‖ = 2 := by
    have hsq : ‖Elasticity.planarRealVecMk 0 2‖ ^ 2 = 2 ^ 2 := by
      rw [Elasticity.norm_sq_planarRealVecMk]
      norm_num
    nlinarith [norm_nonneg (Elasticity.planarRealVecMk 0 2)]
  have hnorm_one_0 : ‖Elasticity.planarRealVecMk 1 0‖ = 1 := by
    have hsq : ‖Elasticity.planarRealVecMk 1 0‖ ^ 2 = 1 ^ 2 := by
      rw [Elasticity.norm_sq_planarRealVecMk]
      norm_num
    nlinarith [norm_nonneg (Elasticity.planarRealVecMk 1 0)]
  have hnorm_one_1 : ‖Elasticity.planarRealVecMk 0 1‖ = 1 := by
    have hsq : ‖Elasticity.planarRealVecMk 0 1‖ ^ 2 = 1 ^ 2 := by
      rw [Elasticity.norm_sq_planarRealVecMk]
      norm_num
    nlinarith [norm_nonneg (Elasticity.planarRealVecMk 0 1)]
  refine ⟨uHat, u, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> intro h
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      simp [uHat, Elasticity.planarRealVecMk_zero_apply] at h0
    · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
      simp [uHat, Elasticity.planarRealVecMk_one_apply] at h1
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (congrFun h 0)
    simp [uHat, u, Elasticity.planarRealVecMk_zero_apply] at h0
  · rw [normalizedMSE_apply, Fin.sum_univ_two]
    have hd0 : uHat 0 - u 0 = Elasticity.planarRealVecMk 1 0 := by
      apply Elasticity.euclideanRealFinTwo_ext
      · simp [uHat, u, Elasticity.planarRealVecMk_zero_apply]
        norm_num
      · simp [uHat, u, Elasticity.planarRealVecMk_one_apply]
    have hd1 : uHat 1 - u 1 = Elasticity.planarRealVecMk 0 1 := by
      apply Elasticity.euclideanRealFinTwo_ext
      · simp [uHat, u, Elasticity.planarRealVecMk_zero_apply]
      · simp [uHat, u, Elasticity.planarRealVecMk_one_apply]
        norm_num
    rw [hd0, hd1]
    simp only [uHat, Matrix.cons_val_zero, Matrix.cons_val_one, hnorm_two_0, hnorm_two_1,
      hnorm_one_0, hnorm_one_1, Nat.cast_ofNat]
    norm_num

end NormalizedMSEProperties

/-! ### PDE Benchmark Bounds and Classical Solution Witnesses -/

section PDEBenchmarks

private lemma prod_univ_le_prod_univ {ι : Type*} [Fintype ι] {f g : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hfg : ∀ i, f i ≤ g i) :
    ∏ i : ι, f i ≤ ∏ i : ι, g i := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a) ih (Finset.prod_nonneg fun i _ ↦ hf i) (le_trans (hf a) (hfg a))

/-- Uniform ellipticity, contrast bounds `(1/4)^6 ≤ a(x) ≤ (9/4)^6`, and strict octave separation
for the 6-scale trigonometric permeability coefficient (`appendix.tex:26`). -/
theorem trigMultiscaleCoeff_bounds {freq : Fin 6 → ℝ}
    (hfreq : ∀ k : Fin 6, 2 ^ (k.1 : ℝ) ≤ freq k ∧ freq k ≤ (3 / 2 : ℝ) * 2 ^ (k.1 : ℝ))
    (x : EuclideanSpace ℝ (Fin 2)) :
    StrictMono freq ∧
      (1 / 4 : ℝ) ^ 6 ≤ trigMultiscaleCoeff freq x ∧
      trigMultiscaleCoeff freq x ≤ (9 / 4 : ℝ) ^ 6 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    have hi := (hfreq i).2
    have hj := (hfreq j).1
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (i.1 : ℝ) := Real.rpow_pos_of_pos zero_lt_two _
    have hstep : (2 : ℝ) ^ (i.1 : ℝ) * 2 = (2 : ℝ) ^ ((i.1 + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one, Real.rpow_add zero_lt_two, Real.rpow_one]
    have hmono : (2 : ℝ) ^ ((i.1 + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (j.1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by exact_mod_cast hij)
    linarith
  · rw [trigMultiscaleCoeff_apply]
    have hterm : ∀ k : Fin 6,
        (1 / 4 : ℝ) ≤
          (1 + (1 / 2 : ℝ) * Real.cos (freq k * Real.pi * (x 0 + x 1))) *
            (1 + (1 / 2 : ℝ) * Real.sin (freq k * Real.pi * (x 1 - 3 * x 0))) := by
      intro k
      have hc : (1 / 2 : ℝ) ≤ 1 + (1 / 2 : ℝ) * Real.cos (freq k * Real.pi * (x 0 + x 1)) := by
        linarith [Real.neg_one_le_cos (freq k * Real.pi * (x 0 + x 1))]
      have hs : (1 / 2 : ℝ) ≤
          1 + (1 / 2 : ℝ) * Real.sin (freq k * Real.pi * (x 1 - 3 * x 0)) := by
        linarith [Real.neg_one_le_sin (freq k * Real.pi * (x 1 - 3 * x 0))]
      nlinarith
    have hprod := prod_univ_le_prod_univ (fun _ ↦ by norm_num) hterm
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
    exact hprod
  · rw [trigMultiscaleCoeff_apply]
    have hterm : ∀ k : Fin 6,
        0 ≤ (1 + (1 / 2 : ℝ) * Real.cos (freq k * Real.pi * (x 0 + x 1))) *
              (1 + (1 / 2 : ℝ) * Real.sin (freq k * Real.pi * (x 1 - 3 * x 0))) ∧
          (1 + (1 / 2 : ℝ) * Real.cos (freq k * Real.pi * (x 0 + x 1))) *
              (1 + (1 / 2 : ℝ) * Real.sin (freq k * Real.pi * (x 1 - 3 * x 0))) ≤
            (9 / 4 : ℝ) := by
      intro k
      have hc1 : (1 / 2 : ℝ) ≤ 1 + (1 / 2 : ℝ) * Real.cos (freq k * Real.pi * (x 0 + x 1)) := by
        linarith [Real.neg_one_le_cos (freq k * Real.pi * (x 0 + x 1))]
      have hc2 : 1 + (1 / 2 : ℝ) * Real.cos (freq k * Real.pi * (x 0 + x 1)) ≤ (3 / 2 : ℝ) := by
        linarith [Real.cos_le_one (freq k * Real.pi * (x 0 + x 1))]
      have hs1 : (1 / 2 : ℝ) ≤
          1 + (1 / 2 : ℝ) * Real.sin (freq k * Real.pi * (x 1 - 3 * x 0)) := by
        linarith [Real.neg_one_le_sin (freq k * Real.pi * (x 1 - 3 * x 0))]
      have hs2 :
          1 + (1 / 2 : ℝ) * Real.sin (freq k * Real.pi * (x 1 - 3 * x 0)) ≤ (3 / 2 : ℝ) := by
        linarith [Real.sin_le_one (freq k * Real.pi * (x 1 - 3 * x 0))]
      exact ⟨by nlinarith, by nlinarith⟩
    have hprod := prod_univ_le_prod_univ (fun k ↦ (hterm k).1) (fun k ↦ (hterm k).2)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
    exact hprod

/-- Pointwise range `[a_min, a_max]` of the two-phase permeability coefficient
(`appendix.tex:31`). -/
theorem twoPhaseCoeff_mem_range {d : ℕ} {a_min a_max : ℝ} (h : a_min ≤ a_max)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    a_min ≤ twoPhaseCoeff a_min a_max g x ∧ twoPhaseCoeff a_min a_max g x ≤ a_max := by
  rw [twoPhaseCoeff_apply]
  split_ifs
  · exact ⟨h, le_rfl⟩
  · exact ⟨le_rfl, h⟩

/-- Non-vacuous classical 2D elliptic Darcy flow witness on the unit disk
`D = Metric.ball 0 1 ⊆ ℝ^2` with smooth spatially varying permeability `a(x) = 2 + x_0^2`,
Dirichlet solution `u(x) = 1 - ‖x‖^2` (`u = 0` on `frontier D`), and source term
`f(x) = 8 + 8 x_0^2` (`main.tex:422-430`, Eq. (12), `appendix.tex:13-22`, Eq. (13)). -/
theorem exists_ellipticDarcy_witness :
    ∃ a u f : EuclideanSpace ℝ (Fin 2) → ℝ,
      a 0 ≠ a (Elasticity.planarRealVecMk (1 / 2) 0) ∧
      u 0 ≠ u (Elasticity.planarRealVecMk (1 / 2) 0) ∧
      IsClassicalEllipticDarcyOn (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) 2 3 a u f := by
  let a : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 2 + (x 0) ^ 2
  let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 - ‖x‖ ^ 2
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 8 + 8 * (x 0) ^ 2
  refine ⟨a, u, f, ?_, ?_, ?_⟩
  · simp [a, Elasticity.planarRealVecMk_zero_apply]
  · have hnorm : ‖Elasticity.planarRealVecMk (1 / 2) 0‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [Elasticity.norm_sq_planarRealVecMk]
      norm_num
    simp only [u, norm_zero, ne_eq, hnorm]
    norm_num
  · rw [isClassicalEllipticDarcyOn_iff]
    refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      have hx0 : |x 0| ≤ ‖x‖ := PiLp.norm_apply_le x 0
      have hx0_sq : (x 0) ^ 2 ≤ 1 := by
        have h1 : (x 0) ^ 2 ≤ ‖x‖ ^ 2 := by
          rw [← sq_abs]
          exact sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg (norm_nonneg x)]; exact hx0)
        nlinarith [norm_nonneg x]
      exact ⟨by linarith [sq_nonneg (x 0)], by linarith⟩
    · have ha : a = fun x ↦ 2 + (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) x) ^ 2 := rfl
      rw [ha]
      exact ((differentiable_const 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiable.pow 2)).differentiableOn
    · have hu : u = fun x ↦ 1 - ‖x‖ ^ 2 := rfl
      rw [hu]
      exact ((contDiff_const (c := (1 : ℝ))).sub (contDiff_norm_sq ℝ)).contDiffOn
    · intro x _
      have hgrad : gradient u = fun y ↦ (-2 : ℝ) • y := by
        funext y
        have hu_eq : u = fun z ↦ (-2 : ℝ) / 2 * ‖z‖ ^ 2 + 1 := by
          funext z
          simp only [u]
          ring
        rw [hu_eq, TauCeti.gradient_mul_norm_sq_add]
      rw [hgrad, TauCeti.PDE.pointwiseDiv_apply]
      set φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ -4 - 2 * (y 0) ^ 2
      have hV : (fun y ↦ a y • ((-2 : ℝ) • y)) = fun y ↦ φ y • y := by
        funext y
        simp only [a, φ]
        rw [smul_smul]
        congr 1
        ring
      rw [hV]
      have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
      have hφ : HasFDerivAt φ
          ((-2 : ℝ) • (((2 : ℝ) * x 0 ^ (2 - 1)) •
            EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) x := by
        convert (hasFDerivAt_const (-4 : ℝ) x).add ((hproj.pow 2).const_mul (-2 : ℝ)) using 1
        · ext y
          simp [φ]
          ring
        · ext v
          simp
      have hfderiv : fderiv ℝ (fun y ↦ φ y • y) x =
          φ x • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
            ((-2 : ℝ) • (((2 : ℝ) * x 0 ^ (2 - 1)) •
              EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))).smulRight x :=
        (hφ.smul (hasFDerivAt_id x)).fderiv
      have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
        rw [(WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).finrank_eq, Module.finrank_fin_fun]
      have hproj_x :
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) :
            EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) x) = x 0 := rfl
      rw [hfderiv]
      simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
        ContinuousLinearMap.coe_id, ContinuousLinearMap.coe_smulRight,
        map_add, map_smul, LinearMap.trace_id, hfinrank,
        LinearMap.trace_smulRight, LinearMap.smul_apply, smul_eq_mul, hproj_x, φ]
      dsimp only [f]
      ring
    · intro x hx
      rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, Metric.mem_sphere,
        dist_zero_right] at hx
      simp [u, hx]

/-- Non-vacuous classical 2D incompressible Navier-Stokes vorticity-stream witness via planar
Couette shear flow `u(t, x) = (x_1, 0)` with constant vorticity `w(t, x) = -1`
(`appendix.tex:36-41`, Eq. (14)). -/
theorem exists_vorticityNS2D_witness (ν : ℝ) :
    ∃ (u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (w : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ),
      u (0, EuclideanSpace.single 1 1) ≠ 0 ∧
      w (0, 0) ≠ 0 ∧
      TauCeti.PDE.IsClassicalNavierStokesOn ν 0 Set.univ Set.univ u 0 ∧
      IsClassicalVorticityNS2D ν 0 (fun _ ↦ -1) Set.univ Set.univ u w := by
  let u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun q ↦ TauCeti.PDE.planarShearVelocity id q.2
  let w : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ -1
  refine ⟨u, w, ?_, ?_, TauCeti.PDE.isClassicalNavierStokesOn_planarShearVelocity_id ν, ?_⟩
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [u, TauCeti.PDE.planarShearVelocity_apply_zero] at h0
  · simp [w]
  · rw [isClassicalVorticityNS2D_iff]
    refine ⟨?_, fun _ _ _ ↦ rfl⟩
    intro t _
    refine ⟨TauCeti.PDE.isClassicalDivergenceFreeOn_planarShearVelocity contDiff_id Set.univ,
      contDiffOn_const, ?_⟩
    intro x _
    have hu0 : (fun y ↦ u (t, y) 0) = EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
      funext y
      simp [u, TauCeti.PDE.planarShearVelocity_apply_zero]
    have hu1 : (fun y ↦ u (t, y) 1) = (0 : EuclideanSpace ℝ (Fin 2) → ℝ) := by
      funext y
      simp [u, TauCeti.PDE.planarShearVelocity_apply_one]
    have hgrad_w : gradient (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (-1 : ℝ)) = 0 := by
      funext z
      rw [gradient, fderiv_const_apply, map_zero]
      rfl
    refine ⟨?_, differentiableAt_const (-1 : ℝ), ?_⟩
    · rw [hu0, hu1, fderiv_zero, ContinuousLinearMap.fderiv]
      simp [w]
    · simp only [w, deriv_const, hgrad_w, TauCeti.PDE.pointwiseDiv_zero, inner_zero_right,
        Pi.zero_apply]
      ring

/-- Non-vacuous classical 2D linear elastodynamics witness via incompressible planar shear
displacement `u(t, x) = (x_0, -x_1)` with vanishing divergence and constant Cauchy stress
(`appendix.tex:48`, Eq. (15)). -/
theorem exists_elastodynamics_witness (ρ_s lam mu : ℝ) :
    ∃ u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2),
      u (0, Elasticity.planarRealVecMk 1 0) ≠ 0 ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), Elasticity.planarDiv (fun z ↦ u (0, z)) x = 0) ∧
      IsClassicalElastodynamicsOn ρ_s lam mu Set.univ Set.univ u := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (Elasticity.planarVecMk 1 0) +
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (Elasticity.planarVecMk 0 (-1))
  let u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2) := fun q ↦ L q.2
  have hu_apply : ∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2),
      u (t, x) = Elasticity.planarVecMk ((x 0 : ℝ) : ℂ) (-((x 1 : ℝ) : ℂ)) := by
    intro t x
    apply Elasticity.euclideanFinTwo_ext
    · simp [u, L, Elasticity.planarVecMk_zero_apply]
    · simp [u, L, Elasticity.planarVecMk_one_apply]
  have hpart0 : ∀ t : ℝ, ∀ k : Fin 2, ∀ y : EuclideanSpace ℝ (Fin 2),
      Elasticity.planarPartial k (fun z ↦ u (t, z) 0) y =
        ((Elasticity.planarBasis k 0 : ℝ) : ℂ) := by
    intro t k y
    let L0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
    have hfn : (fun z ↦ u (t, z) 0) = L0 := by
      funext z
      rw [hu_apply, Elasticity.planarVecMk_zero_apply]
      rfl
    rw [hfn, Elasticity.planarPartial_def, ContinuousLinearMap.fderiv]
    rfl
  have hpart1 : ∀ t : ℝ, ∀ k : Fin 2, ∀ y : EuclideanSpace ℝ (Fin 2),
      Elasticity.planarPartial k (fun z ↦ u (t, z) 1) y =
        -((Elasticity.planarBasis k 1 : ℝ) : ℂ) := by
    intro t k y
    let L1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
      -(Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))
    have hfn : (fun z ↦ u (t, z) 1) = L1 := by
      funext z
      rw [hu_apply, Elasticity.planarVecMk_one_apply]
      rfl
    rw [hfn, Elasticity.planarPartial_def, ContinuousLinearMap.fderiv]
    rfl
  refine ⟨u, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h
    rw [hu_apply, Elasticity.planarVecMk_zero_apply, Elasticity.planarRealVecMk_zero_apply] at h0
    norm_num at h0
  · intro x
    rw [Elasticity.planarDiv_def, hpart0, hpart1]
    simp [Elasticity.planarBasis_apply]
  · rw [isClassicalElastodynamicsOn_iff]
    intro t _
    refine ⟨L.contDiff.contDiffOn, ?_⟩
    intro x _
    refine ⟨contDiffAt_const (c := u (0, x)), ?_⟩
    intro i
    have hdt : deriv (deriv (fun s ↦ u (s, x) i)) t = 0 := by
      simp [u]
    rw [hdt, mul_zero, zero_add]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hstress_const :
        (fun y ↦ Elasticity.cauchyStress lam mu (fun z ↦ u (t, z)) y i j) =
          fun _ ↦ Elasticity.cauchyStress lam mu (fun z ↦ u (t, z)) x i j := by
      funext y
      simp only [Elasticity.cauchyStress_apply, Elasticity.planarDiv_def]
      fin_cases i <;> fin_cases j <;> simp [hpart0, hpart1]
    rw [hstress_const, Elasticity.planarPartial_const]

/-- Equivalence between the incompressible pipe Navier-Stokes equations with fluid density `ρ ≠ 0`
(`main.tex:492-494`, `appendix.tex:54-59`, Eq. (16)) on an open spatial domain `Ω` and
`TauCeti.PDE.IsClassicalNavierStokesOn` with rescaled kinematic pressure `p / ρ`. -/
theorem isClassicalPipeFlowOn_iff_navierStokes {d : ℕ} {ρ ν : ℝ}
    {f : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {U : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} :
    IsClassicalPipeFlowOn ρ ν f I Ω U p ↔
      ρ ≠ 0 ∧ TauCeti.PDE.IsClassicalNavierStokesOn ν f I Ω U (fun q ↦ p q / ρ) := by
  rw [isClassicalPipeFlowOn_iff, TauCeti.PDE.isClassicalNavierStokesOn_iff]
  constructor
  · rintro ⟨hρ, hpipe⟩
    refine ⟨hρ, fun t ht ↦ ?_⟩
    obtain ⟨hUcd, hdiv, hpdiff, hpt⟩ := hpipe t ht
    have hpdiv_diff : DifferentiableOn ℝ (fun x ↦ p (t, x) / ρ) Ω := by
      have hfn : (fun x ↦ p (t, x) / ρ) = fun x ↦ ρ⁻¹ • p (t, x) := by
        funext x
        rw [div_eq_inv_mul, smul_eq_mul]
      rw [hfn]
      exact hpdiff.const_smul ρ⁻¹
    refine ⟨hUcd, hdiv, hpdiv_diff, fun x hx ↦ ?_⟩
    obtain ⟨hUt, hmom⟩ := hpt x hx
    refine ⟨hUt, ?_⟩
    have hp_at : DifferentiableAt ℝ (fun y ↦ p (t, y)) x := hpdiff.differentiableAt (hΩ.mem_nhds hx)
    have hgrad_div :
        gradient (fun y ↦ p (t, y) / ρ) x = ρ⁻¹ • gradient (fun y ↦ p (t, y)) x := by
      have hfn : (fun y ↦ p (t, y) / ρ) = ρ⁻¹ • (fun y ↦ p (t, y)) := by
        funext y
        rw [Pi.smul_apply, div_eq_inv_mul, smul_eq_mul]
      rw [hfn, gradient, gradient, fderiv_const_smul hp_at, map_smul]
    rw [hgrad_div, hmom]
    abel
  · rintro ⟨hρ, hns⟩
    refine ⟨hρ, fun t ht ↦ ?_⟩
    obtain ⟨hUcd, hdiv, hpdiv_diff, hpt⟩ := hns t ht
    have hpdiff : DifferentiableOn ℝ (fun x ↦ p (t, x)) Ω := by
      have hfn : (fun x ↦ p (t, x)) = fun x ↦ ρ • (p (t, x) / ρ) := by
        funext x
        rw [smul_eq_mul, mul_div_cancel₀ _ hρ]
      rw [hfn]
      exact hpdiv_diff.const_smul ρ
    refine ⟨hUcd, hdiv, hpdiff, fun x hx ↦ ?_⟩
    obtain ⟨hUt, hmom⟩ := hpt x hx
    refine ⟨hUt, ?_⟩
    have hp_at : DifferentiableAt ℝ (fun y ↦ p (t, y)) x := hpdiff.differentiableAt (hΩ.mem_nhds hx)
    have hgrad_div :
        gradient (fun y ↦ p (t, y) / ρ) x = ρ⁻¹ • gradient (fun y ↦ p (t, y)) x := by
      have hfn : (fun y ↦ p (t, y) / ρ) = ρ⁻¹ • (fun y ↦ p (t, y)) := by
        funext y
        rw [Pi.smul_apply, div_eq_inv_mul, smul_eq_mul]
      rw [hfn, gradient, gradient, fderiv_const_smul hp_at, map_smul]
    rw [hgrad_div] at hmom
    have hmom' := congrArg
      (fun v ↦ v + ν • Laplacian.laplacian (fun y ↦ U (t, y)) x -
        ρ⁻¹ • gradient (fun y ↦ p (t, y)) x) hmom
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hmom'

/-- Non-vacuous classical 2D incompressible pipe flow witness (`appendix.tex:54-59`, Eq. (16)) with
non-unit fluid density `ρ = 2`, Couette shear velocity `U(t, x) = (x_1, 0)`, non-constant pressure
field `p(t, x) = 2 x_0`, and balancing body force `f(t, x) = (1, 0)`. -/
theorem exists_pipeFlow_witness (ν : ℝ) :
    ∃ (ρ : ℝ) (f U : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (p : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ),
      ρ ≠ 0 ∧ ρ ≠ 1 ∧
      U (0, EuclideanSpace.single 1 1) ≠ 0 ∧
      p (0, EuclideanSpace.single 0 1) ≠ p (0, 0) ∧
      IsClassicalPipeFlowOn ρ ν f Set.univ Set.univ U p := by
  let ρ : ℝ := 2
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let f : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e₀
  let U : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun q ↦ TauCeti.PDE.planarShearVelocity id q.2
  let p : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ 2 * q.2 0
  refine ⟨ρ, f, U, p, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [U, TauCeti.PDE.planarShearVelocity_apply_zero] at h0
  · simp [p]
  · rw [isClassicalPipeFlowOn_iff_navierStokes isOpen_univ]
    refine ⟨by norm_num, ?_⟩
    rw [TauCeti.PDE.isClassicalNavierStokesOn_iff]
    intro t _
    have hdiv_p : (fun y : EuclideanSpace ℝ (Fin 2) ↦ p (t, y) / ρ) =
        fun y ↦ ⟪e₀, y⟫_ℝ := by
      funext y
      simp only [p, ρ, e₀, EuclideanSpace.inner_single_left]
      simp
    have hgrad_p : ∀ x : EuclideanSpace ℝ (Fin 2),
        gradient (fun y ↦ p (t, y) / ρ) x = e₀ := by
      intro x
      rw [hdiv_p]
      have hdual : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪e₀, y⟫_ℝ) x =
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e₀ := by
        exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e₀).fderiv
      rw [gradient, hdual, LinearIsometryEquiv.symm_apply_apply]
    refine ⟨(TauCeti.PDE.contDiff_planarShearVelocity contDiff_id).contDiffOn,
      TauCeti.PDE.isClassicalDivergenceFreeOn_planarShearVelocity contDiff_id Set.univ,
      ?_, fun x _ ↦ ?_⟩
    · rw [hdiv_p]
      exact (InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ (Fin 2)) e₀).differentiable.differentiableOn
    · refine ⟨differentiableAt_const (c := U (0, x)), ?_⟩
      have hdt : deriv (fun s ↦ U (s, x)) t = 0 := deriv_const t (U (0, x))
      have hconv :
          TauCeti.PDE.directionalConvection (fun y ↦ U (t, y)) (fun y ↦ U (t, y)) x = 0 :=
        TauCeti.PDE.directionalConvection_planarShearVelocity_self differentiableAt_id
      have hlap : Laplacian.laplacian (fun y ↦ U (t, y)) x = 0 :=
        TauCeti.PDE.laplacian_planarShearVelocity_id x
      rw [hdt, hconv, hlap, hgrad_p x]
      simp [f]

end PDEBenchmarks

end Papers.arxiv_2311_12902
