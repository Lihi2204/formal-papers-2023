module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixuan Feng, "Spin Statistics and Field
   Equations for any Spin", arXiv:2304.11394 (v1), https://arxiv.org/abs/2304.11394v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Papers.arxiv_2304_11394.PauliJordanKernel
public import Papers.arxiv_2304_11394.Spacetime

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spacelike Vanishing of the Pauli–Jordan Commutator Distribution

This module proves the causal vanishing theorem `pauliJordan_eq_zero_of_spacelike` for the
distributional Pauli–Jordan commutator `pauliJordan` defined in `PauliJordanKernel`: for any mass
`m > 0` and any Schwartz test functions `f, g ∈ 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)` whose supports are
spacelike separated (`∀ x ∈ tsupport f, ∀ y ∈ tsupport g, IsSpacelike (x - y)`),
`pauliJordan m f g = 0`.

The proof reduces general Schwartz functions to compactly supported approximations via
`exists_compactSupport_tendsto_pauliJordan`, regularizes with `exp(-ε E_m(p))` (`ε → 0⁺`),
applies Fubini's theorem to write `Δ_ε(f, g)` against `W_ε(x - y) - W_ε(y - x)`, rotates `x - y`
into the `(0, 3)`-plane via `exists_su2_lorentzMatrix_spacelike_e3`, substitutes `p₃ = M_⊥ sinh u`
(`M_⊥ = √(p₁² + p₂² + m²)`), shifts the contour `u ↦ u + i π / 2` via Cauchy–Goursat, and concludes
by dominated convergence.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `pauliJordan_eq_zero_of_spacelike`: vanishing of `pauliJordan m f g` for spacelike-separated
  Schwartz test functions `f, g`.

## Source correspondence

* `main.tex` (`arXiv:2304.11394v1`):
  * Section 3 (`L607–L642`): spacelike vanishing of the Pauli–Jordan commutator distribution.
-/

public section

noncomputable section

open Matrix Complex MeasureTheory Filter Topology Real TauCeti
open scoped FourierTransform SchwartzMap RealInnerProductSpace

namespace Papers.arxiv_2304_11394

/-! ### 1. Regularized Kernel, Fubini Representation, and Continuity -/

private theorem minkowskiDot_massShellVec_eq (m : ℝ) (p : EuclideanSpace ℝ (Fin 3))
    (z : Fin 4 → ℝ) :
    minkowskiDot (massShellVec m p) z =
      -(massShellEnergy m p * z 0) + p 0 * z 1 + p 1 * z 2 + p 2 * z 3 := by
  rw [minkowskiDot_eq, massShellVec_zero_coord]
  have h1 : massShellVec m p 1 = p 0 :=
    (spatialPart_apply_zero _).symm.trans (congrFun (spatialPart_massShellVec m p) 0)
  have h2 : massShellVec m p 2 = p 1 :=
    (spatialPart_apply_one _).symm.trans (congrFun (spatialPart_massShellVec m p) 1)
  have h3 : massShellVec m p 3 = p 2 :=
    (spatialPart_apply_two _).symm.trans (congrFun (spatialPart_massShellVec m p) 2)
  rw [h1, h2, h3]

private def pauliJordanRegIntegrand (m ε : ℝ) (z : Fin 4 → ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  (((2 * massShellEnergy m p : ℝ)⁻¹ : ℝ) : ℂ) *
    Complex.exp (-(ε : ℂ) * (massShellEnergy m p : ℂ) +
      Complex.I * (minkowskiDot (massShellVec m p) z : ℂ))

private def pauliJordanRegKernel (m ε : ℝ) (z : Fin 4 → ℝ) : ℂ :=
  ∫ p : EuclideanSpace ℝ (Fin 3), pauliJordanRegIntegrand m ε z p

private theorem norm_pauliJordanRegIntegrand_le {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε)
    (z : Fin 4 → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    ‖pauliJordanRegIntegrand m ε z p‖ ≤ (2 * m)⁻¹ * Real.exp (-ε * ‖p‖) := by
  rw [pauliJordanRegIntegrand, norm_mul, Complex.norm_exp]
  have hre : (-(ε : ℂ) * (massShellEnergy m p : ℂ) +
      Complex.I * (minkowskiDot (massShellVec m p) z : ℂ)).re =
      -ε * massShellEnergy m p := by
    simp [Complex.add_re, Complex.mul_re]
  rw [hre]
  calc ‖(((2 * massShellEnergy m p : ℝ)⁻¹ : ℝ) : ℂ)‖ * Real.exp (-ε * massShellEnergy m p)
      ≤ (2 * m)⁻¹ * Real.exp (-ε * ‖p‖) :=
        mul_le_mul (norm_inv_two_massShellEnergy_le hm p)
          (Real.exp_le_exp.mpr (by nlinarith [norm_le_massShellEnergy (m := m) p]))
          (Real.exp_pos _).le (by positivity)

private theorem continuous_pauliJordanRegIntegrand {m : ℝ} (hm : 0 < m) (ε : ℝ) (z : Fin 4 → ℝ) :
    Continuous (pauliJordanRegIntegrand m ε z) := by
  have hdot : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦
      minkowskiDot (massShellVec m p) z) := by
    simp_rw [minkowskiDot_massShellVec_eq]
    have hc (i : Fin 3) : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ p i) :=
      PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i
    have hE := continuous_massShellEnergy_euc m
    fun_prop
  exact (continuous_inv_two_massShellEnergy hm).mul
    (Complex.continuous_exp.comp
      ((continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_massShellEnergy_euc m))).add
        (continuous_const.mul (Complex.continuous_ofReal.comp hdot))))

private theorem integrable_pauliJordanRegKernel_integrand {m ε : ℝ} (hm : 0 < m)
    (hε : 0 < ε) (z : Fin 4 → ℝ) :
    Integrable (pauliJordanRegIntegrand m ε z) :=
  ((integrable_exp_neg_mul_norm (V := EuclideanSpace ℝ (Fin 3))
    (c := ε) hε).const_mul (2 * m)⁻¹).mono'
    (continuous_pauliJordanRegIntegrand hm ε z).aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_pauliJordanRegIntegrand_le hm hε z))

private theorem norm_pauliJordanRegKernel_le {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε)
    (z : Fin 4 → ℝ) :
    ‖pauliJordanRegKernel m ε z‖ ≤
      (2 * m)⁻¹ * ∫ p : EuclideanSpace ℝ (Fin 3), Real.exp (-ε * ‖p‖) := by
  calc ‖pauliJordanRegKernel m ε z‖
      ≤ ∫ p : EuclideanSpace ℝ (Fin 3), ‖pauliJordanRegIntegrand m ε z p‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ p : EuclideanSpace ℝ (Fin 3), (2 * m)⁻¹ * Real.exp (-ε * ‖p‖) :=
        integral_mono (integrable_pauliJordanRegKernel_integrand hm hε z).norm
          ((integrable_exp_neg_mul_norm (V := EuclideanSpace ℝ (Fin 3))
            (c := ε) hε).const_mul (2 * m)⁻¹)
          (norm_pauliJordanRegIntegrand_le hm hε z)
    _ = (2 * m)⁻¹ * ∫ p : EuclideanSpace ℝ (Fin 3), Real.exp (-ε * ‖p‖) :=
        integral_const_mul _ _

private theorem continuous_pauliJordanRegKernel_sub {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε)
    (σ : ℝ) :
    Continuous (fun xy : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      pauliJordanRegKernel m ε (σ • (xy.1 - xy.2))) := by
  rw [continuous_iff_continuousAt]
  intro xy₀
  refine continuousAt_of_dominated
    (bound := fun p : EuclideanSpace ℝ (Fin 3) ↦ (2 * m)⁻¹ * Real.exp (-ε * ‖p‖))
    (Filter.Eventually.of_forall fun xy ↦
      (continuous_pauliJordanRegIntegrand hm ε (σ • (xy.1 - xy.2))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun xy ↦ Filter.Eventually.of_forall fun p ↦
      norm_pauliJordanRegIntegrand_le hm hε (σ • (xy.1 - xy.2)) p)
    ((integrable_exp_neg_mul_norm (V := EuclideanSpace ℝ (Fin 3)) (c := ε) hε).const_mul _)
    (Filter.Eventually.of_forall fun p ↦ ?_)
  have hdot : Continuous (fun xy : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      minkowskiDot (massShellVec m p) (σ • (xy.1 - xy.2))) := by
    have heq : (fun xy : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
        minkowskiDot (massShellVec m p) (σ • (xy.1 - xy.2))) =
        fun xy ↦ -(massShellVec m p 0 * (σ * (xy.1 0 - xy.2 0))) +
          massShellVec m p 1 * (σ * (xy.1 1 - xy.2 1)) +
          massShellVec m p 2 * (σ * (xy.1 2 - xy.2 2)) +
          massShellVec m p 3 * (σ * (xy.1 3 - xy.2 3)) := by
      funext xy; rw [minkowskiDot_eq]; simp [Pi.smul_apply, Pi.sub_apply]
    rw [heq]
    have hc1 (μ : Fin 4) : Continuous
        (fun xy : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ xy.1 μ) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) μ).comp continuous_fst
    have hc2 (μ : Fin 4) : Continuous
        (fun xy : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ xy.2 μ) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) μ).comp continuous_snd
    fun_prop
  exact (continuous_const.mul (Complex.continuous_exp.comp
    (continuous_const.add (continuous_const.mul
      (Complex.continuous_ofReal.comp hdot))))).continuousAt

private theorem massShellVec_boost' {m : ℝ} (hm : 0 < m)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : EuclideanSpace ℝ (Fin 3)) :
    massShellVec m (massShellBoostMap hm Λ p) = lorentzMatrix Λ *ᵥ massShellVec m p := by
  have hmem : OnMassShell m (lorentzMatrix Λ *ᵥ massShellVec m p) :=
    onMassShell_lorentzMatrix_mulVec hm Λ (onMassShell_massShellVec hm p)
  rw [massShellBoostMap_apply, WithLp.ofLp_toLp]
  exact (eq_massShellVec_of_onMassShell hmem).symm

private theorem pauliJordanRegKernel_su2_invariant {m ε : ℝ} (hm : 0 < m)
    (U : TauCeti.SU2) (z : Fin 4 → ℝ) :
    pauliJordanRegKernel m ε (lorentzMatrix (Matrix.specialUnitaryGroup.toSL U) *ᵥ z) =
      pauliJordanRegKernel m ε z := by
  let Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ := Matrix.specialUnitaryGroup.toSL U
  rw [pauliJordanRegKernel, pauliJordanRegKernel]
  simp_rw [pauliJordanRegIntegrand]
  have h_eq := integral_massShell_lorentzInv hm Λ
    (fun q : EuclideanSpace ℝ (Fin 3) ↦
      Complex.exp (-(ε : ℂ) * (massShellEnergy m q : ℂ) +
        Complex.I * (minkowskiDot (massShellVec m q)
          (lorentzMatrix Λ *ᵥ z) : ℂ)))
  simp_rw [smul_eq_mul, ← Complex.ofReal_inv] at h_eq
  rw [h_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only
  have hE : massShellEnergy m (massShellBoostMap hm Λ p) = massShellEnergy m p := by
    have h0 := congr_fun (massShellVec_boost' hm Λ p) 0
    rw [massShellVec_zero_coord, lorentzMatrix_toSL_mulVec] at h0
    exact h0.trans (massShellVec_zero_coord m p)
  have hdot : minkowskiDot (massShellVec m (massShellBoostMap hm Λ p)) (lorentzMatrix Λ *ᵥ z) =
      minkowskiDot (massShellVec m p) z := by
    rw [massShellVec_boost' hm Λ p, minkowskiDot_lorentzMatrix_mulVec]
  rw [hE, hdot]

private def pauliJordanDoubleIntegrand (m ε : ℝ) (f g : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ))
    (p : EuclideanSpace ℝ (Fin 3))
    (xy : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) : ℂ :=
  (((2 * massShellEnergy m p : ℝ)⁻¹ : ℝ) : ℂ) *
    Complex.exp (-(ε : ℂ) * (massShellEnergy m p : ℂ)) *
    (Complex.exp (Complex.I * (minkowskiDot (massShellVec m p) xy.1 : ℂ)) * f xy.1) *
    (Complex.exp (-Complex.I * (minkowskiDot (massShellVec m p) xy.2 : ℂ)) * g xy.2)

private theorem continuous_pauliJordanDoubleIntegrand {m : ℝ} (hm : 0 < m) (ε : ℝ)
    (f g : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) :
    Continuous (Function.uncurry (pauliJordanDoubleIntegrand m ε f g)) := by
  have hE1 : Continuous (fun a : EuclideanSpace ℝ (Fin 3) ×
        (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) ↦
        massShellEnergy m a.1) := (continuous_massShellEnergy_euc m).comp continuous_fst
  have hp (i : Fin 3) : Continuous (fun a : EuclideanSpace ℝ (Fin 3) ×
        (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) ↦ a.1 i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp continuous_fst
  have hx1 (μ : Fin 4) : Continuous (fun a : EuclideanSpace ℝ (Fin 3) ×
        (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) ↦ a.2.1 μ) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) μ).comp
      (continuous_fst.comp continuous_snd)
  have hx2 (μ : Fin 4) : Continuous (fun a : EuclideanSpace ℝ (Fin 3) ×
        (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) ↦ a.2.2 μ) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) μ).comp
      (continuous_snd.comp continuous_snd)
  have hd0 : Continuous (fun a : EuclideanSpace ℝ (Fin 3) ×
        (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) ↦
        minkowskiDot (massShellVec m a.1) a.2.1) := by
    simp_rw [minkowskiDot_massShellVec_eq]; fun_prop
  have hd1 : Continuous (fun a : EuclideanSpace ℝ (Fin 3) ×
        (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) ↦
        minkowskiDot (massShellVec m a.1) a.2.2) := by
    simp_rw [minkowskiDot_massShellVec_eq]; fun_prop
  have hE' : Continuous (fun a : EuclideanSpace ℝ (Fin 3) ×
      (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) ↦
      (((2 * massShellEnergy m a.1 : ℝ)⁻¹ : ℝ) : ℂ)) :=
    (continuous_inv_two_massShellEnergy hm).comp continuous_fst
  have hexp0 : Continuous (fun a : EuclideanSpace ℝ (Fin 3) ×
      (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) ↦
      Complex.exp (-(ε : ℂ) * (massShellEnergy m a.1 : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hE1))
  have hf1 : Continuous (fun a : EuclideanSpace ℝ (Fin 3) ×
      (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) ↦ f a.2.1) :=
    f.continuous.comp (continuous_fst.comp continuous_snd)
  have hg2 : Continuous (fun a : EuclideanSpace ℝ (Fin 3) ×
      (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) ↦ g a.2.2) :=
    g.continuous.comp (continuous_snd.comp continuous_snd)
  change Continuous (fun a : EuclideanSpace ℝ (Fin 3) ×
      (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) ↦
      pauliJordanDoubleIntegrand m ε f g a.1 a.2)
  simp_rw [pauliJordanDoubleIntegrand]
  exact ((hE'.mul hexp0).mul ((Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp hd0))).mul hf1)).mul
    ((Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp hd1))).mul hg2)

private theorem integrable_pauliJordanDoubleIntegrand {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε)
    (f g : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) :
    Integrable (Function.uncurry (pauliJordanDoubleIntegrand m ε f g)) (volume.prod volume) := by
  have hp_int : Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦
      (2 * m)⁻¹ * Real.exp (-ε * ‖p‖)) :=
    (integrable_exp_neg_mul_norm (V := EuclideanSpace ℝ (Fin 3)) (c := ε) hε).const_mul _
  have hxy_int : Integrable (fun xy : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      ‖f xy.1‖ * ‖g xy.2‖) := by
    rw [Measure.volume_eq_prod]
    exact f.integrable.norm.mul_prod g.integrable.norm
  refine (hp_int.mul_prod hxy_int).mono'
    (continuous_pauliJordanDoubleIntegrand hm ε f g).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ⟨p, xy⟩ ↦ ?_)
  have hnorm1 : ‖Complex.exp (Complex.I * (minkowskiDot (massShellVec m p) xy.1 : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hnorm2 : ‖Complex.exp (-Complex.I * (minkowskiDot (massShellVec m p) xy.2 : ℂ))‖ = 1 := by
    rw [show -Complex.I * (minkowskiDot (massShellVec m p) xy.2 : ℂ) =
          ((-(minkowskiDot (massShellVec m p) xy.2) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hre : (-(ε : ℂ) * (massShellEnergy m p : ℂ)).re = -ε * massShellEnergy m p := by
    simp [Complex.mul_re]
  rw [Function.uncurry_apply_pair, pauliJordanDoubleIntegrand, norm_mul, norm_mul, norm_mul,
    norm_mul, norm_mul, Complex.norm_exp, hre, hnorm1, hnorm2, one_mul, one_mul]
  have h1 : ‖(((2 * massShellEnergy m p : ℝ)⁻¹ : ℝ) : ℂ)‖ *
      Real.exp (-ε * massShellEnergy m p) ≤ (2 * m)⁻¹ * Real.exp (-ε * ‖p‖) :=
    mul_le_mul (norm_inv_two_massShellEnergy_le hm p)
      (Real.exp_le_exp.mpr (by nlinarith [norm_le_massShellEnergy (m := m) p]))
      (Real.exp_pos _).le (by positivity)
  rw [mul_assoc, mul_assoc]
  calc ‖(((2 * massShellEnergy m p : ℝ)⁻¹ : ℝ) : ℂ)‖ *
          (Real.exp (-ε * massShellEnergy m p) * (‖f xy.1‖ * ‖g xy.2‖))
      = (‖(((2 * massShellEnergy m p : ℝ)⁻¹ : ℝ) : ℂ)‖ *
          Real.exp (-ε * massShellEnergy m p)) * (‖f xy.1‖ * ‖g xy.2‖) := by ring
    _ ≤ ((2 * m)⁻¹ * Real.exp (-ε * ‖p‖)) * (‖f xy.1‖ * ‖g xy.2‖) :=
        mul_le_mul_of_nonneg_right h1 (mul_nonneg (norm_nonneg _) (norm_nonneg _))

private theorem pauliJordanPos_reg_eq_double_integral {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε)
    (f g : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) :
    (∫ p : EuclideanSpace ℝ (Fin 3),
        Complex.exp (-(ε : ℂ) * (massShellEnergy m p : ℂ)) *
          ((((2 * massShellEnergy m p : ℝ)⁻¹ : ℝ) : ℂ) *
            spacetimePosWavePairing m f p * spacetimeNegWavePairing m g p)) =
      ∫ xy : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4),
        f xy.1 * g xy.2 * pauliJordanRegKernel m ε (xy.1 - xy.2) := by
  have hLHS : (∫ p : EuclideanSpace ℝ (Fin 3),
      Complex.exp (-(ε : ℂ) * (massShellEnergy m p : ℂ)) *
        ((((2 * massShellEnergy m p : ℝ)⁻¹ : ℝ) : ℂ) *
          spacetimePosWavePairing m f p * spacetimeNegWavePairing m g p)) =
      ∫ p : EuclideanSpace ℝ (Fin 3),
        ∫ xy : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4),
          pauliJordanDoubleIntegrand m ε f g p xy := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    have hH_eq : (fun xy : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
          pauliJordanDoubleIntegrand m ε f g p xy) =
        fun xy ↦ ((((2 * massShellEnergy m p : ℝ)⁻¹ : ℝ) : ℂ) *
          Complex.exp (-(ε : ℂ) * (massShellEnergy m p : ℂ))) *
          ((Complex.exp (Complex.I * (minkowskiDot (massShellVec m p) xy.1 : ℂ)) * f xy.1) *
            (Complex.exp (-Complex.I * (minkowskiDot (massShellVec m p) xy.2 : ℂ)) * g xy.2)) := by
      funext xy; simp only [pauliJordanDoubleIntegrand]; ring
    dsimp only
    rw [hH_eq, integral_const_mul, Measure.volume_eq_prod,
      integral_prod_mul
        (fun x : EuclideanSpace ℝ (Fin 4) ↦
          Complex.exp (Complex.I * (minkowskiDot (massShellVec m p) x : ℂ)) * f x)
        (fun y : EuclideanSpace ℝ (Fin 4) ↦
          Complex.exp (-Complex.I * (minkowskiDot (massShellVec m p) y : ℂ)) * g y),
      spacetimePosWavePairing_apply, spacetimeNegWavePairing_apply]
    ring
  rw [hLHS, integral_integral_swap (integrable_pauliJordanDoubleIntegrand hm hε f g)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun xy ↦ ?_)
  have hH_eq : (fun p : EuclideanSpace ℝ (Fin 3) ↦
        pauliJordanDoubleIntegrand m ε f g p xy) =
      fun p ↦ (f xy.1 * g xy.2) * pauliJordanRegIntegrand m ε (xy.1 - xy.2) p := by
    funext p
    have hsub : minkowskiDot (massShellVec m p) xy.1 -
        minkowskiDot (massShellVec m p) xy.2 =
        minkowskiDot (massShellVec m p) (xy.1 - xy.2) := by
      rw [minkowskiDot_eq, minkowskiDot_eq, minkowskiDot_eq]
      simp only [Pi.sub_apply]; ring
    simp only [pauliJordanDoubleIntegrand, pauliJordanRegIntegrand]
    calc (((2 * massShellEnergy m p : ℝ)⁻¹ : ℝ) : ℂ) *
            Complex.exp (-(ε : ℂ) * (massShellEnergy m p : ℂ)) *
            (Complex.exp (Complex.I * (minkowskiDot (massShellVec m p) xy.1 : ℂ)) * f xy.1) *
            (Complex.exp (-Complex.I * (minkowskiDot (massShellVec m p) xy.2 : ℂ)) * g xy.2)
        = (f xy.1 * g xy.2) * ((((2 * massShellEnergy m p : ℝ)⁻¹ : ℝ) : ℂ) *
            (Complex.exp (-(ε : ℂ) * (massShellEnergy m p : ℂ)) *
              (Complex.exp (Complex.I * (minkowskiDot (massShellVec m p) xy.1 : ℂ)) *
                Complex.exp (-Complex.I * (minkowskiDot (massShellVec m p) xy.2 : ℂ))))) := by
          ring
      _ = (f xy.1 * g xy.2) * ((((2 * massShellEnergy m p : ℝ)⁻¹ : ℝ) : ℂ) *
            Complex.exp (-(ε : ℂ) * (massShellEnergy m p : ℂ) +
              Complex.I * (minkowskiDot (massShellVec m p) (xy.1 - xy.2) : ℂ))) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 3; rw [← hsub, Complex.ofReal_sub]; ring
  dsimp only
  rw [hH_eq, integral_const_mul, pauliJordanRegKernel]

private theorem pauliJordan_reg_sub_eq_double_integral {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε)
    (f g : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) :
    (∫ p : EuclideanSpace ℝ (Fin 3),
        Complex.exp (-(ε : ℂ) * (massShellEnergy m p : ℂ)) *
          ((((2 * massShellEnergy m p : ℝ)⁻¹ : ℝ) : ℂ) *
            spacetimePosWavePairing m f p * spacetimeNegWavePairing m g p)) -
      (∫ p : EuclideanSpace ℝ (Fin 3),
        Complex.exp (-(ε : ℂ) * (massShellEnergy m p : ℂ)) *
          ((((2 * massShellEnergy m p : ℝ)⁻¹ : ℝ) : ℂ) *
            spacetimePosWavePairing m g p * spacetimeNegWavePairing m f p)) =
      ∫ xy : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4),
        f xy.1 * g xy.2 *
          (pauliJordanRegKernel m ε (xy.1 - xy.2) - pauliJordanRegKernel m ε (xy.2 - xy.1)) := by
  rw [pauliJordanPos_reg_eq_double_integral hm hε f g,
    pauliJordanPos_reg_eq_double_integral hm hε g f]
  have hint (a b : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) (σ : ℝ) :
      Integrable (fun xy : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
        a xy.1 * b xy.2 * pauliJordanRegKernel m ε (σ • (xy.1 - xy.2))) := by
    let C : ℝ := (2 * m)⁻¹ * ∫ p : EuclideanSpace ℝ (Fin 3), Real.exp (-ε * ‖p‖)
    have hab : Integrable (fun xy : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
        ‖a xy.1‖ * ‖b xy.2‖) := by
      rw [Measure.volume_eq_prod]
      exact a.integrable.norm.mul_prod b.integrable.norm
    refine (hab.const_mul C).mono' ?_ ?_
    · exact (((a.continuous.comp continuous_fst).mul
        (b.continuous.comp continuous_snd)).aestronglyMeasurable).mul
        (continuous_pauliJordanRegKernel_sub hm hε σ).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun xy ↦ ?_
      rw [norm_mul, norm_mul]
      calc ‖a xy.1‖ * ‖b xy.2‖ * ‖pauliJordanRegKernel m ε (σ • (xy.1 - xy.2))‖
          ≤ ‖a xy.1‖ * ‖b xy.2‖ * C :=
            mul_le_mul_of_nonneg_left (norm_pauliJordanRegKernel_le hm hε _) (by positivity)
        _ = C * (‖a xy.1‖ * ‖b xy.2‖) := by ring
  have hint_pos : Integrable (fun xy : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      f xy.1 * g xy.2 * pauliJordanRegKernel m ε (xy.1 - xy.2)) := by
    simpa only [one_smul] using hint f g 1
  have hint_neg : Integrable (fun xy : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      f xy.1 * g xy.2 * pauliJordanRegKernel m ε (xy.2 - xy.1)) := by
    simpa only [neg_one_smul, neg_sub] using hint f g (-1)
  have hswap : (∫ xy : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4),
      g xy.1 * f xy.2 * pauliJordanRegKernel m ε (xy.1 - xy.2)) =
      ∫ xy : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4),
        f xy.1 * g xy.2 * pauliJordanRegKernel m ε (xy.2 - xy.1) := by
    rw [Measure.volume_eq_prod,
      ← (Measure.measurePreserving_swap (μ := volume) (ν := volume)).integral_comp
        MeasurableEquiv.prodComm.measurableEmbedding
        (fun xy : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
          g xy.1 * f xy.2 * pauliJordanRegKernel m ε (xy.1 - xy.2)),
      ← Measure.volume_eq_prod]
    refine integral_congr_ae (Filter.Eventually.of_forall fun xy ↦ ?_)
    dsimp only [Prod.swap]; ring
  rw [hswap, ← integral_sub hint_pos hint_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun xy ↦ ?_)
  dsimp only; ring

/-! ### 2. Complex Contour Shift and `(0, 3)`-Plane Reduction -/

private theorem abs_sinh_le_cosh (u : ℝ) : |Real.sinh u| ≤ Real.cosh u := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (Real.cosh_pos u).le]
  exact Real.sqrt_le_sqrt (by linarith [Real.cosh_sq_sub_sinh_sq u])

private theorem sub_abs_mul_cosh_le (t r u : ℝ) :
    (r - |t|) * Real.cosh u ≤ r * Real.cosh u - t * Real.sinh u := by
  have hts : t * Real.sinh u ≤ |t| * Real.cosh u := by
    calc t * Real.sinh u ≤ |t * Real.sinh u| := le_abs_self _
      _ = |t| * |Real.sinh u| := abs_mul _ _
      _ ≤ |t| * Real.cosh u := mul_le_mul_of_nonneg_left (abs_sinh_le_cosh u) (abs_nonneg t)
  linarith

private theorem integral_contour_shift_hyp {M ε t r : ℝ} (hM : 0 < M) (hε : 0 < ε)
    (htr : |t| < r) :
    (∫ u : ℝ, Complex.exp (-(ε : ℂ) * (M : ℂ) * Complex.cosh (u : ℂ) +
        Complex.I * (M : ℂ) * ((r : ℂ) * Complex.sinh (u : ℂ) -
          (t : ℂ) * Complex.cosh (u : ℂ)))) =
      ∫ u : ℝ, Complex.exp (-Complex.I * (ε : ℂ) * (M : ℂ) * Complex.sinh (u : ℂ) -
        (M : ℂ) * ((r : ℂ) * Complex.cosh (u : ℂ) - (t : ℂ) * Complex.sinh (u : ℂ))) := by
  let F : ℂ → ℂ := fun ζ ↦
    Complex.exp (-(ε : ℂ) * (M : ℂ) * Complex.cosh ζ +
      Complex.I * (M : ℂ) * ((r : ℂ) * Complex.sinh ζ - (t : ℂ) * Complex.cosh ζ))
  have hF_diff : Differentiable ℂ F :=
    Complex.differentiable_exp.comp
      (((differentiable_const _).mul Complex.differentiable_cosh).add
        ((differentiable_const _).mul
          (((differentiable_const _).mul Complex.differentiable_sinh).sub
            ((differentiable_const _).mul Complex.differentiable_cosh))))
  have hshift_eval (u : ℝ) :
      F ((u : ℂ) + ((π / 2 : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-Complex.I * (ε : ℂ) * (M : ℂ) * Complex.sinh (u : ℂ) -
          (M : ℂ) * ((r : ℂ) * Complex.cosh (u : ℂ) - (t : ℂ) * Complex.sinh (u : ℂ))) := by
    have hcosh : Complex.cosh ((u : ℂ) + ((π / 2 : ℝ) : ℂ) * Complex.I) =
        Complex.I * Complex.sinh (u : ℂ) := by
      rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp; ring
    have hsinh : Complex.sinh ((u : ℂ) + ((π / 2 : ℝ) : ℂ) * Complex.I) =
        Complex.I * Complex.cosh (u : ℂ) := by
      rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp; ring
    dsimp only [F]; rw [hcosh, hsinh]; congr 1
    calc -(ε : ℂ) * (M : ℂ) * (Complex.I * Complex.sinh (u : ℂ)) +
          Complex.I * (M : ℂ) *
            ((r : ℂ) * (Complex.I * Complex.cosh (u : ℂ)) -
              (t : ℂ) * (Complex.I * Complex.sinh (u : ℂ)))
        = -Complex.I * (ε : ℂ) * (M : ℂ) * Complex.sinh (u : ℂ) +
            (Complex.I * Complex.I) * (M : ℂ) *
              ((r : ℂ) * Complex.cosh (u : ℂ) - (t : ℂ) * Complex.sinh (u : ℂ)) := by ring
      _ = -Complex.I * (ε : ℂ) * (M : ℂ) * Complex.sinh (u : ℂ) -
            (M : ℂ) * ((r : ℂ) * Complex.cosh (u : ℂ) - (t : ℂ) * Complex.sinh (u : ℂ)) := by
          rw [Complex.I_mul_I]; ring
  let δ : ℝ := min ε (r - |t|)
  have hδ : 0 < δ := lt_min hε (sub_pos.mpr htr)
  have hstrip_bound : ∀ (u : ℝ) {y : ℝ}, y ∈ Set.Icc (0 : ℝ) (π / 2) →
      ‖F ((u : ℂ) + (y : ℂ) * Complex.I)‖ ≤ Real.exp (-M * δ * Real.cosh u) := by
    intro u y hy
    have hcosh : Complex.cosh ((u : ℂ) + (y : ℂ) * Complex.I) =
        (Real.cosh u * Real.cos y : ℂ) + Complex.I * (Real.sinh u * Real.sin y : ℂ) := by
      rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
      ring
    have hsinh : Complex.sinh ((u : ℂ) + (y : ℂ) * Complex.I) =
        (Real.sinh u * Real.cos y : ℂ) + Complex.I * (Real.cosh u * Real.sin y : ℂ) := by
      rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
      ring
    dsimp only [F]; rw [Complex.norm_exp, hcosh, hsinh, Real.exp_le_exp]
    have hre : (-(ε : ℂ) * (M : ℂ) *
          ((Real.cosh u * Real.cos y : ℂ) + Complex.I * (Real.sinh u * Real.sin y : ℂ)) +
          Complex.I * (M : ℂ) *
            ((r : ℂ) *
                ((Real.sinh u * Real.cos y : ℂ) + Complex.I * (Real.cosh u * Real.sin y : ℂ)) -
              (t : ℂ) *
                ((Real.cosh u * Real.cos y : ℂ) + Complex.I * (Real.sinh u * Real.sin y : ℂ)))).re =
        -M * (ε * Real.cos y * Real.cosh u + Real.sin y * (r * Real.cosh u - t * Real.sinh u)) := by
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re,
        Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hre]
    have hcos_nn : 0 ≤ Real.cos y :=
      Real.cos_nonneg_of_mem_Icc ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans hy.1, hy.2⟩
    have hsin_nn : 0 ≤ Real.sin y :=
      Real.sin_nonneg_of_mem_Icc ⟨hy.1, hy.2.trans (half_le_self Real.pi_pos.le)⟩
    have hcs1 : 1 ≤ Real.cos y + Real.sin y := by
      have hsq : 1 ≤ (Real.cos y + Real.sin y) ^ 2 := by
        calc (1 : ℝ) = Real.cos y ^ 2 + Real.sin y ^ 2 := (Real.cos_sq_add_sin_sq y).symm
          _ ≤ Real.cos y ^ 2 + Real.sin y ^ 2 + 2 * Real.cos y * Real.sin y := by nlinarith
          _ = (Real.cos y + Real.sin y) ^ 2 := by ring
      nlinarith [add_nonneg hcos_nn hsin_nn]
    have hlow : δ * Real.cosh u ≤
        ε * Real.cos y * Real.cosh u + Real.sin y * (r * Real.cosh u - t * Real.sinh u) := by
      calc δ * Real.cosh u ≤ δ * (Real.cos y + Real.sin y) * Real.cosh u := by
            have := mul_le_mul_of_nonneg_left hcs1 hδ.le
            nlinarith [(Real.cosh_pos u).le]
        _ = δ * Real.cos y * Real.cosh u + δ * Real.sin y * Real.cosh u := by ring
        _ ≤ ε * Real.cos y * Real.cosh u + (r - |t|) * Real.sin y * Real.cosh u := by
            gcongr; exacts [min_le_left _ _, min_le_right _ _]
        _ = ε * Real.cos y * Real.cosh u + Real.sin y * ((r - |t|) * Real.cosh u) := by ring
        _ ≤ ε * Real.cos y * Real.cosh u + Real.sin y * (r * Real.cosh u - t * Real.sinh u) := by
            gcongr; exact sub_abs_mul_cosh_le t r u
    nlinarith
  have hrect (R : ℝ) :
      ‖(∫ u in (-R)..R, F (u : ℂ)) -
          (∫ u in (-R)..R, F ((u : ℂ) + ((π / 2 : ℝ) : ℂ) * Complex.I))‖ ≤
        π * Real.exp (-M * δ * Real.cosh R) := by
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
      ((-R : ℝ) : ℂ) ((R : ℂ) + ((π / 2 : ℝ) : ℂ) * Complex.I) hF_diff.differentiableOn
    have hre1 : ((-R : ℝ) : ℂ).re = -R := by simp
    have him1 : ((-R : ℝ) : ℂ).im = 0 := by simp
    have hre2 : ((R : ℂ) + ((π / 2 : ℝ) : ℂ) * Complex.I).re = R := by simp
    have him2 : ((R : ℂ) + ((π / 2 : ℝ) : ℂ) * Complex.I).im = π / 2 := by simp
    rw [hre1, him1, hre2, him2] at hcauchy
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at hcauchy
    have hdiff_eq : (∫ u in (-R)..R, F (u : ℂ)) -
          (∫ u in (-R)..R, F ((u : ℂ) + ((π / 2 : ℝ) : ℂ) * Complex.I)) =
        Complex.I • (∫ y in (0 : ℝ)..(π / 2), F (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I • (∫ y in (0 : ℝ)..(π / 2), F ((R : ℂ) + (y : ℂ) * Complex.I)) := by
      linear_combination hcauchy
    rw [hdiff_eq]
    have hside (x₀ : ℝ) (hx₀ : x₀ = R ∨ x₀ = -R) :
        ‖Complex.I • ∫ y in (0 : ℝ)..(π / 2), F ((x₀ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          (π / 2) * Real.exp (-M * δ * Real.cosh R) := by
      rw [norm_smul, Complex.norm_I, one_mul]
      have hbd : ∀ y ∈ Set.uIoc (0 : ℝ) (π / 2),
          ‖F ((x₀ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ Real.exp (-M * δ * Real.cosh R) := by
        intro y hy
        rw [Set.uIoc_of_le Real.pi_div_two_pos.le] at hy
        have hst := hstrip_bound x₀ ⟨hy.1.le, hy.2⟩
        rcases hx₀ with rfl | rfl
        · exact hst
        · simpa [Real.cosh_neg] using hst
      calc ‖∫ y in (0 : ℝ)..(π / 2), F ((x₀ : ℂ) + (y : ℂ) * Complex.I)‖
          ≤ Real.exp (-M * δ * Real.cosh R) * |(π / 2) - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hbd
        _ = (π / 2) * Real.exp (-M * δ * Real.cosh R) := by
            rw [sub_zero, abs_of_pos Real.pi_div_two_pos]; ring
    calc ‖Complex.I • (∫ y in (0 : ℝ)..(π / 2), F (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
            Complex.I • (∫ y in (0 : ℝ)..(π / 2), F ((R : ℂ) + (y : ℂ) * Complex.I))‖
        ≤ ‖Complex.I • (∫ y in (0 : ℝ)..(π / 2), F (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ +
            ‖Complex.I • (∫ y in (0 : ℝ)..(π / 2), F ((R : ℂ) + (y : ℂ) * Complex.I))‖ :=
          norm_sub_le _ _
      _ ≤ (π / 2) * Real.exp (-M * δ * Real.cosh R) +
            (π / 2) * Real.exp (-M * δ * Real.cosh R) :=
          add_le_add (hside (-R) (Or.inr rfl)) (hside R (Or.inl rfl))
      _ = π * Real.exp (-M * δ * Real.cosh R) := by ring
  have hint_bot : Integrable (fun u : ℝ ↦ F (u : ℂ)) := by
    refine (integrable_exp_neg_mul_cosh (mul_pos hε hM)).mono'
      (hF_diff.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only [F]; rw [Complex.norm_exp, Real.exp_le_exp]
    have hre : (-(ε : ℂ) * (M : ℂ) * Complex.cosh (u : ℂ) +
        Complex.I * (M : ℂ) *
          ((r : ℂ) * Complex.sinh (u : ℂ) - (t : ℂ) * Complex.cosh (u : ℂ))).re =
        -(ε * M) * Real.cosh u := by
      rw [← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re,
        Complex.sub_im, Complex.mul_im, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hre]
  have hint_top : Integrable (fun u : ℝ ↦ F ((u : ℂ) + ((π / 2 : ℝ) : ℂ) * Complex.I)) := by
    refine (integrable_exp_neg_mul_cosh (mul_pos hM (sub_pos.mpr htr))).mono'
      (hF_diff.continuous.comp
        (Complex.continuous_ofReal.add continuous_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u ↦ ?_)
    rw [hshift_eval u, Complex.norm_exp, Real.exp_le_exp]
    have hre : (-Complex.I * (ε : ℂ) * (M : ℂ) * Complex.sinh (u : ℂ) -
        (M : ℂ) * ((r : ℂ) * Complex.cosh (u : ℂ) - (t : ℂ) * Complex.sinh (u : ℂ))).re =
        -M * (r * Real.cosh u - t * Real.sinh u) := by
      rw [← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
      simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re]
      ring
    rw [hre]; nlinarith [sub_abs_mul_cosh_le t r u]
  have hlim_diff_zero : Tendsto (fun R : ℝ ↦ (∫ u in (-R)..R, F (u : ℂ)) -
      (∫ u in (-R)..R, F ((u : ℂ) + ((π / 2 : ℝ) : ℂ) * Complex.I))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun R ↦ norm_nonneg _)
      (Filter.Eventually.of_forall hrect) ?_
    rw [show (0 : ℝ) = π * 0 by ring]
    refine tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp ?_)
    refine tendsto_atBot_mono (fun R ↦ ?_)
      (Filter.Tendsto.const_mul_atTop_of_neg (by linarith [mul_pos hM hδ] : -(M * δ / 2) < 0)
        tendsto_id)
    have hcosh_ge : R / 2 ≤ Real.cosh R := by
      rw [Real.cosh_eq]; linarith [Real.add_one_le_exp R, Real.exp_pos (-R)]
    dsimp only [id_eq]
    nlinarith [mul_pos hM hδ]
  have heq_sub : (∫ u : ℝ, F (u : ℂ)) -
      (∫ u : ℝ, F ((u : ℂ) + ((π / 2 : ℝ) : ℂ) * Complex.I)) = 0 :=
    tendsto_nhds_unique
      ((MeasureTheory.intervalIntegral_tendsto_integral hint_bot tendsto_neg_atTop_atBot
        tendsto_id).sub
        (MeasureTheory.intervalIntegral_tendsto_integral hint_top tendsto_neg_atTop_atBot
          tendsto_id))
      hlim_diff_zero
  rw [sub_eq_zero.mp heq_sub]
  exact integral_congr_ae (Filter.Eventually.of_forall hshift_eval)

/-! ### 3. Transverse Mass Parametrization and Spacelike Vanishing -/

private def transverseMass (m : ℝ) (q : Fin 2 → ℝ) : ℝ :=
  Real.sqrt ((q 0) ^ 2 + (q 1) ^ 2 + m ^ 2)

private theorem transverseMass_pos {m : ℝ} (hm : 0 < m) (q : Fin 2 → ℝ) :
    0 < transverseMass m q :=
  Real.sqrt_pos.mpr (by positivity)

private theorem le_transverseMass {m : ℝ} (hm : 0 ≤ m) (q : Fin 2 → ℝ) :
    m ≤ transverseMass m q := by
  rw [transverseMass]
  nth_rw 1 [← Real.sqrt_sq hm]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (q 0), sq_nonneg (q 1)])

private theorem norm_le_transverseMass (m : ℝ) (q : Fin 2 → ℝ) :
    ‖q‖ ≤ transverseMass m q := by
  dsimp only [transverseMass]
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  fin_cases i <;> dsimp
  · linarith [sq_nonneg (q 1), sq_nonneg m]
  · linarith [sq_nonneg (q 0), sq_nonneg m]

private def e3SplitMeasEquiv : EuclideanSpace ℝ (Fin 3) ≃ᵐ ℝ × (Fin 2 → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2)

private theorem measurePreserving_e3Split :
    MeasurePreserving e3SplitMeasEquiv volume (volume.prod volume) :=
  (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).comp
    (PiLp.volume_preserving_ofLp (Fin 3))

private theorem e3SplitMeasEquiv_symm_apply (p₃ : ℝ) (q : Fin 2 → ℝ) :
    e3SplitMeasEquiv.symm (p₃, q) = WithLp.toLp 2 ![q 0, q 1, p₃] := by
  simp only [e3SplitMeasEquiv, MeasurableEquiv.trans_symm, MeasurableEquiv.trans_apply]
  ext i; fin_cases i <;> rfl

private theorem massShellEnergy_insert_sinh {m : ℝ} (hm : 0 < m) (q : Fin 2 → ℝ) (u : ℝ) :
    massShellEnergy m ![q 0, q 1, transverseMass m q * Real.sinh u] =
      transverseMass m q * Real.cosh u := by
  let M : ℝ := transverseMass m q
  have hM : 0 < M := transverseMass_pos hm q
  have hM2 : M ^ 2 = (q 0) ^ 2 + (q 1) ^ 2 + m ^ 2 := Real.sq_sqrt (by positivity)
  rw [massShellEnergy_def]
  have harg : (![q 0, q 1, M * Real.sinh u] : Fin 3 → ℝ) ⬝ᵥ ![q 0, q 1, M * Real.sinh u] + m ^ 2 =
      (M * Real.cosh u) ^ 2 := by
    have hv0 : (![q 0, q 1, M * Real.sinh u] : Fin 3 → ℝ) 0 = q 0 := rfl
    have hv1 : (![q 0, q 1, M * Real.sinh u] : Fin 3 → ℝ) 1 = q 1 := rfl
    have hv2 : (![q 0, q 1, M * Real.sinh u] : Fin 3 → ℝ) 2 = M * Real.sinh u := rfl
    rw [dotProduct, Fin.sum_univ_three, hv0, hv1, hv2]
    have hch : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
    nlinarith [hM2, hch]
  rw [harg, Real.sqrt_sq (mul_nonneg hM.le (Real.cosh_pos u).le)]

private theorem inner_e3_integral_eq {m ε t r : ℝ} (hm : 0 < m) (hε : 0 < ε)
    (htr : |t| < r) (q : Fin 2 → ℝ) :
    (∫ p₃ : ℝ, pauliJordanRegIntegrand m ε ![t, 0, 0, r] (WithLp.toLp 2 ![q 0, q 1, p₃])) =
      (2 : ℂ)⁻¹ * ∫ u : ℝ,
        Complex.exp (-Complex.I * (ε : ℂ) * (transverseMass m q : ℂ) * Complex.sinh (u : ℂ) -
          (transverseMass m q : ℂ) *
            ((r : ℂ) * Complex.cosh (u : ℂ) - (t : ℂ) * Complex.sinh (u : ℂ))) := by
  let M : ℝ := transverseMass m q
  have hM : 0 < M := transverseMass_pos hm q
  let φ : ℝ → ℝ := fun u ↦ M * Real.sinh u
  have hφ_img : φ '' Set.univ = Set.univ := by
    rw [Set.image_univ, Set.range_eq_univ]
    intro p₃; refine ⟨Real.arsinh (p₃ / M), ?_⟩
    dsimp only [φ]; rw [Real.sinh_arsinh, mul_div_cancel₀ _ hM.ne']
  have hφ_inj : Function.Injective φ :=
    fun u₁ u₂ h ↦ Real.sinh_strictMono.injective (mul_left_cancel₀ hM.ne' h)
  have hφ_deriv : ∀ u ∈ Set.univ, HasDerivWithinAt φ (M * Real.cosh u) Set.univ u :=
    fun u _ ↦ ((Real.hasDerivAt_sinh u).const_mul M).hasDerivWithinAt
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    hφ_deriv hφ_inj.injOn
    (fun p₃ : ℝ ↦ pauliJordanRegIntegrand m ε ![t, 0, 0, r] (WithLp.toLp 2 ![q 0, q 1, p₃]))
  rw [hφ_img, setIntegral_univ, setIntegral_univ] at hcov
  rw [hcov]
  have h_eq : (fun u : ℝ ↦ |M * Real.cosh u| •
      pauliJordanRegIntegrand m ε ![t, 0, 0, r] (WithLp.toLp 2 ![q 0, q 1, φ u])) =
      fun u : ℝ ↦ (2 : ℂ)⁻¹ * Complex.exp (-(ε : ℂ) * (M : ℂ) * Complex.cosh (u : ℂ) +
        Complex.I * (M : ℂ) * ((r : ℂ) * Complex.sinh (u : ℂ) -
          (t : ℂ) * Complex.cosh (u : ℂ))) := by
    funext u
    have hMC_pos : 0 < M * Real.cosh u := mul_pos hM (Real.cosh_pos u)
    have hE : massShellEnergy m ![q 0, q 1, φ u] = M * Real.cosh u :=
      massShellEnergy_insert_sinh hm q u
    have hdot : minkowskiDot (massShellVec m ![q 0, q 1, φ u]) ![t, 0, 0, r] =
        M * (r * Real.sinh u - t * Real.cosh u) := by
      rw [minkowskiDot_eq]
      have h0 : massShellVec m ![q 0, q 1, φ u] 0 = M * Real.cosh u := by
        rw [massShellVec_zero_coord, hE]
      have h1 : massShellVec m ![q 0, q 1, φ u] 1 = q 0 :=
        (spatialPart_apply_zero _).symm.trans (congrFun (spatialPart_massShellVec m _) 0)
      have h2 : massShellVec m ![q 0, q 1, φ u] 2 = q 1 :=
        (spatialPart_apply_one _).symm.trans (congrFun (spatialPart_massShellVec m _) 1)
      have h3 : massShellVec m ![q 0, q 1, φ u] 3 = φ u :=
        (spatialPart_apply_two _).symm.trans (congrFun (spatialPart_massShellVec m _) 2)
      have hr0 : (![t, 0, 0, r] : Fin 4 → ℝ) 0 = t := rfl
      have hr1 : (![t, 0, 0, r] : Fin 4 → ℝ) 1 = 0 := rfl
      have hr2 : (![t, 0, 0, r] : Fin 4 → ℝ) 2 = 0 := rfl
      have hr3 : (![t, 0, 0, r] : Fin 4 → ℝ) 3 = r := rfl
      rw [h0, h1, h2, h3, hr0, hr1, hr2, hr3]
      dsimp only [φ]; ring
    rw [abs_of_pos hMC_pos, Complex.real_smul, pauliJordanRegIntegrand, WithLp.ofLp_toLp, hE,
      hdot]
    have hfac : ((M * Real.cosh u : ℝ) : ℂ) *
        (((2 * (M * Real.cosh u) : ℝ)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
      have hr : (M * Real.cosh u) * (2 * (M * Real.cosh u))⁻¹ = (2 : ℝ)⁻¹ := by
        field_simp [hMC_pos.ne']
      simpa [Complex.ofReal_mul, Complex.ofReal_inv] using congrArg ((↑) : ℝ → ℂ) hr
    rw [← mul_assoc, hfac]
    congr 2
    rw [← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    push_cast; ring
  rw [h_eq, integral_const_mul, integral_contour_shift_hyp hM hε htr]

private def shiftedContourIntegrand (m ε t r : ℝ) (q : Fin 2 → ℝ) (u : ℝ) : ℂ :=
  (2 : ℂ)⁻¹ * Complex.exp (-(transverseMass m q : ℂ) *
      ((r : ℂ) * Complex.cosh (u : ℂ) - (t : ℂ) * Complex.sinh (u : ℂ))) *
    (Complex.exp (-Complex.I * (ε : ℂ) * (transverseMass m q : ℂ) * Complex.sinh (u : ℂ)) -
      Complex.exp (Complex.I * (ε : ℂ) * (transverseMass m q : ℂ) * Complex.sinh (u : ℂ)))

private theorem pauliJordanRegKernel_sub_neg_e3_eq {m ε t r : ℝ} (hm : 0 < m) (hε : 0 < ε)
    (htr : |t| < r) :
    pauliJordanRegKernel m ε ![t, 0, 0, r] - pauliJordanRegKernel m ε ![-t, 0, 0, -r] =
      ∫ q : Fin 2 → ℝ, ∫ u : ℝ, shiftedContourIntegrand m ε t r q u := by
  have split_eq (z : Fin 4 → ℝ) :
      pauliJordanRegKernel m ε z =
        ∫ q : Fin 2 → ℝ, ∫ p₃ : ℝ,
          pauliJordanRegIntegrand m ε z (WithLp.toLp 2 ![q 0, q 1, p₃]) := by
    rw [pauliJordanRegKernel, ← measurePreserving_e3Split.symm.integral_comp']
    have hint_prod : Integrable (fun a : ℝ × (Fin 2 → ℝ) ↦
        pauliJordanRegIntegrand m ε z (e3SplitMeasEquiv.symm a)) (volume.prod volume) :=
      (measurePreserving_e3Split.symm.integrable_comp_emb
        e3SplitMeasEquiv.symm.measurableEmbedding).mpr
        (integrable_pauliJordanRegKernel_integrand hm hε z)
    rw [integral_prod_symm _ hint_prod]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦
      integral_congr_ae (Filter.Eventually.of_forall fun p₃ ↦ ?_))
    dsimp only; rw [e3SplitMeasEquiv_symm_apply]
  have hint_q (z : Fin 4 → ℝ) : Integrable (fun q : Fin 2 → ℝ ↦ ∫ p₃ : ℝ,
      pauliJordanRegIntegrand m ε z (WithLp.toLp 2 ![q 0, q 1, p₃])) := by
    have hint_prod : Integrable (fun a : ℝ × (Fin 2 → ℝ) ↦
        pauliJordanRegIntegrand m ε z (e3SplitMeasEquiv.symm a)) (volume.prod volume) :=
      (measurePreserving_e3Split.symm.integrable_comp_emb
        e3SplitMeasEquiv.symm.measurableEmbedding).mpr
        (integrable_pauliJordanRegKernel_integrand hm hε z)
    refine hint_prod.swap.integral_prod_left.congr (Filter.Eventually.of_forall fun q ↦
      integral_congr_ae (Filter.Eventually.of_forall fun p₃ ↦ ?_))
    dsimp only [Function.comp_apply, Prod.swap]; rw [e3SplitMeasEquiv_symm_apply]
  have h1_int := (hint_q ![t, 0, 0, r]).congr (Filter.Eventually.of_forall fun q ↦
    inner_e3_integral_eq hm hε htr q)
  have h2_inner (q : Fin 2 → ℝ) :
      (∫ p₃ : ℝ, pauliJordanRegIntegrand m ε ![-t, 0, 0, -r]
          (WithLp.toLp 2 ![q 0, q 1, p₃])) =
        (2 : ℂ)⁻¹ * ∫ u : ℝ,
          Complex.exp (Complex.I * (ε : ℂ) * (transverseMass m q : ℂ) * Complex.sinh (u : ℂ) -
            (transverseMass m q : ℂ) *
              ((r : ℂ) * Complex.cosh (u : ℂ) - (t : ℂ) * Complex.sinh (u : ℂ))) := by
    have href : (∫ p₃ : ℝ, pauliJordanRegIntegrand m ε ![-t, 0, 0, -r]
          (WithLp.toLp 2 ![q 0, q 1, p₃])) =
        ∫ p₃ : ℝ, pauliJordanRegIntegrand m ε ![-t, 0, 0, r]
          (WithLp.toLp 2 ![q 0, q 1, p₃]) := by
      rw [← integral_neg_eq_self]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p₃ ↦ ?_)
      have hE : massShellEnergy m ![q 0, q 1, -p₃] = massShellEnergy m ![q 0, q 1, p₃] := by
        rw [massShellEnergy_def, massShellEnergy_def, dotProduct, Fin.sum_univ_three,
          dotProduct, Fin.sum_univ_three]
        have ha0 : (![q 0, q 1, -p₃] : Fin 3 → ℝ) 0 = q 0 := rfl
        have ha1 : (![q 0, q 1, -p₃] : Fin 3 → ℝ) 1 = q 1 := rfl
        have ha2 : (![q 0, q 1, -p₃] : Fin 3 → ℝ) 2 = -p₃ := rfl
        have hb0 : (![q 0, q 1, p₃] : Fin 3 → ℝ) 0 = q 0 := rfl
        have hb1 : (![q 0, q 1, p₃] : Fin 3 → ℝ) 1 = q 1 := rfl
        have hb2 : (![q 0, q 1, p₃] : Fin 3 → ℝ) 2 = p₃ := rfl
        rw [ha0, ha1, ha2, hb0, hb1, hb2]; ring_nf
      have hdot_ref : minkowskiDot (massShellVec m ![q 0, q 1, -p₃]) ![-t, 0, 0, -r] =
          minkowskiDot (massShellVec m ![q 0, q 1, p₃]) ![-t, 0, 0, r] := by
        rw [minkowskiDot_eq, minkowskiDot_eq, massShellVec_zero_coord, massShellVec_zero_coord, hE]
        have ha3 : massShellVec m ![q 0, q 1, -p₃] 3 = -p₃ :=
          (spatialPart_apply_two _).symm.trans (congrFun (spatialPart_massShellVec m _) 2)
        have hb3 : massShellVec m ![q 0, q 1, p₃] 3 = p₃ :=
          (spatialPart_apply_two _).symm.trans (congrFun (spatialPart_massShellVec m _) 2)
        have hn0 : (![-t, 0, 0, -r] : Fin 4 → ℝ) 0 = -t := rfl
        have hn1 : (![-t, 0, 0, -r] : Fin 4 → ℝ) 1 = 0 := rfl
        have hn2 : (![-t, 0, 0, -r] : Fin 4 → ℝ) 2 = 0 := rfl
        have hn3 : (![-t, 0, 0, -r] : Fin 4 → ℝ) 3 = -r := rfl
        have hp0 : (![-t, 0, 0, r] : Fin 4 → ℝ) 0 = -t := rfl
        have hp1 : (![-t, 0, 0, r] : Fin 4 → ℝ) 1 = 0 := rfl
        have hp2 : (![-t, 0, 0, r] : Fin 4 → ℝ) 2 = 0 := rfl
        have hp3 : (![-t, 0, 0, r] : Fin 4 → ℝ) 3 = r := rfl
        rw [ha3, hb3, hn0, hn1, hn2, hn3, hp0, hp1, hp2, hp3]; ring
      simp only [pauliJordanRegIntegrand, hE, hdot_ref]
    rw [href, inner_e3_integral_eq hm hε (by simpa [abs_neg] using htr) q]
    congr 1; rw [← integral_neg_eq_self]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    simp only [Complex.ofReal_neg, Complex.cosh_neg, Complex.sinh_neg]; congr 1; ring
  have h2_int := (hint_q ![-t, 0, 0, -r]).congr (Filter.Eventually.of_forall h2_inner)
  rw [split_eq ![t, 0, 0, r], split_eq ![-t, 0, 0, -r]]
  simp_rw [inner_e3_integral_eq hm hε htr, h2_inner]
  rw [← integral_sub h1_int h2_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
  have hu_int (σ : ℝ) : Integrable (fun u : ℝ ↦
      Complex.exp (σ * Complex.I * (ε : ℂ) * (transverseMass m q : ℂ) * Complex.sinh (u : ℂ) -
        (transverseMass m q : ℂ) *
          ((r : ℂ) * Complex.cosh (u : ℂ) - (t : ℂ) * Complex.sinh (u : ℂ)))) := by
    refine (integrable_exp_neg_mul_cosh
      (mul_pos (transverseMass_pos hm q) (sub_pos.mpr htr))).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun u ↦ ?_)
    rw [Complex.norm_exp, Real.exp_le_exp]
    have hre : (σ * Complex.I * (ε : ℂ) * (transverseMass m q : ℂ) * Complex.sinh (u : ℂ) -
        (transverseMass m q : ℂ) *
          ((r : ℂ) * Complex.cosh (u : ℂ) - (t : ℂ) * Complex.sinh (u : ℂ))).re =
        -transverseMass m q * (r * Real.cosh u - t * Real.sinh u) := by
      rw [← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
      simp only [Complex.sub_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hre]
    have hM := (transverseMass_pos hm q).le
    nlinarith [sub_abs_mul_cosh_le t r u]
  have hu1 := hu_int (-1)
  have hu2 := hu_int 1
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul] at hu1
  simp only [Complex.ofReal_one, one_mul] at hu2
  dsimp only
  rw [← mul_sub, ← integral_sub hu1 hu2, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only [shiftedContourIntegrand]
  have hsplit (A B : ℂ) : Complex.exp (A - B) = Complex.exp (-B) * Complex.exp A := by
    rw [sub_eq_add_neg, add_comm, Complex.exp_add]
  rw [hsplit, hsplit, ← neg_mul, ← mul_sub]
  ring

private theorem integrable_exp_neg_transverseMass_cosh {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) :
    Integrable (fun a : (Fin 2 → ℝ) × ℝ ↦
      Real.exp (-δ * transverseMass m a.1 * Real.cosh a.2)) (volume.prod volume) := by
  have hint_q : Integrable (fun q : Fin 2 → ℝ ↦ Real.exp (-(δ / 2) * ‖q‖)) :=
    integrable_exp_neg_mul_norm (V := Fin 2 → ℝ) (c := δ / 2) (by positivity)
  have hint_u : Integrable (fun u : ℝ ↦ Real.exp (-(δ * m / 2) * Real.cosh u)) :=
    integrable_exp_neg_mul_cosh (by positivity)
  refine (hint_q.mul_prod hint_u).mono' ?_ (Filter.Eventually.of_forall fun ⟨q, u⟩ ↦ ?_)
  · have hM : Continuous (fun a : (Fin 2 → ℝ) × ℝ ↦ transverseMass m a.1) := by
      change Continuous (fun a : (Fin 2 → ℝ) × ℝ ↦
        Real.sqrt ((a.1 0) ^ 2 + (a.1 1) ^ 2 + m ^ 2))
      fun_prop
    exact (Real.continuous_exp.comp
      ((continuous_const.mul hM).mul
        (Real.continuous_cosh.comp continuous_snd))).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, Real.exp_le_exp]
    have h1 : ‖q‖ ≤ transverseMass m q * Real.cosh u := by
      calc ‖q‖ ≤ transverseMass m q := norm_le_transverseMass m q
        _ = transverseMass m q * 1 := (mul_one _).symm
        _ ≤ transverseMass m q * Real.cosh u :=
            mul_le_mul_of_nonneg_left (Real.one_le_cosh u) (transverseMass_pos hm q).le
    have h2 : m * Real.cosh u ≤ transverseMass m q * Real.cosh u :=
      mul_le_mul_of_nonneg_right (le_transverseMass hm.le q) (Real.cosh_pos u).le
    nlinarith

private theorem norm_shiftedContourIntegrand_le {m δ₀ : ℝ} (hm : 0 < m) (ε : ℝ) {t r : ℝ}
    (hδ : δ₀ ≤ r - |t|) (q : Fin 2 → ℝ) (u : ℝ) :
    ‖shiftedContourIntegrand m ε t r q u‖ ≤
      Real.exp (-δ₀ * transverseMass m q * Real.cosh u) := by
  have hre : (-(transverseMass m q : ℂ) *
      ((r : ℂ) * Complex.cosh (u : ℂ) - (t : ℂ) * Complex.sinh (u : ℂ))).re =
      -transverseMass m q * (r * Real.cosh u - t * Real.sinh u) := by
    rw [← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re,
      Complex.sub_im, Complex.mul_im, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hnorm1 : ‖Complex.exp (-Complex.I * (ε : ℂ) * (transverseMass m q : ℂ) *
      Complex.sinh (u : ℂ))‖ = 1 := by
    rw [← Complex.ofReal_sinh, show -Complex.I * (ε : ℂ) * (transverseMass m q : ℂ) *
        (Real.sinh u : ℂ) = ((-ε * transverseMass m q * Real.sinh u : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hnorm2 : ‖Complex.exp (Complex.I * (ε : ℂ) * (transverseMass m q : ℂ) *
      Complex.sinh (u : ℂ))‖ = 1 := by
    rw [← Complex.ofReal_sinh, show Complex.I * (ε : ℂ) * (transverseMass m q : ℂ) *
        (Real.sinh u : ℂ) = ((ε * transverseMass m q * Real.sinh u : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hdiff_le : ‖Complex.exp (-Complex.I * (ε : ℂ) * (transverseMass m q : ℂ) *
          Complex.sinh (u : ℂ)) -
        Complex.exp (Complex.I * (ε : ℂ) * (transverseMass m q : ℂ) *
          Complex.sinh (u : ℂ))‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [hnorm1, hnorm2]; norm_num)
  have hM := (transverseMass_pos hm q).le
  have hre_le : -transverseMass m q * (r * Real.cosh u - t * Real.sinh u) ≤
      -δ₀ * transverseMass m q * Real.cosh u := by
    have h1 := sub_abs_mul_cosh_le t r u
    have h2 := mul_le_mul_of_nonneg_right hδ (Real.cosh_pos u).le
    nlinarith
  rw [shiftedContourIntegrand, norm_mul, norm_mul, norm_inv, Complex.norm_ofNat,
    Complex.norm_exp, hre]
  calc (2 : ℝ)⁻¹ * Real.exp (-transverseMass m q * (r * Real.cosh u - t * Real.sinh u)) *
          ‖_‖
      ≤ (2 : ℝ)⁻¹ * Real.exp (-δ₀ * transverseMass m q * Real.cosh u) * 2 := by gcongr
    _ = Real.exp (-δ₀ * transverseMass m q * Real.cosh u) := by ring

private theorem continuous_shiftedContourIntegrand_prod (m ε t r : ℝ) :
    Continuous (fun a : (Fin 2 → ℝ) × ℝ ↦ shiftedContourIntegrand m ε t r a.1 a.2) := by
  have hM : Continuous (fun a : (Fin 2 → ℝ) × ℝ ↦ (transverseMass m a.1 : ℂ)) :=
    Complex.continuous_ofReal.comp
      (by change Continuous (fun a : (Fin 2 → ℝ) × ℝ ↦
            Real.sqrt ((a.1 0) ^ 2 + (a.1 1) ^ 2 + m ^ 2)); fun_prop)
  have hcu : Continuous (fun a : (Fin 2 → ℝ) × ℝ ↦ Complex.cosh (a.2 : ℂ)) :=
    Complex.continuous_cosh.comp (Complex.continuous_ofReal.comp continuous_snd)
  have hsu : Continuous (fun a : (Fin 2 → ℝ) × ℝ ↦ Complex.sinh (a.2 : ℂ)) :=
    Complex.continuous_sinh.comp (Complex.continuous_ofReal.comp continuous_snd)
  change Continuous (fun a : (Fin 2 → ℝ) × ℝ ↦ shiftedContourIntegrand m ε t r a.1 a.2)
  unfold shiftedContourIntegrand
  fun_prop

private theorem spacelike_e3_bound_and_tendsto {m δ₀ : ℝ} (hm : 0 < m) (hδ₀ : 0 < δ₀)
    {z : Fin 4 → ℝ} (hz : IsSpacelike z)
    (hδz : δ₀ ≤ Real.sqrt (spatialPart z ⬝ᵥ spatialPart z) - |z 0|) :
    (∀ ε : ℝ, 0 < ε →
      ‖pauliJordanRegKernel m ε z - pauliJordanRegKernel m ε (-z)‖ ≤
        ∫ q : Fin 2 → ℝ, ∫ u : ℝ, Real.exp (-δ₀ * transverseMass m q * Real.cosh u)) ∧
      Tendsto (fun n : ℕ ↦
          pauliJordanRegKernel m (n + 1 : ℝ)⁻¹ z - pauliJordanRegKernel m (n + 1 : ℝ)⁻¹ (-z))
        atTop (𝓝 0) := by
  obtain ⟨U, hU1, hU2, hU3⟩ := exists_su2_lorentzMatrix_spacelike_e3 hz
  let Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ := Matrix.specialUnitaryGroup.toSL U
  let t : ℝ := z 0
  let r : ℝ := Real.sqrt (spatialPart z ⬝ᵥ spatialPart z)
  have htr : |t| < r := by linarith
  have heq_pos : lorentzMatrix Λ *ᵥ z = ![t, 0, 0, r] := by
    have hvec := lorentzMatrix_toSL_mulVec U z
    have hv0 : (lorentzMatrix Λ *ᵥ z) 0 = z 0 := by rw [hvec]; rfl
    have hv1 : (lorentzMatrix Λ *ᵥ z) 1 =
        ((TauCeti.SU2.toSO3 U : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ spatialPart z) 0 := by
      rw [hvec]; rfl
    have hv2 : (lorentzMatrix Λ *ᵥ z) 2 =
        ((TauCeti.SU2.toSO3 U : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ spatialPart z) 1 := by
      rw [hvec]; rfl
    have hv3 : (lorentzMatrix Λ *ᵥ z) 3 =
        ((TauCeti.SU2.toSO3 U : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ spatialPart z) 2 := by
      rw [hvec]; rfl
    have hnorm : ((TauCeti.SU2.toSO3 U : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ spatialPart z) ⬝ᵥ
        ((TauCeti.SU2.toSO3 U : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ spatialPart z) =
        spatialPart z ⬝ᵥ spatialPart z := by
      have hm_sq := minkowskiSq_lorentzMatrix_mulVec Λ z
      rw [minkowskiSq_eq, minkowskiSq_eq, hv0, hv1, hv2, hv3] at hm_sq
      rw [dotProduct, Fin.sum_univ_three, dotProduct, Fin.sum_univ_three,
        spatialPart_apply_zero, spatialPart_apply_one, spatialPart_apply_two]
      linarith
    have h0 : (lorentzMatrix Λ *ᵥ z) 0 = t := hv0
    have h3 : (lorentzMatrix Λ *ᵥ z) 3 = r := by
      have hr_nn : 0 ≤ (lorentzMatrix Λ *ᵥ z) 3 := (abs_nonneg _).trans hU3.le
      have h3sq : ((lorentzMatrix Λ *ᵥ z) 3) ^ 2 = r ^ 2 := by
        have hw1 : ((TauCeti.SU2.toSO3 U : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ spatialPart z) 0 = 0 :=
          hv1.symm.trans hU1
        have hw2 : ((TauCeti.SU2.toSO3 U : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ spatialPart z) 1 = 0 :=
          hv2.symm.trans hU2
        have hw3 : ((TauCeti.SU2.toSO3 U : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ spatialPart z) 2 =
            (lorentzMatrix Λ *ᵥ z) 3 := hv3.symm
        rw [dotProduct, Fin.sum_univ_three, hw1, hw2, hw3, zero_mul, zero_add, zero_add] at hnorm
        rw [← sq] at hnorm
        dsimp only [r]
        rw [Real.sq_sqrt (by rw [dotProduct, Fin.sum_univ_three]; simp only [← sq]; positivity)]
        exact hnorm
      rw [← Real.sqrt_sq hr_nn, h3sq, Real.sqrt_sq (Real.sqrt_nonneg _)]
    ext μ; fin_cases μ
    · exact h0
    · exact hU1
    · exact hU2
    · exact h3
  have heq_neg : lorentzMatrix Λ *ᵥ (-z) = ![-t, 0, 0, -r] := by
    rw [Matrix.mulVec_neg, heq_pos]; ext μ; fin_cases μ <;> simp
  have hker_eq (ε : ℝ) (hε : 0 < ε) :
      pauliJordanRegKernel m ε z - pauliJordanRegKernel m ε (-z) =
        ∫ q : Fin 2 → ℝ, ∫ u : ℝ, shiftedContourIntegrand m ε t r q u := by
    rw [← pauliJordanRegKernel_su2_invariant hm U z,
      ← pauliJordanRegKernel_su2_invariant hm U (-z),
      heq_pos, heq_neg, pauliJordanRegKernel_sub_neg_e3_eq hm hε htr]
  have hint_dom := integrable_exp_neg_transverseMass_cosh hm hδ₀
  have hinner_le (ε : ℝ) (q : Fin 2 → ℝ) :
      ‖∫ u : ℝ, shiftedContourIntegrand m ε t r q u‖ ≤
        ∫ u : ℝ, Real.exp (-δ₀ * transverseMass m q * Real.cosh u) := by
    have hu_dom : Integrable (fun u : ℝ ↦ Real.exp (-δ₀ * transverseMass m q * Real.cosh u)) := by
      simpa only [neg_mul] using
        integrable_exp_neg_mul_cosh (mul_pos hδ₀ (transverseMass_pos hm q))
    have hcont : Continuous (fun u : ℝ ↦ shiftedContourIntegrand m ε t r q u) :=
      (continuous_shiftedContourIntegrand_prod m ε t r).comp (continuous_const.prodMk continuous_id)
    refine (norm_integral_le_integral_norm _).trans (integral_mono ?_ hu_dom
      (norm_shiftedContourIntegrand_le hm ε hδz q))
    exact (hu_dom.mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall (norm_shiftedContourIntegrand_le hm ε hδz q))).norm
  have houter_meas (ε : ℝ) : AEStronglyMeasurable
      (fun q : Fin 2 → ℝ ↦ ∫ u : ℝ, shiftedContourIntegrand m ε t r q u) volume :=
    AEStronglyMeasurable.integral_prod_right'
      (continuous_shiftedContourIntegrand_prod m ε t r).aestronglyMeasurable
  constructor
  · intro ε hε
    rw [hker_eq ε hε]
    calc ‖∫ q : Fin 2 → ℝ, ∫ u : ℝ, shiftedContourIntegrand m ε t r q u‖
        ≤ ∫ q : Fin 2 → ℝ, ‖∫ u : ℝ, shiftedContourIntegrand m ε t r q u‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ q : Fin 2 → ℝ, ∫ u : ℝ, Real.exp (-δ₀ * transverseMass m q * Real.cosh u) :=
          integral_mono (hint_dom.integral_prod_left.mono' (houter_meas ε)
            (Filter.Eventually.of_forall (hinner_le ε))).norm
            hint_dom.integral_prod_left (hinner_le ε)
  · have heq_fn : (fun n : ℕ ↦
        pauliJordanRegKernel m (n + 1 : ℝ)⁻¹ z - pauliJordanRegKernel m (n + 1 : ℝ)⁻¹ (-z)) =
        fun n : ℕ ↦ ∫ q : Fin 2 → ℝ, ∫ u : ℝ,
          shiftedContourIntegrand m (n + 1 : ℝ)⁻¹ t r q u := by
      funext n; exact hker_eq (n + 1 : ℝ)⁻¹ (by positivity)
    rw [heq_fn, show (0 : ℂ) = ∫ q : Fin 2 → ℝ, (0 : ℂ) by simp]
    refine tendsto_integral_of_dominated_convergence
      (fun q : Fin 2 → ℝ ↦ ∫ u : ℝ, Real.exp (-δ₀ * transverseMass m q * Real.cosh u))
      (fun n ↦ houter_meas (n + 1 : ℝ)⁻¹) hint_dom.integral_prod_left
      (fun n ↦ Filter.Eventually.of_forall (hinner_le (n + 1 : ℝ)⁻¹))
      (Filter.Eventually.of_forall fun q ↦ ?_)
    have hcont (n : ℕ) : Continuous (fun u : ℝ ↦
        shiftedContourIntegrand m (n + 1 : ℝ)⁻¹ t r q u) :=
      (continuous_shiftedContourIntegrand_prod m (n + 1 : ℝ)⁻¹ t r).comp
        (continuous_const.prodMk continuous_id)
    rw [show (0 : ℂ) = ∫ u : ℝ, (0 : ℂ) by simp]
    refine tendsto_integral_of_dominated_convergence
      (fun u : ℝ ↦ Real.exp (-δ₀ * transverseMass m q * Real.cosh u))
      (fun n ↦ (hcont n).aestronglyMeasurable)
      (by
        simpa only [neg_mul] using
          integrable_exp_neg_mul_cosh (mul_pos hδ₀ (transverseMass_pos hm q)))
      (fun n ↦ Filter.Eventually.of_forall (norm_shiftedContourIntegrand_le hm _ hδz q))
      (Filter.Eventually.of_forall fun u ↦ ?_)
    have hinv : Tendsto (fun n : ℕ ↦ (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_inv_atTop_zero).comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    have hlim1 : Tendsto (fun n : ℕ ↦ Complex.exp (-Complex.I * (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) *
        (transverseMass m q : ℂ) * Complex.sinh (u : ℂ))) atTop (𝓝 1) := by
      have harg : Tendsto (fun n : ℕ ↦ -Complex.I * (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) *
          (transverseMass m q : ℂ) * Complex.sinh (u : ℂ)) atTop (𝓝 0) := by
        simpa using
          (((((tendsto_const_nhds (x := Complex.I)).mul hinv).mul
            tendsto_const_nhds).mul tendsto_const_nhds).neg)
      simpa [Function.comp_def] using Complex.continuous_exp.continuousAt.tendsto.comp harg
    have hlim2 : Tendsto (fun n : ℕ ↦ Complex.exp (Complex.I * (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) *
        (transverseMass m q : ℂ) * Complex.sinh (u : ℂ))) atTop (𝓝 1) := by
      have harg : Tendsto (fun n : ℕ ↦ Complex.I * (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) *
          (transverseMass m q : ℂ) * Complex.sinh (u : ℂ)) atTop (𝓝 0) := by
        simpa using
          (((tendsto_const_nhds.mul hinv).mul tendsto_const_nhds).mul tendsto_const_nhds)
      simpa [Function.comp_def] using Complex.continuous_exp.continuousAt.tendsto.comp harg
    dsimp only [shiftedContourIntegrand]
    simpa using (tendsto_const_nhds.mul (hlim1.sub hlim2))

private theorem pauliJordan_eq_zero_of_spacelike_compact {m : ℝ} (hm : 0 < m)
    (f g : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ))
    (hf : HasCompactSupport (f : EuclideanSpace ℝ (Fin 4) → ℂ))
    (hg : HasCompactSupport (g : EuclideanSpace ℝ (Fin 4) → ℂ))
    (hsep : ∀ x ∈ tsupport (f : EuclideanSpace ℝ (Fin 4) → ℂ),
      ∀ y ∈ tsupport (g : EuclideanSpace ℝ (Fin 4) → ℂ), IsSpacelike (x - y)) :
    pauliJordan m f g = 0 := by
  let K₁ := tsupport (f : EuclideanSpace ℝ (Fin 4) → ℂ)
  let K₂ := tsupport (g : EuclideanSpace ℝ (Fin 4) → ℂ)
  by_cases hne : (K₁ ×ˢ K₂).Nonempty
  · let φ : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ := fun xy ↦
      Real.sqrt (spatialPart (xy.1 - xy.2) ⬝ᵥ spatialPart (xy.1 - xy.2)) -
        |((xy.1 - xy.2 : EuclideanSpace ℝ (Fin 4)) : Fin 4 → ℝ) 0|
    have hφ_cont : Continuous φ := by
      have hc1 (μ : Fin 4) : Continuous
          (fun xy : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ xy.1 μ) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) μ).comp continuous_fst
      have hc2 (μ : Fin 4) : Continuous
          (fun xy : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ xy.2 μ) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) μ).comp continuous_snd
      have hdot : Continuous
          (fun xy : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
            spatialPart (xy.1 - xy.2) ⬝ᵥ spatialPart (xy.1 - xy.2)) := by
        have heq : (fun xy : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
            spatialPart (xy.1 - xy.2) ⬝ᵥ spatialPart (xy.1 - xy.2)) =
            fun xy ↦ (xy.1 1 - xy.2 1) ^ 2 + (xy.1 2 - xy.2 2) ^ 2 +
              (xy.1 3 - xy.2 3) ^ 2 := by
          funext xy
          rw [dotProduct, Fin.sum_univ_three, spatialPart_apply_zero, spatialPart_apply_one,
            spatialPart_apply_two]
          simp only [Pi.sub_apply]; ring
        rw [heq]; fun_prop
      change Continuous (fun xy : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
        Real.sqrt (spatialPart (xy.1 - xy.2) ⬝ᵥ spatialPart (xy.1 - xy.2)) - |xy.1 0 - xy.2 0|)
      exact hdot.sqrt.sub (((hc1 0).sub (hc2 0)).abs)
    obtain ⟨xy₀, hxy₀_mem, hxy₀_min⟩ :=
      (hf.isCompact.prod hg.isCompact).exists_isMinOn hne hφ_cont.continuousOn
    let δ₀ : ℝ := φ xy₀
    have hδ₀_pos : 0 < δ₀ := by
      have hsp := hsep xy₀.1 hxy₀_mem.1 xy₀.2 hxy₀_mem.2
      rw [isSpacelike_iff, minkowskiSq_eq] at hsp
      have hdot : spatialPart (xy₀.1 - xy₀.2) ⬝ᵥ spatialPart (xy₀.1 - xy₀.2) =
          (xy₀.1 1 - xy₀.2 1) ^ 2 + (xy₀.1 2 - xy₀.2 2) ^ 2 +
            (xy₀.1 3 - xy₀.2 3) ^ 2 := by
        rw [dotProduct, Fin.sum_univ_three, spatialPart_apply_zero, spatialPart_apply_one,
          spatialPart_apply_two]
        simp only [Pi.sub_apply]; ring
      have hlt : |((xy₀.1 - xy₀.2 : EuclideanSpace ℝ (Fin 4)) : Fin 4 → ℝ) 0| <
          Real.sqrt (spatialPart (xy₀.1 - xy₀.2) ⬝ᵥ spatialPart (xy₀.1 - xy₀.2)) := by
        rw [hdot]
        refine Real.lt_sqrt_of_sq_lt ?_
        rw [PiLp.sub_apply, sq_abs]
        simp only [Pi.sub_apply] at hsp
        linarith
      exact sub_pos.mpr hlt
    let C_dom : ℝ :=
      ∫ q : Fin 2 → ℝ, ∫ u : ℝ, Real.exp (-δ₀ * transverseMass m q * Real.cosh u)
    have h_reg_lim (a b : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) :
        Tendsto (fun n : ℕ ↦ ∫ p : EuclideanSpace ℝ (Fin 3),
            Complex.exp (-(((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) * (massShellEnergy m p : ℂ)) *
              ((((2 * massShellEnergy m p : ℝ)⁻¹ : ℝ) : ℂ) *
                spacetimePosWavePairing m a p * spacetimeNegWavePairing m b p))
          atTop (𝓝 (pauliJordanPos m a b)) := by
      rw [pauliJordanPos_apply]
      refine tendsto_integral_of_dominated_convergence
        (fun p ↦ ‖(((2 * massShellEnergy m p : ℝ)⁻¹ : ℝ) : ℂ) *
          spacetimePosWavePairing m a p * spacetimeNegWavePairing m b p‖)
        (fun n ↦ ((Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_massShellEnergy_euc m)))).mul
          (((continuous_inv_two_massShellEnergy hm).mul
            (continuous_spacetimePosWavePairing m a)).mul
            (continuous_spacetimeNegWavePairing m b))).aestronglyMeasurable)
        (integrable_pauliJordanPos_integrand hm a b).norm
        (fun n ↦ Filter.Eventually.of_forall fun p ↦ ?_)
        (Filter.Eventually.of_forall fun p ↦ ?_)
      · rw [norm_mul, Complex.norm_exp]
        have hre : (-(((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) * (massShellEnergy m p : ℂ)).re =
            -(n + 1 : ℝ)⁻¹ * massShellEnergy m p := by
          rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
        rw [hre]
        have hle1 : Real.exp (-(n + 1 : ℝ)⁻¹ * massShellEnergy m p) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by
            have := (massShellEnergy_pos hm p).le
            nlinarith [show (0 : ℝ) ≤ (n + 1 : ℝ)⁻¹ by positivity])
        exact mul_le_of_le_one_left (norm_nonneg _) hle1
      · have hinv : Tendsto (fun n : ℕ ↦ (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) :=
          (Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_inv_atTop_zero).comp
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
        have hexp1 : Tendsto (fun n : ℕ ↦
            Complex.exp (-(((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) * (massShellEnergy m p : ℂ)))
            atTop (𝓝 1) := by
          simpa [Function.comp_def] using Complex.continuous_exp.continuousAt.tendsto.comp
            (hinv.neg.mul tendsto_const_nhds)
        simpa using hexp1.mul tendsto_const_nhds
    have h_diff_lim := (h_reg_lim f g).sub (h_reg_lim g f)
    have h_double_zero : Tendsto (fun n : ℕ ↦
        ∫ xy : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4),
          f xy.1 * g xy.2 *
            (pauliJordanRegKernel m (n + 1 : ℝ)⁻¹ (xy.1 - xy.2) -
              pauliJordanRegKernel m (n + 1 : ℝ)⁻¹ (xy.2 - xy.1)))
        atTop (𝓝 0) := by
      have hdom_int : Integrable (fun xy : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
          C_dom * (‖f xy.1‖ * ‖g xy.2‖)) := by
        rw [Measure.volume_eq_prod]
        exact (f.integrable.norm.mul_prod g.integrable.norm).const_mul C_dom
      rw [show (0 : ℂ) = ∫ xy : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4), (0 : ℂ) by
        simp]
      refine tendsto_integral_of_dominated_convergence
        (fun xy : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
          C_dom * (‖f xy.1‖ * ‖g xy.2‖))
        ?_ hdom_int ?_ ?_
      · intro n
        have hk1 := (continuous_pauliJordanRegKernel_sub hm (by positivity :
          (0 : ℝ) < (n + 1 : ℝ)⁻¹) 1).aestronglyMeasurable (μ := volume)
        have hk2 := (continuous_pauliJordanRegKernel_sub hm (by positivity :
          (0 : ℝ) < (n + 1 : ℝ)⁻¹) (-1)).aestronglyMeasurable (μ := volume)
        simp only [one_smul, neg_one_smul, neg_sub] at hk1 hk2
        exact (((f.continuous.comp continuous_fst).mul
          (g.continuous.comp continuous_snd)).aestronglyMeasurable).mul (hk1.sub hk2)
      · intro n
        refine Filter.Eventually.of_forall fun xy ↦ ?_
        by_cases hmem : xy ∈ K₁ ×ˢ K₂
        · have hsp := hsep xy.1 hmem.1 xy.2 hmem.2
          have hle := (spacelike_e3_bound_and_tendsto hm hδ₀_pos hsp (hxy₀_min hmem)).1
            (n + 1 : ℝ)⁻¹ (by positivity)
          have hneg : -(xy.1 - xy.2 : Fin 4 → ℝ) = (xy.2 - xy.1 : Fin 4 → ℝ) := by
            ext μ; simp [Pi.sub_apply]
          rw [hneg] at hle
          rw [norm_mul, norm_mul]
          calc ‖f xy.1‖ * ‖g xy.2‖ *
                  ‖pauliJordanRegKernel m (n + 1 : ℝ)⁻¹ (xy.1 - xy.2) -
                    pauliJordanRegKernel m (n + 1 : ℝ)⁻¹ (xy.2 - xy.1)‖
              ≤ ‖f xy.1‖ * ‖g xy.2‖ * C_dom :=
                mul_le_mul_of_nonneg_left hle (by positivity)
            _ = C_dom * (‖f xy.1‖ * ‖g xy.2‖) := by ring
        · have hzero : f xy.1 * g xy.2 = 0 := by
            rw [Set.mem_prod, not_and_or] at hmem
            rcases hmem with h1 | h2
            · rw [image_eq_zero_of_notMem_tsupport h1, zero_mul]
            · rw [image_eq_zero_of_notMem_tsupport h2, mul_zero]
          have hC_nn : 0 ≤ C_dom := integral_nonneg fun _ ↦ integral_nonneg fun _ ↦
            (Real.exp_pos _).le
          simp only [hzero, zero_mul, norm_zero]
          positivity
      · refine Filter.Eventually.of_forall fun xy ↦ ?_
        by_cases hmem : xy ∈ K₁ ×ˢ K₂
        · have hsp := hsep xy.1 hmem.1 xy.2 hmem.2
          have hlim := (spacelike_e3_bound_and_tendsto hm hδ₀_pos hsp (hxy₀_min hmem)).2
          have hneg : -(xy.1 - xy.2 : Fin 4 → ℝ) = (xy.2 - xy.1 : Fin 4 → ℝ) := by
            ext μ; simp [Pi.sub_apply]
          simp_rw [hneg] at hlim
          simpa using tendsto_const_nhds.mul hlim
        · have hzero : f xy.1 * g xy.2 = 0 := by
            rw [Set.mem_prod, not_and_or] at hmem
            rcases hmem with h1 | h2
            · rw [image_eq_zero_of_notMem_tsupport h1, zero_mul]
            · rw [image_eq_zero_of_notMem_tsupport h2, mul_zero]
          simp [hzero]
    have h_eq_seq : (fun n : ℕ ↦
        (∫ p : EuclideanSpace ℝ (Fin 3),
          Complex.exp (-(((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) * (massShellEnergy m p : ℂ)) *
            ((((2 * massShellEnergy m p : ℝ)⁻¹ : ℝ) : ℂ) *
              spacetimePosWavePairing m f p * spacetimeNegWavePairing m g p)) -
        (∫ p : EuclideanSpace ℝ (Fin 3),
          Complex.exp (-(((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) * (massShellEnergy m p : ℂ)) *
            ((((2 * massShellEnergy m p : ℝ)⁻¹ : ℝ) : ℂ) *
              spacetimePosWavePairing m g p * spacetimeNegWavePairing m f p))) =
        fun n : ℕ ↦ ∫ xy : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4),
          f xy.1 * g xy.2 *
            (pauliJordanRegKernel m (n + 1 : ℝ)⁻¹ (xy.1 - xy.2) -
              pauliJordanRegKernel m (n + 1 : ℝ)⁻¹ (xy.2 - xy.1)) := by
      funext n
      exact pauliJordan_reg_sub_eq_double_integral hm (by positivity) f g
    rw [h_eq_seq] at h_diff_lim
    rw [pauliJordan_apply, pauliJordanNeg_apply]
    exact tendsto_nhds_unique h_diff_lim h_double_zero
  · rw [Set.not_nonempty_iff_eq_empty, Set.prod_eq_empty_iff] at hne
    have hzero : (∀ x, f x = 0) ∨ (∀ y, g y = 0) := by
      rcases hne with h1 | h2
      · left; intro x; exact image_eq_zero_of_notMem_tsupport (by simp [K₁, h1])
      · right; intro y; exact image_eq_zero_of_notMem_tsupport (by simp [K₂, h2])
    rcases hzero with hf0 | hg0
    · have hf_eq : f = 0 := by ext x; exact hf0 x
      simp [pauliJordan_apply, pauliJordanNeg_apply, pauliJordanPos_apply, hf_eq,
        spacetimePosWavePairing_apply, spacetimeNegWavePairing_apply]
    · have hg_eq : g = 0 := by ext y; exact hg0 y
      simp [pauliJordan_apply, pauliJordanNeg_apply, pauliJordanPos_apply, hg_eq,
        spacetimePosWavePairing_apply, spacetimeNegWavePairing_apply]

/-- **Spacelike vanishing of the Pauli–Jordan distribution** (Section 3 of `arXiv:2304.11394v1`):
if `m > 0` and the supports of `f, g ∈ 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)` are spacelike separated,
then `pauliJordan m f g = 0`. -/
theorem pauliJordan_eq_zero_of_spacelike {m : ℝ} (hm : 0 < m)
    (f g : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ))
    (hsep : ∀ x ∈ tsupport (f : EuclideanSpace ℝ (Fin 4) → ℂ),
      ∀ y ∈ tsupport (g : EuclideanSpace ℝ (Fin 4) → ℂ), IsSpacelike (x - y)) :
    pauliJordan m f g = 0 := by
  obtain ⟨fₙ, gₙ, hfₙ, hgₙ, hsf, hsg, hlim⟩ := exists_compactSupport_tendsto_pauliJordan hm f g
  have hzero : ∀ n : ℕ, pauliJordan m (fₙ n) (gₙ n) = 0 := fun n ↦
    pauliJordan_eq_zero_of_spacelike_compact hm (fₙ n) (gₙ n) (hfₙ n) (hgₙ n)
      fun x hx y hy ↦ hsep x (hsf n hx) y (hsg n hy)
  simp_rw [hzero] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

end Papers.arxiv_2304_11394
