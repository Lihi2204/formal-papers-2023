module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Junker, "On the Path Integral
   Formulation of Wigner-Dunkl Quantum Mechanics", arXiv:2312.12895,
   https://arxiv.org/abs/2312.12895, DOI: https://doi.org/10.1088/1751-8121/ad213d. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_12895.DunklKernel
public import Papers.arxiv_2312_12895.DunklMeasure
public import Papers.arxiv_2312_12895.DunklOperators
public import Papers.arxiv_2312_12895.DunklTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import PaperLib.Analysis.Fourier.BesselHankel.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Papers.arxiv_2312_12895.DunklKernelAsymptotics

/-!
# Time Evolution of a Gaussian Wave Packet in Wigner-Dunkl Quantum Mechanics

Formalization of Section 3 of Georg Junker, *"On the Path Integral Formulation of Wigner-Dunkl
Quantum Mechanics"* (`arXiv:2312.12895v1`), covering free-particle eigenstates, the unitary free
time-evolution group on `L²(ℝ, |x|^{2ν} dx)`, Gaussian wave packets, exact time evolution and the
free Wigner-Dunkl Schrödinger PDE, exact position and momentum variances, the Rösler–Voit
uncertainty bound with Gaussian saturation at `t = 0`, and explicit counterexamples to the missing
`2ν + 1` factors in `\eqref{Deltaxk}` and `\eqref{Uncertain}`, all under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal NNReal Real InnerProductSpace

namespace Papers.arxiv_2312_12895

/-! ### 1. Free-Particle Eigenstates (`\eqref{Hfree}`, `\eqref{Hpsi}`, `\eqref{Psifree}`) -/

section FreeEigenstates

/-- Free-particle dispersion energy `E_k = ħ^2 k^2 / (2 m)` (`\eqref{Psifree}`). -/
def dunklFreeEnergy (ħ m k : ℝ) : ℝ := ħ ^ 2 * k ^ 2 / (2 * m)

/-- Definitional unfolding of `dunklFreeEnergy`. -/
theorem dunklFreeEnergy_def (ħ m k : ℝ) :
    dunklFreeEnergy ħ m k = ħ ^ 2 * k ^ 2 / (2 * m) := by rfl

/-- Free-particle Wigner-Dunkl plane-wave eigenfunction `ψ_k(x) = (|k|^ν / c_ν) E_ν(i k x)`
(`\eqref{Psifree}`). -/
def dunklPlaneWave (ν k x : ℝ) : ℂ :=
  ((|k| ^ ν / dunklNormConst ν : ℝ) : ℂ) * dunklKernel ν (Complex.I * (k : ℂ) * (x : ℂ))

/-- Definitional unfolding of `dunklPlaneWave`. -/
theorem dunklPlaneWave_def (ν k : ℝ) :
    dunklPlaneWave ν k = fun x : ℝ ↦
      ((|k| ^ ν / dunklNormConst ν : ℝ) : ℂ) * dunklKernel ν (Complex.I * (k : ℂ) * (x : ℂ)) := by
  rfl

/-- Pointwise evaluation of `dunklPlaneWave`. -/
@[simp] theorem dunklPlaneWave_apply (ν k x : ℝ) :
    dunklPlaneWave ν k x =
      ((|k| ^ ν / dunklNormConst ν : ℝ) : ℂ) * dunklKernel ν (Complex.I * (k : ℂ) * (x : ℂ)) := by
  rfl

/-- `dunklPlaneWave ν k` is an eigenfunction of `dunklDeriv ν` with eigenvalue `i k` on `ℝ`. -/
theorem dunklDeriv_dunklPlaneWave {ν : ℝ} (hν : -1 / 2 < ν) (k : ℝ) :
    dunklDeriv ν (dunklPlaneWave ν k) = (Complex.I * (k : ℂ)) • dunklPlaneWave ν k := by
  have hbase : dunklDeriv ν (fun y : ℝ ↦ dunklKernel ν (Complex.I * (k : ℂ) * (y : ℂ))) =
      (Complex.I * (k : ℂ)) • fun y : ℝ ↦ dunklKernel ν (Complex.I * (k : ℂ) * (y : ℂ)) := by
    ext x
    rcases eq_or_ne x 0 with rfl | hx
    · rw [dunklDeriv_zero]
      simpa [mul_comm, add_comm] using dunklDiff_dunklKernel_real_zero hν (Complex.I * (k : ℂ))
    · rw [dunklDeriv_of_ne_zero _ _ hx]
      exact dunklDiff_dunklKernel_real hν (Complex.I * (k : ℂ)) hx
  have hpw : dunklPlaneWave ν k =
      (((|k| ^ ν / dunklNormConst ν : ℝ) : ℂ)) •
        fun y : ℝ ↦ dunklKernel ν (Complex.I * (k : ℂ) * (y : ℂ)) := by
    ext x; simp [dunklPlaneWave_apply]
  rw [hpw, dunklDeriv_smul, hbase, smul_comm]

/-- `dunklPlaneWave ν k` is an eigenfunction of `dunklMomentum` with eigenvalue `ħ k`
(`\eqref{Ppsi}`). -/
theorem dunklMomentum_dunklPlaneWave {ν : ℝ} (hν : -1 / 2 < ν) (ħ k x : ℝ) :
    dunklMomentum ħ ν (dunklPlaneWave ν k) x = ((ħ * k : ℝ) : ℂ) * dunklPlaneWave ν k x := by
  rw [dunklMomentum_apply, dunklDeriv_dunklPlaneWave hν k, Pi.smul_apply, smul_eq_mul]
  push_cast; field_simp [Complex.I_ne_zero]

/-- Free-particle eigenvalue equation `H_ν ψ_k = E_k ψ_k` (`\eqref{Hfree}`, `\eqref{Hpsi}`,
`\eqref{Psifree}`). -/
theorem dunklFreeHamExpr_dunklPlaneWave {ν : ℝ} (hν : -1 / 2 < ν) (ħ m k x : ℝ) :
    dunklFreeHamExpr ħ m ν (dunklPlaneWave ν k) x =
      (dunklFreeEnergy ħ m k : ℂ) * dunklPlaneWave ν k x := by
  rw [dunklFreeHamExpr_apply, dunklDeriv_dunklPlaneWave hν k, dunklDeriv_smul,
    dunklDeriv_dunklPlaneWave hν k, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    dunklFreeEnergy_def]
  push_cast
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination -((ħ : ℂ) ^ 2 / (2 * (m : ℂ))) * (k : ℂ) ^ 2 * dunklPlaneWave ν k x * hI2

end FreeEigenstates

/-! ### 2. Unitary Free Time Evolution & Spectral Representation
(`\eqref{norm}`, `\eqref{compl}`, `\eqref{Psi0}`, `\eqref{Anorm}`, `\eqref{Wavepacket}`,
`\eqref{Psit}`) -/

section FreeEvolution

/-- Free-particle spectral time-evolution phase `exp(-i ħ t k^2 / (2 m))` (`\eqref{Psit}`). -/
def dunklFreePhase (ħ m t k : ℝ) : ℂ :=
  Complex.exp (-Complex.I * ((ħ * t * k ^ 2 / (2 * m) : ℝ) : ℂ))

/-- Definitional unfolding of `dunklFreePhase`. -/
theorem dunklFreePhase_def (ħ m t : ℝ) :
    dunklFreePhase ħ m t =
      fun k : ℝ ↦ Complex.exp (-Complex.I * ((ħ * t * k ^ 2 / (2 * m) : ℝ) : ℂ)) := by rfl

/-- Pointwise evaluation of `dunklFreePhase`. -/
@[simp] theorem dunklFreePhase_apply (ħ m t k : ℝ) :
    dunklFreePhase ħ m t k =
      Complex.exp (-Complex.I * ((ħ * t * k ^ 2 / (2 * m) : ℝ) : ℂ)) := by rfl

/-- `dunklFreePhase` has unit complex modulus. -/
theorem norm_dunklFreePhase (ħ m t k : ℝ) : ‖dunklFreePhase ħ m t k‖ = 1 := by
  rw [dunklFreePhase_apply, Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.I_re,
    Complex.neg_im, Complex.I_im, Complex.ofReal_im]
  norm_num

/-- At `t = 0`, `dunklFreePhase` is identically `1`. -/
theorem dunklFreePhase_zero (ħ m k : ℝ) : dunklFreePhase ħ m 0 k = 1 := by
  simp [dunklFreePhase_apply]

/-- Additivity in time of `dunklFreePhase`. -/
theorem dunklFreePhase_add (ħ m t₁ t₂ k : ℝ) :
    dunklFreePhase ħ m (t₁ + t₂) k = dunklFreePhase ħ m t₁ k * dunklFreePhase ħ m t₂ k := by
  rw [dunklFreePhase_apply, dunklFreePhase_apply, dunklFreePhase_apply, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Time reversal conjugates `dunklFreePhase`. -/
theorem dunklFreePhase_neg (ħ m t k : ℝ) :
    dunklFreePhase ħ m (-t) k = starRingEnd ℂ (dunklFreePhase ħ m t k) := by
  rw [dunklFreePhase_apply, dunklFreePhase_apply, ← Complex.exp_conj]
  congr 1; rw [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring

/-- `dunklFreePhase ħ m t` is continuous in `k`. -/
theorem continuous_dunklFreePhase (ħ m t : ℝ) : Continuous (dunklFreePhase ħ m t) := by
  rw [dunklFreePhase_def]; fun_prop

private lemma memLp_dunklFreePhase_mul (ν ħ m t : ℝ) (f : Lp ℂ 2 (dunklMeasure ν)) :
    MemLp (fun k ↦ dunklFreePhase ħ m t k * f k) 2 (dunklMeasure ν) :=
  (Lp.memLp f).mono
    ((continuous_dunklFreePhase ħ m t).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (ae_of_all _ fun k ↦ by rw [norm_mul, norm_dunklFreePhase, one_mul])

/-- Unitary multiplication by the free-particle phase `dunklFreePhase ħ m t` on
`L²(dunklMeasure ν)`. -/
def dunklFreePhaseMul (ν ħ m t : ℝ) :
    Lp ℂ 2 (dunklMeasure ν) ≃ₗᵢ[ℂ] Lp ℂ 2 (dunklMeasure ν) where
  toFun f := (memLp_dunklFreePhase_mul ν ħ m t f).toLp _
  map_add' f g := by
    ext
    filter_upwards [(memLp_dunklFreePhase_mul ν ħ m t (f + g)).coeFn_toLp,
      Lp.coeFn_add ((memLp_dunklFreePhase_mul ν ħ m t f).toLp _)
        ((memLp_dunklFreePhase_mul ν ħ m t g).toLp _),
      (memLp_dunklFreePhase_mul ν ħ m t f).coeFn_toLp,
      (memLp_dunklFreePhase_mul ν ħ m t g).coeFn_toLp, Lp.coeFn_add f g] with k h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
  map_smul' c f := by
    ext
    filter_upwards [(memLp_dunklFreePhase_mul ν ħ m t (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_dunklFreePhase_mul ν ħ m t f).toLp _),
      (memLp_dunklFreePhase_mul ν ħ m t f).coeFn_toLp, Lp.coeFn_smul c f] with k h1 h2 h3 h4
    rw [RingHom.id_apply, h1, h2, Pi.smul_apply, smul_eq_mul, h3, h4, Pi.smul_apply, smul_eq_mul]
    ring
  invFun f := (memLp_dunklFreePhase_mul ν ħ m (-t) f).toLp _
  left_inv f := by
    ext
    filter_upwards [(memLp_dunklFreePhase_mul ν ħ m (-t)
        ((memLp_dunklFreePhase_mul ν ħ m t f).toLp _)).coeFn_toLp,
      (memLp_dunklFreePhase_mul ν ħ m t f).coeFn_toLp] with k h1 h2
    rw [h1, h2, ← mul_assoc, ← dunklFreePhase_add, neg_add_cancel, dunklFreePhase_zero, one_mul]
  right_inv f := by
    ext
    filter_upwards [(memLp_dunklFreePhase_mul ν ħ m t
        ((memLp_dunklFreePhase_mul ν ħ m (-t) f).toLp _)).coeFn_toLp,
      (memLp_dunklFreePhase_mul ν ħ m (-t) f).coeFn_toLp] with k h1 h2
    rw [h1, h2, ← mul_assoc, ← dunklFreePhase_add, add_neg_cancel, dunklFreePhase_zero, one_mul]
  norm_map' f := by
    change ‖(memLp_dunklFreePhase_mul ν ħ m t f).toLp _‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def]
    congr 1
    exact eLpNorm_congr_norm_ae (memLp_dunklFreePhase_mul ν ħ m t f).aestronglyMeasurable
      (Lp.aestronglyMeasurable f)
      (ae_of_all _ fun k ↦ by rw [norm_mul, norm_dunklFreePhase, one_mul])

/-- Almost-everywhere evaluation of `dunklFreePhaseMul`. -/
theorem dunklFreePhaseMul_coeFn_ae (ν ħ m t : ℝ) (f : Lp ℂ 2 (dunklMeasure ν)) :
    ⇑(dunklFreePhaseMul ν ħ m t f) =ᵐ[dunklMeasure ν] fun k ↦ dunklFreePhase ħ m t k * f k :=
  (memLp_dunklFreePhase_mul ν ħ m t f).coeFn_toLp

/-- Unitary free Wigner-Dunkl time-evolution operator `U(t) = exp(-(i/ħ) H_ν t)` on
`L²(ℝ, |x|^{2ν} dx)` (`\eqref{Psit}`). -/
def dunklFreeEvolution (ν : ℝ) (hν : -1 / 2 < ν) (ħ m t : ℝ) :
    Lp ℂ 2 (dunklMeasure ν) ≃ₗᵢ[ℂ] Lp ℂ 2 (dunklMeasure ν) :=
  ((dunklTransform ν hν).trans (dunklFreePhaseMul ν ħ m t)).trans (dunklTransform ν hν).symm

/-- Definitional unfolding of `dunklFreeEvolution`. -/
theorem dunklFreeEvolution_def (ν : ℝ) (hν : -1 / 2 < ν) (ħ m t : ℝ) :
    dunklFreeEvolution ν hν ħ m t =
      ((dunklTransform ν hν).trans (dunklFreePhaseMul ν ħ m t)).trans
        (dunklTransform ν hν).symm := by rfl

/-- Applying `dunklFreeEvolution` in the Dunkl spectral representation. -/
theorem dunklFreeEvolution_apply {ν : ℝ} (hν : -1 / 2 < ν) (ħ m t : ℝ)
    (f : Lp ℂ 2 (dunklMeasure ν)) :
    dunklFreeEvolution ν hν ħ m t f =
      (dunklTransform ν hν).symm (dunklFreePhaseMul ν ħ m t (dunklTransform ν hν f)) := by rfl

/-- `dunklTransform` intertwines `dunklFreeEvolution` with spectral multiplication by
`dunklFreePhase`. -/
theorem dunklTransform_dunklFreeEvolution {ν : ℝ} (hν : -1 / 2 < ν) (ħ m t : ℝ)
    (f : Lp ℂ 2 (dunklMeasure ν)) :
    dunklTransform ν hν (dunklFreeEvolution ν hν ħ m t f) =
      dunklFreePhaseMul ν ħ m t (dunklTransform ν hν f) := by
  rw [dunklFreeEvolution_apply, (dunklTransform ν hν).apply_symm_apply]

/-- Identity at `t = 0`: `U(0) f = f`. -/
theorem dunklFreeEvolution_zero {ν : ℝ} (hν : -1 / 2 < ν) (ħ m : ℝ)
    (f : Lp ℂ 2 (dunklMeasure ν)) : dunklFreeEvolution ν hν ħ m 0 f = f := by
  have hphase : dunklFreePhaseMul ν ħ m 0 (dunklTransform ν hν f) = dunklTransform ν hν f := by
    ext
    filter_upwards [dunklFreePhaseMul_coeFn_ae ν ħ m 0 (dunklTransform ν hν f)] with k hk
    rw [hk, dunklFreePhase_zero, one_mul]
  rw [dunklFreeEvolution_apply, hphase, (dunklTransform ν hν).symm_apply_apply]

/-- One-parameter group law: `U(t₁ + t₂) = U(t₁) ∘ U(t₂)`. -/
theorem dunklFreeEvolution_add {ν : ℝ} (hν : -1 / 2 < ν) (ħ m t₁ t₂ : ℝ)
    (f : Lp ℂ 2 (dunklMeasure ν)) :
    dunklFreeEvolution ν hν ħ m (t₁ + t₂) f =
      dunklFreeEvolution ν hν ħ m t₁ (dunklFreeEvolution ν hν ħ m t₂ f) := by
  rw [dunklFreeEvolution_apply, dunklFreeEvolution_apply, dunklTransform_dunklFreeEvolution]
  congr 1; ext
  filter_upwards [dunklFreePhaseMul_coeFn_ae ν ħ m (t₁ + t₂) (dunklTransform ν hν f),
    dunklFreePhaseMul_coeFn_ae ν ħ m t₁ (dunklFreePhaseMul ν ħ m t₂ (dunklTransform ν hν f)),
    dunklFreePhaseMul_coeFn_ae ν ħ m t₂ (dunklTransform ν hν f)] with k h1 h2 h3
  rw [h1, h2, h3, dunklFreePhase_add, mul_assoc]

/-- Inverse of `dunklFreeEvolution` is time reversal: `U(t)⁻¹ = U(-t)`. -/
theorem dunklFreeEvolution_symm {ν : ℝ} (hν : -1 / 2 < ν) (ħ m t : ℝ) :
    (dunklFreeEvolution ν hν ħ m t).symm = dunklFreeEvolution ν hν ħ m (-t) := by
  refine LinearIsometryEquiv.ext fun f ↦ (dunklFreeEvolution ν hν ħ m t).injective ?_
  rw [(dunklFreeEvolution ν hν ħ m t).apply_symm_apply, ← dunklFreeEvolution_add,
    add_neg_cancel, dunklFreeEvolution_zero]

/-- Unitarity (norm preservation) of `dunklFreeEvolution`. -/
theorem norm_dunklFreeEvolution {ν : ℝ} (hν : -1 / 2 < ν) (ħ m t : ℝ)
    (f : Lp ℂ 2 (dunklMeasure ν)) : ‖dunklFreeEvolution ν hν ħ m t f‖ = ‖f‖ :=
  (dunklFreeEvolution ν hν ħ m t).norm_map f

/-- Unitarity (inner-product preservation) of `dunklFreeEvolution`. -/
theorem inner_dunklFreeEvolution {ν : ℝ} (hν : -1 / 2 < ν) (ħ m t : ℝ)
    (f g : Lp ℂ 2 (dunklMeasure ν)) :
    ⟪dunklFreeEvolution ν hν ħ m t f, dunklFreeEvolution ν hν ħ m t g⟫_ℂ = ⟪f, g⟫_ℂ :=
  (dunklFreeEvolution ν hν ħ m t).inner_map_map f g

/-- Helper: squared `L²` norm equals integral of squared pointwise norms. -/
private lemma lp_norm_sq_eq_integral {ν : ℝ} (u : Lp ℂ 2 (dunklMeasure ν)) :
    ‖u‖ ^ 2 = ∫ k : ℝ, ‖u k‖ ^ 2 ∂(dunklMeasure ν) := by
  have h1 : ((‖u‖ ^ 2 : ℝ) : ℂ) = ⟪u, u⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; simp
  rw [L2.inner_def] at h1
  have h2 : (∫ k : ℝ, ⟪u k, u k⟫_ℂ ∂(dunklMeasure ν)) =
      ((∫ k : ℝ, ‖u k‖ ^ 2 ∂(dunklMeasure ν) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (ae_of_all _ fun k ↦ by
      dsimp only; rw [inner_self_eq_norm_sq_to_K]; simp)
  exact Complex.ofReal_injective (h1.trans h2)

/-- Strong continuity `t ↦ U(t) f` of the unitary free evolution group. -/
theorem continuous_dunklFreeEvolution {ν : ℝ} (hν : -1 / 2 < ν) (ħ m : ℝ)
    (f : Lp ℂ 2 (dunklMeasure ν)) :
    Continuous fun t : ℝ ↦ dunklFreeEvolution ν hν ħ m t f := by
  have hphase_cont (g : Lp ℂ 2 (dunklMeasure ν)) :
      Continuous fun t : ℝ ↦ dunklFreePhaseMul ν ħ m t g := by
    rw [continuous_iff_continuousAt]; intro t₀
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hg_int : Integrable (fun k : ℝ ↦ 4 * ‖g k‖ ^ 2) (dunklMeasure ν) :=
      (by simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
        (Lp.memLp g).integrable_norm_rpow two_ne_zero (by simp) :
          Integrable (fun k : ℝ ↦ ‖g k‖ ^ 2) (dunklMeasure ν)).const_mul 4
    have hsq : Tendsto (fun t : ℝ ↦ ‖dunklFreePhaseMul ν ħ m t g -
        dunklFreePhaseMul ν ħ m t₀ g‖ ^ 2) (𝓝 t₀) (𝓝 0) := by
      have heq (t : ℝ) : ‖dunklFreePhaseMul ν ħ m t g - dunklFreePhaseMul ν ħ m t₀ g‖ ^ 2 =
          ∫ k : ℝ, ‖(dunklFreePhase ħ m t k - dunklFreePhase ħ m t₀ k) * g k‖ ^ 2
            ∂(dunklMeasure ν) := by
        rw [lp_norm_sq_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (dunklFreePhaseMul ν ħ m t g) (dunklFreePhaseMul ν ħ m t₀ g),
          dunklFreePhaseMul_coeFn_ae ν ħ m t g, dunklFreePhaseMul_coeFn_ae ν ħ m t₀ g]
          with k h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3, ← sub_mul]
      simp_rw [heq]
      have hdom := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (μ := dunklMeasure ν) (l := 𝓝 t₀)
        (F := fun t k ↦ ‖(dunklFreePhase ħ m t k - dunklFreePhase ħ m t₀ k) * g k‖ ^ 2)
        (f := fun _ ↦ (0 : ℝ)) (bound := fun k ↦ 4 * ‖g k‖ ^ 2)
        (Eventually.of_forall fun t ↦
          ((((continuous_dunklFreePhase ħ m t).sub (continuous_dunklFreePhase ħ m t₀)
            ).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)).norm).pow 2)
        (Eventually.of_forall fun t ↦ ae_of_all _ fun k ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
          have hle : ‖dunklFreePhase ħ m t k - dunklFreePhase ħ m t₀ k‖ ≤ 2 :=
            (norm_sub_le _ _).trans (by rw [norm_dunklFreePhase, norm_dunklFreePhase]; norm_num)
          exact mul_le_mul_of_nonneg_right
            (by nlinarith [norm_nonneg (dunklFreePhase ħ m t k - dunklFreePhase ħ m t₀ k)])
            (sq_nonneg _))
        hg_int
        (ae_of_all _ fun k ↦ by
          have hc : Continuous fun t : ℝ ↦
              ‖(dunklFreePhase ħ m t k - dunklFreePhase ħ m t₀ k) * g k‖ ^ 2 := by
            simp_rw [dunklFreePhase_apply]; fun_prop
          simpa using hc.tendsto t₀)
      simpa using hdom
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp hsq
  exact (dunklTransform ν hν).symm.continuous.comp (hphase_cont (dunklTransform ν hν f))

/-- Wave-packet superposition equals the inverse Dunkl integral transform
(`\eqref{Psi0}`, `\eqref{Wavepacket}`): `∫ k, a k * |k|^ν * ψ_k(x) = D⁻¹[a](x)`. -/
theorem wavePacket_eq_dunklInvIntegral (ν : ℝ) (a : ℝ → ℂ) (x : ℝ) :
    ∫ k : ℝ, a k * ((|k| ^ ν : ℝ) : ℂ) * dunklPlaneWave ν k x = dunklInvIntegral ν a x := by
  rw [dunklInvIntegral_apply, integral_dunklMeasure_eq_integral, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with k hk
  rw [dunklPlaneWave_apply, Complex.real_smul,
    show |k| ^ (2 * ν) = |k| ^ ν * |k| ^ ν by rw [← Real.rpow_add (abs_pos.mpr hk), two_mul]]
  push_cast; ring

/-- Plancherel normalization of wave packets (`\eqref{norm}`, `\eqref{compl}`, `\eqref{Anorm}`):
if `‖a‖ = 1` in `L²(dunklMeasure ν)`, then `(D⁻¹ a)` has unit norm. -/
theorem norm_wavePacket_eq_one {ν : ℝ} (hν : -1 / 2 < ν) {a : Lp ℂ 2 (dunklMeasure ν)}
    (ha : ‖a‖ = 1) : ‖(dunklTransform ν hν).symm a‖ = 1 := by
  rw [(dunklTransform ν hν).symm.norm_map, ha]

end FreeEvolution

/-! ### 3. Gaussian Wave Packet (`\eqref{Gausspacket}`, `\eqref{Gausspacket2}`) -/

section GaussianPacket

/-- Helper: cancellation identity for the Gaussian normalization prefactor. -/
private lemma inv_sqrt_mul_rpow_eq {ν β : ℝ} (hν : -1 / 2 < ν) (hβ : 0 < β) :
    (Real.sqrt (Real.Gamma (ν + 1 / 2) * β ^ (ν + 1 / 2)))⁻¹ * β ^ (ν + 1 / 2) =
      Real.sqrt (β ^ (ν + 1 / 2) / Real.Gamma (ν + 1 / 2)) := by
  set g : ℝ := Real.Gamma (ν + 1 / 2)
  set b : ℝ := β ^ (ν + 1 / 2)
  have hg : 0 < g := Real.Gamma_pos_of_pos (by linarith)
  have hb : 0 < b := Real.rpow_pos_of_pos hβ _
  rw [Real.sqrt_mul hg.le, Real.sqrt_div hb.le, mul_inv]
  have hsb : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  have hsg : Real.sqrt g ≠ 0 := (Real.sqrt_pos.mpr hg).ne'
  field_simp [hsb, hsg]
  exact (Real.sq_sqrt hb.le).symm

/-- Helper: zeroth Gaussian moment under `dunklMeasure ν`. -/
private lemma integral_exp_neg_mul_sq_dunkl {ν a : ℝ} (hν : -1 / 2 < ν) (ha : 0 < a) :
    ∫ x : ℝ, Real.exp (-a * x ^ 2) ∂(dunklMeasure ν) =
      a ^ (-(ν + 1 / 2)) * Real.Gamma (ν + 1 / 2) := by
  rw [integral_dunklMeasure_of_isEvenFun ν ((isEvenFun_def _).mpr fun x ↦ by simp),
    integral_besselMeasure1D_eq_setIntegral, smul_eq_mul]
  simp_rw [smul_eq_mul]
  rw [MeasureTheory.integral_rpow_mul_exp_neg_mul_sq_Ioi (by linarith : -1 < 2 * ν) ha,
    show -(2 * ν + 1) / 2 = -(ν + 1 / 2) by ring, show (2 * ν + 1) / 2 = ν + 1 / 2 by ring]
  ring

/-- Helper: second Gaussian moment under `dunklMeasure ν`. -/
private lemma integral_sq_mul_exp_neg_mul_sq_dunkl {ν a : ℝ} (hν : -1 / 2 < ν) (ha : 0 < a) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-a * x ^ 2) ∂(dunklMeasure ν) =
      ((2 * ν + 1) / (2 * a)) * (a ^ (-(ν + 1 / 2)) * Real.Gamma (ν + 1 / 2)) := by
  rw [integral_dunklMeasure_of_isEvenFun ν ((isEvenFun_def _).mpr fun x ↦ by simp),
    integral_besselMeasure1D_eq_setIntegral, smul_eq_mul]
  have hcongr : ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * ν) • (x ^ 2 * Real.exp (-a * x ^ 2)) =
      ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * ν + 2) * Real.exp (-a * x ^ 2) :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      rw [smul_eq_mul, ← mul_assoc, Real.rpow_add (mem_Ioi.mp hx), Real.rpow_two]
  rw [hcongr, MeasureTheory.integral_rpow_mul_exp_neg_mul_sq_Ioi (by linarith : -1 < 2 * ν + 2) ha,
    show (2 * ν + 2 + 1) / 2 = (ν + 1 / 2) + 1 by ring, Real.Gamma_add_one (by linarith),
    show -(2 * ν + 2 + 1) / 2 = -(ν + 1 / 2) + (-1 : ℝ) by ring,
    Real.rpow_add ha, Real.rpow_neg_one]
  field_simp [ha.ne']

/-- Helper: integrability of `x ↦ exp (-a x^2)` under `dunklMeasure ν`. -/
private lemma integrable_exp_neg_mul_sq_dunkl {ν a : ℝ} (hν : -1 / 2 < ν) (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ Real.exp (-a * x ^ 2)) (dunklMeasure ν) := by
  have hmem := memLp_cexp_neg_half_mul_sq hν (show (0 : ℝ) < (a : ℂ).re by simpa using ha)
  refine (hmem.integrable_norm_rpow two_ne_zero (by simp)).congr (ae_of_all _ fun x ↦ ?_)
  have hre : (-(a : ℂ) * (x : ℂ) ^ 2 / 2).re = -(a / 2) * x ^ 2 := by
    simp [← Complex.ofReal_pow]; ring
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Complex.norm_exp]
  rw [hre, sq (Real.exp _), ← Real.exp_add]; congr 1; ring

/-- Helper: integrability of `x ↦ x^2 exp (-a x^2)` under `dunklMeasure ν`. -/
private lemma integrable_sq_mul_exp_neg_mul_sq_dunkl {ν a : ℝ} (hν : -1 / 2 < ν) (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-a * x ^ 2)) (dunklMeasure ν) := by
  have hbase := integrable_exp_neg_mul_sq_dunkl (by linarith : -1 / 2 < ν + 1) ha
  rw [integrable_dunklMeasure_iff] at hbase ⊢
  refine hbase.congr (ae_of_all _ fun x ↦ ?_)
  simp only [smul_eq_mul]
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Real.zero_rpow (by linarith : 2 * (ν + 1) ≠ 0)]
  · rw [show 2 * (ν + 1) = 2 * ν + 2 by ring, Real.rpow_add (abs_pos.mpr hx),
      Real.rpow_two, sq_abs]; ring

/-- Gaussian spectral weighting function
`a(k) = (Γ(ν + 1/2) β^{ν + 1/2})^{-1/2} exp(-k^2 / (2β))` (`\eqref{Gausspacket}`). -/
def gaussianSpectral (ν β k : ℝ) : ℂ :=
  (((Real.sqrt (Real.Gamma (ν + 1 / 2) * β ^ (ν + 1 / 2)))⁻¹ : ℝ) : ℂ) *
    Complex.exp (-((k : ℂ) ^ 2) / (2 * (β : ℂ)))

/-- Definitional unfolding of `gaussianSpectral`. -/
theorem gaussianSpectral_def (ν β : ℝ) :
    gaussianSpectral ν β = fun k : ℝ ↦
      (((Real.sqrt (Real.Gamma (ν + 1 / 2) * β ^ (ν + 1 / 2)))⁻¹ : ℝ) : ℂ) *
        Complex.exp (-((k : ℂ) ^ 2) / (2 * (β : ℂ))) := by rfl

/-- Pointwise evaluation of `gaussianSpectral`. -/
@[simp] theorem gaussianSpectral_apply (ν β k : ℝ) :
    gaussianSpectral ν β k =
      (((Real.sqrt (Real.Gamma (ν + 1 / 2) * β ^ (ν + 1 / 2)))⁻¹ : ℝ) : ℂ) *
        Complex.exp (-((k : ℂ) ^ 2) / (2 * (β : ℂ))) := by rfl

/-- Initial Gaussian wave packet
`Ψ(x) = √(β^{ν + 1/2} / Γ(ν + 1/2)) exp(-β x^2 / 2)` (`\eqref{Gausspacket2}`). -/
def gaussianWavePacket (ν β x : ℝ) : ℂ :=
  ((Real.sqrt (β ^ (ν + 1 / 2) / Real.Gamma (ν + 1 / 2)) : ℝ) : ℂ) *
    Complex.exp (-(β : ℂ) * (x : ℂ) ^ 2 / 2)

/-- Definitional unfolding of `gaussianWavePacket`. -/
theorem gaussianWavePacket_def (ν β : ℝ) :
    gaussianWavePacket ν β = fun x : ℝ ↦
      ((Real.sqrt (β ^ (ν + 1 / 2) / Real.Gamma (ν + 1 / 2)) : ℝ) : ℂ) *
        Complex.exp (-(β : ℂ) * (x : ℂ) ^ 2 / 2) := by rfl

/-- Pointwise evaluation of `gaussianWavePacket`. -/
@[simp] theorem gaussianWavePacket_apply (ν β x : ℝ) :
    gaussianWavePacket ν β x =
      ((Real.sqrt (β ^ (ν + 1 / 2) / Real.Gamma (ν + 1 / 2)) : ℝ) : ℂ) *
        Complex.exp (-(β : ℂ) * (x : ℂ) ^ 2 / 2) := by rfl

/-- `gaussianSpectral ν β` belongs to `L²(dunklMeasure ν)`. -/
theorem memLp_gaussianSpectral {ν β : ℝ} (hν : -1 / 2 < ν) (hβ : 0 < β) :
    MemLp (gaussianSpectral ν β) 2 (dunklMeasure ν) := by
  rw [gaussianSpectral_def]
  exact (memLp_cexp_neg_half_div_sq hν (show (0 : ℝ) < (β : ℂ).re by simpa using hβ)).const_mul _

/-- `gaussianWavePacket ν β` belongs to `L²(dunklMeasure ν)`. -/
theorem memLp_gaussianWavePacket {ν β : ℝ} (hν : -1 / 2 < ν) (hβ : 0 < β) :
    MemLp (gaussianWavePacket ν β) 2 (dunklMeasure ν) := by
  rw [gaussianWavePacket_def]
  exact (memLp_cexp_neg_half_mul_sq hν (show (0 : ℝ) < (β : ℂ).re by simpa using hβ)).const_mul _

/-- Pointwise squared modulus of `gaussianSpectral`. -/
theorem norm_sq_gaussianSpectral {ν β : ℝ} (hν : -1 / 2 < ν) (hβ : 0 < β) (k : ℝ) :
    ‖gaussianSpectral ν β k‖ ^ 2 =
      (Real.Gamma (ν + 1 / 2) * β ^ (ν + 1 / 2))⁻¹ * Real.exp (-β⁻¹ * k ^ 2) := by
  have hG : 0 < Real.Gamma (ν + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hB : 0 < β ^ (ν + 1 / 2) := Real.rpow_pos_of_pos hβ _
  have hre : (-((k : ℂ) ^ 2) / (2 * (β : ℂ))).re = -(k ^ 2 / (2 * β)) := by
    rw [show -((k : ℂ) ^ 2) / (2 * (β : ℂ)) = ((-(k ^ 2 / (2 * β)) : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
  rw [gaussianSpectral_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
    Real.sq_sqrt (mul_pos hG hB).le, Complex.norm_exp, hre, sq (Real.exp _), ← Real.exp_add]
  congr 2; field_simp [hβ.ne']; ring

/-- Pointwise squared modulus of `gaussianWavePacket`. -/
theorem norm_sq_gaussianWavePacket {ν β : ℝ} (hν : -1 / 2 < ν) (hβ : 0 < β) (x : ℝ) :
    ‖gaussianWavePacket ν β x‖ ^ 2 =
      (β ^ (ν + 1 / 2) / Real.Gamma (ν + 1 / 2)) * Real.exp (-β * x ^ 2) := by
  have hG : 0 < Real.Gamma (ν + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hB : 0 < β ^ (ν + 1 / 2) := Real.rpow_pos_of_pos hβ _
  have hre : (-(β : ℂ) * (x : ℂ) ^ 2 / 2).re = -(β * x ^ 2 / 2) := by
    rw [show -(β : ℂ) * (x : ℂ) ^ 2 / 2 = ((-(β * x ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
  rw [gaussianWavePacket_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (div_pos hB hG).le, Complex.norm_exp,
    hre, sq (Real.exp _), ← Real.exp_add]
  congr 2; ring

/-- Unit normalization of `gaussianSpectral` in `L²(dunklMeasure ν)` (`\eqref{Anorm}`,
`\eqref{Gausspacket}`). -/
theorem integral_norm_sq_gaussianSpectral {ν β : ℝ} (hν : -1 / 2 < ν) (hβ : 0 < β) :
    ∫ k : ℝ, ‖gaussianSpectral ν β k‖ ^ 2 ∂(dunklMeasure ν) = 1 := by
  have hG : Real.Gamma (ν + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hB : β ^ (ν + 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos hβ _).ne'
  simp_rw [norm_sq_gaussianSpectral hν hβ]
  rw [integral_const_mul, integral_exp_neg_mul_sq_dunkl hν (inv_pos.mpr hβ),
    Real.inv_rpow hβ.le, Real.rpow_neg hβ.le, inv_inv, mul_inv]
  calc _ = ((Real.Gamma (ν + 1 / 2))⁻¹ * Real.Gamma (ν + 1 / 2)) *
        ((β ^ (ν + 1 / 2))⁻¹ * β ^ (ν + 1 / 2)) := by ring
    _ = 1 := by rw [inv_mul_cancel₀ hG, inv_mul_cancel₀ hB, mul_one]

/-- Unit normalization of `gaussianWavePacket` in `L²(dunklMeasure ν)` (`\eqref{Gausspacket2}`). -/
theorem integral_norm_sq_gaussianWavePacket {ν β : ℝ} (hν : -1 / 2 < ν) (hβ : 0 < β) :
    ∫ x : ℝ, ‖gaussianWavePacket ν β x‖ ^ 2 ∂(dunklMeasure ν) = 1 := by
  have hG : Real.Gamma (ν + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hB : β ^ (ν + 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos hβ _).ne'
  simp_rw [norm_sq_gaussianWavePacket hν hβ]
  rw [integral_const_mul, integral_exp_neg_mul_sq_dunkl hν hβ, Real.rpow_neg hβ.le, div_eq_mul_inv]
  calc _ = (β ^ (ν + 1 / 2) * (β ^ (ν + 1 / 2))⁻¹) *
        ((Real.Gamma (ν + 1 / 2))⁻¹ * Real.Gamma (ν + 1 / 2)) := by ring
    _ = 1 := by rw [mul_inv_cancel₀ hB, inv_mul_cancel₀ hG, mul_one]

/-- Inverse Dunkl integral of `gaussianSpectral` recovers `gaussianWavePacket`
(`\eqref{Gausspacket2}`). -/
theorem dunklInvIntegral_gaussianSpectral {ν β : ℝ} (hν : -1 / 2 < ν) (hβ : 0 < β) (x : ℝ) :
    dunklInvIntegral ν (gaussianSpectral ν β) x = gaussianWavePacket ν β x := by
  have hsmul : gaussianSpectral ν β =
      (((Real.sqrt (Real.Gamma (ν + 1 / 2) * β ^ (ν + 1 / 2)))⁻¹ : ℝ) : ℂ) •
        fun k : ℝ ↦ Complex.exp (-((k : ℂ) ^ 2) / (2 * (β : ℂ))) := by
    ext k; simp [gaussianSpectral_apply]
  rw [hsmul, dunklInvIntegral_eq_dunklIntegral_neg, dunklIntegral_smul,
    ← dunklInvIntegral_eq_dunklIntegral_neg,
    dunklInvIntegral_cexp_neg_half_div_sq hν (show (0 : ℝ) < (β : ℂ).re by simpa using hβ) x,
    gaussianWavePacket_apply, ← mul_assoc]
  congr 1
  rw [show ((ν : ℂ) + 1 / 2) = ((ν + 1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow hβ.le, ← Complex.ofReal_mul, inv_sqrt_mul_rpow_eq hν hβ]

/-- `L²` identity `(dunklTransform ν hν).symm (gaussianSpectral) = gaussianWavePacket`. -/
theorem dunklTransform_symm_gaussianSpectral {ν β : ℝ} (hν : -1 / 2 < ν) (hβ : 0 < β) :
    (dunklTransform ν hν).symm ((memLp_gaussianSpectral hν hβ).toLp _) =
      (memLp_gaussianWavePacket hν hβ).toLp _ := by
  let c : ℂ := (((Real.sqrt (Real.Gamma (ν + 1 / 2) * β ^ (ν + 1 / 2)))⁻¹ : ℝ) : ℂ)
  have hβre : (0 : ℝ) < (β : ℂ).re := by simpa using hβ
  have hspec : (memLp_gaussianSpectral hν hβ).toLp _ =
      c • (memLp_cexp_neg_half_div_sq hν hβre).toLp _ := by
    ext
    filter_upwards [(memLp_gaussianSpectral hν hβ).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_cexp_neg_half_div_sq hν hβre).toLp _),
      (memLp_cexp_neg_half_div_sq hν hβre).coeFn_toLp] with k h1 h2 h3
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, gaussianSpectral_apply]
  have hconst : c * (β : ℂ) ^ ((ν : ℂ) + 1 / 2) =
      ((Real.sqrt (β ^ (ν + 1 / 2) / Real.Gamma (ν + 1 / 2)) : ℝ) : ℂ) := by
    rw [show ((ν : ℂ) + 1 / 2) = ((ν + 1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hβ.le, ← Complex.ofReal_mul, inv_sqrt_mul_rpow_eq hν hβ]
  rw [hspec, map_smul, dunklTransform_symm_cexp_neg_half_div_sq hν hβre, smul_smul, hconst]
  ext
  filter_upwards [Lp.coeFn_smul ((Real.sqrt (β ^ (ν + 1 / 2) / Real.Gamma (ν + 1 / 2)) : ℝ) : ℂ)
      ((memLp_cexp_neg_half_mul_sq hν hβre).toLp _),
    (memLp_cexp_neg_half_mul_sq hν hβre).coeFn_toLp,
    (memLp_gaussianWavePacket hν hβ).coeFn_toLp] with x h1 h2 h3
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3, gaussianWavePacket_apply]

end GaussianPacket

/-! ### 4. Time-Evolved Gaussian Wave Packet & Free Schrödinger PDE
(`\eqref{Psit}`, `\eqref{betat}`, `\eqref{Psit2}`, `\eqref{Psi2}`) -/

section EvolvedGaussian

/-- Time-dependent complex Gaussian width parameter `β(t) = β / (1 + i ħ β t / m)`
(`\eqref{betat}`). -/
def gaussianBeta (ħ m β t : ℝ) : ℂ :=
  (β : ℂ) / (1 + Complex.I * ((ħ * β * t / m : ℝ) : ℂ))

/-- Definitional unfolding of `gaussianBeta`. -/
theorem gaussianBeta_def (ħ m β t : ℝ) :
    gaussianBeta ħ m β t = (β : ℂ) / (1 + Complex.I * ((ħ * β * t / m : ℝ) : ℂ)) := by rfl

/-- At `t = 0`, `gaussianBeta` reduces to `β`. -/
@[simp] theorem gaussianBeta_zero (ħ m β : ℝ) : gaussianBeta ħ m β 0 = (β : ℂ) := by
  simp [gaussianBeta_def]

/-- Real and imaginary decomposition of `gaussianBeta` (`\eqref{betat}`). -/
theorem gaussianBeta_eq_re_im (ħ m β t : ℝ) :
    gaussianBeta ħ m β t =
      (β : ℂ) * ((1 - Complex.I * ((ħ * β * t / m : ℝ) : ℂ)) /
        ((1 + (ħ * β * t / m) ^ 2 : ℝ) : ℂ)) := by
  rw [gaussianBeta_def]
  set u : ℝ := ħ * β * t / m
  have hden1 : (1 : ℂ) + Complex.I * (u : ℂ) ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this
  have hden2 : ((1 + u ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [mul_div_assoc', div_eq_div_iff hden1 hden2]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  push_cast
  linear_combination (β : ℂ) * (u : ℂ) ^ 2 * hI2

/-- Real part of `gaussianBeta`. -/
theorem gaussianBeta_re (ħ m β t : ℝ) :
    (gaussianBeta ħ m β t).re = β / (1 + (ħ * β * t / m) ^ 2) := by
  rw [gaussianBeta_eq_re_im]; set u : ℝ := ħ * β * t / m
  rw [show (β : ℂ) * ((1 - Complex.I * (u : ℂ)) / ((1 + u ^ 2 : ℝ) : ℂ)) =
      ((β / (1 + u ^ 2) : ℝ) : ℂ) - Complex.I * ((β * u / (1 + u ^ 2) : ℝ) : ℂ) by
      push_cast; ring,
    Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im]; ring

/-- Imaginary part of `gaussianBeta`. -/
theorem gaussianBeta_im (ħ m β t : ℝ) :
    (gaussianBeta ħ m β t).im = -(β * (ħ * β * t / m)) / (1 + (ħ * β * t / m) ^ 2) := by
  rw [gaussianBeta_eq_re_im]; set u : ℝ := ħ * β * t / m
  rw [show (β : ℂ) * ((1 - Complex.I * (u : ℂ)) / ((1 + u ^ 2 : ℝ) : ℂ)) =
      ((β / (1 + u ^ 2) : ℝ) : ℂ) - Complex.I * ((β * u / (1 + u ^ 2) : ℝ) : ℂ) by
      push_cast; ring,
    Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re]; ring

/-- Positivity of `(gaussianBeta ħ m β t).re` for `0 < β`. -/
theorem gaussianBeta_re_pos (ħ m : ℝ) {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    0 < (gaussianBeta ħ m β t).re := by
  rw [gaussianBeta_re]; exact div_pos hβ (by positivity)

/-- Squared modulus of `gaussianBeta`. -/
theorem norm_sq_gaussianBeta (ħ m β t : ℝ) :
    ‖gaussianBeta ħ m β t‖ ^ 2 = β ^ 2 / (1 + (ħ * β * t / m) ^ 2) := by
  rw [gaussianBeta_def, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  congr 1; rw [← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply, sq]

/-- Time-evolved Gaussian wave packet `\eqref{Psit2}` using the principal complex power
`(1 + i ħ β t / m)^{-(ν + 1/2)}` on the right half-plane. -/
def gaussianWavePacketEvolved (ν ħ m β t x : ℝ) : ℂ :=
  ((Real.sqrt (β ^ (ν + 1 / 2) / Real.Gamma (ν + 1 / 2)) : ℝ) : ℂ) *
    (1 + Complex.I * ((ħ * β * t / m : ℝ) : ℂ)) ^ (-(ν + 1 / 2 : ℂ)) *
    Complex.exp (-gaussianBeta ħ m β t * (x : ℂ) ^ 2 / 2)

/-- Definitional unfolding of `gaussianWavePacketEvolved`. -/
theorem gaussianWavePacketEvolved_def (ν ħ m β t : ℝ) :
    gaussianWavePacketEvolved ν ħ m β t = fun x : ℝ ↦
      ((Real.sqrt (β ^ (ν + 1 / 2) / Real.Gamma (ν + 1 / 2)) : ℝ) : ℂ) *
        (1 + Complex.I * ((ħ * β * t / m : ℝ) : ℂ)) ^ (-(ν + 1 / 2 : ℂ)) *
        Complex.exp (-gaussianBeta ħ m β t * (x : ℂ) ^ 2 / 2) := by rfl

/-- Pointwise evaluation of `gaussianWavePacketEvolved`. -/
@[simp] theorem gaussianWavePacketEvolved_apply (ν ħ m β t x : ℝ) :
    gaussianWavePacketEvolved ν ħ m β t x =
      ((Real.sqrt (β ^ (ν + 1 / 2) / Real.Gamma (ν + 1 / 2)) : ℝ) : ℂ) *
        (1 + Complex.I * ((ħ * β * t / m : ℝ) : ℂ)) ^ (-(ν + 1 / 2 : ℂ)) *
        Complex.exp (-gaussianBeta ħ m β t * (x : ℂ) ^ 2 / 2) := by rfl

/-- At `t = 0`, `gaussianWavePacketEvolved` recovers `gaussianWavePacket`. -/
theorem gaussianWavePacketEvolved_zero (ν ħ m β x : ℝ) :
    gaussianWavePacketEvolved ν ħ m β 0 x = gaussianWavePacket ν β x := by
  simp [gaussianWavePacketEvolved_apply, gaussianWavePacket_apply]

/-- `gaussianWavePacketEvolved ν ħ m β t` belongs to `L²(dunklMeasure ν)`. -/
theorem memLp_gaussianWavePacketEvolved {ν β : ℝ} (hν : -1 / 2 < ν) (hβ : 0 < β) (ħ m t : ℝ) :
    MemLp (gaussianWavePacketEvolved ν ħ m β t) 2 (dunklMeasure ν) := by
  rw [gaussianWavePacketEvolved_def]
  exact (memLp_cexp_neg_half_mul_sq hν (gaussianBeta_re_pos ħ m hβ t)).const_mul _

/-- Helper: principal power of `gaussianBeta`. -/
private lemma gaussianBeta_cpow (ν ħ m : ℝ) {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    gaussianBeta ħ m β t ^ ((ν : ℂ) + 1 / 2) =
      ((β ^ (ν + 1 / 2) : ℝ) : ℂ) *
        (1 + Complex.I * ((ħ * β * t / m : ℝ) : ℂ)) ^ (-(ν + 1 / 2 : ℂ)) := by
  set w : ℂ := 1 + Complex.I * ((ħ * β * t / m : ℝ) : ℂ)
  have hw_re : 0 < w.re := by simp [w]
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw_re
  have hβ0 : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hw_arg : w.arg ≠ Real.pi :=
    (Complex.mem_slitPlane_iff_arg.mp (Complex.mem_slitPlane_iff.mpr (Or.inl hw_re))).1
  have hlog : Complex.log ((β : ℂ) * w⁻¹) = Complex.log (β : ℂ) + Complex.log w⁻¹ := by
    apply Complex.log_mul hβ0 (inv_ne_zero hw0)
    rw [Complex.arg_ofReal_of_nonneg hβ.le, zero_add]
    exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  rw [gaussianBeta_def, div_eq_mul_inv,
    Complex.cpow_def_of_ne_zero (mul_ne_zero hβ0 (inv_ne_zero hw0)), hlog, add_mul,
    Complex.exp_add, ← Complex.cpow_def_of_ne_zero hβ0,
    ← Complex.cpow_def_of_ne_zero (inv_ne_zero hw0),
    Complex.inv_cpow w _ hw_arg, ← Complex.cpow_neg,
    show ((ν : ℂ) + 1 / 2) = ((ν + 1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow hβ.le]

/-- Helper: algebraic identity for the Gaussian spectral phase product. -/
private lemma gaussianSpectral_mul_dunklFreePhase (ν ħ m : ℝ) {β : ℝ} (hβ : 0 < β) (t k : ℝ) :
    gaussianSpectral ν β k * dunklFreePhase ħ m t k =
      (((Real.sqrt (Real.Gamma (ν + 1 / 2) * β ^ (ν + 1 / 2)))⁻¹ : ℝ) : ℂ) *
        Complex.exp (-((k : ℂ) ^ 2) / (2 * gaussianBeta ħ m β t)) := by
  rw [gaussianSpectral_apply, dunklFreePhase_apply, mul_assoc, ← Complex.exp_add]
  congr 2; rw [gaussianBeta_def]
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hw : (1 : ℂ) + Complex.I * ((ħ * β * t / m : ℝ) : ℂ) ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this
  by_cases hm : m = 0
  · subst hm; simp
  · have hmc : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
    push_cast; field_simp [hβc, hw, hmc]; ring

/-- Spectral integral representation of the time-evolved Gaussian wave packet (`\eqref{Psit}`). -/
theorem gaussianWavePacketEvolved_eq_dunklInvIntegral {ν β : ℝ} (hν : -1 / 2 < ν) (hβ : 0 < β)
    (ħ m t x : ℝ) :
    dunklInvIntegral ν (fun k ↦ gaussianSpectral ν β k * dunklFreePhase ħ m t k) x =
      gaussianWavePacketEvolved ν ħ m β t x := by
  have hfn : (fun k ↦ gaussianSpectral ν β k * dunklFreePhase ħ m t k) =
      (((Real.sqrt (Real.Gamma (ν + 1 / 2) * β ^ (ν + 1 / 2)))⁻¹ : ℝ) : ℂ) •
        fun k : ℝ ↦ Complex.exp (-((k : ℂ) ^ 2) / (2 * gaussianBeta ħ m β t)) :=
    funext fun k ↦ gaussianSpectral_mul_dunklFreePhase ν ħ m hβ t k
  rw [hfn, dunklInvIntegral_eq_dunklIntegral_neg, dunklIntegral_smul,
    ← dunklInvIntegral_eq_dunklIntegral_neg,
    dunklInvIntegral_cexp_neg_half_div_sq hν (gaussianBeta_re_pos ħ m hβ t) x,
    gaussianBeta_cpow ν ħ m hβ t, gaussianWavePacketEvolved_apply, ← mul_assoc, ← mul_assoc]
  congr 2; rw [← Complex.ofReal_mul, inv_sqrt_mul_rpow_eq hν hβ]

/-- Exact `L²` time evolution of the Gaussian wave packet (`\eqref{Psit}`, `\eqref{Psit2}`). -/
theorem dunklFreeEvolution_gaussianWavePacket {ν β : ℝ} (hν : -1 / 2 < ν) (hβ : 0 < β)
    (ħ m t : ℝ) :
    dunklFreeEvolution ν hν ħ m t ((memLp_gaussianWavePacket hν hβ).toLp _) =
      (memLp_gaussianWavePacketEvolved hν hβ ħ m t).toLp _ := by
  have hβt := gaussianBeta_re_pos ħ m hβ t
  let c : ℂ := (((Real.sqrt (Real.Gamma (ν + 1 / 2) * β ^ (ν + 1 / 2)))⁻¹ : ℝ) : ℂ)
  have hD : dunklTransform ν hν ((memLp_gaussianWavePacket hν hβ).toLp _) =
      (memLp_gaussianSpectral hν hβ).toLp _ := by
    rw [← dunklTransform_symm_gaussianSpectral hν hβ, (dunklTransform ν hν).apply_symm_apply]
  have hphase : dunklFreePhaseMul ν ħ m t ((memLp_gaussianSpectral hν hβ).toLp _) =
      c • (memLp_cexp_neg_half_div_sq hν hβt).toLp _ := by
    ext
    filter_upwards [dunklFreePhaseMul_coeFn_ae ν ħ m t ((memLp_gaussianSpectral hν hβ).toLp _),
      (memLp_gaussianSpectral hν hβ).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_cexp_neg_half_div_sq hν hβt).toLp _),
      (memLp_cexp_neg_half_div_sq hν hβt).coeFn_toLp] with k h1 h2 h3 h4
    rw [h1, h2, h3, Pi.smul_apply, smul_eq_mul, h4, mul_comm,
      gaussianSpectral_mul_dunklFreePhase ν ħ m hβ t k]
  rw [dunklFreeEvolution_apply, hD, hphase, map_smul,
    dunklTransform_symm_cexp_neg_half_div_sq hν hβt, smul_smul, gaussianBeta_cpow ν ħ m hβ t,
    ← mul_assoc,
    show c * ((β ^ (ν + 1 / 2) : ℝ) : ℂ) =
      ((Real.sqrt (β ^ (ν + 1 / 2) / Real.Gamma (ν + 1 / 2)) : ℝ) : ℂ) by
      rw [← Complex.ofReal_mul, inv_sqrt_mul_rpow_eq hν hβ]]
  ext
  filter_upwards [Lp.coeFn_smul
      (((Real.sqrt (β ^ (ν + 1 / 2) / Real.Gamma (ν + 1 / 2)) : ℝ) : ℂ) *
        (1 + Complex.I * ((ħ * β * t / m : ℝ) : ℂ)) ^ (-(ν + 1 / 2 : ℂ)))
      ((memLp_cexp_neg_half_mul_sq hν hβt).toLp _),
    (memLp_cexp_neg_half_mul_sq hν hβt).coeFn_toLp,
    (memLp_gaussianWavePacketEvolved hν hβ ħ m t).coeFn_toLp] with x h1 h2 h3
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3, gaussianWavePacketEvolved_apply]

/-- Almost-everywhere agreement of `dunklFreeEvolution` on the initial Gaussian wave packet with
`gaussianWavePacketEvolved`. -/
theorem dunklFreeEvolution_gaussianWavePacket_ae {ν β : ℝ} (hν : -1 / 2 < ν) (hβ : 0 < β)
    (ħ m t : ℝ) :
    ⇑(dunklFreeEvolution ν hν ħ m t ((memLp_gaussianWavePacket hν hβ).toLp _)) =ᵐ[dunklMeasure ν]
      gaussianWavePacketEvolved ν ħ m β t := by
  rw [dunklFreeEvolution_gaussianWavePacket hν hβ ħ m t]
  exact (memLp_gaussianWavePacketEvolved hν hβ ħ m t).coeFn_toLp

/-- Time derivative of `gaussianWavePacketEvolved`:
`∂_t Ψ(x, t) = [-(ν + 1/2) (i ħ β(t) / m) + i ħ β(t)^2 x^2 / (2 m)] Ψ(x, t)`. -/
theorem hasDerivAt_gaussianWavePacketEvolved_time (ν ħ m β t x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ gaussianWavePacketEvolved ν ħ m β s x)
      ((-(ν + 1 / 2 : ℂ) * (Complex.I * (ħ : ℂ) * gaussianBeta ħ m β t / (m : ℂ)) +
        Complex.I * (ħ : ℂ) * gaussianBeta ħ m β t ^ 2 * (x : ℂ) ^ 2 / (2 * (m : ℂ))) *
        gaussianWavePacketEvolved ν ħ m β t x) t := by
  set A : ℂ := ((Real.sqrt (β ^ (ν + 1 / 2) / Real.Gamma (ν + 1 / 2)) : ℝ) : ℂ)
  let w : ℝ → ℂ := fun s ↦ 1 + Complex.I * ((ħ * β * s / m : ℝ) : ℂ)
  have hw_re (s : ℝ) : 0 < (w s).re := by simp [w]
  have hw0 (s : ℝ) : w s ≠ 0 := fun h ↦ by have hr := hw_re s; rw [h] at hr; simp at hr
  have hdw : HasDerivAt w (Complex.I * ((ħ * β / m : ℝ) : ℂ)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ ħ * β * s / m) (ħ * β / m) t := by
      simpa [mul_one] using ((hasDerivAt_id t).const_mul (ħ * β)).div_const m
    simpa [w] using (h1.ofReal_comp.const_mul Complex.I).const_add (1 : ℂ)
  have hd_pow : HasDerivAt (fun s : ℝ ↦ (w s) ^ (-(ν + 1 / 2 : ℂ)))
      ((-(ν + 1 / 2 : ℂ)) * (w t) ^ (-(ν + 1 / 2 : ℂ) - 1) *
        (Complex.I * ((ħ * β / m : ℝ) : ℂ))) t := by
    have hcp : HasDerivAt (fun z : ℂ ↦ z ^ (-(ν + 1 / 2 : ℂ)))
        ((-(ν + 1 / 2 : ℂ)) * (w t) ^ (-(ν + 1 / 2 : ℂ) - 1)) (w t) := by
      simpa using (hasDerivAt_id (w t)).cpow_const (c := -(ν + 1 / 2 : ℂ))
        (Complex.mem_slitPlane_iff.mpr (Or.inl (hw_re t)))
    exact ((hcp.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hdw).congr_deriv
      (by simp [mul_comm])
  have hd_beta : HasDerivAt (fun s : ℝ ↦ gaussianBeta ħ m β s)
      (-(β : ℂ) * (Complex.I * ((ħ * β / m : ℝ) : ℂ)) / (w t) ^ 2) t :=
    (((hdw.inv (hw0 t)).const_mul (β : ℂ)).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      simp [gaussianBeta_def, w, div_eq_mul_inv])).congr_deriv (by ring)
  have hd_exp : HasDerivAt (fun s : ℝ ↦ Complex.exp (-gaussianBeta ħ m β s * (x : ℂ) ^ 2 / 2))
      (Complex.exp (-gaussianBeta ħ m β t * (x : ℂ) ^ 2 / 2) *
        (-(-(β : ℂ) * (Complex.I * ((ħ * β / m : ℝ) : ℂ)) / (w t) ^ 2) * (x : ℂ) ^ 2 / 2)) t :=
    (((hd_beta.neg.mul_const ((x : ℂ) ^ 2)).div_const 2).cexp.congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp)).congr_deriv (by simp only [Pi.neg_apply])
  have hprod := (hd_pow.mul hd_exp).const_mul A
  refine (hprod.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    simp [gaussianWavePacketEvolved_apply, A, w, mul_assoc])).congr_deriv ?_
  have hpow_split : (w t) ^ (-(ν + 1 / 2 : ℂ) - 1) = (w t) ^ (-(ν + 1 / 2 : ℂ)) / w t := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ (hw0 t), Complex.cpow_neg_one, ← div_eq_mul_inv]
  rw [hpow_split, gaussianWavePacketEvolved_apply]
  set E : ℂ := Complex.exp (-gaussianBeta ħ m β t * (x : ℂ) ^ 2 / 2)
  set P : ℂ := (w t) ^ (-(ν + 1 / 2 : ℂ))
  have hbt : gaussianBeta ħ m β t = (β : ℂ) / w t := rfl
  change A * (-(ν + 1 / 2 : ℂ) * (P / w t) * (Complex.I * ((ħ * β / m : ℝ) : ℂ)) * E +
    P * (E * (-(-(β : ℂ) * (Complex.I * ((ħ * β / m : ℝ) : ℂ)) / (w t) ^ 2) * (x : ℂ) ^ 2 / 2))) =
    (-(ν + 1 / 2 : ℂ) * (Complex.I * (ħ : ℂ) * gaussianBeta ħ m β t / (m : ℂ)) +
      Complex.I * (ħ : ℂ) * gaussianBeta ħ m β t ^ 2 * (x : ℂ) ^ 2 / (2 * (m : ℂ))) * (A * P * E)
  rw [hbt]
  by_cases hm : m = 0
  · subst hm; simp
  · have hmc : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
    push_cast; field_simp [hw0 t, hmc]

/-- Helper: real spatial derivative of `gaussianWavePacketEvolved`. -/
private lemma hasDerivAt_gaussianWavePacketEvolved_space (ν ħ m β t y : ℝ) :
    HasDerivAt (gaussianWavePacketEvolved ν ħ m β t)
      (-gaussianBeta ħ m β t * (y : ℂ) * gaussianWavePacketEvolved ν ħ m β t y) y := by
  set C : ℂ := ((Real.sqrt (β ^ (ν + 1 / 2) / Real.Gamma (ν + 1 / 2)) : ℝ) : ℂ) *
    (1 + Complex.I * ((ħ * β * t / m : ℝ) : ℂ)) ^ (-(ν + 1 / 2 : ℂ))
  have hsq : HasDerivAt (fun z : ℝ ↦ (z : ℂ) ^ 2) (2 * (y : ℂ)) y :=
    ((((hasDerivAt_id y).pow 2).ofReal_comp).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by simp)).congr_deriv (by simp)
  have h1 : HasDerivAt (fun z : ℝ ↦ -gaussianBeta ħ m β t * (z : ℂ) ^ 2 / 2)
      (-gaussianBeta ħ m β t * (y : ℂ)) y :=
    ((hsq.const_mul (-gaussianBeta ħ m β t)).div_const 2).congr_deriv (by ring)
  exact ((h1.cexp.const_mul C).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
    rw [gaussianWavePacketEvolved_apply])).congr_deriv
      (by rw [gaussianWavePacketEvolved_apply]; ring)

/-- Spatial Dunkl derivative of `gaussianWavePacketEvolved`:
`D_x Ψ(x, t) = -β(t) x Ψ(x, t)` for all `x : ℝ`. -/
theorem dunklDeriv_gaussianWavePacketEvolved (ν ħ m β t x : ℝ) :
    dunklDeriv ν (gaussianWavePacketEvolved ν ħ m β t) x =
      -gaussianBeta ħ m β t * (x : ℂ) * gaussianWavePacketEvolved ν ħ m β t x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [dunklDeriv_zero, (hasDerivAt_gaussianWavePacketEvolved_space ν ħ m β t 0).deriv]; simp
  · rw [dunklDeriv_of_ne_zero _ _ hx,
      (hasDerivAt_gaussianWavePacketEvolved_space ν ħ m β t x).deriv,
      show gaussianWavePacketEvolved ν ħ m β t (-x) = gaussianWavePacketEvolved ν ħ m β t x by
        simp [gaussianWavePacketEvolved_apply],
      sub_self, mul_zero, add_zero]

/-- Second spatial Dunkl derivative of `gaussianWavePacketEvolved`:
`D_x^2 Ψ(x, t) = [β(t)^2 x^2 - (2ν + 1) β(t)] Ψ(x, t)` for all `x : ℝ`. -/
theorem dunklDeriv_dunklDeriv_gaussianWavePacketEvolved (ν ħ m β t x : ℝ) :
    dunklDeriv ν (dunklDeriv ν (gaussianWavePacketEvolved ν ħ m β t)) x =
      (gaussianBeta ħ m β t ^ 2 * (x : ℂ) ^ 2 - (2 * (ν : ℂ) + 1) * gaussianBeta ħ m β t) *
        gaussianWavePacketEvolved ν ħ m β t x := by
  rw [show dunklDeriv ν (gaussianWavePacketEvolved ν ħ m β t) =
      fun y : ℝ ↦ -gaussianBeta ħ m β t * (y : ℂ) * gaussianWavePacketEvolved ν ħ m β t y from
      funext (dunklDeriv_gaussianWavePacketEvolved ν ħ m β t)]
  have hd_g (y : ℝ) : HasDerivAt
      (fun z : ℝ ↦ -gaussianBeta ħ m β t * (z : ℂ) * gaussianWavePacketEvolved ν ħ m β t z)
      ((-gaussianBeta ħ m β t + gaussianBeta ħ m β t ^ 2 * (y : ℂ) ^ 2) *
        gaussianWavePacketEvolved ν ħ m β t y) y := by
    have hlin : HasDerivAt (fun z : ℝ ↦ -gaussianBeta ħ m β t * (z : ℂ))
        (-gaussianBeta ħ m β t) y := by
      simpa using ((hasDerivAt_id y).ofReal_comp).const_mul (-gaussianBeta ħ m β t)
    exact (hlin.mul (hasDerivAt_gaussianWavePacketEvolved_space ν ħ m β t y)).congr_deriv (by ring)
  rcases eq_or_ne x 0 with rfl | hx
  · rw [dunklDeriv_zero, (hd_g 0).deriv]; push_cast; ring
  · rw [dunklDeriv_of_ne_zero _ _ hx, (hd_g x).deriv,
      show gaussianWavePacketEvolved ν ħ m β t (-x) = gaussianWavePacketEvolved ν ħ m β t x by
        simp [gaussianWavePacketEvolved_apply]]
    have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    push_cast; field_simp [hxc]; ring

/-- Free Wigner-Dunkl time-dependent Schrödinger PDE for `gaussianWavePacketEvolved`:
`i ħ ∂_t Ψ(x, t) = H_ν Ψ(x, t)` for all `x, t : ℝ`. -/
theorem schrodinger_pde_gaussianWavePacketEvolved (ν ħ m β t x : ℝ) :
    Complex.I * (ħ : ℂ) * deriv (fun s : ℝ ↦ gaussianWavePacketEvolved ν ħ m β s x) t =
      dunklFreeHamExpr ħ m ν (gaussianWavePacketEvolved ν ħ m β t) x := by
  rw [(hasDerivAt_gaussianWavePacketEvolved_time ν ħ m β t x).deriv,
    dunklFreeHamExpr_apply, dunklDeriv_dunklDeriv_gaussianWavePacketEvolved]
  by_cases hm : m = 0
  · subst hm; simp
  · have hmc : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
    push_cast; field_simp [hmc]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    set b : ℂ := gaussianBeta ħ m β t
    set p : ℂ := gaussianWavePacketEvolved ν ħ m β t x
    linear_combination (ħ : ℂ) ^ 2 * b * (-(2 * (ν : ℂ) + 1) + b * (x : ℂ) ^ 2) * p * hI2

/-- Probability density of the time-evolved Gaussian wave packet (`\eqref{Psi2}`). -/
theorem norm_sq_gaussianWavePacketEvolved {ν β : ℝ} (hν : -1 / 2 < ν) (hβ : 0 < β)
    (ħ m t x : ℝ) :
    ‖gaussianWavePacketEvolved ν ħ m β t x‖ ^ 2 =
      (Real.Gamma (ν + 1 / 2))⁻¹ *
        (β / (1 + (ħ * β * t / m) ^ 2)) ^ (ν + 1 / 2) *
        Real.exp (-(β * x ^ 2 / (1 + (ħ * β * t / m) ^ 2))) := by
  set u : ℝ := ħ * β * t / m
  set w : ℂ := 1 + Complex.I * (u : ℂ)
  have hG : 0 < Real.Gamma (ν + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hB : 0 < β ^ (ν + 1 / 2) := Real.rpow_pos_of_pos hβ _
  have hu2 : 0 < 1 + u ^ 2 := by positivity
  have hw_norm : ‖w‖ = Real.sqrt (1 + u ^ 2) := by
    rw [Complex.norm_def]; congr 1; simp [w, Complex.normSq_apply, sq]
  have hw0 : w ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [w] at this
  have hpow_norm : ‖w ^ (-(ν + 1 / 2 : ℂ))‖ ^ 2 = (1 + u ^ 2) ^ (-(ν + 1 / 2)) := by
    have hnorm : ‖w ^ (-(ν + 1 / 2 : ℂ))‖ = ‖w‖ ^ (-(ν + 1 / 2)) := by
      rw [Complex.cpow_def_of_ne_zero hw0, Complex.norm_exp,
        show (Complex.log w * (-(ν + 1 / 2 : ℂ))).re = Real.log ‖w‖ * (-(ν + 1 / 2)) by
          rw [show (-(ν + 1 / 2 : ℂ)) = ((-(ν + 1 / 2) : ℝ) : ℂ) by push_cast; rfl,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
            Complex.log_re],
        Real.rpow_def_of_pos (norm_pos_iff.mpr hw0)]
    rw [hnorm, hw_norm, Real.sqrt_eq_rpow, ← Real.rpow_mul hu2.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hu2.le]
    congr 1; ring
  have hexp_norm : ‖Complex.exp (-gaussianBeta ħ m β t * (x : ℂ) ^ 2 / 2)‖ ^ 2 =
      Real.exp (-(β * x ^ 2 / (1 + u ^ 2))) := by
    have hre : (-gaussianBeta ħ m β t * (x : ℂ) ^ 2 / 2).re =
        -(gaussianBeta ħ m β t).re * x ^ 2 / 2 := by
      rw [show (x : ℂ) ^ 2 = ((x ^ 2 : ℝ) : ℂ) by push_cast; rfl,
        show -gaussianBeta ħ m β t * ((x ^ 2 : ℝ) : ℂ) / 2 =
          (-gaussianBeta ħ m β t) * (((x ^ 2 / 2 : ℝ) : ℂ)) by push_cast; ring,
        Complex.re_mul_ofReal, Complex.neg_re]; ring
    rw [Complex.norm_exp, sq (Real.exp _), ← Real.exp_add, hre, gaussianBeta_re]
    congr 1; ring
  rw [gaussianWavePacketEvolved_apply, norm_mul, norm_mul, mul_pow, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (div_pos hB hG).le, hpow_norm, hexp_norm,
    Real.div_rpow hβ.le hu2.le, Real.rpow_neg hu2.le]
  ring

/-- Unit probability normalization `∫ |Ψ(x, t)|^2 |x|^{2ν} dx = 1` for all `t : ℝ`. -/
theorem integral_norm_sq_gaussianWavePacketEvolved {ν β : ℝ} (hν : -1 / 2 < ν) (hβ : 0 < β)
    (ħ m t : ℝ) :
    ∫ x : ℝ, ‖gaussianWavePacketEvolved ν ħ m β t x‖ ^ 2 ∂(dunklMeasure ν) = 1 := by
  set a : ℝ := β / (1 + (ħ * β * t / m) ^ 2)
  have ha : 0 < a := div_pos hβ (by positivity)
  have hG : Real.Gamma (ν + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have ha_pow : a ^ (ν + 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  have hcongr : (fun x : ℝ ↦ ‖gaussianWavePacketEvolved ν ħ m β t x‖ ^ 2) =
      fun x : ℝ ↦ ((Real.Gamma (ν + 1 / 2))⁻¹ * a ^ (ν + 1 / 2)) * Real.exp (-a * x ^ 2) := by
    ext x; rw [norm_sq_gaussianWavePacketEvolved hν hβ]; congr 2; simp only [a]; ring
  rw [hcongr, integral_const_mul, integral_exp_neg_mul_sq_dunkl hν ha, Real.rpow_neg ha.le]
  calc _ = ((Real.Gamma (ν + 1 / 2))⁻¹ * Real.Gamma (ν + 1 / 2)) *
        (a ^ (ν + 1 / 2) * (a ^ (ν + 1 / 2))⁻¹) := by ring
    _ = 1 := by rw [inv_mul_cancel₀ hG, mul_inv_cancel₀ ha_pow, mul_one]

end EvolvedGaussian

/-! ### 5. Variances, Rösler–Voit Uncertainty Relation & Erratum #3
(`\eqref{Deltaxk}`, `\eqref{Uncertain}`) -/

section VariancesAndUncertainty

/-- Mean position vanishes for the evolved Gaussian wave packet: `⟨x⟩_t = 0`. -/
theorem gaussianPositionMean_eq_zero (ν ħ m β t : ℝ) :
    ∫ x : ℝ, x * ‖gaussianWavePacketEvolved ν ħ m β t x‖ ^ 2 ∂(dunklMeasure ν) = 0 :=
  integral_dunklMeasure_of_isOddFun ν ((isOddFun_def _).mpr fun x ↦ by
    simp [gaussianWavePacketEvolved_apply])

/-- Exact position variance of the evolved Gaussian wave packet (corrected `\eqref{Deltaxk}`):
`(Δx)^2 = (2ν + 1) (1 + (ħ β t / m)^2) / (2 β)`. -/
theorem gaussianPositionVariance_eq {ν β : ℝ} (hν : -1 / 2 < ν) (hβ : 0 < β) (ħ m t : ℝ) :
    ∫ x : ℝ, x ^ 2 * ‖gaussianWavePacketEvolved ν ħ m β t x‖ ^ 2 ∂(dunklMeasure ν) =
      (2 * ν + 1) * (1 + (ħ * β * t / m) ^ 2) / (2 * β) := by
  set a : ℝ := β / (1 + (ħ * β * t / m) ^ 2)
  have ha : 0 < a := div_pos hβ (by positivity)
  have hG : Real.Gamma (ν + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have ha_pow : a ^ (ν + 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  have hcongr : (fun x : ℝ ↦ x ^ 2 * ‖gaussianWavePacketEvolved ν ħ m β t x‖ ^ 2) =
      fun x : ℝ ↦ ((Real.Gamma (ν + 1 / 2))⁻¹ * a ^ (ν + 1 / 2)) *
        (x ^ 2 * Real.exp (-a * x ^ 2)) := by
    ext x; rw [norm_sq_gaussianWavePacketEvolved hν hβ]
    rw [show -(β * x ^ 2 / (1 + (ħ * β * t / m) ^ 2)) = -a * x ^ 2 by simp only [a]; ring]; ring
  rw [hcongr, integral_const_mul, integral_sq_mul_exp_neg_mul_sq_dunkl hν ha, Real.rpow_neg ha.le]
  have hcancel : (Real.Gamma (ν + 1 / 2))⁻¹ * a ^ (ν + 1 / 2) *
      ((2 * ν + 1) / (2 * a) * ((a ^ (ν + 1 / 2))⁻¹ * Real.Gamma (ν + 1 / 2))) =
      (2 * ν + 1) / (2 * a) := by
    calc _ = ((Real.Gamma (ν + 1 / 2))⁻¹ * Real.Gamma (ν + 1 / 2)) *
            (a ^ (ν + 1 / 2) * (a ^ (ν + 1 / 2))⁻¹) * ((2 * ν + 1) / (2 * a)) := by ring
      _ = (2 * ν + 1) / (2 * a) := by rw [inv_mul_cancel₀ hG, mul_inv_cancel₀ ha_pow]; ring
  rw [hcancel]; simp only [a]; field_simp [hβ.ne']

/-- Mean wave number vanishes for `gaussianSpectral`: `⟨k⟩ = 0`. -/
theorem gaussianWaveNumberMean_eq_zero (ν β : ℝ) :
    ∫ k : ℝ, k * ‖gaussianSpectral ν β k‖ ^ 2 ∂(dunklMeasure ν) = 0 :=
  integral_dunklMeasure_of_isOddFun ν ((isOddFun_def _).mpr fun k ↦ by
    simp [gaussianSpectral_apply])

/-- Position-space mean momentum vanishes for the evolved Gaussian wave packet: `⟨P⟩_t = 0`. -/
theorem gaussianMomentumMean_eq_zero (ν ħ m β t : ℝ) :
    ∫ x : ℝ, starRingEnd ℂ (gaussianWavePacketEvolved ν ħ m β t x) *
        dunklMomentum ħ ν (gaussianWavePacketEvolved ν ħ m β t) x ∂(dunklMeasure ν) = 0 := by
  refine integral_dunklMeasure_of_isOddFun ν ((isOddFun_def _).mpr fun x ↦ ?_)
  rw [dunklMomentum_apply, dunklMomentum_apply, dunklDeriv_gaussianWavePacketEvolved,
    dunklDeriv_gaussianWavePacketEvolved,
    show gaussianWavePacketEvolved ν ħ m β t (-x) = gaussianWavePacketEvolved ν ħ m β t x by
      simp [gaussianWavePacketEvolved_apply]]
  push_cast; ring

/-- Exact wave-number variance of `gaussianSpectral` (corrected `\eqref{Deltaxk}`):
`(Δk)^2 = (2ν + 1) β / 2`. -/
theorem gaussianWaveNumberVariance_eq {ν β : ℝ} (hν : -1 / 2 < ν) (hβ : 0 < β) :
    ∫ k : ℝ, k ^ 2 * ‖gaussianSpectral ν β k‖ ^ 2 ∂(dunklMeasure ν) =
      (2 * ν + 1) * β / 2 := by
  have hG : Real.Gamma (ν + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hB : β ^ (ν + 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos hβ _).ne'
  have hcongr : (fun k : ℝ ↦ k ^ 2 * ‖gaussianSpectral ν β k‖ ^ 2) =
      fun k : ℝ ↦ (Real.Gamma (ν + 1 / 2) * β ^ (ν + 1 / 2))⁻¹ *
        (k ^ 2 * Real.exp (-β⁻¹ * k ^ 2)) := by
    ext k; rw [norm_sq_gaussianSpectral hν hβ]; ring
  rw [hcongr, integral_const_mul, integral_sq_mul_exp_neg_mul_sq_dunkl hν (inv_pos.mpr hβ),
    Real.inv_rpow hβ.le, Real.rpow_neg hβ.le, inv_inv, mul_inv]
  calc _ = ((Real.Gamma (ν + 1 / 2))⁻¹ * Real.Gamma (ν + 1 / 2)) *
        ((β ^ (ν + 1 / 2))⁻¹ * β ^ (ν + 1 / 2)) * ((2 * ν + 1) / (2 * β⁻¹)) := by ring
    _ = (2 * ν + 1) / (2 * β⁻¹) := by rw [inv_mul_cancel₀ hG, inv_mul_cancel₀ hB]; ring
    _ = (2 * ν + 1) * β / 2 := by field_simp [hβ.ne']

/-- Squared `L²` norm of `P Ψ(·, t)` equals `ħ^2 (2ν + 1) β / 2`, independent of `t`. -/
theorem gaussianMomentumNormSq_eq {ν β : ℝ} (hν : -1 / 2 < ν) (hβ : 0 < β) (ħ m t : ℝ) :
    ∫ x : ℝ, ‖dunklMomentum ħ ν (gaussianWavePacketEvolved ν ħ m β t) x‖ ^ 2
        ∂(dunklMeasure ν) = ħ ^ 2 * (2 * ν + 1) * β / 2 := by
  have hcongr : (fun x : ℝ ↦ ‖dunklMomentum ħ ν (gaussianWavePacketEvolved ν ħ m β t) x‖ ^ 2) =
      fun x : ℝ ↦ (ħ ^ 2 * ‖gaussianBeta ħ m β t‖ ^ 2) *
        (x ^ 2 * ‖gaussianWavePacketEvolved ν ħ m β t x‖ ^ 2) := by
    ext x
    rw [dunklMomentum_apply, dunklDeriv_gaussianWavePacketEvolved, norm_mul, norm_mul, norm_mul,
      norm_div, Complex.norm_real, Complex.norm_I, div_one, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, mul_pow, sq_abs, sq_abs]; ring
  rw [hcongr, integral_const_mul, gaussianPositionVariance_eq hν hβ, norm_sq_gaussianBeta]
  have hu2 : (1 + (ħ * β * t / m) ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp [hβ.ne', hu2]

/-- Position-space momentum variance `⟨Ψ(·, t), P^2 Ψ(·, t)⟩ = ħ^2 (2ν + 1) β / 2`
(corrected `\eqref{Deltaxk}`). -/
theorem gaussianMomentumVariance_eq {ν β : ℝ} (hν : -1 / 2 < ν) (hβ : 0 < β) (ħ m t : ℝ) :
    ∫ x : ℝ, starRingEnd ℂ (gaussianWavePacketEvolved ν ħ m β t x) *
        dunklMomentum ħ ν (dunklMomentum ħ ν (gaussianWavePacketEvolved ν ħ m β t)) x
        ∂(dunklMeasure ν) = ((ħ ^ 2 * (2 * ν + 1) * β / 2 : ℝ) : ℂ) := by
  have hP2 (x : ℝ) : dunklMomentum ħ ν (dunklMomentum ħ ν (gaussianWavePacketEvolved ν ħ m β t)) x =
      -((ħ : ℂ) ^ 2) * dunklDeriv ν (dunklDeriv ν (gaussianWavePacketEvolved ν ħ m β t)) x := by
    rw [dunklMomentum_apply, dunklMomentum_def,
      show (fun y ↦ ((ħ : ℂ) / Complex.I) * dunklDeriv ν (gaussianWavePacketEvolved ν ħ m β t) y) =
        ((ħ : ℂ) / Complex.I) • dunklDeriv ν (gaussianWavePacketEvolved ν ħ m β t) from rfl,
      dunklDeriv_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_div_comm,
      ← sq, ← sq, Complex.I_sq, div_neg, div_one, neg_mul]
  have hintegrand : (fun x : ℝ ↦ starRingEnd ℂ (gaussianWavePacketEvolved ν ħ m β t x) *
      dunklMomentum ħ ν (dunklMomentum ħ ν (gaussianWavePacketEvolved ν ħ m β t)) x) =
      fun x : ℝ ↦
        (-((ħ : ℂ) ^ 2) * gaussianBeta ħ m β t ^ 2) *
          ((x ^ 2 * ‖gaussianWavePacketEvolved ν ħ m β t x‖ ^ 2 : ℝ) : ℂ) +
        (((ħ : ℂ) ^ 2) * (2 * (ν : ℂ) + 1) * gaussianBeta ħ m β t) *
          ((‖gaussianWavePacketEvolved ν ħ m β t x‖ ^ 2 : ℝ) : ℂ) := by
    ext x; rw [hP2, dunklDeriv_dunklDeriv_gaussianWavePacketEvolved]
    have hconj : starRingEnd ℂ (gaussianWavePacketEvolved ν ħ m β t x) *
        gaussianWavePacketEvolved ν ħ m β t x =
        ((‖gaussianWavePacketEvolved ν ħ m β t x‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    calc _ = (-((ħ : ℂ) ^ 2) * (gaussianBeta ħ m β t ^ 2 * (x : ℂ) ^ 2 -
              (2 * (ν : ℂ) + 1) * gaussianBeta ħ m β t)) *
            (starRingEnd ℂ (gaussianWavePacketEvolved ν ħ m β t x) *
              gaussianWavePacketEvolved ν ħ m β t x) := by ring
      _ = _ := by rw [hconj]; push_cast; ring
  set a : ℝ := β / (1 + (ħ * β * t / m) ^ 2)
  have ha : 0 < a := div_pos hβ (by positivity)
  have hInt1 : Integrable (fun x : ℝ ↦
      ((x ^ 2 * ‖gaussianWavePacketEvolved ν ħ m β t x‖ ^ 2 : ℝ) : ℂ)) (dunklMeasure ν) := by
    have hEq : (fun x : ℝ ↦ x ^ 2 * ‖gaussianWavePacketEvolved ν ħ m β t x‖ ^ 2) =
        fun x : ℝ ↦ ((Real.Gamma (ν + 1 / 2))⁻¹ * a ^ (ν + 1 / 2)) *
          (x ^ 2 * Real.exp (-a * x ^ 2)) := by
      ext x; rw [norm_sq_gaussianWavePacketEvolved hν hβ]
      rw [show -(β * x ^ 2 / (1 + (ħ * β * t / m) ^ 2)) = -a * x ^ 2 by simp only [a]; ring]; ring
    exact (hEq ▸ (integrable_sq_mul_exp_neg_mul_sq_dunkl hν ha).const_mul _).ofReal
  have hInt2 : Integrable (fun x : ℝ ↦
      ((‖gaussianWavePacketEvolved ν ħ m β t x‖ ^ 2 : ℝ) : ℂ)) (dunklMeasure ν) := by
    have hEq : (fun x : ℝ ↦ ‖gaussianWavePacketEvolved ν ħ m β t x‖ ^ 2) =
        fun x : ℝ ↦ ((Real.Gamma (ν + 1 / 2))⁻¹ * a ^ (ν + 1 / 2)) * Real.exp (-a * x ^ 2) := by
      ext x; rw [norm_sq_gaussianWavePacketEvolved hν hβ]; congr 2; simp only [a]; ring
    exact (hEq ▸ (integrable_exp_neg_mul_sq_dunkl hν ha).const_mul _).ofReal
  rw [hintegrand, integral_add (hInt1.const_mul _) (hInt2.const_mul _),
    integral_const_mul, integral_const_mul, integral_complex_ofReal, integral_complex_ofReal,
    gaussianPositionVariance_eq hν hβ, integral_norm_sq_gaussianWavePacketEvolved hν hβ,
    gaussianBeta_def]
  set u : ℝ := ħ * β * t / m
  have hw : (1 : ℂ) + Complex.I * (u : ℂ) ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  push_cast; field_simp [hw, hβc]
  ring_nf; simp [Complex.I_sq]; ring

/-- Exact uncertainty product for the evolved Gaussian wave packet (corrected `\eqref{Uncertain}`):
`(Δx)^2 (ΔP)^2 = ħ^2 (ν + 1/2)^2 (1 + (ħ β t / m)^2)`. -/
theorem gaussianUncertaintyProduct_eq {ν β : ℝ} (hν : -1 / 2 < ν) (hβ : 0 < β) (ħ m t : ℝ) :
    (∫ x : ℝ, x ^ 2 * ‖gaussianWavePacketEvolved ν ħ m β t x‖ ^ 2 ∂(dunklMeasure ν)) *
      (∫ x : ℝ, ‖dunklMomentum ħ ν (gaussianWavePacketEvolved ν ħ m β t) x‖ ^ 2
        ∂(dunklMeasure ν)) = ħ ^ 2 * (ν + 1 / 2) ^ 2 * (1 + (ħ * β * t / m) ^ 2) := by
  rw [gaussianPositionVariance_eq hν hβ, gaussianMomentumNormSq_eq hν hβ]
  field_simp [hβ.ne']

/-- Spectral form of the exact Gaussian uncertainty product (corrected `\eqref{Uncertain}`). -/
theorem gaussianUncertaintyProduct_spectral_eq {ν β : ℝ} (hν : -1 / 2 < ν) (hβ : 0 < β)
    (ħ m t : ℝ) :
    (∫ x : ℝ, x ^ 2 * ‖gaussianWavePacketEvolved ν ħ m β t x‖ ^ 2 ∂(dunklMeasure ν)) *
      (ħ ^ 2 * ∫ k : ℝ, k ^ 2 * ‖gaussianSpectral ν β k‖ ^ 2 ∂(dunklMeasure ν)) =
      ħ ^ 2 * (ν + 1 / 2) ^ 2 * (1 + (ħ * β * t / m) ^ 2) := by
  rw [gaussianPositionVariance_eq hν hβ, gaussianWaveNumberVariance_eq hν hβ]
  field_simp [hβ.ne']

/-- Helper: Cauchy–Schwarz inequality for real integrals under any measure `μ`. -/
private lemma sq_integral_mul_le {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf : Integrable (fun x ↦ f x ^ 2) μ) (hg : Integrable (fun x ↦ g x ^ 2) μ)
    (hfg : Integrable (fun x ↦ f x * g x) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) := by
  set A := ∫ x, f x ^ 2 ∂μ; set B := ∫ x, f x * g x ∂μ; set C := ∫ x, g x ^ 2 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun x ↦ sq_nonneg (f x)
  have hquad (s : ℝ) : 0 ≤ s ^ 2 * A - 2 * s * B + C := by
    have h0 : 0 ≤ ∫ x, (s ^ 2 * f x ^ 2 - 2 * s * (f x * g x) + g x ^ 2) ∂μ :=
      integral_nonneg fun x ↦ show (0 : ℝ) ≤ s ^ 2 * f x ^ 2 - 2 * s * (f x * g x) + g x ^ 2 by
        nlinarith [sq_nonneg (s * f x - g x)]
    have hadd : ∫ x, (s ^ 2 * f x ^ 2 - 2 * s * (f x * g x) + g x ^ 2) ∂μ =
        (∫ x, (s ^ 2 * f x ^ 2 - 2 * s * (f x * g x)) ∂μ) + ∫ x, g x ^ 2 ∂μ :=
      integral_add ((hf.const_mul (s ^ 2)).sub (hfg.const_mul (2 * s))) hg
    have hsub : ∫ x, (s ^ 2 * f x ^ 2 - 2 * s * (f x * g x)) ∂μ =
        (∫ x, s ^ 2 * f x ^ 2 ∂μ) - ∫ x, 2 * s * (f x * g x) ∂μ :=
      integral_sub (hf.const_mul (s ^ 2)) (hfg.const_mul (2 * s))
    rw [hadd, hsub, integral_const_mul, integral_const_mul] at h0
    linarith
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · by_contra hlt; push Not at hlt
    have hB0 : B ≠ 0 := fun h ↦ by rw [h, ← hA0] at hlt; simp at hlt
    have h1 := hquad ((C + 1) / (2 * B))
    rw [← hA0, mul_zero, zero_sub] at h1
    have hsimp : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp [hB0]
    linarith
  · have h1 := hquad (B / A)
    have hsimp : (B / A) ^ 2 * A - 2 * (B / A) * B + C = (A * C - B ^ 2) / A := by
      field_simp [hApos.ne']; ring
    rw [hsimp, div_nonneg_iff] at h1
    rcases h1 with ⟨h2, _⟩ | ⟨_, h2⟩ <;> linarith

/-- Helper: for even `C¹` `ψ`, `dunklDeriv ν ψ = deriv ψ` everywhere on `ℝ`. -/
private lemma dunklDeriv_eq_deriv_of_isEvenFun (ν : ℝ) {ψ : ℝ → ℂ} (hψ : ContDiff ℝ 1 ψ)
    (heven : IsEvenFun ψ) (x : ℝ) : dunklDeriv ν ψ x = deriv ψ x := by
  have hev : ∀ y : ℝ, ψ (-y) = ψ y := (isEvenFun_def _).mp heven
  have hψ1 : Differentiable ℝ ψ := hψ.differentiable one_ne_zero
  rcases eq_or_ne x 0 with rfl | hx
  · have h0 : deriv ψ 0 = 0 := by
      have h2 := (hψ1 (-(0 : ℝ))).hasDerivAt.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
      rw [neg_zero, neg_one_smul] at h2
      have hcomp : HasDerivAt ψ (-deriv ψ 0) 0 :=
        h2.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (hev y).symm)
      have h2eq : (2 : ℂ) * deriv ψ 0 = 0 := by linear_combination hcomp.deriv
      exact (mul_eq_zero.mp h2eq).resolve_left two_ne_zero
    rw [dunklDeriv_zero, h0, mul_zero]
  · rw [dunklDeriv_of_ne_zero _ _ hx, hev x, sub_self, mul_zero, add_zero]

/-- General Rösler–Voit Heisenberg uncertainty bound for normalized even `C¹` states on
`L²(ℝ, |x|^{2ν} dx)`:
`(∫ x^2 |ψ(x)|^2 dμ_ν) (∫ |P ψ(x)|^2 dμ_ν) ≥ ħ^2 (ν + 1/2)^2`. -/
theorem roesler_voit_uncertainty_of_isEvenFun {ν : ℝ} (hν : -1 / 2 < ν) (ħ : ℝ)
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ 1 ψ) (heven : IsEvenFun ψ)
    (hnorm : ∫ x : ℝ, ‖ψ x‖ ^ 2 ∂(dunklMeasure ν) = 1)
    (hx2 : Integrable (fun x : ℝ ↦ x ^ 2 * ‖ψ x‖ ^ 2) (dunklMeasure ν))
    (hdp : Integrable (fun x : ℝ ↦ ‖dunklDeriv ν ψ x‖ ^ 2) (dunklMeasure ν)) :
    ħ ^ 2 * (ν + 1 / 2) ^ 2 ≤
      (∫ x : ℝ, x ^ 2 * ‖ψ x‖ ^ 2 ∂(dunklMeasure ν)) *
        (∫ x : ℝ, ‖dunklMomentum ħ ν ψ x‖ ^ 2 ∂(dunklMeasure ν)) := by
  have hev : ∀ y : ℝ, ψ (-y) = ψ y := (isEvenFun_def _).mp heven
  have h1 : Integrable (fun x : ℝ ↦ ‖ψ x‖ ^ 2) (dunklMeasure ν) := by
    by_contra h; rw [integral_undef h] at hnorm; norm_num at hnorm
  have hψ1 : Differentiable ℝ ψ := hψ.differentiable one_ne_zero
  have hderiv_even := dunklDeriv_eq_deriv_of_isEvenFun ν hψ heven
  have hdp' : Integrable (fun x : ℝ ↦ ‖deriv ψ x‖ ^ 2) (dunklMeasure ν) :=
    hdp.congr (ae_of_all _ fun x ↦ by simp [hderiv_even x])
  have hc_ψ : Continuous ψ := hψ.continuous
  have hc_dψ : Continuous (deriv ψ) := hψ.continuous_deriv le_rfl
  let F : ℝ → ℝ := fun x ↦ x ^ (2 * ν + 1) * ‖ψ x‖ ^ 2
  let F' : ℝ → ℝ := fun x ↦
    (2 * ν + 1) * (x ^ (2 * ν) * ‖ψ x‖ ^ 2) +
      2 * x ^ (2 * ν + 1) * (starRingEnd ℂ (ψ x) * deriv ψ x).re
  have hderiv_normSq (x : ℝ) :
      HasDerivAt (fun y : ℝ ↦ ‖ψ y‖ ^ 2) (2 * (starRingEnd ℂ (ψ x) * deriv ψ x).re) x := by
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hψ1 x).hasDerivAt
    have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hψ1 x).hasDerivAt
    refine (((hre.pow 2).add (him.pow 2)).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
      simp only [Pi.add_apply, Pi.pow_apply, Function.comp_apply, Complex.reCLM_apply,
        Complex.imCLM_apply]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring)).congr_deriv ?_
    simp [Complex.mul_re]; ring
  have hF_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt F (F' x) x := fun x hx ↦ by
    have hpow : HasDerivAt (fun y : ℝ ↦ y ^ (2 * ν + 1)) ((2 * ν + 1) * x ^ (2 * ν)) x := by
      simpa [add_sub_cancel_right] using
        Real.hasDerivAt_rpow_const (p := 2 * ν + 1) (Or.inl (mem_Ioi.mp hx).ne')
    exact (hpow.mul (hderiv_normSq x)).congr_deriv (by simp [F']; ring)
  have hF_cont : ContinuousWithinAt F (Set.Ici 0) 0 :=
    ((Real.continuous_rpow_const (by linarith : 0 ≤ 2 * ν + 1)).mul
      (hc_ψ.norm.pow 2)).continuousWithinAt
  have hF0 : F 0 = 0 := by simp [F, Real.zero_rpow (by linarith : 2 * ν + 1 ≠ 0)]
  have hIoi_1 : IntegrableOn (fun x : ℝ ↦ x ^ (2 * ν) * ‖ψ x‖ ^ 2) (Set.Ioi 0) :=
    ((integrable_dunklMeasure_iff ν _).mp h1).integrableOn.congr_fun
      (fun x hx ↦ by simp [abs_of_pos (mem_Ioi.mp hx)]) measurableSet_Ioi
  have hIoi_x2 : IntegrableOn (fun x : ℝ ↦ x ^ (2 * ν) * (x ^ 2 * ‖ψ x‖ ^ 2)) (Set.Ioi 0) :=
    ((integrable_dunklMeasure_iff ν _).mp hx2).integrableOn.congr_fun
      (fun x hx ↦ by simp [abs_of_pos (mem_Ioi.mp hx)]) measurableSet_Ioi
  have hIoi_dp : IntegrableOn (fun x : ℝ ↦ x ^ (2 * ν) * ‖deriv ψ x‖ ^ 2) (Set.Ioi 0) :=
    ((integrable_dunklMeasure_iff ν _).mp hdp').integrableOn.congr_fun
      (fun x hx ↦ by simp [abs_of_pos (mem_Ioi.mp hx)]) measurableSet_Ioi
  have hcross_Ioi : IntegrableOn (fun x : ℝ ↦
      2 * x ^ (2 * ν + 1) * (starRingEnd ℂ (ψ x) * deriv ψ x).re) (Set.Ioi 0) := by
    refine (hIoi_x2.add hIoi_dp).mono' ?_ ?_
    · exact ((continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith))).mul
        (Complex.continuous_re.comp ((Complex.continuous_conj.comp hc_ψ).mul
          hc_dψ))).aestronglyMeasurable.restrict
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hxpos : 0 < x := mem_Ioi.mp hx
      have hre_le : |(starRingEnd ℂ (ψ x) * deriv ψ x).re| ≤ ‖ψ x‖ * ‖deriv ψ x‖ :=
        (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])
      have hpow : x ^ (2 * ν + 1) = x ^ (2 * ν) * x := by
        rw [Real.rpow_add hxpos, Real.rpow_one]
      have ham : 2 * (x * ‖ψ x‖) * ‖deriv ψ x‖ ≤ x ^ 2 * ‖ψ x‖ ^ 2 + ‖deriv ψ x‖ ^ 2 := by
        nlinarith [sq_nonneg (x * ‖ψ x‖ - ‖deriv ψ x‖)]
      have hnonneg : 0 ≤ x ^ (2 * ν) := Real.rpow_nonneg hxpos.le _
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg (Real.rpow_nonneg hxpos.le _), hpow]
      calc 2 * (x ^ (2 * ν) * x) * |(starRingEnd ℂ (ψ x) * deriv ψ x).re|
          ≤ 2 * (x ^ (2 * ν) * x) * (‖ψ x‖ * ‖deriv ψ x‖) := by gcongr
        _ = x ^ (2 * ν) * (2 * (x * ‖ψ x‖) * ‖deriv ψ x‖) := by ring
        _ ≤ x ^ (2 * ν) * (x ^ 2 * ‖ψ x‖ ^ 2 + ‖deriv ψ x‖ ^ 2) := by gcongr
        _ = _ := by dsimp [Pi.add_apply]; ring
  have hF'_int : IntegrableOn F' (Set.Ioi 0) :=
    (hIoi_1.const_mul (2 * ν + 1)).add hcross_Ioi
  have hFL_ex : ∃ L : ℝ, Tendsto F atTop (𝓝 L) := by
    refine ⟨F 1 + ∫ x in Set.Ioi (1 : ℝ), F' x, ?_⟩
    have htend : Tendsto (fun b : ℝ ↦ F 1 + ∫ x in (1 : ℝ)..b, F' x) atTop
        (𝓝 (F 1 + ∫ x in Set.Ioi (1 : ℝ), F' x)) :=
      tendsto_const_nhds.add (MeasureTheory.intervalIntegral_tendsto_integral_Ioi 1
        (hF'_int.mono_set (Ioi_subset_Ioi zero_le_one)) tendsto_id)
    refine htend.congr' (eventually_atTop.mpr ⟨1, fun b hb ↦ ?_⟩)
    have hftc : ∫ x in (1 : ℝ)..b, F' x = F b - F 1 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ ?_) ?_
      · rw [uIcc_of_le hb] at hx; exact hF_deriv x (lt_of_lt_of_le zero_lt_one hx.1)
      · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
        exact hF'_int.mono_set fun x hx ↦ lt_of_lt_of_le zero_lt_one hx.1.le
    linarith
  obtain ⟨L, hFL⟩ := hFL_ex
  have hL0 : L = 0 := by
    have hL_nonneg : 0 ≤ L := ge_of_tendsto hFL
      (eventually_atTop.mpr ⟨0, fun x hx ↦ mul_nonneg (Real.rpow_nonneg hx _) (sq_nonneg _)⟩)
    by_contra hLne
    have hLpos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hLne)
    obtain ⟨R, hR⟩ := eventually_atTop.mp (hFL.eventually (Ioi_mem_nhds (half_lt_self hLpos)))
    set R' := max R 1
    have hR'pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
    have hinv_int : IntegrableOn (fun x : ℝ ↦ (L / 2) * x⁻¹) (Set.Ioi R') := by
      refine (hIoi_1.mono_set (Ioi_subset_Ioi hR'pos.le)).mono'
        ((continuousOn_const.mul (continuousOn_inv₀.mono
          fun x hx ↦ (hR'pos.trans hx).ne')).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hxpos : 0 < x := hR'pos.trans (mem_Ioi.mp hx)
      have hFx : L / 2 < F x := hR x ((le_max_left R 1).trans (mem_Ioi.mp hx).le)
      have hpow : x ^ (2 * ν + 1) = x ^ (2 * ν) * x := by rw [Real.rpow_add hxpos, Real.rpow_one]
      rw [Real.norm_of_nonneg (mul_nonneg (half_pos hLpos).le (inv_nonneg.mpr hxpos.le))]
      calc L / 2 * x⁻¹ ≤ F x * x⁻¹ := by gcongr
        _ = x ^ (2 * ν) * ‖ψ x‖ ^ 2 := by dsimp [F]; rw [hpow]; field_simp [hxpos.ne']
    have hinv_int' : IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Set.Ioi R') :=
      IntegrableOn.congr_fun (hinv_int.const_mul (L / 2)⁻¹) (fun x _ ↦ by
        rw [Real.rpow_neg_one]; field_simp [(half_pos hLpos).ne']) measurableSet_Ioi
    exact (integrableOn_Ioi_rpow_iff hR'pos).mp hinv_int' |> fun h ↦ by linarith
  rw [hL0] at hFL
  have hFTC : ∫ x in Set.Ioi (0 : ℝ), F' x = 0 := by
    have := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hF_cont hF_deriv hF'_int hFL
    rwa [hF0, sub_zero] at this
  have hsum_zero : (2 * ν + 1) * (∫ x in Set.Ioi (0 : ℝ), x ^ (2 * ν) * ‖ψ x‖ ^ 2) +
      ∫ x in Set.Ioi (0 : ℝ), 2 * x ^ (2 * ν + 1) * (starRingEnd ℂ (ψ x) * deriv ψ x).re = 0 := by
    rw [← integral_const_mul, ← integral_add (hIoi_1.const_mul (2 * ν + 1)) hcross_Ioi]; exact hFTC
  have hnorm_Ioi : 2 * ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * ν) * ‖ψ x‖ ^ 2 = 1 := by
    have h := integral_dunklMeasure_of_isEvenFun ν
      ((isEvenFun_def (fun x ↦ ‖ψ x‖ ^ 2)).mpr fun x ↦ by rw [hev x])
    rw [hnorm, integral_besselMeasure1D_eq_setIntegral, smul_eq_mul] at h
    exact h.symm
  have hcross_eq : -(2 * ν + 1) / 2 =
      ∫ x in Set.Ioi (0 : ℝ), 2 * x ^ (2 * ν + 1) * (starRingEnd ℂ (ψ x) * deriv ψ x).re := by
    nlinarith
  have hprod_int : IntegrableOn (fun x : ℝ ↦
      (x ^ ν * x * ‖ψ x‖) * (x ^ ν * ‖deriv ψ x‖)) (Set.Ioi 0) := by
    refine (hIoi_x2.add hIoi_dp).mono' ?_ ?_
    · exact (((continuousOn_id.rpow_const fun x hx ↦ Or.inl (mem_Ioi.mp hx).ne').mul
        continuousOn_id).mul hc_ψ.norm.continuousOn |>.mul
        ((continuousOn_id.rpow_const fun x hx ↦ Or.inl (mem_Ioi.mp hx).ne').mul
          hc_dψ.norm.continuousOn)).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hxpos : 0 < x := mem_Ioi.mp hx
      have hsq : x ^ ν * x ^ ν = x ^ (2 * ν) := by rw [← Real.rpow_add hxpos, two_mul]
      rw [Real.norm_of_nonneg (by positivity)]
      have ham : (x * ‖ψ x‖) * ‖deriv ψ x‖ ≤ x ^ 2 * ‖ψ x‖ ^ 2 + ‖deriv ψ x‖ ^ 2 := by
        nlinarith [sq_nonneg (x * ‖ψ x‖ - ‖deriv ψ x‖),
          mul_nonneg (mul_nonneg hxpos.le (norm_nonneg (ψ x))) (norm_nonneg (deriv ψ x))]
      calc (x ^ ν * x * ‖ψ x‖) * (x ^ ν * ‖deriv ψ x‖)
          = (x ^ ν * x ^ ν) * ((x * ‖ψ x‖) * ‖deriv ψ x‖) := by ring
        _ = x ^ (2 * ν) * ((x * ‖ψ x‖) * ‖deriv ψ x‖) := by rw [hsq]
        _ ≤ x ^ (2 * ν) * (x ^ 2 * ‖ψ x‖ ^ 2 + ‖deriv ψ x‖ ^ 2) := by gcongr
        _ = _ := by dsimp [Pi.add_apply]; ring
  have hcs_lhs : (2 * ν + 1) / 2 ≤
      2 * ∫ x in Set.Ioi (0 : ℝ), (x ^ ν * x * ‖ψ x‖) * (x ^ ν * ‖deriv ψ x‖) := by
    have h1' : (2 * ν + 1) / 2 =
        ‖∫ x in Set.Ioi (0 : ℝ), 2 * x ^ (2 * ν + 1) * (starRingEnd ℂ (ψ x) * deriv ψ x).re‖ := by
      rw [← hcross_eq, Real.norm_eq_abs, abs_div, abs_neg,
        abs_of_pos (by linarith : 0 < 2 * ν + 1), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [h1', ← integral_const_mul]
    calc _ ≤ ∫ x in Set.Ioi (0 : ℝ), ‖2 * x ^ (2 * ν + 1) * (starRingEnd ℂ (ψ x) * deriv ψ x).re‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in Set.Ioi (0 : ℝ), 2 * ((x ^ ν * x * ‖ψ x‖) * (x ^ ν * ‖deriv ψ x‖)) := by
          refine setIntegral_mono_on hcross_Ioi.norm (hprod_int.const_mul 2) measurableSet_Ioi
            fun x hx ↦ ?_
          have hxpos : 0 < x := mem_Ioi.mp hx
          have hpow : x ^ (2 * ν + 1) = x ^ ν * x ^ ν * x := by
            rw [← Real.rpow_add hxpos, two_mul, Real.rpow_add hxpos, Real.rpow_one]
          have hre_le : |(starRingEnd ℂ (ψ x) * deriv ψ x).re| ≤ ‖ψ x‖ * ‖deriv ψ x‖ :=
            (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
            abs_of_nonneg (Real.rpow_nonneg hxpos.le _), hpow]
          calc 2 * (x ^ ν * x ^ ν * x) * |(starRingEnd ℂ (ψ x) * deriv ψ x).re|
              ≤ 2 * (x ^ ν * x ^ ν * x) * (‖ψ x‖ * ‖deriv ψ x‖) := by gcongr
            _ = 2 * ((x ^ ν * x * ‖ψ x‖) * (x ^ ν * ‖deriv ψ x‖)) := by ring
  have hcs := sq_integral_mul_le (μ := volume.restrict (Set.Ioi 0))
    (f := fun x : ℝ ↦ x ^ ν * x * ‖ψ x‖) (g := fun x : ℝ ↦ x ^ ν * ‖deriv ψ x‖)
    (hIoi_x2.congr_fun (fun x hx ↦ by
      dsimp only
      rw [← show x ^ ν * x ^ ν = x ^ (2 * ν) by rw [← Real.rpow_add (mem_Ioi.mp hx), two_mul]]
      ring) measurableSet_Ioi)
    (hIoi_dp.congr_fun (fun x hx ↦ by
      dsimp only
      rw [← show x ^ ν * x ^ ν = x ^ (2 * ν) by rw [← Real.rpow_add (mem_Ioi.mp hx), two_mul]]
      ring) measurableSet_Ioi)
    hprod_int
  have hx2_eq : ∫ x : ℝ, x ^ 2 * ‖ψ x‖ ^ 2 ∂(dunklMeasure ν) =
      2 * ∫ x in Set.Ioi (0 : ℝ), (x ^ ν * x * ‖ψ x‖) ^ 2 := by
    rw [integral_dunklMeasure_of_isEvenFun ν ((isEvenFun_def _).mpr fun x ↦ by simp [hev x]),
      integral_besselMeasure1D_eq_setIntegral, smul_eq_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [smul_eq_mul,
      ← show x ^ ν * x ^ ν = x ^ (2 * ν) by rw [← Real.rpow_add (mem_Ioi.mp hx), two_mul]]; ring
  have hP_eq : ∫ x : ℝ, ‖dunklMomentum ħ ν ψ x‖ ^ 2 ∂(dunklMeasure ν) =
      2 * ħ ^ 2 * ∫ x in Set.Ioi (0 : ℝ), (x ^ ν * ‖deriv ψ x‖) ^ 2 := by
    have hpt (x : ℝ) : ‖dunklMomentum ħ ν ψ x‖ ^ 2 = ħ ^ 2 * ‖deriv ψ x‖ ^ 2 := by
      rw [dunklMomentum_apply, hderiv_even x, norm_mul, norm_div, Complex.norm_real,
        Complex.norm_I, div_one, Real.norm_eq_abs, mul_pow, sq_abs]
    simp_rw [hpt]
    rw [integral_const_mul,
      integral_dunklMeasure_of_isEvenFun ν ((isEvenFun_def _).mpr fun x ↦ by
        rw [← hderiv_even (-x), ← hderiv_even x,
          (isOddFun_def _).mp (isOddFun_dunklDeriv_of_isEven ν heven) x, norm_neg]),
      integral_besselMeasure1D_eq_setIntegral, smul_eq_mul]
    have hcongr : ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * ν) • ‖deriv ψ x‖ ^ 2 =
        ∫ x in Set.Ioi (0 : ℝ), (x ^ ν * ‖deriv ψ x‖) ^ 2 :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
        rw [smul_eq_mul,
          ← show x ^ ν * x ^ ν = x ^ (2 * ν) by rw [← Real.rpow_add (mem_Ioi.mp hx), two_mul]]; ring
    rw [hcongr]; ring
  rw [hx2_eq, hP_eq]
  have hstep : (ν + 1 / 2) ^ 2 ≤
      4 * ((∫ x in Set.Ioi (0 : ℝ), (x ^ ν * x * ‖ψ x‖) ^ 2) *
        (∫ x in Set.Ioi (0 : ℝ), (x ^ ν * ‖deriv ψ x‖) ^ 2)) :=
    calc (ν + 1 / 2) ^ 2 = ((2 * ν + 1) / 2) ^ 2 := by ring
      _ ≤ (2 * ∫ x in Set.Ioi (0 : ℝ), (x ^ ν * x * ‖ψ x‖) * (x ^ ν * ‖deriv ψ x‖)) ^ 2 :=
          pow_le_pow_left₀ (by linarith) hcs_lhs 2
      _ = 4 * (∫ x in Set.Ioi (0 : ℝ), (x ^ ν * x * ‖ψ x‖) * (x ^ ν * ‖deriv ψ x‖)) ^ 2 := by ring
      _ ≤ _ := by gcongr
  calc ħ ^ 2 * (ν + 1 / 2) ^ 2
      ≤ ħ ^ 2 * (4 * ((∫ x in Set.Ioi (0 : ℝ), (x ^ ν * x * ‖ψ x‖) ^ 2) *
          (∫ x in Set.Ioi (0 : ℝ), (x ^ ν * ‖deriv ψ x‖) ^ 2))) :=
        mul_le_mul_of_nonneg_left hstep (sq_nonneg ħ)
    _ = _ := by ring

/-- The initial Gaussian wave packet `gaussianWavePacket ν β` saturates the Rösler–Voit
uncertainty bound with exact equality `ħ^2 (ν + 1/2)^2`. -/
theorem gaussianWavePacket_saturates_uncertainty {ν β : ℝ} (hν : -1 / 2 < ν) (hβ : 0 < β)
    (ħ : ℝ) :
    (∫ x : ℝ, x ^ 2 * ‖gaussianWavePacket ν β x‖ ^ 2 ∂(dunklMeasure ν)) *
      (∫ x : ℝ, ‖dunklMomentum ħ ν (gaussianWavePacket ν β) x‖ ^ 2 ∂(dunklMeasure ν)) =
      ħ ^ 2 * (ν + 1 / 2) ^ 2 := by
  have h0 : gaussianWavePacket ν β = gaussianWavePacketEvolved ν ħ 1 β 0 :=
    funext fun x ↦ (gaussianWavePacketEvolved_zero ν ħ 1 β x).symm
  rw [h0, gaussianUncertaintyProduct_eq hν hβ ħ 1 0]; ring

/-! #### Erratum #3 Counterexamples (`\eqref{Deltaxk}`, `\eqref{Uncertain}`) -/

/-- Counterexample to the printed position variance `(Δx)^2 = (1 + ħ^2 β^2 t^2 / m^2) / (2 β)`
in `\eqref{Deltaxk}`: at `ν = 1, ħ = 1, m = 1, β = 1, t = 0`, the true value is `3 / 2 ≠ 1 / 2`. -/
theorem erratum_gaussian_position_variance_counterexample :
    (∫ x : ℝ, x ^ 2 * ‖gaussianWavePacketEvolved 1 1 1 1 0 x‖ ^ 2 ∂(dunklMeasure 1)) = 3 / 2 ∧
      (∫ x : ℝ, x ^ 2 * ‖gaussianWavePacketEvolved 1 1 1 1 0 x‖ ^ 2 ∂(dunklMeasure 1)) ≠
        (1 + (1 : ℝ) ^ 2 * 1 ^ 2 * 0 ^ 2 / 1 ^ 2) / (2 * 1) := by
  have hval : (∫ x : ℝ, x ^ 2 * ‖gaussianWavePacketEvolved 1 1 1 1 0 x‖ ^ 2
      ∂(dunklMeasure 1)) = 3 / 2 := by
    rw [gaussianPositionVariance_eq (by norm_num) one_pos]; norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Counterexample to the printed wave-number variance `(Δk)^2 = β / 2` in `\eqref{Deltaxk}`:
at `ν = 1, β = 1`, the true value is `3 / 2 ≠ 1 / 2`. -/
theorem erratum_gaussian_wavenumber_variance_counterexample :
    (∫ k : ℝ, k ^ 2 * ‖gaussianSpectral 1 1 k‖ ^ 2 ∂(dunklMeasure 1)) = 3 / 2 ∧
      (∫ k : ℝ, k ^ 2 * ‖gaussianSpectral 1 1 k‖ ^ 2 ∂(dunklMeasure 1)) ≠ (1 : ℝ) / 2 := by
  have hval : (∫ k : ℝ, k ^ 2 * ‖gaussianSpectral 1 1 k‖ ^ 2 ∂(dunklMeasure 1)) = 3 / 2 := by
    rw [gaussianWaveNumberVariance_eq (by norm_num) one_pos]; norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Counterexample to the printed uncertainty product
`(Δx)^2 (ΔP)^2 = (ħ^2 / 4) [1 + (ħ β t / m)^2]` in `\eqref{Uncertain}`:
at `ν = 1, ħ = 1, m = 1, β = 1, t = 0`, the true product is `9 / 4 ≠ 1 / 4`. -/
theorem erratum_gaussian_uncertainty_counterexample :
    let dx2 := ∫ x : ℝ, x ^ 2 * ‖gaussianWavePacketEvolved 1 1 1 1 0 x‖ ^ 2 ∂(dunklMeasure 1)
    let dP2 := (1 : ℝ) ^ 2 * ∫ k : ℝ, k ^ 2 * ‖gaussianSpectral 1 1 k‖ ^ 2 ∂(dunklMeasure 1)
    dx2 * dP2 = 9 / 4 ∧ dx2 * dP2 ≠ (1 : ℝ) ^ 2 / 4 * (1 + (1 * 1 * 0 / 1) ^ 2) := by
  have hval : (∫ x : ℝ, x ^ 2 * ‖gaussianWavePacketEvolved 1 1 1 1 0 x‖ ^ 2 ∂(dunklMeasure 1)) *
      ((1 : ℝ) ^ 2 * ∫ k : ℝ, k ^ 2 * ‖gaussianSpectral 1 1 k‖ ^ 2 ∂(dunklMeasure 1)) = 9 / 4 := by
    rw [gaussianUncertaintyProduct_spectral_eq (by norm_num) one_pos]; norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

end VariancesAndUncertainty

end Papers.arxiv_2312_12895

end
