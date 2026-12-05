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
public import Papers.arxiv_2304_11394.LorentzMeasure
public import Papers.arxiv_2304_11394.Spacetime
public import Papers.arxiv_2304_11394.SpinSum

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Distribution.SchwartzSpace.Prod

/-!
# Equal-Time Limit of the Free-Field Graded Commutator

This module constructs the space-time tensor Schwartz functions `tensorSchwartz χ ψ` together with
compactly supported normalized temporal and spatial mollifiers `timeBump` and `spaceBump3`, proves
spacelike separation for small mollifier radius `ε`, and passes to the equal-time limit `ε → 0⁺`
via dominated convergence to connect four-dimensional microscopic causality of the concrete Fock
free field to the equal-time commutator distribution.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `spacetimeSplitCLE`, `tensorSchwartz`, `tensorSchwartz_apply`, `tsupport_tensorSchwartz_subset`:
  splitting `ℝ⁴ ≃L[ℝ] ℝ × ℝ³` and tensor product of 1D temporal and 3D spatial Schwartz functions.
* `spacetimePosWavePairing_tensorSchwartz`, `spacetimeNegWavePairing_tensorSchwartz`: factorization
  of the positive- and negative-frequency on-shell pairings on `tensorSchwartz χ ψ`.
* `timeBump`, `spaceBump3`, `isSpacelike_tensorSchwartz_bump`: normalized smooth compactly
  supported bumps of radius `ε` and spacelike separation for `0 < ε < r / 4`.
* `integrable_fieldCommutatorEqualTimeDist`, `tendsto_fockCommutator_equalTime`: integrability of
  the equal-time field commutator integrand and convergence of the smeared 4D Fock commutator
  integrals as `ε → 0⁺`.
* `spatialRescaleSchwartz`, `zero_not_mem_tsupport_spatialRescale`,
  `fieldCommutatorEqualTimeIntegral_eq_equalTimeCommutatorDist`: spatial rescaling of 3D Schwartz
  test functions and equivalence of the equal-time Fock commutator integral with
  `equalTimeCommutatorDist`.
-/

public section

noncomputable section

open Matrix Complex MeasureTheory Filter Topology Real
open scoped FourierTransform SchwartzMap RealInnerProductSpace

namespace Papers.arxiv_2304_11394

private abbrev R3 := EuclideanSpace ℝ (Fin 3)
private abbrev R4 := EuclideanSpace ℝ (Fin 4)

/-! ### 1. Spacetime Splitting and Tensor Schwartz Functions -/

/-- Continuous linear equivalence splitting 4D spacetime into time `ℝ` and space `ℝ³`. -/
def spacetimeSplitCLE :
    EuclideanSpace ℝ (Fin 4) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) where
  toFun x := (x 0, WithLp.toLp 2 (spatialPart x))
  invFun p := WithLp.toLp 2 ![p.1, p.2 0, p.2 1, p.2 2]
  map_add' x y := by
    ext i
    · rfl
    · simp only [Prod.snd_add, PiLp.add_apply]
      fin_cases i <;>
        simp [spatialPart_apply_zero, spatialPart_apply_one, spatialPart_apply_two]
  map_smul' c x := by
    ext i
    · rfl
    · simp only [Prod.smul_mk, RingHom.id_apply, PiLp.smul_apply, smul_eq_mul]
      fin_cases i <;>
        simp [spatialPart_apply_zero, spatialPart_apply_one, spatialPart_apply_two]
  left_inv x := by
    ext μ
    fin_cases μ <;>
      simp [spatialPart_apply_zero, spatialPart_apply_one, spatialPart_apply_two]
  right_inv p := by
    ext i
    · rfl
    · fin_cases i <;>
        simp [spatialPart_apply_zero, spatialPart_apply_one, spatialPart_apply_two]
  continuous_toFun := by
    refine Continuous.prodMk (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 0) ?_
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · simpa [spatialPart_apply_zero] using PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 1
    · simpa [spatialPart_apply_one] using PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 2
    · simpa [spatialPart_apply_two] using PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 3
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 ↦ ℝ)).comp (continuous_pi fun μ ↦ ?_)
    fin_cases μ
    · exact continuous_fst
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp continuous_snd
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).comp continuous_snd
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp continuous_snd

@[simp]
theorem spacetimeSplitCLE_apply (x : EuclideanSpace ℝ (Fin 4)) :
    spacetimeSplitCLE x = (x 0, WithLp.toLp 2 (spatialPart x)) := by rfl

@[simp]
theorem spacetimeSplitCLE_symm_apply (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    spacetimeSplitCLE.symm p = WithLp.toLp 2 ![p.1, p.2 0, p.2 1, p.2 2] := by rfl

/-- Tensor product `(χ ⊗ ψ)(x) = χ(x⁰) ψ(x⃗)` as a 4D Schwartz function. -/
def tensorSchwartz (χ : 𝓢(ℝ, ℂ)) (ψ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) :
    𝓢(EuclideanSpace ℝ (Fin 4), ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ spacetimeSplitCLE
    (SchwartzMap.prodSMul (χ.postcompCLM (𝕜 := ℝ) Complex.reCLM) ψ +
      Complex.I • SchwartzMap.prodSMul (χ.postcompCLM (𝕜 := ℝ) Complex.imCLM) ψ)

@[simp]
theorem tensorSchwartz_apply (χ : 𝓢(ℝ, ℂ)) (ψ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    (x : EuclideanSpace ℝ (Fin 4)) :
    tensorSchwartz χ ψ x = χ (x 0) * ψ (WithLp.toLp 2 (spatialPart x)) := by
  rw [tensorSchwartz, SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  change (SchwartzMap.prodSMul (χ.postcompCLM (𝕜 := ℝ) Complex.reCLM) ψ +
      Complex.I • SchwartzMap.prodSMul (χ.postcompCLM (𝕜 := ℝ) Complex.imCLM) ψ)
      (spacetimeSplitCLE x) = _
  rw [add_apply, smul_apply, SchwartzMap.prodSMul_apply,
    SchwartzMap.prodSMul_apply, SchwartzMap.postcompCLM_apply, SchwartzMap.postcompCLM_apply]
  simp only [Complex.reCLM_apply, Complex.imCLM_apply, Complex.real_smul, smul_eq_mul,
    spacetimeSplitCLE_apply]
  have hre_im : ((χ (x 0)).re : ℂ) + Complex.I * ((χ (x 0)).im : ℂ) = χ (x 0) := by
    rw [mul_comm Complex.I]; exact Complex.re_add_im _
  calc ((χ (x 0)).re : ℂ) * ψ (WithLp.toLp 2 (spatialPart x)) +
        Complex.I * (((χ (x 0)).im : ℂ) * ψ (WithLp.toLp 2 (spatialPart x)))
      = (((χ (x 0)).re : ℂ) + Complex.I * ((χ (x 0)).im : ℂ)) *
          ψ (WithLp.toLp 2 (spatialPart x)) := by ring
    _ = χ (x 0) * ψ (WithLp.toLp 2 (spatialPart x)) := by rw [hre_im]

/-- Topological support inclusion for `tensorSchwartz χ ψ`. -/
theorem tsupport_tensorSchwartz_subset (χ : 𝓢(ℝ, ℂ))
    (ψ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) :
    tsupport (tensorSchwartz χ ψ : EuclideanSpace ℝ (Fin 4) → ℂ) ⊆
      {x : EuclideanSpace ℝ (Fin 4) |
        x 0 ∈ tsupport (χ : ℝ → ℂ) ∧
        WithLp.toLp 2 (spatialPart x) ∈ tsupport (ψ : EuclideanSpace ℝ (Fin 3) → ℂ)} := by
  have hclosed : IsClosed {x : R4 | x 0 ∈ tsupport (χ : ℝ → ℂ) ∧
      WithLp.toLp 2 (spatialPart x) ∈ tsupport (ψ : R3 → ℂ)} := by
    have h1 : Continuous (fun x : R4 ↦ (spacetimeSplitCLE x).1) :=
      continuous_fst.comp spacetimeSplitCLE.continuous
    have h2 : Continuous (fun x : R4 ↦ (spacetimeSplitCLE x).2) :=
      continuous_snd.comp spacetimeSplitCLE.continuous
    exact (IsClosed.preimage h1 (isClosed_tsupport (χ : ℝ → ℂ))).inter
      (IsClosed.preimage h2 (isClosed_tsupport (ψ : R3 → ℂ)))
  refine closure_minimal (fun x hx ↦ ?_) hclosed
  rw [Function.mem_support, tensorSchwartz_apply, mul_ne_zero_iff] at hx
  exact ⟨subset_tsupport _ (Function.mem_support.mpr hx.1),
    subset_tsupport _ (Function.mem_support.mpr hx.2)⟩

/-! ### 2. Factorization of Spacetime Pairings on Tensor Schwartz Functions -/

private def spacetimeSplitMeasEquiv : R4 ≃ᵐ ℝ × R3 :=
  (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 ↦ ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))))

private theorem measurePreserving_spacetimeSplit :
    MeasurePreserving spacetimeSplitMeasEquiv volume (volume.prod volume) := by
  have h1 := PiLp.volume_preserving_ofLp (Fin 4)
  have h2 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 4 ↦ ℝ) 0
  have h3 : MeasurePreserving (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))) (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 3))
  exact (h3.comp h2).comp h1

private theorem spacetimeSplitMeasEquiv_apply (x : R4) :
    spacetimeSplitMeasEquiv x = (x 0, WithLp.toLp 2 (spatialPart x)) := by
  refine Prod.ext rfl ?_
  ext i
  fin_cases i <;>
    simp [spacetimeSplitMeasEquiv, MeasurableEquiv.prodCongr, spatialPart_apply_zero,
      spatialPart_apply_one, spatialPart_apply_two] <;> rfl

private theorem minkowskiDot_massShellVec_split (m : ℝ) (p : R3) (x : R4) :
    minkowskiDot (massShellVec m p) x =
      -(massShellEnergy m p * x 0) + ⟪p, WithLp.toLp 2 (spatialPart x)⟫ := by
  rw [minkowskiDot_eq, massShellVec_zero_coord, PiLp.inner_apply, Fin.sum_univ_three]
  have h1 : massShellVec m p 1 = p 0 :=
    (spatialPart_apply_zero _).symm.trans (congrFun (spatialPart_massShellVec m p) 0)
  have h2 : massShellVec m p 2 = p 1 :=
    (spatialPart_apply_one _).symm.trans (congrFun (spatialPart_massShellVec m p) 1)
  have h3 : massShellVec m p 3 = p 2 :=
    (spatialPart_apply_two _).symm.trans (congrFun (spatialPart_massShellVec m p) 2)
  simp only [RCLike.inner_apply, conj_trivial, spatialPart_apply_zero,
    spatialPart_apply_one, spatialPart_apply_two]
  rw [h1, h2, h3]
  ring

private theorem spacetimeWavePairing_tensorSchwartz_aux (s : ℝ) (m : ℝ) (χ : 𝓢(ℝ, ℂ))
    (ψ : 𝓢(R3, ℂ)) (p : R3) :
    (∫ x : R4,
        Complex.exp ((s : ℂ) * Complex.I * (minkowskiDot (massShellVec m p) x : ℂ)) *
          tensorSchwartz χ ψ x) =
      (∫ t : ℝ,
        Complex.exp (-(s : ℂ) * Complex.I * (massShellEnergy m p : ℂ) * (t : ℂ)) * χ t) *
      (∫ z : R3, Complex.exp ((s : ℂ) * Complex.I * (⟪p, z⟫ : ℂ)) * ψ z) := by
  have hcongr : (fun x : R4 ↦
      Complex.exp ((s : ℂ) * Complex.I * (minkowskiDot (massShellVec m p) x : ℂ)) *
        tensorSchwartz χ ψ x) =
      fun x : R4 ↦
        (fun y : ℝ × R3 ↦
          (Complex.exp (-(s : ℂ) * Complex.I * (massShellEnergy m p : ℂ) * (y.1 : ℂ)) * χ y.1) *
          (Complex.exp ((s : ℂ) * Complex.I * (⟪p, y.2⟫ : ℂ)) * ψ y.2))
          (spacetimeSplitMeasEquiv x) := by
    funext x
    rw [spacetimeSplitMeasEquiv_apply, tensorSchwartz_apply, minkowskiDot_massShellVec_split]
    dsimp only
    rw [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul, mul_add, Complex.exp_add]
    ring_nf
  rw [hcongr, measurePreserving_spacetimeSplit.integral_comp'
    (fun y : ℝ × R3 ↦
      (Complex.exp (-(s : ℂ) * Complex.I * (massShellEnergy m p : ℂ) * (y.1 : ℂ)) * χ y.1) *
      (Complex.exp ((s : ℂ) * Complex.I * (⟪p, y.2⟫ : ℂ)) * ψ y.2))]
  exact MeasureTheory.integral_prod_mul
    (fun t : ℝ ↦
      Complex.exp (-(s : ℂ) * Complex.I * (massShellEnergy m p : ℂ) * (t : ℂ)) * χ t)
    (fun z : R3 ↦ Complex.exp ((s : ℂ) * Complex.I * (⟪p, z⟫ : ℂ)) * ψ z)

/-- Factorization of `spacetimePosWavePairing` on `tensorSchwartz χ ψ`. -/
theorem spacetimePosWavePairing_tensorSchwartz (m : ℝ) (χ : 𝓢(ℝ, ℂ))
    (ψ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) (p : EuclideanSpace ℝ (Fin 3)) :
    spacetimePosWavePairing m (tensorSchwartz χ ψ) p =
      (∫ t : ℝ, Complex.exp (-Complex.I * (massShellEnergy m p : ℂ) * (t : ℂ)) * χ t) *
        spatialPosWavePairing ψ p := by
  simpa [spacetimePosWavePairing_apply, spatialPosWavePairing_apply] using
    spacetimeWavePairing_tensorSchwartz_aux 1 m χ ψ p

/-- Factorization of `spacetimeNegWavePairing` on `tensorSchwartz χ ψ`. -/
theorem spacetimeNegWavePairing_tensorSchwartz (m : ℝ) (χ : 𝓢(ℝ, ℂ))
    (ψ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) (p : EuclideanSpace ℝ (Fin 3)) :
    spacetimeNegWavePairing m (tensorSchwartz χ ψ) p =
      (∫ t : ℝ, Complex.exp (Complex.I * (massShellEnergy m p : ℂ) * (t : ℂ)) * χ t) *
        spatialNegWavePairing ψ p := by
  simpa [spacetimeNegWavePairing_apply, spatialNegWavePairing_apply] using
    spacetimeWavePairing_tensorSchwartz_aux (-1) m χ ψ p

/-! ### 3. Normalized Compactly Supported Temporal and Spatial Bumps -/

private def normedBumpSchwartz {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (ε : ℝ) (hε : 0 < ε) : 𝓢(V, ℂ) :=
  let b : ContDiffBump (0 : V) :=
    { rIn := ε / 2
      rOut := ε
      rIn_pos := half_pos hε
      rIn_lt_rOut := half_lt_self hε }
  let g : V → ℂ := fun x ↦ (b.normed volume x : ℂ)
  have hsupp : HasCompactSupport g :=
    HasCompactSupport.comp_left b.hasCompactSupport_normed Complex.ofReal_zero
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) g :=
    Complex.ofRealCLM.contDiff.comp (b.contDiff_normed (n := (⊤ : ℕ∞)))
  HasCompactSupport.toSchwartzMap hsupp hsmooth

private theorem normedBumpSchwartz_apply {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (ε : ℝ) (hε : 0 < ε) (x : V) :
    normedBumpSchwartz ε hε x =
      (({ rIn := ε / 2, rOut := ε, rIn_pos := half_pos hε,
          rIn_lt_rOut := half_lt_self hε } : ContDiffBump (0 : V)).normed volume x : ℂ) := rfl

private theorem tsupport_normedBumpSchwartz_subset {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (ε : ℝ) (hε : 0 < ε) :
    tsupport (normedBumpSchwartz ε hε : V → ℂ) ⊆ Metric.closedBall (0 : V) ε := by
  let b : ContDiffBump (0 : V) :=
    { rIn := ε / 2
      rOut := ε
      rIn_pos := half_pos hε
      rIn_lt_rOut := half_lt_self hε }
  refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
  rw [Function.mem_support, normedBumpSchwartz_apply, Complex.ofReal_ne_zero] at hx
  have hx' : x ∈ Function.support (b.normed volume) := hx
  rw [b.support_normed_eq] at hx'
  exact Metric.ball_subset_closedBall hx'

private theorem integral_normedBumpSchwartz {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (ε : ℝ) (hε : 0 < ε) :
    ∫ x : V, normedBumpSchwartz ε hε x = 1 := by
  let b : ContDiffBump (0 : V) :=
    { rIn := ε / 2
      rOut := ε
      rIn_pos := half_pos hε
      rIn_lt_rOut := half_lt_self hε }
  have hcongr : (fun x : V ↦ normedBumpSchwartz ε hε x) =
      fun x : V ↦ Complex.ofRealCLM (b.normed volume x) :=
    funext fun x ↦ normedBumpSchwartz_apply ε hε x
  rw [hcongr, Complex.ofRealCLM.integral_comp_comm b.integrable_normed, b.integral_normed]
  simp

private theorem integral_norm_normedBumpSchwartz {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (ε : ℝ) (hε : 0 < ε) :
    ∫ x : V, ‖normedBumpSchwartz ε hε x‖ = 1 := by
  let b : ContDiffBump (0 : V) :=
    { rIn := ε / 2
      rOut := ε
      rIn_pos := half_pos hε
      rIn_lt_rOut := half_lt_self hε }
  have hcongr : (fun x : V ↦ ‖normedBumpSchwartz ε hε x‖) = fun x : V ↦ b.normed volume x := by
    funext x
    rw [normedBumpSchwartz_apply, Complex.norm_real, Real.norm_of_nonneg (b.nonneg_normed x)]
  rw [hcongr, b.integral_normed]

/-- Normalized smooth compactly supported temporal bump supported in `[-ε, ε]`. -/
def timeBump (ε : ℝ) (hε : 0 < ε) : 𝓢(ℝ, ℂ) :=
  normedBumpSchwartz ε hε

/-- Normalized smooth compactly supported spatial bump supported in `closedBall 0 ε ⊆ ℝ³`. -/
def spaceBump3 (ε : ℝ) (hε : 0 < ε) : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) :=
  normedBumpSchwartz ε hε

theorem tsupport_timeBump_subset (ε : ℝ) (hε : 0 < ε) :
    tsupport (timeBump ε hε : ℝ → ℂ) ⊆ Metric.closedBall 0 ε :=
  tsupport_normedBumpSchwartz_subset ε hε

theorem integral_timeBump (ε : ℝ) (hε : 0 < ε) : ∫ t : ℝ, timeBump ε hε t = 1 :=
  integral_normedBumpSchwartz ε hε

theorem tsupport_spaceBump3_subset (ε : ℝ) (hε : 0 < ε) :
    tsupport (spaceBump3 ε hε : EuclideanSpace ℝ (Fin 3) → ℂ) ⊆ Metric.closedBall 0 ε :=
  tsupport_normedBumpSchwartz_subset ε hε

theorem integral_spaceBump3 (ε : ℝ) (hε : 0 < ε) :
    ∫ y : EuclideanSpace ℝ (Fin 3), spaceBump3 ε hε y = 1 :=
  integral_normedBumpSchwartz ε hε

/-- If `ball 0 r ⊆ (tsupport φ)ᶜ` and `0 < ε < r / 4`, then `timeBump ε ⊗ φ` and
`timeBump ε ⊗ spaceBump3 ε` have spacelike-separated supports. -/
theorem isSpacelike_tensorSchwartz_bump {φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)} {r ε : ℝ}
    (hε : 0 < ε)
    (hball : Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r ⊆
      (tsupport (φ : EuclideanSpace ℝ (Fin 3) → ℂ))ᶜ)
    (hεr : ε < r / 4) :
    ∀ x ∈ tsupport (tensorSchwartz (timeBump ε hε) φ : EuclideanSpace ℝ (Fin 4) → ℂ),
      ∀ y ∈ tsupport (tensorSchwartz (timeBump ε hε) (spaceBump3 ε hε) :
          EuclideanSpace ℝ (Fin 4) → ℂ),
        IsSpacelike ((x : Fin 4 → ℝ) - y) := by
  intro x hx y hy
  have hx' := tsupport_tensorSchwartz_subset (timeBump ε hε) φ hx
  have hy' := tsupport_tensorSchwartz_subset (timeBump ε hε) (spaceBump3 ε hε) hy
  have hx0 : |x 0| ≤ ε := by
    have h := tsupport_timeBump_subset ε hε hx'.1
    simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using h
  have hy0 : |y 0| ≤ ε := by
    have h := tsupport_timeBump_subset ε hε hy'.1
    simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using h
  have hxr : r ≤ ‖WithLp.toLp 2 (spatialPart x)‖ := by
    by_contra hlt
    push Not at hlt
    exact hball (by simpa [Metric.mem_ball, dist_zero_right] using hlt) hx'.2
  have hyε : ‖WithLp.toLp 2 (spatialPart y)‖ ≤ ε := by
    have h := tsupport_spaceBump3_subset ε hε hy'.2
    simpa [Metric.mem_closedBall, dist_zero_right] using h
  have ht : |x 0 - y 0| ≤ 2 * ε := by
    calc |x 0 - y 0| ≤ |x 0| + |y 0| := abs_sub (x 0) (y 0)
      _ ≤ ε + ε := add_le_add hx0 hy0
      _ = 2 * ε := by ring
  have hs : r - ε ≤ ‖WithLp.toLp 2 (spatialPart x) - WithLp.toLp 2 (spatialPart y)‖ := by
    have htri := norm_sub_norm_le (WithLp.toLp 2 (spatialPart x)) (WithLp.toLp 2 (spatialPart y))
    linarith
  have hstrict : |x 0 - y 0| <
      ‖WithLp.toLp 2 (spatialPart x) - WithLp.toLp 2 (spatialPart y)‖ := by
    linarith
  have hsq : (x 0 - y 0) ^ 2 <
      ‖WithLp.toLp 2 (spatialPart x) - WithLp.toLp 2 (spatialPart y)‖ ^ 2 := by
    rw [← sq_abs (x 0 - y 0)]
    exact pow_lt_pow_left₀ hstrict (abs_nonneg _) (by decide : 2 ≠ 0)
  have hnorm_sq : ‖WithLp.toLp 2 (spatialPart x) - WithLp.toLp 2 (spatialPart y)‖ ^ 2 =
      (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs, spatialPart_apply_zero, spatialPart_apply_one,
      spatialPart_apply_two]
  rw [isSpacelike_iff, minkowskiSq_eq]
  simp only [Pi.sub_apply]
  linarith

/-! ### 4. Equal-Time Limit via Dominated Convergence -/

private theorem norm_exp_I_mul_ofReal_sub_one_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  have hnorm : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ = 2 * |Real.sin (θ / 2)| := by
    rw [mul_comm, Complex.exp_ofReal_mul_I]
    have hre_im : ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I - 1) =
        ((Real.cos θ - 1 : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hre_im]
    have hsq : ‖((Real.cos θ - 1 : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I‖ ^ 2 =
        (2 * |Real.sin (θ / 2)|) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
        Complex.mul_im, zero_add]
      have hcs : Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ / 2)
      have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have h2 := Real.cos_two_mul (θ / 2)
        rw [show 2 * (θ / 2) = θ by ring] at h2
        linarith
      have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
        have h2 := Real.sin_two_mul (θ / 2)
        rwa [show 2 * (θ / 2) = θ by ring] at h2
      have habs : |Real.sin (θ / 2)| ^ 2 = Real.sin (θ / 2) ^ 2 := sq_abs _
      rw [hcos, hsin, mul_pow, habs]
      nlinarith [hcs]
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  rw [hnorm]
  calc 2 * |Real.sin (θ / 2)| ≤ 2 * |θ / 2| :=
        mul_le_mul_of_nonneg_left Real.abs_sin_le_abs zero_le_two
    _ = |θ| := by rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)]; ring

private theorem norm_integral_exp_bump_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (ε : ℝ) (hε : 0 < ε) (θ : V → ℝ) :
    ‖∫ x : V, Complex.exp (Complex.I * (θ x : ℂ)) * normedBumpSchwartz ε hε x‖ ≤ 1 := by
  calc ‖∫ x : V, Complex.exp (Complex.I * (θ x : ℂ)) * normedBumpSchwartz ε hε x‖
      ≤ ∫ x : V, ‖Complex.exp (Complex.I * (θ x : ℂ)) * normedBumpSchwartz ε hε x‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ x : V, ‖normedBumpSchwartz ε hε x‖ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
    _ = 1 := integral_norm_normedBumpSchwartz ε hε

private theorem tendsto_integral_exp_bump {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (θ : V →L[ℝ] ℝ) :
    Tendsto (fun ε : ℝ ↦
      if hε : 0 < ε then
        ∫ x : V, Complex.exp (Complex.I * (θ x : ℂ)) * normedBumpSchwartz ε hε x
      else 0) (𝓝[>] 0) (𝓝 1) := by
  have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖(if hε : 0 < ε then
          ∫ x : V, Complex.exp (Complex.I * (θ x : ℂ)) * normedBumpSchwartz ε hε x
        else 0) - 1‖ ≤ ‖θ‖ * ε := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    split_ifs
    have hint1 : Integrable (fun x : V ↦
        Complex.exp (Complex.I * (θ x : ℂ)) * normedBumpSchwartz ε hε x) :=
      ((normedBumpSchwartz ε hε).integrable.norm).mono'
        (((Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp θ.continuous))).mul
          (normedBumpSchwartz ε hε).continuous).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x ↦ by
          rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul])
    have hint2 : Integrable (fun x : V ↦ normedBumpSchwartz ε hε x) :=
      (normedBumpSchwartz ε hε).integrable
    have hdiff : (∫ x : V, Complex.exp (Complex.I * (θ x : ℂ)) * normedBumpSchwartz ε hε x) - 1 =
        ∫ x : V, (Complex.exp (Complex.I * (θ x : ℂ)) - 1) * normedBumpSchwartz ε hε x := by
      conv_lhs => arg 2; rw [← integral_normedBumpSchwartz (V := V) ε hε]
      rw [← integral_sub hint1 hint2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      ring
    rw [hdiff]
    have hpt : ∀ x : V,
        ‖(Complex.exp (Complex.I * (θ x : ℂ)) - 1) * normedBumpSchwartz ε hε x‖ ≤
          (‖θ‖ * ε) * ‖normedBumpSchwartz ε hε x‖ := by
      intro x
      by_cases hx : x ∈ tsupport (normedBumpSchwartz ε hε : V → ℂ)
      · have hx_norm : ‖x‖ ≤ ε := by
          simpa [Metric.mem_closedBall, dist_zero_right] using
            tsupport_normedBumpSchwartz_subset ε hε hx
        rw [norm_mul]
        have hexp : ‖Complex.exp (Complex.I * (θ x : ℂ)) - 1‖ ≤ ‖θ‖ * ε := by
          calc ‖Complex.exp (Complex.I * (θ x : ℂ)) - 1‖
              ≤ |θ x| := norm_exp_I_mul_ofReal_sub_one_le (θ x)
            _ = ‖θ x‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖θ‖ * ‖x‖ := θ.le_opNorm x
            _ ≤ ‖θ‖ * ε := mul_le_mul_of_nonneg_left hx_norm (norm_nonneg θ)
        exact mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
      · have hx0 : normedBumpSchwartz ε hε x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp [hx0]
    have hint_diff : Integrable (fun x : V ↦
        (Complex.exp (Complex.I * (θ x : ℂ)) - 1) * normedBumpSchwartz ε hε x) :=
      (hint1.sub hint2).congr (Filter.Eventually.of_forall fun x ↦ by
        simp only [Pi.sub_apply]; ring)
    calc ‖∫ x : V, (Complex.exp (Complex.I * (θ x : ℂ)) - 1) * normedBumpSchwartz ε hε x‖
        ≤ ∫ x : V, ‖(Complex.exp (Complex.I * (θ x : ℂ)) - 1) * normedBumpSchwartz ε hε x‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x : V, (‖θ‖ * ε) * ‖normedBumpSchwartz ε hε x‖ :=
          integral_mono_ae hint_diff.norm
            ((normedBumpSchwartz ε hε).integrable.norm.const_mul _)
            (Filter.Eventually.of_forall hpt)
      _ = ‖θ‖ * ε := by
          rw [integral_const_mul, integral_norm_normedBumpSchwartz ε hε, mul_one]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound ?_
  have hlim : Tendsto (fun ε : ℝ ↦ ‖θ‖ * ε) (𝓝[>] 0) (𝓝 (‖θ‖ * 0)) :=
    tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds)
  simpa using hlim

private theorem integrable_one_add_norm_neg_four :
    Integrable (fun p : R3 ↦ (1 + ‖p‖) ^ (-4 : ℝ)) volume :=
  integrable_one_add_norm (by simp; norm_num : (Module.finrank ℝ R3 : ℝ) < 4)

private noncomputable def matrixSpatialWaveConst {dA dB dC dD dj : ℕ}
    (g : R3 → ℂ) (hg_dec : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ p : R3, ‖g p‖ ≤ C * (1 + ‖p‖) ^ (-((N : ℕ) : ℝ)))
    (m : ℝ) (hm : 0 < m)
    (w₁ : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (w₂ : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ) : ℝ :=
  let C₁ := (exists_bound_boostedU hm w₁).choose
  let C₂ := (exists_bound_boostedU hm w₂).choose
  let Cg := (hg_dec (dA + dB + dC + dD + 4)).choose
  ((dj + 1 : ℕ) : ℝ) * C₁ * C₂ * Cg

private theorem matrixSpatialWaveConst_nonneg {dA dB dC dD dj : ℕ}
    (g : R3 → ℂ) (hg_dec : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ p : R3, ‖g p‖ ≤ C * (1 + ‖p‖) ^ (-((N : ℕ) : ℝ)))
    (m : ℝ) (hm : 0 < m)
    (w₁ : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (w₂ : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ) :
    0 ≤ matrixSpatialWaveConst g hg_dec m hm w₁ w₂ := by
  dsimp only [matrixSpatialWaveConst]
  have hC₁ : 0 ≤ (exists_bound_boostedU hm w₁).choose :=
    (exists_bound_boostedU hm w₁).choose_spec.1
  have hC₂ : 0 ≤ (exists_bound_boostedU hm w₂).choose :=
    (exists_bound_boostedU hm w₂).choose_spec.1
  have hCg : 0 ≤ (hg_dec (dA + dB + dC + dD + 4)).choose :=
    (hg_dec (dA + dB + dC + dD + 4)).choose_spec.1
  positivity

private theorem norm_matrix_spatialWavePairing_le {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    (w₁ : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (w₂ : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ)
    (g : R3 → ℂ)
    (hg_dec : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ p : R3, ‖g p‖ ≤ C * (1 + ‖p‖) ^ (-((N : ℕ) : ℝ)))
    (a : Fin (dA + 1) × Fin (dB + 1)) (b : Fin (dC + 1) × Fin (dD + 1)) (p : R3) :
    ‖(boostedU hm w₁ p * (boostedU hm w₂ p)ᴴ) a b * g p‖ ≤
      matrixSpatialWaveConst g hg_dec m hm w₁ w₂ * (1 + ‖p‖) ^ (-4 : ℝ) := by
  let C₁ := (exists_bound_boostedU hm w₁).choose
  let C₂ := (exists_bound_boostedU hm w₂).choose
  let Cg := (hg_dec (dA + dB + dC + dD + 4)).choose
  have hC₁ : 0 ≤ C₁ := (exists_bound_boostedU hm w₁).choose_spec.1
  have hC₂ : 0 ≤ C₂ := (exists_bound_boostedU hm w₂).choose_spec.1
  have hbd₁ : ∀ σ : Fin (dj + 1), ‖boostedU hm w₁ p a σ‖ ≤ C₁ * (1 + ‖p‖) ^ (dA + dB) := by
    intro σ
    have hnorm : ‖(p : Fin 3 → ℝ)‖ ≤ ‖p‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg p)).mpr (PiLp.norm_apply_le p)
    exact ((exists_bound_boostedU hm w₁).choose_spec.2 p a σ).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hC₁)
  have hbd₂ : ∀ σ : Fin (dj + 1), ‖boostedU hm w₂ p b σ‖ ≤ C₂ * (1 + ‖p‖) ^ (dC + dD) := by
    intro σ
    have hnorm : ‖(p : Fin 3 → ℝ)‖ ≤ ‖p‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg p)).mpr (PiLp.norm_apply_le p)
    exact ((exists_bound_boostedU hm w₂).choose_spec.2 p b σ).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hC₂)
  have hCg : 0 ≤ Cg := (hg_dec (dA + dB + dC + dD + 4)).choose_spec.1
  have hdec := (hg_dec (dA + dB + dC + dD + 4)).choose_spec.2 p
  have hmat : ‖(boostedU hm w₁ p * (boostedU hm w₂ p)ᴴ) a b‖ ≤
      ((dj + 1 : ℕ) : ℝ) * C₁ * C₂ * (1 + ‖p‖) ^ (dA + dB + dC + dD) := by
    rw [Matrix.mul_apply]
    refine (norm_sum_le Finset.univ _).trans ?_
    calc ∑ σ : Fin (dj + 1), ‖boostedU hm w₁ p a σ * star (boostedU hm w₂ p b σ)‖
        ≤ ∑ _σ : Fin (dj + 1), C₁ * C₂ * (1 + ‖p‖) ^ (dA + dB + dC + dD) := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          rw [norm_mul, norm_star]
          calc ‖boostedU hm w₁ p a σ‖ * ‖boostedU hm w₂ p b σ‖
              ≤ (C₁ * (1 + ‖p‖) ^ (dA + dB)) * (C₂ * (1 + ‖p‖) ^ (dC + dD)) :=
                mul_le_mul (hbd₁ σ) (hbd₂ σ) (norm_nonneg _) (by positivity)
            _ = C₁ * C₂ * ((1 + ‖p‖) ^ (dA + dB) * (1 + ‖p‖) ^ (dC + dD)) := by ring
            _ = C₁ * C₂ * (1 + ‖p‖) ^ (dA + dB + dC + dD) := by
                rw [← pow_add]; ring_nf
      _ = ((dj + 1 : ℕ) : ℝ) * C₁ * C₂ * (1 + ‖p‖) ^ (dA + dB + dC + dD) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hpos : 0 < 1 + ‖p‖ := by positivity
  rw [norm_mul]
  calc ‖(boostedU hm w₁ p * (boostedU hm w₂ p)ᴴ) a b‖ * ‖g p‖
      ≤ (((dj + 1 : ℕ) : ℝ) * C₁ * C₂ * (1 + ‖p‖) ^ (dA + dB + dC + dD)) *
          (Cg * (1 + ‖p‖) ^ (-((dA + dB + dC + dD + 4 : ℕ) : ℝ))) :=
        mul_le_mul hmat hdec (norm_nonneg _) (by positivity)
    _ = matrixSpatialWaveConst g hg_dec m hm w₁ w₂ *
          ((1 + ‖p‖) ^ ((dA + dB + dC + dD : ℕ) : ℝ) *
            (1 + ‖p‖) ^ (-((dA + dB + dC + dD : ℕ) : ℝ) + (-4 : ℝ))) := by
        dsimp only [matrixSpatialWaveConst, C₁, C₂, Cg]
        rw [Real.rpow_natCast]; push_cast; ring_nf
    _ = matrixSpatialWaveConst g hg_dec m hm w₁ w₂ * (1 + ‖p‖) ^ (-4 : ℝ) := by
        rw [← Real.rpow_add hpos]; congr 2; ring

private theorem integrable_matrix_spatialWavePairing_aux {dA dB dC dD dj : ℕ} {m : ℝ}
    (hm : 0 < m)
    (w₁ : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (w₂ : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ)
    (g : R3 → ℂ) (hg_cont : Continuous g)
    (hg_dec : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ p : R3, ‖g p‖ ≤ C * (1 + ‖p‖) ^ (-((N : ℕ) : ℝ)))
    (a : Fin (dA + 1) × Fin (dB + 1)) (b : Fin (dC + 1) × Fin (dD + 1)) :
    Integrable (fun p : R3 ↦
      (boostedU hm w₁ p * (boostedU hm w₂ p)ᴴ) a b * g p) volume := by
  have hcont_mat : Continuous (fun p : R3 ↦ (boostedU hm w₁ p * (boostedU hm w₂ p)ᴴ) a b) := by
    have hc1 : Continuous (fun p : R3 ↦ boostedU hm w₁ p) :=
      (continuous_boostedU hm w₁).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 3 ↦ ℝ))
    have hc2 : Continuous (fun p : R3 ↦ boostedU hm w₂ p) :=
      (continuous_boostedU hm w₂).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 3 ↦ ℝ))
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    fun_prop
  exact (integrable_one_add_norm_neg_four.const_mul
    (matrixSpatialWaveConst g hg_dec m hm w₁ w₂)).mono'
    (hcont_mat.mul hg_cont).aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_matrix_spatialWavePairing_le hm w₁ w₂ g hg_dec a b))

/-- Integrability of the integrand in `fieldCommutatorEqualTimeDist`. -/
theorem integrable_fieldCommutatorEqualTimeDist {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    (uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ)
    (σ κAB lamAB κCD lamCD : ℂ)
    (a : Fin (dA + 1) × Fin (dB + 1)) (b : Fin (dC + 1) × Fin (dD + 1))
    (φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦
      κAB * star κCD * (boostedU hm uAB p * (boostedU hm uCD p)ᴴ) a b *
          spatialPosWavePairing φ p -
        σ * (lamAB * star lamCD) *
          (boostedV hm (conjRestIntertwinerOf uAB) p *
            (boostedV hm (conjRestIntertwinerOf uCD) p)ᴴ) a b *
          spatialNegWavePairing φ p) volume := by
  have hU := integrable_matrix_spatialWavePairing_aux hm uAB uCD (spatialPosWavePairing φ)
    (continuous_spatialPosWavePairing φ) (exists_bound_spatialPosWavePairing φ) a b
  have hV := integrable_matrix_spatialWavePairing_aux hm (conjRestIntertwinerOf uAB)
    (conjRestIntertwinerOf uCD) (spatialNegWavePairing φ)
    (continuous_spatialNegWavePairing φ) (exists_bound_spatialNegWavePairing φ) a b
  have hU' : Integrable (fun p : R3 ↦
      κAB * star κCD * (boostedU hm uAB p * (boostedU hm uCD p)ᴴ) a b *
        spatialPosWavePairing φ p) volume := by
    simpa only [mul_assoc] using hU.const_mul (κAB * star κCD)
  have hV' : Integrable (fun p : R3 ↦
      σ * (lamAB * star lamCD) *
        (boostedV hm (conjRestIntertwinerOf uAB) p *
          (boostedV hm (conjRestIntertwinerOf uCD) p)ᴴ) a b *
        spatialNegWavePairing φ p) volume := by
    simpa only [boostedV_def, boostedU_def, mul_assoc] using hV.const_mul (σ * (lamAB * star lamCD))
  exact hU'.sub hV'

private lemma continuous_massShellEnergy_euc (m : ℝ) :
    Continuous (fun p : R3 ↦ massShellEnergy m p) := by
  have heq : (fun p : R3 ↦ massShellEnergy m p) =
      fun p : R3 ↦ Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 + m ^ 2) := by
    funext p; rw [massShellEnergy_def]; simp [dotProduct, Fin.sum_univ_three, sq]
  have hc (i : Fin 3) : Continuous (fun p : R3 ↦ p i) := PiLp.continuous_apply 2 _ i
  rw [heq]; fun_prop

private lemma continuous_timeExpBump (m : ℝ) (s : ℝ) (ε : ℝ) (hε : 0 < ε) :
    Continuous (fun p : R3 ↦
      ∫ t : ℝ, Complex.exp ((s : ℂ) * Complex.I * (massShellEnergy m p : ℂ) * (t : ℂ)) *
        timeBump ε hε t) := by
  have hE : Continuous (fun p : R3 ↦ massShellEnergy m p) := continuous_massShellEnergy_euc m
  rw [continuous_iff_continuousAt]
  intro p₀
  refine continuousAt_of_dominated
    (bound := fun t : ℝ ↦ ‖timeBump ε hε t‖) ?_ ?_ (timeBump ε hε).integrable.norm ?_
  · refine Filter.Eventually.of_forall fun p ↦ ?_
    refine Continuous.aestronglyMeasurable ?_
    exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (timeBump ε hε).continuous
  · refine Filter.Eventually.of_forall fun p ↦ Filter.Eventually.of_forall fun t ↦ ?_
    rw [norm_mul, show (s : ℂ) * Complex.I * (massShellEnergy m p : ℂ) * (t : ℂ) =
        ((s * massShellEnergy m p * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  · refine Filter.Eventually.of_forall fun t ↦ ?_
    exact ((Complex.continuous_exp.comp ((continuous_const.mul
      (Complex.continuous_ofReal.comp hE)).mul continuous_const)).mul
      continuous_const).continuousAt

/-- Convergence of the smeared 4D Fock free-field commutator integrals on
`f_ε = timeBump ε ⊗ φ`, `g_ε = timeBump ε ⊗ spaceBump3 ε` to the equal-time commutator
distribution as `ε → 0⁺`. -/
theorem tendsto_fockCommutator_equalTime {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    (uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ)
    (σ κAB lamAB κCD lamCD : ℂ)
    (a : Fin (dA + 1) × Fin (dB + 1)) (b : Fin (dC + 1) × Fin (dD + 1))
    (φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) :
    Tendsto (fun ε : ℝ ↦
      if hε : 0 < ε then
        let f := tensorSchwartz (timeBump ε hε) φ
        let g := tensorSchwartz (timeBump ε hε) (spaceBump3 ε hε)
        κAB * star κCD * (∫ p : EuclideanSpace ℝ (Fin 3),
            (boostedU hm uAB p * (boostedU hm uCD p)ᴴ) a b *
              spacetimePosWavePairing m f p * spacetimeNegWavePairing m g p) -
          σ * (lamAB * star lamCD) * (∫ p : EuclideanSpace ℝ (Fin 3),
            (boostedV hm (conjRestIntertwinerOf uAB) p *
              (boostedV hm (conjRestIntertwinerOf uCD) p)ᴴ) a b *
              spacetimePosWavePairing m g p * spacetimeNegWavePairing m f p)
      else 0) (𝓝[>] 0)
      (𝓝 (∫ p : EuclideanSpace ℝ (Fin 3),
        (κAB * star κCD * (boostedU hm uAB p * (boostedU hm uCD p)ᴴ) a b *
            spatialPosWavePairing φ p -
          σ * (lamAB * star lamCD) *
            (boostedV hm (conjRestIntertwinerOf uAB) p *
              (boostedV hm (conjRestIntertwinerOf uCD) p)ᴴ) a b *
            spatialNegWavePairing φ p))) := by
  let TPos (ε : ℝ) (p : R3) : ℂ :=
    if hε : 0 < ε then
      ∫ t : ℝ, Complex.exp (-Complex.I * (massShellEnergy m p : ℂ) * (t : ℂ)) * timeBump ε hε t
    else 0
  let TNeg (ε : ℝ) (p : R3) : ℂ :=
    if hε : 0 < ε then
      ∫ t : ℝ, Complex.exp (Complex.I * (massShellEnergy m p : ℂ) * (t : ℂ)) * timeBump ε hε t
    else 0
  let SPos (ε : ℝ) (p : R3) : ℂ :=
    if hε : 0 < ε then spatialPosWavePairing (spaceBump3 ε hε) p else 0
  let SNeg (ε : ℝ) (p : R3) : ℂ :=
    if hε : 0 < ε then spatialNegWavePairing (spaceBump3 ε hε) p else 0
  have hTPos_le (ε : ℝ) (hε : 0 < ε) (p : R3) : ‖TPos ε p‖ ≤ 1 := by
    dsimp only [TPos]; split_ifs
    have hcongr : (fun t : ℝ ↦
        Complex.exp (-Complex.I * (massShellEnergy m p : ℂ) * (t : ℂ)) * timeBump ε hε t) =
        fun t : ℝ ↦
          Complex.exp (Complex.I * ((-massShellEnergy m p * t : ℝ) : ℂ)) * timeBump ε hε t := by
      funext t; push_cast; ring_nf
    rw [hcongr]
    exact norm_integral_exp_bump_le ε hε (fun t ↦ -massShellEnergy m p * t)
  have hTNeg_le (ε : ℝ) (hε : 0 < ε) (p : R3) : ‖TNeg ε p‖ ≤ 1 := by
    dsimp only [TNeg]; split_ifs
    have hcongr : (fun t : ℝ ↦
        Complex.exp (Complex.I * (massShellEnergy m p : ℂ) * (t : ℂ)) * timeBump ε hε t) =
        fun t : ℝ ↦
          Complex.exp (Complex.I * ((massShellEnergy m p * t : ℝ) : ℂ)) * timeBump ε hε t := by
      funext t; push_cast; ring_nf
    rw [hcongr]
    exact norm_integral_exp_bump_le ε hε (fun t ↦ massShellEnergy m p * t)
  have hSPos_le (ε : ℝ) (hε : 0 < ε) (p : R3) : ‖SPos ε p‖ ≤ 1 := by
    dsimp only [SPos]; split_ifs; rw [spatialPosWavePairing_apply]
    exact norm_integral_exp_bump_le ε hε (fun y ↦ ⟪p, y⟫)
  have hSNeg_le (ε : ℝ) (hε : 0 < ε) (p : R3) : ‖SNeg ε p‖ ≤ 1 := by
    dsimp only [SNeg]; split_ifs; rw [spatialNegWavePairing_apply]
    have hcongr : (fun z : R3 ↦ Complex.exp (-Complex.I * (⟪p, z⟫ : ℂ)) * spaceBump3 ε hε z) =
        fun z : R3 ↦ Complex.exp (Complex.I * ((-⟪p, z⟫ : ℝ) : ℂ)) * spaceBump3 ε hε z := by
      funext z; push_cast; ring_nf
    rw [hcongr]
    exact norm_integral_exp_bump_le ε hε (fun y ↦ -⟪p, y⟫)
  have hTPos_lim (p : R3) : Tendsto (fun ε ↦ TPos ε p) (𝓝[>] 0) (𝓝 1) := by
    let θ : ℝ →L[ℝ] ℝ := (-massShellEnergy m p) • ContinuousLinearMap.id ℝ ℝ
    have heq : (fun ε ↦ TPos ε p) = fun ε ↦ if hε : 0 < ε then
        ∫ x : ℝ, Complex.exp (Complex.I * (θ x : ℂ)) * normedBumpSchwartz ε hε x else 0 := by
      funext ε; dsimp only [TPos, θ, timeBump]; split_ifs with hε
      · refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
        simp only [smul_apply, ContinuousLinearMap.coe_id', id_eq,
          smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_neg]
        ring_nf
      · rfl
    rw [heq]; exact tendsto_integral_exp_bump θ
  have hTNeg_lim (p : R3) : Tendsto (fun ε ↦ TNeg ε p) (𝓝[>] 0) (𝓝 1) := by
    let θ : ℝ →L[ℝ] ℝ := (massShellEnergy m p) • ContinuousLinearMap.id ℝ ℝ
    have heq : (fun ε ↦ TNeg ε p) = fun ε ↦ if hε : 0 < ε then
        ∫ x : ℝ, Complex.exp (Complex.I * (θ x : ℂ)) * normedBumpSchwartz ε hε x else 0 := by
      funext ε; dsimp only [TNeg, θ, timeBump]; split_ifs with hε
      · refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
        simp only [smul_apply, ContinuousLinearMap.coe_id', id_eq,
          smul_eq_mul, Complex.ofReal_mul]
        ring_nf
      · rfl
    rw [heq]; exact tendsto_integral_exp_bump θ
  have hSPos_lim (p : R3) : Tendsto (fun ε ↦ SPos ε p) (𝓝[>] 0) (𝓝 1) := by
    let θ : R3 →L[ℝ] ℝ := innerSL ℝ p
    have heq : (fun ε ↦ SPos ε p) = fun ε ↦ if hε : 0 < ε then
        ∫ y : R3, Complex.exp (Complex.I * (θ y : ℂ)) * normedBumpSchwartz ε hε y else 0 := by
      funext ε; dsimp only [SPos, θ, spaceBump3]; split_ifs with hε
      · rw [spatialPosWavePairing_apply]; rfl
      · rfl
    rw [heq]; exact tendsto_integral_exp_bump θ
  have hSNeg_lim (p : R3) : Tendsto (fun ε ↦ SNeg ε p) (𝓝[>] 0) (𝓝 1) := by
    let θ : R3 →L[ℝ] ℝ := -(innerSL ℝ p)
    have heq : (fun ε ↦ SNeg ε p) = fun ε ↦ if hε : 0 < ε then
        ∫ y : R3, Complex.exp (Complex.I * (θ y : ℂ)) * normedBumpSchwartz ε hε y else 0 := by
      funext ε; dsimp only [SNeg, θ, spaceBump3]; split_ifs with hε
      · rw [spatialNegWavePairing_apply]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        simp only [neg_apply, innerSL_apply_apply, Complex.ofReal_neg]
        ring_nf
      · rfl
    rw [heq]; exact tendsto_integral_exp_bump θ
  let KU := matrixSpatialWaveConst (spatialPosWavePairing φ)
    (exists_bound_spatialPosWavePairing φ) m hm uAB uCD
  have hbdU := norm_matrix_spatialWavePairing_le hm uAB uCD (spatialPosWavePairing φ)
    (exists_bound_spatialPosWavePairing φ) a b
  have hintU := integrable_matrix_spatialWavePairing_aux hm uAB uCD (spatialPosWavePairing φ)
    (continuous_spatialPosWavePairing φ) (exists_bound_spatialPosWavePairing φ) a b
  let KV := matrixSpatialWaveConst (spatialNegWavePairing φ)
    (exists_bound_spatialNegWavePairing φ) m hm
    (conjRestIntertwinerOf uAB) (conjRestIntertwinerOf uCD)
  have hbdV := norm_matrix_spatialWavePairing_le hm (conjRestIntertwinerOf uAB)
    (conjRestIntertwinerOf uCD) (spatialNegWavePairing φ)
    (exists_bound_spatialNegWavePairing φ) a b
  have hintV := integrable_matrix_spatialWavePairing_aux hm (conjRestIntertwinerOf uAB)
    (conjRestIntertwinerOf uCD) (spatialNegWavePairing φ)
    (continuous_spatialNegWavePairing φ) (exists_bound_spatialNegWavePairing φ) a b
  have hlimU : Tendsto (fun ε : ℝ ↦
      if hε : 0 < ε then
        ∫ p : R3, (boostedU hm uAB p * (boostedU hm uCD p)ᴴ) a b *
          spacetimePosWavePairing m (tensorSchwartz (timeBump ε hε) φ) p *
          spacetimeNegWavePairing m (tensorSchwartz (timeBump ε hε) (spaceBump3 ε hε)) p
      else 0) (𝓝[>] 0)
      (𝓝 (∫ p : R3, (boostedU hm uAB p * (boostedU hm uCD p)ᴴ) a b *
        spatialPosWavePairing φ p)) := by
    let F : ℝ → R3 → ℂ := fun ε p ↦
      (boostedU hm uAB p * (boostedU hm uCD p)ᴴ) a b *
        (TPos ε p * spatialPosWavePairing φ p) * (TNeg ε p * SNeg ε p)
    have hev_eq : (fun ε : ℝ ↦ if hε : 0 < ε then
        ∫ p : R3, (boostedU hm uAB p * (boostedU hm uCD p)ᴴ) a b *
          spacetimePosWavePairing m (tensorSchwartz (timeBump ε hε) φ) p *
          spacetimeNegWavePairing m (tensorSchwartz (timeBump ε hε) (spaceBump3 ε hε)) p
        else 0) =ᶠ[𝓝[>] 0] fun ε ↦ ∫ p : R3, F ε p := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      split_ifs
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      dsimp only [F, TPos, TNeg, SNeg]
      split_ifs
      rw [spacetimePosWavePairing_tensorSchwartz, spacetimeNegWavePairing_tensorSchwartz]
    rw [tendsto_congr' hev_eq]
    refine tendsto_integral_filter_of_dominated_convergence (fun p ↦ KU * (1 + ‖p‖) ^ (-4 : ℝ))
      ?_ ?_ (integrable_one_add_norm_neg_four.const_mul KU) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hU_cont : Continuous (fun p : R3 ↦ (boostedU hm uAB p * (boostedU hm uCD p)ᴴ) a b) := by
        have hc1 : Continuous (fun p : R3 ↦ boostedU hm uAB p) :=
          (continuous_boostedU hm uAB).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 3 ↦ ℝ))
        have hc2 : Continuous (fun p : R3 ↦ boostedU hm uCD p) :=
          (continuous_boostedU hm uCD).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 3 ↦ ℝ))
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        fun_prop
      have hTP_cont : Continuous (fun p : R3 ↦ TPos ε p) := by
        have heq : (fun p : R3 ↦ TPos ε p) = fun p : R3 ↦
            ∫ t : ℝ, Complex.exp (((-1 : ℝ) : ℂ) * Complex.I *
              (massShellEnergy m p : ℂ) * (t : ℂ)) * timeBump ε hε t := by
          funext p; dsimp only [TPos]; split_ifs; simp
        rw [heq]; exact continuous_timeExpBump m (-1) ε hε
      have hTN_cont : Continuous (fun p : R3 ↦ TNeg ε p) := by
        have heq : (fun p : R3 ↦ TNeg ε p) = fun p : R3 ↦
            ∫ t : ℝ, Complex.exp (((1 : ℝ) : ℂ) * Complex.I *
              (massShellEnergy m p : ℂ) * (t : ℂ)) * timeBump ε hε t := by
          funext p; dsimp only [TNeg]; split_ifs; simp
        rw [heq]; exact continuous_timeExpBump m 1 ε hε
      have hSN_cont : Continuous (fun p : R3 ↦ SNeg ε p) := by
        have heq : (fun p : R3 ↦ SNeg ε p) = spatialNegWavePairing (spaceBump3 ε hε) := by
          funext p; dsimp only [SNeg]; split_ifs; rfl
        rw [heq]; exact continuous_spatialNegWavePairing (spaceBump3 ε hε)
      exact ((hU_cont.mul (hTP_cont.mul (continuous_spatialPosWavePairing φ))).mul
        (hTN_cont.mul hSN_cont)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      filter_upwards with p
      dsimp only [F]
      have hrew : (boostedU hm uAB p * (boostedU hm uCD p)ᴴ) a b *
          (TPos ε p * spatialPosWavePairing φ p) * (TNeg ε p * SNeg ε p) =
          ((boostedU hm uAB p * (boostedU hm uCD p)ᴴ) a b * spatialPosWavePairing φ p) *
            (TPos ε p * (TNeg ε p * SNeg ε p)) := by ring
      rw [hrew, norm_mul]
      have hfac : ‖TPos ε p * (TNeg ε p * SNeg ε p)‖ ≤ 1 := by
        rw [norm_mul, norm_mul]
        have h2 : ‖TNeg ε p‖ * ‖SNeg ε p‖ ≤ 1 :=
          (mul_le_mul (hTNeg_le ε hε p) (hSNeg_le ε hε p) (norm_nonneg _) zero_le_one).trans_eq
            (one_mul _)
        exact (mul_le_mul (hTPos_le ε hε p) h2 (by positivity) zero_le_one).trans_eq (one_mul _)
      exact (mul_le_mul (hbdU p) hfac (norm_nonneg _)
        (mul_nonneg (matrixSpatialWaveConst_nonneg _ _ _ _ _ _) (by positivity))).trans_eq
        (mul_one _)
    · filter_upwards with p
      have hlim : Tendsto (fun ε ↦ F ε p) (𝓝[>] 0)
          (𝓝 ((boostedU hm uAB p * (boostedU hm uCD p)ᴴ) a b *
            (1 * spatialPosWavePairing φ p) * (1 * 1))) :=
        (tendsto_const_nhds.mul ((hTPos_lim p).mul tendsto_const_nhds)).mul
          ((hTNeg_lim p).mul (hSNeg_lim p))
      simpa [F] using hlim
  have hlimV : Tendsto (fun ε : ℝ ↦
      if hε : 0 < ε then
        ∫ p : R3, (boostedV hm (conjRestIntertwinerOf uAB) p *
          (boostedV hm (conjRestIntertwinerOf uCD) p)ᴴ) a b *
          spacetimePosWavePairing m (tensorSchwartz (timeBump ε hε) (spaceBump3 ε hε)) p *
          spacetimeNegWavePairing m (tensorSchwartz (timeBump ε hε) φ) p
      else 0) (𝓝[>] 0)
      (𝓝 (∫ p : R3, (boostedV hm (conjRestIntertwinerOf uAB) p *
        (boostedV hm (conjRestIntertwinerOf uCD) p)ᴴ) a b *
        spatialNegWavePairing φ p)) := by
    let G : ℝ → R3 → ℂ := fun ε p ↦
      (boostedV hm (conjRestIntertwinerOf uAB) p *
        (boostedV hm (conjRestIntertwinerOf uCD) p)ᴴ) a b *
        (TPos ε p * SPos ε p) * (TNeg ε p * spatialNegWavePairing φ p)
    have hev_eq : (fun ε : ℝ ↦ if hε : 0 < ε then
        ∫ p : R3, (boostedV hm (conjRestIntertwinerOf uAB) p *
          (boostedV hm (conjRestIntertwinerOf uCD) p)ᴴ) a b *
          spacetimePosWavePairing m (tensorSchwartz (timeBump ε hε) (spaceBump3 ε hε)) p *
          spacetimeNegWavePairing m (tensorSchwartz (timeBump ε hε) φ) p
        else 0) =ᶠ[𝓝[>] 0] fun ε ↦ ∫ p : R3, G ε p := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      split_ifs
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      dsimp only [G, TPos, TNeg, SPos]
      split_ifs
      rw [spacetimePosWavePairing_tensorSchwartz, spacetimeNegWavePairing_tensorSchwartz]
    rw [tendsto_congr' hev_eq]
    refine tendsto_integral_filter_of_dominated_convergence (fun p ↦ KV * (1 + ‖p‖) ^ (-4 : ℝ))
      ?_ ?_ (integrable_one_add_norm_neg_four.const_mul KV) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hV_cont : Continuous (fun p : R3 ↦
          (boostedV hm (conjRestIntertwinerOf uAB) p *
            (boostedV hm (conjRestIntertwinerOf uCD) p)ᴴ) a b) := by
        have hc1 : Continuous (fun p : R3 ↦ boostedV hm (conjRestIntertwinerOf uAB) p) :=
          (continuous_boostedV hm _).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 3 ↦ ℝ))
        have hc2 : Continuous (fun p : R3 ↦ boostedV hm (conjRestIntertwinerOf uCD) p) :=
          (continuous_boostedV hm _).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 3 ↦ ℝ))
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        fun_prop
      have hTP_cont : Continuous (fun p : R3 ↦ TPos ε p) := by
        have heq : (fun p : R3 ↦ TPos ε p) = fun p : R3 ↦
            ∫ t : ℝ, Complex.exp (((-1 : ℝ) : ℂ) * Complex.I *
              (massShellEnergy m p : ℂ) * (t : ℂ)) * timeBump ε hε t := by
          funext p; dsimp only [TPos]; split_ifs; simp
        rw [heq]; exact continuous_timeExpBump m (-1) ε hε
      have hTN_cont : Continuous (fun p : R3 ↦ TNeg ε p) := by
        have heq : (fun p : R3 ↦ TNeg ε p) = fun p : R3 ↦
            ∫ t : ℝ, Complex.exp (((1 : ℝ) : ℂ) * Complex.I *
              (massShellEnergy m p : ℂ) * (t : ℂ)) * timeBump ε hε t := by
          funext p; dsimp only [TNeg]; split_ifs; simp
        rw [heq]; exact continuous_timeExpBump m 1 ε hε
      have hSP_cont : Continuous (fun p : R3 ↦ SPos ε p) := by
        have heq : (fun p : R3 ↦ SPos ε p) = spatialPosWavePairing (spaceBump3 ε hε) := by
          funext p; dsimp only [SPos]; split_ifs; rfl
        rw [heq]; exact continuous_spatialPosWavePairing (spaceBump3 ε hε)
      exact ((hV_cont.mul (hTP_cont.mul hSP_cont)).mul
        (hTN_cont.mul (continuous_spatialNegWavePairing φ))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      filter_upwards with p
      dsimp only [G]
      have hrew : (boostedV hm (conjRestIntertwinerOf uAB) p *
            (boostedV hm (conjRestIntertwinerOf uCD) p)ᴴ) a b *
          (TPos ε p * SPos ε p) * (TNeg ε p * spatialNegWavePairing φ p) =
          ((boostedV hm (conjRestIntertwinerOf uAB) p *
            (boostedV hm (conjRestIntertwinerOf uCD) p)ᴴ) a b * spatialNegWavePairing φ p) *
            (TPos ε p * (SPos ε p * TNeg ε p)) := by ring
      rw [hrew, norm_mul]
      have hfac : ‖TPos ε p * (SPos ε p * TNeg ε p)‖ ≤ 1 := by
        rw [norm_mul, norm_mul]
        have h2 : ‖SPos ε p‖ * ‖TNeg ε p‖ ≤ 1 :=
          (mul_le_mul (hSPos_le ε hε p) (hTNeg_le ε hε p) (norm_nonneg _) zero_le_one).trans_eq
            (one_mul _)
        exact (mul_le_mul (hTPos_le ε hε p) h2 (by positivity) zero_le_one).trans_eq (one_mul _)
      have hVbd : ‖(boostedV hm (conjRestIntertwinerOf uAB) p *
            (boostedV hm (conjRestIntertwinerOf uCD) p)ᴴ) a b * spatialNegWavePairing φ p‖ ≤
          KV * (1 + ‖p‖) ^ (-4 : ℝ) := by
        simpa only [boostedV_def, boostedU_def] using hbdV p
      exact (mul_le_mul hVbd hfac (norm_nonneg _)
        (mul_nonneg (matrixSpatialWaveConst_nonneg _ _ _ _ _ _) (by positivity))).trans_eq
        (mul_one _)
    · filter_upwards with p
      have hlim : Tendsto (fun ε ↦ G ε p) (𝓝[>] 0)
          (𝓝 ((boostedV hm (conjRestIntertwinerOf uAB) p *
            (boostedV hm (conjRestIntertwinerOf uCD) p)ᴴ) a b *
            (1 * 1) * (1 * spatialNegWavePairing φ p))) :=
        (tendsto_const_nhds.mul ((hTPos_lim p).mul (hSPos_lim p))).mul
          ((hTNeg_lim p).mul tendsto_const_nhds)
      simpa [G] using hlim
  have hcomb := ((tendsto_const_nhds (x := κAB * star κCD)).mul hlimU).sub
    ((tendsto_const_nhds (x := σ * (lamAB * star lamCD))).mul hlimV)
  have hev_main : (fun ε : ℝ ↦ if hε : 0 < ε then
        let f := tensorSchwartz (timeBump ε hε) φ
        let g := tensorSchwartz (timeBump ε hε) (spaceBump3 ε hε)
        κAB * star κCD * (∫ p : R3,
            (boostedU hm uAB p * (boostedU hm uCD p)ᴴ) a b *
              spacetimePosWavePairing m f p * spacetimeNegWavePairing m g p) -
          σ * (lamAB * star lamCD) * (∫ p : R3,
            (boostedV hm (conjRestIntertwinerOf uAB) p *
              (boostedV hm (conjRestIntertwinerOf uCD) p)ᴴ) a b *
              spacetimePosWavePairing m g p * spacetimeNegWavePairing m f p)
      else 0) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦
        κAB * star κCD * (if hε : 0 < ε then
          ∫ p : R3, (boostedU hm uAB p * (boostedU hm uCD p)ᴴ) a b *
            spacetimePosWavePairing m (tensorSchwartz (timeBump ε hε) φ) p *
            spacetimeNegWavePairing m (tensorSchwartz (timeBump ε hε) (spaceBump3 ε hε)) p
          else 0) -
        σ * (lamAB * star lamCD) * (if hε : 0 < ε then
          ∫ p : R3, (boostedV hm (conjRestIntertwinerOf uAB) p *
            (boostedV hm (conjRestIntertwinerOf uCD) p)ᴴ) a b *
            spacetimePosWavePairing m (tensorSchwartz (timeBump ε hε) (spaceBump3 ε hε)) p *
            spacetimeNegWavePairing m (tensorSchwartz (timeBump ε hε) φ) p
          else 0) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    split_ifs
    rfl
  have hlim_eq :
      κAB * star κCD * (∫ p : R3, (boostedU hm uAB p * (boostedU hm uCD p)ᴴ) a b *
          spatialPosWavePairing φ p) -
        σ * (lamAB * star lamCD) * (∫ p : R3,
          (boostedV hm (conjRestIntertwinerOf uAB) p *
            (boostedV hm (conjRestIntertwinerOf uCD) p)ᴴ) a b *
          spatialNegWavePairing φ p) =
      ∫ p : R3,
        (κAB * star κCD * (boostedU hm uAB p * (boostedU hm uCD p)ᴴ) a b *
            spatialPosWavePairing φ p -
          σ * (lamAB * star lamCD) *
            (boostedV hm (conjRestIntertwinerOf uAB) p *
              (boostedV hm (conjRestIntertwinerOf uCD) p)ᴴ) a b *
            spatialNegWavePairing φ p) := by
    have hU' : Integrable (fun p : R3 ↦
        κAB * star κCD * ((boostedU hm uAB p * (boostedU hm uCD p)ᴴ) a b *
          spatialPosWavePairing φ p)) volume :=
      hintU.const_mul (κAB * star κCD)
    have hV' : Integrable (fun p : R3 ↦
        σ * (lamAB * star lamCD) *
          ((boostedV hm (conjRestIntertwinerOf uAB) p *
            (boostedV hm (conjRestIntertwinerOf uCD) p)ᴴ) a b *
          spatialNegWavePairing φ p)) volume := by
      simpa only [boostedV_def, boostedU_def] using
        hintV.const_mul (σ * (lamAB * star lamCD))
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hU' hV']
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    ring
  rw [hlim_eq] at hcomb
  exact hcomb.congr' hev_main.symm

/-! ### 5. Spatial Rescaling and Equal-Time Distributional Equivalence -/

private def spatialRescaleCLE (c : ℝ) (hc : c ≠ 0) : R3 ≃L[ℝ] R3 where
  toFun z := c • z
  invFun z := c⁻¹ • z
  map_add' x y := smul_add c x y
  map_smul' r x := by simp [smul_comm c r x]
  left_inv x := by simp [smul_smul, hc]
  right_inv x := by simp [smul_smul, hc]
  continuous_toFun := continuous_id.const_smul c
  continuous_invFun := continuous_id.const_smul c⁻¹

/-- Spatial rescaling `z ↦ ψ (c • z)` on 3D Schwartz space for `c ≠ 0`. -/
def spatialRescaleSchwartz (c : ℝ) (hc : c ≠ 0)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) :
    𝓢(EuclideanSpace ℝ (Fin 3), ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (spatialRescaleCLE c hc) ψ

/-- Evaluation formula for `spatialRescaleSchwartz`. -/
theorem spatialRescaleSchwartz_apply (c : ℝ) (hc : c ≠ 0)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) (z : EuclideanSpace ℝ (Fin 3)) :
    spatialRescaleSchwartz c hc ψ z = ψ (c • z) := by
  rfl

/-- Spatial rescaling preserves non-membership of `0` in `tsupport`. -/
theorem zero_not_mem_tsupport_spatialRescale (c : ℝ) (hc : c ≠ 0)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    (hψ : (0 : EuclideanSpace ℝ (Fin 3)) ∉ tsupport (ψ : EuclideanSpace ℝ (Fin 3) → ℂ)) :
    (0 : EuclideanSpace ℝ (Fin 3)) ∉
      tsupport (spatialRescaleSchwartz c hc ψ : EuclideanSpace ℝ (Fin 3) → ℂ) := by
  rw [notMem_tsupport_iff_eventuallyEq] at hψ ⊢
  have hnhds : Filter.Tendsto (spatialRescaleCLE c hc) (𝓝 0) (𝓝 0) := by
    have hc0 : ContinuousAt (spatialRescaleCLE c hc) 0 :=
      (spatialRescaleCLE c hc).continuous.continuousAt
    rwa [ContinuousAt, map_zero] at hc0
  exact (hψ.filter_mono hnhds).mono fun x hx ↦ by
    simpa [spatialRescaleSchwartz, SchwartzMap.compCLMOfContinuousLinearEquiv_apply] using hx

private theorem eval_neg_fin3 (R : MvPolynomial (Fin 3) ℂ) (p : Fin 3 → ℝ) :
    MvPolynomial.eval (fun i ↦ ((-p) i : ℂ)) R =
      MvPolynomial.eval (fun i ↦ (p i : ℂ))
        (MvPolynomial.aeval (fun i : Fin 3 ↦ (-MvPolynomial.X i : MvPolynomial (Fin 3) ℂ)) R) := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, map_mul, hf, MvPolynomial.aeval_X, map_neg, MvPolynomial.eval_X,
      MvPolynomial.eval_X, Pi.neg_apply, Complex.ofReal_neg]

private theorem boostedU_mul_conjTranspose_entry_eq {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    {uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    (huAB : IsRestIntertwiner dA dB dj uAB) (huCD : IsRestIntertwiner dC dD dj uCD)
    (a : Fin (dA + 1) × Fin (dB + 1)) (b : Fin (dC + 1) × Fin (dD + 1)) (p : R3) :
    (boostedU hm uAB p * (boostedU hm uCD p)ᴴ) a b =
      deltaPlusSymbol m p *
          MvPolynomial.eval (fun i ↦ (p i : ℂ))
            (massShellPolyEven m (spinSumPoly hm huAB huCD a b)) +
        MvPolynomial.eval (fun i ↦ (p i : ℂ))
          (massShellPolyOdd m (spinSumPoly hm huAB huCD a b)) := by
  have hE_ne : (2 * massShellEnergy m p : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos two_pos (massShellEnergy_pos hm p)).ne'
  have hs := congrFun₂ (spinSum_def hm uAB uCD p) a b
  have hev := congrFun₂ (spinSumPoly_eval_massShellVec hm huAB huCD p) a b
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at hs hev
  have hdecomp := eval_eq_massShellPolyEven_add_two_mul_energy_mul_odd m
    (spinSumPoly hm huAB huCD a b) p
  have hprod :
      (2 * massShellEnergy m p : ℂ) * (boostedU hm uAB p * (boostedU hm uCD p)ᴴ) a b =
        MvPolynomial.eval (fun i ↦ (p i : ℂ))
            (massShellPolyEven m (spinSumPoly hm huAB huCD a b)) +
          (2 * massShellEnergy m p : ℂ) *
            MvPolynomial.eval (fun i ↦ (p i : ℂ))
              (massShellPolyOdd m (spinSumPoly hm huAB huCD a b)) := by
    rw [← hs, ← hev, hdecomp]
  have hinv : deltaPlusSymbol m p * (2 * massShellEnergy m p : ℂ) = 1 := by
    rw [deltaPlusSymbol_apply]
    exact_mod_cast inv_mul_cancel₀ (mul_pos two_pos (massShellEnergy_pos hm p)).ne'
  calc (boostedU hm uAB p * (boostedU hm uCD p)ᴴ) a b
      = (deltaPlusSymbol m p * (2 * massShellEnergy m p : ℂ)) *
          (boostedU hm uAB p * (boostedU hm uCD p)ᴴ) a b := by rw [hinv, one_mul]
    _ = deltaPlusSymbol m p *
          ((2 * massShellEnergy m p : ℂ) * (boostedU hm uAB p * (boostedU hm uCD p)ᴴ) a b) := by
        ring
    _ = deltaPlusSymbol m p *
          (MvPolynomial.eval (fun i ↦ (p i : ℂ))
              (massShellPolyEven m (spinSumPoly hm huAB huCD a b)) +
            (2 * massShellEnergy m p : ℂ) *
              MvPolynomial.eval (fun i ↦ (p i : ℂ))
                (massShellPolyOdd m (spinSumPoly hm huAB huCD a b))) := by rw [hprod]
    _ = deltaPlusSymbol m p *
            MvPolynomial.eval (fun i ↦ (p i : ℂ))
              (massShellPolyEven m (spinSumPoly hm huAB huCD a b)) +
          (deltaPlusSymbol m p * (2 * massShellEnergy m p : ℂ)) *
            MvPolynomial.eval (fun i ↦ (p i : ℂ))
              (massShellPolyOdd m (spinSumPoly hm huAB huCD a b)) := by ring
    _ = deltaPlusSymbol m p *
            MvPolynomial.eval (fun i ↦ (p i : ℂ))
              (massShellPolyEven m (spinSumPoly hm huAB huCD a b)) +
          MvPolynomial.eval (fun i ↦ (p i : ℂ))
            (massShellPolyOdd m (spinSumPoly hm huAB huCD a b)) := by rw [hinv, one_mul]

private theorem boostedV_mul_conjTranspose_entry_eq {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    {uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    (huAB : IsRestIntertwiner dA dB dj uAB) (huCD : IsRestIntertwiner dC dD dj uCD)
    (a : Fin (dA + 1) × Fin (dB + 1)) (b : Fin (dC + 1) × Fin (dD + 1)) (p : R3) :
    (boostedV hm (conjRestIntertwinerOf uAB) p *
        (boostedV hm (conjRestIntertwinerOf uCD) p)ᴴ) a b =
      deltaPlusSymbol m p *
          MvPolynomial.eval (fun i ↦ (p i : ℂ))
            (massShellPolyEven m (spinSumPoly hm huAB huCD a b)) +
        MvPolynomial.eval (fun i ↦ (p i : ℂ))
          (massShellPolyOdd m (spinSumPoly hm huAB huCD a b)) := by
  have hE_ne : (2 * massShellEnergy m p : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos two_pos (massShellEnergy_pos hm p)).ne'
  have hs1 := congrFun₂ (spinSum_def hm uAB uCD p) a b
  have hs2 := congrFun₂ (spinSum_eq_boostedV hm uAB uCD p) a b
  simp only [Matrix.smul_apply, smul_eq_mul] at hs1 hs2
  have heq : (boostedV hm (conjRestIntertwinerOf uAB) p *
      (boostedV hm (conjRestIntertwinerOf uCD) p)ᴴ) a b =
      (boostedU hm uAB p * (boostedU hm uCD p)ᴴ) a b :=
    mul_left_cancel₀ hE_ne (hs2.symm.trans hs1)
  rw [heq]
  exact boostedU_mul_conjTranspose_entry_eq hm huAB huCD a b p

private theorem spatialPosWavePairing_eq_fourier_rescale (φ ψ : 𝓢(R3, ℂ))
    (hφψ : ∀ z : R3, φ z = ψ (-(2 * Real.pi)⁻¹ • z)) (p : R3) :
    spatialPosWavePairing φ p = (((2 * Real.pi : ℝ) ^ 3 : ℝ) : ℂ) * 𝓕 ψ p := by
  let R : ℝ := -(2 * Real.pi)⁻¹
  let f : R3 → ℂ := fun w ↦
    Complex.exp (((-2 * Real.pi * ⟪w, p⟫ : ℝ) : ℂ) * Complex.I) • ψ w
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have hcongr : (fun z : R3 ↦ Complex.exp (Complex.I * (⟪p, z⟫ : ℂ)) * φ z) =
      fun z ↦ f (R • z) := by
    funext z
    dsimp only [f]
    rw [hφψ z, smul_eq_mul]
    have hinner : -2 * Real.pi * ⟪R • z, p⟫ = ⟪p, z⟫ := by
      dsimp only [R]
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm z p]
      field_simp [h2pi]
    rw [hinner, mul_comm Complex.I]
  rw [spatialPosWavePairing_apply, hcongr, Measure.integral_comp_smul volume f R,
    finrank_euclideanSpace_fin]
  have habs : |(R ^ 3)⁻¹| = (2 * Real.pi) ^ 3 := by
    have hpow : (R ^ 3)⁻¹ = -((2 * Real.pi) ^ 3) := by
      dsimp only [R]
      field_simp [h2pi]
    rw [hpow, abs_neg, abs_of_pos (pow_pos Real.two_pi_pos 3)]
  have hF : ∫ w : R3, f w = 𝓕 ψ p := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  rw [habs, hF, Complex.real_smul]

/-- Equivalence between the equal-time Fock commutator momentum integral and
`equalTimeCommutatorDist` under the spatial rescaling `φ z = ψ (-(2π)⁻¹ • z)`. -/
theorem fieldCommutatorEqualTimeIntegral_eq_equalTimeCommutatorDist {dA dB dC dD dj : ℕ} {m : ℝ}
    (hm : 0 < m)
    {uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    (huAB : IsRestIntertwiner dA dB dj uAB) (huCD : IsRestIntertwiner dC dD dj uCD)
    (σ κAB lamAB κCD lamCD : ℂ)
    (a : Fin (dA + 1) × Fin (dB + 1)) (b : Fin (dC + 1) × Fin (dD + 1))
    (φ ψ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    (hφψ : ∀ z : EuclideanSpace ℝ (Fin 3), φ z = ψ (-(2 * Real.pi)⁻¹ • z)) :
    (∫ p : EuclideanSpace ℝ (Fin 3),
        (κAB * star κCD * (boostedU hm uAB p * (boostedU hm uCD p)ᴴ) a b *
            spatialPosWavePairing φ p -
          σ * (lamAB * star lamCD) *
            (boostedV hm (conjRestIntertwinerOf uAB) p *
              (boostedV hm (conjRestIntertwinerOf uCD) p)ᴴ) a b *
            spatialNegWavePairing φ p)) =
      (((2 * Real.pi : ℝ) ^ 3 : ℝ) : ℂ) *
        equalTimeCommutatorDist m
          (massShellPolyEven m (spinSumPoly hm huAB huCD a b))
          (massShellPolyOdd m (spinSumPoly hm huAB huCD a b))
          (κAB * star κCD - σ * (-1 : ℂ) ^ (dA + dD) * (lamAB * star lamCD))
          (κAB * star κCD + σ * (-1 : ℂ) ^ (dA + dD) * (lamAB * star lamCD))
          ψ := by
  let P₀ := massShellPolyEven m (spinSumPoly hm huAB huCD a b)
  let Q₀ := massShellPolyOdd m (spinSumPoly hm huAB huCD a b)
  have hIntU_raw := integrable_fieldCommutatorEqualTimeDist hm uAB uCD 1 1 0 1 0 a b φ
  let gU : R3 → ℂ := fun p ↦
    (boostedU hm uAB p * (boostedU hm uCD p)ᴴ) a b * spatialPosWavePairing φ p
  have hIntU : Integrable gU volume := by
    simpa only [gU, one_mul, star_one, mul_one, mul_zero, zero_mul, sub_zero] using hIntU_raw
  have hIntV_raw := integrable_fieldCommutatorEqualTimeDist hm uAB uCD (-1) 0 1 0 1 a b φ
  let gV : R3 → ℂ := fun p ↦
    (boostedV hm (conjRestIntertwinerOf uAB) p *
      (boostedV hm (conjRestIntertwinerOf uCD) p)ᴴ) a b * spatialNegWavePairing φ p
  have hIntV : Integrable gV volume := by
    refine hIntV_raw.congr (Filter.Eventually.of_forall fun p ↦ ?_)
    simp [gV]
  have hU_mul : Integrable (fun p : R3 ↦ κAB * star κCD * gU p) volume := hIntU.const_mul _
  have hV_mul : Integrable (fun p : R3 ↦ σ * (lamAB * star lamCD) * gV p) volume :=
    hIntV.const_mul _
  have hsplit : (∫ p : R3,
        (κAB * star κCD * (boostedU hm uAB p * (boostedU hm uCD p)ᴴ) a b *
            spatialPosWavePairing φ p -
          σ * (lamAB * star lamCD) *
            (boostedV hm (conjRestIntertwinerOf uAB) p *
              (boostedV hm (conjRestIntertwinerOf uCD) p)ᴴ) a b *
            spatialNegWavePairing φ p)) =
      (∫ p : R3, κAB * star κCD * gU p) -
        (∫ p : R3, σ * (lamAB * star lamCD) * gV p) := by
    rw [← integral_sub hU_mul hV_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [gU, gV]; ring
  rw [hsplit]
  have hV_neg : (∫ p : R3, σ * (lamAB * star lamCD) * gV p) =
      ∫ p : R3, σ * (lamAB * star lamCD) * gV (-p) :=
    (MeasureTheory.integral_neg_eq_self (fun p : R3 ↦ σ * (lamAB * star lamCD) * gV p)
      volume).symm
  rw [hV_neg, ← integral_sub hU_mul hV_mul.comp_neg, equalTimeCommutatorDist_apply,
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  have hU_entry := boostedU_mul_conjTranspose_entry_eq hm huAB huCD a b p
  have hV_entry := boostedV_mul_conjTranspose_entry_eq hm huAB huCD a b (-p)
  have hSNeg : spatialNegWavePairing φ (-p) = spatialPosWavePairing φ p := by
    rw [spatialNegWavePairing_eq_fourier, spatialPosWavePairing_eq_fourier, smul_neg, neg_smul]
  have hDelta : deltaPlusSymbol m (-p) = deltaPlusSymbol m p := by
    rw [deltaPlusSymbol_apply, deltaPlusSymbol_apply, WithLp.ofLp_neg, massShellEnergy_neg]
  have hP₀_par := parity_massShellPolyEven m (spinSumPoly hm huAB huCD a b)
    ((-1 : ℂ) ^ (dA + dD)) (spinSumPoly_parity hm huAB huCD a b)
  have hQ₀_par := parity_massShellPolyOdd m (spinSumPoly hm huAB huCD a b)
    ((-1 : ℂ) ^ (dA + dD)) (spinSumPoly_parity hm huAB huCD a b)
  have hP₀_neg : MvPolynomial.eval (fun i ↦ ((-p) i : ℂ)) P₀ =
      (-1 : ℂ) ^ (dA + dD) * MvPolynomial.eval (fun i ↦ (p i : ℂ)) P₀ := by
    change MvPolynomial.eval (fun i ↦ ((-(p : Fin 3 → ℝ)) i : ℂ)) P₀ = _
    rw [eval_neg_fin3, show P₀ = massShellPolyEven m (spinSumPoly hm huAB huCD a b) from rfl,
      hP₀_par, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
  have hQ₀_neg : MvPolynomial.eval (fun i ↦ ((-p) i : ℂ)) Q₀ =
      -((-1 : ℂ) ^ (dA + dD)) * MvPolynomial.eval (fun i ↦ (p i : ℂ)) Q₀ := by
    change MvPolynomial.eval (fun i ↦ ((-(p : Fin 3 → ℝ)) i : ℂ)) Q₀ = _
    rw [eval_neg_fin3, show Q₀ = massShellPolyOdd m (spinSumPoly hm huAB huCD a b) from rfl,
      hQ₀_par, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
  have hFour := spatialPosWavePairing_eq_fourier_rescale φ ψ hφψ p
  dsimp only [gU, gV]
  rw [hU_entry, hV_entry, hSNeg, hDelta, hP₀_neg, hQ₀_neg, hFour]
  ring

end Papers.arxiv_2304_11394
