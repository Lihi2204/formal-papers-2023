module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Talalov, "The turbulence development
   at its initial stage: a scenario based on the idea of vortices decay", arXiv:2303.05908 (v3),
   https://arxiv.org/abs/2303.05908, DOI: https://doi.org/10.1063/5.0145537. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05908.SingleVortexSpace
public import Papers.arxiv_2303_05908.CoveringFockSpace
public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.Analysis.UnboundedOperator.Multiplication
public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem

import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Single-Vortex Quantization Postulates and Free Quantum Hamiltonian

Formalization of the single-vortex quantization postulates ($q_{x,y,z} \mapsto q_{x,y,z} \otimes
\hat{I}_b$, $p_{x,y,z} \mapsto -i\hbar \partial_{q_{x,y,z}} \otimes \hat{I}_b$, and
$b \mapsto \sqrt{\hbar / (t_0 \mathcal{E}_0)} (\hat{I}_{pq} \otimes \hat{b})$), momentum and
position operators, free single-vortex Hamiltonian $\hat{H}_1$, and absence of point eigenvalues
from Section 3 of S. V. Talalov, *The turbulence development at its initial stage: a scenario
based on the idea of vortices decay* (`arXiv:2303.05908v3`, https://arxiv.org/abs/2303.05908),
verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_05908.coordMultOp`, `Papers.arxiv_2303_05908.positionToMomentumEquiv`,
  `Papers.arxiv_2303_05908.positionCompOp`,
  `Papers.arxiv_2303_05908.isSelfAdjoint_positionCompOp`: momentum-space position operators via
  the $\hbar$-scaled unitary Bochner–Plancherel transform.
* `Papers.arxiv_2303_05908.momentumCompOp`,
  `Papers.arxiv_2303_05908.isSelfAdjoint_momentumCompOp`,
  `Papers.arxiv_2303_05908.momentumCompOp_positionToMomentumEquiv_schwartz`,
  `Papers.arxiv_2303_05908.coeFn_unitaryConj_symm_momentumCompOp_schwartz`,
  `Papers.arxiv_2303_05908.positionCompOp_momentumCompOp_commutator_schwartz`,
  `Papers.arxiv_2303_05908.momentumSqOp`, `Papers.arxiv_2303_05908.isSelfAdjoint_momentumSqOp`,
  `Papers.arxiv_2303_05908.isNonnegative_momentumSqOp`,
  `Papers.arxiv_2303_05908.momentumSqOp_eq_sum_sq_momentumCompOp`: momentum multiplication
  operators $\hat{p}_j$, Schwartz-space differential action $-i\hbar \partial_{q_j}$ and canonical
  commutation relations $[\hat{q}_j, \hat{p}_k] = i\hbar\delta_{jk}$, and squared momentum
  $\hat{\boldsymbol{p}}^2 = \sum_{j=0}^2 \hat{p}_j^2$.
* `Papers.arxiv_2303_05908.singleVortexPositionOp`,
  `Papers.arxiv_2303_05908.singleVortexMomentumOp`,
  `Papers.arxiv_2303_05908.singleVortexPositionOp_singleVortexMomentumOp_commutator_schwartz`,
  `Papers.arxiv_2303_05908.singleVortexOscAmplitudeOp`,
  `Papers.arxiv_2303_05908.singleVortexOscCreateAmplitudeOp`,
  `Papers.arxiv_2303_05908.singleVortexOscCommutator_singleVortexKet`,
  `Papers.arxiv_2303_05908.internalEnergyQuantumSpacing_eq`: lifted single-vortex quantization
  operators on $\boldsymbol{H}_1$, formal adjointness, Heisenberg and scaled internal CCR, and
  classical-to-quantum internal energy spacing identity.
* `Papers.arxiv_2303_05908.singleVortexDispersion`,
  `Papers.arxiv_2303_05908.singleVortexModeOp`,
  `Papers.arxiv_2303_05908.singleVortexHamiltonian`,
  `Papers.arxiv_2303_05908.isSelfAdjoint_singleVortexHamiltonian`,
  `Papers.arxiv_2303_05908.isNonnegative_singleVortexHamiltonian`,
  `Papers.arxiv_2303_05908.singleVortexHamiltonian_singleVortexKet_oscKet`,
  `Papers.arxiv_2303_05908.singleVortexHamiltonian_no_eigenvalues`: single-vortex dispersion,
  self-adjoint non-negative Hamiltonian $\hat{H}_1$, action on $\varphi \otimes |n\rangle$, and
  purely continuous spectrum (absence of eigenvalues) for $\mu_0 > 0$.

## Source correspondence

Corresponds to `Talalov_2023_revised2.tex` (`arXiv:2303.05908v3`), Section 2 (classical internal
energy $\beta_2 \mathcal{E}_0 |b|^2$, lines 200–203) and Section 3 (Eq. (8) at line 219,
single-vortex quantization postulates at lines 233–236, and single-particle dispersion).

## Formalization Notes

`positionToMomentumEquiv` composes `MeasureTheory.Lp.bochnerPlancherelEquiv` (which uses the
angular-frequency kernel $(2\pi)^{-3/2} e^{-i\langle \boldsymbol{q}, \boldsymbol{\xi}\rangle}$)
with unitary dilation by $\hbar^{-1}$, yielding $(2\pi|\hbar|)^{-3/2} e^{-i\langle \boldsymbol{q},
\boldsymbol{p}\rangle/\hbar}$. Consequently, `momentumCompOp j` corresponds under
`positionToMomentumEquiv` to $-i\hbar \partial_{q_j}$ with exact unit proportionality (no $2\pi$
discrepancy), verified on Schwartz space by `momentumCompOp_positionToMomentumEquiv_schwartz`,
`positionCompOp_momentumCompOp_commutator_schwartz`, and
`singleVortexPositionOp_singleVortexMomentumOp_commutator_schwartz`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory PaperLib Set Submodule
open scoped ComplexConjugate ENNReal FourierTransform InnerProductSpace LinearPMap NNReal
open scoped RealInnerProductSpace SchwartzMap TensorProduct Topology

namespace Papers.arxiv_2303_05908

/-! ### 1. Position, Momentum, and Single-Vortex Quantization Postulates -/

section QuantizationPostulates

/-- Non-negativity of a real-valued `L²` multiplication operator. -/
theorem isNonnegative_l2MultOp_ofReal {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {ψ : α → ℝ} (hψ : ∀ x, 0 ≤ ψ x) :
    (MeasureTheory.l2MultOp μ (fun x ↦ (ψ x : ℂ))).IsNonnegative := by
  rw [LinearPMap.isNonnegative_iff]; intro f
  rw [RCLike.re_to_complex, MeasureTheory.L2.inner_def, ← Complex.reCLM_apply,
    ← ContinuousLinearMap.integral_comp_comm Complex.reCLM (MeasureTheory.L2.integrable_inner _ _)]
  refine integral_nonneg_of_ae (Filter.Eventually.mono (MeasureTheory.l2MultOp_apply_ae μ
    (fun x ↦ (ψ x : ℂ)) f) fun x hx ↦ ?_)
  simp only [Pi.zero_apply, Complex.reCLM_apply, hx, RCLike.inner_apply]
  rw [mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (hψ x) (Complex.normSq_nonneg _)

/-- Position-space $j$-th coordinate multiplication operator $q_j$ on
$L^2(\mathbb{R}^3; \mathbb{C})$. -/
def coordMultOp (j : Fin 3) : MomentumHilbert →ₗ.[ℂ] MomentumHilbert :=
  MeasureTheory.l2MultOp (volume : Measure (EuclideanSpace ℝ (Fin 3)))
    (fun q : EuclideanSpace ℝ (Fin 3) ↦ (q j : ℂ))

/-- Unfolding lemma for `coordMultOp`. -/
theorem coordMultOp_def (j : Fin 3) :
    coordMultOp j = MeasureTheory.l2MultOp (volume : Measure (EuclideanSpace ℝ (Fin 3)))
      (fun q : EuclideanSpace ℝ (Fin 3) ↦ (q j : ℂ)) := by rfl

/-- Domain characterization for `coordMultOp`. -/
@[simp] theorem coordMultOp_domain (j : Fin 3) :
    (coordMultOp j).domain = MeasureTheory.l2MultOpDomain
      (volume : Measure (EuclideanSpace ℝ (Fin 3)))
      (fun q : EuclideanSpace ℝ (Fin 3) ↦ (q j : ℂ)) := by rfl

/-- Almost-everywhere evaluation of `coordMultOp j`. -/
theorem coordMultOp_apply_ae (j : Fin 3) (ψ : (coordMultOp j).domain) :
    (coordMultOp j ψ : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
      fun q ↦ (q j : ℂ) * (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) q := by
  exact MeasureTheory.l2MultOp_apply_ae _ _ ψ

/-- Self-adjointness of `coordMultOp j`. -/
theorem isSelfAdjoint_coordMultOp (j : Fin 3) : IsSelfAdjoint (coordMultOp j) := by
  exact MeasureTheory.isSelfAdjoint_l2MultOp_ofReal
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).measurable.aemeasurable

/-- Unitary $\hbar$-scaled Bochner–Plancherel Fourier equivalence mapping position-space
wavefunctions to momentum-space wavefunctions for $\hbar \neq 0$. -/
def positionToMomentumEquiv (ℏ : ℝ) (hℏ : ℏ ≠ 0) : MomentumHilbert ≃ₗᵢ[ℂ] MomentumHilbert :=
  (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ).trans
    (MeasureTheory.Lp.dilateLinearIsometryEquiv (EuclideanSpace ℝ (Fin 3)) ℂ ℏ⁻¹ (inv_ne_zero hℏ))

/-- Unfolding lemma for `positionToMomentumEquiv`. -/
theorem positionToMomentumEquiv_def (ℏ : ℝ) (hℏ : ℏ ≠ 0) :
    positionToMomentumEquiv ℏ hℏ =
      (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ).trans
        (MeasureTheory.Lp.dilateLinearIsometryEquiv (EuclideanSpace ℝ (Fin 3)) ℂ ℏ⁻¹
          (inv_ne_zero hℏ)) := by rfl

/-- $j$-th position component operator $\hat{q}_j$ on `MomentumHilbert` in momentum
representation, conjugated via `positionToMomentumEquiv ℏ hℏ`. -/
def positionCompOp (ℏ : ℝ) (hℏ : ℏ ≠ 0) (j : Fin 3) : MomentumHilbert →ₗ.[ℂ] MomentumHilbert :=
  LinearPMap.unitaryConj (positionToMomentumEquiv ℏ hℏ) (coordMultOp j)

/-- Unfolding lemma for `positionCompOp`. -/
theorem positionCompOp_def (ℏ : ℝ) (hℏ : ℏ ≠ 0) (j : Fin 3) :
    positionCompOp ℏ hℏ j =
      LinearPMap.unitaryConj (positionToMomentumEquiv ℏ hℏ) (coordMultOp j) := by rfl

/-- Self-adjointness of each position component operator `positionCompOp ℏ hℏ j`. -/
theorem isSelfAdjoint_positionCompOp (ℏ : ℝ) (hℏ : ℏ ≠ 0) (j : Fin 3) :
    IsSelfAdjoint (positionCompOp ℏ hℏ j) := by
  exact LinearPMap.isSelfAdjoint_unitaryConj (isSelfAdjoint_coordMultOp j)

/-- $j$-th momentum component operator $\hat{p}_j$ on `MomentumHilbert` ($j \in \{0, 1, 2\}$). -/
def momentumCompOp (j : Fin 3) : MomentumHilbert →ₗ.[ℂ] MomentumHilbert :=
  MeasureTheory.l2MultOp (volume : Measure (EuclideanSpace ℝ (Fin 3)))
    (fun p : EuclideanSpace ℝ (Fin 3) ↦ (p j : ℂ))

/-- Unfolding lemma for `momentumCompOp`. -/
theorem momentumCompOp_def (j : Fin 3) :
    momentumCompOp j = MeasureTheory.l2MultOp (volume : Measure (EuclideanSpace ℝ (Fin 3)))
      (fun p : EuclideanSpace ℝ (Fin 3) ↦ (p j : ℂ)) := by rfl

/-- Domain characterization for `momentumCompOp`. -/
@[simp] theorem momentumCompOp_domain (j : Fin 3) :
    (momentumCompOp j).domain = MeasureTheory.l2MultOpDomain
      (volume : Measure (EuclideanSpace ℝ (Fin 3)))
      (fun p : EuclideanSpace ℝ (Fin 3) ↦ (p j : ℂ)) := by rfl

/-- Almost-everywhere action of `momentumCompOp j`. -/
theorem momentumCompOp_apply_ae (j : Fin 3) (φ : (momentumCompOp j).domain) :
    (momentumCompOp j φ : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
      fun p ↦ (p j : ℂ) * (φ : EuclideanSpace ℝ (Fin 3) → ℂ) p := by
  exact MeasureTheory.l2MultOp_apply_ae _ _ φ

/-- Self-adjointness of each momentum component operator $\hat{p}_j$. -/
theorem isSelfAdjoint_momentumCompOp (j : Fin 3) : IsSelfAdjoint (momentumCompOp j) := by
  exact MeasureTheory.isSelfAdjoint_l2MultOp_ofReal
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).measurable.aemeasurable

private def coordMulSchwartz (j : Fin 3) (ψ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) :
    𝓢(EuclideanSpace ℝ (Fin 3), ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun q : EuclideanSpace ℝ (Fin 3) ↦ (q j : ℂ)) ψ

private lemma coordMulSchwartz_apply (j : Fin 3) (ψ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    (q : EuclideanSpace ℝ (Fin 3)) : coordMulSchwartz j ψ q = (q j : ℂ) * ψ q := by
  have hg : (fun q : EuclideanSpace ℝ (Fin 3) ↦ (q j : ℂ)).HasTemperateGrowth :=
    (Complex.ofRealCLM ∘L EuclideanSpace.proj (𝕜 := ℝ) j).hasTemperateGrowth
  simp [coordMulSchwartz, hg]

private def posMomSchwartz (ℏ : ℝ) (j : Fin 3) (ψ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) :
    𝓢(EuclideanSpace ℝ (Fin 3), ℂ) :=
  (-(Complex.I * (ℏ : ℂ))) • LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) ψ

private lemma posMomSchwartz_apply (ℏ : ℝ) (j : Fin 3) (ψ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    (q : EuclideanSpace ℝ (Fin 3)) :
    posMomSchwartz ℏ j ψ q =
      -(Complex.I * (ℏ : ℂ)) * fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) q
        (EuclideanSpace.single j 1) := by
  simp [posMomSchwartz, SchwartzMap.lineDerivOp_apply_eq_fderiv]

private lemma fourier_posMomSchwartz_apply (ℏ : ℝ) (j : Fin 3)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) (ξ : EuclideanSpace ℝ (Fin 3)) :
    (𝓕 (posMomSchwartz ℏ j ψ) : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) ξ =
      ((2 * Real.pi * ℏ * ξ j : ℝ) : ℂ) * (𝓕 ψ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) ξ := by
  have hg : (inner ℝ · (EuclideanSpace.single j (1 : ℝ))).HasTemperateGrowth := by fun_prop
  have hinner : inner ℝ ξ (EuclideanSpace.single j (1 : ℝ)) = ξ j := by
    simp [EuclideanSpace.inner_single_right]
  rw [posMomSchwartz, FourierSMul.fourier_smul, SchwartzMap.fourier_lineDerivOp_eq]
  simp only [smul_apply, smul_eq_mul, SchwartzMap.smulLeftCLM_apply_apply hg,
    Complex.real_smul, hinner]
  push_cast
  have hI : -(Complex.I * (ℏ : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) =
      2 * (Real.pi : ℂ) * (ℏ : ℂ) := by
    linear_combination (-2 * (Real.pi : ℂ) * (ℏ : ℂ)) * Complex.I_sq
  calc -(Complex.I * (ℏ : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I *
        ((ξ j : ℂ) * (𝓕 ψ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) ξ))
      = (-(Complex.I * (ℏ : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I)) *
          ((ξ j : ℂ) * (𝓕 ψ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) ξ) := by ring
    _ = 2 * (Real.pi : ℂ) * (ℏ : ℂ) * (ξ j : ℂ) *
          (𝓕 ψ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) ξ := by rw [hI]; ring

private lemma coeFn_positionToMomentumEquiv_schwartz (ℏ : ℝ) (hℏ : ℏ ≠ 0)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) :
    (positionToMomentumEquiv ℏ hℏ (ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
        EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
      fun p ↦ (|ℏ⁻¹| ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) / 2) : ℝ) •
        ((2 * Real.pi) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) / 2) : ℝ) •
          (𝓕 ψ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) (((2 * Real.pi)⁻¹ * ℏ⁻¹) • p) := by
  rw [positionToMomentumEquiv_def, LinearIsometryEquiv.trans_apply]
  have hdil := MeasureTheory.Lp.coeFn_dilateLinearIsometryEquiv
    ℏ⁻¹ (inv_ne_zero hℏ)
    (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
      (ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))))
  have hbp : (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
      (ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
        EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
      MeasureTheory.bochnerFourier (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) :=
    (SchwartzMap.integrable ψ).coeFn_bochnerPlancherelEquiv_toLp (ψ.memLp 2)
  have hqmp : MeasureTheory.QuasiMeasurePreserving
      (fun p : EuclideanSpace ℝ (Fin 3) ↦ ℏ⁻¹ • p) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hℏ)
  filter_upwards [hdil, hqmp.ae_eq_comp hbp] with p hp1 hp2
  dsimp only [Function.comp_apply] at hp2
  rw [hp1, hp2, MeasureTheory.bochnerFourier_eq_smul_fourier]
  congr 2
  rw [smul_smul]
  rfl

/-- Every Schwartz position-space state mapped via `positionToMomentumEquiv` lies in
`(positionCompOp ℏ hℏ j).domain`. -/
theorem schwartz_mem_positionCompOp_domain (ℏ : ℝ) (hℏ : ℏ ≠ 0) (j : Fin 3)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) :
    positionToMomentumEquiv ℏ hℏ (ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) ∈
      (positionCompOp ℏ hℏ j).domain := by
  rw [positionCompOp_def, LinearPMap.mem_unitaryConj_domain_iff,
    LinearIsometryEquiv.symm_apply_apply, coordMultOp_domain, MeasureTheory.mem_l2MultOpDomain_iff]
  refine ((coordMulSchwartz j ψ).memLp 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))).ae_eq ?_
  filter_upwards [ψ.coeFn_toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))] with q hq
  rw [hq, coordMulSchwartz_apply]

private lemma positionCompOp_schwartz_eq (ℏ : ℝ) (hℏ : ℏ ≠ 0) (j : Fin 3)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) :
    positionCompOp ℏ hℏ j
        ⟨positionToMomentumEquiv ℏ hℏ (ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))),
          schwartz_mem_positionCompOp_domain ℏ hℏ j ψ⟩ =
      positionToMomentumEquiv ℏ hℏ
        ((coordMulSchwartz j ψ).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) := by
  have hdom : ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) ∈ (coordMultOp j).domain := by
    rw [coordMultOp_domain, MeasureTheory.mem_l2MultOpDomain_iff]
    refine ((coordMulSchwartz j ψ).memLp 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))).ae_eq ?_
    filter_upwards [ψ.coeFn_toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))] with q hq
    rw [hq, coordMulSchwartz_apply]
  have h1 : positionCompOp ℏ hℏ j
      ⟨positionToMomentumEquiv ℏ hℏ (ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))),
        schwartz_mem_positionCompOp_domain ℏ hℏ j ψ⟩ =
      positionToMomentumEquiv ℏ hℏ (coordMultOp j
        ⟨ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))), hdom⟩) := by
    have hdom' : positionToMomentumEquiv ℏ hℏ
        (ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) ∈
          ((coordMultOp j).unitaryConj (positionToMomentumEquiv ℏ hℏ)).domain := by
      rw [← positionCompOp_def]
      exact schwartz_mem_positionCompOp_domain ℏ hℏ j ψ
    change ((coordMultOp j).unitaryConj (positionToMomentumEquiv ℏ hℏ))
        ⟨positionToMomentumEquiv ℏ hℏ (ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))),
          hdom'⟩ = _
    rw [LinearPMap.unitaryConj_apply]
    congr 2
    exact Subtype.ext (LinearIsometryEquiv.symm_apply_apply _ _)
  rw [h1]
  congr 1
  refine Lp.ext ?_
  filter_upwards [coordMultOp_apply_ae j ⟨ψ.toLp 2 _, hdom⟩,
    ψ.coeFn_toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))),
    (coordMulSchwartz j ψ).coeFn_toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))]
    with q hq1 hq2 hq3
  rw [hq1, hq2, hq3, coordMulSchwartz_apply]

/-- Every Schwartz position-space state mapped via `positionToMomentumEquiv` lies in
`(momentumCompOp j).domain`. -/
theorem schwartz_mem_momentumCompOp_domain_positionToMomentumEquiv (ℏ : ℝ) (hℏ : ℏ ≠ 0) (j : Fin 3)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) :
    positionToMomentumEquiv ℏ hℏ (ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) ∈
      (momentumCompOp j).domain := by
  rw [momentumCompOp_domain, MeasureTheory.mem_l2MultOpDomain_iff]
  let φ := positionToMomentumEquiv ℏ hℏ
    ((posMomSchwartz ℏ j ψ).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))))
  refine (MeasureTheory.Lp.memLp φ).ae_eq ?_
  filter_upwards [coeFn_positionToMomentumEquiv_schwartz ℏ hℏ (posMomSchwartz ℏ j ψ),
    coeFn_positionToMomentumEquiv_schwartz ℏ hℏ ψ] with p hp1 hp2
  rw [hp1, hp2, fourier_posMomSchwartz_apply]
  simp only [Complex.real_smul, PiLp.smul_apply, smul_eq_mul]
  push_cast
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hℏC : (ℏ : ℂ) ≠ 0 := by exact_mod_cast hℏ
  field_simp

/-- Exact momentum-representation intertwining on Schwartz states: `momentumCompOp j` acts after
`positionToMomentumEquiv ℏ hℏ` as $-i\hbar\,\partial_{q_j}$ in position space, with exact unit
proportionality and zero $2\pi$ factor. -/
theorem momentumCompOp_positionToMomentumEquiv_schwartz (ℏ : ℝ) (hℏ : ℏ ≠ 0) (j : Fin 3)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) :
    momentumCompOp j
        ⟨positionToMomentumEquiv ℏ hℏ (ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))),
          schwartz_mem_momentumCompOp_domain_positionToMomentumEquiv ℏ hℏ j ψ⟩ =
      positionToMomentumEquiv ℏ hℏ
        (((-(Complex.I * (ℏ : ℂ))) •
          LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) ψ).toLp 2
            (volume : Measure (EuclideanSpace ℝ (Fin 3)))) := by
  refine Lp.ext ?_
  filter_upwards [momentumCompOp_apply_ae j
      ⟨positionToMomentumEquiv ℏ hℏ (ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))),
        schwartz_mem_momentumCompOp_domain_positionToMomentumEquiv ℏ hℏ j ψ⟩,
    coeFn_positionToMomentumEquiv_schwartz ℏ hℏ ψ,
    coeFn_positionToMomentumEquiv_schwartz ℏ hℏ (posMomSchwartz ℏ j ψ)] with p hp1 hp2 hp3
  rw [hp1, hp2]
  change (p j : ℂ) * _ =
    (positionToMomentumEquiv ℏ hℏ ((posMomSchwartz ℏ j ψ).toLp 2 volume) :
      EuclideanSpace ℝ (Fin 3) → ℂ) p
  rw [hp3, fourier_posMomSchwartz_apply]
  simp only [Complex.real_smul, PiLp.smul_apply, smul_eq_mul]
  push_cast
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hℏC : (ℏ : ℂ) ≠ 0 := by exact_mod_cast hℏ
  field_simp

/-- Position-space differential action $-i\hbar\,\partial_{q_j}$ of `momentumCompOp j`
conjugated back by `(positionToMomentumEquiv ℏ hℏ).symm` on Schwartz functions. -/
theorem coeFn_unitaryConj_symm_momentumCompOp_schwartz (ℏ : ℝ) (hℏ : ℏ ≠ 0) (j : Fin 3)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) :
    ((positionToMomentumEquiv ℏ hℏ).symm
        (momentumCompOp j
          ⟨positionToMomentumEquiv ℏ hℏ (ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))),
            schwartz_mem_momentumCompOp_domain_positionToMomentumEquiv ℏ hℏ j ψ⟩) :
        EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
      fun q ↦ -(Complex.I * (ℏ : ℂ)) *
        fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) q (EuclideanSpace.single j 1) := by
  rw [momentumCompOp_positionToMomentumEquiv_schwartz ℏ hℏ j ψ,
    LinearIsometryEquiv.symm_apply_apply]
  filter_upwards [(posMomSchwartz ℏ j ψ).coeFn_toLp 2
    (volume : Measure (EuclideanSpace ℝ (Fin 3)))] with q hq
  rw [← posMomSchwartz_apply ℏ j ψ q]
  exact hq

/-- Heisenberg canonical commutation relation $[\hat{q}_j, \hat{p}_k] = i\hbar\delta_{jk}$ in
momentum representation on `positionToMomentumEquiv`-transformed Schwartz states. -/
theorem positionCompOp_momentumCompOp_commutator_schwartz (ℏ : ℝ) (hℏ : ℏ ≠ 0) (j k : Fin 3)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) :
    let ψhat := positionToMomentumEquiv ℏ hℏ
      (ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))))
    ∃ (hq : ψhat ∈ (positionCompOp ℏ hℏ j).domain)
      (hp : ψhat ∈ (momentumCompOp k).domain)
      (hqp : momentumCompOp k ⟨ψhat, hp⟩ ∈ (positionCompOp ℏ hℏ j).domain)
      (hpq : positionCompOp ℏ hℏ j ⟨ψhat, hq⟩ ∈ (momentumCompOp k).domain),
      positionCompOp ℏ hℏ j ⟨momentumCompOp k ⟨ψhat, hp⟩, hqp⟩ -
        momentumCompOp k ⟨positionCompOp ℏ hℏ j ⟨ψhat, hq⟩, hpq⟩ =
        (if j = k then Complex.I * (ℏ : ℂ) else 0) • ψhat := by
  intro ψhat
  let U := positionToMomentumEquiv ℏ hℏ
  have hq : ψhat ∈ (positionCompOp ℏ hℏ j).domain :=
    schwartz_mem_positionCompOp_domain ℏ hℏ j ψ
  have hp : ψhat ∈ (momentumCompOp k).domain :=
    schwartz_mem_momentumCompOp_domain_positionToMomentumEquiv ℏ hℏ k ψ
  have hqp : momentumCompOp k ⟨ψhat, hp⟩ ∈ (positionCompOp ℏ hℏ j).domain := by
    change momentumCompOp k ⟨U (ψ.toLp 2 volume), hp⟩ ∈ (positionCompOp ℏ hℏ j).domain
    rw [momentumCompOp_positionToMomentumEquiv_schwartz]
    exact schwartz_mem_positionCompOp_domain ℏ hℏ j (posMomSchwartz ℏ k ψ)
  have hpq : positionCompOp ℏ hℏ j ⟨ψhat, hq⟩ ∈ (momentumCompOp k).domain := by
    change positionCompOp ℏ hℏ j ⟨U (ψ.toLp 2 volume), hq⟩ ∈ (momentumCompOp k).domain
    rw [positionCompOp_schwartz_eq]
    exact schwartz_mem_momentumCompOp_domain_positionToMomentumEquiv ℏ hℏ k
      (coordMulSchwartz j ψ)
  refine ⟨hq, hp, hqp, hpq, ?_⟩
  have h1 : positionCompOp ℏ hℏ j ⟨momentumCompOp k ⟨ψhat, hp⟩, hqp⟩ =
      U ((coordMulSchwartz j (posMomSchwartz ℏ k ψ)).toLp 2
        (volume : Measure (EuclideanSpace ℝ (Fin 3)))) := by
    have hp_sub : (⟨momentumCompOp k ⟨ψhat, hp⟩, hqp⟩ : (positionCompOp ℏ hℏ j).domain) =
        ⟨U ((posMomSchwartz ℏ k ψ).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))),
          schwartz_mem_positionCompOp_domain ℏ hℏ j (posMomSchwartz ℏ k ψ)⟩ :=
      Subtype.ext (momentumCompOp_positionToMomentumEquiv_schwartz ℏ hℏ k ψ)
    rw [hp_sub, positionCompOp_schwartz_eq]
  have h2 : momentumCompOp k ⟨positionCompOp ℏ hℏ j ⟨ψhat, hq⟩, hpq⟩ =
      U ((posMomSchwartz ℏ k (coordMulSchwartz j ψ)).toLp 2
        (volume : Measure (EuclideanSpace ℝ (Fin 3)))) := by
    have hq_sub : (⟨positionCompOp ℏ hℏ j ⟨ψhat, hq⟩, hpq⟩ : (momentumCompOp k).domain) =
        ⟨U ((coordMulSchwartz j ψ).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))),
          schwartz_mem_momentumCompOp_domain_positionToMomentumEquiv ℏ hℏ k
            (coordMulSchwartz j ψ)⟩ :=
      Subtype.ext (positionCompOp_schwartz_eq ℏ hℏ j ψ)
    rw [hq_sub, momentumCompOp_positionToMomentumEquiv_schwartz]
    rfl
  rw [h1, h2, ← U.map_sub, ← U.map_smul]
  congr 1
  refine Lp.ext ?_
  filter_upwards
    [(coordMulSchwartz j (posMomSchwartz ℏ k ψ)).coeFn_toLp 2
      (volume : Measure (EuclideanSpace ℝ (Fin 3))),
     (posMomSchwartz ℏ k (coordMulSchwartz j ψ)).coeFn_toLp 2
      (volume : Measure (EuclideanSpace ℝ (Fin 3))),
     Lp.coeFn_sub
      ((coordMulSchwartz j (posMomSchwartz ℏ k ψ)).toLp 2
        (volume : Measure (EuclideanSpace ℝ (Fin 3))))
      ((posMomSchwartz ℏ k (coordMulSchwartz j ψ)).toLp 2
        (volume : Measure (EuclideanSpace ℝ (Fin 3)))),
     Lp.coeFn_smul (if j = k then Complex.I * (ℏ : ℂ) else 0)
      (ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))),
     ψ.coeFn_toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))] with q hA hB hsub hsmul hψ
  rw [hsub, Pi.sub_apply, hA, hB, hsmul, Pi.smul_apply, smul_eq_mul, hψ,
    coordMulSchwartz_apply, posMomSchwartz_apply, posMomSchwartz_apply]
  have hmul_eq : (coordMulSchwartz j ψ : EuclideanSpace ℝ (Fin 3) → ℂ) =
      fun y : EuclideanSpace ℝ (Fin 3) ↦ (y j : ℂ) * ψ y :=
    funext (coordMulSchwartz_apply j ψ)
  have hprod : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y j : ℂ) * ψ y)
      ((q j : ℂ) • fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) q +
        ψ q • (Complex.ofRealCLM ∘L EuclideanSpace.proj (𝕜 := ℝ) j)) q :=
    (Complex.ofRealCLM ∘L EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.mul
      ψ.differentiableAt.hasFDerivAt
  rw [hmul_eq, hprod.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    EuclideanSpace.coe_proj, PiLp.single_apply, smul_eq_mul]
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte, Complex.ofReal_one, mul_one]; ring
  · simp only [hjk, ↓reduceIte, Complex.ofReal_zero, mul_zero, add_zero, zero_mul]; ring

/-- Quantized single-vortex position operator $q_j \otimes \hat{I}_b$ on `SingleVortexHilbert`. -/
def singleVortexPositionOp (ℏ : ℝ) (hℏ : ℏ ≠ 0) (j : Fin 3) :
    SingleVortexHilbert →ₗ.[ℂ] SingleVortexHilbert :=
  tensorPMap (positionCompOp ℏ hℏ j) (idPMap OscillatorHilbert)

/-- Unfolding lemma for `singleVortexPositionOp`. -/
theorem singleVortexPositionOp_def (ℏ : ℝ) (hℏ : ℏ ≠ 0) (j : Fin 3) :
    singleVortexPositionOp ℏ hℏ j =
      tensorPMap (positionCompOp ℏ hℏ j) (idPMap OscillatorHilbert) := by rfl

/-- Formal self-adjointness of `singleVortexPositionOp`. -/
theorem singleVortexPositionOp_isFormalAdjoint (ℏ : ℝ) (hℏ : ℏ ≠ 0) (j : Fin 3) :
    (singleVortexPositionOp ℏ hℏ j).IsFormalAdjoint (singleVortexPositionOp ℏ hℏ j) := by
  exact tensorPMap_isFormalAdjoint (isSelfAdjoint_positionCompOp ℏ hℏ j).isFormalAdjoint
    (idPMap_isFormalAdjoint OscillatorHilbert)

/-- Dense domain of `singleVortexPositionOp`. -/
theorem dense_singleVortexPositionOp_domain (ℏ : ℝ) (hℏ : ℏ ≠ 0) (j : Fin 3) :
    Dense ((singleVortexPositionOp ℏ hℏ j).domain : Set SingleVortexHilbert) := by
  rw [singleVortexPositionOp_def, tensorPMap_domain]
  exact dense_tensorPMapDomain (isSelfAdjoint_positionCompOp ℏ hℏ j).dense_domain
    (by simp [dense_univ])

/-- Action of `singleVortexPositionOp ℏ hℏ j` on pure product kets `singleVortexKet φ χ`. -/
theorem singleVortexPositionOp_singleVortexKet (ℏ : ℝ) (hℏ : ℏ ≠ 0) (j : Fin 3)
    {φ : MomentumHilbert} (hφ : φ ∈ (positionCompOp ℏ hℏ j).domain) (χ : OscillatorHilbert) :
    ∃ h : singleVortexKet φ χ ∈ (singleVortexPositionOp ℏ hℏ j).domain,
      singleVortexPositionOp ℏ hℏ j ⟨singleVortexKet φ χ, h⟩ =
        singleVortexKet (positionCompOp ℏ hℏ j ⟨φ, hφ⟩) χ := by
  have hχ : χ ∈ (idPMap OscillatorHilbert).domain := by simp
  have hdom : singleVortexKet φ χ ∈ (singleVortexPositionOp ℏ hℏ j).domain := by
    rw [singleVortexPositionOp_def, singleVortexKet_def]
    exact tmul_mem_tensorPMap_domain (positionCompOp ℏ hℏ j) (idPMap OscillatorHilbert) hφ hχ
  refine ⟨hdom, ?_⟩
  have h := tensorPMap_tmul (positionCompOp ℏ hℏ j) (idPMap OscillatorHilbert) hφ hχ
  rw [idPMap_apply] at h
  exact (congrArg (tensorPMap (positionCompOp ℏ hℏ j) (idPMap OscillatorHilbert))
    (Subtype.ext (singleVortexKet_def φ χ))).trans (h.trans (coe_tmul_eq_singleVortexKet _ _))

/-- Quantized single-vortex momentum operator $\hat{p}_j \otimes \hat{I}_b$ on
`SingleVortexHilbert`. -/
def singleVortexMomentumOp (j : Fin 3) : SingleVortexHilbert →ₗ.[ℂ] SingleVortexHilbert :=
  tensorPMap (momentumCompOp j) (idPMap OscillatorHilbert)

/-- Unfolding lemma for `singleVortexMomentumOp`. -/
theorem singleVortexMomentumOp_def (j : Fin 3) :
    singleVortexMomentumOp j = tensorPMap (momentumCompOp j) (idPMap OscillatorHilbert) := by rfl

/-- Formal self-adjointness of `singleVortexMomentumOp`. -/
theorem singleVortexMomentumOp_isFormalAdjoint (j : Fin 3) :
    (singleVortexMomentumOp j).IsFormalAdjoint (singleVortexMomentumOp j) := by
  exact tensorPMap_isFormalAdjoint (isSelfAdjoint_momentumCompOp j).isFormalAdjoint
    (idPMap_isFormalAdjoint OscillatorHilbert)

/-- Dense domain of `singleVortexMomentumOp`. -/
theorem dense_singleVortexMomentumOp_domain (j : Fin 3) :
    Dense ((singleVortexMomentumOp j).domain : Set SingleVortexHilbert) := by
  rw [singleVortexMomentumOp_def, tensorPMap_domain]
  exact dense_tensorPMapDomain (isSelfAdjoint_momentumCompOp j).dense_domain (by simp [dense_univ])

/-- Action of `singleVortexMomentumOp j` on pure product kets `singleVortexKet φ χ`. -/
theorem singleVortexMomentumOp_singleVortexKet (j : Fin 3)
    {φ : MomentumHilbert} (hφ : φ ∈ (momentumCompOp j).domain) (χ : OscillatorHilbert) :
    ∃ h : singleVortexKet φ χ ∈ (singleVortexMomentumOp j).domain,
      singleVortexMomentumOp j ⟨singleVortexKet φ χ, h⟩ =
        singleVortexKet (momentumCompOp j ⟨φ, hφ⟩) χ := by
  have hχ : χ ∈ (idPMap OscillatorHilbert).domain := by simp
  have hdom : singleVortexKet φ χ ∈ (singleVortexMomentumOp j).domain := by
    rw [singleVortexMomentumOp_def, singleVortexKet_def]
    exact tmul_mem_tensorPMap_domain (momentumCompOp j) (idPMap OscillatorHilbert) hφ hχ
  refine ⟨hdom, ?_⟩
  have h := tensorPMap_tmul (momentumCompOp j) (idPMap OscillatorHilbert) hφ hχ
  rw [idPMap_apply] at h
  exact (congrArg (tensorPMap (momentumCompOp j) (idPMap OscillatorHilbert))
    (Subtype.ext (singleVortexKet_def φ χ))).trans (h.trans (coe_tmul_eq_singleVortexKet _ _))

private lemma tensorPMap_commutator_left_sv (A C : MomentumHilbert →ₗ.[ℂ] MomentumHilbert)
    {φ : MomentumHilbert} (hC0 : φ ∈ C.domain) (hCA0 : C ⟨φ, hC0⟩ ∈ A.domain)
    (hA0 : φ ∈ A.domain) (hAC0 : A ⟨φ, hA0⟩ ∈ C.domain) (χ : OscillatorHilbert)
    {c : ℂ} (hcomm : A ⟨C ⟨φ, hC0⟩, hCA0⟩ - C ⟨A ⟨φ, hA0⟩, hAC0⟩ = c • φ) :
    let u : SingleVortexHilbert := singleVortexKet φ χ
    ∃ (hA : u ∈ (tensorPMap A (idPMap OscillatorHilbert)).domain)
      (hC : u ∈ (tensorPMap C (idPMap OscillatorHilbert)).domain)
      (hCA : tensorPMap C (idPMap OscillatorHilbert) ⟨u, hC⟩ ∈
        (tensorPMap A (idPMap OscillatorHilbert)).domain)
      (hAC : tensorPMap A (idPMap OscillatorHilbert) ⟨u, hA⟩ ∈
        (tensorPMap C (idPMap OscillatorHilbert)).domain),
      tensorPMap A (idPMap OscillatorHilbert)
          ⟨tensorPMap C (idPMap OscillatorHilbert) ⟨u, hC⟩, hCA⟩ -
        tensorPMap C (idPMap OscillatorHilbert)
          ⟨tensorPMap A (idPMap OscillatorHilbert) ⟨u, hA⟩, hAC⟩ = c • u := by
  intro u
  have hu : u = (((φ ⊗ₜ[ℂ] χ : MomentumHilbert ⊗[ℂ] OscillatorHilbert) : SingleVortexHilbert)) :=
    singleVortexKet_def φ χ
  have hχ : χ ∈ (idPMap OscillatorHilbert).domain := by simp
  have hA : u ∈ (tensorPMap A (idPMap OscillatorHilbert)).domain := by
    rw [hu]; exact tmul_mem_tensorPMap_domain A (idPMap OscillatorHilbert) hA0 hχ
  have hC : u ∈ (tensorPMap C (idPMap OscillatorHilbert)).domain := by
    rw [hu]; exact tmul_mem_tensorPMap_domain C (idPMap OscillatorHilbert) hC0 hχ
  have hC_val : tensorPMap C (idPMap OscillatorHilbert) ⟨u, hC⟩ =
      singleVortexKet (C ⟨φ, hC0⟩) χ := by
    have h := tensorPMap_tmul C (idPMap OscillatorHilbert) hC0 hχ
    rw [idPMap_apply] at h
    exact (congrArg (tensorPMap C (idPMap OscillatorHilbert)) (Subtype.ext hu)).trans
      (h.trans (coe_tmul_eq_singleVortexKet _ _))
  have hA_val : tensorPMap A (idPMap OscillatorHilbert) ⟨u, hA⟩ =
      singleVortexKet (A ⟨φ, hA0⟩) χ := by
    have h := tensorPMap_tmul A (idPMap OscillatorHilbert) hA0 hχ
    rw [idPMap_apply] at h
    exact (congrArg (tensorPMap A (idPMap OscillatorHilbert)) (Subtype.ext hu)).trans
      (h.trans (coe_tmul_eq_singleVortexKet _ _))
  have hCA_dom : singleVortexKet (C ⟨φ, hC0⟩) χ ∈
      (tensorPMap A (idPMap OscillatorHilbert)).domain := by
    rw [singleVortexKet_def]; exact tmul_mem_tensorPMap_domain A (idPMap OscillatorHilbert) hCA0 hχ
  have hAC_dom : singleVortexKet (A ⟨φ, hA0⟩) χ ∈
      (tensorPMap C (idPMap OscillatorHilbert)).domain := by
    rw [singleVortexKet_def]; exact tmul_mem_tensorPMap_domain C (idPMap OscillatorHilbert) hAC0 hχ
  have hCA : tensorPMap C (idPMap OscillatorHilbert) ⟨u, hC⟩ ∈
      (tensorPMap A (idPMap OscillatorHilbert)).domain := by
    rw [hC_val]; exact hCA_dom
  have hAC : tensorPMap A (idPMap OscillatorHilbert) ⟨u, hA⟩ ∈
      (tensorPMap C (idPMap OscillatorHilbert)).domain := by
    rw [hA_val]; exact hAC_dom
  refine ⟨hA, hC, hCA, hAC, ?_⟩
  have h1 : tensorPMap A (idPMap OscillatorHilbert)
      ⟨tensorPMap C (idPMap OscillatorHilbert) ⟨u, hC⟩, hCA⟩ =
      (((A ⟨C ⟨φ, hC0⟩, hCA0⟩ ⊗ₜ[ℂ] χ : MomentumHilbert ⊗[ℂ] OscillatorHilbert) :
        SingleVortexHilbert)) := by
    have h := tensorPMap_tmul A (idPMap OscillatorHilbert) hCA0 hχ
    rw [idPMap_apply] at h
    exact (congrArg (tensorPMap A (idPMap OscillatorHilbert))
      (Subtype.ext (hC_val.trans (singleVortexKet_def _ _)))).trans h
  have h2 : tensorPMap C (idPMap OscillatorHilbert)
      ⟨tensorPMap A (idPMap OscillatorHilbert) ⟨u, hA⟩, hAC⟩ =
      (((C ⟨A ⟨φ, hA0⟩, hAC0⟩ ⊗ₜ[ℂ] χ : MomentumHilbert ⊗[ℂ] OscillatorHilbert) :
        SingleVortexHilbert)) := by
    have h := tensorPMap_tmul C (idPMap OscillatorHilbert) hAC0 hχ
    rw [idPMap_apply] at h
    exact (congrArg (tensorPMap C (idPMap OscillatorHilbert))
      (Subtype.ext (hA_val.trans (singleVortexKet_def _ _)))).trans h
  rw [h1, h2, ← UniformSpace.Completion.coe_sub, ← TensorProduct.sub_tmul, hcomm, hu]
  exact UniformSpace.Completion.toComplₗᵢ.map_smul c (φ ⊗ₜ[ℂ] χ)

/-- Heisenberg canonical commutation relation
$[q_j \otimes \hat{I}_b, \hat{p}_k \otimes \hat{I}_b] = i\hbar\delta_{jk}(\hat{I}_{pq} \otimes
\hat{I}_b)$ on `SingleVortexHilbert` for `positionToMomentumEquiv`-transformed Schwartz product
states. -/
theorem singleVortexPositionOp_singleVortexMomentumOp_commutator_schwartz (ℏ : ℝ) (hℏ : ℏ ≠ 0)
    (j k : Fin 3) (ψ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) (χ : OscillatorHilbert) :
    let u : SingleVortexHilbert :=
      singleVortexKet
        (positionToMomentumEquiv ℏ hℏ
          (ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))))) χ
    ∃ (hq : u ∈ (singleVortexPositionOp ℏ hℏ j).domain)
      (hp : u ∈ (singleVortexMomentumOp k).domain)
      (hqp : singleVortexMomentumOp k ⟨u, hp⟩ ∈ (singleVortexPositionOp ℏ hℏ j).domain)
      (hpq : singleVortexPositionOp ℏ hℏ j ⟨u, hq⟩ ∈ (singleVortexMomentumOp k).domain),
      singleVortexPositionOp ℏ hℏ j ⟨singleVortexMomentumOp k ⟨u, hp⟩, hqp⟩ -
        singleVortexMomentumOp k ⟨singleVortexPositionOp ℏ hℏ j ⟨u, hq⟩, hpq⟩ =
        (if j = k then Complex.I * (ℏ : ℂ) else 0) • u := by
  obtain ⟨hq0, hp0, hqp0, hpq0, hcomm⟩ :=
    positionCompOp_momentumCompOp_commutator_schwartz ℏ hℏ j k ψ
  exact tensorPMap_commutator_left_sv (positionCompOp ℏ hℏ j) (momentumCompOp k)
    hp0 hqp0 hq0 hpq0 χ hcomm

/-- Quantized single-vortex internal complex-amplitude lowering operator
$\sqrt{\hbar / (t_0 \mathcal{E}_0)}\, (\hat{I}_{pq} \otimes \hat{b})$ on `SingleVortexHilbert`. -/
def singleVortexOscAmplitudeOp (t₀ ℰ₀ ℏ : ℝ) : SingleVortexHilbert →ₗ.[ℂ] SingleVortexHilbert :=
  ((Real.sqrt (ℏ / (t₀ * ℰ₀)) : ℝ) : ℂ) • tensorPMap (idPMap MomentumHilbert) oscAnnihilOp

/-- Unfolding lemma for `singleVortexOscAmplitudeOp`. -/
theorem singleVortexOscAmplitudeOp_def (t₀ ℰ₀ ℏ : ℝ) :
    singleVortexOscAmplitudeOp t₀ ℰ₀ ℏ = ((Real.sqrt (ℏ / (t₀ * ℰ₀)) : ℝ) : ℂ) •
      tensorPMap (idPMap MomentumHilbert) oscAnnihilOp := by rfl

/-- Quantized single-vortex internal complex-amplitude raising operator
$\sqrt{\hbar / (t_0 \mathcal{E}_0)}\, (\hat{I}_{pq} \otimes \hat{b}^+)$ on
`SingleVortexHilbert`. -/
def singleVortexOscCreateAmplitudeOp (t₀ ℰ₀ ℏ : ℝ) :
    SingleVortexHilbert →ₗ.[ℂ] SingleVortexHilbert :=
  ((Real.sqrt (ℏ / (t₀ * ℰ₀)) : ℝ) : ℂ) • tensorPMap (idPMap MomentumHilbert) oscCreateOp

/-- Unfolding lemma for `singleVortexOscCreateAmplitudeOp`. -/
theorem singleVortexOscCreateAmplitudeOp_def (t₀ ℰ₀ ℏ : ℝ) :
    singleVortexOscCreateAmplitudeOp t₀ ℰ₀ ℏ = ((Real.sqrt (ℏ / (t₀ * ℰ₀)) : ℝ) : ℂ) •
      tensorPMap (idPMap MomentumHilbert) oscCreateOp := by rfl

/-- Action of `singleVortexOscAmplitudeOp` on pure product kets `singleVortexKet φ χ`. -/
theorem singleVortexOscAmplitudeOp_singleVortexKet (t₀ ℰ₀ ℏ : ℝ)
    (φ : MomentumHilbert) {χ : OscillatorHilbert} (hχ : χ ∈ oscAnnihilOp.domain) :
    ∃ h : singleVortexKet φ χ ∈ (singleVortexOscAmplitudeOp t₀ ℰ₀ ℏ).domain,
      singleVortexOscAmplitudeOp t₀ ℰ₀ ℏ ⟨singleVortexKet φ χ, h⟩ =
        ((Real.sqrt (ℏ / (t₀ * ℰ₀)) : ℝ) : ℂ) • singleVortexKet φ (oscAnnihilOp ⟨χ, hχ⟩) := by
  have hφ : φ ∈ (idPMap MomentumHilbert).domain := by simp
  have hdom : singleVortexKet φ χ ∈ (singleVortexOscAmplitudeOp t₀ ℰ₀ ℏ).domain := by
    rw [singleVortexOscAmplitudeOp_def, LinearPMap.smul_domain, singleVortexKet_def]
    exact tmul_mem_tensorPMap_domain (idPMap MomentumHilbert) oscAnnihilOp hφ hχ
  refine ⟨hdom, ?_⟩
  change ((Real.sqrt (ℏ / (t₀ * ℰ₀)) : ℝ) : ℂ) •
      tensorPMap (idPMap MomentumHilbert) oscAnnihilOp ⟨singleVortexKet φ χ, hdom⟩ = _
  have h := tensorPMap_tmul (idPMap MomentumHilbert) oscAnnihilOp hφ hχ
  rw [idPMap_apply] at h
  rw [(congrArg (tensorPMap (idPMap MomentumHilbert) oscAnnihilOp)
    (Subtype.ext (singleVortexKet_def φ χ))).trans (h.trans (coe_tmul_eq_singleVortexKet _ _))]

/-- Action of `singleVortexOscCreateAmplitudeOp` on pure product kets `singleVortexKet φ χ`. -/
theorem singleVortexOscCreateAmplitudeOp_singleVortexKet (t₀ ℰ₀ ℏ : ℝ)
    (φ : MomentumHilbert) {χ : OscillatorHilbert} (hχ : χ ∈ oscCreateOp.domain) :
    ∃ h : singleVortexKet φ χ ∈ (singleVortexOscCreateAmplitudeOp t₀ ℰ₀ ℏ).domain,
      singleVortexOscCreateAmplitudeOp t₀ ℰ₀ ℏ ⟨singleVortexKet φ χ, h⟩ =
        ((Real.sqrt (ℏ / (t₀ * ℰ₀)) : ℝ) : ℂ) • singleVortexKet φ (oscCreateOp ⟨χ, hχ⟩) := by
  have hφ : φ ∈ (idPMap MomentumHilbert).domain := by simp
  have hdom : singleVortexKet φ χ ∈ (singleVortexOscCreateAmplitudeOp t₀ ℰ₀ ℏ).domain := by
    rw [singleVortexOscCreateAmplitudeOp_def, LinearPMap.smul_domain, singleVortexKet_def]
    exact tmul_mem_tensorPMap_domain (idPMap MomentumHilbert) oscCreateOp hφ hχ
  refine ⟨hdom, ?_⟩
  change ((Real.sqrt (ℏ / (t₀ * ℰ₀)) : ℝ) : ℂ) •
      tensorPMap (idPMap MomentumHilbert) oscCreateOp ⟨singleVortexKet φ χ, hdom⟩ = _
  have h := tensorPMap_tmul (idPMap MomentumHilbert) oscCreateOp hφ hχ
  rw [idPMap_apply] at h
  rw [(congrArg (tensorPMap (idPMap MomentumHilbert) oscCreateOp)
    (Subtype.ext (singleVortexKet_def φ χ))).trans (h.trans (coe_tmul_eq_singleVortexKet _ _))]

/-- Ground-state annihilation by `singleVortexOscAmplitudeOp` on `singleVortexKet φ (oscKet 0)`. -/
theorem singleVortexOscAmplitudeOp_oscKet_zero (t₀ ℰ₀ ℏ : ℝ) (φ : MomentumHilbert) :
    ∃ h : singleVortexKet φ (oscKet 0) ∈ (singleVortexOscAmplitudeOp t₀ ℰ₀ ℏ).domain,
      singleVortexOscAmplitudeOp t₀ ℰ₀ ℏ ⟨singleVortexKet φ (oscKet 0), h⟩ = 0 := by
  obtain ⟨h, hval⟩ := singleVortexOscAmplitudeOp_singleVortexKet t₀ ℰ₀ ℏ φ
    (oscKet_mem_oscAnnihilOp_domain 0)
  exact ⟨h, by rw [hval, oscAnnihilOp_zero, singleVortexKet_zero_right, smul_zero]⟩

/-- Formal adjointness between `singleVortexOscAmplitudeOp` and
`singleVortexOscCreateAmplitudeOp`. -/
theorem singleVortexOscAmplitudeOp_isFormalAdjoint_create (t₀ ℰ₀ ℏ : ℝ) :
    (singleVortexOscAmplitudeOp t₀ ℰ₀ ℏ).IsFormalAdjoint
      (singleVortexOscCreateAmplitudeOp t₀ ℰ₀ ℏ) := by
  intro u v
  have hadj := tensorPMap_isFormalAdjoint (idPMap_isFormalAdjoint MomentumHilbert)
    oscAnnihilOp_isFormalAdjoint_oscCreateOp u v
  change ⟪((Real.sqrt (ℏ / (t₀ * ℰ₀)) : ℝ) : ℂ) •
      tensorPMap (idPMap MomentumHilbert) oscAnnihilOp u, (v : SingleVortexHilbert)⟫_ℂ =
    ⟪(u : SingleVortexHilbert), ((Real.sqrt (ℏ / (t₀ * ℰ₀)) : ℝ) : ℂ) •
      tensorPMap (idPMap MomentumHilbert) oscCreateOp v⟫_ℂ
  rw [inner_smul_left, inner_smul_right, hadj, starRingEnd_apply, Complex.star_def,
    Complex.conj_ofReal]

/-- Scaled canonical commutation relation for the quantized internal amplitude operators on pure
tensors for $0 \le \hbar / (t_0 \mathcal{E}_0)$ and $\chi \in \mathcal{D}(\hat{N}_b)$. -/
theorem singleVortexOscCommutator_singleVortexKet {t₀ ℰ₀ ℏ : ℝ}
    (hscale : 0 ≤ ℏ / (t₀ * ℰ₀)) (φ : MomentumHilbert)
    {χ : OscillatorHilbert} (hχ : χ ∈ oscNumberOp.domain) :
    let u : SingleVortexHilbert := singleVortexKet φ χ
    ∃ (hcr : u ∈ (singleVortexOscCreateAmplitudeOp t₀ ℰ₀ ℏ).domain)
      (hcr_an : singleVortexOscCreateAmplitudeOp t₀ ℰ₀ ℏ ⟨u, hcr⟩ ∈
        (singleVortexOscAmplitudeOp t₀ ℰ₀ ℏ).domain)
      (han : u ∈ (singleVortexOscAmplitudeOp t₀ ℰ₀ ℏ).domain)
      (han_cr : singleVortexOscAmplitudeOp t₀ ℰ₀ ℏ ⟨u, han⟩ ∈
        (singleVortexOscCreateAmplitudeOp t₀ ℰ₀ ℏ).domain),
      singleVortexOscAmplitudeOp t₀ ℰ₀ ℏ
          ⟨singleVortexOscCreateAmplitudeOp t₀ ℰ₀ ℏ ⟨u, hcr⟩, hcr_an⟩ -
        singleVortexOscCreateAmplitudeOp t₀ ℰ₀ ℏ
          ⟨singleVortexOscAmplitudeOp t₀ ℰ₀ ℏ ⟨u, han⟩, han_cr⟩ =
        ((ℏ / (t₀ * ℰ₀) : ℝ) : ℂ) • u := by
  intro u
  let c : ℂ := ((Real.sqrt (ℏ / (t₀ * ℰ₀)) : ℝ) : ℂ)
  let A := tensorPMap (idPMap MomentumHilbert) oscAnnihilOp
  let C := tensorPMap (idPMap MomentumHilbert) oscCreateOp
  have hccr1 : oscAnnihilOp ⟨oscCreateOp ⟨χ, oscNumberOp_domain_le_oscCreateOp_domain hχ⟩,
      oscCreateOp_mem_oscAnnihilOp_domain hχ⟩ -
    oscCreateOp ⟨oscAnnihilOp ⟨χ, oscNumberOp_domain_le_oscAnnihilOp_domain hχ⟩,
      oscAnnihilOp_mem_oscCreateOp_domain hχ⟩ = (1 : ℂ) • χ := by
    rw [one_smul]; exact oscCommutator_eq_id hχ
  obtain ⟨hD, hDB, hB, hBD, hcomm⟩ := tensorPMap_commutator_right oscAnnihilOp oscCreateOp φ
    (oscNumberOp_domain_le_oscCreateOp_domain hχ) (oscCreateOp_mem_oscAnnihilOp_domain hχ)
    (oscNumberOp_domain_le_oscAnnihilOp_domain hχ) (oscAnnihilOp_mem_oscCreateOp_domain hχ) hccr1
  have hu_eq : u = (((φ ⊗ₜ[ℂ] χ : MomentumHilbert ⊗[ℂ] OscillatorHilbert) :
      SingleVortexHilbert)) := singleVortexKet_def φ χ
  have hcr : u ∈ (singleVortexOscCreateAmplitudeOp t₀ ℰ₀ ℏ).domain := by
    change u ∈ C.domain; rwa [hu_eq]
  have han : u ∈ (singleVortexOscAmplitudeOp t₀ ℰ₀ ℏ).domain := by
    change u ∈ A.domain; rwa [hu_eq]
  have hcr_val : singleVortexOscCreateAmplitudeOp t₀ ℰ₀ ℏ ⟨u, hcr⟩ = c • C ⟨_, hD⟩ :=
    congrArg (c • ·) (congrArg C (Subtype.ext hu_eq))
  have han_val : singleVortexOscAmplitudeOp t₀ ℰ₀ ℏ ⟨u, han⟩ = c • A ⟨_, hB⟩ :=
    congrArg (c • ·) (congrArg A (Subtype.ext hu_eq))
  have hcr_an : singleVortexOscCreateAmplitudeOp t₀ ℰ₀ ℏ ⟨u, hcr⟩ ∈
      (singleVortexOscAmplitudeOp t₀ ℰ₀ ℏ).domain := by
    change singleVortexOscCreateAmplitudeOp t₀ ℰ₀ ℏ ⟨u, hcr⟩ ∈ A.domain
    rw [hcr_val]; exact A.domain.smul_mem c hDB
  have han_cr : singleVortexOscAmplitudeOp t₀ ℰ₀ ℏ ⟨u, han⟩ ∈
      (singleVortexOscCreateAmplitudeOp t₀ ℰ₀ ℏ).domain := by
    change singleVortexOscAmplitudeOp t₀ ℰ₀ ℏ ⟨u, han⟩ ∈ C.domain
    rw [han_val]; exact C.domain.smul_mem c hBD
  refine ⟨hcr, hcr_an, han, han_cr, ?_⟩
  have hsub1 : (⟨singleVortexOscCreateAmplitudeOp t₀ ℰ₀ ℏ ⟨u, hcr⟩, hcr_an⟩ : A.domain) =
      c • ⟨C ⟨_, hD⟩, hDB⟩ := Subtype.ext hcr_val
  have hsub2 : (⟨singleVortexOscAmplitudeOp t₀ ℰ₀ ℏ ⟨u, han⟩, han_cr⟩ : C.domain) =
      c • ⟨A ⟨_, hB⟩, hBD⟩ := Subtype.ext han_val
  change c • A ⟨singleVortexOscCreateAmplitudeOp t₀ ℰ₀ ℏ ⟨u, hcr⟩, hcr_an⟩ -
      c • C ⟨singleVortexOscAmplitudeOp t₀ ℰ₀ ℏ ⟨u, han⟩, han_cr⟩ = _
  rw [hsub1, hsub2, A.map_smul, C.map_smul, smul_smul, smul_smul, ← smul_sub, hcomm, one_smul,
    ← hu_eq]
  congr 1; dsimp only [c]; rw [← Complex.ofReal_mul, Real.mul_self_sqrt hscale]

/-- Classical-to-quantum internal energy scaling identity relating $\beta_2 \mathcal{E}_0$ and
$\hbar / (t_0 \mathcal{E}_0)$ to the oscillator level spacing $\beta_2 \hbar / t_0$. -/
theorem internalEnergyQuantumSpacing_eq (β₂ t₀ ℰ₀ ℏ : ℝ) (hℰ₀ : ℰ₀ ≠ 0) :
    β₂ * ℰ₀ * (ℏ / (t₀ * ℰ₀)) = β₂ * ℏ / t₀ := by field_simp

end QuantizationPostulates

/-! ### 2. Squared Momentum, Single-Vortex Free Hamiltonian, and Continuous Spectrum -/

section FreeHamiltonian

/-- Squared-momentum operator $\hat{\boldsymbol{p}}^2$ on `MomentumHilbert`. -/
def momentumSqOp : MomentumHilbert →ₗ.[ℂ] MomentumHilbert :=
  MeasureTheory.l2MultOp (volume : Measure (EuclideanSpace ℝ (Fin 3)))
    (fun p : EuclideanSpace ℝ (Fin 3) ↦ ((‖p‖ ^ 2 : ℝ) : ℂ))

/-- Unfolding lemma for `momentumSqOp`. -/
theorem momentumSqOp_def :
    momentumSqOp = MeasureTheory.l2MultOp (volume : Measure (EuclideanSpace ℝ (Fin 3)))
      (fun p : EuclideanSpace ℝ (Fin 3) ↦ ((‖p‖ ^ 2 : ℝ) : ℂ)) := by rfl

/-- Domain characterization for `momentumSqOp`. -/
@[simp] theorem momentumSqOp_domain :
    momentumSqOp.domain = MeasureTheory.l2MultOpDomain
      (volume : Measure (EuclideanSpace ℝ (Fin 3)))
      (fun p : EuclideanSpace ℝ (Fin 3) ↦ ((‖p‖ ^ 2 : ℝ) : ℂ)) := by rfl

/-- Almost-everywhere action of `momentumSqOp`. -/
theorem momentumSqOp_apply_ae (φ : momentumSqOp.domain) :
    (momentumSqOp φ : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
      fun p ↦ ((‖p‖ ^ 2 : ℝ) : ℂ) * (φ : EuclideanSpace ℝ (Fin 3) → ℂ) p := by
  exact MeasureTheory.l2MultOp_apply_ae _ _ φ

/-- Self-adjointness of the squared-momentum operator $\hat{\boldsymbol{p}}^2$. -/
theorem isSelfAdjoint_momentumSqOp : IsSelfAdjoint momentumSqOp := by
  exact MeasureTheory.isSelfAdjoint_l2MultOp_ofReal (continuous_norm.pow 2).measurable.aemeasurable

/-- Non-negativity of the squared-momentum operator $\hat{\boldsymbol{p}}^2$. -/
theorem isNonnegative_momentumSqOp : momentumSqOp.IsNonnegative := by
  exact isNonnegative_l2MultOp_ofReal volume fun _ ↦ sq_nonneg _

/-- Domain inclusion $\mathcal{D}(\hat{\boldsymbol{p}}^2) \subseteq \mathcal{D}(\hat{p}_j)$. -/
theorem mem_momentumCompOp_domain_of_mem_momentumSqOp (j : Fin 3) {φ : MomentumHilbert}
    (hφ : φ ∈ momentumSqOp.domain) : φ ∈ (momentumCompOp j).domain := by
  rw [momentumSqOp_domain, MeasureTheory.mem_l2MultOpDomain_iff] at hφ
  rw [momentumCompOp_domain, MeasureTheory.mem_l2MultOpDomain_iff]
  have hasm : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin 3) ↦ (p j : ℂ) * (φ : EuclideanSpace ℝ (Fin 3) → ℂ) p)
      volume :=
    ((Complex.continuous_ofReal.comp
      (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j)).measurable.aestronglyMeasurable).mul
      (MeasureTheory.Lp.aestronglyMeasurable φ)
  refine (hφ.norm.add (MeasureTheory.Lp.memLp φ).norm).mono' hasm
    (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Pi.add_apply, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg ‖p‖)]
  have hj : |p j| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p j
  have hsq : ‖p‖ ≤ ‖p‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖p‖ - 1 / 2)]
  calc
    |p j| * ‖(φ : EuclideanSpace ℝ (Fin 3) → ℂ) p‖
      ≤ ‖p‖ * ‖(φ : EuclideanSpace ℝ (Fin 3) → ℂ) p‖ := by gcongr
    _ ≤ (‖p‖ ^ 2 + 1) * ‖(φ : EuclideanSpace ℝ (Fin 3) → ℂ) p‖ := by gcongr
    _ = ‖p‖ ^ 2 * ‖(φ : EuclideanSpace ℝ (Fin 3) → ℂ) p‖ +
          ‖(φ : EuclideanSpace ℝ (Fin 3) → ℂ) p‖ := by ring

/-- Range inclusion $\hat{p}_j(\mathcal{D}(\hat{\boldsymbol{p}}^2)) \subseteq
\mathcal{D}(\hat{p}_j)$. -/
theorem momentumCompOp_mem_momentumCompOp_domain_of_mem_momentumSqOp (j : Fin 3)
    {φ : MomentumHilbert} (hφ : φ ∈ momentumSqOp.domain) :
    momentumCompOp j ⟨φ, mem_momentumCompOp_domain_of_mem_momentumSqOp j hφ⟩ ∈
      (momentumCompOp j).domain := by
  have hφ' := hφ
  rw [momentumSqOp_domain, MeasureTheory.mem_l2MultOpDomain_iff] at hφ'
  change momentumCompOp j ⟨φ, mem_momentumCompOp_domain_of_mem_momentumSqOp j hφ⟩ ∈
    MeasureTheory.l2MultOpDomain volume (fun p : EuclideanSpace ℝ (Fin 3) ↦ (p j : ℂ))
  rw [MeasureTheory.mem_l2MultOpDomain_iff]
  have hae : (fun p : EuclideanSpace ℝ (Fin 3) ↦
      (p j : ℂ) * ((momentumCompOp j ⟨φ, mem_momentumCompOp_domain_of_mem_momentumSqOp j hφ⟩ :
        EuclideanSpace ℝ (Fin 3) → ℂ) p)) =ᵐ[volume]
      fun p : EuclideanSpace ℝ (Fin 3) ↦
        (p j : ℂ) * ((p j : ℂ) * (φ : EuclideanSpace ℝ (Fin 3) → ℂ) p) :=
    (momentumCompOp_apply_ae j _).mono fun p hp ↦ congrArg ((p j : ℂ) * ·) hp
  refine (MeasureTheory.memLp_congr_ae hae).mpr ?_
  have hc : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 3) ↦ (p j : ℂ)) volume :=
    (Complex.continuous_ofReal.comp
      (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j)).measurable.aestronglyMeasurable
  refine hφ'.norm.mono' (hc.mul (hc.mul (MeasureTheory.Lp.aestronglyMeasurable φ)))
    (Filter.Eventually.of_forall fun p ↦ ?_)
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ‖p‖)]
  have hj : |p j| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p j
  calc
    |p j| * (|p j| * ‖(φ : EuclideanSpace ℝ (Fin 3) → ℂ) p‖)
      ≤ ‖p‖ * (‖p‖ * ‖(φ : EuclideanSpace ℝ (Fin 3) → ℂ) p‖) := by gcongr
    _ = ‖p‖ ^ 2 * ‖(φ : EuclideanSpace ℝ (Fin 3) → ℂ) p‖ := by ring

private lemma momentumHilbert_coeFn_finset_sum {ι : Type*} (s : Finset ι)
    (g : ι → MomentumHilbert) :
    ((∑ i ∈ s, g i : MomentumHilbert) : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
      fun p ↦ ∑ i ∈ s, (g i : EuclideanSpace ℝ (Fin 3) → ℂ) p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (MeasureTheory.Lp.coeFn_zero ℂ 2 volume).mono fun p _ ↦ by simp
  | insert a r har ih =>
    simp only [Finset.sum_insert har]
    filter_upwards [MeasureTheory.Lp.coeFn_add (g a) (∑ i ∈ r, g i), ih] with p hadd hih
    rw [hadd, Pi.add_apply, hih]

/-- Operator identity $\hat{\boldsymbol{p}}^2 \varphi = \sum_{j=0}^2 \hat{p}_j^2 \varphi$ on
$\mathcal{D}(\hat{\boldsymbol{p}}^2)$. -/
theorem momentumSqOp_eq_sum_sq_momentumCompOp {φ : MomentumHilbert}
    (hφ : φ ∈ momentumSqOp.domain) :
    momentumSqOp ⟨φ, hφ⟩ =
      ∑ j : Fin 3, momentumCompOp j
        ⟨momentumCompOp j ⟨φ, mem_momentumCompOp_domain_of_mem_momentumSqOp j hφ⟩,
          momentumCompOp_mem_momentumCompOp_domain_of_mem_momentumSqOp j hφ⟩ := by
  refine MeasureTheory.Lp.ext ?_
  have hfin : ∀ j : Fin 3,
      (momentumCompOp j
        ⟨momentumCompOp j ⟨φ, mem_momentumCompOp_domain_of_mem_momentumSqOp j hφ⟩,
          momentumCompOp_mem_momentumCompOp_domain_of_mem_momentumSqOp j hφ⟩ :
        EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
      fun p : EuclideanSpace ℝ (Fin 3) ↦
        (p j : ℂ) * ((p j : ℂ) * (φ : EuclideanSpace ℝ (Fin 3) → ℂ) p) := fun j ↦
    (momentumCompOp_apply_ae j _).trans
      ((momentumCompOp_apply_ae j _).mono fun p hp ↦ congrArg ((p j : ℂ) * ·) hp)
  have hsum_ae :
      ((∑ j : Fin 3, momentumCompOp j
          ⟨momentumCompOp j ⟨φ, mem_momentumCompOp_domain_of_mem_momentumSqOp j hφ⟩,
            momentumCompOp_mem_momentumCompOp_domain_of_mem_momentumSqOp j hφ⟩ :
          MomentumHilbert) : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
        fun p : EuclideanSpace ℝ (Fin 3) ↦
          ∑ j : Fin 3, (p j : ℂ) * ((p j : ℂ) * (φ : EuclideanSpace ℝ (Fin 3) → ℂ) p) := by
    filter_upwards [momentumHilbert_coeFn_finset_sum (Finset.univ : Finset (Fin 3)) _,
      ae_all_iff.mpr hfin] with p hcoe hp
    rw [hcoe]; exact Finset.sum_congr rfl fun j _ ↦ hp j
  refine (momentumSqOp_apply_ae ⟨φ, hφ⟩).trans (EventuallyEq.symm (hsum_ae.mono fun p hp ↦ ?_))
  rw [hp]; dsimp only; rw [EuclideanSpace.real_norm_sq_eq]; push_cast; rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Single-vortex energy dispersion $\mathcal{E}_1(\boldsymbol{p}, n) =
\frac{\boldsymbol{p}^2}{2\mu_0} + \frac{\beta_2 \hbar}{t_0}\left(n + \frac{1}{2}\right)$. -/
def singleVortexDispersion (μ₀ β₂ t₀ ℏ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) (n : ℕ) : ℝ :=
  ‖p‖ ^ 2 / (2 * μ₀) + (β₂ * ℏ / t₀) * ((n : ℝ) + 1 / 2)

/-- Unfolding lemma for `singleVortexDispersion`. -/
theorem singleVortexDispersion_def (μ₀ β₂ t₀ ℏ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) (n : ℕ) :
    singleVortexDispersion μ₀ β₂ t₀ ℏ p n =
      ‖p‖ ^ 2 / (2 * μ₀) + (β₂ * ℏ / t₀) * ((n : ℝ) + 1 / 2) := by rfl

/-- Non-negativity of `singleVortexDispersion` when $0 < \mu_0$ and $0 \le \beta_2 \hbar / t_0$. -/
theorem singleVortexDispersion_nonneg {μ₀ β₂ t₀ ℏ : ℝ} (hμ : 0 < μ₀) (hω : 0 ≤ β₂ * ℏ / t₀)
    (p : EuclideanSpace ℝ (Fin 3)) (n : ℕ) :
    0 ≤ singleVortexDispersion μ₀ β₂ t₀ ℏ p n := by rw [singleVortexDispersion_def]; positivity

/-- Continuity of `p ↦ singleVortexDispersion μ₀ β₂ t₀ ℏ p n`. -/
@[fun_prop] theorem continuous_singleVortexDispersion (μ₀ β₂ t₀ ℏ : ℝ) (n : ℕ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ singleVortexDispersion μ₀ β₂ t₀ ℏ p n) := by
  unfold singleVortexDispersion; fun_prop

/-- Mode-$n$ Hamiltonian multiplication operator on `MomentumHilbert`. -/
def singleVortexModeOp (μ₀ β₂ t₀ ℏ : ℝ) (n : ℕ) : MomentumHilbert →ₗ.[ℂ] MomentumHilbert :=
  MeasureTheory.l2MultOp (volume : Measure (EuclideanSpace ℝ (Fin 3)))
    (fun p : EuclideanSpace ℝ (Fin 3) ↦ (singleVortexDispersion μ₀ β₂ t₀ ℏ p n : ℂ))

/-- Unfolding lemma for `singleVortexModeOp`. -/
theorem singleVortexModeOp_def (μ₀ β₂ t₀ ℏ : ℝ) (n : ℕ) :
    singleVortexModeOp μ₀ β₂ t₀ ℏ n =
      MeasureTheory.l2MultOp (volume : Measure (EuclideanSpace ℝ (Fin 3)))
        (fun p : EuclideanSpace ℝ (Fin 3) ↦ (singleVortexDispersion μ₀ β₂ t₀ ℏ p n : ℂ)) := by rfl

/-- Domain characterization for `singleVortexModeOp`. -/
@[simp] theorem singleVortexModeOp_domain (μ₀ β₂ t₀ ℏ : ℝ) (n : ℕ) :
    (singleVortexModeOp μ₀ β₂ t₀ ℏ n).domain =
      MeasureTheory.l2MultOpDomain (volume : Measure (EuclideanSpace ℝ (Fin 3)))
        (fun p : EuclideanSpace ℝ (Fin 3) ↦ (singleVortexDispersion μ₀ β₂ t₀ ℏ p n : ℂ)) := by rfl

/-- Self-adjointness of `singleVortexModeOp`. -/
theorem isSelfAdjoint_singleVortexModeOp (μ₀ β₂ t₀ ℏ : ℝ) (n : ℕ) :
    IsSelfAdjoint (singleVortexModeOp μ₀ β₂ t₀ ℏ n) := by
  exact MeasureTheory.isSelfAdjoint_l2MultOp_ofReal
    (continuous_singleVortexDispersion μ₀ β₂ t₀ ℏ n).measurable.aemeasurable

/-- Non-negativity of `singleVortexModeOp` when $0 < \mu_0$ and $0 \le \beta_2 \hbar / t_0$. -/
theorem isNonnegative_singleVortexModeOp {μ₀ β₂ t₀ ℏ : ℝ} (hμ : 0 < μ₀)
    (hω : 0 ≤ β₂ * ℏ / t₀) (n : ℕ) : (singleVortexModeOp μ₀ β₂ t₀ ℏ n).IsNonnegative := by
  exact isNonnegative_l2MultOp_ofReal volume fun p ↦ singleVortexDispersion_nonneg hμ hω p n

/-- Every $\varphi \in \mathcal{D}(\hat{\boldsymbol{p}}^2)$ belongs to
`(singleVortexModeOp μ₀ β₂ t₀ ℏ n).domain`. -/
theorem mem_singleVortexModeOp_domain_of_mem_momentumSqOp (μ₀ β₂ t₀ ℏ : ℝ) (n : ℕ)
    {φ : MomentumHilbert} (hφ : φ ∈ momentumSqOp.domain) :
    φ ∈ (singleVortexModeOp μ₀ β₂ t₀ ℏ n).domain := by
  rw [momentumSqOp_domain, MeasureTheory.mem_l2MultOpDomain_iff] at hφ
  rw [singleVortexModeOp_domain, MeasureTheory.mem_l2MultOpDomain_iff]
  have h1 := hφ.const_smul (((2 * μ₀ : ℝ)⁻¹ : ℝ) : ℂ)
  have h2 := (MeasureTheory.Lp.memLp φ).const_smul
    ((((β₂ * ℏ / t₀) * ((n : ℝ) + 1 / 2) : ℝ) : ℂ))
  refine MeasureTheory.MemLp.ae_eq (Filter.Eventually.of_forall fun p ↦ ?_) (h1.add h2)
  simp only [Pi.add_apply, Pi.smul_apply, singleVortexDispersion_def, smul_eq_mul, div_eq_inv_mul]
  push_cast; ring

/-- Action of `singleVortexModeOp μ₀ β₂ t₀ ℏ n` on
$\varphi \in \mathcal{D}(\hat{\boldsymbol{p}}^2)$. -/
theorem singleVortexModeOp_apply_of_mem_momentumSqOp (μ₀ β₂ t₀ ℏ : ℝ) (n : ℕ)
    {φ : MomentumHilbert} (hφ : φ ∈ momentumSqOp.domain) :
    singleVortexModeOp μ₀ β₂ t₀ ℏ n
        ⟨φ, mem_singleVortexModeOp_domain_of_mem_momentumSqOp μ₀ β₂ t₀ ℏ n hφ⟩ =
      ((2 * μ₀ : ℝ)⁻¹ : ℂ) • momentumSqOp ⟨φ, hφ⟩ +
        (((β₂ * ℏ / t₀) * ((n : ℝ) + 1 / 2) : ℝ) : ℂ) • φ := by
  refine MeasureTheory.Lp.ext ?_
  have hlhs : ((singleVortexModeOp μ₀ β₂ t₀ ℏ n
      ⟨φ, mem_singleVortexModeOp_domain_of_mem_momentumSqOp μ₀ β₂ t₀ ℏ n hφ⟩ :
      MomentumHilbert) : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
      fun p ↦ (singleVortexDispersion μ₀ β₂ t₀ ℏ p n : ℂ) *
        (φ : EuclideanSpace ℝ (Fin 3) → ℂ) p :=
    MeasureTheory.l2MultOp_apply_ae volume
      (fun p : EuclideanSpace ℝ (Fin 3) ↦ (singleVortexDispersion μ₀ β₂ t₀ ℏ p n : ℂ))
      ⟨φ, mem_singleVortexModeOp_domain_of_mem_momentumSqOp μ₀ β₂ t₀ ℏ n hφ⟩
  filter_upwards [hlhs, MeasureTheory.Lp.coeFn_smul ((2 * μ₀ : ℝ)⁻¹ : ℂ) (momentumSqOp ⟨φ, hφ⟩),
    MeasureTheory.Lp.coeFn_smul (((β₂ * ℏ / t₀) * ((n : ℝ) + 1 / 2) : ℝ) : ℂ) φ,
    MeasureTheory.Lp.coeFn_add (((2 * μ₀ : ℝ)⁻¹ : ℂ) • momentumSqOp ⟨φ, hφ⟩)
      ((((β₂ * ℏ / t₀) * ((n : ℝ) + 1 / 2) : ℝ) : ℂ) • φ),
    momentumSqOp_apply_ae ⟨φ, hφ⟩] with p hp_lhs hp_r1 hp_r2 hp_add hp_sq
  rw [hp_lhs, hp_add, Pi.add_apply, hp_r1, hp_r2, Pi.smul_apply, Pi.smul_apply, hp_sq]
  simp only [singleVortexDispersion_def, smul_eq_mul, div_eq_inv_mul]; push_cast; ring

/-- Single-vortex free Hamiltonian $\hat{H}_1 = \frac{\hat{\boldsymbol{p}}^2}{2\mu_0} +
\frac{\beta_2 \hbar}{t_0}\left(\hat{N}_b + \frac{1}{2}\right)$ on `SingleVortexHilbert`. -/
def singleVortexHamiltonian (μ₀ β₂ t₀ ℏ : ℝ) :
    SingleVortexHilbert →ₗ.[ℂ] SingleVortexHilbert :=
  LinearPMap.unitaryConj singleVortexEquivLp.symm
    (SymmetricFock.lpDirectSum (singleVortexModeOp μ₀ β₂ t₀ ℏ))

/-- Unfolding lemma for `singleVortexHamiltonian`. -/
theorem singleVortexHamiltonian_def (μ₀ β₂ t₀ ℏ : ℝ) :
    singleVortexHamiltonian μ₀ β₂ t₀ ℏ =
      LinearPMap.unitaryConj singleVortexEquivLp.symm
        (SymmetricFock.lpDirectSum (singleVortexModeOp μ₀ β₂ t₀ ℏ)) := by rfl

/-- Self-adjointness of the single-vortex free Hamiltonian $\hat{H}_1$. -/
theorem isSelfAdjoint_singleVortexHamiltonian (μ₀ β₂ t₀ ℏ : ℝ) :
    IsSelfAdjoint (singleVortexHamiltonian μ₀ β₂ t₀ ℏ) := by
  exact LinearPMap.isSelfAdjoint_unitaryConj
    (SymmetricFock.isSelfAdjoint_lpDirectSum (isSelfAdjoint_singleVortexModeOp μ₀ β₂ t₀ ℏ))

/-- Non-negativity of $\hat{H}_1$ when $0 < \mu_0$ and $0 \le \beta_2 \hbar / t_0$. -/
theorem isNonnegative_singleVortexHamiltonian {μ₀ β₂ t₀ ℏ : ℝ} (hμ : 0 < μ₀)
    (hω : 0 ≤ β₂ * ℏ / t₀) : (singleVortexHamiltonian μ₀ β₂ t₀ ℏ).IsNonnegative := by
  rw [singleVortexHamiltonian_def, LinearPMap.isNonnegative_unitaryConj_iff]
  exact SymmetricFock.isNonnegative_lpDirectSum (isNonnegative_singleVortexModeOp hμ hω)

private lemma single_mem_lpDirectSum_singleVortexModeOp (μ₀ β₂ t₀ ℏ : ℝ) (n : ℕ)
    {φ : MomentumHilbert} (hφ : φ ∈ momentumSqOp.domain) :
    lp.single (E := fun _ : ℕ ↦ MomentumHilbert) 2 n φ ∈
      (SymmetricFock.lpDirectSum (singleVortexModeOp μ₀ β₂ t₀ ℏ)).domain := by
  rw [SymmetricFock.lpDirectSum_domain, SymmetricFock.mem_lpDirectSumDomain_iff]
  have hdom : ∀ k : ℕ, (lp.single (E := fun _ : ℕ ↦ MomentumHilbert) 2 n φ) k ∈
      (singleVortexModeOp μ₀ β₂ t₀ ℏ k).domain := fun k ↦ by
    rcases eq_or_ne k n with rfl | hk
    · rw [lp.coeFn_single, Pi.single_eq_same]
      exact mem_singleVortexModeOp_domain_of_mem_momentumSqOp μ₀ β₂ t₀ ℏ k hφ
    · rw [lp.coeFn_single, Pi.single_eq_of_ne hk]
      exact (singleVortexModeOp μ₀ β₂ t₀ ℏ k).domain.zero_mem
  refine ⟨hdom, summable_of_ne_finset_zero (s := {n}) fun k hk ↦ ?_⟩
  have hzero : (⟨(lp.single (E := fun _ : ℕ ↦ MomentumHilbert) 2 n φ) k, hdom k⟩ :
      (singleVortexModeOp μ₀ β₂ t₀ ℏ k).domain) = 0 :=
    Subtype.ext (by simp [Finset.notMem_singleton.mp hk])
  rw [hzero]; simp

/-- Product states $\varphi \otimes |n\rangle$ with
$\varphi \in \mathcal{D}(\hat{\boldsymbol{p}}^2)$ belong to $\mathcal{D}(\hat{H}_1)$. -/
theorem singleVortexKet_oscKet_mem_domain (μ₀ β₂ t₀ ℏ : ℝ) (n : ℕ)
    {φ : MomentumHilbert} (hφ : φ ∈ momentumSqOp.domain) :
    singleVortexKet φ (oscKet n) ∈ (singleVortexHamiltonian μ₀ β₂ t₀ ℏ).domain := by
  rw [singleVortexHamiltonian_def, LinearPMap.mem_unitaryConj_domain_iff,
    LinearIsometryEquiv.symm_symm, singleVortexEquivLp_singleVortexKet_oscKet]
  exact single_mem_lpDirectSum_singleVortexModeOp μ₀ β₂ t₀ ℏ n hφ

/-- Exact action of $\hat{H}_1$ on $\varphi \otimes |n\rangle$ for
$\varphi \in \mathcal{D}(\hat{\boldsymbol{p}}^2)$. -/
theorem singleVortexHamiltonian_singleVortexKet_oscKet (μ₀ β₂ t₀ ℏ : ℝ) (n : ℕ)
    {φ : MomentumHilbert} (hφ : φ ∈ momentumSqOp.domain) :
    singleVortexHamiltonian μ₀ β₂ t₀ ℏ
        ⟨singleVortexKet φ (oscKet n), singleVortexKet_oscKet_mem_domain μ₀ β₂ t₀ ℏ n hφ⟩ =
      singleVortexKet (((2 * μ₀ : ℝ)⁻¹ : ℂ) • momentumSqOp ⟨φ, hφ⟩ +
        (((β₂ * ℏ / t₀) * ((n : ℝ) + 1 / 2) : ℝ) : ℂ) • φ) (oscKet n) := by
  have hmem := single_mem_lpDirectSum_singleVortexModeOp μ₀ β₂ t₀ ℏ n hφ
  let y : (SymmetricFock.lpDirectSum (singleVortexModeOp μ₀ β₂ t₀ ℏ)).domain :=
    ⟨lp.single 2 n φ, hmem⟩
  have hdom := LinearPMap.map_mem_unitaryConj_domain singleVortexEquivLp.symm
    (SymmetricFock.lpDirectSum (singleVortexModeOp μ₀ β₂ t₀ ℏ)) y
  have h1 : singleVortexHamiltonian μ₀ β₂ t₀ ℏ
      ⟨singleVortexKet φ (oscKet n), singleVortexKet_oscKet_mem_domain μ₀ β₂ t₀ ℏ n hφ⟩ =
      singleVortexHamiltonian μ₀ β₂ t₀ ℏ ⟨singleVortexEquivLp.symm y, hdom⟩ :=
    congrArg (singleVortexHamiltonian μ₀ β₂ t₀ ℏ)
      (Subtype.ext (singleVortexEquivLp_symm_single n φ).symm)
  rw [h1, SymmetricFock.linearPMap_congr_apply (singleVortexHamiltonian_def μ₀ β₂ t₀ ℏ) hdom hdom,
    LinearPMap.unitaryConj_apply_map singleVortexEquivLp.symm
      (SymmetricFock.lpDirectSum (singleVortexModeOp μ₀ β₂ t₀ ℏ)) y]
  have hds : SymmetricFock.lpDirectSum (singleVortexModeOp μ₀ β₂ t₀ ℏ) y =
      lp.single (E := fun _ : ℕ ↦ MomentumHilbert) 2 n
        (((2 * μ₀ : ℝ)⁻¹ : ℂ) • momentumSqOp ⟨φ, hφ⟩ +
          (((β₂ * ℏ / t₀) * ((n : ℝ) + 1 / 2) : ℝ) : ℂ) • φ) := by
    obtain ⟨hdom_k, _⟩ := (SymmetricFock.mem_lpDirectSumDomain_iff).mp hmem
    refine lp.ext (funext fun k ↦ ?_)
    rw [SymmetricFock.lpDirectSum_apply _ y k (hdom_k k)]
    rcases eq_or_ne k n with rfl | hk
    · have harg : (⟨(lp.single (E := fun _ : ℕ ↦ MomentumHilbert) 2 k φ) k, hdom_k k⟩ :
          (singleVortexModeOp μ₀ β₂ t₀ ℏ k).domain) =
          ⟨φ, mem_singleVortexModeOp_domain_of_mem_momentumSqOp μ₀ β₂ t₀ ℏ k hφ⟩ :=
        Subtype.ext (by simp)
      rw [harg, singleVortexModeOp_apply_of_mem_momentumSqOp μ₀ β₂ t₀ ℏ k hφ, lp.coeFn_single,
        Pi.single_eq_same]
    · have hzero : (⟨(lp.single (E := fun _ : ℕ ↦ MomentumHilbert) 2 n φ) k, hdom_k k⟩ :
          (singleVortexModeOp μ₀ β₂ t₀ ℏ k).domain) = 0 := Subtype.ext (by simp [hk])
      have hzero_val : (singleVortexModeOp μ₀ β₂ t₀ ℏ k)
          ⟨(lp.single (E := fun _ : ℕ ↦ MomentumHilbert) 2 n φ) k, hdom_k k⟩ = 0 := by
        rw [hzero]; exact map_zero _
      rw [hzero_val, lp.coeFn_single, Pi.single_eq_of_ne hk]
  rw [hds, singleVortexEquivLp_symm_single]

/-- Absence of complex eigenvalues for $\hat{H}_1$ when $\mu_0 > 0$. -/
theorem singleVortexHamiltonian_no_complex_eigenvalues {μ₀ β₂ t₀ ℏ : ℝ} (hμ : 0 < μ₀)
    (lam : ℂ) (f : (singleVortexHamiltonian μ₀ β₂ t₀ ℏ).domain)
    (hf : singleVortexHamiltonian μ₀ β₂ t₀ ℏ f = lam • (f : SingleVortexHilbert)) :
    (f : SingleVortexHilbert) = 0 := by
  by_cases him : lam.im ≠ 0
  · have hsym := (isSelfAdjoint_singleVortexHamiltonian μ₀ β₂ t₀ ℏ).isFormalAdjoint f f
    rw [hf, inner_smul_left, inner_smul_right, starRingEnd_apply] at hsym
    have hmul : (star lam - lam) * ⟪(f : SingleVortexHilbert), (f : SingleVortexHilbert)⟫_ℂ = 0 :=
      by linear_combination hsym
    have hne : star lam - lam ≠ 0 := fun h0 ↦ by
      have hre : (star lam - lam).im = 0 := by rw [h0, Complex.zero_im]
      simp only [Complex.sub_im, Complex.star_def, Complex.conj_im] at hre; exact him (by linarith)
    exact inner_self_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hne)
  · push Not at him
    rw [show lam = (lam.re : ℂ) from Complex.ext rfl him] at hf
    let g : lp (fun _ : ℕ ↦ MomentumHilbert) 2 := singleVortexEquivLp (f : SingleVortexHilbert)
    have hg_mem : g ∈ (SymmetricFock.lpDirectSum (singleVortexModeOp μ₀ β₂ t₀ ℏ)).domain := by
      have h : (f : SingleVortexHilbert) ∈
          (LinearPMap.unitaryConj singleVortexEquivLp.symm
            (SymmetricFock.lpDirectSum (singleVortexModeOp μ₀ β₂ t₀ ℏ))).domain := f.2
      rwa [LinearPMap.mem_unitaryConj_domain_iff, LinearIsometryEquiv.symm_symm] at h
    obtain ⟨hg_dom, _⟩ := (SymmetricFock.mem_lpDirectSumDomain_iff).mp hg_mem
    have hds_eq : SymmetricFock.lpDirectSum (singleVortexModeOp μ₀ β₂ t₀ ℏ) ⟨g, hg_mem⟩ =
        (lam.re : ℂ) • g := by
      have h1 : singleVortexHamiltonian μ₀ β₂ t₀ ℏ f =
          singleVortexEquivLp.symm
            (SymmetricFock.lpDirectSum (singleVortexModeOp μ₀ β₂ t₀ ℏ) ⟨g, hg_mem⟩) := by
        have hdom_f : (f : SingleVortexHilbert) ∈
            (LinearPMap.unitaryConj singleVortexEquivLp.symm
              (SymmetricFock.lpDirectSum (singleVortexModeOp μ₀ β₂ t₀ ℏ))).domain := f.2
        rw [SymmetricFock.linearPMap_congr_apply (singleVortexHamiltonian_def μ₀ β₂ t₀ ℏ)
          f.2 hdom_f, LinearPMap.unitaryConj_apply]
        exact congrArg singleVortexEquivLp.symm
          (congrArg (SymmetricFock.lpDirectSum (singleVortexModeOp μ₀ β₂ t₀ ℏ)) (Subtype.ext rfl))
      rw [h1] at hf
      have h2 := congrArg singleVortexEquivLp hf
      rwa [singleVortexEquivLp.apply_symm_apply, map_smul] at h2
    have hg_zero : g = 0 := by
      refine lp.ext (funext fun n ↦ MeasureTheory.Lp.ext ?_)
      have hn : singleVortexModeOp μ₀ β₂ t₀ ℏ n ⟨g n, hg_dom n⟩ = (lam.re : ℂ) • g n := by
        have hcoord := congrArg (fun x : lp (fun _ : ℕ ↦ MomentumHilbert) 2 ↦ x n) hds_eq
        rwa [SymmetricFock.lpDirectSum_apply _ ⟨g, hg_mem⟩ n (hg_dom n)] at hcoord
      have hae_mul : (fun p : EuclideanSpace ℝ (Fin 3) ↦
          (singleVortexDispersion μ₀ β₂ t₀ ℏ p n : ℂ) *
            ((g n : EuclideanSpace ℝ (Fin 3) → ℂ) p)) =ᵐ[volume]
          fun p : EuclideanSpace ℝ (Fin 3) ↦
            (lam.re : ℂ) * ((g n : EuclideanSpace ℝ (Fin 3) → ℂ) p) := by
        have h1 : ((singleVortexModeOp μ₀ β₂ t₀ ℏ n ⟨g n, hg_dom n⟩ : MomentumHilbert) :
            EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
            fun p ↦ (singleVortexDispersion μ₀ β₂ t₀ ℏ p n : ℂ) *
              ((g n : EuclideanSpace ℝ (Fin 3) → ℂ) p) :=
          MeasureTheory.l2MultOp_apply_ae volume
            (fun p : EuclideanSpace ℝ (Fin 3) ↦ (singleVortexDispersion μ₀ β₂ t₀ ℏ p n : ℂ))
            ⟨g n, hg_dom n⟩
        have h3 : ((singleVortexModeOp μ₀ β₂ t₀ ℏ n ⟨g n, hg_dom n⟩ : MomentumHilbert) :
            EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
            (((lam.re : ℂ) • g n : MomentumHilbert) : EuclideanSpace ℝ (Fin 3) → ℂ) :=
          Filter.EventuallyEq.of_eq
            (congrArg (fun x : MomentumHilbert ↦ (x : EuclideanSpace ℝ (Fin 3) → ℂ)) hn)
        filter_upwards [h1, MeasureTheory.Lp.coeFn_smul (lam.re : ℂ) (g n), h3]
          with p hp1 hp2 hp3
        rw [← hp1, hp3, hp2, Pi.smul_apply, smul_eq_mul]
      let S : Set (EuclideanSpace ℝ (Fin 3)) :=
        {p | singleVortexDispersion μ₀ β₂ t₀ ℏ p n = lam.re}
      have hS_vol : (volume : Measure (EuclideanSpace ℝ (Fin 3))) S = 0 := by
        let c : ℝ := 2 * μ₀ * (lam.re - (β₂ * ℏ / t₀) * ((n : ℝ) + 1 / 2))
        have hS_eq : S = {p : EuclideanSpace ℝ (Fin 3) | ‖p‖ ^ 2 = c} := by
          ext p; simp only [S, Set.mem_ofPred_eq, singleVortexDispersion_def, c]
          have h2μ : (2 * μ₀ : ℝ) ≠ 0 := by positivity
          exact ⟨fun hp ↦ ((div_eq_iff h2μ).mp (by linarith)).trans (mul_comm _ _),
            fun hp ↦ by have := (div_eq_iff h2μ).mpr (hp.trans (mul_comm _ _)); linarith⟩
        rw [hS_eq]
        rcases lt_or_ge c 0 with hc | hc
        · have hemp : {p : EuclideanSpace ℝ (Fin 3) | ‖p‖ ^ 2 = c} = ∅ := by
            ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            nlinarith [sq_nonneg ‖p‖]
          rw [hemp, measure_empty]
        · have hsph : {p : EuclideanSpace ℝ (Fin 3) | ‖p‖ ^ 2 = c} =
              Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt c) := by
            ext p; simp only [Set.mem_ofPred_eq, mem_sphere_zero_iff_norm]
            exact ⟨fun hp ↦ by rw [← Real.sqrt_sq (norm_nonneg p), hp],
              fun hp ↦ by rw [hp, Real.sq_sqrt hc]⟩
          rw [hsph]
          exact MeasureTheory.Measure.addHaar_sphere volume
            (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt c)
      have hae_ne : ∀ᵐ p : EuclideanSpace ℝ (Fin 3) ∂volume,
          singleVortexDispersion μ₀ β₂ t₀ ℏ p n ≠ lam.re :=
        ae_iff.mpr (by simpa [S] using hS_vol)
      filter_upwards [hae_mul, hae_ne, MeasureTheory.Lp.coeFn_zero ℂ 2 volume]
        with p hmul hne hzero
      have h0n : ((0 : lp (fun _ : ℕ ↦ MomentumHilbert) 2) n :
          EuclideanSpace ℝ (Fin 3) → ℂ) p = 0 := by
        change ((0 : MomentumHilbert) : EuclideanSpace ℝ (Fin 3) → ℂ) p = 0
        rw [hzero, Pi.zero_apply]
      rw [h0n]
      have hsub : ((singleVortexDispersion μ₀ β₂ t₀ ℏ p n : ℂ) - (lam.re : ℂ)) *
          ((g n : EuclideanSpace ℝ (Fin 3) → ℂ) p) = 0 := by linear_combination hmul
      exact (mul_eq_zero.mp hsub).resolve_left fun h0 ↦
        hne (Complex.ofReal_injective (sub_eq_zero.mp h0))
    exact singleVortexEquivLp.injective (by simpa [g] using hg_zero)

/-- Absence of eigenvalues (purely continuous spectrum) for the single-vortex Hamiltonian
$\hat{H}_1$ when $\mu_0 > 0$. -/
theorem singleVortexHamiltonian_no_eigenvalues {μ₀ β₂ t₀ ℏ : ℝ} (hμ : 0 < μ₀) (lam : ℝ)
    (f : (singleVortexHamiltonian μ₀ β₂ t₀ ℏ).domain)
    (hf : singleVortexHamiltonian μ₀ β₂ t₀ ℏ f = (lam : ℂ) • (f : SingleVortexHilbert)) :
    (f : SingleVortexHilbert) = 0 := by
  exact singleVortexHamiltonian_no_complex_eigenvalues hμ (lam : ℂ) f hf

end FreeHamiltonian

end Papers.arxiv_2303_05908

end
