module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Fischbacher, Fritz Gesztesy,
   Roger Nichols, "A Bessel Analog of the Riesz Composition Formula", arXiv:2311.05095,
   https://arxiv.org/abs/2311.05095. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Distribution.Lizorkin
public import Papers.arxiv_2311_05095.OperatorCores

import PaperLib.Analysis.Distribution.SchwartzSpace.FlatSubmodule
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Tempered Riesz Transform `(3.12)`, Lizorkin Space $\mathcal{L}(\mathbb{R}^n)$, and `(3.22)`

This module formalizes the tempered-distribution Bochner–Fourier transform `(3.12)` of the Riesz
potential kernel, the Lizorkin space $\mathcal{L}(\mathbb{R}^n)$ (`SchwartzMap.lizorkinSubmodule`)
and its Fourier-flat image $\Psi(\mathbb{R}^n)$ (`SchwartzMap.psiSubmodule`), the bridge between
the unitary angular-frequency Bochner–Fourier transform (`bochnerFourierSchwartzCLM`) and the
physics-normalized Fourier transform (`SchwartzMap.fourierPhysCLM`), the repaired moment-derivative
identity (`(3.19)`, `main.tex:1035`) with a counterexample refuting the printed prefactor, an
explicit non-compactly-supported flat witness `lizorkinFlatWitness` in $\Psi(\mathbb{R}^n)$,
invariance of $\Psi(\mathbb{R}^n)$ and $\mathcal{L}(\mathbb{R}^n)$ under multiplication by
$|\xi|^{-2\alpha}$, and the semigroup composition formula `(3.22)` for Riesz potentials on
$\mathcal{L}(\mathbb{R}^n)$ from Section 3 of Christoph Fischbacher, Fritz Gesztesy, and Roger
Nichols, *"A Bessel Analog of the Riesz Composition Formula"* (`arXiv:2311.05095v1`,
`main.tex`, lines 955–960 and 1022–1054), under standard Lean
axioms.

## Main declarations

* **Tempered distribution `(3.12)`**: `rieszTemperedDist`, `bochnerFourierTD`,
  `bochnerFourierTD_rieszTemperedDist_apply`, `contDiffOn_rieszTemperedDist_fourier_compl_zero`.
* **Bochner–Fourier bridge to `Lizorkin.lean`**:
  `bochnerFourierSchwartzCLM_eq_smul_fourierPhysCLM`,
  `bochnerFourierInvSchwartzCLM_eq_smul_fourierPhysInvCLM`,
  `mem_lizorkinSubmodule_iff_bochnerFourier_mem_psiSubmodule`,
  `mem_lizorkinSubmodule_iff_bochnerFourierInv_mem_psiSubmodule`,
  `mem_psiSubmodule_iff_bochnerFourierInv_mem_lizorkinSubmodule`,
  `lizorkinBochnerFourierCLE`.
* **Moment-derivative identity (`(3.19)`, `main.tex:1035`) and discrepancy note**:
  `multiIndexDirs`, `prod_inner_multiIndexDirs`,
  `iteratedFDeriv_bochnerFourierSchwartzCLM_zero`,
  `integral_monomial_mul_schwartz_eq_iteratedFDeriv_zero`,
  `integral_monomial_mul_schwartz_ne_printed_1035`.
* **Explicit flat witness in `Ψ(ℝⁿ)`**:
  `lizorkinFlatWitness`, `lizorkinFlatWitness_apply`,
  `lizorkinFlatWitness_mem_psiSubmodule`, `lizorkinFlatWitness_ne_zero`.
* **Multiplier invariance of `Ψ(ℝⁿ)` and `𝒵(ℝⁿ)`**:
  `laplacianNegPowMulFun`, `laplacianNegPowMulFun_mem_psiSubmodule`,
  `laplacianNegPowMulCLM`, `rieszPotentialIntegral_schwartz_rep_of_mem_lizorkinSubmodule`.
* **Semigroup composition `(3.22)`**:
  `rieszPotentialIntegral_comp_of_mem_lizorkinSubmodule`,
  `rieszPotentialIntegral_comp_bochnerFourierInv_testFunction`.

## Source correspondence

All references are to `main.tex` (`arXiv:2311.05095v1`):

* Section 3, eq. `(3.12)` (lines 955–960): `rieszTemperedDist`, `bochnerFourierTD`,
  `bochnerFourierTD_rieszTemperedDist_apply`, `contDiffOn_rieszTemperedDist_fourier_compl_zero`.
* Section 3, Lizorkin space definition and Fourier characterization (lines 1022–1048):
  `bochnerFourierSchwartzCLM_eq_smul_fourierPhysCLM`,
  `mem_lizorkinSubmodule_iff_bochnerFourier_mem_psiSubmodule`, `lizorkinBochnerFourierCLE`,
  `lizorkinFlatWitness`, `lizorkinFlatWitness_mem_psiSubmodule`, `lizorkinFlatWitness_ne_zero`,
  `laplacianNegPowMulFun_mem_psiSubmodule`, `laplacianNegPowMulCLM`.
* Section 3, moment-derivative identity (eq. `(3.19)`, line 1035):
  `integral_monomial_mul_schwartz_eq_iteratedFDeriv_zero`,
  `integral_monomial_mul_schwartz_ne_printed_1035`.
* Section 3, eq. `(3.22)` (lines 1050–1054):
  `rieszPotentialIntegral_schwartz_rep_of_mem_lizorkinSubmodule`,
  `rieszPotentialIntegral_comp_of_mem_lizorkinSubmodule`,
  `rieszPotentialIntegral_comp_bochnerFourierInv_testFunction`.

## Formalization notes

* Section 3, moment-derivative identity (eq. `(3.19)`, `arXiv:2311.05095v1`,
  `main.tex`, line 1035): under the Bochner–Fourier convention
  `(A.1)` (`(f^\wedge)(\xi) = (2\pi)^{-n/2} \int_{\mathbb{R}^n} f(x) e^{-i x \cdot \xi}\,dx`),
  differentiating under the integral sign yields
  $(\partial^m f^\wedge)(0) = (2\pi)^{-n/2} (-i)^{|m|} \int_{\mathbb{R}^n} x^m f(x)\,dx$, so
  $\int_{\mathbb{R}^n} x^m f(x)\,dx = (2\pi)^{n/2} i^{|m|} (\partial^m f^\wedge)(0)$, whereas
  line 1035 prints $i^{-|m|} (\partial^m f^\wedge)(0)$ (omitting $(2\pi)^{n/2}$ and inverting the
  sign of the exponent of $i$). The corrected identity is
  `integral_monomial_mul_schwartz_eq_iteratedFDeriv_zero`, and the printed formula is refuted at
  $n = 1, m = (1)$ by `integral_monomial_mul_schwartz_ne_printed_1035`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Polynomial Set TopologicalSpace Topology
open scoped ComplexConjugate ContDiff Distributions ENNReal FourierTransform NNReal Real
open scoped SchwartzMap

namespace Papers.arxiv_2311_05095

private lemma nontrivial_euclideanSpace_of_pos_liz {n : ℕ} (hn : 0 < n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, fun h ↦ by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h⟩⟩

private lemma contDiffAt_laplacianNegPowSymbol {n : ℕ} (α : ℂ)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    ContDiffAt ℝ ∞ (laplacianNegPowSymbol n α) ξ := by
  let E := EuclideanSpace ℝ (Fin n)
  have hξ0 : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hslit : ((‖ξ‖ ^ 2 : ℝ) : ℂ) ∈ Complex.slitPlane :=
    Complex.ofReal_mem_slitPlane.mpr (pow_pos hξ0 2)
  have hlog : ContDiffAt ℝ ∞ (fun y : E ↦ Complex.log ((‖y‖ ^ 2 : ℝ) : ℂ)) ξ :=
    ((Complex.contDiffAt_log hslit).restrict_scalars ℝ).comp ξ
      (Complex.ofRealCLM.contDiff.contDiffAt.comp ξ (contDiff_norm_sq ℝ).contDiffAt)
  have hexp : ContDiffAt ℝ ∞
      (fun y : E ↦ Complex.exp (Complex.log ((‖y‖ ^ 2 : ℝ) : ℂ) * (-α))) ξ :=
    (Complex.contDiff_exp.restrict_scalars ℝ (𝕜' := ℂ)).contDiffAt.comp ξ
      (hlog.mul (contDiffAt_const (c := -α)))
  refine hexp.congr_of_eventuallyEq ?_
  filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hξ] with y (hy : y ≠ 0)
  have hy_ne : ((‖y‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_pos (norm_pos_iff.mpr hy) 2).ne'
  rw [laplacianNegPowSymbol_apply, Complex.cpow_def_of_ne_zero hy_ne]

/-! ### 1. Tempered Distribution `R_{α,n}` and its Fourier Transform `(3.12)` -/

section TemperedDistribution312

private lemma integrable_rieszPotentialKernel_mul_inv_add_pow {n : ℕ} (hn : 0 < n) {α : ℂ}
    (hα0 : 0 < α.re) (hαn : α.re < (n : ℝ) / 2) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      ‖rieszPotentialKernel n α y‖ * (1 + ‖y‖) ^ (-(n + 1 : ℝ))) volume := by
  let E := EuclideanSpace ℝ (Fin n)
  have hnt : Nontrivial E := nontrivial_euclideanSpace_of_pos_liz hn
  let C₀ : ℝ := ‖(rieszGamma α n)⁻¹‖
  have hC₀ : 0 ≤ C₀ := norm_nonneg _
  have hm : AEStronglyMeasurable (fun y : E ↦
      ‖rieszPotentialKernel n α y‖ * (1 + ‖y‖) ^ (-(n + 1 : ℝ))) volume :=
    ((measurable_rieszPotentialKernel n α).norm.mul
      ((continuous_const.add continuous_norm).measurable.pow_const _)).aestronglyMeasurable
  have hball : IntegrableOn (fun y : E ↦
      ‖rieszPotentialKernel n α y‖ * (1 + ‖y‖) ^ (-(n + 1 : ℝ))) (Metric.ball 0 1) volume := by
    have hs : -(Module.finrank ℝ E : ℝ) < 2 * α.re - (n : ℝ) := by
      rw [finrank_euclideanSpace_fin]; linarith
    refine ((TauCeti.integrableOn_norm_rpow_ball (mu := volume) hs).const_mul C₀).mono'
      hm.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y _
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by positivity) _))]
    by_cases hy : y = 0
    · subst hy
      have hne : 2 * α - (n : ℂ) ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this; linarith
      rw [rieszPotentialKernel_apply]
      simp only [norm_zero, Complex.ofReal_zero, Complex.zero_cpow hne, mul_zero, zero_mul]
      exact mul_nonneg hC₀ (Real.rpow_nonneg le_rfl _)
    · rw [norm_rieszPotentialKernel n α hy]
      have h1 : (1 + ‖y‖) ^ (-(n + 1 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by linarith)
      calc ‖rieszGamma α n‖⁻¹ * ‖y‖ ^ (2 * α.re - (n : ℝ)) * (1 + ‖y‖) ^ (-(n + 1 : ℝ))
          ≤ ‖rieszGamma α n‖⁻¹ * ‖y‖ ^ (2 * α.re - (n : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
              (Real.rpow_nonneg (norm_nonneg _) _))
        _ = C₀ * ‖y‖ ^ (2 * α.re - (n : ℝ)) := by dsimp only [C₀]; rw [mul_one, norm_inv]
  have hcompl : IntegrableOn (fun y : E ↦
      ‖rieszPotentialKernel n α y‖ * (1 + ‖y‖) ^ (-(n + 1 : ℝ)))
      (Metric.closedBall (0 : E) (1 / 2))ᶜ volume := by
    have hpow : 2 * α.re - 2 * (n : ℝ) - 1 < -(Module.finrank ℝ E : ℝ) := by
      rw [finrank_euclideanSpace_fin]; linarith
    have hint := (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff
      (E := E) (mu := volume) (by norm_num : (0 : ℝ) < 1 / 2)).mpr hpow
    refine (hint.const_mul C₀).mono' hm.restrict ?_
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with y hy
    have hy12 : 1 / 2 < ‖y‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    have hy_pos : 0 < ‖y‖ := by linarith
    have hy_ne : y ≠ 0 := norm_pos_iff.mp hy_pos
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by positivity) _)),
      norm_rieszPotentialKernel n α hy_ne]
    have hinv : (1 + ‖y‖) ^ (-(n + 1 : ℝ)) ≤ ‖y‖ ^ (-(n + 1 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hy_pos (by linarith) (by linarith)
    calc ‖rieszGamma α n‖⁻¹ * ‖y‖ ^ (2 * α.re - (n : ℝ)) * (1 + ‖y‖) ^ (-(n + 1 : ℝ))
        ≤ C₀ * ‖y‖ ^ (2 * α.re - (n : ℝ)) * ‖y‖ ^ (-(n + 1 : ℝ)) := by
            dsimp only [C₀]; rw [norm_inv]; gcongr
      _ = C₀ * (‖y‖ ^ (2 * α.re - (n : ℝ)) * ‖y‖ ^ (-(n + 1 : ℝ))) := by ring
      _ = C₀ * ‖y‖ ^ (2 * α.re - 2 * (n : ℝ) - 1) := by rw [← Real.rpow_add hy_pos]; ring_nf
  have huniv : (Metric.ball (0 : E) 1 ∪ (Metric.closedBall (0 : E) (1 / 2))ᶜ) = Set.univ := by
    ext y
    simp only [Set.mem_union, Metric.mem_ball, Set.mem_compl_iff, Metric.mem_closedBall,
      dist_zero_right, not_le, Set.mem_univ, iff_true]
    exact (lt_or_ge ‖y‖ 1).elim Or.inl (fun h ↦ Or.inr (by linarith))
  rw [← integrableOn_univ, ← huniv]; exact hball.union hcompl

private lemma integrable_schwartz_mul_rieszPotentialKernel {n : ℕ} (hn : 0 < n) {α : ℂ}
    (hα0 : 0 < α.re) (hαn : α.re < (n : ℝ) / 2)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ φ x * rieszPotentialKernel n α x) volume := by
  refine (integrable_rieszPotentialKernel_mul_schwartz hn hα0 hαn φ 0).congr (.of_forall fun x ↦ ?_)
  dsimp only
  have hker : rieszPotentialKernel n α (0 - x) = rieszPotentialKernel n α x := by
    simp [rieszPotentialKernel_apply]
  rw [hker, mul_comm]

/-- The Riesz potential kernel `r_{α,n}` viewed as a tempered distribution in `𝓢'(ℝⁿ, ℂ)`
via `φ ↦ ∫ x, φ x * r_{α,n}(x)` for `0 < α.re < n / 2` (`(3.12)`). -/
def rieszTemperedDist (n : ℕ) (hn : 0 < n) (α : ℂ) (hα0 : 0 < α.re) (hαn : α.re < (n : ℝ) / 2) :
    𝓢'(EuclideanSpace ℝ (Fin n), ℂ) := by
  let E := EuclideanSpace ℝ (Fin n)
  let K : ℝ := 2 ^ (n + 1) *
    ∫ x : E, ‖rieszPotentialKernel n α x‖ * (1 + ‖x‖) ^ (-(n + 1 : ℝ))
  have hK0 : 0 ≤ K := mul_nonneg (by positivity) (integral_nonneg fun x ↦
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (add_nonneg zero_le_one (norm_nonneg x)) _))
  let L : 𝓢(E, ℂ) →ₗ[ℂ] ℂ :=
    { toFun φ := ∫ x : E, φ x * rieszPotentialKernel n α x
      map_add' φ₁ φ₂ := by
        simp_rw [add_apply, add_mul]
        exact integral_add (integrable_schwartz_mul_rieszPotentialKernel hn hα0 hαn φ₁)
          (integrable_schwartz_mul_rieszPotentialKernel hn hα0 hαn φ₂)
      map_smul' c φ := by
        simp_rw [smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]
        exact integral_const_mul c _ }
  have hcont : Continuous L := by
    refine WithSeminorms.continuous_of_isBounded (schwartz_withSeminorms ℂ E ℂ)
      (norm_withSeminorms ℂ ℂ) L fun _ ↦ ?_
    let s : Finset (ℕ × ℕ) := {(0, 0), (n + 1, 0)}
    refine ⟨s, (⟨2 * K, by positivity⟩ : ℝ≥0), fun φ ↦ ?_⟩
    simp only [Seminorm.comp_apply, coe_normSeminorm]
    let Cφ : ℝ := 2 ^ (n + 1) *
      (SchwartzMap.seminorm ℝ 0 0 φ + SchwartzMap.seminorm ℝ (n + 1) 0 φ)
    have hs0 : SchwartzMap.seminorm ℝ 0 0 φ ≤ s.sup (schwartzSeminormFamily ℂ E ℂ) φ :=
      (le_of_eq (by simp [SchwartzMap.seminorm_apply])).trans
        (Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ E ℂ)
          (by simp [s] : (0, 0) ∈ s)) φ)
    have hs1 : SchwartzMap.seminorm ℝ (n + 1) 0 φ ≤ s.sup (schwartzSeminormFamily ℂ E ℂ) φ :=
      (le_of_eq (by simp [SchwartzMap.seminorm_apply])).trans
        (Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ E ℂ)
          (by simp [s] : (n + 1, 0) ∈ s)) φ)
    calc ‖∫ x : E, φ x * rieszPotentialKernel n α x‖
        ≤ ∫ x : E, ‖φ x * rieszPotentialKernel n α x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x : E, Cφ * (‖rieszPotentialKernel n α x‖ * (1 + ‖x‖) ^ (-(n + 1 : ℝ))) := by
          refine integral_mono (integrable_schwartz_mul_rieszPotentialKernel hn hα0 hαn φ).norm
            ((integrable_rieszPotentialKernel_mul_inv_add_pow hn hα0 hαn).const_mul Cφ)
            fun x ↦ ?_
          have hsch := schwartz_norm_iteratedFDeriv_le_inv_add_pow φ 0 (n + 1) x
          rw [norm_iteratedFDeriv_zero] at hsch
          rw [norm_mul, mul_comm ‖φ x‖]
          calc ‖rieszPotentialKernel n α x‖ * ‖φ x‖
              ≤ ‖rieszPotentialKernel n α x‖ * (Cφ * (1 + ‖x‖) ^ (-((n + 1 : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_left hsch (norm_nonneg _)
            _ = Cφ * (‖rieszPotentialKernel n α x‖ * (1 + ‖x‖) ^ (-(n + 1 : ℝ))) := by
                push_cast; ring
      _ = K * (SchwartzMap.seminorm ℝ 0 0 φ + SchwartzMap.seminorm ℝ (n + 1) 0 φ) := by
          rw [integral_const_mul]; dsimp only [Cφ, K]; ring
      _ ≤ K * (2 * (s.sup (schwartzSeminormFamily ℂ E ℂ) φ)) := by gcongr; linarith
      _ = (2 * K) * (s.sup (schwartzSeminormFamily ℂ E ℂ) φ) := by ring
  exact ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _ { toLinearMap := L, cont := hcont }

/-- Definitional unfolding of `rieszTemperedDist`. -/
theorem rieszTemperedDist_def (n : ℕ) (hn : 0 < n) (α : ℂ) (hα0 : 0 < α.re)
    (hαn : α.re < (n : ℝ) / 2) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    rieszTemperedDist n hn α hα0 hαn φ = ∫ x, φ x * rieszPotentialKernel n α x := rfl

/-- Evaluation formula for `rieszTemperedDist`. -/
@[simp, grind =]
theorem rieszTemperedDist_apply (n : ℕ) (hn : 0 < n) (α : ℂ) (hα0 : 0 < α.re)
    (hαn : α.re < (n : ℝ) / 2) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    rieszTemperedDist n hn α hα0 hαn φ = ∫ x, φ x * rieszPotentialKernel n α x := rfl

/-- Unitary angular-frequency Bochner–Fourier transform on tempered distributions `𝓢'(ℝⁿ, ℂ)`,
defined by precomposition with `bochnerFourierSchwartzCLM n`. -/
def bochnerFourierTD (n : ℕ) (u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) :
    𝓢'(EuclideanSpace ℝ (Fin n), ℂ) :=
  PointwiseConvergenceCLM.precomp ℂ (bochnerFourierSchwartzCLM n) u

/-- Definitional unfolding of `bochnerFourierTD`. -/
theorem bochnerFourierTD_def (n : ℕ) (u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) :
    bochnerFourierTD n u = PointwiseConvergenceCLM.precomp ℂ (bochnerFourierSchwartzCLM n) u := rfl

/-- Evaluation formula for `bochnerFourierTD`. -/
@[simp, grind =]
theorem bochnerFourierTD_apply (n : ℕ) (u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))
    (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    bochnerFourierTD n u ψ = u (bochnerFourierSchwartzCLM n ψ) := rfl

/-- **Tempered distribution identity `(3.12)`**: for `0 < n` and `0 < α.re < n / 2`, the
Bochner–Fourier transform of the Riesz potential kernel in `𝓢'(ℝⁿ, ℂ)` is given by integration
against `(2π)^{-n/2} |ξ|^{-2α}`. -/
theorem bochnerFourierTD_rieszTemperedDist_apply {n : ℕ} (hn : 0 < n) {α : ℂ}
    (hα0 : 0 < α.re) (hαn : α.re < (n : ℝ) / 2)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    bochnerFourierTD n (rieszTemperedDist n hn α hα0 hαn) ψ =
      ∫ ξ : EuclideanSpace ℝ (Fin n),
        ψ ξ * ((((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * laplacianNegPowSymbol n α ξ) := by
  let E := EuclideanSpace ℝ (Fin n)
  have : NeZero n := ⟨hn.ne'⟩
  have hnt : Nontrivial E := nontrivial_euclideanSpace_of_pos_liz hn
  have hae_ne : ∀ᵐ x : E ∂volume, x ≠ 0 := by
    rw [ae_iff]; simp only [not_not]; exact measure_singleton (0 : E)
  let I : ℝ → ℂ := fun lam ↦
    ∫ x : E, MeasureTheory.bochnerFourier (ψ : E → ℂ) x * besselPotentialKernel n α (-lam) x
  have hlim_spatial : Tendsto I (𝓝[>] (0 : ℝ))
      (𝓝 (bochnerFourierTD n (rieszTemperedDist n hn α hα0 hαn) ψ)) := by
    rw [bochnerFourierTD_apply, rieszTemperedDist_apply]
    have hψhat_eq : (fun x : E ↦
        (bochnerFourierSchwartzCLM n ψ) x * rieszPotentialKernel n α x) =
        fun x : E ↦
          MeasureTheory.bochnerFourier (ψ : E → ℂ) x * rieszPotentialKernel n α x := by
      ext x; rw [bochnerFourierSchwartzCLM_apply]
    rw [hψhat_eq]
    let C_dom : ℝ := Real.pi ^ (-(n : ℝ) / 2) *
      (Real.Gamma ((n : ℝ) / 2 - α.re) / (2 ^ (2 * α.re) * ‖Complex.Gamma α‖)) *
      rieszGammaReal α.re n
    have hgam_pos : 0 < rieszGammaReal α.re n := rieszGammaReal_pos hα0 hαn
    have hC_dom0 : 0 ≤ C_dom := by
      have := Real.Gamma_pos_of_pos (sub_pos.mpr hαn); positivity
    let bound : E → ℝ := fun x ↦ C_dom *
      ‖(bochnerFourierSchwartzCLM n ψ) x * rieszPotentialKernel n (α.re : ℂ) x‖
    have hb_int : Integrable bound volume :=
      (integrable_schwartz_mul_rieszPotentialKernel hn (α := (α.re : ℂ)) hα0 hαn
        (bochnerFourierSchwartzCLM n ψ)).norm.const_mul C_dom
    have hmeas : ∀ᶠ lam : ℝ in 𝓝[>] (0 : ℝ),
        AEStronglyMeasurable
          (fun x : E ↦ MeasureTheory.bochnerFourier (ψ : E → ℂ) x *
            besselPotentialKernel n α (-lam) x) volume := by
      have hbf_meas : AEStronglyMeasurable (MeasureTheory.bochnerFourier (ψ : E → ℂ)) volume :=
        (bochnerFourierSchwartzCLM n ψ).continuous.aestronglyMeasurable.congr
          (.of_forall (bochnerFourierSchwartzCLM_apply n ψ))
      filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
      exact hbf_meas.mul
        (helmholtzNegPow_integrable_kernel n hα0 (neg_ofReal_notMem_Ici hlam)).aestronglyMeasurable
    have hbd : ∀ᶠ lam : ℝ in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂volume,
        ‖MeasureTheory.bochnerFourier (ψ : E → ℂ) x * besselPotentialKernel n α (-lam) x‖ ≤
          bound x := by
      filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
      filter_upwards [hae_ne] with x hx
      have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hsharp := norm_besselPotentialKernel_lt_sharp (n := n) (α := α) (z := -(lam : ℂ))
        hα0 hαn (by simpa using hlam) hx
      have hr_norm : ‖rieszPotentialKernel n (α.re : ℂ) x‖ =
          (rieszGammaReal α.re n)⁻¹ * ‖x‖ ^ (2 * α.re - (n : ℝ)) := by
        rw [rieszPotentialKernel_ofReal_eq α.re hx, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hgam_pos.le)
            (Real.rpow_nonneg hx0.le _))]
      have hker_le : ‖besselPotentialKernel n α (-lam) x‖ ≤
          C_dom * ‖rieszPotentialKernel n (α.re : ℂ) x‖ := by
        calc ‖besselPotentialKernel n α (-lam) x‖
            ≤ Real.pi ^ (-(n : ℝ) / 2) *
                (Real.Gamma ((n : ℝ) / 2 - α.re) / (2 ^ (2 * α.re) * ‖Complex.Gamma α‖)) *
                ‖x‖ ^ (2 * α.re - (n : ℝ)) := hsharp.le
          _ = C_dom * ((rieszGammaReal α.re n)⁻¹ * ‖x‖ ^ (2 * α.re - (n : ℝ))) := by
              dsimp only [C_dom]; field_simp [hgam_pos.ne']
          _ = C_dom * ‖rieszPotentialKernel n (α.re : ℂ) x‖ := by rw [hr_norm]
      dsimp only [bound]
      rw [norm_mul, norm_mul, bochnerFourierSchwartzCLM_apply]
      calc ‖MeasureTheory.bochnerFourier (ψ : E → ℂ) x‖ * ‖besselPotentialKernel n α (-lam) x‖
          ≤ ‖MeasureTheory.bochnerFourier (ψ : E → ℂ) x‖ *
              (C_dom * ‖rieszPotentialKernel n (α.re : ℂ) x‖) :=
            mul_le_mul_of_nonneg_left hker_le (norm_nonneg _)
        _ = C_dom * (‖MeasureTheory.bochnerFourier (ψ : E → ℂ) x‖ *
              ‖rieszPotentialKernel n (α.re : ℂ) x‖) := by ring
    have hpt : ∀ᵐ x ∂volume,
        Tendsto (fun lam : ℝ ↦
            MeasureTheory.bochnerFourier (ψ : E → ℂ) x * besselPotentialKernel n α (-lam) x)
          (𝓝[>] (0 : ℝ))
          (𝓝 (MeasureTheory.bochnerFourier (ψ : E → ℂ) x * rieszPotentialKernel n α x)) := by
      filter_upwards [hae_ne] with x hx
      have ht_z : Tendsto (fun lam : ℝ ↦ -(lam : ℂ)) (𝓝[>] (0 : ℝ))
          (𝓝[{z : ℂ | z.re < 0}] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hc : Continuous (fun lam : ℝ ↦ -(lam : ℂ)) := Complex.continuous_ofReal.neg
          simpa using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam); simp [hlam]
      exact ((tendsto_besselPotentialKernel_nhds_zero_re_neg_rieszPotentialKernel
        hα0 hαn hx).comp ht_z).const_mul _
    exact tendsto_integral_filter_of_dominated_convergence bound hmeas hbd hb_int hpt
  have hparseval : ∀ lam : ℝ, 0 < lam →
      I lam = ∫ ξ : E,
        ψ ξ * ((((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * helmholtzSymbol n α (-lam) ξ) := by
    intro lam hlam
    dsimp only [I]
    have hg_int := helmholtzNegPow_integrable_kernel n hα0 (neg_ofReal_notMem_Ici hlam)
    let G : E × E → ℂ := fun p ↦
      (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
        (Complex.exp (-(⟪p.2, p.1⟫_ℝ : ℂ) * Complex.I) * ψ p.2 *
          besselPotentialKernel n α (-lam) p.1)
    have hG_int : Integrable G (volume.prod volume) := by
      have hmeas : AEStronglyMeasurable G (volume.prod volume) := by
        refine aestronglyMeasurable_const.mul ((AEStronglyMeasurable.mul ?_ ?_))
        · exact ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).mul
            (ψ.continuous.aestronglyMeasurable.comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_snd)
        · exact hg_int.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst
      refine ((hg_int.norm.mul_prod ψ.integrable.norm).const_mul
        ((2 * Real.pi) ^ (-(n : ℝ) / 2))).mono' hmeas (.of_forall fun p ↦ ?_)
      dsimp only [G]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      have hexp1 : ‖Complex.exp (-(⟪p.2, p.1⟫_ℝ : ℂ) * Complex.I)‖ = 1 := by
        rw [Complex.norm_exp]; simp
      rw [hexp1, one_mul]; ring_nf; exact le_rfl
    have h1 : (∫ x : E, MeasureTheory.bochnerFourier (ψ : E → ℂ) x *
          besselPotentialKernel n α (-lam) x) = ∫ p : E × E, G p ∂(volume.prod volume) := by
      rw [integral_prod (μ := volume) (ν := volume) G hG_int]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      have hsmul1 (z w : ℂ) : z • w = z * w := smul_eq_mul z w
      rw [MeasureTheory.bochnerFourier_def, finrank_euclideanSpace_fin, Complex.real_smul]
      simp_rw [hsmul1]
      rw [← integral_const_mul (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ),
        ← integral_mul_const (besselPotentialKernel n α (-lam) x)]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only [G]; ring
    have h2 : (∫ p : E × E, G p ∂(volume.prod volume)) =
        ∫ ξ : E, ψ ξ * ((((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
          helmholtzSymbol n α (-lam) ξ) := by
      rw [integral_prod_symm (μ := volume) (ν := volume) G hG_int]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      have hsmul1 (z w : ℂ) : z • w = z * w := smul_eq_mul z w
      have hbf := bochnerFourier_besselPotentialKernel_eq_smul n hα0 (neg_ofReal_notMem_Ici hlam) y
      rw [MeasureTheory.bochnerFourier_def, finrank_euclideanSpace_fin, Complex.real_smul,
        Complex.real_smul] at hbf
      simp_rw [hsmul1] at hbf ⊢
      rw [← hbf, ← mul_assoc,
        ← integral_const_mul (ψ y * (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ))]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only [G]; rw [real_inner_comm y x]; ring
    exact h1.trans h2
  have hlim_freq : Tendsto
      (fun lam : ℝ ↦ ∫ ξ : E,
        ψ ξ * ((((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * helmholtzSymbol n α (-lam) ξ))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ ξ : E, ψ ξ *
        ((((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * laplacianNegPowSymbol n α ξ))) := by
    let c2pi : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2)
    let bound : E → ℝ := fun ξ ↦ c2pi *
      ‖laplacianNegPowSymbol n α ξ *
        MeasureTheory.bochnerFourier (bochnerFourierInvSchwartzCLM n ψ : E → ℂ) ξ‖
    have hb_int : Integrable bound volume :=
      (integrable_laplacianNegPowSymbol_mul_bochnerFourier_schwartz hn hα0 hαn
        (bochnerFourierInvSchwartzCLM n ψ)).norm.const_mul c2pi
    have hmeas : ∀ᶠ lam : ℝ in 𝓝[>] (0 : ℝ),
        AEStronglyMeasurable (fun ξ : E ↦
          ψ ξ * ((c2pi : ℂ) * helmholtzSymbol n α (-lam) ξ)) volume := by
      filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
      exact (ψ.continuous.mul (continuous_const.mul
        (continuous_helmholtzSymbol n α (neg_ofReal_notMem_Ici hlam)))).aestronglyMeasurable
    have hbd : ∀ᶠ lam : ℝ in 𝓝[>] (0 : ℝ), ∀ᵐ ξ ∂volume,
        ‖ψ ξ * ((c2pi : ℂ) * helmholtzSymbol n α (-lam) ξ)‖ ≤ bound ξ := by
      filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
      filter_upwards [hae_ne] with ξ hξ
      have hξ0 : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      have hpos_lam : 0 < ‖ξ‖ ^ 2 + lam := by positivity
      have hhelm_norm : ‖helmholtzSymbol n α (-lam) ξ‖ = (‖ξ‖ ^ 2 + lam) ^ (-α.re) := by
        rw [helmholtzSymbol_apply, sub_neg_eq_add, ← Complex.ofReal_add,
          Complex.norm_cpow_eq_rpow_re_of_pos hpos_lam, Complex.neg_re]
      have hsym_norm : ‖laplacianNegPowSymbol n α ξ‖ = (‖ξ‖ ^ 2) ^ (-α.re) := by
        rw [laplacianNegPowSymbol_apply,
          Complex.norm_cpow_eq_rpow_re_of_pos (pow_pos hξ0 2), Complex.neg_re]
      have hle_sym : ‖helmholtzSymbol n α (-lam) ξ‖ ≤ ‖laplacianNegPowSymbol n α ξ‖ := by
        rw [hhelm_norm, hsym_norm]
        exact Real.rpow_le_rpow_of_nonpos (pow_pos hξ0 2) (by linarith) (by linarith)
      have hψ_eq : MeasureTheory.bochnerFourier (bochnerFourierInvSchwartzCLM n ψ : E → ℂ) ξ =
          ψ ξ := by
        rw [← bochnerFourierSchwartzCLM_apply,
          bochnerFourierSchwartzCLM_bochnerFourierInvSchwartzCLM]
      dsimp only [bound]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ c2pi),
        norm_mul, hψ_eq, mul_comm ‖laplacianNegPowSymbol n α ξ‖]
      calc ‖ψ ξ‖ * (c2pi * ‖helmholtzSymbol n α (-lam) ξ‖)
          ≤ ‖ψ ξ‖ * (c2pi * ‖laplacianNegPowSymbol n α ξ‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle_sym (by positivity))
              (norm_nonneg _)
        _ = c2pi * (‖ψ ξ‖ * ‖laplacianNegPowSymbol n α ξ‖) := by ring
    have hpt : ∀ᵐ ξ ∂volume,
        Tendsto (fun lam : ℝ ↦ ψ ξ * ((c2pi : ℂ) * helmholtzSymbol n α (-lam) ξ))
          (𝓝[>] (0 : ℝ))
          (𝓝 (ψ ξ * ((c2pi : ℂ) * laplacianNegPowSymbol n α ξ))) := by
      filter_upwards [hae_ne] with ξ hξ
      have hξ0 : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      have hslit : ((‖ξ‖ ^ 2 : ℝ) : ℂ) ∈ Complex.slitPlane :=
        Complex.ofReal_mem_slitPlane.mpr (pow_pos hξ0 2)
      have hcont : ContinuousAt
          (fun lam : ℝ ↦ (((‖ξ‖ ^ 2 : ℝ) : ℂ) - (-(lam : ℂ))) ^ (-α)) 0 :=
        ContinuousAt.cpow (by fun_prop) continuousAt_const (by simpa using hslit)
      have hlim_s : Tendsto (fun lam : ℝ ↦ helmholtzSymbol n α (-lam) ξ) (𝓝[>] (0 : ℝ))
          (𝓝 (laplacianNegPowSymbol n α ξ)) := by
        simpa [helmholtzSymbol_apply, laplacianNegPowSymbol_apply] using
          hcont.tendsto.mono_left nhdsWithin_le_nhds
      exact (hlim_s.const_mul (c2pi : ℂ)).const_mul (ψ ξ)
    exact tendsto_integral_filter_of_dominated_convergence bound hmeas hbd hb_int hpt
  have hlim_spatial' : Tendsto
      (fun lam : ℝ ↦ ∫ ξ : E,
        ψ ξ * ((((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * helmholtzSymbol n α (-lam) ξ))
      (𝓝[>] (0 : ℝ))
      (𝓝 (bochnerFourierTD n (rieszTemperedDist n hn α hα0 hαn) ψ)) :=
    hlim_spatial.congr' (eventually_nhdsWithin_of_forall fun _ hlam ↦ hparseval _ hlam)
  exact tendsto_nhds_unique hlim_spatial' hlim_freq

/-- The Fourier-side density `(2π)^{-n/2} |ξ|^{-2α}` of `(3.12)` is `C^∞` on `ℝⁿ \ {0}`
for every `n : ℕ` and `α : ℂ`. -/
theorem contDiffOn_rieszTemperedDist_fourier_compl_zero (n : ℕ) (α : ℂ) :
    ContDiffOn ℝ ∞
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * laplacianNegPowSymbol n α ξ)
      ({0} : Set (EuclideanSpace ℝ (Fin n)))ᶜ := fun _ hξ ↦
  (contDiff_const.contDiffAt.mul (contDiffAt_laplacianNegPowSymbol α hξ)).contDiffWithinAt

end TemperedDistribution312

/-! ### 2. Bochner–Fourier Bridge to `SchwartzMap.lizorkinSubmodule` and `psiSubmodule` -/

section BochnerLizorkinBridge

/-- The unitary angular-frequency Bochner–Fourier transform on `𝓢(ℝⁿ, ℂ)` equals
`(2π)^{-n/2} • SchwartzMap.fourierPhysCLM`. -/
theorem bochnerFourierSchwartzCLM_eq_smul_fourierPhysCLM (n : ℕ)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    bochnerFourierSchwartzCLM n f =
      (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) •
        SchwartzMap.fourierPhysCLM (EuclideanSpace ℝ (Fin n)) ℂ f := by
  ext ξ
  rw [bochnerFourierSchwartzCLM_def, smul_apply, ContinuousLinearMap.comp_apply,
    smul_apply, smul_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourierPhysCLM_apply]
  rfl

/-- The unitary angular-frequency inverse Bochner–Fourier transform on `𝓢(ℝⁿ, ℂ)` equals
`(2π)^{n/2} • SchwartzMap.fourierPhysInvCLM`. -/
theorem bochnerFourierInvSchwartzCLM_eq_smul_fourierPhysInvCLM (n : ℕ)
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    bochnerFourierInvSchwartzCLM n g =
      (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) •
        SchwartzMap.fourierPhysInvCLM (EuclideanSpace ℝ (Fin n)) ℂ g := by
  ext x
  rw [bochnerFourierInvSchwartzCLM_apply, MeasureTheory.bochnerFourierInv_eq_bochnerFourier_neg,
    MeasureTheory.bochnerFourier_eq_smul_fourier, smul_apply,
    SchwartzMap.fourierPhysInvCLM_apply, finrank_euclideanSpace_fin]
  have hneg : (𝓕 (g : EuclideanSpace ℝ (Fin n) → ℂ)) ((2 * Real.pi)⁻¹ • (-x)) =
      (𝓕⁻ (g : EuclideanSpace ℝ (Fin n) → ℂ)) ((2 * Real.pi)⁻¹ • x) := by
    rw [Real.fourierInv_eq_fourier_neg, smul_neg]
  rw [hneg, SchwartzMap.fourierInv_coe g, Complex.real_smul, Complex.real_smul, smul_eq_mul,
    ← mul_assoc]
  congr 1
  rw [← Complex.ofReal_mul]
  congr 1
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [inv_pow, ← Real.rpow_natCast (2 * Real.pi) n, ← Real.rpow_neg h2pi.le,
    ← Real.rpow_add h2pi]
  congr 1; ring

private lemma smul_mem_psiSubmodule_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℂ} (hc : c ≠ 0) {ψ : 𝓢(E, ℂ)} :
    c • ψ ∈ SchwartzMap.psiSubmodule E ↔ ψ ∈ SchwartzMap.psiSubmodule E := by
  refine ⟨fun h ↦ ?_, fun h ↦ (SchwartzMap.psiSubmodule E).smul_mem c h⟩
  have h' := (SchwartzMap.psiSubmodule E).smul_mem c⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h'

/-- **Fourier characterization of Lizorkin space under Bochner normalization**:
`f ∈ 𝒵(ℝⁿ)` if and only if `bochnerFourierSchwartzCLM n f ∈ Ψ(ℝⁿ)`. -/
theorem mem_lizorkinSubmodule_iff_bochnerFourier_mem_psiSubmodule {n : ℕ}
    {f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)} :
    f ∈ SchwartzMap.lizorkinSubmodule (EuclideanSpace ℝ (Fin n)) ↔
      bochnerFourierSchwartzCLM n f ∈ SchwartzMap.psiSubmodule (EuclideanSpace ℝ (Fin n)) := by
  have hc : (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) _).ne'
  rw [bochnerFourierSchwartzCLM_eq_smul_fourierPhysCLM, smul_mem_psiSubmodule_iff hc,
    SchwartzMap.mem_lizorkinSubmodule_iff_fourierPhysCLM_mem_psiSubmodule]

/-- **Inverse-Fourier characterization of Lizorkin space under Bochner normalization**:
`f ∈ 𝒵(ℝⁿ)` if and only if `bochnerFourierInvSchwartzCLM n f ∈ Ψ(ℝⁿ)`. -/
theorem mem_lizorkinSubmodule_iff_bochnerFourierInv_mem_psiSubmodule {n : ℕ}
    {f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)} :
    f ∈ SchwartzMap.lizorkinSubmodule (EuclideanSpace ℝ (Fin n)) ↔
      bochnerFourierInvSchwartzCLM n f ∈ SchwartzMap.psiSubmodule (EuclideanSpace ℝ (Fin n)) := by
  have hc : (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) _).ne'
  rw [bochnerFourierInvSchwartzCLM_eq_smul_fourierPhysInvCLM, smul_mem_psiSubmodule_iff hc,
    SchwartzMap.mem_lizorkinSubmodule_iff_fourierPhysInvCLM_mem_psiSubmodule]

/-- Dual characterization: `ψ ∈ Ψ(ℝⁿ)` if and only if `bochnerFourierInvSchwartzCLM n ψ ∈ 𝒵(ℝⁿ)`. -/
theorem mem_psiSubmodule_iff_bochnerFourierInv_mem_lizorkinSubmodule {n : ℕ}
    {ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)} :
    ψ ∈ SchwartzMap.psiSubmodule (EuclideanSpace ℝ (Fin n)) ↔
      bochnerFourierInvSchwartzCLM n ψ ∈
        SchwartzMap.lizorkinSubmodule (EuclideanSpace ℝ (Fin n)) := by
  rw [mem_lizorkinSubmodule_iff_bochnerFourier_mem_psiSubmodule,
    bochnerFourierSchwartzCLM_bochnerFourierInvSchwartzCLM]

/-- Continuous `ℂ`-linear equivalence `𝒵(ℝⁿ) ≃L[ℂ] Ψ(ℝⁿ)` induced by `bochnerFourierSchwartzCLM`
and `bochnerFourierInvSchwartzCLM`. -/
def lizorkinBochnerFourierCLE (n : ℕ) :
    SchwartzMap.lizorkinSubmodule (EuclideanSpace ℝ (Fin n)) ≃L[ℂ]
      SchwartzMap.psiSubmodule (EuclideanSpace ℝ (Fin n)) where
  toFun f := ⟨bochnerFourierSchwartzCLM n f.1,
    mem_lizorkinSubmodule_iff_bochnerFourier_mem_psiSubmodule.mp f.2⟩
  invFun ψ := ⟨bochnerFourierInvSchwartzCLM n ψ.1,
    mem_psiSubmodule_iff_bochnerFourierInv_mem_lizorkinSubmodule.mp ψ.2⟩
  map_add' _ _ := by ext; simp [map_add]
  map_smul' _ _ := by ext; simp [map_smul]
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp
  continuous_toFun :=
    ((bochnerFourierSchwartzCLM n).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((bochnerFourierInvSchwartzCLM n).continuous.comp continuous_subtype_val).subtype_mk _

end BochnerLizorkinBridge

/-! ### 3. Repaired Moment-Derivative Identity (`(3.19)`, `main.tex:1035`) and Counterexample -/

section MomentDerivativeIdentity

/-- The tuple of `|m| = ∑ j, m j` standard basis directions in `ℝⁿ` corresponding to a
multi-index `m : Fin n → ℕ` (repeating `e_j` with multiplicity `m j`). -/
def multiIndexDirs {n : ℕ} (m : Fin n → ℕ) : Fin (∑ j, m j) → EuclideanSpace ℝ (Fin n) :=
  fun k ↦ EuclideanSpace.single (finSigmaFinEquiv.symm k).1 1

/-- The product of inner products `∏ k, ⟪x, multiIndexDirs m k⟫` equals the coordinate monomial
`∏ j, (x j) ^ m j`. -/
theorem prod_inner_multiIndexDirs {n : ℕ} (m : Fin n → ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (∏ k : Fin (∑ j, m j), (⟪x, multiIndexDirs m k⟫_ℝ : ℂ)) = ∏ j : Fin n, (x j : ℂ) ^ m j := by
  rw [← Equiv.prod_comp finSigmaFinEquiv]
  simp only [multiIndexDirs, Equiv.symm_apply_apply, EuclideanSpace.inner_single_right,
    starRingEnd_apply, star_trivial, one_mul]
  rw [Fintype.prod_sigma (fun a : (Σ j : Fin n, Fin (m j)) ↦ (x a.1 : ℂ))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp

private lemma iteratedFDeriv_comp_const_smul_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} (hg : ContDiff ℝ ∞ g) (r : ℝ) (s : ℕ) (v : Fin s → E) :
    iteratedFDeriv ℝ s (fun ξ : E ↦ g (r • ξ)) 0 v = (r ^ s) • iteratedFDeriv ℝ s g 0 v := by
  have hscale : (fun ξ : E ↦ g (r • ξ)) = g ∘ (r • ContinuousLinearMap.id ℝ E) := rfl
  rw [hscale, ContinuousLinearMap.iteratedFDeriv_comp_right (r • ContinuousLinearMap.id ℝ E)
    hg 0 (mod_cast le_top)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_zero]
  rw [ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Derivative of `bochnerFourierSchwartzCLM n f` at `0` in terms of polynomial moments. -/
theorem iteratedFDeriv_bochnerFourierSchwartzCLM_zero {n : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (m : Fin n → ℕ) :
    iteratedFDeriv ℝ (∑ j, m j) (bochnerFourierSchwartzCLM n f) 0 (multiIndexDirs m) =
      (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * (-Complex.I) ^ (∑ j, m j) *
        ∫ x : EuclideanSpace ℝ (Fin n), (∏ j, (x j : ℂ) ^ m j) * f x := by
  let s : ℕ := ∑ j, m j
  have hfn : (bochnerFourierSchwartzCLM n f : EuclideanSpace ℝ (Fin n) → ℂ) =
      (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) •
        (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          ((𝓕 f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ((2 * Real.pi)⁻¹ • ξ))) := by
    ext ξ
    rw [Pi.smul_apply, bochnerFourierSchwartzCLM_eq_smul_fourierPhysCLM, smul_apply,
      SchwartzMap.fourierPhysCLM_apply]
  have hfourier_smooth : ContDiff ℝ ∞ (𝓕 f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :=
    (𝓕 f).smooth ⊤
  have hsmooth_comp :
      ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        ((𝓕 f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ((2 * Real.pi)⁻¹ • ξ))) :=
    hfourier_smooth.comp (contDiff_const_smul (2 * Real.pi)⁻¹)
  have hsmooth_at :
      ContDiffAt ℝ s (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        ((𝓕 f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ((2 * Real.pi)⁻¹ • ξ))) 0 :=
    hsmooth_comp.contDiffAt.of_le (mod_cast le_top)
  rw [hfn]
  change (iteratedFDeriv ℝ s
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) •
          ((𝓕 f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ((2 * Real.pi)⁻¹ • ξ))) 0)
      (multiIndexDirs m) = _
  rw [iteratedFDeriv_const_smul_apply' (R := ℂ) hsmooth_at, smul_apply,
    iteratedFDeriv_comp_const_smul_zero hfourier_smooth (2 * Real.pi)⁻¹ (∑ j, m j)
      (multiIndexDirs m),
    SchwartzMap.iteratedFDeriv_fourier_zero f (∑ j, m j) (multiIndexDirs m)]
  simp_rw [prod_inner_multiIndexDirs]
  simp only [Complex.real_smul, smul_eq_mul]
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hpow : (((2 * Real.pi)⁻¹ ^ s : ℝ) : ℂ) * (-(2 * Real.pi * Complex.I)) ^ s =
      (-Complex.I) ^ s := by
    push_cast; rw [← mul_pow]; congr 1; field_simp [h2pi]
  calc (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
        ((((2 * Real.pi)⁻¹ ^ s : ℝ) : ℂ) *
          ((-(2 * Real.pi * Complex.I)) ^ s *
            ∫ x : EuclideanSpace ℝ (Fin n), (∏ j, (x j : ℂ) ^ m j) * f x))
      = (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
          ((((2 * Real.pi)⁻¹ ^ s : ℝ) : ℂ) * (-(2 * Real.pi * Complex.I)) ^ s) *
          ∫ x : EuclideanSpace ℝ (Fin n), (∏ j, (x j : ℂ) ^ m j) * f x := by ring
    _ = (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * (-Complex.I) ^ s *
          ∫ x : EuclideanSpace ℝ (Fin n), (∏ j, (x j : ℂ) ^ m j) * f x := by rw [hpow]

/-- **Repaired moment-derivative identity (`main.tex:1035`)**: under the Bochner–Fourier
convention `(A.1)`, for every `f ∈ 𝓢(ℝⁿ, ℂ)` and multi-index `m : Fin n → ℕ`,
`∫ x, x^m f(x) dx = (2π)^{n/2} i^{|m|} (∂^m f^∧)(0)`. -/
theorem integral_monomial_mul_schwartz_eq_iteratedFDeriv_zero {n : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (m : Fin n → ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin n), (∏ j, (x j : ℂ) ^ m j) * f x =
      (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) * Complex.I ^ (∑ j, m j) *
        iteratedFDeriv ℝ (∑ j, m j) (bochnerFourierSchwartzCLM n f) 0 (multiIndexDirs m) := by
  rw [iteratedFDeriv_bochnerFourierSchwartzCLM_zero f m]
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hreal_prod :
      (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) * (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) =
        1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add h2pi]
    have hexp0 : (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 := by ring
    rw [hexp0, Real.rpow_zero, Complex.ofReal_one]
  have hi_prod : Complex.I ^ (∑ j, m j) * (-Complex.I) ^ (∑ j, m j) = 1 := by
    rw [← mul_pow, mul_neg, Complex.I_mul_I, neg_neg, one_pow]
  calc ∫ x : EuclideanSpace ℝ (Fin n), (∏ j, (x j : ℂ) ^ m j) * f x
      = ((((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) * (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ)) *
          (Complex.I ^ (∑ j, m j) * (-Complex.I) ^ (∑ j, m j)) *
          ∫ x : EuclideanSpace ℝ (Fin n), (∏ j, (x j : ℂ) ^ m j) * f x := by
          rw [hreal_prod, hi_prod, one_mul, one_mul]
    _ = (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) * Complex.I ^ (∑ j, m j) *
          ((((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * (-Complex.I) ^ (∑ j, m j) *
            ∫ x : EuclideanSpace ℝ (Fin n), (∏ j, (x j : ℂ) ^ m j) * f x) := by ring

/-- **Discrepancy counterexample for printed `(3.19)` (`main.tex:1035`)**: on `ℝ¹` with `m = (1)`
and
`f(x) = x₀ exp(-|x|²)`, `∫ x, x₀ f(x) dx ≠ i^{-1} (∂¹ f^∧)(0)` (both the `(2π)^{1/2}` factor
and the `+1` vs `-1` exponent of `i` in `main.tex:1035` are needed). -/
theorem integral_monomial_mul_schwartz_ne_printed_1035 :
    let m : Fin 1 → ℕ := fun _ ↦ 1
    let f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) :=
      SchwartzMap.smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 : ℂ))
        (SchwartzMap.gaussian (b := 1) zero_lt_one)
    ∫ x : EuclideanSpace ℝ (Fin 1), (∏ j, (x j : ℂ) ^ m j) * f x ≠
      Complex.I ^ (-(∑ j, m j : ℤ)) *
        iteratedFDeriv ℝ (∑ j, m j) (bochnerFourierSchwartzCLM 1 f) 0 (multiIndexDirs m) := by
  intro m f heq
  have hcoord : (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0).HasTemperateGrowth :=
    (EuclideanSpace.proj (0 : Fin 1)).hasTemperateGrowth
  have htg : (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp hcoord
  have hint_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin 1), ‖x‖ ^ 2 * Real.exp (-‖x‖ ^ 2) := by
    have hint : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2 * Real.exp (-‖x‖ ^ 2))
        volume := by
      have hf2 := (SchwartzMap.smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 : ℂ))
        (SchwartzMap.smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 : ℂ))
          (SchwartzMap.gaussian (b := 1) zero_lt_one))).integrable (μ := volume)
      refine hf2.norm.congr (.of_forall fun x ↦ ?_)
      dsimp only
      rw [SchwartzMap.smulLeftCLM_apply_apply htg, SchwartzMap.smulLeftCLM_apply_apply htg,
        SchwartzMap.gaussian_apply]
      simp_rw [smul_eq_mul]
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_exp, Real.norm_eq_abs,
        ← Complex.ofReal_pow]
      simp only [neg_mul, one_mul, Complex.neg_re, Complex.ofReal_re,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
      rw [← mul_assoc, ← sq, sq_abs]
    refine (integral_pos_iff_support_of_nonneg (fun x ↦ by positivity) hint).mpr ?_
    have hsub : Metric.ball (EuclideanSpace.single (0 : Fin 1) 1) (1 / 2) ⊆
        Function.support
          (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2 * Real.exp (-‖x‖ ^ 2)) := by
      intro x hx
      rw [Function.mem_support]
      have hx_ne : x ≠ 0 := by
        intro h0; rw [h0, Metric.mem_ball, dist_zero_left] at hx
        have hn1 : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by
          rw [show EuclideanSpace.single (0 : Fin 1) (1 : ℝ) =
            PiLp.single 2 (0 : Fin 1) (1 : ℝ) from rfl, PiLp.norm_single, Real.norm_eq_abs, abs_one]
        rw [hn1] at hx; linarith
      exact (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hx_ne)) (Real.exp_pos _)).ne'
    exact lt_of_lt_of_le (Metric.measure_ball_pos volume _ (by norm_num)) (measure_mono hsub)
  have hlhs_eq :
      (∫ x : EuclideanSpace ℝ (Fin 1), (∏ j, (x j : ℂ) ^ m j) * f x) =
        ((∫ x : EuclideanSpace ℝ (Fin 1), ‖x‖ ^ 2 * Real.exp (-‖x‖ ^ 2) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [m, f]
    rw [Fin.prod_univ_one, pow_one, SchwartzMap.smulLeftCLM_apply_apply htg,
      SchwartzMap.gaussian_apply, ← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq]
    simp only [smul_eq_mul, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, one_mul, neg_mul,
      Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow]
    ring
  have hlhs_ne : (∫ x : EuclideanSpace ℝ (Fin 1), (∏ j, (x j : ℂ) ^ m j) * f x) ≠ 0 := by
    rw [hlhs_eq]; exact Complex.ofReal_ne_zero.mpr hint_pos.ne'
  have hrep := integral_monomial_mul_schwartz_eq_iteratedFDeriv_zero f m
  simp only [Nat.cast_one] at hrep
  have hsum : ∑ j, m j = 1 := by simp [m]
  let D : ℂ := iteratedFDeriv ℝ (∑ j, m j) (bochnerFourierSchwartzCLM 1 f) 0 (multiIndexDirs m)
  have hD_ne : D ≠ 0 := by
    intro hD0; apply hlhs_ne; rw [hrep]
    change (((2 * Real.pi) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * Complex.I ^ (∑ j, m j) * D = 0
    rw [hD0, mul_zero]
  have hsum_z : (∑ j, (m j : ℤ)) = 1 := by simp [m]
  have hprinted_eq : Complex.I ^ (-(∑ j, m j : ℤ)) * D = -Complex.I * D := by
    rw [hsum_z, zpow_neg_one, Complex.inv_I]
  have htrue_eq :
      (((2 * Real.pi) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * Complex.I ^ (∑ j, m j) * D =
        (((2 * Real.pi) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * Complex.I * D := by
    rw [hsum, pow_one]
  have hcomb : ((((2 * Real.pi) ^ ((1 : ℝ) / 2) : ℝ) + 1 : ℝ) : ℂ) * Complex.I * D = 0 := by
    have hdiff : (((2 * Real.pi) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * Complex.I * D - (-Complex.I * D) =
        0 := by
      rw [← htrue_eq, ← hprinted_eq, ← hrep, heq, sub_self]
    calc ((((2 * Real.pi) ^ ((1 : ℝ) / 2) : ℝ) + 1 : ℝ) : ℂ) * Complex.I * D
        = (((2 * Real.pi) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * Complex.I * D - (-Complex.I * D) := by
            push_cast; ring
      _ = 0 := hdiff
  have hfac_ne : ((((2 * Real.pi) ^ ((1 : ℝ) / 2) : ℝ) + 1 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  rcases mul_eq_zero.mp hcomb with h1 | h2
  · rcases mul_eq_zero.mp h1 with h1a | h1b
    · exact hfac_ne h1a
    · exact Complex.I_ne_zero h1b
  · exact hD_ne h2

end MomentDerivativeIdentity

/-! ### 3. Explicit Non-Compactly-Supported Flat Witness in `Ψ(ℝⁿ)` -/

section ExplicitFlatWitness

private lemma polynomial_eval_inv_mul_expNegInvGlue_bdd (p : ℝ[X]) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, ‖p.eval t⁻¹ * expNegInvGlue t‖ ≤ B := by
  have htend0 := expNegInvGlue.tendsto_polynomial_inv_mul_zero p
  rw [Metric.tendsto_nhds] at htend0
  obtain ⟨r, hr0, hr⟩ := Metric.eventually_nhds_iff.mp (htend0 1 zero_lt_one)
  have htend_inf : Tendsto (fun t : ℝ ↦ p.eval t⁻¹) atTop (𝓝 (p.eval 0)) :=
    (p.continuous.tendsto 0).comp tendsto_inv_atTop_zero
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp htend_inf 1 zero_lt_one)
  let R : ℝ := max r R₀
  have hcomp_bdd : BddAbove ((fun t : ℝ ↦ ‖p.eval t⁻¹ * expNegInvGlue t‖) '' Set.Icc r R) :=
    (isCompact_Icc.image_of_continuousOn
      (expNegInvGlue.continuous_polynomial_eval_inv_mul p).norm.continuousOn).bddAbove
  obtain ⟨M, hM⟩ := hcomp_bdd
  let B : ℝ := max 1 (max (|p.eval 0| + 1) M)
  refine ⟨B, le_trans zero_le_one (le_max_left _ _), fun t ↦ ?_⟩
  by_cases ht0 : t ≤ 0
  · simp only [expNegInvGlue.zero_of_nonpos ht0, mul_zero, norm_zero]
    exact le_trans zero_le_one (le_max_left _ _)
  · push Not at ht0
    by_cases htr : t < r
    · have hdist : dist t 0 < r := by simpa [Real.norm_of_nonneg ht0.le] using htr
      have h1 := hr hdist; rw [dist_zero_right] at h1
      exact h1.le.trans (le_max_left _ _)
    · push Not at htr
      by_cases htR : t ≤ R
      · exact (hM ⟨t, ⟨htr, htR⟩, rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))
      · push Not at htR
        have hR0_le : R₀ ≤ t := (le_max_right r R₀).trans htR.le
        have hd := hR₀ t hR0_le; rw [Real.dist_eq] at hd
        have hp_le : |p.eval t⁻¹| ≤ |p.eval 0| + 1 := by
          have := abs_sub_abs_le_abs_sub (p.eval t⁻¹) (p.eval 0); linarith
        have hglue_le : expNegInvGlue t ≤ 1 := by
          simp only [expNegInvGlue, not_le.mpr ht0, ↓reduceIte, Real.exp_le_one_iff,
            Left.neg_nonpos_iff]
          exact inv_nonneg.mpr ht0.le
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (expNegInvGlue.nonneg t)]
        calc |p.eval t⁻¹| * expNegInvGlue t
            ≤ (|p.eval 0| + 1) * 1 :=
              mul_le_mul hp_le hglue_le (expNegInvGlue.nonneg t) (by positivity)
          _ = |p.eval 0| + 1 := mul_one _
          _ ≤ B := (le_max_left _ _).trans (le_max_right _ _)

private lemma norm_iteratedFDeriv_polynomial_eval_inv_mul_expNegInvGlue_bdd (k : ℕ) :
    ∀ p : ℝ[X], ∃ B : ℝ, 0 ≤ B ∧
      ∀ t : ℝ, ‖iteratedFDeriv ℝ k (fun x : ℝ ↦ p.eval x⁻¹ * expNegInvGlue x) t‖ ≤ B := by
  induction k with
  | zero =>
    intro p; obtain ⟨B, hB0, hB⟩ := polynomial_eval_inv_mul_expNegInvGlue_bdd p
    exact ⟨B, hB0, fun t ↦ by rw [norm_iteratedFDeriv_zero]; exact hB t⟩
  | succ k ih =>
    intro p; obtain ⟨B, hB0, hB⟩ := ih (X ^ 2 * (p - derivative p))
    refine ⟨B, hB0, fun t ↦ ?_⟩
    let F : ℝ → ℝ := fun x ↦ (X ^ 2 * (p - derivative p)).eval x⁻¹ * expNegInvGlue x
    have hfderiv_eq : fderiv ℝ (fun x : ℝ ↦ p.eval x⁻¹ * expNegInvGlue x) =
        fun x : ℝ ↦ ContinuousLinearMap.toSpanSingleton ℝ (F x) := by
      ext x
      rw [ContinuousLinearMap.toSpanSingleton_apply,
        ((hasDerivAt_iff_hasFDerivAt.mp
          (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul p x)).fderiv),
        ContinuousLinearMap.toSpanSingleton_apply]
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map,
      hfderiv_eq]
    have hcomp :
        iteratedFDeriv ℝ k (fun x : ℝ ↦ ContinuousLinearMap.toSpanSingleton ℝ (F x)) t =
        (ContinuousLinearMap.smulRightL ℝ ℝ ℝ
          (ContinuousLinearMap.id ℝ ℝ)).compContinuousMultilinearMap
          (iteratedFDeriv ℝ k F t) := by
      have hLfun : (fun x : ℝ ↦ ContinuousLinearMap.toSpanSingleton ℝ (F x)) =
          (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)) ∘ F := by
        ext x; rfl
      rw [hLfun]
      exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ
        (ContinuousLinearMap.id ℝ ℝ)).iteratedFDeriv_comp_left
        ((expNegInvGlue.contDiff_polynomial_eval_inv_mul _).contDiffAt)
        (mod_cast le_top)
    have hL_op : ‖ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      simp [norm_mul, mul_comm]
    rw [hcomp]
    exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
      ((mul_le_mul hL_op (hB t) (norm_nonneg _) zero_le_one).trans (one_mul B).le)

private lemma hasTemperateGrowth_expNegInvGlue_norm_sq (n : ℕ) :
    (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (expNegInvGlue (‖ξ‖ ^ 2) : ℂ)).HasTemperateGrowth := by
  have hreal : Function.HasTemperateGrowth expNegInvGlue := by
    refine ⟨expNegInvGlue.contDiff, fun k ↦ ?_⟩
    obtain ⟨B, _, hB⟩ := norm_iteratedFDeriv_polynomial_eval_inv_mul_expNegInvGlue_bdd k 1
    refine ⟨0, B, fun t ↦ ?_⟩
    simp only [pow_zero, mul_one]
    have h1 : (fun x : ℝ ↦ (1 : ℝ[X]).eval x⁻¹ * expNegInvGlue x) = expNegInvGlue := by
      ext x; simp
    rw [← h1]; exact hB t
  have hsq : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ 2).HasTemperateGrowth := by fun_prop
  exact Complex.hasTemperateGrowth_ofReal.comp (hreal.comp hsq)

/-- Explicit smooth, rapidly decreasing, non-compactly-supported witness
`ξ ↦ exp(-‖ξ‖⁻²) exp(-‖ξ‖²)` (extended by `0` at `ξ = 0`) in `Ψ(ℝⁿ)` (`main.tex:1032`). -/
def lizorkinFlatWitness (n : ℕ) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  SchwartzMap.smulLeftCLM ℂ
    (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (expNegInvGlue (‖ξ‖ ^ 2) : ℂ))
    (SchwartzMap.gaussian (b := 1) zero_lt_one)

/-- Pointwise formula for `lizorkinFlatWitness n`. -/
@[simp, grind =]
theorem lizorkinFlatWitness_apply (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    lizorkinFlatWitness n ξ =
      ((expNegInvGlue (‖ξ‖ ^ 2) * Real.exp (-‖ξ‖ ^ 2) : ℝ) : ℂ) := by
  dsimp only [lizorkinFlatWitness]
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_expNegInvGlue_norm_sq n),
    SchwartzMap.gaussian_apply]
  simp [smul_eq_mul]

private lemma iteratedFDeriv_polynomial_eval_inv_mul_expNegInvGlue_norm_sq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (k : ℕ) :
    ∀ p : ℝ[X],
      iteratedFDeriv ℝ k (fun ξ : E ↦ p.eval (‖ξ‖ ^ 2)⁻¹ * expNegInvGlue (‖ξ‖ ^ 2)) 0 = 0 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => intro p; ext; simp [iteratedFDeriv_zero_apply]
    | succ k =>
      intro p
      let g : E → ℝ := fun ξ ↦ p.eval (‖ξ‖ ^ 2)⁻¹ * expNegInvGlue (‖ξ‖ ^ 2)
      let q : ℝ[X] := X ^ 2 * (p - derivative p)
      let h : E → ℝ := fun ξ ↦ q.eval (‖ξ‖ ^ 2)⁻¹ * expNegInvGlue (‖ξ‖ ^ 2)
      have h_smooth : ContDiff ℝ ∞ h :=
        (expNegInvGlue.contDiff_polynomial_eval_inv_mul q).comp (contDiff_norm_sq ℝ)
      have hfderiv_eq : fderiv ℝ g = fun ξ : E ↦ h ξ • fderiv ℝ (fun y : E ↦ ‖y‖ ^ 2) ξ := by
        ext ξ v
        have hd1 := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul p (‖ξ‖ ^ 2)
        have hd2 : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) (fderiv ℝ (fun y : E ↦ ‖y‖ ^ 2) ξ) ξ :=
          ((contDiff_norm_sq ℝ (n := (∞ : WithTop ℕ∞))).differentiable (by simp) ξ).hasFDerivAt
        have hcomp := hd1.comp_hasFDerivAt ξ hd2
        change (fderiv ℝ ((fun x ↦ p.eval x⁻¹ * expNegInvGlue x) ∘ (fun y : E ↦ ‖y‖ ^ 2)) ξ) v = _
        rw [hcomp.fderiv, smul_apply, smul_eq_mul, mul_comm]
      have hsmul_zero : iteratedFDeriv ℝ k
          (fun ξ : E ↦ h ξ • fderiv ℝ (fun y : E ↦ ‖y‖ ^ 2) ξ) 0 = 0 := by
        have hf2_smooth : ContDiff ℝ ∞ (fun ξ : E ↦ fderiv ℝ (fun y : E ↦ ‖y‖ ^ 2) ξ) :=
          (contDiff_norm_sq ℝ).fderiv_right le_top
        refine norm_le_zero_iff.mp
          ((norm_iteratedFDeriv_smul_le h_smooth hf2_smooth 0 (mod_cast le_top)).trans_eq ?_)
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hh0 : iteratedFDeriv ℝ i h 0 = 0 :=
          ih i (Nat.lt_succ_of_le (Finset.mem_range_succ_iff.mp hi)) q
        rw [hh0, norm_zero, mul_zero, zero_mul]
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, hfderiv_eq, hsmul_zero,
        LinearIsometryEquiv.map_zero]

/-- `lizorkinFlatWitness n` belongs to the Fourier-flat space `Ψ(ℝⁿ)` (`SchwartzMap.psiSubmodule`)
for every `n : ℕ`. -/
theorem lizorkinFlatWitness_mem_psiSubmodule (n : ℕ) :
    lizorkinFlatWitness n ∈ SchwartzMap.psiSubmodule (EuclideanSpace ℝ (Fin n)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let g_real : E → ℝ := fun ξ ↦ expNegInvGlue (‖ξ‖ ^ 2)
  have hg_smooth : ContDiff ℝ ∞ g_real :=
    expNegInvGlue.contDiff.comp (contDiff_norm_sq ℝ)
  have hg_flat : ∀ k : ℕ, iteratedFDeriv ℝ k g_real 0 = 0 := by
    intro k
    have h1 : g_real =
        fun ξ : E ↦ (1 : ℝ[X]).eval (‖ξ‖ ^ 2)⁻¹ * expNegInvGlue (‖ξ‖ ^ 2) := by
      ext ξ; simp [g_real]
    rw [h1]; exact iteratedFDeriv_polynomial_eval_inv_mul_expNegInvGlue_norm_sq_zero k 1
  have hg_cplx_flat :
      ∀ k : ℕ, iteratedFDeriv ℝ k (fun ξ : E ↦ (g_real ξ : ℂ)) 0 = 0 := by
    intro k
    change iteratedFDeriv ℝ k (Complex.ofRealCLM ∘ g_real) 0 = 0
    rw [Complex.ofRealCLM.iteratedFDeriv_comp_left hg_smooth.contDiffAt (mod_cast le_top),
      hg_flat k]
    ext v; simp
  rw [SchwartzMap.mem_psiSubmodule_iff]
  intro k
  have hfn : (lizorkinFlatWitness n : E → ℂ) =
      fun ξ ↦ (g_real ξ : ℂ) * (SchwartzMap.gaussian (b := 1) zero_lt_one) ξ := by
    ext ξ; rw [lizorkinFlatWitness_apply, SchwartzMap.gaussian_apply]; simp [g_real]
  rw [hfn]
  refine norm_le_zero_iff.mp ((norm_iteratedFDeriv_mul_le
    (Complex.ofRealCLM.contDiff.comp hg_smooth)
    ((SchwartzMap.gaussian (b := 1) zero_lt_one).smooth ⊤) 0 (mod_cast le_top)).trans_eq ?_)
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hcomp_eq : (Complex.ofRealCLM ∘ g_real) = fun ξ ↦ (g_real ξ : ℂ) := rfl
  rw [hcomp_eq, hg_cplx_flat i, norm_zero, mul_zero, zero_mul]

/-- `lizorkinFlatWitness n` is nonzero whenever `0 < n`. -/
theorem lizorkinFlatWitness_ne_zero {n : ℕ} (hn : 0 < n) : lizorkinFlatWitness n ≠ 0 := by
  intro h0
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (⟨0, hn⟩ : Fin n) 1
  have heval := congrArg (fun ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) ↦ ψ e₀) h0
  rw [lizorkinFlatWitness_apply, zero_apply, Complex.ofReal_eq_zero, mul_eq_zero] at heval
  have hnorm : ‖e₀‖ ^ 2 = 1 := by
    rw [show e₀ = PiLp.single 2 (⟨0, hn⟩ : Fin n) (1 : ℝ) from rfl,
      PiLp.norm_single, Real.norm_eq_abs, abs_one, one_pow]
  rw [hnorm] at heval
  rcases heval with hglue | hexp
  · exact (expNegInvGlue.pos_of_pos zero_lt_one).ne' hglue
  · exact (Real.exp_pos _).ne' hexp

end ExplicitFlatWitness

/-! ### 4. Invariance of `Ψ(ℝⁿ)` and `𝒵(ℝⁿ)` under `|ξ|^{-2α}` and Composition `(3.22)` -/

section MultiplierAndComposition321

/-- Pointwise multiplication by `laplacianNegPowSymbol n α` (`|ξ|^{-2α}`, returning `0` at `0`
when `α ≠ 0`). -/
def laplacianNegPowMulFun (n : ℕ) (α : ℂ) (ψ : EuclideanSpace ℝ (Fin n) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  laplacianNegPowSymbol n α ξ * ψ ξ

/-- Definitional unfolding of `laplacianNegPowMulFun`. -/
theorem laplacianNegPowMulFun_def (n : ℕ) (α : ℂ) (ψ : EuclideanSpace ℝ (Fin n) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    laplacianNegPowMulFun n α ψ ξ = laplacianNegPowSymbol n α ξ * ψ ξ := rfl

private lemma laplacianNegPowSymbol_const_smul {n : ℕ} (α : ℂ) {r : ℝ} (hr : 0 < r)
    (y : EuclideanSpace ℝ (Fin n)) :
    laplacianNegPowSymbol n α (r • y) = ((r : ℂ) ^ (-2 * α)) * laplacianNegPowSymbol n α y := by
  rw [laplacianNegPowSymbol_apply, laplacianNegPowSymbol_apply, norm_smul,
    Real.norm_of_nonneg hr.le, mul_pow, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (sq_nonneg r) (sq_nonneg ‖y‖)]
  congr 1
  have harg : (r : ℂ).arg = 0 := Complex.arg_ofReal_of_nonneg hr.le
  rw [Complex.ofReal_pow, ← Complex.cpow_nat_mul' (x := (r : ℂ)) (n := 2)
    (by rw [harg]; linarith [Real.pi_pos]) (by rw [harg]; linarith [Real.pi_pos]) (-α)]
  congr 1; push_cast; ring

private lemma exists_bound_iteratedFDeriv_laplacianNegPowSymbol (n : ℕ) (α : ℂ) (i : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 →
      ‖iteratedFDeriv ℝ i (laplacianNegPowSymbol n α) ξ‖ ≤ C * ‖ξ‖ ^ (-2 * α.re - (i : ℝ)) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hU : IsOpen ({0} : Set E)ᶜ := isClosed_singleton.isOpen_compl
  have hcdOn : ContDiffOn ℝ ∞ (laplacianNegPowSymbol n α) ({0} : Set E)ᶜ :=
    fun u hu ↦ (contDiffAt_laplacianNegPowSymbol α hu).contDiffWithinAt
  have hcontOn : ContinuousOn
      (fun u : E ↦ ‖iteratedFDeriv ℝ i (laplacianNegPowSymbol n α) u‖) ({0} : Set E)ᶜ :=
    ((hcdOn.continuousOn_iteratedFDerivWithin (m := i) (mod_cast le_top)
      hU.uniqueDiffOn).norm).congr fun u hu ↦ by
      dsimp only; rw [iteratedFDerivWithin_of_isOpen i hU hu]
  have hsph : Metric.sphere (0 : E) 1 ⊆ ({0} : Set E)ᶜ := fun u hu h0 ↦ by
    rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hu; exact zero_ne_one hu
  obtain ⟨M, hM⟩ :=
    ((isCompact_sphere (0 : E) 1).image_of_continuousOn (hcontOn.mono hsph)).bddAbove
  refine ⟨max 0 M, le_max_left 0 M, fun ξ hξ ↦ ?_⟩
  have hr_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let u : E := ‖ξ‖⁻¹ • ξ
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr_pos.ne']
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (hu_norm.symm ▸ one_ne_zero)
  have hru : ‖ξ‖ • u = ξ := smul_inv_smul₀ hr_pos.ne' ξ
  have hfun_eq : (fun y : E ↦ laplacianNegPowSymbol n α (‖ξ‖ • y)) =
      fun y : E ↦ (((‖ξ‖ : ℂ) ^ (-2 * α))) • laplacianNegPowSymbol n α y := by
    ext y; rw [laplacianNegPowSymbol_const_smul α hr_pos y, smul_eq_mul]
  have hscale_deriv :
      iteratedFDeriv ℝ i (fun y : E ↦ laplacianNegPowSymbol n α (‖ξ‖ • y)) u =
      (‖ξ‖ ^ i) • iteratedFDeriv ℝ i (laplacianNegPowSymbol n α) (‖ξ‖ • u) := by
    let g : E →L[ℝ] E := ‖ξ‖ • ContinuousLinearMap.id ℝ E
    have hpre : g ⁻¹' ({0} : Set E)ᶜ = ({0} : Set E)ᶜ := by ext y; simp [g, hr_pos.ne']
    have hgu : g u ∈ ({0} : Set E)ᶜ := by simpa [g, hru] using hξ
    have hcomp_w := g.iteratedFDerivWithin_comp_right hcdOn hU.uniqueDiffOn
      (IsOpen.uniqueDiffOn (hpre.symm ▸ hU)) hgu (mod_cast le_top : i ≤ (∞ : WithTop ℕ∞))
    rw [hpre, iteratedFDerivWithin_of_isOpen i hU hu_ne,
      iteratedFDerivWithin_of_isOpen i hU hgu] at hcomp_w
    change iteratedFDeriv ℝ i ((laplacianNegPowSymbol n α) ∘ g) u = _
    rw [hcomp_w]
    ext v
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, smul_apply,
      Complex.real_smul]
    have hgv : (fun k ↦ g (v k)) = fun k ↦ ‖ξ‖ • v k := rfl
    rw [hgv, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rfl
  have hifd_eq :
      iteratedFDeriv ℝ i (laplacianNegPowSymbol n α) ξ =
      ((‖ξ‖⁻¹ ^ i : ℝ) * ((‖ξ‖ : ℂ) ^ (-2 * α))) •
        iteratedFDeriv ℝ i (laplacianNegPowSymbol n α) u := by
    have h1 : iteratedFDeriv ℝ i (fun y : E ↦ laplacianNegPowSymbol n α (‖ξ‖ • y)) u =
        ((‖ξ‖ : ℂ) ^ (-2 * α)) • iteratedFDeriv ℝ i (laplacianNegPowSymbol n α) u := by
      rw [hfun_eq]
      exact iteratedFDeriv_const_smul_apply'
        ((contDiffAt_laplacianNegPowSymbol α hu_ne).of_le (mod_cast le_top))
    rw [hscale_deriv, hru] at h1
    have h2 := congrArg (fun L ↦ (‖ξ‖⁻¹ ^ i) • L) h1
    rw [smul_smul, ← mul_pow, inv_mul_cancel₀ hr_pos.ne', one_pow, one_smul] at h2
    rw [h2]; ext v; simp only [smul_apply, Complex.real_smul, smul_eq_mul]; ring
  have hMu : ‖iteratedFDeriv ℝ i (laplacianNegPowSymbol n α) u‖ ≤ max 0 M :=
    (hM ⟨u, by simpa [mem_sphere_zero_iff_norm] using hu_norm, rfl⟩).trans (le_max_right 0 M)
  have hnorm_fac : ‖((‖ξ‖⁻¹ ^ i : ℝ) * ((‖ξ‖ : ℂ) ^ (-2 * α)))‖ =
      ‖ξ‖ ^ (-2 * α.re - (i : ℝ)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Complex.norm_cpow_eq_rpow_re_of_pos hr_pos, inv_pow,
      ← Real.rpow_natCast ‖ξ‖ i, ← Real.rpow_neg hr_pos.le, ← Real.rpow_add hr_pos]
    congr 1; simp [sub_eq_add_neg, add_comm]
  rw [hifd_eq, norm_smul, hnorm_fac, mul_comm]
  exact mul_le_mul_of_nonneg_right hMu (Real.rpow_nonneg hr_pos.le _)

private lemma norm_iteratedFDeriv_le_seminorm_mul_pow_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : 𝓢(E, ℂ)}
    (hf : ∀ m : ℕ, iteratedFDeriv ℝ m f 0 = 0) (j r : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ SchwartzMap.seminorm ℂ 0 (j + r) f * ‖x‖ ^ r := by
  induction r generalizing j x with
  | zero => simpa using SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ f j x
  | succ r ih =>
    have hmvt := (convex_closedBall (0 : E) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
      (C := SchwartzMap.seminorm ℂ 0 (j + (r + 1)) f * ‖x‖ ^ r)
      (fun z _ ↦ (f.smooth ⊤).differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top j) z)
      (fun z hz ↦ by
        rw [fderiv_iteratedFDeriv, Function.comp_apply, LinearIsometryEquiv.norm_map]
        have hzy : ‖z‖ ≤ ‖x‖ := by simpa [dist_zero_right] using mem_closedBall.mp hz
        exact (ih (j + 1) z).trans (by rw [Nat.add_assoc, Nat.add_comm 1 r]; gcongr))
      (mem_closedBall_self (norm_nonneg x)) (mem_closedBall.mpr (by rw [dist_zero_right]))
    rw [hf j, sub_zero, sub_zero, mul_assoc, ← pow_succ] at hmvt; exact hmvt

private lemma differentiableAt_zero_of_isBigO_sq {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → G} (hf0 : f 0 = 0) (C : ℝ)
    (hbig : ∀ x : E, ‖x‖ ≤ 1 → ‖f x‖ ≤ C * ‖x‖ ^ 2) : HasFDerivAt f (0 : E →L[ℝ] G) 0 := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
  have hC0 : 0 < max 0 C + 1 := by positivity
  filter_upwards [ball_mem_nhds (0 : E) (lt_min zero_lt_one (div_pos hc hC0))] with y hy
  have hy_lt := mem_ball_zero_iff.mp hy
  rw [hf0, sub_zero, zero_apply, sub_zero, sub_zero]
  calc ‖f y‖ ≤ C * ‖y‖ ^ 2 := hbig y (hy_lt.le.trans (min_le_left ..))
    _ ≤ (max 0 C + 1) * (‖y‖ * ‖y‖) := by
        rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith [le_max_right 0 C]) (by positivity)
    _ ≤ (max 0 C + 1) * (c / (max 0 C + 1) * ‖y‖) := by
        gcongr; exact hy_lt.le.trans (min_le_right ..)
    _ = c * ‖y‖ := by field_simp [hC0.ne']

/-- Polynomial derivative shift used in uniform Schwartz seminorm bounds for
`laplacianNegPowMulFun`. -/
def degShift (α : ℂ) (m : ℕ) : ℕ :=
  Nat.ceil (max 0 (2 * α.re)) + m + 2

private lemma norm_iteratedFDeriv_laplacianNegPowMulFun_small {n : ℕ} (α : ℂ) {Csym : ℕ → ℝ}
    (hCsym_nonneg : ∀ i, 0 ≤ Csym i)
    (hCsym : ∀ i (ξ : EuclideanSpace ℝ (Fin n)), ξ ≠ 0 →
      ‖iteratedFDeriv ℝ i (laplacianNegPowSymbol n α) ξ‖ ≤ Csym i * ‖ξ‖ ^ (-2 * α.re - (i : ℝ)))
    (m : ℕ) {ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    (hψ : ψ ∈ SchwartzMap.psiSubmodule (EuclideanSpace ℝ (Fin n)))
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) (hξ1 : ‖ξ‖ ≤ 1) :
    ‖iteratedFDeriv ℝ m (laplacianNegPowMulFun n α ψ) ξ‖ ≤
      (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * Csym i) *
        SchwartzMap.seminorm ℂ 0 (m + degShift α m) ψ * ‖ξ‖ ^ 2 := by
  let E := EuclideanSpace ℝ (Fin n)
  have hU : IsOpen ({0} : Set E)ᶜ := isClosed_singleton.isOpen_compl
  have hcdOn : ContDiffOn ℝ ∞ (laplacianNegPowSymbol n α) ({0} : Set E)ᶜ :=
    fun u hu ↦ (contDiffAt_laplacianNegPowSymbol α hu).contDiffWithinAt
  have hle := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (n := m)
    hcdOn (ψ.smooth ⊤).contDiffOn hU.uniqueDiffOn hξ (mod_cast le_top)
  change ‖iteratedFDerivWithin ℝ m (laplacianNegPowMulFun n α ψ) ({0} : Set E)ᶜ ξ‖ ≤ _ at hle
  rw [iteratedFDerivWithin_of_isOpen m hU hξ] at hle
  refine hle.trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi_le : i ≤ m := Finset.mem_range_succ_iff.mp hi
  have hr_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  rw [iteratedFDerivWithin_of_isOpen i hU hξ, iteratedFDerivWithin_of_isOpen (m - i) hU hξ]
  let r_i : ℕ := i + degShift α m
  have hψ_i := (norm_iteratedFDeriv_le_seminorm_mul_pow_zero
    (SchwartzMap.mem_psiSubmodule_iff.mp hψ) (m - i) r_i ξ).trans_eq
    (by rw [show m - i + r_i = m + degShift α m by dsimp [r_i]; omega])
  have hexp_ge : 2 ≤ -2 * α.re - (i : ℝ) + (r_i : ℝ) := by
    have hc : 2 * α.re ≤ (Nat.ceil (max 0 (2 * α.re)) : ℝ) :=
      (le_max_right 0 (2 * α.re)).trans (Nat.le_ceil _)
    dsimp only [r_i, degShift]; push_cast; linarith
  have hpow_alg : ‖ξ‖ ^ (-2 * α.re - (i : ℝ)) * ‖ξ‖ ^ r_i ≤ ‖ξ‖ ^ 2 := by
    rw [← Real.rpow_natCast ‖ξ‖ r_i, ← Real.rpow_add hr_pos, ← Real.rpow_natCast ‖ξ‖ 2]
    exact Real.rpow_le_rpow_of_exponent_ge hr_pos hξ1 (by exact_mod_cast hexp_ge)
  have h1 : (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (laplacianNegPowSymbol n α) ξ‖ *
      ‖iteratedFDeriv ℝ (m - i) ψ ξ‖ ≤
      (m.choose i : ℝ) * (Csym i * ‖ξ‖ ^ (-2 * α.re - (i : ℝ))) *
        (SchwartzMap.seminorm ℂ 0 (m + degShift α m) ψ * ‖ξ‖ ^ r_i) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (hCsym i ξ hξ) (Nat.cast_nonneg _)) hψ_i
      (norm_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (hCsym_nonneg i) (Real.rpow_nonneg hr_pos.le _)))
  exact (h1.trans_eq (by ring)).trans ((mul_le_mul_of_nonneg_left hpow_alg
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCsym_nonneg i)) (apply_nonneg _ _))).trans_eq
    (by ring))

private lemma laplacianNegPowMulFun_smooth_and_flat {n : ℕ} (α : ℂ) {Csym : ℕ → ℝ}
    (hCsym_nonneg : ∀ i, 0 ≤ Csym i)
    (hCsym : ∀ i (ξ : EuclideanSpace ℝ (Fin n)), ξ ≠ 0 →
      ‖iteratedFDeriv ℝ i (laplacianNegPowSymbol n α) ξ‖ ≤ Csym i * ‖ξ‖ ^ (-2 * α.re - (i : ℝ)))
    {ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    (hψ : ψ ∈ SchwartzMap.psiSubmodule (EuclideanSpace ℝ (Fin n))) (m : ℕ) :
    Differentiable ℝ (iteratedFDeriv ℝ m (laplacianNegPowMulFun n α ψ)) ∧
      iteratedFDeriv ℝ m (laplacianNegPowMulFun n α ψ) 0 = 0 := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  have hdiff_ne (j : ℕ) {ξ : E} (hξ : ξ ≠ 0) :
      DifferentiableAt ℝ (iteratedFDeriv ℝ j (laplacianNegPowMulFun n α ψ)) ξ :=
    ((contDiffAt_laplacianNegPowSymbol α hξ).mul
      (ψ.smooth ⊤).contDiffAt).differentiableAt_iteratedFDeriv (mod_cast ENat.natCast_lt_top j)
  have hhas_zero (j : ℕ) (hj0 : iteratedFDeriv ℝ j (laplacianNegPowMulFun n α ψ) 0 = 0) :
      HasFDerivAt (iteratedFDeriv ℝ j (laplacianNegPowMulFun n α ψ)) 0 0 :=
    differentiableAt_zero_of_isBigO_sq hj0
      ((∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Csym i) *
        SchwartzMap.seminorm ℂ 0 (j + degShift α j) ψ) fun y hy1 ↦
      if hy0 : y = 0 then by subst hy0; simp [hj0]
      else norm_iteratedFDeriv_laplacianNegPowMulFun_small α hCsym_nonneg hCsym j hψ hy0 hy1
  induction m with
  | zero =>
    have h0 : iteratedFDeriv ℝ 0 (laplacianNegPowMulFun n α ψ) 0 = 0 := by
      ext v
      simp [iteratedFDeriv_zero_apply, laplacianNegPowMulFun,
        SchwartzMap.apply_zero_of_mem_psiSubmodule hψ]
    exact ⟨fun ξ ↦ if hξ : ξ = 0 then hξ ▸ (hhas_zero 0 h0).differentiableAt else hdiff_ne 0 hξ, h0⟩
  | succ m ih =>
    have h0 : iteratedFDeriv ℝ (m + 1) (laplacianNegPowMulFun n α ψ) 0 = 0 := by
      ext v; rw [iteratedFDeriv_succ_apply_left, (hhas_zero m ih.2).fderiv]; simp
    exact ⟨fun ξ ↦ if hξ : ξ = 0 then hξ ▸ (hhas_zero (m + 1) h0).differentiableAt
      else hdiff_ne (m + 1) hξ, h0⟩

/-- Uniform Schwartz seminorm bound for `laplacianNegPowMulFun n α ψ` on `Ψ(ℝⁿ)`. -/
theorem laplacianNegPowMulFun_uniform_bound (n : ℕ) (α : ℂ) (k m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ψ ∈ SchwartzMap.psiSubmodule (EuclideanSpace ℝ (Fin n)) →
        ∀ ξ : EuclideanSpace ℝ (Fin n),
          ‖ξ‖ ^ k * ‖iteratedFDeriv ℝ m (laplacianNegPowMulFun n α ψ) ξ‖ ≤
            C * (Finset.Iic (k + Nat.ceil (max 0 (-2 * α.re)), m + degShift α m)).sup
              (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin n)) ℂ) ψ := by
  let E := EuclideanSpace ℝ (Fin n)
  choose Csym hCsym_nonneg hCsym using exists_bound_iteratedFDeriv_laplacianNegPowSymbol n α
  let k_ext : ℕ := Nat.ceil (max 0 (-2 * α.re))
  let C_small : ℝ := ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * Csym i
  let C_large : ℝ := ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * Csym i * 2 ^ (k + k_ext)
  have hCs : 0 ≤ C_small := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (Nat.cast_nonneg _) (hCsym_nonneg i)
  have hCl : 0 ≤ C_large := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCsym_nonneg i)) (by positivity)
  refine ⟨C_small + C_large, add_nonneg hCs hCl, fun ψ hψ ξ ↦ ?_⟩
  let S := (Finset.Iic (k + k_ext, m + degShift α m)).sup
    (schwartzSeminormFamily ℂ E ℂ) ψ
  have hS : 0 ≤ S := apply_nonneg _ _
  by_cases hξ1 : ‖ξ‖ ≤ 1
  · by_cases hξ0 : ξ = 0
    · subst hξ0
      rw [(laplacianNegPowMulFun_smooth_and_flat α hCsym_nonneg hCsym hψ m).2]
      simp only [norm_zero, mul_zero]; exact mul_nonneg (add_nonneg hCs hCl) hS
    · have hloc := norm_iteratedFDeriv_laplacianNegPowMulFun_small α hCsym_nonneg hCsym m hψ hξ0 hξ1
      have hsem : SchwartzMap.seminorm ℂ 0 (m + degShift α m) ψ ≤ S :=
        Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ E ℂ)
          (Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨Nat.zero_le _, le_rfl⟩))) ψ
      exact ((mul_le_mul (pow_le_one₀ (norm_nonneg _) hξ1)
        (hloc.trans (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hξ1)
          (mul_nonneg hCs (apply_nonneg _ _)))) (norm_nonneg _) zero_le_one).trans_eq
        (by ring)).trans ((mul_le_mul_of_nonneg_left hsem hCs).trans
        (mul_le_mul_of_nonneg_right (by linarith) hS))
  · have hξgt : 1 < ‖ξ‖ := lt_of_not_ge hξ1
    have hξ0 : ξ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hU : IsOpen ({0} : Set E)ᶜ := isClosed_singleton.isOpen_compl
    have hcdOn : ContDiffOn ℝ ∞ (laplacianNegPowSymbol n α) ({0} : Set E)ᶜ :=
      fun u hu ↦ (contDiffAt_laplacianNegPowSymbol α hu).contDiffWithinAt
    have hle := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (n := m)
      hcdOn (ψ.smooth ⊤).contDiffOn hU.uniqueDiffOn hξ0 (mod_cast le_top)
    change ‖iteratedFDerivWithin ℝ m (laplacianNegPowMulFun n α ψ) ({0} : Set E)ᶜ ξ‖ ≤ _ at hle
    rw [iteratedFDerivWithin_of_isOpen m hU hξ0] at hle
    calc ‖ξ‖ ^ k * ‖iteratedFDeriv ℝ m (laplacianNegPowMulFun n α ψ) ξ‖
        ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (laplacianNegPowSymbol n α) ξ‖ *
              (‖ξ‖ ^ k * ‖iteratedFDeriv ℝ (m - i) ψ ξ‖) := by
          refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [iteratedFDerivWithin_of_isOpen i hU hξ0,
            iteratedFDerivWithin_of_isOpen (m - i) hU hξ0]; ring
      _ ≤ ∑ i ∈ Finset.range (m + 1),
            (m.choose i : ℝ) * Csym i * (2 ^ (k + k_ext) * S) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hexp_le : -2 * α.re - (i : ℝ) ≤ (k_ext : ℝ) := by
            have hc : -2 * α.re ≤ (k_ext : ℝ) :=
              (le_max_right 0 (-2 * α.re)).trans (Nat.le_ceil _)
            linarith [Nat.cast_nonneg (α := ℝ) i]
          have hpow_le : ‖ξ‖ ^ (-2 * α.re - (i : ℝ)) ≤ (1 + ‖ξ‖) ^ k_ext := by
            calc ‖ξ‖ ^ (-2 * α.re - (i : ℝ))
                ≤ ‖ξ‖ ^ (k_ext : ℝ) := Real.rpow_le_rpow_of_exponent_le hξgt.le hexp_le
              _ = ‖ξ‖ ^ k_ext := Real.rpow_natCast ‖ξ‖ k_ext
              _ ≤ (1 + ‖ξ‖) ^ k_ext := by gcongr; linarith
          have hi := (hCsym i ξ hξ0).trans (mul_le_mul_of_nonneg_left hpow_le (hCsym_nonneg i))
          have h1x : (1 + ‖ξ‖) ^ k_ext * ‖ξ‖ ^ k ≤ (1 + ‖ξ‖) ^ (k + k_ext) := by
            rw [add_comm k k_ext, pow_add]; gcongr; linarith
          have hsup := (mul_le_mul_of_nonneg_right h1x (norm_nonneg _)).trans
            (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ)
              (m := (k + k_ext, m + degShift α m))
              le_rfl (by dsimp [degShift]; omega : m - i ≤ m + degShift α m) ψ ξ)
          exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _))
            (by positivity)).trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hsup
            (mul_nonneg (Nat.cast_nonneg _) (hCsym_nonneg i)))
      _ = C_large * S := by
          simp only [C_large, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (C_small + C_large) * S := mul_le_mul_of_nonneg_right (by linarith) hS

/-- For every `ψ ∈ Ψ(ℝⁿ)` and every `α : ℂ`, `laplacianNegPowMulFun n α ψ` defines a Schwartz
function in `Ψ(ℝⁿ)`. -/
theorem laplacianNegPowMulFun_mem_psiSubmodule {n : ℕ} (α : ℂ)
    {ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    (hψ : ψ ∈ SchwartzMap.psiSubmodule (EuclideanSpace ℝ (Fin n))) :
    ∃ φ ∈ SchwartzMap.psiSubmodule (EuclideanSpace ℝ (Fin n)),
      (φ : EuclideanSpace ℝ (Fin n) → ℂ) = laplacianNegPowMulFun n α ψ := by
  let E := EuclideanSpace ℝ (Fin n)
  choose Csym hCsym_nonneg hCsym using exists_bound_iteratedFDeriv_laplacianNegPowSymbol n α
  refine ⟨⟨laplacianNegPowMulFun n α ψ, contDiff_of_differentiable_iteratedFDeriv fun m _ ↦
      (laplacianNegPowMulFun_smooth_and_flat α hCsym_nonneg hCsym hψ m).1, fun k m ↦ by
      obtain ⟨C, _, hC⟩ := laplacianNegPowMulFun_uniform_bound n α k m
      exact ⟨C * (Finset.Iic (k + Nat.ceil (max 0 (-2 * α.re)), m + degShift α m)).sup
        (schwartzSeminormFamily ℂ E ℂ) ψ, hC ψ hψ⟩⟩,
    SchwartzMap.mem_psiSubmodule_iff.mpr fun m ↦
      (laplacianNegPowMulFun_smooth_and_flat α hCsym_nonneg hCsym hψ m).2,
    rfl⟩

/-- Multiplication by `|ξ|^{-2α}` as a continuous `ℂ`-linear operator `Ψ(ℝⁿ) →L[ℂ] Ψ(ℝⁿ)`. -/
def laplacianNegPowMulCLM (n : ℕ) (α : ℂ) :
    SchwartzMap.psiSubmodule (EuclideanSpace ℝ (Fin n)) →L[ℂ]
      SchwartzMap.psiSubmodule (EuclideanSpace ℝ (Fin n)) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hspec (ψ : SchwartzMap.psiSubmodule E) :
      ((laplacianNegPowMulFun_mem_psiSubmodule α ψ.2).choose : E → ℂ) =
        laplacianNegPowMulFun n α ψ.1 :=
    (laplacianNegPowMulFun_mem_psiSubmodule α ψ.2).choose_spec.2
  let L : SchwartzMap.psiSubmodule E →ₗ[ℂ] 𝓢(E, ℂ) :=
    { toFun ψ := (laplacianNegPowMulFun_mem_psiSubmodule α ψ.2).choose
      map_add' ψ₁ ψ₂ := by
        ext ξ
        change ((laplacianNegPowMulFun_mem_psiSubmodule α (ψ₁ + ψ₂).2).choose : E → ℂ) ξ =
          ((laplacianNegPowMulFun_mem_psiSubmodule α ψ₁.2).choose : E → ℂ) ξ +
            ((laplacianNegPowMulFun_mem_psiSubmodule α ψ₂.2).choose : E → ℂ) ξ
        rw [hspec (ψ₁ + ψ₂), hspec ψ₁, hspec ψ₂]; simp [laplacianNegPowMulFun, mul_add]
      map_smul' c ψ := by
        ext ξ
        change ((laplacianNegPowMulFun_mem_psiSubmodule α (c • ψ).2).choose : E → ℂ) ξ =
          (c • (laplacianNegPowMulFun_mem_psiSubmodule α ψ.2).choose : 𝓢(E, ℂ)) ξ
        rw [hspec (c • ψ), smul_apply, hspec ψ]
        simp [laplacianNegPowMulFun, smul_eq_mul, mul_left_comm] }
  have hcont : Continuous L := by
    refine WithSeminorms.continuous_of_isBounded
      (Topology.IsInducing.withSeminorms (schwartz_withSeminorms ℂ E ℂ)
        (f := (SchwartzMap.psiSubmodule E).subtype) Topology.IsInducing.subtypeVal)
      (schwartz_withSeminorms ℂ E ℂ) L fun ⟨k, m⟩ ↦ ?_
    obtain ⟨C, hC0, hC⟩ := laplacianNegPowMulFun_uniform_bound n α k m
    refine ⟨Finset.Iic (k + Nat.ceil (max 0 (-2 * α.re)), m + degShift α m), ⟨C, hC0⟩, fun ψ ↦ ?_⟩
    change (L ψ).seminorm ℂ k m ≤ C *
      ((Finset.Iic (k + Nat.ceil (max 0 (-2 * α.re)), m + degShift α m)).sup
        ((schwartzSeminormFamily ℂ E ℂ).comp (SchwartzMap.psiSubmodule E).subtype)) ψ
    refine SchwartzMap.seminorm_le_bound ℂ k m (L ψ) (mul_nonneg hC0 (apply_nonneg _ _)) fun ξ ↦ ?_
    have hL_fun : (L ψ : E → ℂ) = laplacianNegPowMulFun n α ψ.1 := hspec ψ
    rw [hL_fun]
    refine (hC ψ.1 ψ.2 ξ).trans_eq ?_
    congr 1
    simp only [Seminorm.finset_sup_apply]
    rfl
  exact ContinuousLinearMap.mk
    { toFun := fun ψ ↦ ⟨L ψ, (laplacianNegPowMulFun_mem_psiSubmodule α ψ.2).choose_spec.1⟩
      map_add' := fun ψ₁ ψ₂ ↦ Subtype.ext (L.map_add ψ₁ ψ₂)
      map_smul' := fun c ψ ↦ Subtype.ext (L.map_smul c ψ) }
    (hcont.subtype_mk _)

/-- **Riesz potential invariance of the Lizorkin space**: for `0 < n`, `0 < α.re < n / 2`, and
`f ∈ 𝒵(ℝⁿ)`, the Riesz potential `rieszPotentialIntegral n α f` is represented pointwise by a
Schwartz function `g ∈ 𝒵(ℝⁿ)` whose Bochner–Fourier transform is `|ξ|^{-2α} f^∧(ξ)`. -/
theorem rieszPotentialIntegral_schwartz_rep_of_mem_lizorkinSubmodule {n : ℕ} (hn : 0 < n) {α : ℂ}
    (hα0 : 0 < α.re) (hαn : α.re < (n : ℝ) / 2)
    {f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    (hf : f ∈ SchwartzMap.lizorkinSubmodule (EuclideanSpace ℝ (Fin n))) :
    ∃ g ∈ SchwartzMap.lizorkinSubmodule (EuclideanSpace ℝ (Fin n)),
      (∀ x : EuclideanSpace ℝ (Fin n), g x = rieszPotentialIntegral n α f x) ∧
      (∀ ξ : EuclideanSpace ℝ (Fin n),
        bochnerFourierSchwartzCLM n g ξ =
          laplacianNegPowSymbol n α ξ * bochnerFourierSchwartzCLM n f ξ) := by
  have hf_hat : bochnerFourierSchwartzCLM n f ∈
      SchwartzMap.psiSubmodule (EuclideanSpace ℝ (Fin n)) :=
    mem_lizorkinSubmodule_iff_bochnerFourier_mem_psiSubmodule.mp hf
  let φ : SchwartzMap.psiSubmodule (EuclideanSpace ℝ (Fin n)) :=
    laplacianNegPowMulCLM n α ⟨bochnerFourierSchwartzCLM n f, hf_hat⟩
  have hφ_apply : ∀ ξ, (φ.1 : EuclideanSpace ℝ (Fin n) → ℂ) ξ =
      laplacianNegPowSymbol n α ξ * bochnerFourierSchwartzCLM n f ξ := fun ξ ↦
    congrArg (· ξ) (laplacianNegPowMulFun_mem_psiSubmodule α hf_hat).choose_spec.2
  let g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := bochnerFourierInvSchwartzCLM n φ.1
  have hg_mem : g ∈ SchwartzMap.lizorkinSubmodule (EuclideanSpace ℝ (Fin n)) :=
    mem_psiSubmodule_iff_bochnerFourierInv_mem_lizorkinSubmodule.mp φ.2
  refine ⟨g, hg_mem, fun x ↦ ?_, fun ξ ↦ ?_⟩
  · dsimp only [g]
    rw [bochnerFourierInvSchwartzCLM_apply]
    have hfun : (φ.1 : EuclideanSpace ℝ (Fin n) → ℂ) =
        fun ξ ↦ laplacianNegPowSymbol n α ξ * MeasureTheory.bochnerFourier (f : _ → ℂ) ξ := by
      ext ξ; rw [hφ_apply ξ, bochnerFourierSchwartzCLM_apply]
    rw [hfun]; exact bochnerFourierInv_laplacianNegPowSymbol_mul_schwartz hn hα0 hαn f x
  · dsimp only [g]; rw [bochnerFourierSchwartzCLM_bochnerFourierInvSchwartzCLM, hφ_apply]

/-- **Riesz potential semigroup composition `(3.22)` (`main.tex:1050–1054`)**:
for `0 < n`, `0 < α.re`, `0 < β.re`, `(α + β).re < n / 2`, and `f ∈ 𝒵(ℝⁿ)`,
`I_α (I_β f) = I_{α + β} f` pointwise on `ℝⁿ`. -/
theorem rieszPotentialIntegral_comp_of_mem_lizorkinSubmodule {n : ℕ} (hn : 0 < n) {α β : ℂ}
    (hα0 : 0 < α.re) (hβ0 : 0 < β.re) (hαβn : (α + β).re < (n : ℝ) / 2)
    {f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    (hf : f ∈ SchwartzMap.lizorkinSubmodule (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    rieszPotentialIntegral n α (rieszPotentialIntegral n β f) x =
      rieszPotentialIntegral n (α + β) f x := by
  have hαβ0 : 0 < (α + β).re := by simp; linarith
  have hαn : α.re < (n : ℝ) / 2 := by simp at hαβn; linarith
  have hβn : β.re < (n : ℝ) / 2 := by simp at hαβn; linarith
  obtain ⟨g, _, hg_pt, hg_hat⟩ :=
    rieszPotentialIntegral_schwartz_rep_of_mem_lizorkinSubmodule hn hβ0 hβn hf
  have h_eq1 : rieszPotentialIntegral n α (rieszPotentialIntegral n β f) x =
      rieszPotentialIntegral n α g x := by
    simp only [rieszPotentialIntegral_apply]
    refine integral_congr_ae (.of_forall fun y ↦ ?_); dsimp only; rw [hg_pt y]; rfl
  rw [h_eq1, ← bochnerFourierInv_laplacianNegPowSymbol_mul_schwartz hn hα0 hαn g x,
    ← bochnerFourierInv_laplacianNegPowSymbol_mul_schwartz hn hαβ0 hαβn f x]
  congr 1; ext ξ
  have hg_hat' := hg_hat ξ
  simp only [bochnerFourierSchwartzCLM_apply] at hg_hat'
  rw [hg_hat']
  by_cases hξ : ξ = 0
  · subst hξ
    have hα_ne : -α ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
    have hβ_ne : -β ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
    have hαβ_ne : -(α + β) ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
    simp only [laplacianNegPowSymbol_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Complex.ofReal_zero, Complex.zero_cpow hα_ne,
      Complex.zero_cpow hβ_ne, Complex.zero_cpow hαβ_ne, zero_mul, mul_zero]
  · have hξ0 : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hsq_ne : ((‖ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_pos hξ0 2).ne'
    simp only [laplacianNegPowSymbol_apply]
    rw [← mul_assoc, ← Complex.cpow_add _ _ hsq_ne]; congr 2; ring

/-- Special case of `(3.22)` for `f = (φ)^∨` with `φ ∈ C₀^∞(ℝⁿ \ {0})`. -/
theorem rieszPotentialIntegral_comp_bochnerFourierInv_testFunction {n : ℕ} (hn : 0 < n) {α β : ℂ}
    (hα0 : 0 < α.re) (hβ0 : 0 < β.re) (hαβn : (α + β).re < (n : ℝ) / 2)
    (φ : 𝓓((⟨({0} : Set (EuclideanSpace ℝ (Fin n)))ᶜ, isClosed_singleton.isOpen_compl⟩ :
      Opens (EuclideanSpace ℝ (Fin n))), ℂ))
    (x : EuclideanSpace ℝ (Fin n)) :
    let φ_s : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := φ.hasCompactSupport.toSchwartzMap φ.contDiff
    let f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := bochnerFourierInvSchwartzCLM n φ_s
    rieszPotentialIntegral n α (rieszPotentialIntegral n β f) x =
      rieszPotentialIntegral n (α + β) f x := by
  intro φ_s f
  have hφ_flat : φ_s ∈ SchwartzMap.psiSubmodule (EuclideanSpace ℝ (Fin n)) := by
    refine SchwartzMap.mem_flatSubmodule_of_disjoint_tsupport ?_
    rw [Set.disjoint_singleton_right]
    intro h0
    have hsupp : tsupport (φ_s : EuclideanSpace ℝ (Fin n) → ℂ) ⊆
        tsupport (φ : EuclideanSpace ℝ (Fin n) → ℂ) := by
      have hfun : (φ_s : EuclideanSpace ℝ (Fin n) → ℂ) = φ :=
        funext (HasCompactSupport.toSchwartzMap_toFun _ _)
      rw [hfun]
    exact φ.tsupport_subset (hsupp h0) rfl
  have hf_mem : f ∈ SchwartzMap.lizorkinSubmodule (EuclideanSpace ℝ (Fin n)) :=
    mem_psiSubmodule_iff_bochnerFourierInv_mem_lizorkinSubmodule.mp hφ_flat
  exact rieszPotentialIntegral_comp_of_mem_lizorkinSubmodule hn hα0 hβ0 hαβn hf_mem x

end MultiplierAndComposition321

end Papers.arxiv_2311_05095
end
