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

public import Papers.arxiv_2303_05908.DensityMatrix
public import Papers.arxiv_2303_05908.SplittingOperator

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Mollified Bounded Eq. (20) Binary Vortex-Splitting Operators and Weak Convergence

Construction of genuine bounded $1 \to 2$ energy-shell mollifications
`mollifiedShellSplitting : SingleVortexHilbert →L[ℂ] VortexSector 2` of the formal Eq. (20)
Dirac-delta splitting kernel $\delta(\frac{\hbar\beta_2}{t_0}[n + m - k] -
\frac{\boldsymbol{p}_1 \cdot \boldsymbol{p}_2}{\mu_0})$ from Section 4 of S. V. Talalov,
*The turbulence development at its initial stage: a scenario based on the idea of vortices decay*
(`arXiv:2303.05908v3`, https://arxiv.org/abs/2303.05908), together with exact weak convergence of
their Fock matrix elements to the symmetrized Eq. (20) Dirac-delta pairing
`omegaOneModeShellPairing` as the energy-shell width $\varepsilon \to 0^+$ and direct
instantiation of `canonicalTurbulentDensityMatrix` (Eq. (26)), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_05908.momentumPairTensorToL2`: canonical linear isometry embedding
  $\overline{L^2(\mathbb{R}^3) \otimes L^2(\mathbb{R}^3)}$ into $L^2(\mathbb{R}^3 \times
  \mathbb{R}^3)$.
* `Papers.arxiv_2303_05908.mollifiedShellSet`, `Papers.arxiv_2303_05908.mollifiedModeShellOp`,
  `Papers.arxiv_2303_05908.mollifiedShellSplitting`: bounded energy-shell-mollified binary
  splitting operators on momentum space and $\boldsymbol{H}_1 \to_L \boldsymbol{H}_2$.
* `Papers.arxiv_2303_05908.inner_createSector_mollifiedShellSplitting`,
  `Papers.arxiv_2303_05908.tendsto_inner_mollifiedShellSplitting`: exact finite-$\varepsilon$ Fock
  matrix element formula and weak convergence as $\varepsilon \to 0^+$ to the exact symmetrized
  Eq. (20) Dirac-delta pairing `omegaOneModeShellPairing`.
* `Papers.arxiv_2303_05908.mollifiedShellSplitting_ne_zero`,
  `Papers.arxiv_2303_05908.mollifiedTurbulentDensityMatrix_witness`: non-triviality for all
  $\varepsilon, R > 0$ and direct instantiation of `canonicalTurbulentDensityMatrix` (Eq. (26)).

## Source correspondence

Corresponds to `Talalov_2023_revised2.tex` (`arXiv:2303.05908v3`), Section 4 Eq. (20)
(lines 408–415, $\Omega_1$) and Section 5 Eq. (26) (lines 500–505, $\hat{\rho}(t)$).

## Formalization Notes

Because the unregularized Dirac-delta kernel in Eq. (20) cannot map $C_c(\mathbb{R}^3)$ into
$L^2(\mathbb{R}^6)$ (`not_exists_L2_output_omegaOneModeShellPairing` in `SplittingOperator.lean`),
this module introduces the bounded momentum-cutoff energy-shell mollification
$(2\varepsilon)^{-1} \mathbf{1}_{\|\boldsymbol{p}_1 + \boldsymbol{p}_2\| \le R}
\mathbf{1}_{|\omega_1(\boldsymbol{p}_1, \boldsymbol{p}_2)| < \varepsilon}$ lifted directly to
`SingleVortexHilbert →L[ℂ] VortexSector 2` (`mollifiedShellSplitting`), proves exact weak
convergence of its Fock-space matrix elements to `omegaOneModeShellPairing` as
$\varepsilon \to 0^+$ (`tendsto_inner_mollifiedShellSplitting`), and instantiates
`canonicalTurbulentDensityMatrix` with it (`mollifiedTurbulentDensityMatrix_witness`).
-/

public section
noncomputable section

namespace Papers.arxiv_2303_05908

open Complex Filter MeasureTheory PaperLib PaperLib.SymmetricFock Set Submodule SymmetricFock
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal TensorProduct Topology

private abbrev MomSpace : Type := EuclideanSpace ℝ (Fin 3)

/-! ### 1. Tensor-Product Embedding into $L^2(\mathbb{R}^3 \times \mathbb{R}^3)$ and Mode Pair -/

section TensorPairL2

private def prodMomFun (φ₁ φ₂ : MomentumHilbert) : MomSpace × MomSpace → ℂ :=
  fun p ↦ (φ₁ : MomSpace → ℂ) p.1 * (φ₂ : MomSpace → ℂ) p.2

private lemma aestronglyMeasurable_prodMomFun (φ₁ φ₂ : MomentumHilbert) :
    AEStronglyMeasurable (prodMomFun φ₁ φ₂) (volume : Measure (MomSpace × MomSpace)) := by
  rw [Measure.volume_eq_prod]
  exact ((Lp.aestronglyMeasurable φ₁).comp_quasiMeasurePreserving
    Measure.quasiMeasurePreserving_fst).mul
    ((Lp.aestronglyMeasurable φ₂).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)

private lemma memLp_prodMomFun (φ₁ φ₂ : MomentumHilbert) :
    MemLp (prodMomFun φ₁ φ₂) 2 (volume : Measure (MomSpace × MomSpace)) := by
  rw [memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_prodMomFun φ₁ φ₂),
    Measure.volume_eq_prod]
  have h1 : Integrable (fun x : MomSpace ↦ ‖(φ₁ : MomSpace → ℂ) x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable φ₁)).mp (Lp.memLp φ₁)
  have h2 : Integrable (fun y : MomSpace ↦ ‖(φ₂ : MomSpace → ℂ) y‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable φ₂)).mp (Lp.memLp φ₂)
  simpa only [prodMomFun, norm_mul, mul_pow] using h1.mul_prod h2

private def prodMomLp (φ₁ φ₂ : MomentumHilbert) :
    Lp ℂ 2 (volume : Measure (MomSpace × MomSpace)) :=
  (memLp_prodMomFun φ₁ φ₂).toLp (prodMomFun φ₁ φ₂)

private lemma coeFn_prodMomLp (φ₁ φ₂ : MomentumHilbert) :
    (prodMomLp φ₁ φ₂ : MomSpace × MomSpace → ℂ) =ᵐ[volume]
      fun p ↦ (φ₁ : MomSpace → ℂ) p.1 * (φ₂ : MomSpace → ℂ) p.2 :=
  (memLp_prodMomFun φ₁ φ₂).coeFn_toLp

private lemma prodMomLp_add_left (φ₁ φ₁' φ₂ : MomentumHilbert) :
    prodMomLp (φ₁ + φ₁') φ₂ = prodMomLp φ₁ φ₂ + prodMomLp φ₁' φ₂ := by
  refine Lp.ext ?_
  have h1 : (fun p : MomSpace × MomSpace ↦ ((φ₁ + φ₁' : MomentumHilbert) : MomSpace → ℂ) p.1)
      =ᵐ[volume] fun p ↦ (φ₁ : MomSpace → ℂ) p.1 + (φ₁' : MomSpace → ℂ) p.1 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_add φ₁ φ₁')
  filter_upwards [coeFn_prodMomLp (φ₁ + φ₁') φ₂,
    Lp.coeFn_add (prodMomLp φ₁ φ₂) (prodMomLp φ₁' φ₂),
    coeFn_prodMomLp φ₁ φ₂, coeFn_prodMomLp φ₁' φ₂, h1] with p hp hadd hp1 hp2 hsum
  rw [hp, hadd, Pi.add_apply, hp1, hp2, hsum, add_mul]

private lemma prodMomLp_add_right (φ₁ φ₂ φ₂' : MomentumHilbert) :
    prodMomLp φ₁ (φ₂ + φ₂') = prodMomLp φ₁ φ₂ + prodMomLp φ₁ φ₂' := by
  refine Lp.ext ?_
  have h2 : (fun p : MomSpace × MomSpace ↦ ((φ₂ + φ₂' : MomentumHilbert) : MomSpace → ℂ) p.2)
      =ᵐ[volume] fun p ↦ (φ₂ : MomSpace → ℂ) p.2 + (φ₂' : MomSpace → ℂ) p.2 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_add φ₂ φ₂')
  filter_upwards [coeFn_prodMomLp φ₁ (φ₂ + φ₂'),
    Lp.coeFn_add (prodMomLp φ₁ φ₂) (prodMomLp φ₁ φ₂'),
    coeFn_prodMomLp φ₁ φ₂, coeFn_prodMomLp φ₁ φ₂', h2] with p hp hadd hp1 hp2 hsum
  rw [hp, hadd, Pi.add_apply, hp1, hp2, hsum, mul_add]

private lemma prodMomLp_smul_left (c : ℂ) (φ₁ φ₂ : MomentumHilbert) :
    prodMomLp (c • φ₁) φ₂ = c • prodMomLp φ₁ φ₂ := by
  refine Lp.ext ?_
  have h1 : (fun p : MomSpace × MomSpace ↦ ((c • φ₁ : MomentumHilbert) : MomSpace → ℂ) p.1)
      =ᵐ[volume] fun p ↦ c * (φ₁ : MomSpace → ℂ) p.1 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_smul c φ₁)
  filter_upwards [coeFn_prodMomLp (c • φ₁) φ₂, Lp.coeFn_smul c (prodMomLp φ₁ φ₂),
    coeFn_prodMomLp φ₁ φ₂, h1] with p hp hsmul hp1 hc
  rw [hp, hsmul, Pi.smul_apply, smul_eq_mul, hp1, hc, mul_assoc]

private lemma prodMomLp_smul_right (c : ℂ) (φ₁ φ₂ : MomentumHilbert) :
    prodMomLp φ₁ (c • φ₂) = c • prodMomLp φ₁ φ₂ := by
  refine Lp.ext ?_
  have h2 : (fun p : MomSpace × MomSpace ↦ ((c • φ₂ : MomentumHilbert) : MomSpace → ℂ) p.2)
      =ᵐ[volume] fun p ↦ c * (φ₂ : MomSpace → ℂ) p.2 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_smul c φ₂)
  filter_upwards [coeFn_prodMomLp φ₁ (c • φ₂), Lp.coeFn_smul c (prodMomLp φ₁ φ₂),
    coeFn_prodMomLp φ₁ φ₂, h2] with p hp hsmul hp1 hc
  rw [hp, hsmul, Pi.smul_apply, smul_eq_mul, hp1, hc]; ring

private lemma inner_prodMomLp (φ₁ φ₂ ψ₁ ψ₂ : MomentumHilbert) :
    ⟪prodMomLp φ₁ φ₂, prodMomLp ψ₁ ψ₂⟫_ℂ = ⟪φ₁, ψ₁⟫_ℂ * ⟪φ₂, ψ₂⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, L2.inner_def]
  have hcongr : (fun p : MomSpace × MomSpace ↦
        ⟪(prodMomLp φ₁ φ₂ : MomSpace × MomSpace → ℂ) p,
          (prodMomLp ψ₁ ψ₂ : MomSpace × MomSpace → ℂ) p⟫_ℂ) =ᵐ[volume]
      fun p ↦ ⟪(φ₁ : MomSpace → ℂ) p.1, (ψ₁ : MomSpace → ℂ) p.1⟫_ℂ *
        ⟪(φ₂ : MomSpace → ℂ) p.2, (ψ₂ : MomSpace → ℂ) p.2⟫_ℂ := by
    filter_upwards [coeFn_prodMomLp φ₁ φ₂, coeFn_prodMomLp ψ₁ ψ₂] with p h1 h2
    rw [h1, h2]
    simp only [RCLike.inner_apply, map_mul]
    ring
  rw [integral_congr_ae hcongr, Measure.volume_eq_prod]
  exact integral_prod_mul
    (fun x : MomSpace ↦ ⟪(φ₁ : MomSpace → ℂ) x, (ψ₁ : MomSpace → ℂ) x⟫_ℂ)
    (fun y : MomSpace ↦ ⟪(φ₂ : MomSpace → ℂ) y, (ψ₂ : MomSpace → ℂ) y⟫_ℂ)

private def prodMomBilin :
    MomentumHilbert →ₗ[ℂ] MomentumHilbert →ₗ[ℂ]
      Lp ℂ 2 (volume : Measure (MomSpace × MomSpace)) where
  toFun φ₁ :=
    { toFun := prodMomLp φ₁
      map_add' := prodMomLp_add_right φ₁
      map_smul' := fun c φ₂ ↦ prodMomLp_smul_right c φ₁ φ₂ }
  map_add' φ₁ φ₁' := LinearMap.ext fun φ₂ ↦ prodMomLp_add_left φ₁ φ₁' φ₂
  map_smul' c φ₁ := LinearMap.ext fun φ₂ ↦ prodMomLp_smul_left c φ₁ φ₂

private def momentumPairAlgToL2LM :
    (MomentumHilbert ⊗[ℂ] MomentumHilbert) →ₗ[ℂ]
      Lp ℂ 2 (volume : Measure (MomSpace × MomSpace)) :=
  TensorProduct.lift prodMomBilin

private lemma momentumPairAlgToL2LM_tmul (φ₁ φ₂ : MomentumHilbert) :
    momentumPairAlgToL2LM (φ₁ ⊗ₜ[ℂ] φ₂) = prodMomLp φ₁ φ₂ := rfl

private lemma inner_momentumPairAlgToL2LM (x y : MomentumHilbert ⊗[ℂ] MomentumHilbert) :
    ⟪momentumPairAlgToL2LM x, momentumPairAlgToL2LM y⟫_ℂ = ⟪x, y⟫_ℂ := by
  induction x using TensorProduct.inductionOn with
  | tmul φ₁ φ₂ =>
    induction y using TensorProduct.inductionOn with
    | tmul ψ₁ ψ₂ =>
      rw [momentumPairAlgToL2LM_tmul, momentumPairAlgToL2LM_tmul, inner_prodMomLp,
        TensorProduct.inner_tmul]
    | add y₁ y₂ hy₁ hy₂ =>
      rw [map_add, inner_add_right, inner_add_right, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ =>
    rw [map_add, inner_add_left, inner_add_left, hx₁, hx₂]

private def momentumPairAlgToL2 :
    (MomentumHilbert ⊗[ℂ] MomentumHilbert) →ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (MomSpace × MomSpace)) where
  toLinearMap := momentumPairAlgToL2LM
  norm_map' x := by
    have h := inner_momentumPairAlgToL2LM x x
    simp only [inner_self_eq_norm_sq_to_K] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast h)

/-- Canonical linear isometry embedding
$\overline{L^2(\mathbb{R}^3) \otimes L^2(\mathbb{R}^3)}$ into
$L^2(\mathbb{R}^3 \times \mathbb{R}^3; \mathbb{C})$, sending $\varphi_1 \otimes \varphi_2$ to
$(\boldsymbol{p}_1, \boldsymbol{p}_2) \mapsto
\varphi_1(\boldsymbol{p}_1)\varphi_2(\boldsymbol{p}_2)$.
-/
def momentumPairTensorToL2 :
    UniformSpace.Completion (MomentumHilbert ⊗[ℂ] MomentumHilbert) →ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))) where
  toLinearMap := momentumPairAlgToL2.toContinuousLinearMap.fromCompletion.toLinearMap
  norm_map' z := by
    refine UniformSpace.Completion.induction_on z
      (isClosed_eq (continuous_norm.comp
        momentumPairAlgToL2.toContinuousLinearMap.fromCompletion.continuous) continuous_norm)
      fun x ↦ ?_
    change ‖momentumPairAlgToL2.toContinuousLinearMap.fromCompletion
      (x : UniformSpace.Completion (MomentumHilbert ⊗[ℂ] MomentumHilbert))‖ =
      ‖(x : UniformSpace.Completion (MomentumHilbert ⊗[ℂ] MomentumHilbert))‖
    rw [ContinuousLinearMap.fromCompletion_apply_coe, LinearIsometry.coe_toContinuousLinearMap,
      momentumPairAlgToL2.norm_map, UniformSpace.Completion.norm_coe]

/-- Almost-everywhere evaluation of `momentumPairTensorToL2` on a pure tensor
$\varphi_1 \otimes \varphi_2$. -/
theorem coeFn_momentumPairTensorToL2_tmul (φ₁ φ₂ : MomentumHilbert) :
    (momentumPairTensorToL2
        ((φ₁ ⊗ₜ[ℂ] φ₂ : MomentumHilbert ⊗[ℂ] MomentumHilbert) :
          UniformSpace.Completion (MomentumHilbert ⊗[ℂ] MomentumHilbert)) :
        EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
      fun p ↦ (φ₁ : EuclideanSpace ℝ (Fin 3) → ℂ) p.1 *
        (φ₂ : EuclideanSpace ℝ (Fin 3) → ℂ) p.2 := by
  have heq : momentumPairTensorToL2
      ((φ₁ ⊗ₜ[ℂ] φ₂ : MomentumHilbert ⊗[ℂ] MomentumHilbert) :
        UniformSpace.Completion (MomentumHilbert ⊗[ℂ] MomentumHilbert)) =
      prodMomLp φ₁ φ₂ :=
    momentumPairAlgToL2.toContinuousLinearMap.fromCompletion_apply_coe (φ₁ ⊗ₜ[ℂ] φ₂)
  rw [heq]
  exact coeFn_prodMomLp φ₁ φ₂

private lemma momentumPairTensorToL2_tmul_eq (φ₁ φ₂ : MomentumHilbert) :
    momentumPairTensorToL2
        ((φ₁ ⊗ₜ[ℂ] φ₂ : MomentumHilbert ⊗[ℂ] MomentumHilbert) :
          UniformSpace.Completion (MomentumHilbert ⊗[ℂ] MomentumHilbert)) =
      prodMomLp φ₁ φ₂ :=
  momentumPairAlgToL2.toContinuousLinearMap.fromCompletion_apply_coe (φ₁ ⊗ₜ[ℂ] φ₂)

private def purePowOneIncl : SingleVortexHilbert →ₗᵢ[ℂ] TensorPow SingleVortexHilbert 1 where
  toFun u := TensorPow.purePow 1 u
  map_add' u₁ u₂ := by
    simp only [TensorPow.purePow_succ, TensorPow.purePow_zero, TensorProduct.add_tmul, map_add]
  map_smul' c u := by
    simp only [TensorPow.purePow_succ, TensorPow.purePow_zero, RingHom.id_apply]
    rw [← TensorProduct.smul_tmul', map_smul]
  norm_map' u := by
    change ‖TensorPow.purePow 1 u‖ = ‖u‖
    rw [TensorPow.norm_purePow, pow_one]

private def modePairAlgIncl (n m : ℕ) :
    (MomentumHilbert ⊗[ℂ] MomentumHilbert) →ₗᵢ[ℂ] TensorPow SingleVortexHilbert 2 :=
  (TensorPow.succIncl 1).comp
    (TensorProduct.mapIsometry (singleVortexModeIncl n)
      (purePowOneIncl.comp (singleVortexModeIncl m)))

private def modePairIncl (n m : ℕ) :
    UniformSpace.Completion (MomentumHilbert ⊗[ℂ] MomentumHilbert) →ₗᵢ[ℂ]
      TensorPow SingleVortexHilbert 2 where
  toLinearMap := (modePairAlgIncl n m).toContinuousLinearMap.fromCompletion.toLinearMap
  norm_map' z := by
    refine UniformSpace.Completion.induction_on z
      (isClosed_eq (continuous_norm.comp
        (modePairAlgIncl n m).toContinuousLinearMap.fromCompletion.continuous) continuous_norm)
      fun x ↦ ?_
    change ‖(modePairAlgIncl n m).toContinuousLinearMap.fromCompletion
      (x : UniformSpace.Completion (MomentumHilbert ⊗[ℂ] MomentumHilbert))‖ =
      ‖(x : UniformSpace.Completion (MomentumHilbert ⊗[ℂ] MomentumHilbert))‖
    rw [ContinuousLinearMap.fromCompletion_apply_coe, LinearIsometry.coe_toContinuousLinearMap,
      (modePairAlgIncl n m).norm_map, UniformSpace.Completion.norm_coe]

private lemma modePairIncl_tmul (n m : ℕ) (φ₁ φ₂ : MomentumHilbert) :
    modePairIncl n m ((φ₁ ⊗ₜ[ℂ] φ₂ : MomentumHilbert ⊗[ℂ] MomentumHilbert) :
        UniformSpace.Completion (MomentumHilbert ⊗[ℂ] MomentumHilbert)) =
      TensorPow.succIncl 1
        (singleVortexKet φ₁ (oscKet n) ⊗ₜ[ℂ]
          TensorPow.purePow 1 (singleVortexKet φ₂ (oscKet m))) := by
  change (modePairAlgIncl n m).toContinuousLinearMap.fromCompletion _ = _
  rw [ContinuousLinearMap.fromCompletion_apply_coe, LinearIsometry.coe_toContinuousLinearMap]
  change (TensorPow.succIncl 1) (TensorProduct.mapIsometry (singleVortexModeIncl n)
    (purePowOneIncl.comp (singleVortexModeIncl m)) (φ₁ ⊗ₜ[ℂ] φ₂)) = _
  rw [TensorProduct.mapIsometry_apply, TensorProduct.map_tmul]
  simp only [LinearIsometry.coe_toLinearMap, LinearIsometry.coe_comp, Function.comp_apply,
    singleVortexModeIncl_apply]
  rfl

private lemma inner_pairVec_purePow_two (v₁ v₂ h : SingleVortexHilbert) :
    ⟪TensorPow.succIncl 1 (v₁ ⊗ₜ[ℂ] TensorPow.purePow 1 v₂),
      TensorPow.purePow 2 h⟫_ℂ = ⟪v₁, h⟫_ℂ * ⟪v₂, h⟫_ℂ := by
  rw [TensorPow.purePow_succ 1 h, LinearIsometry.inner_map_map, TensorProduct.inner_tmul,
    TensorPow.inner_purePow, pow_one]

private lemma inner_pairVec_pairVec (u₁ u₂ v₁ v₂ : SingleVortexHilbert) :
    ⟪TensorPow.succIncl 1 (u₁ ⊗ₜ[ℂ] TensorPow.purePow 1 u₂),
      TensorPow.succIncl 1 (v₁ ⊗ₜ[ℂ] TensorPow.purePow 1 v₂)⟫_ℂ =
      ⟪u₁, v₁⟫_ℂ * ⟪u₂, v₂⟫_ℂ := by
  rw [LinearIsometry.inner_map_map, TensorProduct.inner_tmul, TensorPow.inner_purePow, pow_one]

private lemma coe_createSector_pair (v₁ v₂ : SingleVortexHilbert) :
    ((createSector 1 v₁ (createSector 0 v₂ (symPow 0 0)) : VortexSector 2) :
        TensorPow SingleVortexHilbert 2) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (TensorPow.succIncl 1 (v₁ ⊗ₜ[ℂ] TensorPow.purePow 1 v₂) +
          TensorPow.succIncl 1 (v₂ ⊗ₜ[ℂ] TensorPow.purePow 1 v₁)) := by
  let pair : SingleVortexHilbert → SingleVortexHilbert → TensorPow SingleVortexHilbert 2 :=
    fun a b ↦ TensorPow.succIncl 1 (a ⊗ₜ[ℂ] TensorPow.purePow 1 b)
  have hpol : TensorPow.purePow 2 (v₁ + v₂) - TensorPow.purePow 2 (v₁ - v₂) =
      (2 : ℂ) • (pair v₁ v₂ + pair v₂ v₁) := by
    have hadd : TensorPow.purePow 2 (v₁ + v₂) =
        pair v₁ v₁ + pair v₁ v₂ + pair v₂ v₁ + pair v₂ v₂ := by
      dsimp only [pair]
      simp only [TensorPow.purePow_succ, TensorPow.purePow_zero, TensorProduct.add_tmul,
        TensorProduct.tmul_add, map_add]
      abel
    have hsub : TensorPow.purePow 2 (v₁ - v₂) =
        pair v₁ v₁ - pair v₁ v₂ - pair v₂ v₁ + pair v₂ v₂ := by
      dsimp only [pair]
      simp only [TensorPow.purePow_succ, TensorPow.purePow_zero, TensorProduct.sub_tmul,
        TensorProduct.tmul_sub, map_sub]
      abel
    rw [hadd, hsub, two_smul]
    abel
  have hsum_mem : pair v₁ v₂ + pair v₂ v₁ ∈ symSubmodule SingleVortexHilbert 2 := by
    have hdiff_mem : TensorPow.purePow 2 (v₁ + v₂) - TensorPow.purePow 2 (v₁ - v₂) ∈
        symSubmodule SingleVortexHilbert 2 :=
      (symSubmodule SingleVortexHilbert 2).sub_mem
        (purePow_mem_symSubmodule 2 (v₁ + v₂)) (purePow_mem_symSubmodule 2 (v₁ - v₂))
    rw [hpol] at hdiff_mem
    have hsmul := (symSubmodule SingleVortexHilbert 2).smul_mem ((2 : ℂ)⁻¹) hdiff_mem
    rwa [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at hsmul
  let w : VortexSector 2 :=
    ⟨(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (pair v₁ v₂ + pair v₂ v₁),
      (symSubmodule SingleVortexHilbert 2).smul_mem _ hsum_mem⟩
  suffices h : createSector 1 v₁ (createSector 0 v₂ (symPow 0 0)) = w from
    congrArg Subtype.val h
  refine eq_of_inner_symPow_right fun h ↦ ?_
  rw [inner_createSector_left, annihilSector_symPow, inner_smul_right,
    inner_createSector_left, annihilSector_symPow, inner_smul_right,
    inner_symPow, pow_zero, mul_one]
  rw [Submodule.coe_inner]
  dsimp only [w, symPow]
  rw [inner_smul_left, Complex.conj_ofReal, inner_add_left,
    show ⟪pair v₁ v₂, TensorPow.purePow (1 + 1) h⟫_ℂ = ⟪v₁, h⟫_ℂ * ⟪v₂, h⟫_ℂ from
      inner_pairVec_purePow_two v₁ v₂ h,
    show ⟪pair v₂ v₁, TensorPow.purePow (1 + 1) h⟫_ℂ = ⟪v₂, h⟫_ℂ * ⟪v₁, h⟫_ℂ from
      inner_pairVec_purePow_two v₂ v₁ h]
  have hsq2 : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hnorm_id : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by
    have hreal : (Real.sqrt 2)⁻¹ * 2 = Real.sqrt 2 := by
      field_simp [hsq2]; exact (Real.sq_sqrt two_pos.le).symm
    exact_mod_cast hreal
  norm_num
  calc ((Real.sqrt 2 : ℝ) : ℂ) * ⟪v₁, h⟫_ℂ * ⟪v₂, h⟫_ℂ
      = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (2 : ℂ) * ⟪v₁, h⟫_ℂ * ⟪v₂, h⟫_ℂ := by rw [hnorm_id]
    _ = (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ * (⟪v₁, h⟫_ℂ * ⟪v₂, h⟫_ℂ + ⟪v₂, h⟫_ℂ * ⟪v₁, h⟫_ℂ) := by
      push_cast; ring

private lemma inner_pairVec_modePairIncl (φ₁ φ₂ : MomentumHilbert) (n' m' n m : ℕ)
    (z : UniformSpace.Completion (MomentumHilbert ⊗[ℂ] MomentumHilbert)) :
    ⟪TensorPow.succIncl 1
        (singleVortexKet φ₁ (oscKet n') ⊗ₜ[ℂ]
          TensorPow.purePow 1 (singleVortexKet φ₂ (oscKet m'))),
      modePairIncl n m z⟫_ℂ =
      if n' = n ∧ m' = m then
        ⟪((φ₁ ⊗ₜ[ℂ] φ₂ : MomentumHilbert ⊗[ℂ] MomentumHilbert) :
            UniformSpace.Completion (MomentumHilbert ⊗[ℂ] MomentumHilbert)), z⟫_ℂ
      else 0 := by
  have hcl : IsClosed {z : UniformSpace.Completion (MomentumHilbert ⊗[ℂ] MomentumHilbert) |
      ⟪TensorPow.succIncl 1
          (singleVortexKet φ₁ (oscKet n') ⊗ₜ[ℂ]
            TensorPow.purePow 1 (singleVortexKet φ₂ (oscKet m'))),
        modePairIncl n m z⟫_ℂ =
      if n' = n ∧ m' = m then
        ⟪((φ₁ ⊗ₜ[ℂ] φ₂ : MomentumHilbert ⊗[ℂ] MomentumHilbert) :
            UniformSpace.Completion (MomentumHilbert ⊗[ℂ] MomentumHilbert)), z⟫_ℂ
      else 0} := by
    have hc1 : Continuous fun z ↦
        ⟪TensorPow.succIncl 1
            (singleVortexKet φ₁ (oscKet n') ⊗ₜ[ℂ]
              TensorPow.purePow 1 (singleVortexKet φ₂ (oscKet m'))),
          modePairIncl n m z⟫_ℂ :=
      continuous_const.inner (modePairIncl n m).continuous
    have hc2 : Continuous fun z ↦
        if n' = n ∧ m' = m then
          ⟪((φ₁ ⊗ₜ[ℂ] φ₂ : MomentumHilbert ⊗[ℂ] MomentumHilbert) :
              UniformSpace.Completion (MomentumHilbert ⊗[ℂ] MomentumHilbert)), z⟫_ℂ
        else 0 := by
      by_cases h : n' = n ∧ m' = m
      · simp only [h]; exact continuous_const.inner continuous_id
      · simp only [h]; exact continuous_const
    exact isClosed_eq hc1 hc2
  refine UniformSpace.Completion.induction_on z hcl fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul ψ₁ ψ₂ =>
    rw [modePairIncl_tmul, inner_pairVec_pairVec, inner_singleVortexKet, inner_singleVortexKet,
      inner_oscKet, inner_oscKet, UniformSpace.Completion.inner_coe, TensorProduct.inner_tmul]
    by_cases h1 : n' = n
    · by_cases h2 : m' = m
      · simp [h1, h2]
      · simp [h1, h2]
    · simp [h1]
  | add x₁ x₂ hx₁ hx₂ =>
    rw [UniformSpace.Completion.coe_add, map_add, inner_add_right, inner_add_right, hx₁, hx₂]
    split_ifs <;> simp

private lemma inner_createSector_pair_symProj_modePairIncl (φ₁ φ₂ : MomentumHilbert)
    (n' m' n m : ℕ) (F : Lp ℂ 2 (volume : Measure (MomSpace × MomSpace))) :
    ⟪createSector 1 (singleVortexKet φ₁ (oscKet n'))
        (createSector 0 (singleVortexKet φ₂ (oscKet m')) (symPow 0 0)),
      ((Real.sqrt 2 : ℝ) : ℂ) •
        (symSubmodule SingleVortexHilbert 2).orthogonalProjectionOnto
          (modePairIncl n m (momentumPairTensorToL2.toContinuousLinearMap.adjoint F))⟫_ℂ =
      (if n' = n ∧ m' = m then ⟪prodMomLp φ₁ φ₂, F⟫_ℂ else 0) +
      (if m' = n ∧ n' = m then ⟪prodMomLp φ₂ φ₁, F⟫_ℂ else 0) := by
  let z := momentumPairTensorToL2.toContinuousLinearMap.adjoint F
  rw [inner_smul_right]
  have hproj : ⟪createSector 1 (singleVortexKet φ₁ (oscKet n'))
        (createSector 0 (singleVortexKet φ₂ (oscKet m')) (symPow 0 0)),
      (symSubmodule SingleVortexHilbert 2).orthogonalProjectionOnto (modePairIncl n m z)⟫_ℂ =
      ⟪((createSector 1 (singleVortexKet φ₁ (oscKet n'))
          (createSector 0 (singleVortexKet φ₂ (oscKet m')) (symPow 0 0)) : VortexSector 2) :
          TensorPow SingleVortexHilbert 2), modePairIncl n m z⟫_ℂ :=
    (symSubmodule SingleVortexHilbert 2).inner_orthogonalProjectionOnto_eq_of_mem_left _ _
  rw [hproj, coe_createSector_pair, inner_smul_left, inner_add_left,
    inner_pairVec_modePairIncl, inner_pairVec_modePairIncl]
  have hsq2 : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hcancel : ((Real.sqrt 2 : ℝ) : ℂ) *
      (starRingEnd ℂ) (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, mul_inv_cancel₀ hsq2, Complex.ofReal_one]
  rw [← mul_assoc, hcancel, one_mul]
  have hadj : ∀ a b : MomentumHilbert,
      ⟪((a ⊗ₜ[ℂ] b : MomentumHilbert ⊗[ℂ] MomentumHilbert) :
          UniformSpace.Completion (MomentumHilbert ⊗[ℂ] MomentumHilbert)), z⟫_ℂ =
        ⟪prodMomLp a b, F⟫_ℂ := fun a b ↦ by
    dsimp only [z]
    rw [ContinuousLinearMap.adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap,
      momentumPairTensorToL2_tmul_eq]
  rw [hadj φ₁ φ₂, hadj φ₂ φ₁]

end TensorPairL2

/-! ### 2. Center-of-Mass / Relative-Momentum Equivalence and Bounded Mollified Operators -/

section MollifiedOperators

private def cmRelEquiv : (MomSpace × MomSpace) ≃L[ℝ] (MomSpace × MomSpace) where
  toFun p := (p.1 + p.2, (1 / 2 : ℝ) • (p.1 - p.2))
  map_add' _ _ := Prod.ext (by dsimp; module) (by dsimp; module)
  map_smul' _ _ := Prod.ext (by dsimp; module) (by dsimp; module)
  invFun p := ((1 / 2 : ℝ) • p.1 + p.2, (1 / 2 : ℝ) • p.1 - p.2)
  left_inv _ := Prod.ext (by dsimp; module) (by dsimp; module)
  right_inv _ := Prod.ext (by dsimp; module) (by dsimp; module)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma measurePreserving_cmRelEquiv_symm :
    MeasurePreserving cmRelEquiv.symm
      (volume : Measure (MomSpace × MomSpace)) (volume : Measure (MomSpace × MomSpace)) := by
  let F₁ : MomSpace × MomSpace → MomSpace × MomSpace := fun p ↦ (p.1, (1 / 2 : ℝ) • p.1 - p.2)
  let F₂ : MomSpace × MomSpace → MomSpace × MomSpace := fun p ↦ (p.1 - p.2, p.2)
  have hcomp : (cmRelEquiv.symm : MomSpace × MomSpace → MomSpace × MomSpace) = F₂ ∘ F₁ := by
    funext ⟨P, q⟩
    change ((1 / 2 : ℝ) • P + q, (1 / 2 : ℝ) • P - q) =
      (P - ((1 / 2 : ℝ) • P - q), (1 / 2 : ℝ) • P - q)
    exact Prod.ext (by module) rfl
  have hF₁_meas : Measurable F₁ := by dsimp [F₁]; fun_prop
  have hF₂_meas : Measurable F₂ := by dsimp [F₂]; fun_prop
  have hF₁ : MeasurePreserving F₁ volume volume := by
    refine ⟨hF₁_meas, ?_⟩
    ext s hs
    rw [Measure.map_apply hF₁_meas hs, Measure.volume_eq_prod,
      Measure.prod_apply (hF₁_meas hs), Measure.prod_apply hs]
    refine lintegral_congr fun P ↦ ?_
    have hpre : Prod.mk P ⁻¹' (F₁ ⁻¹' s) =
        (fun q : MomSpace ↦ (1 / 2 : ℝ) • P + (-q)) ⁻¹' (Prod.mk P ⁻¹' s) := by
      ext q; simp [F₁, sub_eq_add_neg]
    rw [hpre]
    have hmp : MeasurePreserving (fun q : MomSpace ↦ (1 / 2 : ℝ) • P + (-q)) volume volume :=
      (measurePreserving_add_left (volume : Measure MomSpace) ((1 / 2 : ℝ) • P)).comp
        (Measure.measurePreserving_neg (volume : Measure MomSpace))
    exact hmp.measure_preimage (measurable_prodMk_left hs).nullMeasurableSet
  have hF₂ : MeasurePreserving F₂ volume volume := by
    refine ⟨hF₂_meas, ?_⟩
    ext s hs
    rw [Measure.map_apply hF₂_meas hs, Measure.volume_eq_prod,
      Measure.prod_apply_symm (hF₂_meas hs), Measure.prod_apply_symm hs]
    refine lintegral_congr fun v ↦ ?_
    have hpre : (fun u : MomSpace ↦ (u, v)) ⁻¹' (F₂ ⁻¹' s) =
        (fun u : MomSpace ↦ u - v) ⁻¹' ((fun u : MomSpace ↦ (u, v)) ⁻¹' s) := rfl
    rw [hpre]
    exact (measurePreserving_sub_right (volume : Measure MomSpace) v).measure_preimage
      (measurable_prodMk_right hs).nullMeasurableSet
  rw [hcomp]
  exact hF₂.comp hF₁

private lemma measurePreserving_cmRelEquiv :
    MeasurePreserving cmRelEquiv
      (volume : Measure (MomSpace × MomSpace)) (volume : Measure (MomSpace × MomSpace)) :=
  measurePreserving_cmRelEquiv_symm.symm cmRelEquiv.symm.toHomeomorph.toMeasurableEquiv

private lemma quasiMeasurePreserving_add_mom :
    QuasiMeasurePreserving (fun p : MomSpace × MomSpace ↦ p.1 + p.2)
      (volume : Measure (MomSpace × MomSpace)) (volume : Measure MomSpace) := by
  have heq : (fun p : MomSpace × MomSpace ↦ p.1 + p.2) = Prod.fst ∘ cmRelEquiv := rfl
  rw [heq]
  have hfst : QuasiMeasurePreserving (Prod.fst : MomSpace × MomSpace → MomSpace)
      volume volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst
  exact hfst.comp measurePreserving_cmRelEquiv.quasiMeasurePreserving

/-- Momentum-cutoff, energy-shell-thickened support set
$\{(\boldsymbol{p}_1, \boldsymbol{p}_2) \mid \|\boldsymbol{p}_1 + \boldsymbol{p}_2\| \le R,\;
|\omega_1(\boldsymbol{p}_1, \boldsymbol{p}_2)| < \varepsilon\}$ for Eq. (20). -/
def mollifiedShellSet (μ₀ β₂ t₀ ℏ R ε : ℝ) (n m k : ℕ) :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  {p | ‖p.1 + p.2‖ ≤ R ∧ |omegaOneEnergyArg μ₀ β₂ t₀ ℏ n m k p.1 p.2| < ε}

/-- Unfolding lemma for `mollifiedShellSet`. -/
theorem mollifiedShellSet_def (μ₀ β₂ t₀ ℏ R ε : ℝ) (n m k : ℕ) :
    mollifiedShellSet μ₀ β₂ t₀ ℏ R ε n m k =
      {p | ‖p.1 + p.2‖ ≤ R ∧ |omegaOneEnergyArg μ₀ β₂ t₀ ℏ n m k p.1 p.2| < ε} := by rfl

private lemma measurableSet_mollifiedShellSet (μ₀ β₂ t₀ ℏ R ε : ℝ) (n m k : ℕ) :
    MeasurableSet (mollifiedShellSet μ₀ β₂ t₀ ℏ R ε n m k) := by
  have hc1 : Continuous (fun p : MomSpace × MomSpace ↦ ‖p.1 + p.2‖) := by fun_prop
  have hc2 : Continuous (fun p : MomSpace × MomSpace ↦
      |omegaOneEnergyArg μ₀ β₂ t₀ ℏ n m k p.1 p.2|) := by
    simp only [omegaOneEnergyArg_def]; fun_prop
  exact (isClosed_le hc1 continuous_const).measurableSet.inter
    (isOpen_lt hc2 continuous_const).measurableSet

private def shellSliceBoundRadius (μ₀ β₂ t₀ ℏ R ε : ℝ) (n m k : ℕ) : ℝ :=
  Real.sqrt (R ^ 2 / 4 + |μ₀ * (ℏ * β₂ / t₀) * ((n : ℝ) + (m : ℝ) - (k : ℝ))| + μ₀ * ε)

private lemma mem_mollifiedShellSet_cmRelEquiv_symm_norm_le {μ₀ β₂ t₀ ℏ R ε : ℝ}
    (hμ₀ : 0 < μ₀) (hε : 0 < ε) (n m k : ℕ) {p : MomSpace × MomSpace}
    (hp : cmRelEquiv.symm p ∈ mollifiedShellSet μ₀ β₂ t₀ ℏ R ε n m k) :
    ‖p.2‖ ≤ shellSliceBoundRadius μ₀ β₂ t₀ ℏ R ε n m k := by
  rcases hp with ⟨hP, hω⟩
  have hsum : (cmRelEquiv.symm p).1 + (cmRelEquiv.symm p).2 = p.1 :=
    congrArg Prod.fst (cmRelEquiv.right_inv p)
  rw [hsum] at hP
  have hcm := omegaOneEnergyArg_cm hμ₀.ne' β₂ t₀ ℏ n m k p.1 p.2
  change |omegaOneEnergyArg μ₀ β₂ t₀ ℏ n m k ((1 / 2 : ℝ) • p.1 + p.2)
    ((1 / 2 : ℝ) • p.1 - p.2)| < ε at hω
  rw [hcm, abs_div, abs_of_pos hμ₀, div_lt_iff₀ hμ₀] at hω
  have hq_sq : ‖p.2‖ ^ 2 < splittingShellRadiusSq μ₀ β₂ t₀ ℏ n m k p.1 + μ₀ * ε := by
    linarith [(abs_lt.mp hω).2]
  have hP_sq : ‖p.1‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg p.1]
  have hS_le : splittingShellRadiusSq μ₀ β₂ t₀ ℏ n m k p.1 ≤
      R ^ 2 / 4 + |μ₀ * (ℏ * β₂ / t₀) * ((n : ℝ) + (m : ℝ) - (k : ℝ))| := by
    rw [splittingShellRadiusSq_def]
    linarith [neg_le_abs (μ₀ * (ℏ * β₂ / t₀) * ((n : ℝ) + (m : ℝ) - (k : ℝ)))]
  have hrad_nonneg : 0 ≤ R ^ 2 / 4 +
      |μ₀ * (ℏ * β₂ / t₀) * ((n : ℝ) + (m : ℝ) - (k : ℝ))| + μ₀ * ε := by
    have : 0 < μ₀ * ε := mul_pos hμ₀ hε
    positivity
  rw [shellSliceBoundRadius, ← Real.sqrt_sq (norm_nonneg p.2)]
  exact Real.sqrt_le_sqrt (by linarith)

private def mollifiedModeShellFun (μ₀ β₂ t₀ ℏ R ε : ℝ) (n m k : ℕ) (f : MomentumHilbert) :
    MomSpace × MomSpace → ℂ :=
  fun p ↦ ((1 / (2 * ε) : ℝ) : ℂ) *
    (mollifiedShellSet μ₀ β₂ t₀ ℏ R ε n m k).indicator (fun q ↦ (f : MomSpace → ℂ) (q.1 + q.2)) p

private lemma aestronglyMeasurable_mollifiedModeShellFun (μ₀ β₂ t₀ ℏ R ε : ℝ) (n m k : ℕ)
    (f : MomentumHilbert) :
    AEStronglyMeasurable (mollifiedModeShellFun μ₀ β₂ t₀ ℏ R ε n m k f)
      (volume : Measure (MomSpace × MomSpace)) :=
  aestronglyMeasurable_const.mul
    (((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
      quasiMeasurePreserving_add_mom).indicator
      (measurableSet_mollifiedShellSet μ₀ β₂ t₀ ℏ R ε n m k))

private lemma integrable_sq_norm_mollifiedModeShellFun (μ₀ β₂ t₀ ℏ R ε : ℝ)
    (hμ₀ : 0 < μ₀) (hε : 0 < ε) (n m k : ℕ) (f : MomentumHilbert) :
    Integrable (fun p : MomSpace × MomSpace ↦
        ‖mollifiedModeShellFun μ₀ β₂ t₀ ℏ R ε n m k f p‖ ^ 2) volume ∧
      (∫ p : MomSpace × MomSpace, ‖mollifiedModeShellFun μ₀ β₂ t₀ ℏ R ε n m k f p‖ ^ 2) ≤
        ((1 / (2 * ε)) ^ 2 *
          (volume : Measure MomSpace).real
            (Metric.closedBall (0 : MomSpace) (shellSliceBoundRadius μ₀ β₂ t₀ ℏ R ε n m k))) *
          ‖f‖ ^ 2 := by
  let M := shellSliceBoundRadius μ₀ β₂ t₀ ℏ R ε n m k
  let H : MomSpace × MomSpace → ℝ := fun pq ↦
    ((1 / (2 * ε)) ^ 2 * ‖(f : MomSpace → ℂ) pq.1‖ ^ 2) *
      (Metric.closedBall (0 : MomSpace) M).indicator (fun _ ↦ (1 : ℝ)) pq.2
  have hf_sq : Integrable (fun P : MomSpace ↦ ‖(f : MomSpace → ℂ) P‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hball_int : Integrable
      ((Metric.closedBall (0 : MomSpace) M).indicator (fun _ ↦ (1 : ℝ))) volume :=
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  have hH_int : Integrable H (volume : Measure (MomSpace × MomSpace)) := by
    rw [Measure.volume_eq_prod]
    exact (hf_sq.const_mul ((1 / (2 * ε)) ^ 2)).mul_prod hball_int
  have hcomp_asm : AEStronglyMeasurable
      (fun pq : MomSpace × MomSpace ↦
        ‖mollifiedModeShellFun μ₀ β₂ t₀ ℏ R ε n m k f (cmRelEquiv.symm pq)‖ ^ 2) volume := by
    have hbase := (aestronglyMeasurable_mollifiedModeShellFun μ₀ β₂ t₀ ℏ R ε n m k f).norm.pow 2
    exact hbase.comp_quasiMeasurePreserving
      measurePreserving_cmRelEquiv_symm.quasiMeasurePreserving
  have hle : ∀ pq : MomSpace × MomSpace,
      ‖mollifiedModeShellFun μ₀ β₂ t₀ ℏ R ε n m k f (cmRelEquiv.symm pq)‖ ^ 2 ≤ H pq := fun pq ↦ by
    dsimp only [mollifiedModeShellFun, H]
    by_cases hp : cmRelEquiv.symm pq ∈ mollifiedShellSet μ₀ β₂ t₀ ℏ R ε n m k
    · have hqM : pq.2 ∈ Metric.closedBall (0 : MomSpace) M :=
        mem_closedBall_zero_iff.mpr (mem_mollifiedShellSet_cmRelEquiv_symm_norm_le hμ₀ hε n m k hp)
      have hsum : (cmRelEquiv.symm pq).1 + (cmRelEquiv.symm pq).2 = pq.1 :=
        congrArg Prod.fst (cmRelEquiv.right_inv pq)
      rw [Set.indicator_of_mem hp, Set.indicator_of_mem hqM, hsum, norm_mul, mul_pow,
        Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (2 * ε)), mul_one]
    · rw [Set.indicator_of_notMem hp, mul_zero, norm_zero, zero_pow two_ne_zero]
      have h1 : 0 ≤ (1 / (2 * ε)) ^ 2 * ‖(f : MomSpace → ℂ) pq.1‖ ^ 2 := by positivity
      have h2 : 0 ≤ (Metric.closedBall (0 : MomSpace) M).indicator (fun _ ↦ (1 : ℝ)) pq.2 :=
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
      exact mul_nonneg h1 h2
  have hcomp_int : Integrable
      (fun pq : MomSpace × MomSpace ↦
        ‖mollifiedModeShellFun μ₀ β₂ t₀ ℏ R ε n m k f (cmRelEquiv.symm pq)‖ ^ 2) volume :=
    hH_int.mono' hcomp_asm (Filter.Eventually.of_forall fun pq ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle pq)
  have hint : Integrable
      (fun p : MomSpace × MomSpace ↦
        ‖mollifiedModeShellFun μ₀ β₂ t₀ ℏ R ε n m k f p‖ ^ 2) volume := by
    exact (measurePreserving_cmRelEquiv_symm.integrable_comp_emb
      cmRelEquiv.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mp hcomp_int
  refine ⟨hint, ?_⟩
  have hchg : (∫ p : MomSpace × MomSpace,
        ‖mollifiedModeShellFun μ₀ β₂ t₀ ℏ R ε n m k f p‖ ^ 2) =
      ∫ pq : MomSpace × MomSpace,
        ‖mollifiedModeShellFun μ₀ β₂ t₀ ℏ R ε n m k f (cmRelEquiv.symm pq)‖ ^ 2 :=
    (measurePreserving_cmRelEquiv_symm.integral_comp
      cmRelEquiv.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding _).symm
  rw [hchg]
  have hmono := integral_mono hcomp_int hH_int hle
  have hH_eval : ∫ pq : MomSpace × MomSpace, H pq =
      ((1 / (2 * ε)) ^ 2 *
        (volume : Measure MomSpace).real (Metric.closedBall (0 : MomSpace) M)) * ‖f‖ ^ 2 := by
    rw [Measure.volume_eq_prod]
    rw [show (fun pq : MomSpace × MomSpace ↦ H pq) =
        fun pq ↦ ((1 / (2 * ε)) ^ 2 * ‖(f : MomSpace → ℂ) pq.1‖ ^ 2) *
          (Metric.closedBall (0 : MomSpace) M).indicator (fun _ ↦ (1 : ℝ)) pq.2 from rfl,
      integral_prod_mul (f := fun x : MomSpace ↦ (1 / (2 * ε)) ^ 2 * ‖(f : MomSpace → ℂ) x‖ ^ 2)
        (g := (Metric.closedBall (0 : MomSpace) M).indicator fun _ ↦ (1 : ℝ)),
      integral_const_mul, integral_indicator measurableSet_closedBall,
      setIntegral_const, smul_eq_mul, mul_one]
    have hfnorm : ∫ P : MomSpace, ‖(f : MomSpace → ℂ) P‖ ^ 2 = ‖f‖ ^ 2 := by
      have hnorm : (⟪f, f⟫_ℂ).re = ‖f‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      rw [← hnorm, L2.inner_def, ← Complex.reCLM_apply,
        ← ContinuousLinearMap.integral_comp_comm Complex.reCLM (L2.integrable_inner f f)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun P ↦ ?_)
      dsimp only
      rw [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]; norm_cast
    rw [hfnorm]; ring
  exact hmono.trans hH_eval.le

private lemma memLp_mollifiedModeShellFun (μ₀ β₂ t₀ ℏ R ε : ℝ)
    (hμ₀ : 0 < μ₀) (hε : 0 < ε) (n m k : ℕ) (f : MomentumHilbert) :
    MemLp (mollifiedModeShellFun μ₀ β₂ t₀ ℏ R ε n m k f) 2
      (volume : Measure (MomSpace × MomSpace)) :=
  (memLp_two_iff_integrable_sq_norm
    (aestronglyMeasurable_mollifiedModeShellFun μ₀ β₂ t₀ ℏ R ε n m k f)).mpr
    (integrable_sq_norm_mollifiedModeShellFun μ₀ β₂ t₀ ℏ R ε hμ₀ hε n m k f).1

private def mollifiedModeShellOpAux (μ₀ β₂ t₀ ℏ R ε : ℝ) (hμ₀ : 0 < μ₀) (hε : 0 < ε)
    (n m k : ℕ) : MomentumHilbert →L[ℂ] Lp ℂ 2 (volume : Measure (MomSpace × MomSpace)) :=
  let T : MomentumHilbert →ₗ[ℂ] Lp ℂ 2 (volume : Measure (MomSpace × MomSpace)) :=
    { toFun := fun f ↦ (memLp_mollifiedModeShellFun μ₀ β₂ t₀ ℏ R ε hμ₀ hε n m k f).toLp _
      map_add' := fun f g ↦ by
        refine Lp.ext ?_
        have hfg : (fun p : MomSpace × MomSpace ↦
              ((f + g : MomentumHilbert) : MomSpace → ℂ) (p.1 + p.2)) =ᵐ[volume]
            fun p ↦ (f : MomSpace → ℂ) (p.1 + p.2) + (g : MomSpace → ℂ) (p.1 + p.2) :=
          QuasiMeasurePreserving.ae quasiMeasurePreserving_add_mom (Lp.coeFn_add f g)
        filter_upwards
          [(memLp_mollifiedModeShellFun μ₀ β₂ t₀ ℏ R ε hμ₀ hε n m k (f + g)).coeFn_toLp,
          Lp.coeFn_add ((memLp_mollifiedModeShellFun μ₀ β₂ t₀ ℏ R ε hμ₀ hε n m k f).toLp _)
            ((memLp_mollifiedModeShellFun μ₀ β₂ t₀ ℏ R ε hμ₀ hε n m k g).toLp _),
          (memLp_mollifiedModeShellFun μ₀ β₂ t₀ ℏ R ε hμ₀ hε n m k f).coeFn_toLp,
          (memLp_mollifiedModeShellFun μ₀ β₂ t₀ ℏ R ε hμ₀ hε n m k g).coeFn_toLp, hfg]
          with p hp hadd hf hg hsum
        rw [hp, hadd, Pi.add_apply, hf, hg]
        dsimp only [mollifiedModeShellFun]
        by_cases hm : p ∈ mollifiedShellSet μ₀ β₂ t₀ ℏ R ε n m k
        · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, Set.indicator_of_mem hm, hsum,
            mul_add]
        · simp [Set.indicator_of_notMem hm]
      map_smul' := fun c f ↦ by
        refine Lp.ext ?_
        have hcf : (fun p : MomSpace × MomSpace ↦
              ((c • f : MomentumHilbert) : MomSpace → ℂ) (p.1 + p.2)) =ᵐ[volume]
            fun p ↦ c * (f : MomSpace → ℂ) (p.1 + p.2) :=
          QuasiMeasurePreserving.ae quasiMeasurePreserving_add_mom (Lp.coeFn_smul c f)
        filter_upwards
          [(memLp_mollifiedModeShellFun μ₀ β₂ t₀ ℏ R ε hμ₀ hε n m k (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_mollifiedModeShellFun μ₀ β₂ t₀ ℏ R ε hμ₀ hε n m k f).toLp _),
          (memLp_mollifiedModeShellFun μ₀ β₂ t₀ ℏ R ε hμ₀ hε n m k f).coeFn_toLp, hcf]
          with p hp hsmul hf hsc
        change (memLp_mollifiedModeShellFun μ₀ β₂ t₀ ℏ R ε hμ₀ hε n m k (c • f)).toLp _ p =
          (c • (memLp_mollifiedModeShellFun μ₀ β₂ t₀ ℏ R ε hμ₀ hε n m k f).toLp _) p
        rw [hp, hsmul, Pi.smul_apply, smul_eq_mul, hf]
        dsimp only [mollifiedModeShellFun]
        by_cases hm : p ∈ mollifiedShellSet μ₀ β₂ t₀ ℏ R ε n m k
        · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, hsc]; ring
        · simp [Set.indicator_of_notMem hm] }
  LinearMap.mkContinuous T
    (Real.sqrt ((1 / (2 * ε)) ^ 2 * (volume : Measure MomSpace).real
      (Metric.closedBall (0 : MomSpace) (shellSliceBoundRadius μ₀ β₂ t₀ ℏ R ε n m k))))
    fun f ↦ by
      set C := (1 / (2 * ε)) ^ 2 * (volume : Measure MomSpace).real
        (Metric.closedBall (0 : MomSpace) (shellSliceBoundRadius μ₀ β₂ t₀ ℏ R ε n m k))
      have hC_nonneg : 0 ≤ C := mul_nonneg (sq_nonneg _) measureReal_nonneg
      let g := (memLp_mollifiedModeShellFun μ₀ β₂ t₀ ℏ R ε hμ₀ hε n m k f).toLp _
      change ‖g‖ ≤ Real.sqrt C * ‖f‖
      have hg_norm_sq : ‖g‖ ^ 2 =
          ∫ p : MomSpace × MomSpace, ‖mollifiedModeShellFun μ₀ β₂ t₀ ℏ R ε n m k f p‖ ^ 2 := by
        have hnorm : (⟪g, g⟫_ℂ).re = ‖g‖ ^ 2 := by
          rw [inner_self_eq_norm_sq_to_K]; norm_cast
        rw [← hnorm, L2.inner_def, ← Complex.reCLM_apply,
          ← ContinuousLinearMap.integral_comp_comm Complex.reCLM (L2.integrable_inner g g)]
        refine integral_congr_ae ?_
        filter_upwards [(memLp_mollifiedModeShellFun μ₀ β₂ t₀ ℏ R ε hμ₀ hε n m k f).coeFn_toLp]
          with p hp
        change ((⟪(g : MomSpace × MomSpace → ℂ) p, (g : MomSpace × MomSpace → ℂ) p⟫_ℂ).re) = _
        rw [hp, RCLike.inner_apply, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      have hbound := (integrable_sq_norm_mollifiedModeShellFun μ₀ β₂ t₀ ℏ R ε hμ₀ hε n m k f).2
      rw [← hg_norm_sq] at hbound
      have hsq : ‖g‖ ^ 2 ≤ (Real.sqrt C * ‖f‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hC_nonneg]; exact hbound
      exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- Bounded momentum-space mollification of the Eq. (20) energy-shell splitting operator
mapping $f \in L^2(\mathbb{R}^3)$ to
$(\boldsymbol{p}_1, \boldsymbol{p}_2) \mapsto (2\varepsilon)^{-1}
\mathbf{1}_{\|\boldsymbol{p}_1 + \boldsymbol{p}_2\| \le R}
\mathbf{1}_{|\omega_1(\boldsymbol{p}_1, \boldsymbol{p}_2)| < \varepsilon}
f(\boldsymbol{p}_1 + \boldsymbol{p}_2) \in L^2(\mathbb{R}^3 \times \mathbb{R}^3)$ when
$\mu_0, \varepsilon > 0$ (and $0$ otherwise). -/
def mollifiedModeShellOp (μ₀ β₂ t₀ ℏ R ε : ℝ) (n m k : ℕ) :
    MomentumHilbert →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))) :=
  if h : 0 < μ₀ ∧ 0 < ε then mollifiedModeShellOpAux μ₀ β₂ t₀ ℏ R ε h.1 h.2 n m k else 0

/-- Almost-everywhere evaluation of `mollifiedModeShellOp` for $\mu_0 > 0$ and $\varepsilon > 0$. -/
theorem coeFn_mollifiedModeShellOp {μ₀ β₂ t₀ ℏ R ε : ℝ} (hμ₀ : 0 < μ₀) (hε : 0 < ε)
    (n m k : ℕ) (f : MomentumHilbert) :
    (mollifiedModeShellOp μ₀ β₂ t₀ ℏ R ε n m k f :
        EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
      fun p ↦ ((1 / (2 * ε) : ℝ) : ℂ) *
        (mollifiedShellSet μ₀ β₂ t₀ ℏ R ε n m k).indicator
          (fun q ↦ (f : EuclideanSpace ℝ (Fin 3) → ℂ) (q.1 + q.2)) p := by
  have hif : mollifiedModeShellOp μ₀ β₂ t₀ ℏ R ε n m k f =
      (memLp_mollifiedModeShellFun μ₀ β₂ t₀ ℏ R ε hμ₀ hε n m k f).toLp _ := by
    simp [mollifiedModeShellOp, hμ₀, hε, mollifiedModeShellOpAux]
  rw [hif]
  exact (memLp_mollifiedModeShellFun μ₀ β₂ t₀ ℏ R ε hμ₀ hε n m k f).coeFn_toLp

/-- Bounded $1 \to 2$ bosonic vortex-splitting operator
`mollifiedShellSplitting : SingleVortexHilbert →L[ℂ] VortexSector 2` realizing the energy-shell
mollification of the mode-$(n, m, k)$ Eq. (20) operator
$\int \delta_\varepsilon(\omega_1)\,\mathbf{1}_{\|\boldsymbol{p}_1+\boldsymbol{p}_2\|\le R}\,
\hat{\boldsymbol{\mathfrak{a}}}^+(\boldsymbol{p}_1; n)
\hat{\boldsymbol{\mathfrak{a}}}^+(\boldsymbol{p}_2; m)
\hat{\boldsymbol{\mathfrak{a}}}(\boldsymbol{p}_1 + \boldsymbol{p}_2; k)\,
d^3\boldsymbol{p}_1 d^3\boldsymbol{p}_2$. -/
def mollifiedShellSplitting (μ₀ β₂ t₀ ℏ R ε : ℝ) (n m k : ℕ) :
    SingleVortexHilbert →L[ℂ] VortexSector 2 :=
  ((Real.sqrt 2 : ℝ) : ℂ) •
    ((symSubmodule SingleVortexHilbert 2).orthogonalProjectionOnto ∘L
      (modePairIncl n m).toContinuousLinearMap ∘L
      momentumPairTensorToL2.toContinuousLinearMap.adjoint ∘L
      mollifiedModeShellOp μ₀ β₂ t₀ ℏ R ε n m k ∘L
      lp.evalCLM ℂ (fun _ : ℕ ↦ MomentumHilbert) 2 k ∘L
      singleVortexEquivLp.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Exact finite-$\varepsilon$ Fock-space matrix element of `mollifiedShellSplitting` between
a two-vortex creation state $a^+(\varphi_1|n'\rangle)a^+(\varphi_2|m'\rangle)|0\rangle$ and a
single-vortex state $|f; k'\rangle$. -/
theorem inner_createSector_mollifiedShellSplitting {μ₀ β₂ t₀ ℏ R ε : ℝ}
    (hμ₀ : 0 < μ₀) (hε : 0 < ε) (n m k n' m' k' : ℕ)
    (φ₁ φ₂ f : MomentumHilbert) :
    ⟪createSector 1 (singleVortexKet φ₁ (oscKet n'))
        (createSector 0 (singleVortexKet φ₂ (oscKet m')) (symPow 0 0)),
      mollifiedShellSplitting μ₀ β₂ t₀ ℏ R ε n m k (singleVortexKet f (oscKet k'))⟫_ℂ =
      if k' = k then
        (if n' = n ∧ m' = m then
          ∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
            ((1 / (2 * ε) : ℝ) : ℂ) *
              (mollifiedShellSet μ₀ β₂ t₀ ℏ R ε n m k).indicator
                (fun q ↦ (f : EuclideanSpace ℝ (Fin 3) → ℂ) (q.1 + q.2)) p *
              starRingEnd ℂ ((φ₁ : EuclideanSpace ℝ (Fin 3) → ℂ) p.1) *
              starRingEnd ℂ ((φ₂ : EuclideanSpace ℝ (Fin 3) → ℂ) p.2)
         else 0) +
        (if m' = n ∧ n' = m then
          ∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
            ((1 / (2 * ε) : ℝ) : ℂ) *
              (mollifiedShellSet μ₀ β₂ t₀ ℏ R ε n m k).indicator
                (fun q ↦ (f : EuclideanSpace ℝ (Fin 3) → ℂ) (q.1 + q.2)) p *
              starRingEnd ℂ ((φ₂ : EuclideanSpace ℝ (Fin 3) → ℂ) p.1) *
              starRingEnd ℂ ((φ₁ : EuclideanSpace ℝ (Fin 3) → ℂ) p.2)
         else 0)
      else 0 := by
  have hmode : (lp.evalCLM ℂ (fun _ : ℕ ↦ MomentumHilbert) 2 k)
      (singleVortexEquivLp.toContinuousLinearEquiv.toContinuousLinearMap
        (singleVortexKet f (oscKet k'))) = if k' = k then f else 0 := by
    change singleVortexEquivLp (singleVortexKet f (oscKet k')) k = if k' = k then f else 0
    rw [← singleVortexMode_def, singleVortexMode_singleVortexKet_oscKet]
    by_cases hk : k' = k
    · subst hk; simp
    · simp [hk, Ne.symm hk]
  have hsplit : mollifiedShellSplitting μ₀ β₂ t₀ ℏ R ε n m k (singleVortexKet f (oscKet k')) =
      ((Real.sqrt 2 : ℝ) : ℂ) •
        (symSubmodule SingleVortexHilbert 2).orthogonalProjectionOnto
          (modePairIncl n m (momentumPairTensorToL2.toContinuousLinearMap.adjoint
            (mollifiedModeShellOp μ₀ β₂ t₀ ℏ R ε n m k (if k' = k then f else 0)))) :=
    congrArg (fun x ↦ ((Real.sqrt 2 : ℝ) : ℂ) •
      (symSubmodule SingleVortexHilbert 2).orthogonalProjectionOnto
        (modePairIncl n m (momentumPairTensorToL2.toContinuousLinearMap.adjoint
          (mollifiedModeShellOp μ₀ β₂ t₀ ℏ R ε n m k x)))) hmode
  rw [hsplit]
  by_cases hk : k' = k
  · simp only [hk, ↓reduceIte]
    rw [inner_createSector_pair_symProj_modePairIncl]
    have hinner : ∀ a b : MomentumHilbert,
        ⟪prodMomLp a b, mollifiedModeShellOp μ₀ β₂ t₀ ℏ R ε n m k f⟫_ℂ =
          ∫ p : MomSpace × MomSpace,
            ((1 / (2 * ε) : ℝ) : ℂ) *
              (mollifiedShellSet μ₀ β₂ t₀ ℏ R ε n m k).indicator
                (fun q ↦ (f : MomSpace → ℂ) (q.1 + q.2)) p *
              starRingEnd ℂ ((a : MomSpace → ℂ) p.1) *
              starRingEnd ℂ ((b : MomSpace → ℂ) p.2) := fun a b ↦ by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_prodMomLp a b,
        coeFn_mollifiedModeShellOp hμ₀ hε n m k f] with p hab hF
      rw [hab, hF]
      simp only [RCLike.inner_apply, map_mul]
      ring
    rw [hinner φ₁ φ₂, hinner φ₂ φ₁]
  · simp [hk]

end MollifiedOperators

/-! ### 3. Weak Convergence to Eq. (20) and Non-Degenerate Density-Matrix Witness -/

section WeakConvergenceAndWitness

private lemma tendsto_mollified_pairing_single {μ₀ β₂ t₀ ℏ R : ℝ}
    (hμ₀ : 0 < μ₀) (hβ₂ : 0 < β₂) (ht₀ : 0 < t₀) (hℏ : 0 < ℏ) (hR : 0 < R)
    {n m k : ℕ} (hk : n + m < k)
    {a b f : MomSpace → ℂ} (ha : Continuous a) (ha_cs : HasCompactSupport a)
    (hb : Continuous b) (hb_cs : HasCompactSupport b)
    (hf : Continuous f) (hf_cs : HasCompactSupport f)
    (hf_supp : ∀ P : MomSpace, R < ‖P‖ → f P = 0) :
    let aLp : MomentumHilbert := (ha.memLp_of_hasCompactSupport ha_cs).toLp a
    let bLp : MomentumHilbert := (hb.memLp_of_hasCompactSupport hb_cs).toLp b
    let fLp : MomentumHilbert := (hf.memLp_of_hasCompactSupport hf_cs).toLp f
    Tendsto
      (fun ε : ℝ ↦ ∫ p : MomSpace × MomSpace,
        ((1 / (2 * ε) : ℝ) : ℂ) *
          (mollifiedShellSet μ₀ β₂ t₀ ℏ R ε n m k).indicator
            (fun q ↦ (fLp : MomSpace → ℂ) (q.1 + q.2)) p *
          starRingEnd ℂ ((aLp : MomSpace → ℂ) p.1) *
          starRingEnd ℂ ((bLp : MomSpace → ℂ) p.2))
      (𝓝[>] 0)
      (𝓝 (omegaOneModeShellPairing μ₀ β₂ t₀ ℏ n m k
        (fun p₁ p₂ ↦ starRingEnd ℂ (a p₁) * starRingEnd ℂ (b p₂) * f (p₁ + p₂)))) := by
  intro aLp bLp fLp
  let G : MomSpace → MomSpace → ℂ :=
    fun p₁ p₂ ↦ starRingEnd ℂ (a p₁) * starRingEnd ℂ (b p₂) * f (p₁ + p₂)
  have hG_cont : Continuous fun p : MomSpace × MomSpace ↦ G p.1 p.2 := by
    dsimp only [G]; fun_prop
  have hG_cs : HasCompactSupport (fun p : MomSpace × MomSpace ↦ G p.1 p.2) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (ha_cs.isCompact.prod hb_cs.isCompact) fun p hp ↦ ?_
    rw [Function.mem_support] at hp
    refine ⟨subset_tsupport a ?_, subset_tsupport b ?_⟩
    · intro ha0; apply hp; simp [G, ha0]
    · intro hb0; apply hp; simp [G, hb0]
  obtain ⟨C_G, hC_G_bound⟩ := hG_cont.bounded_above_of_compact_support hG_cs
  have hC_G_nonneg : 0 ≤ C_G := (norm_nonneg _).trans (hC_G_bound (0, 0))
  have hS0_pos : 0 < splittingShellRadiusSq μ₀ β₂ t₀ ℏ n m k 0 :=
    splittingShellRadiusSq_zero_momentum hμ₀ hβ₂ ht₀ hℏ hk
  have hS_ge : ∀ P : MomSpace,
      splittingShellRadiusSq μ₀ β₂ t₀ ℏ n m k 0 ≤
        splittingShellRadiusSq μ₀ β₂ t₀ ℏ n m k P := fun P ↦ by
    simp only [splittingShellRadiusSq_def, norm_zero]
    have : 0 ≤ ‖P‖ ^ 2 / 4 := by positivity
    linarith
  have hS_pos : ∀ P : MomSpace, 0 < splittingShellRadiusSq μ₀ β₂ t₀ ℏ n m k P :=
    fun P ↦ lt_of_lt_of_le hS0_pos (hS_ge P)
  let F : ℝ → MomSpace → ℂ := fun ε P ↦
    ((1 / (2 * ε) : ℝ) : ℂ) •
      ∫ q in {q : MomSpace |
        |omegaOneEnergyArg μ₀ β₂ t₀ ℏ n m k ((1 / 2 : ℝ) • P + q) ((1 / 2 : ℝ) • P - q)| < ε},
        G ((1 / 2 : ℝ) • P + q) ((1 / 2 : ℝ) • P - q)
  have hint_prod : ∀ ε : ℝ, Integrable (fun pq : MomSpace × MomSpace ↦
      (mollifiedShellSet μ₀ β₂ t₀ ℏ R ε n m k).indicator (fun q ↦ G q.1 q.2)
        (cmRelEquiv.symm pq)) ((volume : Measure MomSpace).prod volume) := fun ε ↦ by
    rw [← Measure.volume_eq_prod]
    let g : MomSpace × MomSpace → ℂ :=
      (mollifiedShellSet μ₀ β₂ t₀ ℏ R ε n m k).indicator fun q ↦ G q.1 q.2
    have hsub : Integrable g volume :=
      (hG_cont.integrable_of_hasCompactSupport hG_cs).indicator
        (measurableSet_mollifiedShellSet μ₀ β₂ t₀ ℏ R ε n m k)
    change Integrable (fun pq ↦ g (cmRelEquiv.symm pq)) volume
    exact (measurePreserving_cmRelEquiv_symm.integrable_comp_emb
      cmRelEquiv.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mpr hsub
  have hslice_eq : ∀ (ε : ℝ) {P : MomSpace}, P ∈ Metric.closedBall (0 : MomSpace) R →
      ((1 / (2 * ε) : ℝ) : ℂ) •
        (∫ q : MomSpace, (mollifiedShellSet μ₀ β₂ t₀ ℏ R ε n m k).indicator (fun p ↦ G p.1 p.2)
          (cmRelEquiv.symm (P, q))) = F ε P := fun ε P hP ↦ by
    have hPnorm : ‖P‖ ≤ R := mem_closedBall_zero_iff.mp hP
    dsimp only [F]; congr 1
    have hmeas_q : MeasurableSet {q : MomSpace |
        |omegaOneEnergyArg μ₀ β₂ t₀ ℏ n m k ((1 / 2 : ℝ) • P + q) ((1 / 2 : ℝ) • P - q)| < ε} :=
      (isOpen_lt (by simp only [omegaOneEnergyArg_def]; fun_prop) continuous_const).measurableSet
    rw [← integral_indicator hmeas_q]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
    have hsum : ((1 / 2 : ℝ) • P + q) + ((1 / 2 : ℝ) • P - q) = P := by module
    by_cases hq : |omegaOneEnergyArg μ₀ β₂ t₀ ℏ n m k ((1 / 2 : ℝ) • P + q)
        ((1 / 2 : ℝ) • P - q)| < ε
    · have hm : cmRelEquiv.symm (P, q) ∈ mollifiedShellSet μ₀ β₂ t₀ ℏ R ε n m k := by
        refine ⟨?_, hq⟩
        change ‖((1 / 2 : ℝ) • P + q) + ((1 / 2 : ℝ) • P - q)‖ ≤ R
        rw [hsum]; exact hPnorm
      dsimp only
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem hq]; rfl
    · have hm : cmRelEquiv.symm (P, q) ∉ mollifiedShellSet μ₀ β₂ t₀ ℏ R ε n m k := fun h ↦ hq h.2
      dsimp only
      rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hq]
  have heq_int : ∀ {ε : ℝ}, 0 < ε →
      (∫ p : MomSpace × MomSpace,
        ((1 / (2 * ε) : ℝ) : ℂ) *
          (mollifiedShellSet μ₀ β₂ t₀ ℏ R ε n m k).indicator
            (fun q ↦ (fLp : MomSpace → ℂ) (q.1 + q.2)) p *
          starRingEnd ℂ ((aLp : MomSpace → ℂ) p.1) *
          starRingEnd ℂ ((bLp : MomSpace → ℂ) p.2)) =
      ∫ P in Metric.closedBall (0 : MomSpace) R, F ε P := by
    intro ε hε
    have ha_ae : (fun p : MomSpace × MomSpace ↦ (aLp : MomSpace → ℂ) p.1) =ᵐ[volume]
        fun p ↦ a p.1 := by
      rw [Measure.volume_eq_prod]
      exact Measure.quasiMeasurePreserving_fst.ae (ha.memLp_of_hasCompactSupport ha_cs).coeFn_toLp
    have hb_ae : (fun p : MomSpace × MomSpace ↦ (bLp : MomSpace → ℂ) p.2) =ᵐ[volume]
        fun p ↦ b p.2 := by
      rw [Measure.volume_eq_prod]
      exact Measure.quasiMeasurePreserving_snd.ae (hb.memLp_of_hasCompactSupport hb_cs).coeFn_toLp
    have hf_ae : (fun p : MomSpace × MomSpace ↦ (fLp : MomSpace → ℂ) (p.1 + p.2)) =ᵐ[volume]
        fun p ↦ f (p.1 + p.2) :=
      QuasiMeasurePreserving.ae quasiMeasurePreserving_add_mom
        (hf.memLp_of_hasCompactSupport hf_cs).coeFn_toLp
    have hcongr1 : (fun p : MomSpace × MomSpace ↦
          ((1 / (2 * ε) : ℝ) : ℂ) *
            (mollifiedShellSet μ₀ β₂ t₀ ℏ R ε n m k).indicator
              (fun q ↦ (fLp : MomSpace → ℂ) (q.1 + q.2)) p *
            starRingEnd ℂ ((aLp : MomSpace → ℂ) p.1) *
            starRingEnd ℂ ((bLp : MomSpace → ℂ) p.2)) =ᵐ[volume]
        fun p ↦ ((1 / (2 * ε) : ℝ) : ℂ) •
          (mollifiedShellSet μ₀ β₂ t₀ ℏ R ε n m k).indicator (fun q ↦ G q.1 q.2) p := by
      filter_upwards [ha_ae, hb_ae, hf_ae] with p hpa hpb hpf
      rw [hpa, hpb, smul_eq_mul]
      by_cases hm : p ∈ mollifiedShellSet μ₀ β₂ t₀ ℏ R ε n m k
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, hpf]; dsimp only [G]; ring
      · simp [Set.indicator_of_notMem hm]
    rw [integral_congr_ae hcongr1, integral_smul]
    have hchg : (∫ p : MomSpace × MomSpace,
          (mollifiedShellSet μ₀ β₂ t₀ ℏ R ε n m k).indicator (fun q ↦ G q.1 q.2) p) =
        ∫ pq : MomSpace × MomSpace,
          (mollifiedShellSet μ₀ β₂ t₀ ℏ R ε n m k).indicator (fun q ↦ G q.1 q.2)
            (cmRelEquiv.symm pq) :=
      (measurePreserving_cmRelEquiv_symm.integral_comp
        cmRelEquiv.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding _).symm
    rw [hchg, Measure.volume_eq_prod, integral_prod _ (hint_prod ε), ← integral_smul,
      ← integral_indicator measurableSet_closedBall]
    refine integral_congr_ae (Filter.Eventually.of_forall fun P ↦ ?_)
    by_cases hP : P ∈ Metric.closedBall (0 : MomSpace) R
    · rw [Set.indicator_of_mem hP]; exact hslice_eq ε hP
    · rw [Set.indicator_of_notMem hP]
      have hzero : ∀ q : MomSpace,
          (mollifiedShellSet μ₀ β₂ t₀ ℏ R ε n m k).indicator (fun p ↦ G p.1 p.2)
            (cmRelEquiv.symm (P, q)) = 0 := fun q ↦ by
        refine Set.indicator_of_notMem (fun h ↦ hP ?_) _
        have hsum : (cmRelEquiv.symm (P, q)).1 + (cmRelEquiv.symm (P, q)).2 = P :=
          congrArg Prod.fst (cmRelEquiv.right_inv (P, q))
        have h1 := h.1; rw [hsum] at h1; exact mem_closedBall_zero_iff.mpr h1
      simp [hzero]
  have htarget : omegaOneModeShellPairing μ₀ β₂ t₀ ℏ n m k G =
      ∫ P in Metric.closedBall (0 : MomSpace) R,
        relativeMomentumShellIntegral μ₀ (splittingShellRadius μ₀ β₂ t₀ ℏ n m k P)
          (fun q ↦ G ((1 / 2 : ℝ) • P + q) ((1 / 2 : ℝ) • P - q)) := by
    have huniv : {P : MomSpace | 0 < splittingShellRadiusSq μ₀ β₂ t₀ ℏ n m k P} = Set.univ :=
      Set.ext fun P ↦ ⟨fun _ ↦ trivial, fun _ ↦ hS_pos P⟩
    rw [omegaOneModeShellPairing_def, huniv, Measure.restrict_univ,
      ← integral_indicator measurableSet_closedBall]
    refine integral_congr_ae (Filter.Eventually.of_forall fun P ↦ ?_)
    by_cases hP : P ∈ Metric.closedBall (0 : MomSpace) R
    · rw [Set.indicator_of_mem hP]
    · rw [Set.indicator_of_notMem hP]
      have hPgt : R < ‖P‖ := not_le.mp (fun hle ↦ hP (mem_closedBall_zero_iff.mpr hle))
      dsimp only
      rw [relativeMomentumShellIntegral_def]
      have hzero : ∀ u : Metric.sphere (0 : MomSpace) 1,
          G ((1 / 2 : ℝ) • P + splittingShellRadius μ₀ β₂ t₀ ℏ n m k P • (u : MomSpace))
            ((1 / 2 : ℝ) • P - splittingShellRadius μ₀ β₂ t₀ ℏ n m k P • (u : MomSpace)) = 0 :=
        fun u ↦ by
          dsimp only [G]
          have hsum : ((1 / 2 : ℝ) • P +
              splittingShellRadius μ₀ β₂ t₀ ℏ n m k P • (u : MomSpace)) +
            ((1 / 2 : ℝ) • P -
              splittingShellRadius μ₀ β₂ t₀ ℏ n m k P • (u : MomSpace)) = P := by module
          rw [hsum, hf_supp P hPgt, mul_zero]
      rw [integral_congr_ae (ae_of_all _ fun u ↦ hzero u), integral_zero, smul_zero]
  rw [htarget]
  refine (Tendsto.congr' (f₁ := fun ε : ℝ ↦ ∫ P in Metric.closedBall (0 : MomSpace) R, F ε P)
    (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact (heq_int hε).symm) ?_)
  let ε₀ : ℝ := splittingShellRadiusSq μ₀ β₂ t₀ ℏ n m k 0 / μ₀
  have hε₀_pos : 0 < ε₀ := div_pos hS0_pos hμ₀
  let S_max : ℝ := R ^ 2 / 4 + |μ₀ * (ℏ * β₂ / t₀) * ((n : ℝ) + (m : ℝ) - (k : ℝ))|
  let M_dom : ℝ := C_G * (volume : Measure MomSpace).real (Metric.ball 0 1) *
    (3 * μ₀ * Real.sqrt (S_max + splittingShellRadiusSq μ₀ β₂ t₀ ℏ n m k 0))
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M_dom) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε _
    have hasm : AEStronglyMeasurable
        (fun P : MomSpace ↦ ((1 / (2 * ε) : ℝ) : ℂ) •
          ∫ q : MomSpace,
            (mollifiedShellSet μ₀ β₂ t₀ ℏ R ε n m k).indicator (fun p ↦ G p.1 p.2)
              (cmRelEquiv.symm (P, q))) (volume.restrict (Metric.closedBall (0 : MomSpace) R)) :=
      ((hint_prod ε).integral_prod_left.aestronglyMeasurable.const_smul
        ((1 / (2 * ε) : ℝ) : ℂ)).restrict
    refine hasm.congr ((ae_restrict_iff' measurableSet_closedBall).mpr ?_)
    exact Filter.Eventually.of_forall fun P hP ↦ hslice_eq ε hP
  · filter_upwards [Ioo_mem_nhdsGT hε₀_pos] with ε ⟨hε_pos, hε_lt⟩
    refine (ae_restrict_iff' measurableSet_closedBall).mpr ?_
    refine Filter.Eventually.of_forall fun P hP ↦ ?_
    have hPnorm : ‖P‖ ≤ R := mem_closedBall_zero_iff.mp hP
    set S := splittingShellRadiusSq μ₀ β₂ t₀ ℏ n m k P
    have hμε_lt : μ₀ * ε < S :=
      lt_of_lt_of_le ((lt_div_iff₀' hμ₀).mp hε_lt) (hS_ge P)
    have hS_minus_pos : 0 < S - μ₀ * ε := sub_pos.mpr hμε_lt
    have hS_plus_pos : 0 < S + μ₀ * ε := by linarith [hS_pos P, mul_pos hμ₀ hε_pos]
    let rPlus := Real.sqrt (S + μ₀ * ε)
    let rMinus := Real.sqrt (S - μ₀ * ε)
    let Q := {q : MomSpace |
      |omegaOneEnergyArg μ₀ β₂ t₀ ℏ n m k ((1 / 2 : ℝ) • P + q) ((1 / 2 : ℝ) • P - q)| < ε}
    have hQ_eq : Q = Metric.ball 0 rPlus \ Metric.closedBall 0 rMinus := by
      ext q
      simp only [Q, Set.mem_ofPred_eq, Set.mem_sdiff, mem_ball_zero_iff,
        mem_closedBall_zero_iff, not_le, omegaOneEnergyArg_cm hμ₀.ne', abs_div,
        abs_of_pos hμ₀, div_lt_iff₀ hμ₀, abs_lt]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
      · rw [← Real.sqrt_sq (norm_nonneg q)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
      · rw [← Real.sqrt_sq (norm_nonneg q)]
        exact Real.sqrt_lt_sqrt hS_minus_pos.le (by linarith)
      · have hsq1 := (sq_lt_sq₀ (norm_nonneg q) (Real.sqrt_nonneg _)).mpr h1
        have hsq2 := (sq_lt_sq₀ (Real.sqrt_nonneg _) (norm_nonneg q)).mpr h2
        rw [Real.sq_sqrt hS_plus_pos.le] at hsq1
        rw [Real.sq_sqrt hS_minus_pos.le] at hsq2
        exact ⟨by linarith, by linarith⟩
    have hvol_Q : (volume : Measure MomSpace).real Q =
        (volume : Measure MomSpace).real (Metric.ball 0 1) * (rPlus ^ 3 - rMinus ^ 3) := by
      rw [hQ_eq, measureReal_def,
        measure_sdiff (Metric.closedBall_subset_ball
          (Real.sqrt_lt_sqrt hS_minus_pos.le (by linarith [mul_pos hμ₀ hε_pos])))
          measurableSet_closedBall.nullMeasurableSet measure_closedBall_lt_top.ne,
        Measure.addHaar_ball volume 0 (Real.sqrt_nonneg _),
        Measure.addHaar_closedBall volume 0 (Real.sqrt_nonneg _),
        finrank_euclideanSpace_fin, ← ENNReal.sub_mul (fun _ _ ↦ measure_ball_lt_top.ne),
        ← ENNReal.ofReal_sub _ (by positivity), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by
          have hle : rMinus ≤ rPlus := Real.sqrt_le_sqrt (by linarith [mul_pos hμ₀ hε_pos])
          have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 3
          linarith)]
      rw [measureReal_def]; ring
    have hQ_fin : (volume : Measure MomSpace) Q < ⊤ := by
      rw [hQ_eq]
      exact lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_ball_lt_top
    have hnorm_F : ‖F ε P‖ ≤ (1 / (2 * ε)) * (C_G * (volume : Measure MomSpace).real Q) := by
      dsimp only [F]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (2 * ε))]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact norm_setIntegral_le_of_norm_le_const hQ_fin fun q _ ↦
        hC_G_bound ((1 / 2 : ℝ) • P + q, (1 / 2 : ℝ) • P - q)
    have hcube_bound : (rPlus ^ 3 - rMinus ^ 3) / (2 * ε) ≤
        3 * μ₀ * Real.sqrt (S_max + splittingShellRadiusSq μ₀ β₂ t₀ ℏ n m k 0) := by
      have hr_le : rMinus ≤ rPlus := Real.sqrt_le_sqrt (by linarith [mul_pos hμ₀ hε_pos])
      have hr_nonneg : 0 ≤ rMinus := Real.sqrt_nonneg _
      have hrp_nonneg : 0 ≤ rPlus := Real.sqrt_nonneg _
      have hsq_diff : rPlus ^ 2 - rMinus ^ 2 = 2 * μ₀ * ε := by
        dsimp only [rPlus, rMinus]
        rw [Real.sq_sqrt hS_plus_pos.le, Real.sq_sqrt hS_minus_pos.le]; ring
      have hpoly : rPlus ^ 3 - rMinus ^ 3 ≤ 3 * rPlus * (rPlus ^ 2 - rMinus ^ 2) := by
        have hfac : rPlus ^ 3 - rMinus ^ 3 =
            (rPlus - rMinus) * (rPlus ^ 2 + rPlus * rMinus + rMinus ^ 2) := by ring
        have hfac2 : 3 * rPlus * (rPlus ^ 2 - rMinus ^ 2) =
            (rPlus - rMinus) * (3 * rPlus * (rPlus + rMinus)) := by ring
        rw [hfac, hfac2]
        refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hr_le)
        nlinarith
      rw [hsq_diff] at hpoly
      have hdiv : (rPlus ^ 3 - rMinus ^ 3) / (2 * ε) ≤ 3 * μ₀ * rPlus := by
        rw [div_le_iff₀ (by positivity : 0 < 2 * ε)]
        linarith
      have hP_sq : ‖P‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg P]
      have hS_le : S ≤ S_max := by
        dsimp only [S, S_max]
        rw [splittingShellRadiusSq_def]
        linarith [neg_le_abs (μ₀ * (ℏ * β₂ / t₀) * ((n : ℝ) + (m : ℝ) - (k : ℝ)))]
      have hμε_le : μ₀ * ε ≤ splittingShellRadiusSq μ₀ β₂ t₀ ℏ n m k 0 :=
        ((lt_div_iff₀' hμ₀).mp hε_lt).le
      have hrp_le : rPlus ≤ Real.sqrt (S_max + splittingShellRadiusSq μ₀ β₂ t₀ ℏ n m k 0) :=
        Real.sqrt_le_sqrt (by linarith)
      exact hdiv.trans (mul_le_mul_of_nonneg_left hrp_le (by positivity))
    calc ‖F ε P‖
        ≤ (1 / (2 * ε)) * (C_G * (volume : Measure MomSpace).real Q) := hnorm_F
      _ = C_G * (volume : Measure MomSpace).real (Metric.ball 0 1) *
            ((rPlus ^ 3 - rMinus ^ 3) / (2 * ε)) := by rw [hvol_Q]; ring
      _ ≤ M_dom := by
          dsimp only [M_dom]
          exact mul_le_mul_of_nonneg_left hcube_bound (mul_nonneg hC_G_nonneg measureReal_nonneg)
  · exact integrableOn_const (C := M_dom) (hs := measure_closedBall_lt_top.ne)
  · refine (ae_restrict_iff' measurableSet_closedBall).mpr ?_
    refine Filter.Eventually.of_forall fun P _ ↦ ?_
    have hg_cont : Continuous fun q : MomSpace ↦ G ((1 / 2 : ℝ) • P + q) ((1 / 2 : ℝ) • P - q) :=
      hG_cont.comp (by fun_prop : Continuous fun q : MomSpace ↦
        ((1 / 2 : ℝ) • P + q, (1 / 2 : ℝ) • P - q))
    exact tendsto_mollified_shell_integral hμ₀ β₂ t₀ ℏ n m k P (hS_pos P) hg_cont

/-- Exact weak convergence of the Fock-space matrix elements of `mollifiedShellSplitting` to the
symmetrized Eq. (20) Dirac-delta pairing `omegaOneModeShellPairing` as the energy-shell width
$\varepsilon \to 0^+$: for $\mu_0, \beta_2, t_0, \hbar, R > 0$, $n + m < k$, and continuous
compactly supported $\varphi_1, \varphi_2, f \in C_c(\mathbb{R}^3)$ with
$\mathrm{supp}(f) \subseteq \overline{B}_R(0)$,
$$\lim_{\varepsilon \to 0^+}
  \langle a^+(\varphi_1|n'\rangle)a^+(\varphi_2|m'\rangle)|0\rangle,\;
  \Omega_{1,\varepsilon}^{(n,m,k)}(f|k'\rangle)\rangle$$
equals the exact bosonic-symmetrized Eq. (20) Dirac-delta surface pairing. -/
theorem tendsto_inner_mollifiedShellSplitting {μ₀ β₂ t₀ ℏ R : ℝ}
    (hμ₀ : 0 < μ₀) (hβ₂ : 0 < β₂) (ht₀ : 0 < t₀) (hℏ : 0 < ℏ) (hR : 0 < R)
    {n m k : ℕ} (hk : n + m < k) (n' m' k' : ℕ)
    {φ₁ φ₂ f : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hφ₁ : Continuous φ₁) (hφ₁_cs : HasCompactSupport φ₁)
    (hφ₂ : Continuous φ₂) (hφ₂_cs : HasCompactSupport φ₂)
    (hf : Continuous f) (hf_cs : HasCompactSupport f)
    (hf_supp : ∀ P : EuclideanSpace ℝ (Fin 3), R < ‖P‖ → f P = 0) :
    let φ₁Lp : MomentumHilbert := (hφ₁.memLp_of_hasCompactSupport hφ₁_cs).toLp φ₁
    let φ₂Lp : MomentumHilbert := (hφ₂.memLp_of_hasCompactSupport hφ₂_cs).toLp φ₂
    let fLp : MomentumHilbert := (hf.memLp_of_hasCompactSupport hf_cs).toLp f
    Tendsto
      (fun ε : ℝ ↦
        ⟪createSector 1 (singleVortexKet φ₁Lp (oscKet n'))
            (createSector 0 (singleVortexKet φ₂Lp (oscKet m')) (symPow 0 0)),
          mollifiedShellSplitting μ₀ β₂ t₀ ℏ R ε n m k (singleVortexKet fLp (oscKet k'))⟫_ℂ)
      (𝓝[>] 0)
      (𝓝 (if k' = k then
        (if n' = n ∧ m' = m then
          omegaOneModeShellPairing μ₀ β₂ t₀ ℏ n m k
            (fun p₁ p₂ ↦ starRingEnd ℂ (φ₁ p₁) * starRingEnd ℂ (φ₂ p₂) * f (p₁ + p₂))
         else 0) +
        (if m' = n ∧ n' = m then
          omegaOneModeShellPairing μ₀ β₂ t₀ ℏ n m k
            (fun p₁ p₂ ↦ starRingEnd ℂ (φ₂ p₁) * starRingEnd ℂ (φ₁ p₂) * f (p₁ + p₂))
         else 0)
       else 0)) := by
  intro φ₁Lp φ₂Lp fLp
  by_cases hk' : k' = k
  · simp only [hk', ↓reduceIte]
    have h1 := tendsto_mollified_pairing_single hμ₀ hβ₂ ht₀ hℏ hR hk
      hφ₁ hφ₁_cs hφ₂ hφ₂_cs hf hf_cs hf_supp
    have h2 := tendsto_mollified_pairing_single hμ₀ hβ₂ ht₀ hℏ hR hk
      hφ₂ hφ₂_cs hφ₁ hφ₁_cs hf hf_cs hf_supp
    have ht1 : Tendsto (fun ε : ℝ ↦ if n' = n ∧ m' = m then
          ∫ p : MomSpace × MomSpace, ((1 / (2 * ε) : ℝ) : ℂ) *
            (mollifiedShellSet μ₀ β₂ t₀ ℏ R ε n m k).indicator
              (fun q ↦ (fLp : MomSpace → ℂ) (q.1 + q.2)) p *
            starRingEnd ℂ ((φ₁Lp : MomSpace → ℂ) p.1) *
            starRingEnd ℂ ((φ₂Lp : MomSpace → ℂ) p.2) else 0)
        (𝓝[>] 0) (𝓝 (if n' = n ∧ m' = m then
          omegaOneModeShellPairing μ₀ β₂ t₀ ℏ n m k
            (fun p₁ p₂ ↦ starRingEnd ℂ (φ₁ p₁) * starRingEnd ℂ (φ₂ p₂) * f (p₁ + p₂))
          else 0)) := by
      split_ifs; exacts [h1, tendsto_const_nhds]
    have ht2 : Tendsto (fun ε : ℝ ↦ if m' = n ∧ n' = m then
          ∫ p : MomSpace × MomSpace, ((1 / (2 * ε) : ℝ) : ℂ) *
            (mollifiedShellSet μ₀ β₂ t₀ ℏ R ε n m k).indicator
              (fun q ↦ (fLp : MomSpace → ℂ) (q.1 + q.2)) p *
            starRingEnd ℂ ((φ₂Lp : MomSpace → ℂ) p.1) *
            starRingEnd ℂ ((φ₁Lp : MomSpace → ℂ) p.2) else 0)
        (𝓝[>] 0) (𝓝 (if m' = n ∧ n' = m then
          omegaOneModeShellPairing μ₀ β₂ t₀ ℏ n m k
            (fun p₁ p₂ ↦ starRingEnd ℂ (φ₂ p₁) * starRingEnd ℂ (φ₁ p₂) * f (p₁ + p₂))
          else 0)) := by
      split_ifs; exacts [h2, tendsto_const_nhds]
    refine (ht1.add ht2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have heq := @inner_createSector_mollifiedShellSplitting μ₀ β₂ t₀ ℏ R ε hμ₀ hε
      n m k n' m' k' φ₁Lp φ₂Lp fLp
    simp only [hk', ↓reduceIte] at heq
    exact heq.symm
  · simp only [hk', ↓reduceIte]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have heq := @inner_createSector_mollifiedShellSplitting μ₀ β₂ t₀ ℏ R ε hμ₀ hε
      n m k n' m' k' φ₁Lp φ₂Lp fLp
    simp only [hk', ↓reduceIte] at heq
    exact heq.symm

/-- Non-triviality (`mollifiedShellSplitting μ₀ β₂ t₀ ℏ R ε n m k ≠ 0`) for every
$\mu_0, \beta_2, t_0, \hbar, R, \varepsilon > 0$ and $n + m < k$. -/
theorem mollifiedShellSplitting_ne_zero {μ₀ β₂ t₀ ℏ R ε : ℝ}
    (hμ₀ : 0 < μ₀) (hβ₂ : 0 < β₂) (ht₀ : 0 < t₀) (hℏ : 0 < ℏ) (hR : 0 < R) (hε : 0 < ε)
    {n m k : ℕ} (hk : n + m < k) :
    mollifiedShellSplitting μ₀ β₂ t₀ ℏ R ε n m k ≠ 0 := by
  let r₀ : ℝ := splittingShellRadius μ₀ β₂ t₀ ℏ n m k 0
  let q₀ : MomSpace := EuclideanSpace.single (0 : Fin 3) r₀
  have hr₀_sq_pos : 0 < splittingShellRadiusSq μ₀ β₂ t₀ ℏ n m k 0 :=
    splittingShellRadiusSq_zero_momentum hμ₀ hβ₂ ht₀ hℏ hk
  have hω_zero : omegaOneEnergyArg μ₀ β₂ t₀ ℏ n m k q₀ (-q₀) = 0 := by
    have hcm := omegaOneEnergyArg_cm hμ₀.ne' β₂ t₀ ℏ n m k 0 q₀
    simp only [smul_zero, zero_add, zero_sub] at hcm
    have hnorm : ‖q₀‖ ^ 2 = splittingShellRadiusSq μ₀ β₂ t₀ ℏ n m k 0 := by
      dsimp only [q₀, r₀]
      rw [PiLp.norm_single, splittingShellRadius_def,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hr₀_sq_pos.le]
    rw [hcm, hnorm, sub_self, zero_div]
  let U : Set (MomSpace × MomSpace) :=
    {p | ‖p.1 + p.2‖ < R ∧ |omegaOneEnergyArg μ₀ β₂ t₀ ℏ n m k p.1 p.2| < ε}
  have hc1 : Continuous (fun p : MomSpace × MomSpace ↦ ‖p.1 + p.2‖) := by fun_prop
  have hc2 : Continuous (fun p : MomSpace × MomSpace ↦
      |omegaOneEnergyArg μ₀ β₂ t₀ ℏ n m k p.1 p.2|) := by
    simp only [omegaOneEnergyArg_def]; fun_prop
  have hU_open : IsOpen U :=
    (isOpen_lt hc1 continuous_const).inter (isOpen_lt hc2 continuous_const)
  have hq₀_mem : (q₀, -q₀) ∈ U := by
    refine ⟨?_, ?_⟩
    · simpa [add_neg_cancel] using hR
    · simpa [hω_zero] using hε
  obtain ⟨δ₀, hδ₀_pos, hball_sub⟩ := Metric.isOpen_iff.mp hU_open (q₀, -q₀) hq₀_mem
  let δ : ℝ := min (δ₀ / 2) (R / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (half_pos hR)
  have hprod_sub : Metric.ball q₀ δ ×ˢ Metric.ball (-q₀) δ ⊆ U := fun p hp ↦ by
    refine hball_sub ?_
    rw [Metric.mem_ball, Prod.dist_eq]
    have h1 : dist p.1 q₀ < δ := hp.1
    have h2 : dist p.2 (-q₀) < δ := hp.2
    have hle : δ ≤ δ₀ / 2 := min_le_left _ _
    exact max_lt (by linarith) (by linarith)
  let φ₁ : MomentumHilbert := momentumBallWavepacket q₀ δ
  let φ₂ : MomentumHilbert := momentumBallWavepacket (-q₀) δ
  let f : MomentumHilbert := momentumBallWavepacket 0 R
  have hbw : ∀ (c : MomSpace) (r : ℝ),
      (momentumBallWavepacket c r : MomSpace → ℂ) =ᵐ[volume]
        (Metric.ball c r).indicator (fun _ ↦ (1 : ℂ)) := fun c r ↦ by
    rw [momentumBallWavepacket_def]; exact MeasureTheory.indicatorConstLp_coeFn
  have hf_ae : (fun p : MomSpace × MomSpace ↦ (f : MomSpace → ℂ) (p.1 + p.2)) =ᵐ[volume]
      fun p ↦ (Metric.ball (0 : MomSpace) R).indicator (fun _ ↦ (1 : ℂ)) (p.1 + p.2) :=
    QuasiMeasurePreserving.ae quasiMeasurePreserving_add_mom (hbw 0 R)
  have hfst : ∀ c : MomSpace, (fun p : MomSpace × MomSpace ↦
        (momentumBallWavepacket c δ : MomSpace → ℂ) p.1) =ᵐ[volume]
      fun p ↦ (Metric.ball c δ).indicator (fun _ ↦ (1 : ℂ)) p.1 := fun c ↦ by
    rw [Measure.volume_eq_prod]
    exact QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst
      (μ := (volume : Measure MomSpace)) (ν := (volume : Measure MomSpace))) (hbw c δ)
  have hsnd : ∀ c : MomSpace, (fun p : MomSpace × MomSpace ↦
        (momentumBallWavepacket c δ : MomSpace → ℂ) p.2) =ᵐ[volume]
      fun p ↦ (Metric.ball c δ).indicator (fun _ ↦ (1 : ℂ)) p.2 := fun c ↦ by
    rw [Measure.volume_eq_prod]
    exact QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd
      (μ := (volume : Measure MomSpace)) (ν := (volume : Measure MomSpace))) (hbw c δ)
  have hint_pair : ∀ c₁ c₂ : MomSpace, Integrable (fun p : MomSpace × MomSpace ↦
        ((1 / (2 * ε) : ℝ) : ℂ) *
          (mollifiedShellSet μ₀ β₂ t₀ ℏ R ε n m k).indicator
            (fun q ↦ (f : MomSpace → ℂ) (q.1 + q.2)) p *
          starRingEnd ℂ ((momentumBallWavepacket c₁ δ : MomSpace → ℂ) p.1) *
          starRingEnd ℂ ((momentumBallWavepacket c₂ δ : MomSpace → ℂ) p.2)) volume := by
    intro c₁ c₂
    have hint0 : Integrable (fun p : MomSpace × MomSpace ↦
        ⟪(prodMomLp (momentumBallWavepacket c₁ δ) (momentumBallWavepacket c₂ δ) :
            MomSpace × MomSpace → ℂ) p,
          (mollifiedModeShellOp μ₀ β₂ t₀ ℏ R ε n m k f :
            MomSpace × MomSpace → ℂ) p⟫_ℂ) volume := L2.integrable_inner _ _
    refine hint0.congr ?_
    filter_upwards [coeFn_prodMomLp (momentumBallWavepacket c₁ δ)
      (momentumBallWavepacket c₂ δ), coeFn_mollifiedModeShellOp hμ₀ hε n m k f] with p hp1 hp2
    rw [hp1, hp2]; simp only [RCLike.inner_apply, map_mul]; ring
  have hre_nonneg_term : ∀ c₁ c₂ : MomSpace,
        0 ≤ (∫ p : MomSpace × MomSpace,
          ((1 / (2 * ε) : ℝ) : ℂ) *
            (mollifiedShellSet μ₀ β₂ t₀ ℏ R ε n m k).indicator
              (fun q ↦ (f : MomSpace → ℂ) (q.1 + q.2)) p *
            starRingEnd ℂ ((momentumBallWavepacket c₁ δ : MomSpace → ℂ) p.1) *
            starRingEnd ℂ ((momentumBallWavepacket c₂ δ : MomSpace → ℂ) p.2)).re := by
    intro c₁ c₂
    rw [← Complex.reCLM_apply,
      ← ContinuousLinearMap.integral_comp_comm Complex.reCLM (hint_pair c₁ c₂)]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hf_ae, hfst c₁, hsnd c₂] with p hfp h1p h2p
    rw [Complex.reCLM_apply, h1p, h2p]
    by_cases hm : p ∈ mollifiedShellSet μ₀ β₂ t₀ ℏ R ε n m k
    · rw [Set.indicator_of_mem hm, hfp]
      by_cases hf0 : p.1 + p.2 ∈ Metric.ball (0 : MomSpace) R
      · by_cases hb1 : p.1 ∈ Metric.ball c₁ δ
        · by_cases hb2 : p.2 ∈ Metric.ball c₂ δ
          · simp only [Set.indicator_of_mem hf0, Set.indicator_of_mem hb1,
              Set.indicator_of_mem hb2, map_one, mul_one, Complex.ofReal_re]
            positivity
          · simp [Set.indicator_of_notMem hb2]
        · simp [Set.indicator_of_notMem hb1]
      · simp [Set.indicator_of_notMem hf0]
    · simp [Set.indicator_of_notMem hm]
  have hmain_pos : 0 < (∫ p : MomSpace × MomSpace,
        ((1 / (2 * ε) : ℝ) : ℂ) *
          (mollifiedShellSet μ₀ β₂ t₀ ℏ R ε n m k).indicator
            (fun q ↦ (f : MomSpace → ℂ) (q.1 + q.2)) p *
          starRingEnd ℂ ((φ₁ : MomSpace → ℂ) p.1) *
          starRingEnd ℂ ((φ₂ : MomSpace → ℂ) p.2)).re := by
    have hint_c := hint_pair q₀ (-q₀)
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_c]
    let B : Set (MomSpace × MomSpace) := Metric.ball q₀ δ ×ˢ Metric.ball (-q₀) δ
    have hB_meas : MeasurableSet B := measurableSet_ball.prod measurableSet_ball
    have hB_fin : (volume : Measure (MomSpace × MomSpace)) B < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_ball_lt_top measure_ball_lt_top
    have hB_pos : 0 < (volume : Measure (MomSpace × MomSpace)).real B := by
      rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul]
      exact mul_pos
        (ENNReal.toReal_pos (Metric.measure_ball_pos volume q₀ hδ_pos).ne' measure_ball_lt_top.ne)
        (ENNReal.toReal_pos (Metric.measure_ball_pos volume (-q₀) hδ_pos).ne'
          measure_ball_lt_top.ne)
    have hlow_int : Integrable (B.indicator (fun _ : MomSpace × MomSpace ↦ 1 / (2 * ε))) volume :=
      (integrableOn_const (C := 1 / (2 * ε)) (hs := hB_fin.ne)).integrable_indicator hB_meas
    have hre_int : Integrable (fun p : MomSpace × MomSpace ↦
        Complex.reCLM (((1 / (2 * ε) : ℝ) : ℂ) *
          (mollifiedShellSet μ₀ β₂ t₀ ℏ R ε n m k).indicator
            (fun q ↦ (f : MomSpace → ℂ) (q.1 + q.2)) p *
          starRingEnd ℂ ((φ₁ : MomSpace → ℂ) p.1) *
          starRingEnd ℂ ((φ₂ : MomSpace → ℂ) p.2))) volume :=
      Complex.reCLM.integrable_comp hint_c
    have h1_ae := hfst q₀
    have h2_ae := hsnd (-q₀)
    have hle_ae : B.indicator (fun _ : MomSpace × MomSpace ↦ 1 / (2 * ε)) ≤ᵐ[volume]
        fun p ↦ Complex.reCLM (((1 / (2 * ε) : ℝ) : ℂ) *
          (mollifiedShellSet μ₀ β₂ t₀ ℏ R ε n m k).indicator
            (fun q ↦ (f : MomSpace → ℂ) (q.1 + q.2)) p *
          starRingEnd ℂ ((φ₁ : MomSpace → ℂ) p.1) *
          starRingEnd ℂ ((φ₂ : MomSpace → ℂ) p.2)) := by
      filter_upwards [hf_ae, h1_ae, h2_ae] with p hfp h1p h2p
      rw [Complex.reCLM_apply, h1p, h2p]
      by_cases hpB : p ∈ B
      · have hpU : p ∈ U := hprod_sub hpB
        have hm : p ∈ mollifiedShellSet μ₀ β₂ t₀ ℏ R ε n m k := ⟨hpU.1.le, hpU.2⟩
        have hfmem : p.1 + p.2 ∈ Metric.ball (0 : MomSpace) R :=
          mem_ball_zero_iff.mpr hpU.1
        rw [Set.indicator_of_mem hpB, Set.indicator_of_mem hm, hfp,
          Set.indicator_of_mem hfmem, Set.indicator_of_mem hpB.1, Set.indicator_of_mem hpB.2]
        simp
      · rw [Set.indicator_of_notMem hpB]
        by_cases hm : p ∈ mollifiedShellSet μ₀ β₂ t₀ ℏ R ε n m k
        · rw [Set.indicator_of_mem hm, hfp]
          by_cases hf0 : p.1 + p.2 ∈ Metric.ball (0 : MomSpace) R
          · by_cases hb1 : p.1 ∈ Metric.ball q₀ δ
            · by_cases hb2 : p.2 ∈ Metric.ball (-q₀) δ
              · exact absurd ⟨hb1, hb2⟩ hpB
              · simp [Set.indicator_of_notMem hb2]
            · simp [Set.indicator_of_notMem hb1]
          · simp [Set.indicator_of_notMem hf0]
        · simp [Set.indicator_of_notMem hm]
    have hmono := integral_mono_ae hlow_int hre_int hle_ae
    rw [integral_indicator hB_meas, setIntegral_const, smul_eq_mul] at hmono
    exact lt_of_lt_of_le (mul_pos hB_pos (by positivity)) hmono
  intro hzero
  have hinner := @inner_createSector_mollifiedShellSplitting μ₀ β₂ t₀ ℏ R ε hμ₀ hε
    n m k n m k φ₁ φ₂ f
  rw [hzero, zero_apply, inner_zero_right] at hinner
  simp only [↓reduceIte, true_and] at hinner
  have hre0 : (0 : ℝ) = ((∫ p : MomSpace × MomSpace,
        ((1 / (2 * ε) : ℝ) : ℂ) *
          (mollifiedShellSet μ₀ β₂ t₀ ℏ R ε n m k).indicator
            (fun q ↦ (f : MomSpace → ℂ) (q.1 + q.2)) p *
          starRingEnd ℂ ((φ₁ : MomSpace → ℂ) p.1) *
          starRingEnd ℂ ((φ₂ : MomSpace → ℂ) p.2)) +
      if m = n ∧ n = m then
        ∫ p : MomSpace × MomSpace,
          ((1 / (2 * ε) : ℝ) : ℂ) *
            (mollifiedShellSet μ₀ β₂ t₀ ℏ R ε n m k).indicator
              (fun q ↦ (f : MomSpace → ℂ) (q.1 + q.2)) p *
            starRingEnd ℂ ((φ₂ : MomSpace → ℂ) p.1) *
            starRingEnd ℂ ((φ₁ : MomSpace → ℂ) p.2)
      else 0).re := congrArg Complex.re hinner
  rw [Complex.add_re] at hre0
  have hsecond : 0 ≤ (if m = n ∧ n = m then
      ∫ p : MomSpace × MomSpace,
        ((1 / (2 * ε) : ℝ) : ℂ) *
          (mollifiedShellSet μ₀ β₂ t₀ ℏ R ε n m k).indicator
            (fun q ↦ (f : MomSpace → ℂ) (q.1 + q.2)) p *
          starRingEnd ℂ ((φ₂ : MomSpace → ℂ) p.1) *
          starRingEnd ℂ ((φ₁ : MomSpace → ℂ) p.2)
      else 0).re := by
    split_ifs
    · exact hre_nonneg_term (-q₀) q₀
    · simp
  linarith

private lemma isDensityState_inv_trace_smul_aux {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ρ : OperatorIdeal.TraceClassEnd H}
    (hpos : OperatorIdeal.IsTraceClassPositive ρ)
    (htr : 0 < (TauCeti.traceClassTraceCLM ℂ H ρ).re) :
    OperatorIdeal.IsDensityState
      ((((TauCeti.traceClassTraceCLM ℂ H ρ).re)⁻¹ : ℂ) • ρ) := by
  have him : (TauCeti.traceClassTraceCLM ℂ H ρ).im = 0 :=
    (Complex.nonneg_iff.mp hpos.traceClassTraceCLM_nonneg).2.symm
  rw [OperatorIdeal.isDensityState_iff]
  refine ⟨?_, ?_⟩
  · rw [← Complex.ofReal_inv]
    let c : ℝ := ((TauCeti.traceClassTraceCLM ℂ H ρ).re)⁻¹
    rw [show (c : ℂ) • ρ = c • ρ from IsScalarTower.algebraMap_smul ℂ c ρ]
    exact hpos.smul_of_nonneg (inv_nonneg.mpr htr.le)
  · have htr_eq : TauCeti.traceClassTraceCLM ℂ H ρ =
        ((TauCeti.traceClassTraceCLM ℂ H ρ).re : ℂ) :=
      Complex.ext rfl him
    rw [map_smul, smul_eq_mul, htr_eq, ← Complex.ofReal_inv]
    simp only [Complex.ofReal_re, ← Complex.ofReal_mul, inv_mul_cancel₀ htr.ne',
      Complex.ofReal_one]

/-- Non-degenerate instantiation of `canonicalTurbulentDensityMatrix` (Eq. (26)) directly with the
genuine mollified Eq. (20) energy-shell splitting operator
`mollifiedShellSplitting 1 1 1 1 R ε 0 0 1` for any cutoff $R > 0$ and shell width
$\varepsilon > 0$. -/
theorem mollifiedTurbulentDensityMatrix_witness {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ f : (singleVortexHamiltonian 1 1 1 1).domain,
      ‖(f : SingleVortexHilbert)‖ = 1 ∧
      let S := mollifiedShellSplitting 1 1 1 1 R ε 0 0 1
      let ρ := canonicalTurbulentDensityMatrix 1 1 1 1 1 1 S 1 1 f
      S ≠ 0 ∧
      OperatorIdeal.IsTraceClassPositive ρ ∧
      OperatorIdeal.traceClassAdjointLIE ρ = ρ ∧
      0 < (TauCeti.traceClassTraceCLM ℂ VortexFockSpace ρ).re ∧
      ρ ≠ 0 ∧
      OperatorIdeal.IsDensityState
        ((((TauCeti.traceClassTraceCLM ℂ VortexFockSpace ρ).re)⁻¹ : ℂ) • ρ) := by
  let f : (singleVortexHamiltonian 1 1 1 1).domain :=
    Classical.choose canonicalTurbulentDensityMatrix_nondegenerate_witness
  have hf_norm : ‖(f : SingleVortexHilbert)‖ = 1 :=
    (Classical.choose_spec (Classical.choose_spec
      canonicalTurbulentDensityMatrix_nondegenerate_witness)).1
  refine ⟨f, hf_norm, ?_⟩
  let S := mollifiedShellSplitting 1 1 1 1 R ε 0 0 1
  let ρ := canonicalTurbulentDensityMatrix 1 1 1 1 1 1 S 1 1 f
  have hS_ne : S ≠ 0 :=
    mollifiedShellSplitting_ne_zero one_pos one_pos one_pos one_pos hR hε (by omega)
  have hpos : OperatorIdeal.IsTraceClassPositive ρ :=
    isTraceClassPositive_canonicalTurbulentDensityMatrix
      one_pos one_pos one_pos one_pos 1 S 1 1 f hf_norm
  have hadj : OperatorIdeal.traceClassAdjointLIE ρ = ρ :=
    adjoint_canonicalTurbulentDensityMatrix
      one_pos one_pos one_pos one_pos 1 S 1 1 f hf_norm
  have htr : 0 < (TauCeti.traceClassTraceCLM ℂ VortexFockSpace ρ).re :=
    traceClassTraceCLM_canonicalTurbulentDensityMatrix_pos
      one_pos one_pos one_pos one_pos 1 S one_pos 1 f hf_norm
  have hne : ρ ≠ 0 := by
    intro h0
    have htr0 : (TauCeti.traceClassTraceCLM ℂ VortexFockSpace ρ).re = 0 :=
      (congrArg (fun x ↦ (TauCeti.traceClassTraceCLM ℂ VortexFockSpace x).re) h0).trans
        (by rw [map_zero, Complex.zero_re])
    exact absurd htr0 htr.ne'
  exact ⟨hS_ne, hpos, hadj, htr, hne, isDensityState_inv_trace_smul_aux hpos htr⟩

end WeakConvergenceAndWitness

end Papers.arxiv_2303_05908

end
