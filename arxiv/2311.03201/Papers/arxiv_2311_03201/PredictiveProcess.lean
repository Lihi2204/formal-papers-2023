module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Zhang, "Spatial Process Approximations:
   Assessing Their Necessity", arXiv:2311.03201 (v1), https://arxiv.org/abs/2311.03201. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03201.KarhunenLoeve

import PaperLib.Analysis.IntegralEquation.Compact
import PaperLib.Analysis.IntegralEquation.HilbertSchmidt
import PaperLib.Analysis.OperatorIdeal.HilbertSchmidtTrace
import PaperLib.Analysis.PositiveDefinite.MercerTrace
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.MinMax

/-!
# Predictive Process Karhunen–Loève Spectrum and Eigenvalue Dominance

This module formalizes the predictive process $Y_n^*(s) = \Pi[Y(s) \mid H_n]$, its continuous
covariance kernel $K_n^*(s, x)$, its finite-rank integral operator $T_{K_n^*} = S P_{H_n} S^*$,
and Appendix Lemma 2 ($\lambda_{n,i}^* \le \lambda_i$) from `arXiv:2311.03201v1`
(`JRSSB.tex`, Section 4 & Appendix):

1. **Predictive covariance kernel & integral operator (`predictiveCovKernel`,
   `predictiveKernelIntegralOp`, `predictiveKlEigenvalue`, `predictiveKernelIntegralOp_eq_comp`,
   `predictiveKlEigenvalue_eq_zero_of_ge`)**: defines $K_n^*(x, y) = E[Y_n^*(x) Y_n^*(y)]$, proves
   $T_{K_n^*} = S \circL \iota_{H_n} \circL P_{H_n} \circL S^*$, and shows $\lambda_{n,i}^* = 0$
   for all $i \ge n$.
2. **Appendix Lemma 2 (`predictiveKlEigenvalue_le_klEigenvalue`)**: proves
   $\lambda_{n,i}^* \le \lambda_i$ for all $i \in \mathbb{N}$ via quadratic-form comparison and
   the min-max singular value theorem.
3. **Orthogonal projection split and trace identity (`optimality_B_projection_split`,
   `sum_predictiveKlEigenvalue_eq`)**: proves
   $\int_D E(Y(s) - \Pi[Y(s) \mid W])^2\,ds = \int_D E(Y(s) - Y_n^*(s))^2\,ds +
   \int_D E(Y_n^*(s) - \Pi[Y_n^*(s) \mid W])^2\,ds$ for every $W \le H_n$, and
   $\sum_{i=0}^{n-1} \lambda_{n,i}^* = \int_D E[Y_n^*(s)^2]\,ds$.

## Main declarations

* `CenteredSpatialProcess.predictiveCovKernel`,
  `CenteredSpatialProcess.predictiveKernelIntegralOp`,
  `CenteredSpatialProcess.predictiveKlEigenvalue`: continuous covariance and KL eigenvalues of
  $Y_n^*(s) = \Pi[Y(s) \mid H_n]$.
* `CenteredSpatialProcess.predictiveKernelIntegralOp_eq_comp`,
  `CenteredSpatialProcess.predictiveKlEigenvalue_eq_zero_of_ge`: finite-rank operator factorization
  and vanishing for $i \ge n$.
* `CenteredSpatialProcess.predictiveKlEigenvalue_le_klEigenvalue`: Appendix Lemma 2
  ($\lambda_{n,i}^* \le \lambda_i$).
* `CenteredSpatialProcess.optimality_B_projection_split`,
  `CenteredSpatialProcess.sum_predictiveKlEigenvalue_eq`: orthogonal decomposition and trace
  identity for Optimality B.

## Source correspondence

* Formalized version: `arXiv:2311.03201v1` (`JRSSB.tex`).
* Section 4, Equation (`\label{Optim-B}`, lines 287–295): `predictiveCovKernel`,
  `predictiveKernelIntegralOp`, `predictiveKlEigenvalue`, `predictiveKlEigenvalue_eq_zero_of_ge`.
* Appendix, proof of Theorem 3 (`\label{Thm-Optm-B}`, lines 325–330):
  `optimality_B_projection_split`, `sum_predictiveKlEigenvalue_eq`.
* Appendix, Lemma 2 (lines 384–388): `predictiveKlEigenvalue_le_klEigenvalue`.

-/

@[expose] public section

open MeasureTheory Finset Filter Topology
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2311_03201

private lemma hilbertBasis_tsum_inner_sq_pred {ι : Type*} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : HilbertBasis ι ℝ E) (x : E) :
    Summable (fun i : ι ↦ ⟪b i, x⟫_ℝ ^ 2) ∧ ∑' i : ι, ⟪b i, x⟫_ℝ ^ 2 = ‖x‖ ^ 2 := by
  have hsumm := b.summable_inner_mul_inner x x
  have htsum := b.tsum_inner_mul_inner x x
  have heq : (fun i : ι ↦ ⟪x, b i⟫_ℝ * ⟪b i, x⟫_ℝ) = fun i : ι ↦ ⟪b i, x⟫_ℝ ^ 2 := by
    ext i
    rw [real_inner_comm x (b i), sq]
  rw [heq] at hsumm htsum
  rw [real_inner_self_eq_norm_sq] at htsum
  exact ⟨hsumm, htsum⟩

private lemma orthonormalBasis_sum_inner_sq_pred {ι : Type*} [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (b : OrthonormalBasis ι ℝ E) (x : E) :
    ∑ i : ι, ⟪b i, x⟫_ℝ ^ 2 = ‖x‖ ^ 2 := by
  simpa using (hilbertBasis_tsum_inner_sq_pred b.toHilbertBasis x).2

private lemma eq_starProjection_of_mem_of_inner_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U : Submodule ℝ E) [U.HasOrthogonalProjection] {x y : E}
    (hy : y ∈ U) (hinner : ∀ w ∈ U, ⟪y, w⟫_ℝ = ⟪x, w⟫_ℝ) :
    y = U.starProjection x := by
  have horth : x - y ∈ Uᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [inner_sub_right, real_inner_comm x w, real_inner_comm y w, hinner w hw, sub_self]
  have hsub : y - U.starProjection x ∈ U ⊓ Uᗮ := by
    refine ⟨Submodule.sub_mem U hy (U.starProjection_apply_mem x), ?_⟩
    have hdiff : y - U.starProjection x = (x - U.starProjection x) - (x - y) := by abel
    rw [hdiff]
    exact Submodule.sub_mem Uᗮ (U.sub_starProjection_mem_orthogonal x) horth
  rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot, sub_eq_zero] at hsub
  exact hsub

private lemma inner_starProjection_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U : Submodule ℝ E) [U.HasOrthogonalProjection] (x : E) :
    ⟪x, U.starProjection x⟫_ℝ = ‖U.starProjection x‖ ^ 2 := by
  have horth := Submodule.inner_right_of_mem_orthogonal
    (Submodule.sub_starProjection_mem_orthogonal (K := U) x)
    (Submodule.le_orthogonal_orthogonal (K := U) (U.starProjection_apply_mem x))
  rw [inner_sub_left, sub_eq_zero] at horth
  rw [horth, real_inner_self_eq_norm_sq]

private lemma orthonormal_finset_sum_inner_apply {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v : ι → E} (hv : Orthonormal ℝ v) {T : Finset ι}
    (coeff : T → ℝ) (A : E →L[ℝ] E) (mu : ι → ℝ) (hAe : ∀ j : ι, A (v j) = mu j • v j) :
    ⟪∑ j : T, coeff j • v j.1, A (∑ j : T, coeff j • v j.1)⟫_ℝ =
      ∑ j : T, mu j.1 * coeff j ^ 2 := by
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, conj_trivial]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · rw [hAe j.1, inner_smul_right, real_inner_self_eq_norm_sq, hv.1 j.1]
    ring
  · intro l _ hlj
    have hval : l.1 ≠ j.1 := fun h ↦ hlj (Subtype.ext h)
    rw [hAe j.1, inner_smul_right, hv.inner_eq_zero hval, mul_zero, mul_zero]
  · intro hj_not
    exact (hj_not (Finset.mem_univ j)).elim

namespace CenteredSpatialProcess

variable {d : ℕ} {Ω : Type*} [MeasureSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (proc : CenteredSpatialProcess d Ω P)

private noncomputable def sampleSubspaceHilbert {n : ℕ} (s : Fin n → proc.domain) :
    Submodule ℝ proc.processHilbertSpace :=
  (proc.sampleSubspace s).comap proc.processHilbertSpace.subtype

private lemma finiteDimensional_sampleSubspaceHilbert {n : ℕ} (s : Fin n → proc.domain) :
    FiniteDimensional ℝ (proc.sampleSubspaceHilbert s) := by
  have hle : (proc.sampleSubspaceHilbert s).map proc.processHilbertSpace.subtype ≤
      proc.sampleSubspace s :=
    Submodule.map_comap_le _ _
  have hfin_map : FiniteDimensional ℝ
      ((proc.sampleSubspaceHilbert s).map proc.processHilbertSpace.subtype) :=
    Submodule.finiteDimensional_of_le hle
  exact LinearEquiv.finiteDimensional
    (Submodule.equivMapOfInjective proc.processHilbertSpace.subtype
      (fun _ _ h ↦ Subtype.ext h) (proc.sampleSubspaceHilbert s)).symm

private lemma completeSpace_sampleSubspaceHilbert {n : ℕ} (s : Fin n → proc.domain) :
    CompleteSpace (proc.sampleSubspaceHilbert s) := by
  let inst := proc.finiteDimensional_sampleSubspaceHilbert s
  exact FiniteDimensional.completeSpace ℝ (proc.sampleSubspaceHilbert s)


/-- Continuous covariance function $K_n^*(x, y) = E[Y_n^*(x) Y_n^*(y)] = \langle Y_n^*(x),
Y_n^*(y) \rangle_{L^2(P)}$ of the predictive process $Y_n^*$. -/
noncomputable def predictiveCovKernel {n : ℕ} (s : Fin n → proc.domain) :
    C(proc.domain × proc.domain, ℝ) :=
  ⟨fun p : proc.domain × proc.domain ↦
      ⟪proc.predictiveProcess s p.1, proc.predictiveProcess s p.2⟫_ℝ,
    (((proc.sampleSubspace s).starProjection.continuous.comp
        proc.continuous_field_subtype).comp continuous_fst).inner
      (((proc.sampleSubspace s).starProjection.continuous.comp
        proc.continuous_field_subtype).comp continuous_snd)⟩

/-- Unfolding equation for `CenteredSpatialProcess.predictiveCovKernel`. -/
theorem predictiveCovKernel_def {n : ℕ} (s : Fin n → proc.domain) (x y : proc.domain) :
    proc.predictiveCovKernel s (x, y) =
      ⟪proc.predictiveProcess s x, proc.predictiveProcess s y⟫_ℝ := rfl

/-- Hilbert–Schmidt integral operator $T_{K_n^*} : L^2(D) \toL[\mathbb{R}] L^2(D)$ associated
with the predictive process covariance kernel $K_n^*$. -/
noncomputable def predictiveKernelIntegralOp {n : ℕ} (s : Fin n → proc.domain) :
    Lp ℝ 2 proc.domainMeasure →L[ℝ] Lp ℝ 2 proc.domainMeasure :=
  hilbertSchmidtIntegralCLM
    ((proc.predictiveCovKernel s).toLp 2 (proc.domainMeasure.prod proc.domainMeasure) ℝ)

/-- Nonincreasing Karhunen–Loève eigenvalues $\lambda_{n,0}^* \ge \lambda_{n,1}^* \ge \dots \ge 0$
of the predictive process $Y_n^*(s)$ (Equation (`\label{Optim-B}`) of `arXiv:2311.03201v1`). -/
noncomputable def predictiveKlEigenvalue {n : ℕ} (s : Fin n → proc.domain) (i : ℕ) : ℝ :=
  ((proc.predictiveKernelIntegralOp s).singularValue i : ℝ)

/-- Unfolding equation for `CenteredSpatialProcess.predictiveKlEigenvalue`. -/
theorem predictiveKlEigenvalue_def {n : ℕ} (s : Fin n → proc.domain) (i : ℕ) :
    proc.predictiveKlEigenvalue s i =
      ((proc.predictiveKernelIntegralOp s).singularValue i : ℝ) := rfl

/-- Nonnegativity of `proc.predictiveKlEigenvalue s i`. -/
theorem predictiveKlEigenvalue_nonneg {n : ℕ} (s : Fin n → proc.domain) (i : ℕ) :
    0 ≤ proc.predictiveKlEigenvalue s i :=
  NNReal.coe_nonneg _

/-- Antitonicity of `proc.predictiveKlEigenvalue s`. -/
theorem predictiveKlEigenvalue_antitone {n : ℕ} (s : Fin n → proc.domain) :
    Antitone (proc.predictiveKlEigenvalue s) := fun _ _ hij ↦
  NNReal.coe_le_coe.mpr ((proc.predictiveKernelIntegralOp s).antitone_singularValue hij)

/-- Factorization $T_{K_n^*} = S \circL \iota_{H_n} \circL P_{H_n} \circL S^*$ where $P_{H_n} : H
\toL[\mathbb{R}] H_n$ is the orthogonal projection onto $H_n \le H$. -/
theorem predictiveKernelIntegralOp_eq_comp {n : ℕ} (s : Fin n → proc.domain) :
    let Hn : Submodule ℝ proc.processHilbertSpace :=
      (proc.sampleSubspace s).comap proc.processHilbertSpace.subtype
    have : FiniteDimensional ℝ Hn := by
      have hle : Hn.map proc.processHilbertSpace.subtype ≤ proc.sampleSubspace s :=
        Submodule.map_comap_le _ _
      have : FiniteDimensional ℝ (Hn.map proc.processHilbertSpace.subtype) :=
        Submodule.finiteDimensional_of_le hle
      exact LinearEquiv.finiteDimensional
        (Submodule.equivMapOfInjective proc.processHilbertSpace.subtype
          (fun _ _ h ↦ Subtype.ext h) Hn).symm
    have : CompleteSpace Hn := FiniteDimensional.completeSpace ℝ Hn
    proc.predictiveKernelIntegralOp s =
      proc.analysisOp.comp
        (Hn.subtypeL.comp (Hn.orthogonalProjectionOnto.comp proc.analysisOp.adjoint)) := by
  let Hn : Submodule ℝ proc.processHilbertSpace := proc.sampleSubspaceHilbert s
  have hfin_Hn : FiniteDimensional ℝ Hn := proc.finiteDimensional_sampleSubspaceHilbert s
  have hcomp_Hn : CompleteSpace Hn := proc.completeSpace_sampleSubspaceHilbert s
  ext g
  set K_Lp := (proc.predictiveCovKernel s).toLp 2 (proc.domainMeasure.prod proc.domainMeasure) ℝ
  have hK_prod : ∀ᵐ x ∂proc.domainMeasure, ∀ᵐ y ∂proc.domainMeasure,
      K_Lp (x, y) = proc.predictiveCovKernel s (x, y) :=
    Measure.ae_ae_of_ae_prod
      ((proc.predictiveCovKernel s).coeFn_toLp (p := 2)
        (μ := proc.domainMeasure.prod proc.domainMeasure) (𝕜 := ℝ))
  let v : proc.processHilbertSpace :=
    Hn.subtypeL (Hn.orthogonalProjectionOnto (proc.analysisOp.adjoint g))
  filter_upwards [coeFn_hilbertSchmidtIntegralCLM K_Lp g,
    (proc.analysisContMap v).coeFn_toLp (p := 2) (μ := proc.domainMeasure) (𝕜 := ℝ),
    hK_prod] with x hTK hv hK
  change (hilbertSchmidtIntegralCLM K_Lp g) x =
    ((proc.analysisContMap v).toLp 2 proc.domainMeasure ℝ) x
  rw [hTK, hv]
  rw [proc.analysisContMap_apply]
  have hproj_eq : (v : Lp ℝ 2 P) =
      (proc.sampleSubspace s).starProjection (proc.analysisOp.adjoint g : Lp ℝ 2 P) := by
    have hv_mem : (v : Lp ℝ 2 P) ∈ proc.sampleSubspace s :=
      (Hn.orthogonalProjectionOnto (proc.analysisOp.adjoint g)).2
    refine eq_starProjection_of_mem_of_inner_eq (proc.sampleSubspace s) hv_mem fun w hw ↦ ?_
    let wH : proc.processHilbertSpace := ⟨w, proc.sampleSubspace_le_processHilbertSpace s hw⟩
    have horth := Submodule.inner_right_of_mem_orthogonal
      (Submodule.sub_starProjection_mem_orthogonal (K := Hn) (proc.analysisOp.adjoint g))
      (Submodule.le_orthogonal_orthogonal (K := Hn) (show wH ∈ Hn from hw))
    have hsub : ⟪(proc.analysisOp.adjoint g : Lp ℝ 2 P) - (v : Lp ℝ 2 P), w⟫_ℝ = 0 := by
      change ⟪proc.analysisOp.adjoint g - v, wH⟫_ℝ = 0
      exact horth
    rw [inner_sub_left, sub_eq_zero] at hsub
    exact hsub.symm
  have hinner_v : ⟪proc.field x, (v : Lp ℝ 2 P)⟫_ℝ =
      ∫ y : proc.domain, proc.predictiveCovKernel s (x, y) * g y ∂proc.domainMeasure := by
    rw [hproj_eq]
    have hsymm_proj : ⟪proc.field x,
        (proc.sampleSubspace s).starProjection (proc.analysisOp.adjoint g : Lp ℝ 2 P)⟫_ℝ =
        ⟪proc.predictiveProcess s x, (proc.analysisOp.adjoint g : Lp ℝ 2 P)⟫_ℝ := by
      rw [proc.predictiveProcess_def, Submodule.inner_starProjection_left_eq_right]
    rw [hsymm_proj]
    let px : proc.processHilbertSpace :=
      ⟨proc.predictiveProcess s x,
        proc.sampleSubspace_le_processHilbertSpace s
          (proc.predictiveProcess_mem_sampleSubspace s x)⟩
    have hadj : ⟪px, proc.analysisOp.adjoint g⟫_ℝ = ⟪proc.analysisOp px, g⟫_ℝ :=
      ContinuousLinearMap.adjoint_inner_right proc.analysisOp px g
    change ⟪px, proc.analysisOp.adjoint g⟫_ℝ = _
    rw [hadj, L2.inner_def]
    change ∫ y : proc.domain,
        ⟪((proc.analysisContMap px).toLp 2 proc.domainMeasure ℝ) y, g y⟫_ℝ
          ∂proc.domainMeasure = _
    refine integral_congr_ae ?_
    filter_upwards [(proc.analysisContMap px).coeFn_toLp (p := 2)
      (μ := proc.domainMeasure) (𝕜 := ℝ)] with y hy
    rw [hy, RCLike.inner_apply, conj_trivial, mul_comm,
      proc.analysisContMap_apply, proc.predictiveCovKernel_def]
    congr 1
    change ⟪proc.field y, proc.predictiveProcess s x⟫_ℝ =
      ⟪proc.predictiveProcess s x, proc.predictiveProcess s y⟫_ℝ
    rw [real_inner_comm, proc.predictiveProcess_def,
      Submodule.inner_starProjection_left_eq_right, proc.predictiveProcess_def,
      Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr ((proc.sampleSubspace s).starProjection_apply_mem _)]
  rw [hinner_v]
  refine integral_congr_ae ?_
  filter_upwards [hK] with y hy
  rw [hy]

/-- For every $i \ge n$, the predictive process KL eigenvalue vanishes: $\lambda_{n,i}^* = 0$. -/
theorem predictiveKlEigenvalue_eq_zero_of_ge {n : ℕ} (s : Fin n → proc.domain) {i : ℕ}
    (hi : n ≤ i) :
    proc.predictiveKlEigenvalue s i = 0 := by
  classical
  rw [proc.predictiveKlEigenvalue_def, proc.predictiveKernelIntegralOp_eq_comp]
  norm_cast
  refine ContinuousLinearMap.singularValue_eq_zero_of_rank_le ?_
  let Hn : Submodule ℝ proc.processHilbertSpace := proc.sampleSubspaceHilbert s
  have hfin_Hn : FiniteDimensional ℝ Hn := proc.finiteDimensional_sampleSubspaceHilbert s
  have hfinrank_Hn : Module.finrank ℝ Hn ≤ n := by
    have hmap_le : Hn.map proc.processHilbertSpace.subtype ≤ proc.sampleSubspace s :=
      Submodule.map_comap_le _ _
    have hfinrank_map : Module.finrank ℝ (Hn.map proc.processHilbertSpace.subtype) =
        Module.finrank ℝ Hn :=
      LinearEquiv.finrank_eq
        (Submodule.equivMapOfInjective proc.processHilbertSpace.subtype
          (fun _ _ h ↦ Subtype.ext h) Hn).symm
    have hfinrank_sn : Module.finrank ℝ (proc.sampleSubspace s) ≤ n := by
      refine (finrank_span_le_card (Set.range fun j : Fin n ↦ proc.field (s j))).trans ?_
      rw [Set.toFinset_range]
      exact Finset.card_image_le.trans_eq (Fintype.card_fin n)
    exact hfinrank_map.symm.trans_le ((Submodule.finrank_mono hmap_le).trans hfinrank_sn)
  let T : Lp ℝ 2 proc.domainMeasure →ₗ[ℝ] Lp ℝ 2 proc.domainMeasure :=
    (proc.analysisOp.comp
      (Hn.subtypeL.comp (Hn.orthogonalProjectionOnto.comp proc.analysisOp.adjoint))).toLinearMap
  let T₂ : Hn →ₗ[ℝ] Lp ℝ 2 proc.domainMeasure :=
    (proc.analysisOp.comp Hn.subtypeL).toLinearMap
  let T₁ : Lp ℝ 2 proc.domainMeasure →ₗ[ℝ] Hn :=
    (Hn.orthogonalProjectionOnto.comp proc.analysisOp.adjoint).toLinearMap
  have hT_eq : T = T₂.comp T₁ := by
    ext g
    rfl
  have hrange_le : LinearMap.range T ≤ LinearMap.range T₂ := by
    rw [hT_eq]
    rintro _ ⟨g, rfl⟩
    exact ⟨T₁ g, rfl⟩
  have hfin_range : FiniteDimensional ℝ (LinearMap.range T) :=
    Submodule.finiteDimensional_of_le hrange_le
  have hfinrank_T : Module.finrank ℝ (LinearMap.range T) ≤ n :=
    (Submodule.finrank_mono hrange_le).trans
      ((LinearMap.finrank_range_le T₂).trans hfinrank_Hn)
  have hrank_T : T.rank ≤ (i : Cardinal.{0}) := by
    rw [LinearMap.rank, ← Module.finrank_eq_rank ℝ (LinearMap.range T)]
    exact Nat.cast_le.mpr (hfinrank_T.trans hi)
  exact hrank_T

private lemma inner_predictiveKernelIntegralOp_le {n : ℕ} (s : Fin n → proc.domain)
    (g : Lp ℝ 2 proc.domainMeasure) :
    ⟪g, proc.predictiveKernelIntegralOp s g⟫_ℝ ≤ ⟪g, proc.kernelIntegralOp g⟫_ℝ := by
  rw [proc.inner_kernelIntegralOp_eq_inner_adjoint, real_inner_self_eq_norm_sq]
  have hA_eq : ⟪g, proc.predictiveKernelIntegralOp s g⟫_ℝ =
      ‖(proc.sampleSubspace s).starProjection (proc.analysisOp.adjoint g : Lp ℝ 2 P)‖ ^ 2 := by
    rw [proc.predictiveKernelIntegralOp_eq_comp]
    let Hn : Submodule ℝ proc.processHilbertSpace := proc.sampleSubspaceHilbert s
    have hfin_Hn : FiniteDimensional ℝ Hn := proc.finiteDimensional_sampleSubspaceHilbert s
    have hcomp_Hn : CompleteSpace Hn := proc.completeSpace_sampleSubspaceHilbert s
    change ⟪g, proc.analysisOp
      (Hn.subtypeL (Hn.orthogonalProjectionOnto (proc.analysisOp.adjoint g)))⟫_ℝ = _
    rw [← ContinuousLinearMap.adjoint_inner_left]
    have hproj_sub :
        ((Hn.subtypeL (Hn.orthogonalProjectionOnto (proc.analysisOp.adjoint g)) :
          proc.processHilbertSpace) : Lp ℝ 2 P) =
          (proc.sampleSubspace s).starProjection (proc.analysisOp.adjoint g : Lp ℝ 2 P) := by
      refine eq_starProjection_of_mem_of_inner_eq (proc.sampleSubspace s)
        (Hn.orthogonalProjectionOnto (proc.analysisOp.adjoint g)).2 fun w hw ↦ ?_
      let wH : proc.processHilbertSpace := ⟨w, proc.sampleSubspace_le_processHilbertSpace s hw⟩
      have horth := Submodule.inner_right_of_mem_orthogonal
        (Submodule.sub_starProjection_mem_orthogonal (K := Hn) (proc.analysisOp.adjoint g))
        (Submodule.le_orthogonal_orthogonal (K := Hn) (show wH ∈ Hn from hw))
      have hsub : ⟪(proc.analysisOp.adjoint g : Lp ℝ 2 P) -
          ((Hn.orthogonalProjectionOnto (proc.analysisOp.adjoint g) : Hn) :
            proc.processHilbertSpace), w⟫_ℝ = 0 := by
        change ⟪proc.analysisOp.adjoint g -
          (Hn.subtypeL (Hn.orthogonalProjectionOnto (proc.analysisOp.adjoint g))), wH⟫_ℝ = 0
        exact horth
      rw [inner_sub_left, sub_eq_zero] at hsub
      exact hsub.symm
    have hadj_inner :
        ⟪proc.analysisOp.adjoint g,
          Hn.subtypeL (Hn.orthogonalProjectionOnto (proc.analysisOp.adjoint g))⟫_ℝ =
          ⟪(proc.analysisOp.adjoint g : Lp ℝ 2 P),
            (proc.sampleSubspace s).starProjection (proc.analysisOp.adjoint g : Lp ℝ 2 P)⟫_ℝ := by
      rw [← hproj_sub]
      rfl
    rw [hadj_inner, inner_starProjection_self]
  rw [hA_eq]
  have hle := Submodule.norm_starProjection_apply_le (proc.sampleSubspace s)
    (proc.analysisOp.adjoint g : Lp ℝ 2 P)
  exact sq_le_sq.mpr (by
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
    exact hle)

/-- **Appendix Lemma 2** (`arXiv:2311.03201v1`, lines 384–388): for every $i \in \mathbb{N}$,
$\lambda_{n,i}^* \le \lambda_i$. -/
theorem predictiveKlEigenvalue_le_klEigenvalue {n : ℕ} (s : Fin n → proc.domain) (i : ℕ) :
    proc.predictiveKlEigenvalue s i ≤ proc.klEigenvalue i := by
  rw [proc.predictiveKlEigenvalue_def, proc.klEigenvalue_def]
  set A := proc.predictiveKernelIntegralOp s
  set B := proc.kernelIntegralOp
  have hquad : ∀ g : Lp ℝ 2 proc.domainMeasure, ⟪g, A g⟫_ℝ ≤ ⟪g, B g⟫_ℝ :=
    proc.inner_predictiveKernelIntegralOp_le s
  have hA_comp : IsCompactOperator A := isCompactOperator_hilbertSchmidtIntegralCLM _
  have hA_pos : A.IsPositive :=
    isPositive_hilbertSchmidtIntegralCLM_of_posSemidef fun m x ↦ by
      have hgram : (Matrix.of fun a b ↦ proc.predictiveCovKernel s (x a, x b)) =
          Matrix.gram ℝ (fun a : Fin m ↦ proc.predictiveProcess s (x a)) := by
        ext a b
        simp [Matrix.gram, proc.predictiveCovKernel_def]
      rw [hgram]
      exact Matrix.posSemidef_gram ℝ _
  by_cases hA0 : A.singularValue i = 0
  · rw [hA0]
    exact NNReal.coe_nonneg _
  · refine le_of_forall_lt fun c hc ↦ ?_
    obtain ⟨ι, e, mu, he_coe, hev⟩ :=
      ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector hA_comp hA_pos.isSymmetric
    have hAe (j : ι) : A (e j) = mu j • e j := by
      rw [he_coe]; exact (hev j).apply_eq_smul
    have hmu_nn (j : ι) : 0 ≤ mu j := by
      have hp := hA_pos.inner_nonneg_right (e j)
      rwa [hAe, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 j, one_pow, mul_one]
        at hp
    have horth : Pairwise fun j l ↦ ⟪A (e j), A (e l)⟫_ℝ = 0 := fun j l hjl ↦ by
      dsimp only
      rw [hAe j, hAe l, inner_smul_left, inner_smul_right, e.orthonormal.inner_eq_zero hjl,
        mul_zero, mul_zero]
    have hnorm : ∀ j, ‖A (e j)‖ = mu j := fun j ↦ by
      rw [hAe j, norm_smul, Real.norm_eq_abs, e.orthonormal.1 j, mul_one, abs_of_nonneg (hmu_nn j)]
    have hnull : Tendsto mu cofinite (𝓝 0) := by
      simpa only [hnorm] using e.orthonormal.tendsto_norm_apply_cofinite hA_comp
    have hsing_eq : (A.singularValue i : ℝ) = TauCeti.decreasingRearrangement mu i := by
      rw [e.singularValue_eq_decreasingRearrangement horth i]
      simp_rw [hnorm]
    have hbdd : BddAbove (Set.range mu) := ⟨‖A‖, by
      rintro _ ⟨j, rfl⟩
      have hle := A.le_opNorm (e j)
      rw [hnorm j, e.orthonormal.1 j, mul_one] at hle
      exact hle⟩
    have hA_pos_val : 0 < (A.singularValue i : ℝ) :=
      lt_of_le_of_ne (NNReal.coe_nonneg _) (Ne.symm (NNReal.coe_ne_zero.mpr hA0))
    set c' : ℝ := (max c 0 + (A.singularValue i : ℝ)) / 2
    have hc'_pos : 0 < c' := by dsimp only [c']; linarith [le_max_right c 0]
    have hc_lt_c' : c < c' := by dsimp only [c']; linarith [le_max_left c 0]
    have hc'_lt : c' < (A.singularValue i : ℝ) := by
      dsimp only [c']
      linarith [max_lt hc hA_pos_val]
    have hc'_rearr : c' < TauCeti.decreasingRearrangement mu i := hsing_eq ▸ hc'_lt
    have hfin_gt : {j : ι | c' < mu j}.Finite := by
      have hcomp : {j : ι | c' < mu j}ᶜ ∈ cofinite := by
        have hev_lt : ∀ᶠ j : ι in cofinite, mu j < c' :=
          (tendsto_order.mp hnull).2 c' hc'_pos
        refine hev_lt.mono fun j hj hmem ↦ ?_
        rw [Set.mem_ofPred_eq] at hmem
        linarith
      simpa using Filter.mem_cofinite.mp hcomp
    have hlt_card : i < hfin_gt.toFinset.card := by
      by_contra hle
      push Not at hle
      set S : Finset ι := hfin_gt.toFinset
      have hS_le : S.card ≤ i := hle
      have hle_b : ∀ j ∉ S, mu j ≤ c' := fun j hj ↦ by
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_lt] at hj
        exact hj
      have hrearr_le := TauCeti.decreasingRearrangement_le_of_card_le hc'_pos.le hS_le hle_b
      linarith
    obtain ⟨T, hT_sub, hT_card⟩ :=
      Finset.exists_subset_card_eq (Nat.succ_le_of_lt hlt_card)
    let V : Submodule ℝ (Lp ℝ 2 proc.domainMeasure) :=
      Submodule.span ℝ (Set.range fun j : T ↦ e j.1)
    have hrank_V : (i : Cardinal) < Module.rank ℝ V := by
      have hli : LinearIndependent ℝ (fun j : T ↦ e j.1) :=
        e.orthonormal.linearIndependent.comp _ Subtype.val_injective
      let bV : Module.Basis T ℝ V := Module.Basis.span hli
      rw [← bV.mk_eq_rank'', Cardinal.mk_fintype, Fintype.card_coe, hT_card]
      exact Nat.cast_lt.mpr (Nat.lt_succ_self i)
    have hcoerc : ∀ g ∈ V, ‖g‖ = 1 → c' ≤ ‖B g‖ := by
      intro g hg hg_norm
      have hquad_A : c' ≤ ⟪g, A g⟫_ℝ := by
        obtain ⟨coeff, hcoeff⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg
        have hinner_A : ⟪g, A g⟫_ℝ = ∑ j : T, mu j.1 * coeff j ^ 2 := by
          rw [← hcoeff, Finsupp.sum_fintype coeff _ (fun j ↦ zero_smul ℝ (e j.1))]
          exact orthonormal_finset_sum_inner_apply e.orthonormal coeff A mu hAe
        have hnorm_g : ∑ j : T, coeff j ^ 2 = 1 := by
          have h1 : ⟪g, g⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hg_norm, one_pow]
          rw [← hcoeff, Finsupp.sum_fintype coeff _ (fun j ↦ zero_smul ℝ (e j.1))] at h1
          have h2 := orthonormal_finset_sum_inner_apply e.orthonormal coeff
            (ContinuousLinearMap.id ℝ _) (fun _ ↦ 1) (fun _ ↦ (one_smul ℝ _).symm)
          simp only [ContinuousLinearMap.id_apply, one_mul] at h2
          linarith
        rw [hinner_A]
        calc c' = ∑ j : T, c' * coeff j ^ 2 := by
              rw [← Finset.mul_sum, hnorm_g, mul_one]
          _ ≤ ∑ j : T, mu j.1 * coeff j ^ 2 := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have hj_gt : c' < mu j.1 := by
                have hm := hT_sub j.2
                rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hm
                exact hm
              exact mul_le_mul_of_nonneg_right hj_gt.le (sq_nonneg _)
      have hB_ge : ⟪g, B g⟫_ℝ ≤ ‖B g‖ := by
        calc ⟪g, B g⟫_ℝ ≤ |⟪g, B g⟫_ℝ| := le_abs_self _
          _ ≤ ‖g‖ * ‖B g‖ := abs_real_inner_le_norm g (B g)
          _ = ‖B g‖ := by rw [hg_norm, one_mul]
      linarith [hquad g]
    have hle_B : c' ≤ (B.singularValue i : ℝ) :=
      B.le_singularValue_of_lt_rank_of_unit_norm hrank_V hcoerc
    exact lt_of_lt_of_le hc_lt_c' hle_B

private lemma norm_sq_sub_starProjection_split {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U W : Submodule ℝ E) [U.HasOrthogonalProjection]
    [W.HasOrthogonalProjection] (hW : W ≤ U) (y : E) :
    ‖y - W.starProjection y‖ ^ 2 =
      ‖y - U.starProjection y‖ ^ 2 +
        ‖U.starProjection y - W.starProjection (U.starProjection y)‖ ^ 2 := by
  have hproj_eq : W.starProjection (U.starProjection y) = W.starProjection y := by
    refine (eq_starProjection_of_mem_of_inner_eq W (W.starProjection_apply_mem y)
      fun w hw ↦ ?_).symm
    have horth1 := Submodule.inner_right_of_mem_orthogonal
      (Submodule.sub_starProjection_mem_orthogonal (K := U) y)
      (Submodule.le_orthogonal_orthogonal (K := U) (hW hw))
    have horth2 := Submodule.inner_right_of_mem_orthogonal
      (Submodule.sub_starProjection_mem_orthogonal (K := W) y)
      (Submodule.le_orthogonal_orthogonal (K := W) hw)
    rw [inner_sub_left, sub_eq_zero] at horth1 horth2
    rw [← horth2, horth1]
  rw [hproj_eq]
  have horth : ⟪y - U.starProjection y, U.starProjection y - W.starProjection y⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal
      (Submodule.sub_starProjection_mem_orthogonal (K := U) y)
      (Submodule.le_orthogonal_orthogonal (K := U) (Submodule.sub_mem _
        (U.starProjection_apply_mem y) (hW (W.starProjection_apply_mem y))))
  have hadd := norm_add_sq_real (y - U.starProjection y) (U.starProjection y - W.starProjection y)
  have hsum_v : (y - U.starProjection y) + (U.starProjection y - W.starProjection y) =
      y - W.starProjection y := by abel
  rw [hsum_v, horth] at hadd
  linarith

/-- Orthogonal decomposition of integrated squared projection error onto any $W \le H_n$:
$\int_D E(Y(s) - \Pi[Y(s) \mid W])^2\,ds = \int_D E(Y(s) - Y_n^*(s))^2\,ds +
\int_D E(Y_n^*(s) - \Pi[Y_n^*(s) \mid W])^2\,ds$ (`JRSSB.tex`, lines 325–330). -/
theorem optimality_B_projection_split {n : ℕ} (s : Fin n → proc.domain)
    {W : Submodule ℝ proc.processHilbertSpace}
    [CompleteSpace (W.map proc.processHilbertSpace.subtype)]
    (hW : W.map proc.processHilbertSpace.subtype ≤ proc.sampleSubspace s) :
    ∫ x : proc.domain,
        ‖proc.field x - (W.map proc.processHilbertSpace.subtype).starProjection (proc.field x)‖ ^ 2
          ∂proc.domainMeasure =
      (∫ x : proc.domain, ‖proc.field x - proc.predictiveProcess s x‖ ^ 2 ∂proc.domainMeasure) +
      (∫ x : proc.domain,
        ‖proc.predictiveProcess s x -
          (W.map proc.processHilbertSpace.subtype).starProjection (proc.predictiveProcess s x)‖ ^ 2
          ∂proc.domainMeasure) := by
  let W_Lp : Submodule ℝ (Lp ℝ 2 P) := W.map proc.processHilbertSpace.subtype
  have hint1 : Integrable (fun x : proc.domain ↦
      ‖proc.field x - proc.predictiveProcess s x‖ ^ 2) proc.domainMeasure :=
    (⟨fun x : proc.domain ↦ ‖proc.field x - proc.predictiveProcess s x‖ ^ 2,
      ((proc.continuous_field_subtype.sub
        ((proc.sampleSubspace s).starProjection.continuous.comp
          proc.continuous_field_subtype)).norm.pow 2)⟩ :
      C(proc.domain, ℝ)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun x : proc.domain ↦
      ‖proc.predictiveProcess s x - W_Lp.starProjection (proc.predictiveProcess s x)‖ ^ 2)
      proc.domainMeasure :=
    (⟨fun x : proc.domain ↦
        ‖proc.predictiveProcess s x - W_Lp.starProjection (proc.predictiveProcess s x)‖ ^ 2,
      ((((proc.sampleSubspace s).starProjection.continuous.comp proc.continuous_field_subtype).sub
        (W_Lp.starProjection.continuous.comp
          ((proc.sampleSubspace s).starProjection.continuous.comp
            proc.continuous_field_subtype))).norm.pow 2)⟩ :
      C(proc.domain, ℝ)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpt : (fun x : proc.domain ↦
      ‖proc.field x - W_Lp.starProjection (proc.field x)‖ ^ 2) =
      fun x : proc.domain ↦
        ‖proc.field x - proc.predictiveProcess s x‖ ^ 2 +
          ‖proc.predictiveProcess s x - W_Lp.starProjection (proc.predictiveProcess s x)‖ ^ 2 := by
    ext x
    rw [proc.predictiveProcess_def]
    exact norm_sq_sub_starProjection_split (proc.sampleSubspace s) W_Lp hW (proc.field x)
  rw [hpt]
  exact integral_add hint1 hint2

private lemma sum_predictiveKlEigenvalue_eq_sum_orthonormal {n k : ℕ} (s : Fin n → proc.domain)
    (u : Fin k → proc.processHilbertSpace)
    (hu_mem : ∀ r : Fin k, (u r : Lp ℝ 2 P) ∈ proc.sampleSubspace s)
    (hu_parseval : ∀ v : proc.processHilbertSpace, (v : Lp ℝ 2 P) ∈ proc.sampleSubspace s →
      ∑ r : Fin k, ⟪u r, v⟫_ℝ ^ 2 = ‖v‖ ^ 2) :
    ∑ i ∈ Finset.range n, proc.predictiveKlEigenvalue s i =
      ∑ r : Fin k, ‖proc.analysisOp (u r)‖ ^ 2 := by
  have hA_comp : IsCompactOperator (proc.predictiveKernelIntegralOp s) :=
    isCompactOperator_hilbertSchmidtIntegralCLM _
  have hA_pos : (proc.predictiveKernelIntegralOp s).IsPositive :=
    isPositive_hilbertSchmidtIntegralCLM_of_posSemidef fun m x ↦ by
      have hgram : (Matrix.of fun a b ↦ proc.predictiveCovKernel s (x a, x b)) =
          Matrix.gram ℝ (fun a : Fin m ↦ proc.predictiveProcess s (x a)) := by
        ext a b
        simp [Matrix.gram, proc.predictiveCovKernel_def]
      rw [hgram]
      exact Matrix.posSemidef_gram ℝ _
  obtain ⟨ι, e, nu, he_coe, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector hA_comp hA_pos.isSymmetric
  have hAe (j : ι) : proc.predictiveKernelIntegralOp s (e j) = nu j • e j := by
    rw [he_coe]; exact (hev j).apply_eq_smul
  have hnu_nn (j : ι) : 0 ≤ nu j := by
    have hp := hA_pos.inner_nonneg_right (e j)
    rwa [hAe, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 j, one_pow, mul_one]
      at hp
  have horth : Pairwise fun j l ↦
      ⟪proc.predictiveKernelIntegralOp s (e j), proc.predictiveKernelIntegralOp s (e l)⟫_ℝ = 0 :=
    fun j l hjl ↦ by
      dsimp only
      rw [hAe j, hAe l, inner_smul_left, inner_smul_right, e.orthonormal.inner_eq_zero hjl,
        mul_zero, mul_zero]
  have hnorm : ∀ j, ‖proc.predictiveKernelIntegralOp s (e j)‖ = nu j := fun j ↦ by
    rw [hAe j, norm_smul, Real.norm_eq_abs, e.orthonormal.1 j, mul_one, abs_of_nonneg (hnu_nn j)]
  have hnull : Tendsto nu cofinite (𝓝 0) := by
    simpa only [hnorm] using e.orthonormal.tendsto_norm_apply_cofinite hA_comp
  have hkl_eq (r : ℕ) : proc.predictiveKlEigenvalue s r = TauCeti.decreasingRearrangement nu r := by
    rw [proc.predictiveKlEigenvalue_def, e.singularValue_eq_decreasingRearrangement horth r]
    simp_rw [hnorm]
  let Hn : Submodule ℝ proc.processHilbertSpace := proc.sampleSubspaceHilbert s
  have hfin_Hn : FiniteDimensional ℝ Hn := proc.finiteDimensional_sampleSubspaceHilbert s
  have hcomp_Hn : CompleteSpace Hn := proc.completeSpace_sampleSubspaceHilbert s
  let P_Hn : proc.processHilbertSpace →L[ℝ] proc.processHilbertSpace :=
    Hn.subtypeL.comp Hn.orthogonalProjectionOnto
  have hA_fac : proc.predictiveKernelIntegralOp s =
      proc.analysisOp.comp (P_Hn.comp proc.analysisOp.adjoint) :=
    proc.predictiveKernelIntegralOp_eq_comp s
  have hA_inner (j : ι) : nu j = ‖P_Hn (proc.analysisOp.adjoint (e j))‖ ^ 2 := by
    have h1 : ⟪e j, proc.predictiveKernelIntegralOp s (e j)⟫_ℝ = nu j := by
      rw [hAe j, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 j, one_pow, mul_one]
    rw [← h1, hA_fac, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_left]
    let v := proc.analysisOp.adjoint (e j)
    have horth_Hn := Submodule.inner_right_of_mem_orthogonal
      (Submodule.sub_starProjection_mem_orthogonal (K := Hn) v)
      (Submodule.le_orthogonal_orthogonal (K := Hn) (Hn.orthogonalProjectionOnto v).2)
    have hsplit : ⟪v, P_Hn v⟫_ℝ = ⟪P_Hn v, P_Hn v⟫_ℝ := by
      have hsub : ⟪v - P_Hn v, P_Hn v⟫_ℝ = 0 := horth_Hn
      rw [inner_sub_left, sub_eq_zero] at hsub
      exact hsub
    rw [hsplit, real_inner_self_eq_norm_sq]
  have hnu_parseval (j : ι) :
      nu j = ∑ r : Fin k, ⟪u r, P_Hn (proc.analysisOp.adjoint (e j))⟫_ℝ ^ 2 := by
    rw [hA_inner j]
    exact (hu_parseval (P_Hn (proc.analysisOp.adjoint (e j)))
      (Hn.orthogonalProjectionOnto (proc.analysisOp.adjoint (e j))).2).symm
  have hproj_adj (j : ι) (r : Fin k) :
      ⟪u r, P_Hn (proc.analysisOp.adjoint (e j))⟫_ℝ =
        ⟪e j, proc.analysisOp (u r)⟫_ℝ := by
    have h1 : ⟪u r, P_Hn (proc.analysisOp.adjoint (e j))⟫_ℝ =
        ⟪u r, proc.analysisOp.adjoint (e j)⟫_ℝ := by
      have horth := Submodule.inner_right_of_mem_orthogonal
        (Submodule.sub_starProjection_mem_orthogonal (K := Hn) (proc.analysisOp.adjoint (e j)))
        (Submodule.le_orthogonal_orthogonal (K := Hn) (hu_mem r))
      rw [inner_sub_left, sub_eq_zero] at horth
      calc ⟪u r, P_Hn (proc.analysisOp.adjoint (e j))⟫_ℝ
          = ⟪Hn.starProjection (proc.analysisOp.adjoint (e j)), u r⟫_ℝ := real_inner_comm _ _
        _ = ⟪proc.analysisOp.adjoint (e j), u r⟫_ℝ := horth.symm
        _ = ⟪u r, proc.analysisOp.adjoint (e j)⟫_ℝ := real_inner_comm _ _
    rw [h1, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  have hnu_sum : Summable nu := by
    refine summable_of_sum_le
      (c := ∑ r : Fin k, ‖proc.analysisOp (u r)‖ ^ 2)
      hnu_nn fun F ↦ ?_
    simp_rw [hnu_parseval, hproj_adj]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    exact (hilbertBasis_tsum_inner_sq_pred e (proc.analysisOp (u r))).1.sum_le_tsum
      F (fun _ _ ↦ sq_nonneg _) |>.trans_eq
      (hilbertBasis_tsum_inner_sq_pred e (proc.analysisOp (u r))).2
  have hsum_eq : ∑ r ∈ Finset.range n, proc.predictiveKlEigenvalue s r = ∑' j : ι, nu j := by
    have hrearr_eq : (fun r ↦ proc.predictiveKlEigenvalue s r) =
        TauCeti.decreasingRearrangement nu := funext hkl_eq
    rw [hrearr_eq]
    have htsum_eq := TauCeti.tsum_decreasingRearrangement hnu_nn hnull
    rw [← htsum_eq, ← Summable.sum_add_tsum_nat_add n
      ((TauCeti.summable_decreasingRearrangement_iff hnu_nn hnull).2 hnu_sum)]
    have htail_term : ∀ r : ℕ, TauCeti.decreasingRearrangement nu (r + n) = 0 := fun r ↦ by
      rw [← hkl_eq]
      exact proc.predictiveKlEigenvalue_eq_zero_of_ge s (Nat.le_add_left n r)
    simp_rw [htail_term, tsum_zero, add_zero]
  rw [hsum_eq]
  simp_rw [hnu_parseval, hproj_adj]
  rw [Summable.tsum_finsetSum fun r _ ↦
    (hilbertBasis_tsum_inner_sq_pred e (proc.analysisOp (u r))).1]
  simp_rw [fun r ↦ (hilbertBasis_tsum_inner_sq_pred e (proc.analysisOp (u r))).2]

/-- Trace identity for the predictive process KL eigenvalues:
$\sum_{i=0}^{n-1} \lambda_{n,i}^* = \int_D E[Y_n^*(s)^2]\,ds$. -/
theorem sum_predictiveKlEigenvalue_eq {n : ℕ} (s : Fin n → proc.domain) :
    ∑ i ∈ Finset.range n, proc.predictiveKlEigenvalue s i =
      ∫ x : proc.domain, ‖proc.predictiveProcess s x‖ ^ 2 ∂proc.domainMeasure := by
  let Hn : Submodule ℝ proc.processHilbertSpace := proc.sampleSubspaceHilbert s
  have hfin_Hn : FiniteDimensional ℝ Hn := proc.finiteDimensional_sampleSubspaceHilbert s
  have hcomp_Hn : CompleteSpace Hn := proc.completeSpace_sampleSubspaceHilbert s
  obtain ⟨bHn⟩ : Nonempty (OrthonormalBasis (Fin (Module.finrank ℝ Hn)) ℝ Hn) :=
    ⟨stdOrthonormalBasis ℝ Hn⟩
  have hsum_orth := proc.sum_predictiveKlEigenvalue_eq_sum_orthonormal s
    (fun r : Fin (Module.finrank ℝ Hn) ↦ Hn.subtype (bHn r))
    (fun r ↦ (bHn r).2)
    (fun v hv ↦ orthonormalBasis_sum_inner_sq_pred bHn ⟨v, hv⟩)
  rw [hsum_orth]
  simp_rw [proc.norm_sq_analysisOp]
  have hint_u (u : proc.processHilbertSpace) :
      Integrable (fun x : proc.domain ↦ ⟪proc.field x, (u : Lp ℝ 2 P)⟫_ℝ ^ 2)
        proc.domainMeasure :=
    (⟨fun x : proc.domain ↦ ⟪proc.field x, (u : Lp ℝ 2 P)⟫_ℝ ^ 2,
      (proc.continuous_field_subtype.inner continuous_const).pow 2⟩ :
        C(proc.domain, ℝ)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_finsetSum Finset.univ fun r _ ↦ hint_u (Hn.subtype (bHn r))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  let px : Hn := Hn.orthogonalProjectionOnto
    ⟨proc.field x, proc.field_mem_processHilbertSpace x⟩
  have hpx_val : (px : Lp ℝ 2 P) = proc.predictiveProcess s x := by
    rw [proc.predictiveProcess_def]
    refine eq_starProjection_of_mem_of_inner_eq (proc.sampleSubspace s) px.2 fun w hw ↦ ?_
    let wH : proc.processHilbertSpace := ⟨w, proc.sampleSubspace_le_processHilbertSpace s hw⟩
    have horth := Submodule.inner_right_of_mem_orthogonal
      (Submodule.sub_starProjection_mem_orthogonal (K := Hn)
        (⟨proc.field x, proc.field_mem_processHilbertSpace x⟩ : proc.processHilbertSpace))
      (Submodule.le_orthogonal_orthogonal (K := Hn) (show wH ∈ Hn from hw))
    have hsub : ⟪proc.field x - (px : Lp ℝ 2 P), w⟫_ℝ = 0 := by
      change ⟪(⟨proc.field x, proc.field_mem_processHilbertSpace x⟩ : proc.processHilbertSpace) -
        (px : proc.processHilbertSpace), wH⟫_ℝ = 0
      exact horth
    rw [inner_sub_left, sub_eq_zero] at hsub
    exact hsub.symm
  have hinner_px : ∀ r : Fin (Module.finrank ℝ Hn),
      ⟪proc.field x, ((Hn.subtype (bHn r) : proc.processHilbertSpace) : Lp ℝ 2 P)⟫_ℝ =
        ⟪bHn r, px⟫_ℝ := by
    intro r
    have h1 : ⟪px, bHn r⟫_ℝ =
        ⟪(⟨proc.field x, proc.field_mem_processHilbertSpace x⟩ : proc.processHilbertSpace),
          (Hn.subtype (bHn r) : proc.processHilbertSpace)⟫_ℝ := by
      have horth := Submodule.inner_right_of_mem_orthogonal
        (Submodule.sub_starProjection_mem_orthogonal (K := Hn)
          (⟨proc.field x, proc.field_mem_processHilbertSpace x⟩ : proc.processHilbertSpace))
        (Submodule.le_orthogonal_orthogonal (K := Hn) (bHn r).2)
      rw [inner_sub_left, sub_eq_zero] at horth
      exact horth.symm
    rw [real_inner_comm] at h1
    exact h1.symm
  simp_rw [hinner_px]
  rw [orthonormalBasis_sum_inner_sq_pred bHn px]
  change ‖(px : Lp ℝ 2 P)‖ ^ 2 = ‖proc.predictiveProcess s x‖ ^ 2
  rw [hpx_val]

end CenteredSpatialProcess

end Papers.arxiv_2311_03201
