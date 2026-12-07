module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diksha Bhandari, Jakiw Pidstrigach,
   Sebastian Reich, "Affine Invariant ensemble transform methods to improve predictive uncertainty
   in neural networks", arXiv:2309.04742 (v1, 2023-09-09), https://arxiv.org/abs/2309.04742.
   Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Papers.arxiv_2309_04742.MeanFieldExistence
public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import PaperLib.Analysis.ODE.NonautonomousFlow
import Papers.arxiv_2309_04742.MeanFieldFlowContinuity
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Endpoint
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Moments.Covariance

/-!
# Mean-Field Particle Propagator, Affine Flow, Gaussian Pushforward, and Continuity PDE

Linear propagator congruence `A_s P₀ A_sᵀ = P_s`, global well-posedness and exact affine formula
for the mean-field particle ODE (`Proposition 5` part 2, `prop:ips_existence`,
`equ:aldi mf particles`), Gaussian and product-Gaussian law propagation, and existence and global
uniqueness for the weak continuity-equation PDE (`Proposition 2`, `Proposition 4`,
`prop:mfl_odes_existence`, `equ:second_order_mf_pde`) for Diksha Bhandari, Jakiw Pidstrigach,
and Sebastian Reich, *Affine Invariant ensemble transform methods to improve predictive uncertainty
in neural networks* (`arXiv:2309.04742v2`), proved under standard Lean axioms.

## Source correspondence
- `journal.tex` (`arXiv:2309.04742v2`): Section 3.1 (lines 400, 460–491), Section 3.2
  (Proposition 2, lines 569–572), and Appendix C.1 (Proposition 4, lines 1453–1460;
  Proposition 5, lines 1521–1556).

## Formalization notes
See `Papers/arxiv_2309_04742/Errata.lean` and `README.md` for:
- the literal display discrepancies in Equation (22) (`equ:second_order_mf_pde`,
  `journal.tex:465–466`), which omits the covariance prefactor `P_s` in front of
  `P_prior⁻¹ (η + m_s - 2 m_prior)` and writes `+ (η - m_s)` instead of `- (η - m_s)` inside
  `+(1/2) div(...)` relative to `-div(μ_s • aldiDrift μ_s)` (formalized in
  `isContinuityEquation_meanFieldMeasure`, `eq_meanFieldMeasure_of_isContinuityEquation`,
  `eq_meanFieldMeasure_of_isContinuityEquation_Ici`, and
  `existsUnique_isContinuityEquation_meanFieldMeasure`); and
- the prior-precision sign typo in Equation (24) (`equ:aldi mf particles`,
  `journal.tex:487`).
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2309_04742

section MeanFieldParticleFlowAndPDE

variable {D N : ℕ} (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
  (m_prior : EuclideanSpace ℝ (Fin D))

private lemma continuous_finset_sum_aux {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simpa [Finset.sum_insert ha] using (hf a (Finset.mem_insert_self a s)).fun_add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma matFrobNorm_transpose_eq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    matFrobNorm Aᵀ = matFrobNorm A := (sq_eq_sq₀ (matFrobNorm_nonneg _) (matFrobNorm_nonneg _)).mp
  (by rw [matFrobNorm_sq_eq_sum, matFrobNorm_sq_eq_sum, Finset.sum_comm]; rfl)

private lemma toEuclideanLin_mul' {m n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] (A : Matrix m n ℝ) (B : Matrix n k ℝ) :
    (A * B).toEuclideanLin = A.toEuclideanLin.comp B.toEuclideanLin := by
  ext x i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma continuous_toEuclideanLin_apply {X : Type*} [TopologicalSpace X]
    {A : X → Matrix (Fin D) (Fin D) ℝ} {v : X → EuclideanSpace ℝ (Fin D)}
    (hA : Continuous A) (hv : Continuous v) : Continuous (fun x ↦ (A x).toEuclideanLin (v x)) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin D ↦ ℝ)).symm.continuous.comp <|
    continuous_pi fun i ↦ continuous_finset_sum_aux Finset.univ fun j _ ↦
      ((continuous_id.matrix_elem i j).comp hA).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hv)

private lemma continuous_clamp_Ici_of {X : Type*} [TopologicalSpace X] {f : ℝ → X}
    (hf_on : ContinuousOn f (Set.Ici 0)) (hneg : ∀ s, s < 0 → f s = f 0) : Continuous f :=
  (hf_on.comp_continuous (continuous_id.max (continuous_const (y := (0 : ℝ))))
    fun _ ↦ le_max_right _ _).congr fun s ↦ by
      change f (max s 0) = f s; rcases le_or_gt 0 s with hs | hs
      · rw [max_eq_left hs]
      · rw [max_eq_right hs.le, hneg s hs]

private lemma hasDerivWithinAt_matrix_iff {m n : Type*} [Finite m] [Finite n]
    {A : ℝ → Matrix m n ℝ} {A' : Matrix m n ℝ} {I : Set ℝ} {s : ℝ} :
    HasDerivWithinAt A A' I s ↔
      ∀ (i : m) (j : n), HasDerivWithinAt (fun t ↦ A t i j) (A' i j) I s := by
  let _ : Fintype m := Fintype.ofFinite m; let _ : Fintype n := Fintype.ofFinite n
  open scoped Matrix.Norms.Frobenius in
  let e : (m → n → ℝ) ≃L[ℝ] Matrix m n ℝ :=
    { toFun := Matrix.of, invFun := fun M i j ↦ M i j, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      continuous_toFun := continuous_id.matrixOf,
      continuous_invFun := continuous_pi fun i ↦ continuous_pi fun j ↦
        continuous_id.matrix_elem i j }
  exact ⟨fun h i j ↦ hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp
      (e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt s h) i) j,
    fun h ↦ e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt s
      (hasDerivWithinAt_pi.mpr fun i ↦ hasDerivWithinAt_pi.mpr fun j ↦ h i j)⟩

private lemma hasDerivWithinAt_matrix_mul {m n k : Type*} [Finite m] [Fintype n] [Finite k]
    {A : ℝ → Matrix m n ℝ} {A' : Matrix m n ℝ} {B : ℝ → Matrix n k ℝ} {B' : Matrix n k ℝ}
    {I : Set ℝ} {s : ℝ} (hA : HasDerivWithinAt A A' I s) (hB : HasDerivWithinAt B B' I s) :
    HasDerivWithinAt (fun t ↦ A t * B t) (A' * B s + A s * B') I s := by
  rw [hasDerivWithinAt_matrix_iff] at hA hB ⊢; intro i j
  exact (HasDerivWithinAt.fun_sum fun r _ ↦ (hA i r).mul (hB r j)).congr_deriv
    (by simp [Matrix.mul_apply, Finset.sum_add_distrib])

open scoped Matrix.Norms.Frobenius in
private lemma hasDerivWithinAt_matrix_conj {A : ℝ → Matrix (Fin D) (Fin D) ℝ}
    {L P₀ : Matrix (Fin D) (Fin D) ℝ} {I : Set ℝ} {s : ℝ}
    (hA : HasDerivWithinAt A (L * A s) I s) :
    HasDerivWithinAt (fun t ↦ A t * P₀ * (A t)ᵀ)
      (L * (A s * P₀ * (A s)ᵀ) + A s * P₀ * (A s)ᵀ * Lᵀ) I s := by
  have hAT : HasDerivWithinAt (fun t ↦ (A t)ᵀ) (L * A s)ᵀ I s :=
    hasDerivWithinAt_matrix_iff.mpr fun j i ↦ (hasDerivWithinAt_matrix_iff.mp hA) i j
  refine (hasDerivWithinAt_matrix_mul (hasDerivWithinAt_matrix_mul hA
    (hasDerivWithinAt_const s I P₀)) hAT).congr_deriv ?_
  rw [Matrix.mul_zero, add_zero, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

private lemma hasDerivWithinAt_toEuclideanLin_const {A : ℝ → Matrix (Fin D) (Fin D) ℝ}
    {A' : Matrix (Fin D) (Fin D) ℝ} {I : Set ℝ} {s : ℝ}
    (hA : HasDerivWithinAt A A' I s) (v : EuclideanSpace ℝ (Fin D)) :
    HasDerivWithinAt (fun t ↦ (A t).toEuclideanLin v) (A'.toEuclideanLin v) I s := by
  have hAs := hasDerivWithinAt_matrix_iff.mp hA
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin D ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt
    |>.comp_hasDerivWithinAt s <| hasDerivWithinAt_pi.mpr fun i ↦ (HasDerivWithinAt.fun_sum
      (u := Finset.univ) (A := fun j t ↦ A t i j * v j) fun j _ ↦ (hAs i j).mul_const (v j))

private lemma lyapunov_meanFieldCovRHS_eq {Φ : Matrix (Fin D) (Fin N) ℝ}
    {P_prior P : Matrix (Fin D) (Fin D) ℝ} (hPprior : P_prior.IsSymm) (hP : P.IsSymm)
    (m : EuclideanSpace ℝ (Fin D)) :
    meanFieldLinGen Φ P_prior m P * P + P * (meanFieldLinGen Φ P_prior m P)ᵀ =
      meanFieldCovRHS Φ P_prior m P := by
  set M := Φ * measureExpMat (multivariateGaussian m P) (logisticWeightMat Φ) * Φᵀ + P_prior⁻¹
  have hM : Mᵀ = M := by dsimp only [M]; simp only [Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_transpose, (isSymm_measureExpMat_logisticWeightMat Φ _).eq,
    Matrix.transpose_nonsing_inv, hPprior.eq, Matrix.mul_assoc]
  rw [meanFieldLinGen_def, meanFieldCovRHS_def]
  change ((1 / 2 : ℝ) • 1 - (1 / 2 : ℝ) • (P * M)) * P +
    P * ((1 / 2 : ℝ) • (1 : Matrix (Fin D) (Fin D) ℝ) - (1 / 2 : ℝ) • (P * M))ᵀ = _
  rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.transpose_mul, hM, hP.eq]
  ext i k; simp only [M, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
    smul_eq_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; ring

private lemma continuous_meanFieldLinGen_traj (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (m₀ : EuclideanSpace ℝ (Fin D)) {P₀ : Matrix (Fin D) (Fin D) ℝ} (hP₀ : P₀.PosSemidef) :
    Continuous (fun s ↦ meanFieldLinGen Φ P_prior (meanFieldMean Φ d m_prior P_prior m₀ P₀ s)
      (meanFieldCov Φ d m_prior P_prior m₀ P₀ s)) := by
  have hconj : Continuous (fun R : Matrix (Fin N) (Fin N) ℝ ↦ Φ * R * Φᵀ) :=
    continuous_id.matrixOf.comp <| continuous_pi fun i ↦ continuous_pi fun k ↦ by
      simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
      exact continuous_finset_sum_aux Finset.univ fun r _ ↦ (continuous_finset_sum_aux Finset.univ
        fun l _ ↦ (continuous_const (y := Φ i l)).mul (continuous_id.matrix_elem l r)).mul
        (continuous_const (y := Φ k r))
  have hR : Continuous (fun s ↦ measureExpMat (multivariateGaussian
      (meanFieldMean Φ d m_prior P_prior m₀ P₀ s) (meanFieldCov Φ d m_prior P_prior m₀ P₀ s))
      (logisticWeightMat Φ)) := by
    open scoped Matrix.Norms.Frobenius in
    exact (locallyLipschitzOn_measureExpMat_logisticWeightMat Φ
      (LinearMap.ker P₀.toEuclideanLin)).continuousOn.comp_continuous
      ((continuous_meanFieldMean Φ d m_prior P_prior m₀ P₀).prodMk
        (continuous_meanFieldCov Φ d m_prior P_prior m₀ P₀))
      (mem_fixedKernelPSDSet_meanField Φ d m_prior P_prior m₀ hP₀)
  exact ((continuous_const (y := (1 / 2 : ℝ) • (1 : Matrix (Fin D) (Fin D) ℝ))).sub <|
    ((continuous_meanFieldCov Φ d m_prior P_prior m₀ P₀).mul
      ((hconj.comp hR).add (continuous_const (y := P_prior⁻¹)))).const_smul
        (1 / 2 : ℝ)).congr fun s ↦ (meanFieldLinGen_def Φ P_prior _ _).symm

private lemma continuous_meanFieldMeanRHS_traj (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (m₀ : EuclideanSpace ℝ (Fin D)) {P₀ : Matrix (Fin D) (Fin D) ℝ} (hP₀ : P₀.PosSemidef) :
    Continuous (fun s ↦ meanFieldMeanRHS Φ d m_prior P_prior
      (meanFieldMean Φ d m_prior P_prior m₀ P₀ s)
      (meanFieldCov Φ d m_prior P_prior m₀ P₀ s)) := by
  simp_rw [meanFieldMeanRHS_def]
  have hy : Continuous (fun s ↦ measureExp (multivariateGaussian
      (meanFieldMean Φ d m_prior P_prior m₀ P₀ s) (meanFieldCov Φ d m_prior P_prior m₀ P₀ s))
      (logisticProb Φ)) := by
    open scoped Matrix.Norms.Frobenius in
    exact (locallyLipschitzOn_measureExp_logisticProb Φ
      (LinearMap.ker P₀.toEuclideanLin)).continuousOn.comp_continuous
      ((continuous_meanFieldMean Φ d m_prior P_prior m₀ P₀).prodMk
        (continuous_meanFieldCov Φ d m_prior P_prior m₀ P₀))
      (mem_fixedKernelPSDSet_meanField Φ d m_prior P_prior m₀ hP₀)
  exact (continuous_toEuclideanLin_apply (continuous_meanFieldCov Φ d m_prior P_prior m₀ P₀)
    ((Φ.toEuclideanLin.toContinuousLinearMap.continuous.comp
      (hy.sub (continuous_const (y := d)))).add
      (P_prior⁻¹.toEuclideanLin.toContinuousLinearMap.continuous.comp
        ((continuous_meanFieldMean Φ d m_prior P_prior m₀ P₀).sub
          (continuous_const (y := m_prior)))))).neg

open scoped Matrix.Norms.Frobenius in
private lemma existsUnique_meanFieldPropagator (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (m₀ : EuclideanSpace ℝ (Fin D)) {P₀ : Matrix (Fin D) (Fin D) ℝ} (hP₀ : P₀.PosSemidef) :
    ∃ A : ℝ → Matrix (Fin D) (Fin D) ℝ, ODE.IsGlobalODESolutionIci (fun s X ↦
        meanFieldLinGen Φ P_prior (meanFieldMean Φ d m_prior P_prior m₀ P₀ s)
          (meanFieldCov Φ d m_prior P_prior m₀ P₀ s) * X) 1 A ∧
      ∀ B : ℝ → Matrix (Fin D) (Fin D) ℝ, ODE.IsGlobalODESolutionIci (fun s X ↦
          meanFieldLinGen Φ P_prior (meanFieldMean Φ d m_prior P_prior m₀ P₀ s)
            (meanFieldCov Φ d m_prior P_prior m₀ P₀ s) * X) 1 B → Set.EqOn B A (Set.Ici 0) :=
  let hL := (continuous_meanFieldLinGen_traj Φ d m_prior P_prior m₀ hP₀).continuousOn (s := Ici 0)
  ODE.existsUnique_isGlobalODESolutionIci (f := fun s X ↦ meanFieldLinGen Φ P_prior
      (meanFieldMean Φ d m_prior P_prior m₀ P₀ s) (meanFieldCov Φ d m_prior P_prior m₀ P₀ s) * X)
    hL.norm (fun X ↦ hL.mul (continuousOn_const (c := X)))
    (fun _ _ u w ↦ by rw [← Matrix.mul_sub]; exact norm_mul_le _ (u - w)) 1

/-- Linear propagator matrix `A_s` solving `dA_s/ds = L(m_s, P_s) * A_s` with `A_0 = 1`. -/
def meanFieldPropagator (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (m₀ : EuclideanSpace ℝ (Fin D)) (P₀ : Matrix (Fin D) (Fin D) ℝ) (s : ℝ) :
    Matrix (Fin D) (Fin D) ℝ := by
  classical
  exact if h : P_prior.PosDef ∧ P₀.PosSemidef ∧ 0 ≤ s then
    (existsUnique_meanFieldPropagator Φ d m_prior P_prior m₀ h.2.1).choose s else 1

/-- Initial condition `meanFieldPropagator ... 0 = 1`. -/
@[simp] theorem meanFieldPropagator_zero (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (m₀ : EuclideanSpace ℝ (Fin D)) (P₀ : Matrix (Fin D) (Fin D) ℝ) :
    meanFieldPropagator Φ d m_prior P_prior m₀ P₀ 0 = 1 := by
  classical
  dsimp only [meanFieldPropagator]; split_ifs with h
  · open scoped Matrix.Norms.Frobenius in
    exact (existsUnique_meanFieldPropagator Φ d m_prior P_prior m₀ h.2.1).choose_spec.1.apply_zero
  · rfl

open scoped Matrix.Norms.Frobenius in
/-- `meanFieldPropagator` solves `dA_s/ds = L(m_s, P_s) * A_s`, `A_0 = 1` on `[0, ∞)`. -/
theorem isGlobalODESolutionIci_meanFieldPropagator {P_prior : Matrix (Fin D) (Fin D) ℝ}
    (hPprior : P_prior.PosDef) (m₀ : EuclideanSpace ℝ (Fin D))
    {P₀ : Matrix (Fin D) (Fin D) ℝ} (hP₀ : P₀.PosSemidef) :
    ODE.IsGlobalODESolutionIci
      (fun s X ↦ meanFieldLinGen Φ P_prior (meanFieldMean Φ d m_prior P_prior m₀ P₀ s)
        (meanFieldCov Φ d m_prior P_prior m₀ P₀ s) * X)
      1 (meanFieldPropagator Φ d m_prior P_prior m₀ P₀) := by
  classical
  have hA := (existsUnique_meanFieldPropagator Φ d m_prior P_prior m₀ hP₀).choose_spec.1
  have heq : Set.EqOn (meanFieldPropagator Φ d m_prior P_prior m₀ P₀)
      (existsUnique_meanFieldPropagator Φ d m_prior P_prior m₀ hP₀).choose (Set.Ici 0) :=
    fun s (hs : 0 ≤ s) ↦ by simp [meanFieldPropagator, hPprior, hP₀, hs]
  exact ⟨hA.continuousOn.congr heq, meanFieldPropagator_zero Φ d m_prior P_prior m₀ P₀,
    fun s hs ↦ ((hA.hasDerivWithinAt hs).congr heq (heq hs)).congr_deriv (by rw [heq hs])⟩

/-- Global continuity of `s ↦ meanFieldPropagator Φ d m_prior P_prior m₀ P₀ s` on `ℝ`. -/
theorem continuous_meanFieldPropagator (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (m₀ : EuclideanSpace ℝ (Fin D)) (P₀ : Matrix (Fin D) (Fin D) ℝ) :
    Continuous (meanFieldPropagator Φ d m_prior P_prior m₀ P₀) := by
  classical
  by_cases h : P_prior.PosDef ∧ P₀.PosSemidef
  · refine continuous_clamp_Ici_of (by open scoped Matrix.Norms.Frobenius in
      exact (isGlobalODESolutionIci_meanFieldPropagator Φ d m_prior h.1 m₀ h.2).continuousOn)
      fun s hs ↦ by rw [meanFieldPropagator_zero]; simp [meanFieldPropagator, hs.not_ge]
  · exact (continuous_const (y := (1 : Matrix (Fin D) (Fin D) ℝ))).congr fun s ↦ by simp
      [meanFieldPropagator, show ¬ (P_prior.PosDef ∧ P₀.PosSemidef ∧ 0 ≤ s) from
        fun hc ↦ h ⟨hc.1, hc.2.1⟩]

/-- **Exact covariance congruence identity**: `A_s P₀ A_sᵀ = P_s` for all `s ≥ 0`. -/
theorem meanFieldPropagator_cov_conj {P_prior : Matrix (Fin D) (Fin D) ℝ}
    (hPprior : P_prior.PosDef) (m₀ : EuclideanSpace ℝ (Fin D))
    {P₀ : Matrix (Fin D) (Fin D) ℝ} (hP₀ : P₀.PosSemidef) {s : ℝ} (hs : 0 ≤ s) :
    meanFieldPropagator Φ d m_prior P_prior m₀ P₀ s * P₀ *
      (meanFieldPropagator Φ d m_prior P_prior m₀ P₀ s)ᵀ =
      meanFieldCov Φ d m_prior P_prior m₀ P₀ s := by
  open scoped Matrix.Norms.Frobenius in
  let L : ℝ → Matrix (Fin D) (Fin D) ℝ := fun t ↦ meanFieldLinGen Φ P_prior
    (meanFieldMean Φ d m_prior P_prior m₀ P₀ t) (meanFieldCov Φ d m_prior P_prior m₀ P₀ t)
  let A := meanFieldPropagator Φ d m_prior P_prior m₀ P₀
  have hA := isGlobalODESolutionIci_meanFieldPropagator Φ d m_prior hPprior m₀ hP₀
  let f : ℝ → Matrix (Fin D) (Fin D) ℝ → Matrix (Fin D) (Fin D) ℝ := fun t X ↦ L t * X + X * (L t)ᵀ
  have hf_lip : ∀ t ∈ Set.Ici (0 : ℝ), ∀ X Y : Matrix (Fin D) (Fin D) ℝ,
      ‖f t X - f t Y‖ ≤ (2 * ‖L t‖) * ‖X - Y‖ := fun t _ X Y ↦ by
    rw [show f t X - f t Y = L t * (X - Y) + (X - Y) * (L t)ᵀ by
      dsimp only [f]; simp only [Matrix.mul_sub, Matrix.sub_mul]; abel]
    have hLT : ‖(L t)ᵀ‖ = ‖L t‖ := by
      rw [← matFrobNorm_def, ← matFrobNorm_def, matFrobNorm_transpose_eq]
    linarith [norm_add_le (L t * (X - Y)) ((X - Y) * (L t)ᵀ), norm_mul_le (L t) (X - Y),
      hLT ▸ norm_mul_le (X - Y) (L t)ᵀ]
  have hsol_A : ODE.IsGlobalODESolutionIci f P₀ (fun t ↦ A t * P₀ * (A t)ᵀ) :=
    ⟨((hA.continuousOn.mul (continuousOn_const (c := P₀))).mul
      (continuous_id.matrix_transpose.comp_continuousOn hA.continuousOn)), by simp [A],
      fun t ht ↦ hasDerivWithinAt_matrix_conj (hA.hasDerivWithinAt ht)⟩
  have hsol_P : ODE.IsGlobalODESolutionIci f P₀ (meanFieldCov Φ d m_prior P_prior m₀ P₀) :=
    ⟨continuousOn_meanFieldCov Φ d m_prior P_prior m₀ P₀,
      meanFieldCov_zero Φ d m_prior P_prior m₀ P₀, fun t ht ↦
      (hasDerivWithinAt_meanFieldCov Φ d m_prior hPprior m₀ hP₀ ht).congr_deriv <|
        (lyapunov_meanFieldCovRHS_eq hPprior.isHermitian.isSymm
          (posSemidef_meanFieldCov Φ d m_prior P_prior m₀ hP₀ t).isHermitian.isSymm _).symm⟩
  exact ODE.eqOn_of_isGlobalODESolutionIci ((continuousOn_const (c := 2)).mul
    (continuous_meanFieldLinGen_traj Φ d m_prior P_prior m₀ hP₀).norm.continuousOn)
    hf_lip hsol_A hsol_P hs

/-- Affine decomposition of `aldiMeanFieldParticleRHS` when `P.PosSemidef`. -/
theorem aldiMeanFieldParticleRHS_eq_meanRHS_add_linGen (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (m : EuclideanSpace ℝ (Fin D)) {P : Matrix (Fin D) (Fin D) ℝ} (hP : P.PosSemidef)
    (x : EuclideanSpace ℝ (Fin D)) :
    aldiMeanFieldParticleRHS Φ d m_prior P_prior m P x =
      meanFieldMeanRHS Φ d m_prior P_prior m P +
        (meanFieldLinGen Φ P_prior m P).toEuclideanLin (x - m) := by
  rw [aldiMeanFieldParticleRHS_eq Φ d m_prior P_prior m hP x, meanFieldMeanRHS_def,
    meanFieldLinGen_def, show x + m - (2 : ℝ) • m_prior = (x - m) + (2 : ℝ) • (m - m_prior) by
      rw [two_smul, two_smul]; abel]
  simp only [map_sub, map_add, map_smul, Matrix.toLpLin_one, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, toEuclideanLin_mul',
    LinearMap.comp_apply]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
  ring

open scoped Matrix.Norms.Frobenius in
private lemma isGlobalODESolutionIci_affine {P_prior : Matrix (Fin D) (Fin D) ℝ}
    (hPprior : P_prior.PosDef) (m₀ : EuclideanSpace ℝ (Fin D))
    {P₀ : Matrix (Fin D) (Fin D) ℝ} (hP₀ : P₀.PosSemidef) (η₀ : EuclideanSpace ℝ (Fin D)) :
    ODE.IsGlobalODESolutionIci (fun s x ↦ aldiMeanFieldParticleRHS Φ d m_prior P_prior
      (meanFieldMean Φ d m_prior P_prior m₀ P₀ s)
      (meanFieldCov Φ d m_prior P_prior m₀ P₀ s) x) η₀
      (fun s ↦ meanFieldMean Φ d m_prior P_prior m₀ P₀ s +
        (meanFieldPropagator Φ d m_prior P_prior m₀ P₀ s).toEuclideanLin (η₀ - m₀)) := by
  have hA_sol := isGlobalODESolutionIci_meanFieldPropagator Φ d m_prior hPprior m₀ hP₀
  refine ⟨((continuous_meanFieldMean Φ d m_prior P_prior m₀ P₀).add
    (continuous_toEuclideanLin_apply (continuous_meanFieldPropagator Φ d m_prior P_prior m₀ P₀)
      (continuous_const (y := η₀ - m₀)))).continuousOn, by simp, fun s hs ↦ ?_⟩
  refine ((hasDerivWithinAt_meanFieldMean Φ d m_prior hPprior m₀ hP₀ hs).add
    (hasDerivWithinAt_toEuclideanLin_const (hA_sol.hasDerivWithinAt hs) (η₀ - m₀))).congr_deriv ?_
  dsimp only; rw [aldiMeanFieldParticleRHS_eq_meanRHS_add_linGen Φ d m_prior P_prior _
    (posSemidef_meanFieldCov Φ d m_prior P_prior m₀ hP₀ s), add_sub_cancel_left,
    toEuclideanLin_mul', LinearMap.comp_apply]

/-- **Proposition 5 Part 2 (`prop:ips_existence`, `equ:aldi mf particles`)**: unique global
mean-field particle ODE solution on `[0, ∞)` for `P_prior.PosDef` and `P₀.PosSemidef`. -/
theorem existsUnique_global_aldiMeanFieldParticleODE {P_prior : Matrix (Fin D) (Fin D) ℝ}
    (hPprior : P_prior.PosDef) (m₀ : EuclideanSpace ℝ (Fin D))
    {P₀ : Matrix (Fin D) (Fin D) ℝ} (hP₀ : P₀.PosSemidef) (η₀ : EuclideanSpace ℝ (Fin D)) :
    ∃ η : ℝ → EuclideanSpace ℝ (Fin D),
      ODE.IsGlobalODESolutionIci (fun s x ↦ aldiMeanFieldParticleRHS Φ d m_prior P_prior
        (meanFieldMean Φ d m_prior P_prior m₀ P₀ s)
        (meanFieldCov Φ d m_prior P_prior m₀ P₀ s) x) η₀ η ∧
      ∀ ζ : ℝ → EuclideanSpace ℝ (Fin D),
        ODE.IsGlobalODESolutionIci (fun s x ↦ aldiMeanFieldParticleRHS Φ d m_prior P_prior
          (meanFieldMean Φ d m_prior P_prior m₀ P₀ s)
          (meanFieldCov Φ d m_prior P_prior m₀ P₀ s) x) η₀ ζ → Set.EqOn ζ η (Set.Ici 0) := by
  open scoped Matrix.Norms.Frobenius in
  refine ⟨_, isGlobalODESolutionIci_affine Φ d m_prior hPprior m₀ hP₀ η₀, fun ζ hζ ↦
    ODE.eqOn_of_isGlobalODESolutionIci
      (continuous_meanFieldLinGen_traj Φ d m_prior P_prior m₀ hP₀).norm.continuousOn
      (fun s _ u w ↦ ?_) hζ (isGlobalODESolutionIci_affine Φ d m_prior hPprior m₀ hP₀ η₀)⟩
  have hpsd := posSemidef_meanFieldCov Φ d m_prior P_prior m₀ hP₀ s
  rw [aldiMeanFieldParticleRHS_eq_meanRHS_add_linGen Φ d m_prior P_prior _ hpsd u,
    aldiMeanFieldParticleRHS_eq_meanRHS_add_linGen Φ d m_prior P_prior _ hpsd w,
    add_sub_add_left_eq_sub, ← map_sub, sub_sub_sub_cancel_right]
  exact (norm_toEuclideanLin_le _ (u - w)).trans (mul_le_mul_of_nonneg_right
    ((matOpNorm_le_matFrobNorm _).trans_eq (matFrobNorm_def _)) (norm_nonneg _))

/-- Canonical global mean-field particle flow `(s, η₀) ↦ η_s` (`equ:aldi mf particles`). -/
def aldiMeanFieldFlow (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (m₀ : EuclideanSpace ℝ (Fin D)) (P₀ : Matrix (Fin D) (Fin D) ℝ)
    (s : ℝ) (η₀ : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) := by
  classical
  exact if h : P_prior.PosDef ∧ P₀.PosSemidef ∧ 0 ≤ s then
    (existsUnique_global_aldiMeanFieldParticleODE Φ d m_prior h.1 m₀ h.2.1 η₀).choose s else η₀

/-- Initial condition `aldiMeanFieldFlow ... 0 η₀ = η₀`. -/
@[simp] theorem aldiMeanFieldFlow_zero (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (m₀ : EuclideanSpace ℝ (Fin D)) (P₀ : Matrix (Fin D) (Fin D) ℝ)
    (η₀ : EuclideanSpace ℝ (Fin D)) : aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ 0 η₀ = η₀ := by
  classical
  dsimp only [aldiMeanFieldFlow]; split_ifs with h
  · exact (existsUnique_global_aldiMeanFieldParticleODE
      Φ d m_prior h.1 m₀ h.2.1 η₀).choose_spec.1.apply_zero
  · rfl

/-- `s ↦ aldiMeanFieldFlow ... s η₀` solves the mean-field particle ODE on `[0, ∞)`. -/
theorem isGlobalODESolutionIci_aldiMeanFieldFlow {P_prior : Matrix (Fin D) (Fin D) ℝ}
    (hPprior : P_prior.PosDef) (m₀ : EuclideanSpace ℝ (Fin D))
    {P₀ : Matrix (Fin D) (Fin D) ℝ} (hP₀ : P₀.PosSemidef) (η₀ : EuclideanSpace ℝ (Fin D)) :
    ODE.IsGlobalODESolutionIci (fun s x ↦ aldiMeanFieldParticleRHS Φ d m_prior P_prior
      (meanFieldMean Φ d m_prior P_prior m₀ P₀ s)
      (meanFieldCov Φ d m_prior P_prior m₀ P₀ s) x) η₀
      (fun s ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s η₀) := by
  classical
  have hsol := (existsUnique_global_aldiMeanFieldParticleODE
    Φ d m_prior hPprior m₀ hP₀ η₀).choose_spec.1
  have heq : Set.EqOn (fun s ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s η₀)
      (existsUnique_global_aldiMeanFieldParticleODE Φ d m_prior hPprior m₀ hP₀ η₀).choose
      (Set.Ici 0) := fun s (hs : 0 ≤ s) ↦ by simp [aldiMeanFieldFlow, hPprior, hP₀, hs]
  exact ⟨hsol.continuousOn.congr heq, aldiMeanFieldFlow_zero Φ d m_prior P_prior m₀ P₀ η₀,
    fun s hs ↦ ((hsol.hasDerivWithinAt hs).congr heq (heq hs)).congr_deriv (by rw [heq hs])⟩

/-- Forward derivative of `aldiMeanFieldFlow` within `Set.Ici 0` for `0 ≤ s`. -/
theorem hasDerivWithinAt_aldiMeanFieldFlow {P_prior : Matrix (Fin D) (Fin D) ℝ}
    (hPprior : P_prior.PosDef) (m₀ : EuclideanSpace ℝ (Fin D))
    {P₀ : Matrix (Fin D) (Fin D) ℝ} (hP₀ : P₀.PosSemidef)
    (η₀ : EuclideanSpace ℝ (Fin D)) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun t ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ t η₀)
      (aldiMeanFieldParticleRHS Φ d m_prior P_prior
        (meanFieldMean Φ d m_prior P_prior m₀ P₀ s)
        (meanFieldCov Φ d m_prior P_prior m₀ P₀ s)
        (aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s η₀)) (Set.Ici 0) s :=
  (isGlobalODESolutionIci_aldiMeanFieldFlow Φ d m_prior hPprior m₀ hP₀ η₀).hasDerivWithinAt hs

/-- Two-sided derivative of `aldiMeanFieldFlow` at `0 < s`. -/
theorem hasDerivAt_aldiMeanFieldFlow {P_prior : Matrix (Fin D) (Fin D) ℝ}
    (hPprior : P_prior.PosDef) (m₀ : EuclideanSpace ℝ (Fin D))
    {P₀ : Matrix (Fin D) (Fin D) ℝ} (hP₀ : P₀.PosSemidef)
    (η₀ : EuclideanSpace ℝ (Fin D)) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ t η₀)
      (aldiMeanFieldParticleRHS Φ d m_prior P_prior
        (meanFieldMean Φ d m_prior P_prior m₀ P₀ s)
        (meanFieldCov Φ d m_prior P_prior m₀ P₀ s)
        (aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s η₀)) s :=
  (isGlobalODESolutionIci_aldiMeanFieldFlow Φ d m_prior hPprior m₀ hP₀ η₀).hasDerivAt hs

/-- **Exact affine flow formula**: `η_s(η₀) = m_s + A_s (η₀ - m₀)` for `0 ≤ s`. -/
theorem aldiMeanFieldFlow_eq_affine {P_prior : Matrix (Fin D) (Fin D) ℝ}
    (hPprior : P_prior.PosDef) (m₀ : EuclideanSpace ℝ (Fin D))
    {P₀ : Matrix (Fin D) (Fin D) ℝ} (hP₀ : P₀.PosSemidef) {s : ℝ} (hs : 0 ≤ s)
    (η₀ : EuclideanSpace ℝ (Fin D)) :
    aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s η₀ =
      meanFieldMean Φ d m_prior P_prior m₀ P₀ s +
        (meanFieldPropagator Φ d m_prior P_prior m₀ P₀ s).toEuclideanLin (η₀ - m₀) := by
  have huniq := (existsUnique_global_aldiMeanFieldParticleODE
    Φ d m_prior hPprior m₀ hP₀ η₀).choose_spec.2
  exact (huniq _ (isGlobalODESolutionIci_aldiMeanFieldFlow Φ d m_prior hPprior m₀ hP₀ η₀) hs).trans
    (huniq _ (isGlobalODESolutionIci_affine Φ d m_prior hPprior m₀ hP₀ η₀) hs).symm

private lemma aldiMeanFieldFlow_eq_affine_all (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (m₀ : EuclideanSpace ℝ (Fin D)) (P₀ : Matrix (Fin D) (Fin D) ℝ)
    (s : ℝ) (η₀ : EuclideanSpace ℝ (Fin D)) :
    aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s η₀ =
      meanFieldMean Φ d m_prior P_prior m₀ P₀ s +
        (meanFieldPropagator Φ d m_prior P_prior m₀ P₀ s).toEuclideanLin (η₀ - m₀) := by
  classical
  by_cases h : P_prior.PosDef ∧ P₀.PosSemidef ∧ 0 ≤ s
  · exact aldiMeanFieldFlow_eq_affine Φ d m_prior h.1 m₀ h.2.1 h.2.2 η₀
  · rw [meanFieldMean_eq_of_not _ _ _ _ _ _ h]
    simp [aldiMeanFieldFlow, meanFieldPropagator, h]

section FlowRegularity

variable (P_prior : Matrix (Fin D) (Fin D) ℝ) (m₀ : EuclideanSpace ℝ (Fin D))
  (P₀ : Matrix (Fin D) (Fin D) ℝ)

/-- Joint continuity of `(s, η₀) ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s η₀`. -/
theorem continuous_uncurry_aldiMeanFieldFlow :
    Continuous (Function.uncurry (aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀)) :=
  (((continuous_meanFieldMean Φ d m_prior P_prior m₀ P₀).comp continuous_fst).add
    (continuous_toEuclideanLin_apply
      ((continuous_meanFieldPropagator Φ d m_prior P_prior m₀ P₀).comp continuous_fst)
      (continuous_snd.sub (continuous_const (y := m₀))))).congr fun p ↦
    (aldiMeanFieldFlow_eq_affine_all Φ d m_prior P_prior m₀ P₀ p.1 p.2).symm

/-- Joint continuity of `uncurry aldiMeanFieldFlow` on `Set.Ici 0 ×ˢ Set.univ`. -/
theorem continuousOn_uncurry_aldiMeanFieldFlow :
    ContinuousOn (Function.uncurry (aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀))
      (Set.Ici 0 ×ˢ Set.univ) :=
  (continuous_uncurry_aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀).continuousOn

/-- Spatial continuity of `aldiMeanFieldFlow ... s` for every `s : ℝ`. -/
theorem continuous_aldiMeanFieldFlow (s : ℝ) :
    Continuous (aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s) :=
  (continuous_uncurry_aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀).comp
    ((continuous_const (y := s)).prodMk continuous_id)

/-- Spatial Borel measurability of `aldiMeanFieldFlow ... s` for every `s : ℝ`. -/
theorem measurable_aldiMeanFieldFlow (s : ℝ) :
    Measurable (aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s) :=
  (continuous_aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s).measurable

end FlowRegularity

/-- **Gaussian law propagation**: pushing forward `N(m₀, P₀)` yields `meanFieldMeasure`. -/
theorem map_aldiMeanFieldFlow_multivariateGaussian {P_prior : Matrix (Fin D) (Fin D) ℝ}
    (hPprior : P_prior.PosDef) (m₀ : EuclideanSpace ℝ (Fin D))
    {P₀ : Matrix (Fin D) (Fin D) ℝ} (hP₀ : P₀.PosSemidef) {s : ℝ} (hs : 0 ≤ s) :
    (multivariateGaussian m₀ P₀).map (aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s) =
      meanFieldMeasure Φ d m_prior P_prior m₀ P₀ s := by
  let A := meanFieldPropagator Φ d m_prior P_prior m₀ P₀ s
  let m_s := meanFieldMean Φ d m_prior P_prior m₀ P₀ s; let c := m_s - A.toEuclideanLin m₀
  have hfn : aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s = fun x ↦ A.toEuclideanLin x + c := by
    ext x i; rw [aldiMeanFieldFlow_eq_affine Φ d m_prior hPprior m₀ hP₀ hs x]
    dsimp only [A, m_s, c]; rw [map_sub]; abel_nf
  rw [hfn, TauCeti.Probability.map_affine_multivariateGaussian m₀ hP₀ A c,
    show A.toEuclideanLin m₀ + c = m_s by dsimp only [c]; abel,
    meanFieldPropagator_cov_conj Φ d m_prior hPprior m₀ hP₀ hs, meanFieldMeasure_def]

/-- **Gaussian law propagation**: `aldiMeanFieldFlow` is measure-preserving. -/
theorem measurePreserving_aldiMeanFieldFlow {P_prior : Matrix (Fin D) (Fin D) ℝ}
    (hPprior : P_prior.PosDef) (m₀ : EuclideanSpace ℝ (Fin D))
    {P₀ : Matrix (Fin D) (Fin D) ℝ} (hP₀ : P₀.PosSemidef) {s : ℝ} (hs : 0 ≤ s) :
    MeasurePreserving (aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s)
      (multivariateGaussian m₀ P₀) (meanFieldMeasure Φ d m_prior P_prior m₀ P₀ s) :=
  ⟨measurable_aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s,
    map_aldiMeanFieldFlow_multivariateGaussian Φ d m_prior hPprior m₀ hP₀ hs⟩

/-- **Product i.i.d. Gaussian law propagation**: componentwise `aldiMeanFieldFlow` preserves
product Gaussian laws. -/
theorem measurePreserving_pi_aldiMeanFieldFlow {J : ℕ} {P_prior : Matrix (Fin D) (Fin D) ℝ}
    (hPprior : P_prior.PosDef) (m₀ : EuclideanSpace ℝ (Fin D))
    {P₀ : Matrix (Fin D) (Fin D) ℝ} (hP₀ : P₀.PosSemidef) {s : ℝ} (hs : 0 ≤ s) :
    MeasurePreserving
      (fun (ω : Fin J → EuclideanSpace ℝ (Fin D)) j ↦
        aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j))
      (Measure.pi fun _ ↦ multivariateGaussian m₀ P₀)
      (Measure.pi fun _ ↦ meanFieldMeasure Φ d m_prior P_prior m₀ P₀ s) :=
  MeasureTheory.measurePreserving_pi _ _ fun _ ↦
    measurePreserving_aldiMeanFieldFlow Φ d m_prior hPprior m₀ hP₀ hs

/-- **Weak continuity-equation PDE (`Proposition 2`, `Proposition 4`, `prop:mfl_odes_existence`,
`equ:second_order_mf_pde`)**: `meanFieldMeasure` solves the continuity equation for `aldiDrift`. -/
theorem isContinuityEquation_meanFieldMeasure {P_prior : Matrix (Fin D) (Fin D) ℝ}
    (hPprior : P_prior.PosDef) (m₀ : EuclideanSpace ℝ (Fin D))
    {P₀ : Matrix (Fin D) (Fin D) ℝ} (hP₀ : P₀.PosSemidef)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    TauCeti.IsContinuityEquation (meanFieldMeasure Φ d m_prior P_prior m₀ P₀)
      (fun s x ↦ aldiDrift Φ d m_prior P_prior
        (meanFieldMeasure Φ d m_prior P_prior m₀ P₀ s) x) a b := by
  let P0 := multivariateGaussian m₀ P₀; let μ := meanFieldMeasure Φ d m_prior P_prior m₀ P₀
  let m := meanFieldMean Φ d m_prior P_prior m₀ P₀; let P := meanFieldCov Φ d m_prior P_prior m₀ P₀
  let A := meanFieldPropagator Φ d m_prior P_prior m₀ P₀
  let L := fun s ↦ meanFieldLinGen Φ P_prior (m s) (P s)
  let v := fun s x ↦ aldiDrift Φ d m_prior P_prior (μ s) x
  let γ := fun ω s ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s ω
  have hv_part : ∀ s x, aldiMeanFieldParticleRHS Φ d m_prior P_prior (m s) (P s) x = v s x :=
    fun s x ↦ by dsimp only [v, μ, m, P]; rw [aldiMeanFieldParticleRHS_def, meanFieldMeasure_def]
  have hmap_all : (fun t ↦ P0.map (γ · t)) = μ := by
    ext t : 1; by_cases ht : 0 ≤ t
    · exact map_aldiMeanFieldFlow_multivariateGaussian Φ d m_prior hPprior m₀ hP₀ ht
    · classical
      have hnot : ¬ (P_prior.PosDef ∧ P₀.PosSemidef ∧ 0 ≤ t) := fun hc ↦ ht hc.2.2
      have hγt : (γ · t) = id := by ext ω i; simp [γ, aldiMeanFieldFlow, hnot]
      simp [hγt, μ, P0, meanFieldMeasure_def, meanFieldMean_eq_of_not _ _ _ _ _ _ hnot,
        meanFieldCov_eq_of_not _ _ _ _ _ _ hnot]
  have hv_eq : ∀ s x, v s x = meanFieldMeanRHS Φ d m_prior P_prior (m s) (P s) +
      (L s).toEuclideanLin (x - m s) := fun s x ↦ (hv_part s x) ▸
    aldiMeanFieldParticleRHS_eq_meanRHS_add_linGen Φ d m_prior P_prior (m s)
      (posSemidef_meanFieldCov Φ d m_prior P_prior m₀ hP₀ s) x
  have hv_cont : Continuous (Function.uncurry v) :=
    (((continuous_meanFieldMeanRHS_traj Φ d m_prior P_prior m₀ hP₀).comp continuous_fst).add
      (continuous_toEuclideanLin_apply ((continuous_meanFieldLinGen_traj Φ d m_prior P_prior
        m₀ hP₀).comp continuous_fst) (continuous_snd.sub ((continuous_meanFieldMean Φ d m_prior
        P_prior m₀ P₀).comp continuous_fst)))).congr fun p ↦ (hv_eq p.1 p.2).symm
  obtain ⟨C1, hC1⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (continuous_meanFieldMeanRHS_traj Φ d m_prior P_prior m₀ hP₀).continuousOn
  have hLA_cont : Continuous (fun t ↦ matFrobNorm (L t * A t)) := by
    open scoped Matrix.Norms.Frobenius in
    exact (((continuous_meanFieldLinGen_traj Φ d m_prior P_prior m₀ hP₀).mul
      (continuous_meanFieldPropagator Φ d m_prior P_prior m₀ P₀)).norm).congr fun t ↦
      (matFrobNorm_def (L t * A t)).symm
  obtain ⟨C2, hC2⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hLA_cont.continuousOn
  let M1 := max C1 0; let M2 := max C2 0
  have hvγ_bd : ∀ ω, ∀ t ∈ Set.Icc a b, ‖v t (γ ω t)‖ ≤ M1 + M2 * ‖ω - m₀‖ := fun ω t ht ↦ by
    have hγ_sub : γ ω t - m t = (A t).toEuclideanLin (ω - m₀) := by
      dsimp only [γ, m, A]
      rw [aldiMeanFieldFlow_eq_affine_all Φ d m_prior P_prior m₀ P₀ t ω, add_sub_cancel_left]
    rw [hv_eq t (γ ω t), hγ_sub, ← LinearMap.comp_apply, ← toEuclideanLin_mul']
    have h2 : matFrobNorm (L t * A t) ≤ M2 :=
      (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hC2 t ht).trans (le_max_left C2 0))
    exact (norm_add_le _ _).trans (add_le_add ((hC1 t ht).trans (le_max_left C1 0))
      ((norm_toEuclideanLin_le _ _).trans
        (mul_le_mul_of_nonneg_right ((matOpNorm_le_matFrobNorm _).trans h2) (norm_nonneg _))))
  change TauCeti.IsContinuityEquation μ v a b; rw [← hmap_all]
  refine TauCeti.isContinuityEquation_map P0 ((continuous_uncurry_aldiMeanFieldFlow Φ d m_prior
    P_prior m₀ P₀).comp continuous_swap).measurable hv_cont.measurable (.of_forall fun ω ↦ ?_)
    (.of_forall fun ω ↦ .of_forall fun t ht ↦ (hasDerivAt_aldiMeanFieldFlow Φ d m_prior hPprior
      m₀ hP₀ ω (ha.trans_lt ht.1)).congr_deriv (hv_part t (γ ω t))) ?_
  · let Kω : ℝ≥0 := ⟨M1 + M2 * ‖ω - m₀‖, add_nonneg (le_max_right _ _)
      (mul_nonneg (le_max_right _ _) (norm_nonneg _))⟩
    have hlip : LipschitzOnWith Kω (γ ω) (Set.Icc a b) :=
      (convex_Icc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le (fun t ht ↦
        ((hasDerivWithinAt_aldiMeanFieldFlow Φ d m_prior hPprior m₀ hP₀ ω (ha.trans ht.1)).mono
          (fun r (hr : r ∈ Set.Icc a b) ↦ ha.trans hr.1)).congr_deriv (hv_part t (γ ω t)))
        fun t ht ↦ NNReal.coe_le_coe.mp (hvγ_bd ω t ht)
    rw [← Set.uIcc_of_le hab] at hlip; exact hlip.absolutelyContinuousOnInterval
  · let B : EuclideanSpace ℝ (Fin D) → ℝ := fun ω ↦ M1 + M2 * ‖ω - m₀‖
    have hB_int : Integrable B P0 := (integrable_const M1).add
      (((IsGaussian.integrable_id (μ := P0)).sub (integrable_const m₀)).norm.const_mul M2)
    have hstep : ∀ ω, ∫⁻ t in Set.Ioo a b, ‖v t (γ ω t)‖ₑ ≤
        ENNReal.ofReal (B ω) * volume (Set.Ioo a b) := fun ω ↦ (setLIntegral_mono
      measurable_const fun t ht ↦ by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hvγ_bd ω t (Ioo_subset_Icc_self ht))).trans_eq
      (setLIntegral_const _ _)
    have hB_meas : Measurable (fun ω ↦ ENNReal.ofReal (B ω)) :=
      (measurable_const.add ((measurable_id.sub measurable_const).norm.const_mul M2)).ennreal_ofReal
    refine (lintegral_mono hstep).trans_lt ?_
    rw [lintegral_mul_const _ hB_meas, show (fun ω ↦ ENNReal.ofReal (B ω)) = fun ω ↦ ‖B ω‖ₑ from
      funext fun ω ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (add_nonneg (le_max_right _ _)
        (mul_nonneg (le_max_right _ _) (norm_nonneg _)))]]
    exact ENNReal.mul_lt_top hB_int.hasFiniteIntegral measure_Ioo_lt_top

end MeanFieldParticleFlowAndPDE

section ContinuityPDEUniqueness

variable {D N : ℕ} (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
  (m_prior : EuclideanSpace ℝ (Fin D))

/-- `meanFieldMeasure` wrapped as a `FiniteMeasure` curve. -/
def meanFieldFiniteMeasure (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (m₀ : EuclideanSpace ℝ (Fin D)) (P₀ : Matrix (Fin D) (Fin D) ℝ) (s : ℝ) :
    FiniteMeasure (EuclideanSpace ℝ (Fin D)) :=
  ⟨meanFieldMeasure Φ d m_prior P_prior m₀ P₀ s, inferInstance⟩

@[simp] theorem meanFieldFiniteMeasure_coe (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (m₀ : EuclideanSpace ℝ (Fin D)) (P₀ : Matrix (Fin D) (Fin D) ℝ) (s : ℝ) :
    (meanFieldFiniteMeasure Φ d m_prior P_prior m₀ P₀ s :
      Measure (EuclideanSpace ℝ (Fin D))) =
      meanFieldMeasure Φ d m_prior P_prior m₀ P₀ s := by
  dsimp [meanFieldFiniteMeasure]

private lemma meanFieldMeasure_eq_map_aldiMeanFieldFlow (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (m₀ : EuclideanSpace ℝ (Fin D)) (P₀ : Matrix (Fin D) (Fin D) ℝ) (s : ℝ) :
    meanFieldMeasure Φ d m_prior P_prior m₀ P₀ s =
      (multivariateGaussian m₀ P₀).map
        (aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s) := by
  classical
  by_cases h : P_prior.PosDef ∧ P₀.PosSemidef ∧ 0 ≤ s
  · exact (map_aldiMeanFieldFlow_multivariateGaussian Φ d m_prior h.1 m₀ h.2.1 h.2.2).symm
  · have hflow : aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s = id := by
      ext ω i; simp [aldiMeanFieldFlow, h]
    rw [hflow, Measure.map_id, meanFieldMeasure_def,
      meanFieldMean_eq_of_not Φ d m_prior P_prior m₀ P₀ h,
      meanFieldCov_eq_of_not Φ d m_prior P_prior m₀ P₀ h]

/-- Global narrow continuity of `s ↦ meanFieldFiniteMeasure Φ d m_prior P_prior m₀ P₀ s`. -/
theorem continuous_meanFieldFiniteMeasure (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (m₀ : EuclideanSpace ℝ (Fin D)) (P₀ : Matrix (Fin D) (Fin D) ℝ) :
    Continuous (meanFieldFiniteMeasure Φ d m_prior P_prior m₀ P₀) := by
  rw [FiniteMeasure.continuous_iff_forall_continuous_integral]
  intro f
  rw [continuous_iff_continuousAt]
  intro s₀
  have hfn : (fun s ↦ ∫ x, f x ∂(meanFieldFiniteMeasure Φ d m_prior P_prior m₀ P₀ s :
      Measure (EuclideanSpace ℝ (Fin D)))) =
      fun s ↦ ∫ ω, f (aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s ω)
        ∂(multivariateGaussian m₀ P₀) := by
    ext s
    rw [meanFieldFiniteMeasure_coe,
      meanFieldMeasure_eq_map_aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s,
      integral_map (continuous_aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s).aemeasurable
        f.continuous.aestronglyMeasurable]
  rw [hfn]
  refine MeasureTheory.continuousAt_of_dominated (bound := fun _ ↦ ‖f‖) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun s ↦
      (f.continuous.comp (continuous_aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s)
        ).aestronglyMeasurable
  · exact Eventually.of_forall fun _ ↦ Eventually.of_forall fun ω ↦
      f.norm_coe_le_norm (aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ _ ω)
  · exact integrable_const ‖f‖
  · refine Eventually.of_forall fun ω ↦ f.continuous.continuousAt.comp ?_
    exact ((continuous_uncurry_aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀).comp
      (continuous_id.prodMk continuous_const)).continuousAt

/-- Uniform second-moment integrability and bound for `meanFieldMeasure` on `[0, T]`. -/
theorem exists_bound_integral_sq_meanFieldMeasure (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (m₀ : EuclideanSpace ℝ (Fin D)) {P₀ : Matrix (Fin D) (Fin D) ℝ} (hP₀ : P₀.PosSemidef)
    (T : ℝ) :
    ∃ M : ℝ, ∀ s ∈ Set.Icc 0 T,
      Integrable (fun x : EuclideanSpace ℝ (Fin D) ↦ ‖x‖ ^ 2)
        (meanFieldMeasure Φ d m_prior P_prior m₀ P₀ s) ∧
      ∫ x, ‖x‖ ^ 2 ∂(meanFieldMeasure Φ d m_prior P_prior m₀ P₀ s) ≤ M := by
  have hcont : Continuous (fun s ↦
      ‖meanFieldMean Φ d m_prior P_prior m₀ P₀ s‖ ^ 2 +
        (meanFieldCov Φ d m_prior P_prior m₀ P₀ s).trace) := by
    refine ((continuous_meanFieldMean Φ d m_prior P_prior m₀ P₀).norm.pow 2).add ?_
    simp_rw [Matrix.trace, Matrix.diag_apply]
    exact continuous_finset_sum_aux Finset.univ fun i _ ↦
      (continuous_id.matrix_elem i i).comp (continuous_meanFieldCov Φ d m_prior P_prior m₀ P₀)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨M, fun s hs ↦ ⟨?_, ?_⟩⟩
  · exact (IsGaussian.memLp_id _ 2 (by simp)).integrable_norm_pow (by norm_num)
  · have hmem2 : MemLp id 2 (meanFieldMeasure Φ d m_prior P_prior m₀ P₀ s) :=
      IsGaussian.memLp_id _ 2 (by simp)
    have h2 := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
      (meanFieldMeasure Φ d m_prior P_prior m₀ P₀ s) hmem2 0
    simp only [sub_zero] at h2
    rw [h2, ← measureMean_def, measureMean_meanFieldMeasure, ← measureCov_def,
      measureCov_meanFieldMeasure Φ d m_prior P_prior m₀ hP₀ s]
    exact (le_abs_self _).trans (hM s hs)

open scoped Matrix.Norms.Frobenius

/-- **Weak continuity-equation PDE uniqueness (`Proposition 2`, `Proposition 4`,
`prop:mfl_odes_existence`, `equ:second_order_mf_pde`)**: any narrowly continuous curve `ν` of
finite measures on `[0, T]` with initial law `multivariateGaussian m₀ P₀`, uniform second-moment
bound on `[0, T]`, and solving the McKean–Vlasov continuity PDE `TauCeti.IsContinuityEquation` for
`aldiDrift` agrees with `meanFieldMeasure` everywhere on `[0, T]`. -/
theorem eq_meanFieldMeasure_of_isContinuityEquation
    {P_prior : Matrix (Fin D) (Fin D) ℝ} (hPprior : P_prior.PosDef)
    (m₀ : EuclideanSpace ℝ (Fin D)) {P₀ : Matrix (Fin D) (Fin D) ℝ} (hP₀ : P₀.PosSemidef)
    {ν : ℝ → FiniteMeasure (EuclideanSpace ℝ (Fin D))} {T : ℝ} (hT : 0 ≤ T)
    (hν_cont : ContinuousOn ν (Set.Icc 0 T))
    (hν_init : (ν 0 : Measure (EuclideanSpace ℝ (Fin D))) = multivariateGaussian m₀ P₀)
    (hν_mom2 : ∃ M : ℝ, ∀ s ∈ Set.Icc 0 T,
      Integrable (fun x : EuclideanSpace ℝ (Fin D) ↦ ‖x‖ ^ 2)
        (ν s : Measure (EuclideanSpace ℝ (Fin D))) ∧
      ∫ x, ‖x‖ ^ 2 ∂(ν s : Measure (EuclideanSpace ℝ (Fin D))) ≤ M)
    (hν_pde : TauCeti.IsContinuityEquation (fun s ↦ (ν s : Measure (EuclideanSpace ℝ (Fin D))))
      (fun s x ↦ aldiDrift Φ d m_prior P_prior
        (ν s : Measure (EuclideanSpace ℝ (Fin D))) x) 0 T) :
    ∀ s ∈ Set.Icc 0 T,
      (ν s : Measure (EuclideanSpace ℝ (Fin D))) =
        meanFieldMeasure Φ d m_prior P_prior m₀ P₀ s := by
  obtain ⟨M2, hm2⟩ := hν_mom2
  have hprob : ∀ s ∈ Set.Icc 0 T,
      (ν s : Measure (EuclideanSpace ℝ (Fin D))) Set.univ = 1 := fun s hs ↦ by
    rw [hν_pde.measure_univ_eq hν_cont ⟨le_rfl, hT⟩ hs, hν_init]
    exact IsProbabilityMeasure.measure_univ
  obtain ⟨K_v, hKv, _, hv_bd⟩ :=
    uniform_drift_bounds_of_integral_sq_le Φ d m_prior P_prior hprob hm2
  obtain ⟨B4, hB4, hm4⟩ := uniform_quartic_moment_of_isContinuityEquation Φ d m_prior m₀ hT hKv
    hν_cont hν_init hν_pde hv_bd
  obtain ⟨hL_cont, hc_cont⟩ := continuousOn_driftLinOf_and_driftShiftOf Φ d m_prior P_prior
    hB4 hprob hν_cont hm4
  let L_ν : ℝ → Matrix (Fin D) (Fin D) ℝ :=
    fun s ↦ driftLinOf Φ P_prior (ν s : Measure (EuclideanSpace ℝ (Fin D)))
  let c_ν : ℝ → EuclideanSpace ℝ (Fin D) :=
    fun s ↦ driftShiftOf Φ d m_prior P_prior (ν s : Measure (EuclideanSpace ℝ (Fin D)))
  obtain ⟨M, γ, hM0, hγ0, hM_cont, hγ_cont, hM_unit, hM_deriv, hγ_deriv, hgauss⟩ :=
    clampedPropagator_eq_gaussian hT m₀ hP₀ hL_cont hc_cont hν_cont hν_init
      (fun _ _ x ↦ aldiDrift_eq_driftLinOf_add_driftShiftOf Φ d m_prior P_prior _ x) hν_pde
  let m_t : ℝ → EuclideanSpace ℝ (Fin D) := fun s ↦ (M s).toEuclideanLin m₀ + γ s
  let P_t : ℝ → Matrix (Fin D) (Fin D) ℝ := fun s ↦ M s * P₀ * (M s)ᵀ
  let Q_t : ℝ → Matrix (Fin D) (Fin D) ℝ := fun s ↦
    Φ * measureExpMat (ν s : Measure (EuclideanSpace ℝ (Fin D))) (logisticWeightMat Φ) * Φᵀ +
      P_prior⁻¹
  have hPprior_symm : P_prior.IsSymm := hPprior.isHermitian.isSymm
  have hP0_symm : P₀.IsSymm := hP₀.isHermitian.isSymm
  have hPt_psd : ∀ s, (P_t s).PosSemidef := fun s ↦ by
    simpa [P_t] using hP₀.mul_mul_conjTranspose_same (M s)
  have hL_eq : ∀ s ∈ Set.Icc 0 T,
      L_ν s = (1 / 2 : ℝ) • 1 - (1 / 2 : ℝ) • (P_t s * Q_t s) := fun s hs ↦ by
    dsimp only [L_ν, P_t, Q_t]
    rw [driftLinOf_def, hgauss s hs, ← measureCov_def,
      measureCov_multivariateGaussian _ (hPt_psd s)]
  have hQ_symm : ∀ s ∈ Set.Icc 0 T, (Q_t s).IsSymm := fun s _ ↦ by
    dsimp only [Q_t]
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, (isSymm_measureExpMat_logisticWeightMat Φ _).eq,
      Matrix.transpose_nonsing_inv, hPprior_symm.eq, Matrix.mul_assoc]
  let BQ : ℝ := matOpNorm Φ ^ 2 * (1 / 4 : ℝ) + matOpNorm P_prior⁻¹
  have hQ_bd : ∀ s ∈ Set.Icc 0 T, matOpNorm (Q_t s) ≤ BQ := fun s hs ↦ by
    have : IsProbabilityMeasure (ν s : Measure (EuclideanSpace ℝ (Fin D))) := ⟨hprob s hs⟩
    dsimp only [Q_t, BQ]
    refine (matOpNorm_add_le _ _).trans (add_le_add ?_ le_rfl)
    calc matOpNorm (Φ * measureExpMat (ν s : Measure (EuclideanSpace ℝ (Fin D)))
          (logisticWeightMat Φ) * Φᵀ)
      _ ≤ matOpNorm (Φ * measureExpMat (ν s : Measure (EuclideanSpace ℝ (Fin D)))
            (logisticWeightMat Φ)) * matOpNorm Φᵀ := matOpNorm_mul_le _ _
      _ ≤ (matOpNorm Φ * matOpNorm (measureExpMat (ν s : Measure (EuclideanSpace ℝ (Fin D)))
            (logisticWeightMat Φ))) * matOpNorm Φᵀ :=
          mul_le_mul_of_nonneg_right (matOpNorm_mul_le _ _) (matOpNorm_nonneg _)
      _ = matOpNorm Φ ^ 2 * matOpNorm (measureExpMat (ν s : Measure (EuclideanSpace ℝ (Fin D)))
            (logisticWeightMat Φ)) := by rw [matOpNorm_transpose]; ring
      _ ≤ matOpNorm Φ ^ 2 * (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left (matOpNorm_measureExpMat_logisticWeightMat_le Φ _)
            (sq_nonneg _)
  have hker : ∀ s ∈ Set.Icc 0 T,
      LinearMap.ker (P_t s).toEuclideanLin = LinearMap.ker P₀.toEuclideanLin :=
    ker_conj_eq_of_inv_linear_ode hT hP0_symm hM0 hM_cont hM_unit hM_deriv hL_eq hQ_symm hQ_bd
  let S := LinearMap.ker P₀.toEuclideanLin
  have hsol_t : ODE.IsLocalForwardODESol (meanFieldRHS Φ d m_prior P_prior)
      (fixedKernelPSDSet S) (m₀, P₀) T (fun s ↦ (m_t s, P_t s)) := by
    refine ⟨hT, by simp [m_t, P_t, hM0, hγ0], fun s hs ↦ mem_fixedKernelPSDSet.mpr
      ⟨hPt_psd s, hker s hs⟩, fun s hs ↦ ?_⟩
    have hPs_psd : (P_t s).PosSemidef := hPt_psd s
    have hPs_symm : (P_t s).IsSymm := hPs_psd.isHermitian.isSymm
    have hL_lin : L_ν s = meanFieldLinGen Φ P_prior (m_t s) (P_t s) := by
      dsimp only [L_ν]
      rw [hgauss s hs]
      exact driftLinOf_multivariateGaussian Φ P_prior (m_t s) hPs_psd
    have hm_rhs : (L_ν s).toEuclideanLin (m_t s) + c_ν s =
        meanFieldMeanRHS Φ d m_prior P_prior (m_t s) (P_t s) := by
      dsimp only [L_ν, c_ν]
      rw [← aldiDrift_eq_driftLinOf_add_driftShiftOf, hgauss s hs, ← aldiMeanFieldParticleRHS_def]
      have h0 := aldiMeanFieldParticleRHS_eq_meanRHS_add_linGen Φ d m_prior P_prior (m_t s)
        hPs_psd (m_t s)
      simpa [sub_self] using h0
    have hm_d : HasDerivAt m_t (meanFieldMeanRHS Φ d m_prior P_prior (m_t s) (P_t s)) s := by
      have hm1 := hasDerivWithinAt_toEuclideanLin_const
        ((hM_deriv s hs).hasDerivWithinAt (s := Set.univ)) m₀
      rw [hasDerivWithinAt_univ] at hm1
      refine (hm1.add (hγ_deriv s hs)).congr_deriv ?_
      rw [← hm_rhs, toEuclideanLin_mul', LinearMap.comp_apply, map_add]
      abel
    have hP_d : HasDerivAt P_t (meanFieldCovRHS Φ P_prior (m_t s) (P_t s)) s := by
      have hP1 : HasDerivAt P_t (L_ν s * P_t s + P_t s * (L_ν s)ᵀ) s := by
        have hP1' := hasDerivWithinAt_matrix_conj (P₀ := P₀)
          ((hM_deriv s hs).hasDerivWithinAt (s := Set.univ))
        simpa only [HasDerivAt, HasDerivWithinAt, nhdsWithin_univ] using hP1'
      refine hP1.congr_deriv ?_
      rw [hL_lin, lyapunov_meanFieldCovRHS_eq hPprior_symm hPs_symm (m_t s)]
    rw [meanFieldRHS_apply]
    exact (HasDerivAt.prodMk hm_d hP_d).hasDerivWithinAt
  have hsol_ref : ODE.IsLocalForwardODESol (meanFieldRHS Φ d m_prior P_prior)
      (fixedKernelPSDSet S) (m₀, P₀) T
      (fun s ↦ (meanFieldMean Φ d m_prior P_prior m₀ P₀ s,
        meanFieldCov Φ d m_prior P_prior m₀ P₀ s)) :=
    (isGlobalForwardODESol_meanField Φ d m_prior hPprior m₀ hP₀).restrict_Icc hT
  have heq_ode := ODE.eqOn_Icc_of_locallyLipschitzOn
    (locallyLipschitzOn_meanFieldRHS Φ d m_prior P_prior S) hsol_t hsol_ref
  intro s hs
  have heq_s := heq_ode hs
  have hfst : m_t s = meanFieldMean Φ d m_prior P_prior m₀ P₀ s := congrArg Prod.fst heq_s
  have hsnd : P_t s = meanFieldCov Φ d m_prior P_prior m₀ P₀ s := congrArg Prod.snd heq_s
  rw [hgauss s hs]
  change multivariateGaussian (m_t s) (P_t s) = meanFieldMeasure Φ d m_prior P_prior m₀ P₀ s
  rw [hfst, hsnd, meanFieldMeasure_def]

/-- **Global weak continuity-equation PDE uniqueness (`Proposition 2`, `Proposition 4`,
`prop:mfl_odes_existence`, `equ:second_order_mf_pde`)**: any narrowly continuous curve `ν` on
`[0, ∞)` with initial law `multivariateGaussian m₀ P₀`, locally bounded second moments on each
`[0, T]`, and solving the weak continuity PDE on every `[0, T]` coincides with `meanFieldMeasure`
for all `s ≥ 0`. -/
theorem eq_meanFieldMeasure_of_isContinuityEquation_Ici
    {P_prior : Matrix (Fin D) (Fin D) ℝ} (hPprior : P_prior.PosDef)
    (m₀ : EuclideanSpace ℝ (Fin D)) {P₀ : Matrix (Fin D) (Fin D) ℝ} (hP₀ : P₀.PosSemidef)
    {ν : ℝ → FiniteMeasure (EuclideanSpace ℝ (Fin D))}
    (hν_cont : ContinuousOn ν (Set.Ici 0))
    (hν_init : (ν 0 : Measure (EuclideanSpace ℝ (Fin D))) = multivariateGaussian m₀ P₀)
    (hν_mom2 : ∀ T : ℝ, 0 ≤ T → ∃ M : ℝ, ∀ s ∈ Set.Icc 0 T,
      Integrable (fun x : EuclideanSpace ℝ (Fin D) ↦ ‖x‖ ^ 2)
        (ν s : Measure (EuclideanSpace ℝ (Fin D))) ∧
      ∫ x, ‖x‖ ^ 2 ∂(ν s : Measure (EuclideanSpace ℝ (Fin D))) ≤ M)
    (hν_pde : ∀ T : ℝ, 0 ≤ T →
      TauCeti.IsContinuityEquation (fun s ↦ (ν s : Measure (EuclideanSpace ℝ (Fin D))))
        (fun s x ↦ aldiDrift Φ d m_prior P_prior
          (ν s : Measure (EuclideanSpace ℝ (Fin D))) x) 0 T) :
    ∀ s : ℝ, 0 ≤ s →
      (ν s : Measure (EuclideanSpace ℝ (Fin D))) =
        meanFieldMeasure Φ d m_prior P_prior m₀ P₀ s :=
  fun s hs ↦ eq_meanFieldMeasure_of_isContinuityEquation Φ d m_prior hPprior m₀ hP₀ hs
    (hν_cont.mono Set.Icc_subset_Ici_self) hν_init (hν_mom2 s hs) (hν_pde s hs)
    s ⟨hs, le_rfl⟩

/-- **Global existence and uniqueness for the weak continuity-equation PDE (`Proposition 2`,
`Proposition 4`, `prop:mfl_odes_existence`, `equ:second_order_mf_pde`)**: `meanFieldFiniteMeasure`
is a narrowly continuous, locally second-moment-bounded weak solution on `[0, ∞)` starting at
`multivariateGaussian m₀ P₀`, and every other such weak solution agrees with it for all `s ≥ 0`. -/
theorem existsUnique_isContinuityEquation_meanFieldMeasure
    {P_prior : Matrix (Fin D) (Fin D) ℝ} (hPprior : P_prior.PosDef)
    (m₀ : EuclideanSpace ℝ (Fin D)) {P₀ : Matrix (Fin D) (Fin D) ℝ} (hP₀ : P₀.PosSemidef) :
    let μ := meanFieldFiniteMeasure Φ d m_prior P_prior m₀ P₀
    ContinuousOn μ (Set.Ici 0) ∧
    (μ 0 : Measure (EuclideanSpace ℝ (Fin D))) = multivariateGaussian m₀ P₀ ∧
    (∀ T : ℝ, 0 ≤ T → ∃ M : ℝ, ∀ s ∈ Set.Icc 0 T,
      Integrable (fun x : EuclideanSpace ℝ (Fin D) ↦ ‖x‖ ^ 2)
        (μ s : Measure (EuclideanSpace ℝ (Fin D))) ∧
      ∫ x, ‖x‖ ^ 2 ∂(μ s : Measure (EuclideanSpace ℝ (Fin D))) ≤ M) ∧
    (∀ T : ℝ, 0 ≤ T →
      TauCeti.IsContinuityEquation (fun s ↦ (μ s : Measure (EuclideanSpace ℝ (Fin D))))
        (fun s x ↦ aldiDrift Φ d m_prior P_prior
          (μ s : Measure (EuclideanSpace ℝ (Fin D))) x) 0 T) ∧
    ∀ ν : ℝ → FiniteMeasure (EuclideanSpace ℝ (Fin D)),
      ContinuousOn ν (Set.Ici 0) →
      (ν 0 : Measure (EuclideanSpace ℝ (Fin D))) = multivariateGaussian m₀ P₀ →
      (∀ T : ℝ, 0 ≤ T → ∃ M : ℝ, ∀ s ∈ Set.Icc 0 T,
        Integrable (fun x : EuclideanSpace ℝ (Fin D) ↦ ‖x‖ ^ 2)
          (ν s : Measure (EuclideanSpace ℝ (Fin D))) ∧
        ∫ x, ‖x‖ ^ 2 ∂(ν s : Measure (EuclideanSpace ℝ (Fin D))) ≤ M) →
      (∀ T : ℝ, 0 ≤ T →
        TauCeti.IsContinuityEquation (fun s ↦ (ν s : Measure (EuclideanSpace ℝ (Fin D))))
          (fun s x ↦ aldiDrift Φ d m_prior P_prior
            (ν s : Measure (EuclideanSpace ℝ (Fin D))) x) 0 T) →
      ∀ s : ℝ, 0 ≤ s → (ν s : Measure (EuclideanSpace ℝ (Fin D))) = μ s :=
  ⟨(continuous_meanFieldFiniteMeasure Φ d m_prior P_prior m₀ P₀).continuousOn,
   by simp [meanFieldFiniteMeasure_coe, meanFieldMeasure_zero],
   fun T _ ↦ exists_bound_integral_sq_meanFieldMeasure Φ d m_prior P_prior m₀ hP₀ T,
   fun T hT ↦ isContinuityEquation_meanFieldMeasure Φ d m_prior hPprior m₀ hP₀ 0 T le_rfl hT,
   fun _ hνc hν0 hνm hνp s hs ↦
     eq_meanFieldMeasure_of_isContinuityEquation_Ici Φ d m_prior hPprior m₀ hP₀
       hνc hν0 hνm hνp s hs⟩

end ContinuityPDEUniqueness

end Papers.arxiv_2309_04742
