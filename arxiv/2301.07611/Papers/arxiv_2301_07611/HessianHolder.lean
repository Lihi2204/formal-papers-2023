module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Remond-Tiedrez, Leslie M. Smith,
   Samuel N. Stechmann, "A nonlinear elliptic PDE from atmospheric science: well-posedness and
   regularity at cloud edge", arXiv:2301.07611v2, https://arxiv.org/abs/2301.07611, DOI:
   https://doi.org/10.1007/s00021-024-00865-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Topology.MetricSpace.Holder
public import Papers.arxiv_2301_07611.CampanatoCaccioppoli
public import Papers.arxiv_2301_07611.Defs
public import Papers.arxiv_2301_07611.PeriodicLift
public import Papers.arxiv_2301_07611.PhaseRegularity
public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Analysis.PDE.Regularity.Classical
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.MeasureTheory.Function.PreciseRepresentative

import PaperLib.Analysis.Fourier.PeriodicSobolev.Embeddings
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Papers.arxiv_2301_07611.GradientRegularity
import Papers.arxiv_2301_07611.HessianLq
import Papers.arxiv_2301_07611.WellPosedness
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import TauCeti.Analysis.PDE.Regularity.Interior
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.WeakDeriv.Symmetry
import TauCeti.MeasureTheory.Function.LocalRepresentative

/-!
# Local Hölder Continuity of the Hessian Away from the Interface

Proves `lemma_Holder_cty_Hessian` (`lemma:Holder_cty_Hessian`, lines 1091–1122 of
`JMFM_resubmission.tex`, `arXiv:2301.07611v2`) under standard Lean
axioms: for `q > 3`, `M ∈ H¹(𝕋³)` continuous with `∇M, ∂₃∇M ∈ L^q({M < ∂₃p})`, and
`PV_e ∈ L^q(𝕋³)` with `∇PV_e ∈ L^q({M ≠ ∂₃p})`, the periodic lift `pLift` of any weak solution
satisfies `pLift ∈ C^{2, 1 - 3/q}_{\mathrm{loc}}({M ≠ ∂₃p})`.
-/

public section

noncomputable section

open Complex Filter InnerProductSpace Laplacian Matrix MeasureTheory Metric Set
open TopologicalSpace Topology UnitAddTorus
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2301_07611

/-! ### 1. Phase Diffusion Matrices, Weak Derivative Commutation, and Morrey Bridges -/

/-- Diffusion matrix $\mathrm{diag}(1, 1, 1/2)$ in the unsaturated phase $\{M < \partial_3 p\}$. -/
def unsatEllipticMatrix : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, (1 / 2 : ℝ)]

/-- Definitional unfolding of `unsatEllipticMatrix`. -/
theorem unsatEllipticMatrix_def :
    unsatEllipticMatrix = Matrix.diagonal ![1, 1, (1 / 2 : ℝ)] := by rfl

/-- Entrywise evaluation of `unsatEllipticMatrix`. -/
@[simp] theorem unsatEllipticMatrix_apply (j k : Fin 3) :
    unsatEllipticMatrix j k = if j = k then (if j = 2 then (1 / 2 : ℝ) else 1) else 0 := by
  rw [unsatEllipticMatrix, Matrix.diagonal_apply]
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte]; fin_cases j <;> simp
  · simp [hjk]

/-- Uniform ellipticity of `unsatEllipticMatrix` with constants `(1/2, 1)`. -/
theorem isUniformlyElliptic_unsatEllipticMatrix :
    IsUniformlyElliptic (Set.univ : Set (EuclideanSpace ℝ (Fin 3)))
      (fun _ ↦ unsatEllipticMatrix) (1 / 2) 1 := by
  rw [isUniformlyElliptic_iff]
  refine ⟨by norm_num, by norm_num, fun _ _ ↦ ⟨Matrix.isSymm_diagonal _, fun ξ ↦ ?_⟩, fun _ ↦ ?_⟩
  · rw [unsatEllipticMatrix, EuclideanSpace.norm_sq_eq, Finset.mul_sum, dotProduct]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Matrix.mulVec_diagonal]; simp only [Real.norm_eq_abs, sq_abs]
    have hle : (1 / 2 : ℝ) ≤ (![1, 1, (1 / 2 : ℝ)] : Fin 3 → ℝ) j := by fin_cases j <;> norm_num
    calc (1 / 2 : ℝ) * ξ j ^ 2 ≤ (![1, 1, (1 / 2 : ℝ)] : Fin 3 → ℝ) j * ξ j ^ 2 :=
        mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      _ = ξ j * ((![1, 1, (1 / 2 : ℝ)] : Fin 3 → ℝ) j * ξ j) := by ring
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [Matrix.toEuclideanCLM_apply_apply, unsatEllipticMatrix_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Real.norm_eq_abs, sq_abs]
    by_cases hj : j = 2
    · simp only [hj, ↓reduceIte, mul_pow]; linarith [sq_nonneg (ξ 2)]
    · simp only [hj, ↓reduceIte, one_mul, le_refl]

/-- Uniform ellipticity of `(1 : Matrix (Fin 3) (Fin 3) ℝ)` with constants `(1/2, 1)`. -/
theorem isUniformlyElliptic_one_phase :
    IsUniformlyElliptic (Set.univ : Set (EuclideanSpace ℝ (Fin 3)))
      (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) (1 / 2) 1 := by
  rw [isUniformlyElliptic_iff]
  refine ⟨by norm_num, by norm_num, fun _ _ ↦ ⟨Matrix.isSymm_one, fun ξ ↦ ?_⟩, fun _ ↦ ?_⟩
  · rw [EuclideanSpace.norm_sq_eq, dotProduct, Matrix.one_mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs, ← sq]; linarith [sq_nonneg (ξ j)]
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun j _ ↦ ?_; simp

/-- Coordinate expansion of `divMatrixGradient unsatEllipticMatrix u`. -/
theorem divMatrixGradient_unsatEllipticMatrix {U : Opens (EuclideanSpace ℝ (Fin 3))}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : ContDiffOn ℝ 2 u U)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ U) :
    TauCeti.PDE.divMatrixGradient (fun _ ↦ unsatEllipticMatrix) u x =
      fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single 0 (1 : ℝ))) x
          (EuclideanSpace.single 0 (1 : ℝ)) +
        fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single 1 (1 : ℝ))) x
          (EuclideanSpace.single 1 (1 : ℝ)) +
        (1 / 2 : ℝ) * fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single 2 (1 : ℝ))) x
          (EuclideanSpace.single 2 (1 : ℝ)) := by
  rw [TauCeti.PDE.divMatrixGradient_eq_sum_fderiv_fderiv_apply hu hx]
  simp only [EuclideanSpace.basisFun_apply]
  rw [Fin.sum_univ_three]
  simp [unsatEllipticMatrix_apply]

/-- Identification of `divMatrixGradient 1 u` with the Euclidean Laplacian `Δ u`. -/
theorem divMatrixGradient_one_eq_laplacian {U : Opens (EuclideanSpace ℝ (Fin 3))}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : ContDiffOn ℝ 2 u U)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ U) :
    TauCeti.PDE.divMatrixGradient (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) u x = Δ u x := by
  have hfd2 : DifferentiableAt ℝ (fderiv ℝ u) x :=
    ((hu.fderiv_of_isOpen U.isOpen (by norm_num)).differentiableOn one_ne_zero).differentiableAt
      (U.isOpen.mem_nhds hx)
  rw [TauCeti.PDE.divMatrixGradient_eq_sum_fderiv_fderiv_apply hu hx,
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ) hfd2]
  simp [Matrix.one_apply]

/-- For `f ∈ L^2(𝕋³)` whose lift has $L^q_{\mathrm{loc}}$ weak gradient on a lifted open set
`Ω = toTorus ⁻¹' S'` (`q > 3`), the precise representative of `liftTorus f` is continuous, agrees
a.e. with `liftTorus f`, and is locally `(1 - 3 / q)`-Hölder on `Ω`. -/
theorem preciseRepresentative_liftTorus_of_hasWeakFDerivOn {q : ℝ} (hq : 3 < q)
    {Omega : Opens (EuclideanSpace ℝ (Fin 3))} {f : L2Torus} {df : T3 → EuclideanSpace ℝ (Fin 3)}
    {S S' : Set T3} (hS' : IsOpen S') (hS_ae : S =ᵐ[torusMeasure] S')
    (hOm : (Omega : Set _) = toTorus ⁻¹' S')
    (hweak : TauCeti.HasWeakFDerivOn volume Omega (liftTorus (f : T3 → ℝ))
      fun x ↦ innerSL ℝ (liftTorusVec df x))
    (hdfq : MemLp df (ENNReal.ofReal q) (torusMeasure.restrict S)) :
    ContinuousOn (TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus (f : T3 → ℝ)))
        Omega ∧
      liftTorus (f : T3 → ℝ) =ᵐ[volume.restrict (Omega : Set _)]
        TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus (f : T3 → ℝ)) ∧
      ∀ x ∈ Omega, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0,
        HolderOnWith K (Real.toNNReal (1 - 3 / q))
          (TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus (f : T3 → ℝ))) T := by
  refine continuousOn_locally_holder_preciseRepresentative_of_hasWeakFDerivOn hq
    (df := liftTorusVec df) (fun x hx ↦ ?_) hweak
  obtain ⟨R₀, hR₀, hR₀O⟩ := Metric.isOpen_iff.1 Omega.isOpen x hx
  let R : ℝ := min R₀ Real.pi
  have hR : 0 < R := lt_min hR₀ Real.pi_pos
  have hRO : Metric.ball x R ⊆ (Omega : Set _) :=
    (Metric.ball_subset_ball (min_le_left R₀ Real.pi)).trans hR₀O
  have hball_pre : Metric.ball x R ⊆ toTorus ⁻¹' S' := hRO.trans hOm.subset
  refine ⟨R, hR, hRO, memLp_liftTorus_of_isBounded Metric.isBounded_ball (Lp.memLp f), ?_⟩
  rw [liftTorusVec_def]
  exact memLp_ball_comp_toTorus_of_memLp_restrict hS'.measurableSet hS_ae hdfq hball_pre
    (min_le_right R₀ Real.pi)

/-- Weak-derivative symmetry `∂₃(∇M) = ∇(∂₃M)` on any open set `Ω ⊆ ℝ³`. -/
theorem hasWeakLineDerivOn_gradM_of_dM3
    {Omega : Opens (EuclideanSpace ℝ (Fin 3))} {M : H1Torus}
    {dM3 : T3 → EuclideanSpace ℝ (Fin 3)}
    (hdM3_weak : TauCeti.HasWeakFDerivOn volume Omega (liftTorus (partialDeriv 2 M).val)
      fun x ↦ innerSL ℝ (liftTorusVec dM3 x)) :
    TauCeti.HasWeakLineDerivOn volume Omega (liftTorusVec (gradH1 M)) (liftTorusVec dM3)
      (EuclideanSpace.single 2 (1 : ℝ)) := by
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have hweakM := liftTorus_hasWeakFDerivOn Omega M
  have hcomm (i : Fin 3) :
      TauCeti.HasWeakLineDerivOn volume Omega (liftTorus (partialDeriv i M).val)
        (fun x ↦ liftTorusVec dM3 x i) (e 2) := by
    have h₁ : TauCeti.HasWeakLineDerivOn volume Omega (liftTorus M.val)
        (liftTorus (partialDeriv 2 M).val) (e 2) := by
      refine (hweakM.hasWeakLineDerivOn (e 2)).congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
      simp [e, innerSL_apply_apply, EuclideanSpace.inner_single_right, liftTorusVec_apply,
        gradH1_apply]
    have h₂ : TauCeti.HasWeakLineDerivOn volume Omega (liftTorus M.val)
        (liftTorus (partialDeriv i M).val) (e i) := by
      refine (hweakM.hasWeakLineDerivOn (e i)).congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
      simp [e, innerSL_apply_apply, EuclideanSpace.inner_single_right, liftTorusVec_apply,
        gradH1_apply]
    have h₁₂ : TauCeti.HasWeakLineDerivOn volume Omega (liftTorus (partialDeriv 2 M).val)
        (fun x ↦ liftTorusVec dM3 x i) (e i) := by
      refine (hdM3_weak.hasWeakLineDerivOn (e i)).congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
      simp [e, innerSL_apply_apply, EuclideanSpace.inner_single_right]
    exact h₁.comm h₁₂ h₂
  have hvec (i : Fin 3) :
      TauCeti.HasWeakLineDerivOn volume Omega
        (fun x ↦ liftTorus (partialDeriv i M).val x • e i)
        (fun x ↦ liftTorusVec dM3 x i • e i) (e 2) :=
    (hcomm i).clm_comp (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (e i))
  have hsum := TauCeti.HasWeakLineDerivOn.sum (Finset.univ : Finset (Fin 3)) fun i _ ↦ hvec i
  have hL : (fun x ↦ ∑ i : Fin 3, liftTorus (partialDeriv i M).val x • e i) =
      liftTorusVec (gradH1 M) := by
    ext x j
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp [e, EuclideanSpace.single, PiLp.single_apply, liftTorusVec_apply, gradH1_apply]
  have hR : (fun x ↦ ∑ i : Fin 3, liftTorusVec dM3 x i • e i) = liftTorusVec dM3 := by
    ext x j
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp [e, EuclideanSpace.single, PiLp.single_apply]
  exact (hL ▸ hR ▸ hsum)

/-! ### 2. Ball-Level Elliptic Reductions for `∇p` in Each Phase -/

private lemma lineDeriv_testFunc_eq_inner_gradient {Omega : Opens (EuclideanSpace ℝ (Fin 3))}
    (φ : 𝓓(Omega, ℝ)) (v x : EuclideanSpace ℝ (Fin 3)) :
    lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x v = ⟪∇ (φ : _ → ℝ) x, v⟫_ℝ := by
  rw [((φ.contDiff.differentiable (by simp)) x).lineDeriv_eq_fderiv, inner_gradient_left]

private lemma memLp_A_gradSol_mul (p : ZeroMeanH1Dot) (M : H1Torus) (u : H1Torus) :
    MemLp (fun z ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A_gradSol p M z) (gradH1 u z))
      2 torusMeasure := by
  have hgrad_2 : MemLp (gradH1 u) 2 torusMeasure :=
    (memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_gradH1 u)).2
      (by simpa only [real_inner_self_eq_norm_sq, sq] using integrable_inner_gradH1 u u)
  have hgm : AEStronglyMeasurable
      (fun z ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A_gradSol p M z) (gradH1 u z)) torusMeasure :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      ((Matrix.continuous_toEuclideanCLM.comp_aestronglyMeasurable
        (aestronglyMeasurable_A_gradSol p M)).prodMk (aestronglyMeasurable_gradH1 u))
  refine (memLp_two_iff_integrable_sq_norm hgm).2
    ((hgrad_2.norm.integrable_sq.const_mul (1 ^ 2)).mono' (hgm.norm.pow 2)
      (Eventually.of_forall fun z ↦ ?_))
  rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (((Matrix.toEuclideanCLM (𝕜 := ℝ) (A_gradSol p M z)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((isUniformlyElliptic_A_gradSol p M).opNorm_le z)
        (norm_nonneg _))) 2

private lemma energyFormH1_ball_eq_torus_of_ae {p : ZeroMeanH1Dot} {M : H1Torus}
    {u_i : ZeroMeanH1Dot} {x₀ : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr_pi : r ≤ Real.pi)
    {A₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hA_ae : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ r)), A_gradSol p M (toTorus x) = A₀)
    (φ : 𝓓((⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) :
    let B : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
    let uB : TauCeti.W1p volume B 2 := liftW1p (Omega := B) Metric.isBounded_ball u_i.toH1
    let v_φ : TauCeti.W1p0 volume B 2 :=
      ⟨TauCeti.W1p.ofTestFunctionₗ volume B 2 φ, TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
    TauCeti.PDE.energyFormH1 (fun _ ↦ A₀) 0 0 uB
        (TauCeti.W1p.ofTestFunctionₗ volume B 2 φ) =
      ∫ z : T3, ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (A_gradSol p M z) (gradH1 u_i.toH1 z),
        gradH1 (periodizeW1p0ZeroMean (B := B) subset_rfl hr_pi v_φ).toH1 z⟫_ℝ
        ∂torusMeasure := by
  intro B uB v_φ
  have hbil_ae : (fun x ↦ TauCeti.PDE.matrixBilinearForm A₀
        (TauCeti.W1p.gradient (v_φ : TauCeti.W1p volume B 2) x) (TauCeti.W1p.gradient uB x))
      =ᵐ[volume.restrict (B : Set _)] fun x ↦
        ⟪liftTorusVec (fun z ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A_gradSol p M z)
            (gradH1 u_i.toH1 z)) x,
          TauCeti.W1p.gradient (v_φ : TauCeti.W1p volume B 2) x⟫_ℝ := by
    filter_upwards [liftW1p_gradient_ae (Omega := B) Metric.isBounded_ball u_i.toH1, hA_ae] with
      x hgu hxA
    rw [hgu, TauCeti.PDE.matrixBilinearForm_apply, real_inner_comm,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [liftTorusVec_apply, hxA]
  calc TauCeti.PDE.energyFormH1 (fun _ ↦ A₀) 0 0 uB (v_φ : TauCeti.W1p volume B 2)
      = ∫ x in (B : Set _), TauCeti.PDE.matrixBilinearForm A₀
          (TauCeti.W1p.gradient (v_φ : TauCeti.W1p volume B 2) x)
          (TauCeti.W1p.gradient uB x) :=
        TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral _ _ _
    _ = ∫ x in (B : Set _), ⟪liftTorusVec (fun z ↦ Matrix.toEuclideanCLM (𝕜 := ℝ)
            (A_gradSol p M z) (gradH1 u_i.toH1 z)) x,
          TauCeti.W1p.gradient (v_φ : TauCeti.W1p volume B 2) x⟫_ℝ :=
        integral_congr_ae hbil_ae
    _ = ∫ z : T3, ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (A_gradSol p M z) (gradH1 u_i.toH1 z),
          gradH1 (periodizeW1p0ZeroMean (B := B) subset_rfl hr_pi v_φ).toH1 z⟫_ℝ
          ∂torusMeasure :=
        liftW1p_test_zeroMean_eq (B := B) subset_rfl hr_pi (memLp_A_gradSol_mul p M u_i.toH1) v_φ

private abbrev BallGradHolderOn (q : ℝ) (pLift : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (r : ℝ) (i : Fin 3) : Prop :=
  let B : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  ContDiffOn ℝ 1 (fun x ↦ fderiv ℝ pLift x (b i)) B ∧
    ∀ y ∈ B, ∃ T ∈ 𝓝 y, ∃ K : ℝ≥0,
      HolderOnWith K (Real.toNNReal (1 - 3 / q))
        (gradient (fun z ↦ fderiv ℝ pLift z (b i))) T

private lemma contDiffOn_one_ball_of_energyFormH1 {q : ℝ} (hq : 3 < q)
    {A₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hA₀ : IsUniformlyElliptic (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) (fun _ ↦ A₀) (1 / 2) 1)
    {G : C(T3, EuclideanSpace ℝ (Fin 3))} {p : ZeroMeanH1Dot}
    {pLift : EuclideanSpace ℝ (Fin 3) → ℝ} (hpLift_grad : ∀ x, gradient pLift x = G (toTorus x))
    (hG_ae : gradH1 p.toH1 =ᵐ[torusMeasure] G)
    {pH2 : H2Torus} (hpH2 : PeriodicSobolev.toLower (by decide : 1 ≤ 2) pH2 = p.toH1)
    {x₀ : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 < r) (i : Fin 3)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg_q : MemLp g (ENNReal.ofReal q) (volume.restrict (Metric.ball x₀ r)))
    (hg_2 : MemLp g 2 (volume.restrict (Metric.ball x₀ r)))
    (hweak_test : ∀ φ : 𝓓(
        (⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ),
      TauCeti.PDE.energyFormH1 (fun _ ↦ A₀) 0 0
          (liftW1p (Omega := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩) Metric.isBounded_ball
            (⟨partialDeriv i pH2, isPeriodicZeroMean_partialDeriv i pH2⟩ : ZeroMeanH1Dot).toH1)
          (TauCeti.W1p.ofTestFunctionₗ volume ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ 2 φ) =
        ∫ x in Metric.ball x₀ r, hg_2.toLp g x * φ x) :
    BallGradHolderOn q pLift x₀ r i := by
  let B : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let u_i : ZeroMeanH1Dot := ⟨partialDeriv i pH2, isPeriodicZeroMean_partialDeriv i pH2⟩
  let uB : TauCeti.W1p volume B 2 := liftW1p (Omega := B) Metric.isBounded_ball u_i.toH1
  let d_i : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ fderiv ℝ pLift x (b i)
  have hd_eq (x : EuclideanSpace ℝ (Fin 3)) : d_i x = G (toTorus x) i := by
    dsimp only [d_i]
    rw [EuclideanSpace.basisFun_apply, ← inner_gradient_left, hpLift_grad x,
      EuclideanSpace.inner_single_right]
    simp
  have hd_cont : ContinuousOn d_i B := by
    rw [show d_i = fun x ↦ G (toTorus x) i from funext hd_eq]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      (G.continuous.comp continuous_toTorus)).continuousOn
  have hu_val_ae : (u_i.toH1.val : T3 → ℝ) =ᵐ[torusMeasure] fun z ↦ G z i := by
    have heq : u_i.toH1.val = (partialDeriv i p.toH1).val := by
      change (partialDeriv i pH2).val = (partialDeriv i p.toH1).val
      rw [← hpH2, ← toLower_partialDeriv (by decide : 0 ≤ 1) i pH2, PeriodicSobolev.val_toLower]
    rw [heq]
    exact hG_ae.mono fun z hz ↦ by simpa [gradH1_apply] using congrArg (fun v ↦ v i) hz
  have huB_ae : TauCeti.W1p.value uB =ᵐ[volume.restrict (B : Set _)] d_i := by
    filter_upwards [liftW1p_value_ae (Omega := B) Metric.isBounded_ball u_i.toH1,
      ae_restrict_of_ae (ae_liftTorus hu_val_ae)] with x h1 h2
    exact h1.trans ((liftTorus_apply _ x).trans (h2.trans (hd_eq x).symm))
  have hA_on : TauCeti.PDE.UniformlyEllipticOn (B : Set _) (fun _ ↦ A₀) (1 / 2) 1 :=
    (hA₀.mono_set fun _ _ ↦ Set.mem_univ _).toUniformlyEllipticOn ⟨x₀, Metric.mem_ball_self hr⟩
  have hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand A₀
      ((0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) x)
      ((0 : EuclideanSpace ℝ (Fin 3) → ℝ) x)) ⊤ (volume.restrict (B : Set _)) :=
    TauCeti.PDE.memLp_energyIntegrand_of_bounds (beta := 0) (gamma := 0)
      hA_on.upper_nonneg aestronglyMeasurable_const aestronglyMeasurable_const
      aestronglyMeasurable_const (fun _ hx η ξ ↦ hA_on.upper_bound hx η ξ)
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  have hweak_w1p0 := (TauCeti.PDE.forall_energyFormH1_eq_setIntegral_iff_forall_testFunction
    hcoeff (hg_2.toLp g) uB).2 hweak_test
  have hweak_g : ∀ v : TauCeti.W1p0 volume B 2,
      TauCeti.PDE.energyFormH1 (fun _ ↦ A₀) 0 0 uB (v : TauCeti.W1p volume B 2) =
        ∫ x in (B : Set _), g x * TauCeti.W1p.value (v : TauCeti.W1p volume B 2) x := fun v ↦
    (hweak_w1p0 v).trans (integral_congr_ae (hg_2.coeFn_toLp.mono fun x hx ↦ by
      dsimp only; rw [hx]))
  refine contDiffOn_one_locally_holder_gradient_of_continuousOn hq hA₀ hd_cont huB_ae
    (fun y hy ↦ ?_) hweak_g
  obtain ⟨R, hR, hRB⟩ := Metric.isOpen_iff.1 B.isOpen y hy
  exact ⟨R, hR, hRB, hg_q.mono_measure (Measure.restrict_mono hRB le_rfl)⟩

private lemma energyFormH1_ball_grad_unsat {q : ℝ} (hq : 3 < q)
    {M : H1Torus} {M_cont : C(T3, ℝ)} (hM_cont : (M.val : T3 → ℝ) =ᵐ[torusMeasure] M_cont)
    {PV_e : L2Torus} {p : ZeroMeanH1Dot} (hp : weakSolution M.val (l2ToHMinus1 PV_e) p)
    {G : C(T3, EuclideanSpace ℝ (Fin 3))} (hG_ae : gradH1 p.toH1 =ᵐ[torusMeasure] G)
    {pLift : EuclideanSpace ℝ (Fin 3) → ℝ} (hpLift_grad : ∀ x, gradient pLift x = G (toTorus x))
    {d3M dPV : T3 → EuclideanSpace ℝ (Fin 3)}
    (hd3M_weak : TauCeti.HasWeakLineDerivOn volume (unsatPhaseOpens M_cont p)
      (liftTorusVec (gradH1 M)) (liftTorusVec d3M) (EuclideanSpace.single 2 (1 : ℝ)))
    (hd3Mq : MemLp d3M (ENNReal.ofReal q)
      (torusMeasure.restrict {z : T3 | M.val z < (partialDeriv 2 p.toH1).val z}))
    (hdPV_weak : TauCeti.HasWeakFDerivOn volume (nonInterfaceOpens M_cont p)
      (liftTorus (PV_e : T3 → ℝ)) (fun x ↦ innerSL ℝ (liftTorusVec dPV x)))
    (hdPVq : MemLp dPV (ENNReal.ofReal q)
      (torusMeasure.restrict {z : T3 | M.val z ≠ (partialDeriv 2 p.toH1).val z}))
    {pH2 : H2Torus} (hpH2 : PeriodicSobolev.toLower (by decide : 1 ≤ 2) pH2 = p.toH1)
    {x₀ : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 < r) (hr_pi : r ≤ Real.pi)
    (hB_sub : Metric.ball x₀ r ⊆ unsatPhaseSet M_cont p) (i : Fin 3) :
    BallGradHolderOn q pLift x₀ r i := by
  let B : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
  have hphase := phaseSets_isOpen_of_ae_continuous M_cont hG_ae
  have hG2_cont : Continuous fun z : T3 ↦ G z 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp G.continuous
  let U_T3 : Set T3 := {z : T3 | M_cont z < G z 2}
  let N_T3 : Set T3 := {z : T3 | M_cont z ≠ G z 2}
  have hU_open : IsOpen U_T3 := isOpen_lt M_cont.continuous hG2_cont
  have hN_open : IsOpen N_T3 := by
    rw [show N_T3 = {z : T3 | M_cont z < G z 2} ∪ {z : T3 | G z 2 < M_cont z} by
      ext z; exact ne_iff_lt_or_gt]
    exact (isOpen_lt M_cont.continuous hG2_cont).union (isOpen_lt hG2_cont M_cont.continuous)
  have hp3_ae : ((partialDeriv 2 p.toH1).val : T3 → ℝ) =ᵐ[torusMeasure] fun z ↦ G z 2 :=
    hG_ae.mono fun z hz ↦ by simpa [gradH1_apply] using congrArg (fun v ↦ v 2) hz
  have hU_ae : {z : T3 | M.val z < (partialDeriv 2 p.toH1).val z} =ᵐ[torusMeasure] U_T3 := by
    filter_upwards [hM_cont, hp3_ae] with z hzM hzp
    change (M.val z < (partialDeriv 2 p.toH1).val z) ↔ (M_cont z < G z 2); rw [hzM, hzp]
  have hN_ae : {z : T3 | M.val z ≠ (partialDeriv 2 p.toH1).val z} =ᵐ[torusMeasure] N_T3 := by
    filter_upwards [hM_cont, hp3_ae] with z hzM hzp
    change (M.val z ≠ (partialDeriv 2 p.toH1).val z) ↔ (M_cont z ≠ G z 2); rw [hzM, hzp]
  have hB_U : (B : Set _) ⊆ toTorus ⁻¹' U_T3 := hB_sub.trans fun x hx ↦ by
    simpa [U_T3, mem_unsatPhaseSet, liftPartial3_eq_of_ae_continuous hG_ae x] using hx
  have hB_N : (B : Set _) ⊆ toTorus ⁻¹' N_T3 := hB_U.trans fun _ hx ↦ ne_of_lt hx
  have hd3M_q : MemLp (liftTorusVec d3M) (ENNReal.ofReal q) (volume.restrict (B : Set _)) :=
    (liftTorusVec_def d3M).symm ▸ memLp_ball_comp_toTorus_of_memLp_restrict hU_open.measurableSet
      hU_ae hd3Mq hB_U hr_pi
  have hdPV_q : MemLp (liftTorusVec dPV) (ENNReal.ofReal q) (volume.restrict (B : Set _)) :=
    (liftTorusVec_def dPV).symm ▸ memLp_ball_comp_toTorus_of_memLp_restrict hN_open.measurableSet
      hN_ae hdPVq hB_N hr_pi
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
    -(liftTorusVec dPV x i) + (1 / 2 : ℝ) * liftTorusVec d3M x i
  have hg_q : MemLp g (ENNReal.ofReal q) (volume.restrict (B : Set _)) :=
    ((-(EuclideanSpace.proj (𝕜 := ℝ) i)).comp_memLp' hdPV_q).add
      ((((1 / 2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) i)).comp_memLp' hd3M_q)
  have hBO_unsat : B ≤ unsatPhaseOpens M_cont p := by
    intro x hx
    change x ∈ (unsatPhaseOpens M_cont p : Set _)
    rw [hphase.2.2.2.1]
    exact hB_sub hx
  have hBO_nonInt : B ≤ nonInterfaceOpens M_cont p :=
    hBO_unsat.trans (unsatPhaseOpens_le_nonInterfaceOpens M_cont p)
  have hA_ae : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ r)),
      A_gradSol p M (toTorus x) = unsatEllipticMatrix := by
    filter_upwards [ae_restrict_of_ae (ae_liftTorus hM_cont),
      ae_restrict_of_ae (ae_liftTorus hp3_ae), ae_restrict_mem B.isOpen.measurableSet] with
      x hxM hxp hxB
    have hlt : M.val (toTorus x) - (partialDeriv 2 p.toH1).val (toTorus x) < 0 := by
      rw [hxM, hxp, sub_neg]
      simpa [mem_unsatPhaseSet, liftPartial3_eq_of_ae_continuous hG_ae x] using hB_sub hxB
    ext a c
    simp only [A_gradSol_apply, unsatEllipticMatrix_apply, heavisideSat_apply]
    split_ifs with hac ha2 hge <;> try rfl
    · exact absurd hge (not_le.2 hlt)
    · norm_num
  have hfinB : IsFiniteMeasure (volume.restrict (B : Set (EuclideanSpace ℝ (Fin 3)))) :=
    isFiniteMeasure_restrict.2 (measure_ball_lt_top.ne)
  have hg_2 : MemLp g 2 (volume.restrict (B : Set _)) :=
    hg_q.mono_exponent ((by norm_num : (2 : ℝ≥0∞) = ENNReal.ofReal 2) ▸
      ENNReal.ofReal_le_ofReal (by linarith))
  refine contDiffOn_one_ball_of_energyFormH1 hq isUniformlyElliptic_unsatEllipticMatrix hpLift_grad
    hG_ae hpH2 hr i hg_q hg_2 ?_
  intro φ
  let v_φ : TauCeti.W1p0 volume B 2 :=
    ⟨TauCeti.W1p.ofTestFunctionₗ volume B 2 φ, TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  let ψ : ZeroMeanH1Dot := periodizeW1p0ZeroMean (B := B) subset_rfl hr_pi v_φ
  have hlhs_eq := energyFormH1_ball_eq_torus_of_ae (u_i := ⟨partialDeriv i pH2,
    isPeriodicZeroMean_partialDeriv i pH2⟩) hr_pi hA_ae φ
  have hgrad_sol :=
    (eqtn_satisfied_by_gradient_matrix M PV_e p hp pH2 hpH2 i ψ).1
  have hPV_ibp : ∫ x, lineDeriv ℝ (φ : _ → ℝ) x (EuclideanSpace.single i (1 : ℝ)) *
        liftTorus (PV_e : T3 → ℝ) x =
      -∫ x, (φ : _ → ℝ) x * liftTorusVec dPV x i := by
    let φ_ni : 𝓓(nonInterfaceOpens M_cont p, ℝ) :=
      ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hBO_nonInt⟩
    have h1 := ((hdPV_weak.hasWeakLineDerivOn
      (EuclideanSpace.single i (1 : ℝ))).integral_lineDeriv_smul_eq_neg_integral_smul φ_ni)
    simpa [φ_ni, smul_eq_mul, innerSL_apply_apply, EuclideanSpace.inner_single_right] using h1
  have hM_ibp : ∫ x, lineDeriv ℝ (φ : _ → ℝ) x (EuclideanSpace.single 2 (1 : ℝ)) *
        liftTorusVec (gradH1 M) x i =
      -∫ x, (φ : _ → ℝ) x * liftTorusVec d3M x i := by
    let φ_un : 𝓓(unsatPhaseOpens M_cont p, ℝ) :=
      ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hBO_unsat⟩
    have h1 := ((hd3M_weak.clm_comp
      (EuclideanSpace.proj (𝕜 := ℝ) i)).integral_lineDeriv_smul_eq_neg_integral_smul φ_un)
    simpa [φ_un, smul_eq_mul] using h1
  have hrhs_ball : -∫ z : T3, ⟪F_gradSol M PV_e p i z,
        gradH1 ψ.toH1 z⟫_ℝ ∂torusMeasure =
      -∫ x in Metric.ball x₀ r, ⟪liftTorusVec (F_gradSol M PV_e p i) x,
        ∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x⟫_ℝ := by
    rw [show ψ = periodizeW1p0ZeroMean (B := B) subset_rfl hr_pi v_φ from rfl,
      gradH1_periodizeW1p0ZeroMean, periodizeW1p0_ofTestFunction]
    exact congrArg Neg.neg (integral_inner_gradH1_periodizeTestFunc
      (memLp_F_gradSol M PV_e p i) φ hr_pi (φ.tsupport_subset.trans subset_rfl))
  have hF_split : ∫ x in Metric.ball x₀ r, ⟪liftTorusVec (F_gradSol M PV_e p i) x,
        ∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x⟫_ℝ =
      (-∫ x, lineDeriv ℝ (φ : _ → ℝ) x (EuclideanSpace.single i (1 : ℝ)) *
          liftTorus (PV_e : T3 → ℝ) x) +
        (1 / 2 : ℝ) * ∫ x, lineDeriv ℝ (φ : _ → ℝ) x (EuclideanSpace.single 2 (1 : ℝ)) *
          liftTorusVec (gradH1 M) x i := by
    have h_int_ae : (fun x ↦ ⟪liftTorusVec (F_gradSol M PV_e p i) x,
          ∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x⟫_ℝ) =ᵐ[volume.restrict (Metric.ball x₀ r)]
        fun x ↦ -(lineDeriv ℝ (φ : _ → ℝ) x (EuclideanSpace.single i (1 : ℝ)) *
            liftTorus (PV_e : T3 → ℝ) x) +
          (1 / 2 : ℝ) * (lineDeriv ℝ (φ : _ → ℝ) x (EuclideanSpace.single 2 (1 : ℝ)) *
            liftTorusVec (gradH1 M) x i) := by
      filter_upwards [ae_restrict_of_ae (ae_liftTorus hM_cont),
        ae_restrict_of_ae (ae_liftTorus hp3_ae), ae_restrict_mem Metric.isOpen_ball.measurableSet]
        with x hxM hxp hxB
      have hlt : M.val (toTorus x) - (partialDeriv 2 p.toH1).val (toTorus x) < 0 := by
        rw [hxM, hxp, sub_neg]
        simpa [mem_unsatPhaseSet, liftPartial3_eq_of_ae_continuous hG_ae x] using hB_sub hxB
      rw [liftTorusVec_apply, F_gradSol_def, inner_add_left, inner_smul_left, inner_smul_left,
        real_inner_comm (∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x),
        real_inner_comm (∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x),
        ← lineDeriv_testFunc_eq_inner_gradient, ← lineDeriv_testFunc_eq_inner_gradient,
        heavisideUnsat_apply, ite_eq_left_iff.2 (fun h ↦ absurd hlt h)]
      simp [liftTorus_apply, liftTorusVec_apply, gradH1_apply]; ring
    have hi1 : Integrable (fun x ↦ lineDeriv ℝ (φ : _ → ℝ) x (EuclideanSpace.single i (1 : ℝ)) *
        liftTorus (PV_e : T3 → ℝ) x) volume := by
      simpa [smul_eq_mul] using TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
        ((hdPV_weak.mono hBO_nonInt).hasWeakLineDerivOn
          (EuclideanSpace.single i (1 : ℝ))).locallyIntegrableOn φ
          (EuclideanSpace.single i (1 : ℝ))
    have hi1n : Integrable (fun x ↦ -(lineDeriv ℝ (φ : _ → ℝ) x (EuclideanSpace.single i (1 : ℝ)) *
        liftTorus (PV_e : T3 → ℝ) x)) volume := hi1.neg
    have hi2 : Integrable (fun x ↦ lineDeriv ℝ (φ : _ → ℝ) x (EuclideanSpace.single 2 (1 : ℝ)) *
        liftTorusVec (gradH1 M) x i) volume := by
      simpa [smul_eq_mul] using TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
        ((hd3M_weak.mono hBO_unsat).clm_comp
          (EuclideanSpace.proj (𝕜 := ℝ) i)).locallyIntegrableOn φ
          (EuclideanSpace.single 2 (1 : ℝ))
    have hi2m : Integrable (fun x ↦ (1 / 2 : ℝ) * (lineDeriv ℝ (φ : _ → ℝ) x
        (EuclideanSpace.single 2 (1 : ℝ)) * liftTorusVec (gradH1 M) x i)) volume :=
      hi2.const_mul _
    rw [integral_congr_ae h_int_ae, integral_add hi1n.integrableOn hi2m.integrableOn,
      integral_neg, integral_const_mul,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
        rw [TauCeti.lineDeriv_of_notMem_tsupport (fun h ↦ hx (φ.tsupport_subset h)), zero_mul]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
        rw [TauCeti.lineDeriv_of_notMem_tsupport (fun h ↦ hx (φ.tsupport_subset h)), zero_mul])]
  have hg_int : ∫ x in Metric.ball x₀ r, hg_2.toLp g x * φ x =
      (-∫ x, (φ : _ → ℝ) x * liftTorusVec dPV x i) +
        (1 / 2 : ℝ) * ∫ x, (φ : _ → ℝ) x * liftTorusVec d3M x i := by
    have hi1 : Integrable (fun x ↦ (φ : _ → ℝ) x * liftTorusVec dPV x i) volume := by
      simpa [smul_eq_mul, EuclideanSpace.inner_single_right] using φ.integrable_smul
        ((hdPV_weak.mono hBO_nonInt).hasWeakLineDerivOn
          (EuclideanSpace.single i (1 : ℝ))).locallyIntegrableOn_deriv
    have hi1n : Integrable (fun x ↦ -((φ : _ → ℝ) x * liftTorusVec dPV x i)) volume := hi1.neg
    have hi2 : Integrable (fun x ↦ (φ : _ → ℝ) x * liftTorusVec d3M x i) volume := by
      simpa [smul_eq_mul] using φ.integrable_smul
        ((hd3M_weak.mono hBO_unsat).clm_comp
          (EuclideanSpace.proj (𝕜 := ℝ) i)).locallyIntegrableOn_deriv
    have hi2m : Integrable (fun x ↦ (1 / 2 : ℝ) * ((φ : _ → ℝ) x * liftTorusVec d3M x i))
        volume := hi2.const_mul _
    have hcon : ∫ x in Metric.ball x₀ r, hg_2.toLp g x * φ x =
        ∫ x in Metric.ball x₀ r, -((φ : _ → ℝ) x * liftTorusVec dPV x i) +
          (1 / 2 : ℝ) * ((φ : _ → ℝ) x * liftTorusVec d3M x i) := by
      refine integral_congr_ae (hg_2.coeFn_toLp.mono fun x hx ↦ ?_)
      dsimp only; rw [hx]; dsimp only [g]; ring
    rw [hcon, integral_add hi1n.integrableOn hi2m.integrableOn, integral_neg,
      integral_const_mul,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (φ.tsupport_subset h)), zero_mul]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (φ.tsupport_subset h)), zero_mul])]
  rw [hlhs_eq, hgrad_sol, hrhs_ball, hF_split, hPV_ibp, hM_ibp, hg_int]; ring

private lemma energyFormH1_ball_grad_sat {q : ℝ} (hq : 3 < q)
    {M : H1Torus} {M_cont : C(T3, ℝ)} (hM_cont : (M.val : T3 → ℝ) =ᵐ[torusMeasure] M_cont)
    {PV_e : L2Torus} {p : ZeroMeanH1Dot} (hp : weakSolution M.val (l2ToHMinus1 PV_e) p)
    {G : C(T3, EuclideanSpace ℝ (Fin 3))} (hG_ae : gradH1 p.toH1 =ᵐ[torusMeasure] G)
    {pLift : EuclideanSpace ℝ (Fin 3) → ℝ} (hpLift_grad : ∀ x, gradient pLift x = G (toTorus x))
    {dPV : T3 → EuclideanSpace ℝ (Fin 3)}
    (hdPV_weak : TauCeti.HasWeakFDerivOn volume (nonInterfaceOpens M_cont p)
      (liftTorus (PV_e : T3 → ℝ)) (fun x ↦ innerSL ℝ (liftTorusVec dPV x)))
    (hdPVq : MemLp dPV (ENNReal.ofReal q)
      (torusMeasure.restrict {z : T3 | M.val z ≠ (partialDeriv 2 p.toH1).val z}))
    {pH2 : H2Torus} (hpH2 : PeriodicSobolev.toLower (by decide : 1 ≤ 2) pH2 = p.toH1)
    {x₀ : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 < r) (hr_pi : r ≤ Real.pi)
    (hB_sub : Metric.ball x₀ r ⊆ satPhaseSet M_cont p) (i : Fin 3) :
    BallGradHolderOn q pLift x₀ r i := by
  let B : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
  have hphase := phaseSets_isOpen_of_ae_continuous M_cont hG_ae
  have hG2_cont : Continuous fun z : T3 ↦ G z 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp G.continuous
  let N_T3 : Set T3 := {z : T3 | M_cont z ≠ G z 2}
  have hN_open : IsOpen N_T3 := by
    rw [show N_T3 = {z : T3 | M_cont z < G z 2} ∪ {z : T3 | G z 2 < M_cont z} by
      ext z; exact ne_iff_lt_or_gt]
    exact (isOpen_lt M_cont.continuous hG2_cont).union (isOpen_lt hG2_cont M_cont.continuous)
  have hp3_ae : ((partialDeriv 2 p.toH1).val : T3 → ℝ) =ᵐ[torusMeasure] fun z ↦ G z 2 :=
    hG_ae.mono fun z hz ↦ by simpa [gradH1_apply] using congrArg (fun v ↦ v 2) hz
  have hN_ae : {z : T3 | M.val z ≠ (partialDeriv 2 p.toH1).val z} =ᵐ[torusMeasure] N_T3 := by
    filter_upwards [hM_cont, hp3_ae] with z hzM hzp
    change (M.val z ≠ (partialDeriv 2 p.toH1).val z) ↔ (M_cont z ≠ G z 2); rw [hzM, hzp]
  have hB_N : (B : Set _) ⊆ toTorus ⁻¹' N_T3 := hB_sub.trans fun x hx ↦ by
    have hlt : G (toTorus x) 2 < M_cont (toTorus x) := by
      simpa [mem_satPhaseSet, liftPartial3_eq_of_ae_continuous hG_ae x] using hx
    exact (ne_of_lt hlt).symm
  have hdPV_q : MemLp (liftTorusVec dPV) (ENNReal.ofReal q) (volume.restrict (B : Set _)) :=
    (liftTorusVec_def dPV).symm ▸ memLp_ball_comp_toTorus_of_memLp_restrict hN_open.measurableSet
      hN_ae hdPVq hB_N hr_pi
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ -(liftTorusVec dPV x i)
  have hg_q : MemLp g (ENNReal.ofReal q) (volume.restrict (B : Set _)) :=
    ((-(EuclideanSpace.proj (𝕜 := ℝ) i)).comp_memLp' hdPV_q)
  have hBO_sat : B ≤ satPhaseOpens M_cont p := by
    intro x hx; change x ∈ (satPhaseOpens M_cont p : Set _)
    rw [hphase.2.2.2.2.1]; exact hB_sub hx
  have hBO_nonInt : B ≤ nonInterfaceOpens M_cont p :=
    hBO_sat.trans (satPhaseOpens_le_nonInterfaceOpens M_cont p)
  have hA_ae : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ r)),
      A_gradSol p M (toTorus x) = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    filter_upwards [ae_restrict_of_ae (ae_liftTorus hM_cont),
      ae_restrict_of_ae (ae_liftTorus hp3_ae), ae_restrict_mem B.isOpen.measurableSet] with
      x hxM hxp hxB
    have hgt : 0 < M.val (toTorus x) - (partialDeriv 2 p.toH1).val (toTorus x) := by
      rw [hxM, hxp, sub_pos]
      simpa [mem_satPhaseSet, liftPartial3_eq_of_ae_continuous hG_ae x] using hB_sub hxB
    ext a c
    simp only [A_gradSol_apply, Matrix.one_apply, heavisideSat_apply]
    split_ifs with hac ha2 hge <;> try rfl
    · norm_num
    · exact absurd hgt.le hge
  have hfinB : IsFiniteMeasure (volume.restrict (B : Set (EuclideanSpace ℝ (Fin 3)))) :=
    isFiniteMeasure_restrict.2 (measure_ball_lt_top.ne)
  have hg_2 : MemLp g 2 (volume.restrict (B : Set _)) :=
    hg_q.mono_exponent ((by norm_num : (2 : ℝ≥0∞) = ENNReal.ofReal 2) ▸
      ENNReal.ofReal_le_ofReal (by linarith))
  refine contDiffOn_one_ball_of_energyFormH1 hq isUniformlyElliptic_one_phase hpLift_grad
    hG_ae hpH2 hr i hg_q hg_2 ?_
  intro φ
  let v_φ : TauCeti.W1p0 volume B 2 :=
    ⟨TauCeti.W1p.ofTestFunctionₗ volume B 2 φ, TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  let ψ : ZeroMeanH1Dot := periodizeW1p0ZeroMean (B := B) subset_rfl hr_pi v_φ
  have hlhs_eq := energyFormH1_ball_eq_torus_of_ae (u_i := ⟨partialDeriv i pH2,
    isPeriodicZeroMean_partialDeriv i pH2⟩) hr_pi hA_ae φ
  have hgrad_sol := (eqtn_satisfied_by_gradient_matrix M PV_e p hp pH2 hpH2 i ψ).1
  have hPV_ibp : ∫ x, lineDeriv ℝ (φ : _ → ℝ) x (EuclideanSpace.single i (1 : ℝ)) *
        liftTorus (PV_e : T3 → ℝ) x =
      -∫ x, (φ : _ → ℝ) x * liftTorusVec dPV x i := by
    let φ_ni : 𝓓(nonInterfaceOpens M_cont p, ℝ) :=
      ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hBO_nonInt⟩
    have h1 := ((hdPV_weak.hasWeakLineDerivOn
      (EuclideanSpace.single i (1 : ℝ))).integral_lineDeriv_smul_eq_neg_integral_smul φ_ni)
    simpa [φ_ni, smul_eq_mul, innerSL_apply_apply, EuclideanSpace.inner_single_right] using h1
  have hrhs_ball : -∫ z : T3, ⟪F_gradSol M PV_e p i z, gradH1 ψ.toH1 z⟫_ℝ ∂torusMeasure =
      -∫ x in Metric.ball x₀ r,
        ⟪liftTorusVec (F_gradSol M PV_e p i) x, ∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x⟫_ℝ := by
    rw [show ψ = periodizeW1p0ZeroMean (B := B) subset_rfl hr_pi v_φ from rfl,
      gradH1_periodizeW1p0ZeroMean, periodizeW1p0_ofTestFunction]
    exact congrArg Neg.neg (integral_inner_gradH1_periodizeTestFunc
      (memLp_F_gradSol M PV_e p i) φ hr_pi (φ.tsupport_subset.trans subset_rfl))
  have hF_split : ∫ x in Metric.ball x₀ r, ⟪liftTorusVec (F_gradSol M PV_e p i) x,
        ∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x⟫_ℝ =
      -∫ x, lineDeriv ℝ (φ : _ → ℝ) x (EuclideanSpace.single i (1 : ℝ)) *
        liftTorus (PV_e : T3 → ℝ) x := by
    have h_int_ae : (fun x ↦ ⟪liftTorusVec (F_gradSol M PV_e p i) x,
          ∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x⟫_ℝ) =ᵐ[volume.restrict (Metric.ball x₀ r)]
        fun x ↦ -(lineDeriv ℝ (φ : _ → ℝ) x (EuclideanSpace.single i (1 : ℝ)) *
          liftTorus (PV_e : T3 → ℝ) x) := by
      filter_upwards [ae_restrict_of_ae (ae_liftTorus hM_cont),
        ae_restrict_of_ae (ae_liftTorus hp3_ae), ae_restrict_mem Metric.isOpen_ball.measurableSet]
        with x hxM hxp hxB
      have hgt : 0 < M.val (toTorus x) - (partialDeriv 2 p.toH1).val (toTorus x) := by
        rw [hxM, hxp, sub_pos]
        simpa [mem_satPhaseSet, liftPartial3_eq_of_ae_continuous hG_ae x] using hB_sub hxB
      rw [liftTorusVec_apply, F_gradSol_def, inner_add_left, inner_smul_left, inner_smul_left,
        real_inner_comm (∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x),
        real_inner_comm (∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x),
        ← lineDeriv_testFunc_eq_inner_gradient, ← lineDeriv_testFunc_eq_inner_gradient,
        heavisideUnsat_apply, ite_eq_right_iff.2 (fun h ↦ absurd hgt (not_lt.2 h.le))]
      simp [liftTorus_apply]; ring
    have hi1 : Integrable (fun x ↦ lineDeriv ℝ (φ : _ → ℝ) x (EuclideanSpace.single i (1 : ℝ)) *
        liftTorus (PV_e : T3 → ℝ) x) volume := by
      simpa [smul_eq_mul] using TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
        ((hdPV_weak.mono hBO_nonInt).hasWeakLineDerivOn
          (EuclideanSpace.single i (1 : ℝ))).locallyIntegrableOn φ
          (EuclideanSpace.single i (1 : ℝ))
    rw [integral_congr_ae h_int_ae, integral_neg,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
        rw [TauCeti.lineDeriv_of_notMem_tsupport (fun h ↦ hx (φ.tsupport_subset h)), zero_mul])]
  have hg_int : ∫ x in Metric.ball x₀ r, hg_2.toLp g x * φ x =
      -∫ x, (φ : _ → ℝ) x * liftTorusVec dPV x i := by
    have hi1 : Integrable (fun x ↦ (φ : _ → ℝ) x * liftTorusVec dPV x i) volume := by
      simpa [smul_eq_mul, EuclideanSpace.inner_single_right] using φ.integrable_smul
        ((hdPV_weak.mono hBO_nonInt).hasWeakLineDerivOn
          (EuclideanSpace.single i (1 : ℝ))).locallyIntegrableOn_deriv
    have hcon : ∫ x in Metric.ball x₀ r, hg_2.toLp g x * φ x =
        ∫ x in Metric.ball x₀ r, -((φ : _ → ℝ) x * liftTorusVec dPV x i) := by
      refine integral_congr_ae (hg_2.coeFn_toLp.mono fun x hx ↦ ?_)
      dsimp only; rw [hx]; dsimp only [g]; ring
    rw [hcon, integral_neg,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (φ.tsupport_subset h)), zero_mul])]
  rw [hlhs_eq, hgrad_sol, hrhs_ball, hF_split, hPV_ibp, hg_int]; ring

/-! ### 3. Hölder Continuity of the Hessian (`lemma:Holder_cty_Hessian`) -/

/-- **Hölder continuity of the Hessian away from the interface**
(`lemma:Holder_cty_Hessian`, `JMFM_resubmission.tex:1091–1122`):
for `q > 3`, if `M ∈ H¹` is continuous with `∇M, ∂₃∇M ∈ L^q({M < ∂₃p})`, `PV_e ∈ L^q(𝕋³)`, and
`∇PV_e ∈ L^q({M ≠ ∂₃p})`, then the periodic lift `pLift` of any weak solution `p ∈ mathring{H}¹`
satisfies `pLift ∈ C^{2, 1 - 3/q}_{\mathrm{loc}}({M ≠ ∂₃p})`. -/
theorem lemma_Holder_cty_Hessian {q : ℝ} (hq : 3 < q)
    (M : H1Torus) (M_cont : C(T3, ℝ)) (hM_cont : (M.val : T3 → ℝ) =ᵐ[torusMeasure] M_cont)
    (PV_e : L2Torus) (p : ZeroMeanH1Dot) (hp : weakSolution M.val (l2ToHMinus1 PV_e) p)
    (hMq : MemLp (gradH1 M) (ENNReal.ofReal q)
      (torusMeasure.restrict {z : T3 | M.val z < (partialDeriv 2 p.toH1).val z}))
    (d3M : T3 → EuclideanSpace ℝ (Fin 3))
    (hd3M_weak : TauCeti.HasWeakLineDerivOn volume (unsatPhaseOpens M_cont p)
      (liftTorusVec (gradH1 M)) (liftTorusVec d3M) (EuclideanSpace.single 2 (1 : ℝ)))
    (hd3Mq : MemLp d3M (ENNReal.ofReal q)
      (torusMeasure.restrict {z : T3 | M.val z < (partialDeriv 2 p.toH1).val z}))
    (hPVq : MemLp (PV_e : T3 → ℝ) (ENNReal.ofReal q) torusMeasure)
    (dPV : T3 → EuclideanSpace ℝ (Fin 3))
    (hdPV_weak : TauCeti.HasWeakFDerivOn volume (nonInterfaceOpens M_cont p)
      (liftTorus (PV_e : T3 → ℝ)) (fun x ↦ innerSL ℝ (liftTorusVec dPV x)))
    (hdPVq : MemLp dPV (ENNReal.ofReal q)
      (torusMeasure.restrict {z : T3 | M.val z ≠ (partialDeriv 2 p.toH1).val z})) :
    ∃ pLift : EuclideanSpace ℝ (Fin 3) → ℝ,
      liftTorus (PeriodicSobolev.toL2 p.toH1) =ᵐ[volume] pLift ∧
      ContDiff ℝ 1 pLift ∧
      liftTorusVec (gradH1 p.toH1) =ᵐ[volume] gradient pLift ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), liftPartial3 p x = gradient pLift x 2) ∧
      ContDiffOn ℝ 2 pLift (nonInterfaceSet M_cont p) ∧
      ∀ x ∈ nonInterfaceSet M_cont p, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0,
        HolderOnWith K (Real.toNNReal (1 - 3 / q)) (iteratedFDeriv ℝ 2 pLift) T := by
  obtain ⟨G, pLift, hG_ae, hpLift_cd, hpLift_ae, hpLift_grad, -, -, -, -, -, -, -⟩ :=
    cor_phases_are_open hq M M_cont hM_cont PV_e p hp hMq hPVq
  obtain ⟨pH2, hpH2, -⟩ := lemma_H_2_reg M PV_e p hp
  have hphase := phaseSets_isOpen_of_ae_continuous M_cont hG_ae
  have hu_open : IsOpen (unsatPhaseSet M_cont p) := hphase.1
  have hs_open : IsOpen (satPhaseSet M_cont p) := hphase.2.1
  have hn_open : IsOpen (nonInterfaceSet M_cont p) := hphase.2.2.1
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hloc (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ nonInterfaceSet M_cont p) (i : Fin 3) :
      ContDiffAt ℝ 1 (fun z ↦ fderiv ℝ pLift z (b i)) x ∧
        ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0,
          HolderOnWith K (Real.toNNReal (1 - 3 / q))
            (gradient (fun z ↦ fderiv ℝ pLift z (b i))) T := by
    rw [nonInterfaceSet_eq_union] at hx
    rcases hx with hxu | hxs
    · obtain ⟨R₀, hR₀, hR₀u⟩ := Metric.isOpen_iff.1 hu_open x hxu
      let r : ℝ := min R₀ Real.pi
      have hr : 0 < r := lt_min hR₀ Real.pi_pos
      have hball : Metric.ball x r ⊆ unsatPhaseSet M_cont p :=
        (Metric.ball_subset_ball (min_le_left R₀ Real.pi)).trans hR₀u
      obtain ⟨hcd, hhol⟩ := energyFormH1_ball_grad_unsat hq hM_cont hp hG_ae hpLift_grad
        hd3M_weak hd3Mq hdPV_weak hdPVq hpH2 hr (min_le_right R₀ Real.pi) hball i
      exact ⟨hcd.contDiffAt (Metric.ball_mem_nhds x hr), hhol x (Metric.mem_ball_self hr)⟩
    · obtain ⟨R₀, hR₀, hR₀s⟩ := Metric.isOpen_iff.1 hs_open x hxs
      let r : ℝ := min R₀ Real.pi
      have hr : 0 < r := lt_min hR₀ Real.pi_pos
      have hball : Metric.ball x r ⊆ satPhaseSet M_cont p :=
        (Metric.ball_subset_ball (min_le_left R₀ Real.pi)).trans hR₀s
      obtain ⟨hcd, hhol⟩ := energyFormH1_ball_grad_sat hq hM_cont hp hG_ae hpLift_grad
        hdPV_weak hdPVq hpH2 hr (min_le_right R₀ Real.pi) hball i
      exact ⟨hcd.contDiffAt (Metric.ball_mem_nhds x hr), hhol x (Metric.mem_ball_self hr)⟩
  have hdi_cd (i : Fin 3) : ContDiffOn ℝ 1 (fun z ↦ fderiv ℝ pLift z (b i))
      (nonInterfaceSet M_cont p) := hn_open.contDiffOn_iff.2 fun x hx ↦ (hloc x hx i).1
  have hfd_eq : fderiv ℝ pLift = fun z ↦ ∑ i : Fin 3,
      (fderiv ℝ pLift z (b i)) • innerSL ℝ (b i) := by
    ext z v
    calc fderiv ℝ pLift z v
        = fderiv ℝ pLift z (∑ i : Fin 3, ⟪b i, v⟫_ℝ • b i) := by
          congr 1; exact (b.sum_repr' v).symm
      _ = ∑ i : Fin 3, fderiv ℝ pLift z (b i) * ⟪b i, v⟫_ℝ := by
          rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, smul_eq_mul, mul_comm]
      _ = (∑ i : Fin 3, (fderiv ℝ pLift z (b i)) • innerSL ℝ (b i)) v := by simp [smul_eq_mul]
  have hpLift_cd2 : ContDiffOn ℝ 2 pLift (nonInterfaceSet M_cont p) := by
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_cast,
      contDiffOn_succ_iff_fderiv_of_isOpen hn_open]
    refine ⟨(hpLift_cd.differentiable one_ne_zero).differentiableOn, by simp, ?_⟩
    rw [hfd_eq]; exact ContDiffOn.sum fun i _ ↦ (hdi_cd i).smul contDiffOn_const
  have hgrad_ae : liftTorusVec (gradH1 p.toH1) =ᵐ[volume] gradient pLift := by
    filter_upwards [ae_liftTorusVec_eq hG_ae] with x hx
    exact (hx.trans (liftTorusVec_apply _ x)).trans (hpLift_grad x).symm
  have hhol2 : ∀ x ∈ nonInterfaceSet M_cont p, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0,
      HolderOnWith K (Real.toNNReal (1 - 3 / q)) (iteratedFDeriv ℝ 2 pLift) T := by
    intro x hx
    choose T_i hT_i K_i hK_i using fun i : Fin 3 ↦ (hloc x hx i).2
    let T := nonInterfaceSet M_cont p ∩ (T_i 0 ∩ (T_i 1 ∩ T_i 2))
    have hT_nhds : T ∈ 𝓝 x := Filter.inter_mem (hn_open.mem_nhds hx)
      (Filter.inter_mem (hT_i 0) (Filter.inter_mem (hT_i 1) (hT_i 2)))
    let D : ℝ := max (K_i 0 : ℝ) (max (K_i 1 : ℝ) (K_i 2 : ℝ))
    have hD_nn : 0 ≤ D := le_trans (K_i 0).2 (le_max_left _ _)
    have hdiff_fd : ∀ z ∈ T, DifferentiableAt ℝ (fderiv ℝ pLift) z := fun z hz ↦
      ((hpLift_cd2.fderiv_of_isOpen hn_open (by norm_num)).differentiableOn
        one_ne_zero).differentiableAt (hn_open.mem_nhds hz.1)
    have hdir (i : Fin 3) (a : EuclideanSpace ℝ (Fin 3)) (ha : a ∈ T)
        (c : EuclideanSpace ℝ (Fin 3)) (hc : c ∈ T) :
        dist (∇ (fun z ↦ fderiv ℝ pLift z (b i)) a)
            (∇ (fun z ↦ fderiv ℝ pLift z (b i)) c) ≤
          D * dist a c ^ ((Real.toNNReal (1 - 3 / q) : ℝ≥0) : ℝ) := by
      have ha_i : a ∈ T_i i := by fin_cases i <;> [exact ha.2.1; exact ha.2.2.1; exact ha.2.2.2]
      have hc_i : c ∈ T_i i := by fin_cases i <;> [exact hc.2.1; exact hc.2.2.1; exact hc.2.2.2]
      have hKi_le : (K_i i : ℝ) ≤ D := by
        fin_cases i
        · exact le_max_left _ _
        · exact le_trans (le_max_left _ _) (le_max_right _ _)
        · exact le_trans (le_max_right _ _) (le_max_right _ _)
      exact ((hK_i i).dist_le ha_i hc_i).trans (mul_le_mul_of_nonneg_right hKi_le (by positivity))
    exact ⟨T, hT_nhds, _,
      b.holderOnWith_iteratedFDeriv_two_of_dist_gradient_le hD_nn hdiff_fd hdir⟩
  exact ⟨pLift, hpLift_ae, hpLift_cd, hgrad_ae,
    fun x ↦ (liftPartial3_eq_of_ae_continuous hG_ae x).trans (congrArg (fun v ↦ v 2)
      (hpLift_grad x)).symm,
    hpLift_cd2, hhol2⟩

end Papers.arxiv_2301_07611
