module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamika P. Kekulthotuwage Don, Kevin
   Burrage, Kate J. Helmstedt, Pamela M. Burrage, "Stability switching in Lotka-Volterra and
   Ricker-type predator-prey systems with arbitrary step size", arXiv:2303.00967 (v1),
   https://arxiv.org/abs/2303.00967v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.DifferenceEquation.Stability
public import Papers.arxiv_2303_00967.ModelsAndEquilibria
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import PaperLib.Analysis.Complex.UnitDiskStability
import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-!
# Discrete-Time Stability Classification and Continuous-Time Connections

Arbitrary-step discrete-time local stability, hyperbolicity, saddle, and repelling
classifications at the equilibria $E_1 = (0, 0)$, $E_2 = (K, 0)$, and
$E_3 = (c/(\alpha\gamma), (r/\alpha)(1 - c/(K\alpha\gamma)))$ for the forward-Euler Ricker-type
and logistic Lotka–Volterra predator–prey maps, together with the forward-Euler eigenvalue
correspondence $\mu = 1 + h\lambda$ and Schur-to-topological asymptotic stability bridge.

## Main declarations

* `Papers.arxiv_2303_00967.isDiscreteLocallyAsymptoticallyStable_of_isPlanarAttractingFixedPt`:
  Schur-to-topological local asymptotic stability bridge on `ℝ × ℝ`.
* `Papers.arxiv_2303_00967.isPlanarJacobianEigenvalue_euler_iff`:
  forward-Euler eigenvalue correspondence $\mu = 1 + h\lambda$.
* `Papers.arxiv_2303_00967.isPlanarSaddleFixedPt_discreteRickerMap_eq1_iff`,
  `Papers.arxiv_2303_00967.isPlanarSaddleFixedPt_discreteLVMap_eq1_iff`:
  saddle and repelling classifications at $E_1 = (0, 0)$.
* `Papers.arxiv_2303_00967.isPlanarAttractingFixedPt_discreteRickerMap_eq2_iff`,
  `Papers.arxiv_2303_00967.isPlanarAttractingFixedPt_discreteLVMap_eq2_iff`,
  `Papers.arxiv_2303_00967.isPlanarSaddleFixedPt_discreteRickerMap_eq2_of_neg`,
  `Papers.arxiv_2303_00967.isPlanarSaddleFixedPt_discreteLVMap_eq2_of_neg`:
  asymptotic stability, non-hyperbolicity, and saddle classifications at $E_2 = (K, 0)$.
* `Papers.arxiv_2303_00967.isPlanarAttractingFixedPt_discreteRickerMap_eq3_iff`,
  `Papers.arxiv_2303_00967.isPlanarAttractingFixedPt_discreteLVMap_eq3_iff`:
  complete step-size stability classification at the coexistence equilibrium $E_3$.

## Source correspondence

Formalizes Section 3 (, items (i)–(iii) and Equation
) and the discrete columns of Table 1 of
`arXiv:2303.00967v1`.

## Formalization Notes

See `README.md#formalization-notes` for the repaired threshold conditions at $E_2$ and $E_3$.
-/

public section

namespace Papers.arxiv_2303_00967

open PaperLib

noncomputable section

section GeneralBridges

private lemma hasFDerivAt_conj_finTwoArrow {W : ℝ × ℝ → ℝ × ℝ} {z₀ : ℝ × ℝ}
    (hdiff : DifferentiableAt ℝ W z₀) :
    let e : (Fin 2 → ℝ) ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
    HasFDerivAt (fun x : Fin 2 → ℝ ↦ e.symm (W (e x)))
      (Matrix.mulVecLin (Dynamics.planarJacobianMatrix W z₀)).toContinuousLinearMap
      (e.symm z₀) := by
  intro e
  have hW : HasFDerivAt W (fderiv ℝ W z₀) (e (e.symm z₀)) := by
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hdiff.hasFDerivAt
  have hcomp := (e.symm : (ℝ × ℝ) →L[ℝ] (Fin 2 → ℝ)).hasFDerivAt.comp (e.symm z₀)
    (hW.comp (e.symm z₀) (e : (Fin 2 → ℝ) →L[ℝ] (ℝ × ℝ)).hasFDerivAt)
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  have hv : e v = (v 0, v 1) := by
    ext <;> simp [e, ContinuousLinearEquiv.finTwoArrow_apply]
  have hlin : (fderiv ℝ W z₀) (v 0, v 1) =
      v 0 • (fderiv ℝ W z₀) (1, 0) + v 1 • (fderiv ℝ W z₀) (0, 1) := by
    conv_lhs =>
      rw [show (v 0, v 1) = v 0 • ((1 : ℝ), (0 : ℝ)) + v 1 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp]
    rw [map_add, map_smul, map_smul]
  ext i
  fin_cases i <;>
    simp [e, ContinuousLinearEquiv.finTwoArrow_symm_apply, hv, hlin, smul_eq_mul,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Dynamics.planarJacobianMatrix_zero_zero, Dynamics.planarJacobianMatrix_zero_one,
      Dynamics.planarJacobianMatrix_one_zero, Dynamics.planarJacobianMatrix_one_one, mul_comm]

/-- Any attracting planar fixed point (all Jacobian eigenvalues strictly inside the unit disk)
is discrete-time locally asymptotically stable in the topological sense. -/
theorem isDiscreteLocallyAsymptoticallyStable_of_isPlanarAttractingFixedPt
    {W : ℝ × ℝ → ℝ × ℝ} {z₀ : ℝ × ℝ}
    (h : Dynamics.IsPlanarAttractingFixedPt W z₀) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable W z₀ := by
  have hfix : Function.IsFixedPt W z₀ := h.isFixedPt
  have hdiff : DifferentiableAt ℝ W z₀ := h.differentiableAt
  obtain ⟨hF1, hFm1, hC⟩ := (Dynamics.isPlanarAttractingFixedPt_iff_jury hfix hdiff).mp h
  let J : Matrix (Fin 2) (Fin 2) ℝ := Dynamics.planarJacobianMatrix W z₀
  have hB : Dynamics.planarCharPolyB W z₀ = -J.trace := Dynamics.planarCharPolyB_apply W z₀
  have hC_eq : Dynamics.planarCharPolyC W z₀ = J.det := Dynamics.planarCharPolyC_apply W z₀
  rw [hB, hC_eq, Dynamics.monicQuadraticEval_one] at hF1
  rw [hB, hC_eq, Dynamics.monicQuadraticEval_neg_one] at hFm1
  rw [hC_eq] at hC
  have hschur : J.IsSchurStable :=
    (Matrix.isSchurStable_fin_two_iff J).mpr
      ⟨by linarith, by linarith, abs_lt.mpr ⟨by linarith, hC⟩⟩
  let e : (Fin 2 → ℝ) ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ e.symm (W (e x))
  have hf_fix : f (e.symm z₀) = e.symm z₀ := by
    simp only [f, ContinuousLinearEquiv.apply_symm_apply, hfix.eq]
  have hf_las : Dynamics.IsDiscreteLocallyAsymptoticallyStable f (e.symm z₀) :=
    Dynamics.isDiscreteLocallyAsymptoticallyStable_of_isSchurStable hf_fix
      (hasFDerivAt_conj_finTwoArrow hdiff) hschur
  have hconj : Function.Semiconj e.toHomeomorph f W := fun x ↦ by
    simp only [f, ContinuousLinearEquiv.coe_toHomeomorph, ContinuousLinearEquiv.apply_symm_apply]
  have hW_las := (Dynamics.isDiscreteLocallyAsymptoticallyStable_homeomorph_iff
    e.toHomeomorph hconj).mpr hf_las
  simpa only [ContinuousLinearEquiv.coe_toHomeomorph, ContinuousLinearEquiv.apply_symm_apply]
    using hW_las

/-- Forward-Euler Jacobian eigenvalue correspondence: if `V` has Fréchet derivative
`ODE.prodMatrixCLM J` at `z₀`, then the eigenvalues of the forward-Euler map `z ↦ z + h • V z` at
`z₀` are precisely `1 + h * lam` as `lam` ranges over the Jacobian eigenvalues of `V` at `z₀`. -/
theorem isPlanarJacobianEigenvalue_euler_iff
    {V : ℝ × ℝ → ℝ × ℝ} {J : Matrix (Fin 2) (Fin 2) ℝ} {z₀ : ℝ × ℝ}
    (hV : HasFDerivAt V (ODE.prodMatrixCLM J) z₀) (h : ℝ) (μ : ℂ) :
    Dynamics.IsPlanarJacobianEigenvalue (fun z ↦ z + h • V z) z₀ μ ↔
      ∃ lam : ℂ, Dynamics.IsPlanarJacobianEigenvalue V z₀ lam ∧ μ = 1 + (h : ℂ) * lam := by
  have hV_mat : Dynamics.planarJacobianMatrix V z₀ = J := by
    rw [Dynamics.planarJacobianMatrix_of_hasFDerivAt hV]
    ext i j; fin_cases i <;> fin_cases j <;> simp [ODE.prodMatrixCLM_apply]
  have hE_fderiv : HasFDerivAt (fun z ↦ z + h • V z) (ODE.prodMatrixCLM (1 + h • J)) z₀ := by
    refine ((hasFDerivAt_id z₀).add (hV.const_smul h)).congr_fderiv
      (ContinuousLinearMap.ext fun p ↦ ?_)
    ext <;> simp [ODE.prodMatrixCLM_apply] <;> ring
  have hE_mat : Dynamics.planarJacobianMatrix (fun z ↦ z + h • V z) z₀ = 1 + h • J := by
    rw [Dynamics.planarJacobianMatrix_of_hasFDerivAt hE_fderiv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [ODE.prodMatrixCLM_apply]
  have hBV : Dynamics.planarCharPolyB V z₀ = -(J 0 0 + J 1 1) := by
    rw [Dynamics.planarCharPolyB_apply, hV_mat, Matrix.trace_fin_two]
  have hCV : Dynamics.planarCharPolyC V z₀ = J 0 0 * J 1 1 - J 0 1 * J 1 0 := by
    rw [Dynamics.planarCharPolyC_apply, hV_mat, Matrix.det_fin_two]
  have hBE : Dynamics.planarCharPolyB (fun z ↦ z + h • V z) z₀ = -(2 + h * (J 0 0 + J 1 1)) := by
    rw [Dynamics.planarCharPolyB_apply, hE_mat, Matrix.trace_fin_two]
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul]; ring
  have hCE : Dynamics.planarCharPolyC (fun z ↦ z + h • V z) z₀ =
      1 + h * (J 0 0 + J 1 1) + h ^ 2 * (J 0 0 * J 1 1 - J 0 1 * J 1 0) := by
    rw [Dynamics.planarCharPolyC_apply, hE_mat, Matrix.det_fin_two]
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one,
      not_false_eq_true, one_ne_zero, Matrix.smul_apply, smul_eq_mul]; ring
  rw [Dynamics.isPlanarJacobianEigenvalue_iff_quad_eq_zero, hBE, hCE]
  simp only [Dynamics.isPlanarJacobianEigenvalue_iff_quad_eq_zero, hBV, hCV]
  by_cases hh : h = 0
  · subst hh
    have hzero : μ ^ 2 + ((-(2 + 0 * (J 0 0 + J 1 1)) : ℝ) : ℂ) * μ +
        ((1 + 0 * (J 0 0 + J 1 1) + 0 ^ 2 * (J 0 0 * J 1 1 - J 0 1 * J 1 0) : ℝ) : ℂ) =
        (μ - 1) ^ 2 := by push_cast; ring
    rw [hzero, sq_eq_zero_iff, sub_eq_zero]
    obtain ⟨z₁, z₂, hroots⟩ := Dynamics.exists_isQuadraticRootPair
      (-(J 0 0 + J 1 1)) (J 0 0 * J 1 1 - J 0 1 * J 1 0)
    have hz₁ : z₁ ^ 2 + ((-(J 0 0 + J 1 1) : ℝ) : ℂ) * z₁ +
        ((J 0 0 * J 1 1 - J 0 1 * J 1 0 : ℝ) : ℂ) = 0 := by
      rw [hroots.eval_eq_mul_sub, sub_self, zero_mul]
    exact ⟨fun hμ ↦ ⟨z₁, hz₁, by simp [hμ]⟩, fun ⟨_, _, hμ⟩ ↦ by simpa using hμ⟩
  · have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
    constructor
    · intro hμ
      refine ⟨(μ - 1) / (h : ℂ), ?_, by field_simp [hhC]; ring⟩
      have hid : (h : ℂ) ^ 2 * (((μ - 1) / (h : ℂ)) ^ 2 +
          ((-(J 0 0 + J 1 1) : ℝ) : ℂ) * ((μ - 1) / (h : ℂ)) +
          ((J 0 0 * J 1 1 - J 0 1 * J 1 0 : ℝ) : ℂ)) =
          μ ^ 2 + ((-(2 + h * (J 0 0 + J 1 1)) : ℝ) : ℂ) * μ +
          ((1 + h * (J 0 0 + J 1 1) + h ^ 2 * (J 0 0 * J 1 1 - J 0 1 * J 1 0) : ℝ) : ℂ) := by
        push_cast; field_simp [hhC]; ring
      rw [hμ] at hid
      exact (mul_eq_zero.mp hid).resolve_left (pow_ne_zero 2 hhC)
    · rintro ⟨lam, hlam, rfl⟩
      have hid : (1 + (h : ℂ) * lam) ^ 2 +
          ((-(2 + h * (J 0 0 + J 1 1)) : ℝ) : ℂ) * (1 + (h : ℂ) * lam) +
          ((1 + h * (J 0 0 + J 1 1) + h ^ 2 * (J 0 0 * J 1 1 - J 0 1 * J 1 0) : ℝ) : ℂ) =
          (h : ℂ) ^ 2 * (lam ^ 2 + ((-(J 0 0 + J 1 1) : ℝ) : ℂ) * lam +
          ((J 0 0 * J 1 1 - J 0 1 * J 1 0 : ℝ) : ℂ)) := by push_cast; ring
      rw [hid, hlam, mul_zero]

private lemma abs_one_sub_mul_lt_one_iff {h a : ℝ} (hh : 0 < h) (ha : 0 < a) :
    |1 - h * a| < 1 ↔ h < 2 / a := by
  rw [abs_lt, lt_div_iff₀ ha]
  have hha : 0 < h * a := mul_pos hh ha
  exact ⟨fun hcond ↦ by linarith [hcond.1], fun hlt ↦ ⟨by linarith, by linarith⟩⟩

private lemma abs_one_sub_mul_eq_one_iff {h a : ℝ} (hh : 0 < h) (ha : 0 < a) :
    |1 - h * a| = 1 ↔ h = 2 / a := by
  rw [eq_div_iff ha.ne']
  have hha : 0 < h * a := mul_pos hh ha
  exact ⟨fun h1 ↦ by
      rcases (abs_eq (by positivity : (0 : ℝ) ≤ 1)).mp h1 with hpos | hneg <;> linarith,
    fun heq ↦ by rw [show 1 - h * a = -1 by linarith, abs_neg, abs_one]⟩

private lemma one_lt_abs_one_sub_mul_iff {h a : ℝ} (hh : 0 < h) (ha : 0 < a) :
    1 < |1 - h * a| ↔ 2 / a < h := by
  rw [lt_abs, div_lt_iff₀ ha]
  have hha : 0 < h * a := mul_pos hh ha
  exact ⟨fun h1 ↦ by rcases h1 with hpos | hneg <;> linarith, fun hgt ↦ Or.inr (by linarith)⟩

private lemma upperTriangular_isPlanarJacobianEigenvalue_iff
    {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ} {J : Matrix (Fin 2) (Fin 2) ℝ}
    (hJ : Dynamics.planarJacobianMatrix W z = J) (h10 : J 1 0 = 0) (μ : ℂ) :
    Dynamics.IsPlanarJacobianEigenvalue W z μ ↔ μ = ((J 0 0 : ℝ) : ℂ) ∨ μ = ((J 1 1 : ℝ) : ℂ) := by
  have hB : Dynamics.planarCharPolyB W z = -(J 0 0 + J 1 1) := by
    rw [Dynamics.planarCharPolyB_apply, hJ, Matrix.trace_fin_two]
  have hC : Dynamics.planarCharPolyC W z = J 0 0 * J 1 1 := by
    rw [Dynamics.planarCharPolyC_apply, hJ, Matrix.det_fin_two, h10, mul_zero, sub_zero]
  have hroots : Dynamics.IsQuadraticRootPair
      (Dynamics.planarCharPolyB W z) (Dynamics.planarCharPolyC W z)
      ((J 0 0 : ℝ) : ℂ) ((J 1 1 : ℝ) : ℂ) := by
    rw [Dynamics.isQuadraticRootPair_iff, hB, hC]; push_cast; exact ⟨by ring, by ring⟩
  exact Dynamics.isPlanarJacobianEigenvalue_iff_of_isQuadraticRootPair hroots

private lemma upperTriangular_isPlanarAttractingFixedPt_iff
    {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ} {J : Matrix (Fin 2) (Fin 2) ℝ}
    (hfix : Function.IsFixedPt W z) (hdiff : DifferentiableAt ℝ W z)
    (hJ : Dynamics.planarJacobianMatrix W z = J) (h10 : J 1 0 = 0) :
    Dynamics.IsPlanarAttractingFixedPt W z ↔ |J 0 0| < 1 ∧ |J 1 1| < 1 := by
  rw [Dynamics.isPlanarAttractingFixedPt_iff]
  simp only [hfix, hdiff, true_and, upperTriangular_isPlanarJacobianEigenvalue_iff hJ h10,
    forall_eq_or_imp, forall_eq, Complex.norm_real, Real.norm_eq_abs]

private lemma upperTriangular_isPlanarRepellingFixedPt_iff
    {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ} {J : Matrix (Fin 2) (Fin 2) ℝ}
    (hfix : Function.IsFixedPt W z) (hdiff : DifferentiableAt ℝ W z)
    (hJ : Dynamics.planarJacobianMatrix W z = J) (h10 : J 1 0 = 0) :
    Dynamics.IsPlanarRepellingFixedPt W z ↔ 1 < |J 0 0| ∧ 1 < |J 1 1| := by
  rw [Dynamics.isPlanarRepellingFixedPt_iff]
  simp only [hfix, hdiff, true_and, upperTriangular_isPlanarJacobianEigenvalue_iff hJ h10,
    forall_eq_or_imp, forall_eq, Complex.norm_real, Real.norm_eq_abs]

private lemma upperTriangular_isPlanarHyperbolicFixedPt_iff
    {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ} {J : Matrix (Fin 2) (Fin 2) ℝ}
    (hfix : Function.IsFixedPt W z) (hdiff : DifferentiableAt ℝ W z)
    (hJ : Dynamics.planarJacobianMatrix W z = J) (h10 : J 1 0 = 0) :
    Dynamics.IsPlanarHyperbolicFixedPt W z ↔ |J 0 0| ≠ 1 ∧ |J 1 1| ≠ 1 := by
  rw [Dynamics.isPlanarHyperbolicFixedPt_iff]
  simp only [hfix, hdiff, true_and, upperTriangular_isPlanarJacobianEigenvalue_iff hJ h10,
    forall_eq_or_imp, forall_eq, Complex.norm_real, Real.norm_eq_abs]

private lemma upperTriangular_isPlanarSaddleFixedPt_iff
    {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ} {J : Matrix (Fin 2) (Fin 2) ℝ}
    (hfix : Function.IsFixedPt W z) (hdiff : DifferentiableAt ℝ W z)
    (hJ : Dynamics.planarJacobianMatrix W z = J) (h10 : J 1 0 = 0) :
    Dynamics.IsPlanarSaddleFixedPt W z ↔
      (|J 0 0| < 1 ∧ 1 < |J 1 1|) ∨ (|J 1 1| < 1 ∧ 1 < |J 0 0|) := by
  rw [Dynamics.isPlanarSaddleFixedPt_iff,
    upperTriangular_isPlanarHyperbolicFixedPt_iff hfix hdiff hJ h10,
    upperTriangular_isPlanarAttractingFixedPt_iff hfix hdiff hJ h10,
    upperTriangular_isPlanarRepellingFixedPt_iff hfix hdiff hJ h10]
  constructor
  · rintro ⟨⟨ha, hd⟩, hnattr, hnrep⟩
    rcases lt_or_gt_of_ne ha with ha_lt | ha_gt <;> rcases lt_or_gt_of_ne hd with hd_lt | hd_gt
    · exact absurd ⟨ha_lt, hd_lt⟩ hnattr
    · exact Or.inl ⟨ha_lt, hd_gt⟩
    · exact Or.inr ⟨hd_lt, ha_gt⟩
    · exact absurd ⟨ha_gt, hd_gt⟩ hnrep
  · rintro (⟨ha_lt, hd_gt⟩ | ⟨hd_lt, ha_gt⟩)
    · exact ⟨⟨ne_of_lt ha_lt, ne_of_gt hd_gt⟩, fun h ↦ lt_irrefl (1 : ℝ) (hd_gt.trans h.2),
        fun h ↦ lt_irrefl (1 : ℝ) (h.1.trans ha_lt)⟩
    · exact ⟨⟨ne_of_gt ha_gt, ne_of_lt hd_lt⟩, fun h ↦ lt_irrefl (1 : ℝ) (ha_gt.trans h.1),
        fun h ↦ lt_irrefl (1 : ℝ) (h.2.trans hd_lt)⟩

end GeneralBridges

section ExtinctionEquilibriumE1

private lemma isFixedPt_discreteRickerMap_eq1 (r K α γ c h : ℝ) :
    Function.IsFixedPt (discreteRickerMap r K α γ c h) eq1 := by
  rw [Function.IsFixedPt]; ext <;> simp

private lemma isFixedPt_discreteLVMap_eq1 (r K α γ c h : ℝ) :
    Function.IsFixedPt (discreteLVMap r K α γ c h) eq1 := by
  rw [Function.IsFixedPt]; ext <;> simp

private lemma discreteRickerJacobianMat_eq1_zero_zero (r K α γ c h : ℝ) :
    discreteRickerJacobianMat r K α γ c h eq1 0 0 = 1 + h * (Real.exp r - 1) := by
  simp

private lemma discreteRickerJacobianMat_eq1_one_one (r K α γ c h : ℝ) :
    discreteRickerJacobianMat r K α γ c h eq1 1 1 = 1 + h * (Real.exp (-c) - 1) := by
  simp

private lemma discreteLVJacobianMat_eq1_zero_zero (r K α γ c h : ℝ) :
    discreteLVJacobianMat r K α γ c h eq1 0 0 = 1 + h * r := by
  simp

private lemma discreteLVJacobianMat_eq1_one_one (r K α γ c h : ℝ) :
    discreteLVJacobianMat r K α γ c h eq1 1 1 = 1 - h * c := by
  simp [sub_eq_add_neg]

/-- The Jacobian eigenvalues of `discreteRickerMap` at $E_1 = (0, 0)$ are
$1 + h(e^r - 1)$ and $1 + h(e^{-c} - 1)$ (Section 3, Equation ). -/
theorem isPlanarJacobianEigenvalue_discreteRickerMap_eq1_iff
    (r K α γ c h : ℝ) (μ : ℂ) :
    Dynamics.IsPlanarJacobianEigenvalue (discreteRickerMap r K α γ c h) eq1 μ ↔
      μ = ((1 + h * (Real.exp r - 1) : ℝ) : ℂ) ∨
        μ = ((1 + h * (Real.exp (-c) - 1) : ℝ) : ℂ) := by
  rw [upperTriangular_isPlanarJacobianEigenvalue_iff
    (planarJacobianMatrix_discreteRickerMap r K α γ c h eq1) (by simp),
    discreteRickerJacobianMat_eq1_zero_zero, discreteRickerJacobianMat_eq1_one_one]

/-- The Jacobian eigenvalues of `discreteLVMap` at $E_1 = (0, 0)$ are
$1 + hr$ and $1 - hc$ (Section 3, Equation ). -/
theorem isPlanarJacobianEigenvalue_discreteLVMap_eq1_iff
    (r K α γ c h : ℝ) (μ : ℂ) :
    Dynamics.IsPlanarJacobianEigenvalue (discreteLVMap r K α γ c h) eq1 μ ↔
      μ = ((1 + h * r : ℝ) : ℂ) ∨ μ = ((1 - h * c : ℝ) : ℂ) := by
  rw [upperTriangular_isPlanarJacobianEigenvalue_iff
    (planarJacobianMatrix_discreteLVMap r K α γ c h eq1) (by simp),
    discreteLVJacobianMat_eq1_zero_zero, discreteLVJacobianMat_eq1_one_one]

/-- For $r > 0$ and $h > 0$, $E_1 = (0, 0)$ is never an attracting fixed point of
`discreteRickerMap` (Section 3 and Table 1). -/
theorem not_isPlanarAttractingFixedPt_discreteRickerMap_eq1
    {r K α γ c h : ℝ} (hr : 0 < r) (hh : 0 < h) :
    ¬ Dynamics.IsPlanarAttractingFixedPt (discreteRickerMap r K α γ c h) eq1 := by
  rw [upperTriangular_isPlanarAttractingFixedPt_iff
    (isFixedPt_discreteRickerMap_eq1 r K α γ c h)
    (hasFDerivAt_discreteRickerMap r K α γ c h eq1).differentiableAt
    (planarJacobianMatrix_discreteRickerMap r K α γ c h eq1) (by simp),
    discreteRickerJacobianMat_eq1_zero_zero]
  have hexp : 1 < Real.exp r := Real.one_lt_exp_iff.mpr hr
  have hgt : 1 < 1 + h * (Real.exp r - 1) := by nlinarith
  exact fun hlt ↦ lt_irrefl (1 : ℝ) (hgt.trans ((le_abs_self _).trans_lt hlt.1))

/-- For $r > 0$ and $h > 0$, $E_1 = (0, 0)$ is never an attracting fixed point of
`discreteLVMap` (Section 3 and Table 1). -/
theorem not_isPlanarAttractingFixedPt_discreteLVMap_eq1
    {r K α γ c h : ℝ} (hr : 0 < r) (hh : 0 < h) :
    ¬ Dynamics.IsPlanarAttractingFixedPt (discreteLVMap r K α γ c h) eq1 := by
  rw [upperTriangular_isPlanarAttractingFixedPt_iff
    (isFixedPt_discreteLVMap_eq1 r K α γ c h)
    (hasFDerivAt_discreteLVMap r K α γ c h eq1).differentiableAt
    (planarJacobianMatrix_discreteLVMap r K α γ c h eq1) (by simp),
    discreteLVJacobianMat_eq1_zero_zero]
  have hgt : 1 < 1 + h * r := by nlinarith
  exact fun hlt ↦ lt_irrefl (1 : ℝ) (hgt.trans ((le_abs_self _).trans_lt hlt.1))

/-- Saddle characterization of $E_1 = (0, 0)$ for `discreteRickerMap`: for $r, c, h > 0$, $E_1$ is
a saddle point if and only if $h < 2 / (1 - e^{-c})$ (Section 3 and Table 1). -/
theorem isPlanarSaddleFixedPt_discreteRickerMap_eq1_iff
    {r K α γ c h : ℝ} (hr : 0 < r) (hc : 0 < c) (hh : 0 < h) :
    Dynamics.IsPlanarSaddleFixedPt (discreteRickerMap r K α γ c h) eq1 ↔
      h < 2 / (1 - Real.exp (-c)) := by
  rw [upperTriangular_isPlanarSaddleFixedPt_iff
    (isFixedPt_discreteRickerMap_eq1 r K α γ c h)
    (hasFDerivAt_discreteRickerMap r K α γ c h eq1).differentiableAt
    (planarJacobianMatrix_discreteRickerMap r K α γ c h eq1) (by simp),
    discreteRickerJacobianMat_eq1_zero_zero, discreteRickerJacobianMat_eq1_one_one]
  have hexp_r : 1 < Real.exp r := Real.one_lt_exp_iff.mpr hr
  have ha_gt : 1 < |1 + h * (Real.exp r - 1)| :=
    lt_of_lt_of_le (by nlinarith) (le_abs_self _)
  have h1mc_pos : 0 < 1 - Real.exp (-c) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
  have hd_eq : 1 + h * (Real.exp (-c) - 1) = 1 - h * (1 - Real.exp (-c)) := by ring
  rw [hd_eq, abs_one_sub_mul_lt_one_iff hh h1mc_pos]
  exact ⟨fun hcase ↦ hcase.elim (fun h1 ↦ absurd h1.1 (not_lt_of_gt ha_gt)) (·.1),
    fun hh_lt ↦ Or.inr ⟨hh_lt, ha_gt⟩⟩

/-- Saddle characterization of $E_1 = (0, 0)$ for `discreteLVMap`: for $r, c, h > 0$, $E_1$ is a
saddle point if and only if $h < 2 / c$ (Section 3 and Table 1). -/
theorem isPlanarSaddleFixedPt_discreteLVMap_eq1_iff
    {r K α γ c h : ℝ} (hr : 0 < r) (hc : 0 < c) (hh : 0 < h) :
    Dynamics.IsPlanarSaddleFixedPt (discreteLVMap r K α γ c h) eq1 ↔ h < 2 / c := by
  rw [upperTriangular_isPlanarSaddleFixedPt_iff
    (isFixedPt_discreteLVMap_eq1 r K α γ c h)
    (hasFDerivAt_discreteLVMap r K α γ c h eq1).differentiableAt
    (planarJacobianMatrix_discreteLVMap r K α γ c h eq1) (by simp),
    discreteLVJacobianMat_eq1_zero_zero, discreteLVJacobianMat_eq1_one_one]
  have ha_gt : 1 < |1 + h * r| := lt_of_lt_of_le (by nlinarith) (le_abs_self _)
  rw [abs_one_sub_mul_lt_one_iff hh hc]
  exact ⟨fun hcase ↦ hcase.elim (fun h1 ↦ absurd h1.1 (not_lt_of_gt ha_gt)) (·.1),
    fun hh_lt ↦ Or.inr ⟨hh_lt, ha_gt⟩⟩

/-- Non-hyperbolicity characterization of $E_1 = (0, 0)$ for `discreteRickerMap`: for $r, c, h > 0$,
$E_1$ is non-hyperbolic if and only if $h = 2 / (1 - e^{-c})$ (Table 1). -/
theorem not_isPlanarHyperbolicFixedPt_discreteRickerMap_eq1_iff
    {r K α γ c h : ℝ} (hr : 0 < r) (hc : 0 < c) (hh : 0 < h) :
    ¬ Dynamics.IsPlanarHyperbolicFixedPt (discreteRickerMap r K α γ c h) eq1 ↔
      h = 2 / (1 - Real.exp (-c)) := by
  rw [upperTriangular_isPlanarHyperbolicFixedPt_iff
    (isFixedPt_discreteRickerMap_eq1 r K α γ c h)
    (hasFDerivAt_discreteRickerMap r K α γ c h eq1).differentiableAt
    (planarJacobianMatrix_discreteRickerMap r K α γ c h eq1) (by simp),
    discreteRickerJacobianMat_eq1_zero_zero, discreteRickerJacobianMat_eq1_one_one,
    not_and_or, Classical.not_not, Classical.not_not]
  have hexp_r : 1 < Real.exp r := Real.one_lt_exp_iff.mpr hr
  have ha_ne : |1 + h * (Real.exp r - 1)| ≠ 1 :=
    ne_of_gt (lt_of_lt_of_le (by nlinarith) (le_abs_self _))
  have h1mc_pos : 0 < 1 - Real.exp (-c) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
  have hd_eq : 1 + h * (Real.exp (-c) - 1) = 1 - h * (1 - Real.exp (-c)) := by ring
  rw [hd_eq, abs_one_sub_mul_eq_one_iff hh h1mc_pos]
  exact ⟨fun h1 ↦ h1.resolve_left ha_ne, Or.inr⟩

/-- Non-hyperbolicity characterization of $E_1 = (0, 0)$ for `discreteLVMap`: for $r, c, h > 0$,
$E_1$ is non-hyperbolic if and only if $h = 2 / c$ (Table 1). -/
theorem not_isPlanarHyperbolicFixedPt_discreteLVMap_eq1_iff
    {r K α γ c h : ℝ} (hr : 0 < r) (hc : 0 < c) (hh : 0 < h) :
    ¬ Dynamics.IsPlanarHyperbolicFixedPt (discreteLVMap r K α γ c h) eq1 ↔ h = 2 / c := by
  rw [upperTriangular_isPlanarHyperbolicFixedPt_iff
    (isFixedPt_discreteLVMap_eq1 r K α γ c h)
    (hasFDerivAt_discreteLVMap r K α γ c h eq1).differentiableAt
    (planarJacobianMatrix_discreteLVMap r K α γ c h eq1) (by simp),
    discreteLVJacobianMat_eq1_zero_zero, discreteLVJacobianMat_eq1_one_one,
    not_and_or, Classical.not_not, Classical.not_not]
  have ha_ne : |1 + h * r| ≠ 1 := ne_of_gt (lt_of_lt_of_le (by nlinarith) (le_abs_self _))
  rw [abs_one_sub_mul_eq_one_iff hh hc]
  exact ⟨fun h1 ↦ h1.resolve_left ha_ne, Or.inr⟩

/-- Repelling characterization of $E_1 = (0, 0)$ for `discreteRickerMap`: for $r, c, h > 0$, $E_1$
is a repelling fixed point if and only if $2 / (1 - e^{-c}) < h$. -/
theorem isPlanarRepellingFixedPt_discreteRickerMap_eq1_iff
    {r K α γ c h : ℝ} (hr : 0 < r) (hc : 0 < c) (hh : 0 < h) :
    Dynamics.IsPlanarRepellingFixedPt (discreteRickerMap r K α γ c h) eq1 ↔
      2 / (1 - Real.exp (-c)) < h := by
  rw [upperTriangular_isPlanarRepellingFixedPt_iff (isFixedPt_discreteRickerMap_eq1 r K α γ c h)
      (hasFDerivAt_discreteRickerMap r K α γ c h eq1).differentiableAt
      (planarJacobianMatrix_discreteRickerMap r K α γ c h eq1) (by simp),
    discreteRickerJacobianMat_eq1_zero_zero, discreteRickerJacobianMat_eq1_one_one]
  have hexp_r : 1 < Real.exp r := Real.one_lt_exp_iff.mpr hr
  have ha_gt : 1 < |1 + h * (Real.exp r - 1)| :=
    lt_of_lt_of_le (by nlinarith) (le_abs_self _)
  have h1mc_pos : 0 < 1 - Real.exp (-c) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
  have hd_eq : 1 + h * (Real.exp (-c) - 1) = 1 - h * (1 - Real.exp (-c)) := by ring
  rw [hd_eq, one_lt_abs_one_sub_mul_iff hh h1mc_pos]
  exact ⟨(·.2), fun hgt ↦ ⟨ha_gt, hgt⟩⟩

/-- Repelling characterization of $E_1 = (0, 0)$ for `discreteLVMap`: for $r, c, h > 0$, $E_1$ is
a repelling fixed point if and only if $2 / c < h$. -/
theorem isPlanarRepellingFixedPt_discreteLVMap_eq1_iff
    {r K α γ c h : ℝ} (hr : 0 < r) (hc : 0 < c) (hh : 0 < h) :
    Dynamics.IsPlanarRepellingFixedPt (discreteLVMap r K α γ c h) eq1 ↔ 2 / c < h := by
  rw [upperTriangular_isPlanarRepellingFixedPt_iff (isFixedPt_discreteLVMap_eq1 r K α γ c h)
      (hasFDerivAt_discreteLVMap r K α γ c h eq1).differentiableAt
      (planarJacobianMatrix_discreteLVMap r K α γ c h eq1) (by simp),
    discreteLVJacobianMat_eq1_zero_zero, discreteLVJacobianMat_eq1_one_one]
  have ha_gt : 1 < |1 + h * r| := lt_of_lt_of_le (by nlinarith) (le_abs_self _)
  rw [one_lt_abs_one_sub_mul_iff hh hc]
  exact ⟨(·.2), fun hgt ↦ ⟨ha_gt, hgt⟩⟩

end ExtinctionEquilibriumE1

section BoundaryEquilibriumE2

private lemma preyRate_eq2 {r K α : ℝ} (hK : K ≠ 0) : preyRate r K α (eq2 K) = 0 := by
  simp [div_self hK]

private lemma isFixedPt_discreteRickerMap_eq2 {r K α γ c h : ℝ} (hK : K ≠ 0) :
    Function.IsFixedPt (discreteRickerMap r K α γ c h) (eq2 K) := by
  rw [Function.IsFixedPt]
  ext <;> simp [div_self hK]

private lemma isFixedPt_discreteLVMap_eq2 {r K α γ c h : ℝ} (hK : K ≠ 0) :
    Function.IsFixedPt (discreteLVMap r K α γ c h) (eq2 K) := by
  rw [Function.IsFixedPt]
  ext <;> simp [div_self hK]

private lemma discreteRickerJacobianMat_eq2_zero_zero {r K α γ c h : ℝ} (hK : K ≠ 0) :
    discreteRickerJacobianMat r K α γ c h (eq2 K) 0 0 = 1 - h * r := by
  simp only [discreteRickerJacobianMat_zero_zero, preyRate_eq2 hK, Real.exp_zero, eq2_fst,
    mul_one, sub_self, zero_sub]
  rw [div_mul_cancel₀ r hK]
  ring

private lemma discreteRickerJacobianMat_eq2_one_one (r K α γ c h : ℝ) :
    discreteRickerJacobianMat r K α γ c h (eq2 K) 1 1 =
      1 + h * (Real.exp (stabilityThreshold α γ K c) - 1) := by
  simp

private lemma discreteLVJacobianMat_eq2_zero_zero {r K α γ c h : ℝ} (hK : K ≠ 0) :
    discreteLVJacobianMat r K α γ c h (eq2 K) 0 0 = 1 - h * r := by
  simp only [discreteLVJacobianMat_zero_zero, preyRate_eq2 hK, eq2_fst, zero_sub]
  rw [div_mul_cancel₀ r hK]
  ring

private lemma discreteLVJacobianMat_eq2_one_one (r K α γ c h : ℝ) :
    discreteLVJacobianMat r K α γ c h (eq2 K) 1 1 =
      1 + h * stabilityThreshold α γ K c := by
  simp

/-- The Jacobian eigenvalues of `discreteRickerMap` at $E_2 = (K, 0)$ are
$1 - hr$ and $1 + h(e^\theta - 1)$ (Section 3, Equation ). -/
theorem isPlanarJacobianEigenvalue_discreteRickerMap_eq2_iff
    {r K α γ c h : ℝ} (hK : K ≠ 0) (μ : ℂ) :
    Dynamics.IsPlanarJacobianEigenvalue (discreteRickerMap r K α γ c h) (eq2 K) μ ↔
      μ = ((1 - h * r : ℝ) : ℂ) ∨
        μ = ((1 + h * (Real.exp (stabilityThreshold α γ K c) - 1) : ℝ) : ℂ) := by
  rw [upperTriangular_isPlanarJacobianEigenvalue_iff
    (planarJacobianMatrix_discreteRickerMap r K α γ c h (eq2 K)) (by simp),
    discreteRickerJacobianMat_eq2_zero_zero hK, discreteRickerJacobianMat_eq2_one_one]

/-- The Jacobian eigenvalues of `discreteLVMap` at $E_2 = (K, 0)$ are
$1 - hr$ and $1 + h\theta$ (Section 3, Equation ). -/
theorem isPlanarJacobianEigenvalue_discreteLVMap_eq2_iff
    {r K α γ c h : ℝ} (hK : K ≠ 0) (μ : ℂ) :
    Dynamics.IsPlanarJacobianEigenvalue (discreteLVMap r K α γ c h) (eq2 K) μ ↔
      μ = ((1 - h * r : ℝ) : ℂ) ∨ μ = ((1 + h * stabilityThreshold α γ K c : ℝ) : ℂ) := by
  rw [upperTriangular_isPlanarJacobianEigenvalue_iff
    (planarJacobianMatrix_discreteLVMap r K α γ c h (eq2 K)) (by simp),
    discreteLVJacobianMat_eq2_zero_zero hK, discreteLVJacobianMat_eq2_one_one]

/-- Asymptotic stability characterization of $E_2 = (K, 0)$ for `discreteRickerMap`:
for $r, K, h > 0$, $E_2$ is an attracting fixed point if and only if $\theta < 0$, $h < 2 / r$,
and $h < 2 / (1 - e^\theta)$ (Section 3 and Table 1). -/
theorem isPlanarAttractingFixedPt_discreteRickerMap_eq2_iff
    {r K α γ c h : ℝ} (hr : 0 < r) (hK : 0 < K) (hh : 0 < h) :
    Dynamics.IsPlanarAttractingFixedPt (discreteRickerMap r K α γ c h) (eq2 K) ↔
      stabilityThreshold α γ K c < 0 ∧ h < 2 / r ∧
        h < 2 / (1 - Real.exp (stabilityThreshold α γ K c)) := by
  rw [upperTriangular_isPlanarAttractingFixedPt_iff
    (isFixedPt_discreteRickerMap_eq2 hK.ne')
    (hasFDerivAt_discreteRickerMap r K α γ c h (eq2 K)).differentiableAt
    (planarJacobianMatrix_discreteRickerMap r K α γ c h (eq2 K)) (by simp),
    discreteRickerJacobianMat_eq2_zero_zero hK.ne', discreteRickerJacobianMat_eq2_one_one,
    abs_one_sub_mul_lt_one_iff hh hr]
  set θ := stabilityThreshold α γ K c
  constructor
  · rintro ⟨hhr, hd⟩
    have hexp_lt : Real.exp θ < 1 := by nlinarith [(abs_lt.mp hd).2]
    have hθ_neg : θ < 0 := Real.exp_lt_one_iff.mp hexp_lt
    have h1me_pos : 0 < 1 - Real.exp θ := sub_pos.mpr hexp_lt
    have hd_eq : 1 + h * (Real.exp θ - 1) = 1 - h * (1 - Real.exp θ) := by ring
    rw [hd_eq] at hd
    exact ⟨hθ_neg, hhr, (abs_one_sub_mul_lt_one_iff hh h1me_pos).mp hd⟩
  · rintro ⟨hθ_neg, hhr, hhθ⟩
    have h1me_pos : 0 < 1 - Real.exp θ := sub_pos.mpr (Real.exp_lt_one_iff.mpr hθ_neg)
    have hd_eq : 1 + h * (Real.exp θ - 1) = 1 - h * (1 - Real.exp θ) := by ring
    rw [hd_eq]
    exact ⟨hhr, (abs_one_sub_mul_lt_one_iff hh h1me_pos).mpr hhθ⟩

/-- Topological local asymptotic stability of $E_2 = (K, 0)$ for `discreteRickerMap` when
$\theta < 0$, $h < 2 / r$, and $h < 2 / (1 - e^\theta)$. -/
theorem isDiscreteLocallyAsymptoticallyStable_discreteRickerMap_eq2
    {r K α γ c h : ℝ} (hr : 0 < r) (hK : 0 < K) (hh : 0 < h)
    (hθ : stabilityThreshold α γ K c < 0) (hhr : h < 2 / r)
    (hhθ : h < 2 / (1 - Real.exp (stabilityThreshold α γ K c))) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (discreteRickerMap r K α γ c h) (eq2 K) :=
  isDiscreteLocallyAsymptoticallyStable_of_isPlanarAttractingFixedPt
    ((isPlanarAttractingFixedPt_discreteRickerMap_eq2_iff hr hK hh).mpr ⟨hθ, hhr, hhθ⟩)

/-- Asymptotic stability characterization of $E_2 = (K, 0)$ for `discreteLVMap`:
for $r, K, h > 0$, $E_2$ is an attracting fixed point if and only if $\theta < 0$, $h < 2 / r$,
and $h < -2 / \theta$ (Section 3 and Table 1). -/
theorem isPlanarAttractingFixedPt_discreteLVMap_eq2_iff
    {r K α γ c h : ℝ} (hr : 0 < r) (hK : 0 < K) (hh : 0 < h) :
    Dynamics.IsPlanarAttractingFixedPt (discreteLVMap r K α γ c h) (eq2 K) ↔
      stabilityThreshold α γ K c < 0 ∧ h < 2 / r ∧ h < -2 / stabilityThreshold α γ K c := by
  rw [upperTriangular_isPlanarAttractingFixedPt_iff
    (isFixedPt_discreteLVMap_eq2 hK.ne')
    (hasFDerivAt_discreteLVMap r K α γ c h (eq2 K)).differentiableAt
    (planarJacobianMatrix_discreteLVMap r K α γ c h (eq2 K)) (by simp),
    discreteLVJacobianMat_eq2_zero_zero hK.ne', discreteLVJacobianMat_eq2_one_one,
    abs_one_sub_mul_lt_one_iff hh hr]
  set θ := stabilityThreshold α γ K c
  have heq_div : -2 / θ = 2 / (-θ) := by ring
  constructor
  · rintro ⟨hhr, hd⟩
    have hθ_neg : θ < 0 := by nlinarith [(abs_lt.mp hd).2]
    have hmθ_pos : 0 < -θ := neg_pos.mpr hθ_neg
    have hd_eq : 1 + h * θ = 1 - h * (-θ) := by ring
    rw [hd_eq] at hd
    rw [heq_div]
    exact ⟨hθ_neg, hhr, (abs_one_sub_mul_lt_one_iff hh hmθ_pos).mp hd⟩
  · rintro ⟨hθ_neg, hhr, hhθ⟩
    have hmθ_pos : 0 < -θ := neg_pos.mpr hθ_neg
    rw [heq_div] at hhθ
    have hd_eq : 1 + h * θ = 1 - h * (-θ) := by ring
    rw [hd_eq]
    exact ⟨hhr, (abs_one_sub_mul_lt_one_iff hh hmθ_pos).mpr hhθ⟩

/-- Topological local asymptotic stability of $E_2 = (K, 0)$ for `discreteLVMap` when
$\theta < 0$, $h < 2 / r$, and $h < -2 / \theta$. -/
theorem isDiscreteLocallyAsymptoticallyStable_discreteLVMap_eq2
    {r K α γ c h : ℝ} (hr : 0 < r) (hK : 0 < K) (hh : 0 < h)
    (hθ : stabilityThreshold α γ K c < 0) (hhr : h < 2 / r)
    (hhθ : h < -2 / stabilityThreshold α γ K c) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (discreteLVMap r K α γ c h) (eq2 K) :=
  isDiscreteLocallyAsymptoticallyStable_of_isPlanarAttractingFixedPt
    ((isPlanarAttractingFixedPt_discreteLVMap_eq2_iff hr hK hh).mpr ⟨hθ, hhr, hhθ⟩)

/-- Non-hyperbolicity characterization of $E_2 = (K, 0)$ for `discreteRickerMap` (Section 3 and
Table 1). -/
theorem not_isPlanarHyperbolicFixedPt_discreteRickerMap_eq2_iff
    {r K α γ c h : ℝ} (hr : 0 < r) (hK : 0 < K) (hh : 0 < h) :
    ¬ Dynamics.IsPlanarHyperbolicFixedPt (discreteRickerMap r K α γ c h) (eq2 K) ↔
      stabilityThreshold α γ K c = 0 ∨ h = 2 / r ∨
        (stabilityThreshold α γ K c < 0 ∧
          h = 2 / (1 - Real.exp (stabilityThreshold α γ K c))) := by
  rw [upperTriangular_isPlanarHyperbolicFixedPt_iff
    (isFixedPt_discreteRickerMap_eq2 hK.ne')
    (hasFDerivAt_discreteRickerMap r K α γ c h (eq2 K)).differentiableAt
    (planarJacobianMatrix_discreteRickerMap r K α γ c h (eq2 K)) (by simp),
    discreteRickerJacobianMat_eq2_zero_zero hK.ne', discreteRickerJacobianMat_eq2_one_one,
    not_and_or, Classical.not_not, Classical.not_not, abs_one_sub_mul_eq_one_iff hh hr]
  set θ := stabilityThreshold α γ K c
  have hd_eq : |1 + h * (Real.exp θ - 1)| = 1 ↔
      θ = 0 ∨ (θ < 0 ∧ h = 2 / (1 - Real.exp θ)) := by
    constructor
    · intro h1
      rcases (abs_eq (by positivity : (0 : ℝ) ≤ 1)).mp h1 with hpos | hneg
      · left
        have hexp : Real.exp θ = 1 := by
          have : h * (Real.exp θ - 1) = 0 := by linarith
          linarith [(mul_eq_zero.mp this).resolve_left hh.ne']
        rwa [Real.exp_eq_one_iff] at hexp
      · right
        have hexp_lt : Real.exp θ < 1 := by nlinarith
        have hθ_neg : θ < 0 := Real.exp_lt_one_iff.mp hexp_lt
        have h1me_pos : 0 < 1 - Real.exp θ := sub_pos.mpr hexp_lt
        exact ⟨hθ_neg, (eq_div_iff h1me_pos.ne').mpr (by linarith)⟩
    · rintro (hθ0 | ⟨hθ_neg, heq⟩)
      · rw [hθ0]; simp
      · have h1me_pos : 0 < 1 - Real.exp θ := sub_pos.mpr (Real.exp_lt_one_iff.mpr hθ_neg)
        have hd' : 1 + h * (Real.exp θ - 1) = 1 - h * (1 - Real.exp θ) := by ring
        rw [hd', abs_one_sub_mul_eq_one_iff hh h1me_pos]
        exact heq
  rw [hd_eq]
  tauto

/-- Non-hyperbolicity characterization of $E_2 = (K, 0)$ for `discreteLVMap` (Section 3 and
Table 1). -/
theorem not_isPlanarHyperbolicFixedPt_discreteLVMap_eq2_iff
    {r K α γ c h : ℝ} (hr : 0 < r) (hK : 0 < K) (hh : 0 < h) :
    ¬ Dynamics.IsPlanarHyperbolicFixedPt (discreteLVMap r K α γ c h) (eq2 K) ↔
      stabilityThreshold α γ K c = 0 ∨ h = 2 / r ∨
        (stabilityThreshold α γ K c < 0 ∧ h = -2 / stabilityThreshold α γ K c) := by
  rw [upperTriangular_isPlanarHyperbolicFixedPt_iff
    (isFixedPt_discreteLVMap_eq2 hK.ne')
    (hasFDerivAt_discreteLVMap r K α γ c h (eq2 K)).differentiableAt
    (planarJacobianMatrix_discreteLVMap r K α γ c h (eq2 K)) (by simp),
    discreteLVJacobianMat_eq2_zero_zero hK.ne', discreteLVJacobianMat_eq2_one_one,
    not_and_or, Classical.not_not, Classical.not_not, abs_one_sub_mul_eq_one_iff hh hr]
  set θ := stabilityThreshold α γ K c
  have heq_div : -2 / θ = 2 / (-θ) := by ring
  have hd_eq : |1 + h * θ| = 1 ↔ θ = 0 ∨ (θ < 0 ∧ h = -2 / θ) := by
    constructor
    · intro h1
      rcases (abs_eq (by positivity : (0 : ℝ) ≤ 1)).mp h1 with hpos | hneg
      · left
        exact (mul_eq_zero.mp (by linarith : h * θ = 0)).resolve_left hh.ne'
      · right
        have hθ_neg : θ < 0 := by nlinarith
        have hmθ_pos : 0 < -θ := neg_pos.mpr hθ_neg
        rw [heq_div, eq_div_iff hmθ_pos.ne']
        exact ⟨hθ_neg, by linarith⟩
    · rintro (hθ0 | ⟨hθ_neg, heq⟩)
      · rw [hθ0]; simp
      · have hmθ_pos : 0 < -θ := neg_pos.mpr hθ_neg
        have hd' : 1 + h * θ = 1 - h * (-θ) := by ring
        rw [hd', abs_one_sub_mul_eq_one_iff hh hmθ_pos, ← heq_div]
        exact heq
  rw [hd_eq]
  tauto

/-- Repaired saddle characterization of $E_2 = (K, 0)$ for `discreteRickerMap` when $\theta < 0$
(comparing $1 - e^\theta$ against $r$, repairing the swapped condition in Section 3). -/
theorem isPlanarSaddleFixedPt_discreteRickerMap_eq2_of_neg
    {r K α γ c h : ℝ} (hr : 0 < r) (hK : 0 < K) (hh : 0 < h)
    (hθ : stabilityThreshold α γ K c < 0) :
    Dynamics.IsPlanarSaddleFixedPt (discreteRickerMap r K α γ c h) (eq2 K) ↔
      (1 - Real.exp (stabilityThreshold α γ K c) < r ∧ 2 / r < h ∧
          h < 2 / (1 - Real.exp (stabilityThreshold α γ K c))) ∨
        (r < 1 - Real.exp (stabilityThreshold α γ K c) ∧
          2 / (1 - Real.exp (stabilityThreshold α γ K c)) < h ∧ h < 2 / r) := by
  rw [upperTriangular_isPlanarSaddleFixedPt_iff
    (isFixedPt_discreteRickerMap_eq2 hK.ne')
    (hasFDerivAt_discreteRickerMap r K α γ c h (eq2 K)).differentiableAt
    (planarJacobianMatrix_discreteRickerMap r K α γ c h (eq2 K)) (by simp),
    discreteRickerJacobianMat_eq2_zero_zero hK.ne', discreteRickerJacobianMat_eq2_one_one]
  set θ := stabilityThreshold α γ K c
  have h1me_pos : 0 < 1 - Real.exp θ := sub_pos.mpr (Real.exp_lt_one_iff.mpr hθ)
  have hd_eq : 1 + h * (Real.exp θ - 1) = 1 - h * (1 - Real.exp θ) := by ring
  rw [hd_eq, abs_one_sub_mul_lt_one_iff hh hr, one_lt_abs_one_sub_mul_iff hh h1me_pos,
    abs_one_sub_mul_lt_one_iff hh h1me_pos, one_lt_abs_one_sub_mul_iff hh hr]
  dsimp only [θ]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · right
      have hdiv : 2 / (1 - Real.exp (stabilityThreshold α γ K c)) < 2 / r := h2.trans h1
      rw [div_lt_div_iff₀ h1me_pos hr] at hdiv
      exact ⟨by linarith, h2, h1⟩
    · left
      have hdiv : 2 / r < 2 / (1 - Real.exp (stabilityThreshold α γ K c)) := h2.trans h1
      rw [div_lt_div_iff₀ hr h1me_pos] at hdiv
      exact ⟨by linarith, h2, h1⟩
  · rintro (⟨_, h2, h1⟩ | ⟨_, h2, h1⟩)
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩

/-- Repaired saddle characterization of $E_2 = (K, 0)$ for `discreteRickerMap` when $\theta > 0$:
$E_2$ is a saddle point if and only if $h < 2 / r$ (repairing Table 1). -/
theorem isPlanarSaddleFixedPt_discreteRickerMap_eq2_of_pos
    {r K α γ c h : ℝ} (hr : 0 < r) (hK : 0 < K) (hh : 0 < h)
    (hθ : 0 < stabilityThreshold α γ K c) :
    Dynamics.IsPlanarSaddleFixedPt (discreteRickerMap r K α γ c h) (eq2 K) ↔ h < 2 / r := by
  rw [upperTriangular_isPlanarSaddleFixedPt_iff
    (isFixedPt_discreteRickerMap_eq2 hK.ne')
    (hasFDerivAt_discreteRickerMap r K α γ c h (eq2 K)).differentiableAt
    (planarJacobianMatrix_discreteRickerMap r K α γ c h (eq2 K)) (by simp),
    discreteRickerJacobianMat_eq2_zero_zero hK.ne', discreteRickerJacobianMat_eq2_one_one,
    abs_one_sub_mul_lt_one_iff hh hr]
  set θ := stabilityThreshold α γ K c
  have hexp_gt : 1 < Real.exp θ := Real.one_lt_exp_iff.mpr hθ
  have hd_gt : 1 < |1 + h * (Real.exp θ - 1)| :=
    lt_of_lt_of_le (by nlinarith) (le_abs_self _)
  exact ⟨fun hcase ↦ hcase.elim (·.1) (fun h2 ↦ absurd h2.1 (not_lt_of_gt hd_gt)),
    fun hhr ↦ Or.inl ⟨hhr, hd_gt⟩⟩

/-- Repaired saddle characterization of $E_2 = (K, 0)$ for `discreteLVMap` when $\theta < 0$
(comparing $\theta$ against $-r$, repairing the swapped condition in Section 3). -/
theorem isPlanarSaddleFixedPt_discreteLVMap_eq2_of_neg
    {r K α γ c h : ℝ} (hr : 0 < r) (hK : 0 < K) (hh : 0 < h)
    (hθ : stabilityThreshold α γ K c < 0) :
    Dynamics.IsPlanarSaddleFixedPt (discreteLVMap r K α γ c h) (eq2 K) ↔
      (stabilityThreshold α γ K c < -r ∧ -2 / stabilityThreshold α γ K c < h ∧ h < 2 / r) ∨
        (-r < stabilityThreshold α γ K c ∧ 2 / r < h ∧ h < -2 / stabilityThreshold α γ K c) := by
  rw [upperTriangular_isPlanarSaddleFixedPt_iff
    (isFixedPt_discreteLVMap_eq2 hK.ne')
    (hasFDerivAt_discreteLVMap r K α γ c h (eq2 K)).differentiableAt
    (planarJacobianMatrix_discreteLVMap r K α γ c h (eq2 K)) (by simp),
    discreteLVJacobianMat_eq2_zero_zero hK.ne', discreteLVJacobianMat_eq2_one_one]
  set θ := stabilityThreshold α γ K c
  have hmθ_pos : 0 < -θ := neg_pos.mpr hθ
  have heq_div : -2 / θ = 2 / (-θ) := by ring
  have hd_eq : 1 + h * θ = 1 - h * (-θ) := by ring
  rw [hd_eq, abs_one_sub_mul_lt_one_iff hh hr, one_lt_abs_one_sub_mul_iff hh hmθ_pos,
    abs_one_sub_mul_lt_one_iff hh hmθ_pos, one_lt_abs_one_sub_mul_iff hh hr, heq_div]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left
      have hdiv : 2 / (-θ) < 2 / r := h2.trans h1
      rw [div_lt_div_iff₀ hmθ_pos hr] at hdiv
      have hθr : θ < -r := lt_neg.mpr (sub_pos.mp (by linarith : 0 < -θ - r))
      dsimp only [θ] at h1 h2 hθr
      exact ⟨hθr, h2, h1⟩
    · right
      have hdiv : 2 / r < 2 / (-θ) := h2.trans h1
      rw [div_lt_div_iff₀ hr hmθ_pos] at hdiv
      have hrθ : -r < θ := neg_lt.mpr (sub_pos.mp (by linarith : 0 < r - -θ))
      dsimp only [θ] at h1 h2 hrθ
      exact ⟨hrθ, h2, h1⟩
  · rintro (⟨_, h2, h1⟩ | ⟨_, h2, h1⟩)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩

/-- Saddle characterization of $E_2 = (K, 0)$ for `discreteLVMap` when $\theta > 0$:
$E_2$ is a saddle point if and only if $h < 2 / r$. -/
theorem isPlanarSaddleFixedPt_discreteLVMap_eq2_of_pos
    {r K α γ c h : ℝ} (hr : 0 < r) (hK : 0 < K) (hh : 0 < h)
    (hθ : 0 < stabilityThreshold α γ K c) :
    Dynamics.IsPlanarSaddleFixedPt (discreteLVMap r K α γ c h) (eq2 K) ↔ h < 2 / r := by
  rw [upperTriangular_isPlanarSaddleFixedPt_iff (isFixedPt_discreteLVMap_eq2 hK.ne')
      (hasFDerivAt_discreteLVMap r K α γ c h (eq2 K)).differentiableAt
      (planarJacobianMatrix_discreteLVMap r K α γ c h (eq2 K)) (by simp),
    discreteLVJacobianMat_eq2_zero_zero hK.ne', discreteLVJacobianMat_eq2_one_one,
    abs_one_sub_mul_lt_one_iff hh hr]
  set θ := stabilityThreshold α γ K c
  have hd_gt : 1 < |1 + h * θ| := lt_of_lt_of_le (by nlinarith) (le_abs_self _)
  exact ⟨fun hcase ↦ hcase.elim (·.1) (fun h2 ↦ absurd h2.1 (not_lt_of_gt hd_gt)),
    fun hhr ↦ Or.inl ⟨hhr, hd_gt⟩⟩

end BoundaryEquilibriumE2

section CoexistenceEquilibriumE3

private lemma rates_eq3 {r K α γ c : ℝ} (hK : K ≠ 0) (hα : α ≠ 0) (hγ : γ ≠ 0) :
    preyRate r K α (eq3 r K α γ c) = 0 ∧ predatorRate α γ c (eq3 r K α γ c) = 0 :=
  (preyRate_eq_zero_and_predatorRate_eq_zero_iff hK hα hγ (eq3 r K α γ c)).mpr rfl

private lemma isFixedPt_discreteRickerMap_eq3 {r K α γ c h : ℝ}
    (hr : r ≠ 0) (hK : K ≠ 0) (hα : α ≠ 0) (hγ : γ ≠ 0) (hc : c ≠ 0) (hh : h ≠ 0) :
    Function.IsFixedPt (discreteRickerMap r K α γ c h) (eq3 r K α γ c) :=
  (isFixedPt_discreteRickerMap_iff hr hK hα hγ hc hh (eq3 r K α γ c)).mpr (Or.inr (Or.inr rfl))

private lemma isFixedPt_discreteLVMap_eq3 {r K α γ c h : ℝ}
    (hr : r ≠ 0) (hK : K ≠ 0) (hα : α ≠ 0) (hγ : γ ≠ 0) (hc : c ≠ 0) (hh : h ≠ 0) :
    Function.IsFixedPt (discreteLVMap r K α γ c h) (eq3 r K α γ c) :=
  (isFixedPt_discreteLVMap_iff hr hK hα hγ hc hh (eq3 r K α γ c)).mpr (Or.inr (Or.inr rfl))

/-- At the coexistence equilibrium $E_3$, the Jacobian matrices of `discreteRickerMap` and
`discreteLVMap` coincide identically (Section 3, p. 6). -/
theorem discreteRickerJacobianMat_eq_discreteLVJacobianMat_at_eq3
    {r K α γ c : ℝ} (hK : K ≠ 0) (hα : α ≠ 0) (hγ : γ ≠ 0) (h : ℝ) :
    discreteRickerJacobianMat r K α γ c h (eq3 r K α γ c) =
      discreteLVJacobianMat r K α γ c h (eq3 r K α γ c) := by
  obtain ⟨hX, hY⟩ := rates_eq3 (r := r) (c := c) hK hα hγ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-eq3_fst, -eq3_snd, -preyRate_apply, -predatorRate_apply, hX, hY] <;>
    ring

private lemma discreteLVJacobianMat_eq3_trace {r K α γ c : ℝ}
    (hK : K ≠ 0) (hα : α ≠ 0) (hγ : γ ≠ 0) (h : ℝ) :
    (discreteLVJacobianMat r K α γ c h (eq3 r K α γ c)).trace =
      2 - h * coexistenceTrace r c α γ K := by
  obtain ⟨hX, hY⟩ := rates_eq3 (r := r) (c := c) hK hα hγ
  rw [Matrix.trace_fin_two]
  simp only [discreteLVJacobianMat_zero_zero, discreteLVJacobianMat_one_one, hX, hY, eq3_fst,
    coexistenceTrace_apply, zero_sub, mul_zero, add_zero]
  have hdiv : (r / K) * (c / (α * γ)) = r * c / (α * γ * K) := by
    rw [div_mul_div_comm]
    ring_nf
  rw [hdiv]
  ring

private lemma discreteLVJacobianMat_eq3_det {r K α γ c : ℝ}
    (hK : K ≠ 0) (hα : α ≠ 0) (hγ : γ ≠ 0) (h : ℝ) :
    (discreteLVJacobianMat r K α γ c h (eq3 r K α γ c)).det =
      1 + h * coexistenceTrace r c α γ K * (h * stabilityThreshold α γ K c - 1) := by
  obtain ⟨hX, hY⟩ := rates_eq3 (r := r) (c := c) hK hα hγ
  rw [Matrix.det_fin_two]
  simp only [discreteLVJacobianMat_zero_zero, discreteLVJacobianMat_zero_one,
    discreteLVJacobianMat_one_zero, discreteLVJacobianMat_one_one, hX, hY, eq3_fst, eq3_snd,
    coexistenceTrace_apply, stabilityThreshold_apply, zero_sub, mul_zero, add_zero]
  field_simp
  ring

private lemma eq3_planarCharPolyB {r K α γ c : ℝ}
    (hK : K ≠ 0) (hα : α ≠ 0) (hγ : γ ≠ 0) (h : ℝ) :
    Dynamics.planarCharPolyB (discreteLVMap r K α γ c h) (eq3 r K α γ c) =
      h * coexistenceTrace r c α γ K - 2 := by
  rw [Dynamics.planarCharPolyB_apply, planarJacobianMatrix_discreteLVMap,
    discreteLVJacobianMat_eq3_trace hK hα hγ h]
  ring

private lemma eq3_planarCharPolyC {r K α γ c : ℝ}
    (hK : K ≠ 0) (hα : α ≠ 0) (hγ : γ ≠ 0) (h : ℝ) :
    Dynamics.planarCharPolyC (discreteLVMap r K α γ c h) (eq3 r K α γ c) =
      1 + h * coexistenceTrace r c α γ K * (h * stabilityThreshold α γ K c - 1) := by
  rw [Dynamics.planarCharPolyC_apply, planarJacobianMatrix_discreteLVMap,
    discreteLVJacobianMat_eq3_det hK hα hγ h]

private lemma eq3_eval_one {r K α γ c : ℝ}
    (hK : K ≠ 0) (hα : α ≠ 0) (hγ : γ ≠ 0) (h : ℝ) :
    Dynamics.monicQuadraticEval
        (Dynamics.planarCharPolyB (discreteLVMap r K α γ c h) (eq3 r K α γ c))
        (Dynamics.planarCharPolyC (discreteLVMap r K α γ c h) (eq3 r K α γ c)) 1 =
      h ^ 2 * stabilityThreshold α γ K c * coexistenceTrace r c α γ K := by
  rw [Dynamics.monicQuadraticEval_one, eq3_planarCharPolyB hK hα hγ h,
    eq3_planarCharPolyC hK hα hγ h]
  ring

private lemma eq3_eval_neg_one {r K α γ c : ℝ}
    (hK : K ≠ 0) (hα : α ≠ 0) (hγ : γ ≠ 0) (h : ℝ) :
    Dynamics.monicQuadraticEval
        (Dynamics.planarCharPolyB (discreteLVMap r K α γ c h) (eq3 r K α γ c))
        (Dynamics.planarCharPolyC (discreteLVMap r K α γ c h) (eq3 r K α γ c)) (-1) =
      4 - 2 * h * coexistenceTrace r c α γ K +
        h ^ 2 * stabilityThreshold α γ K c * coexistenceTrace r c α γ K := by
  rw [Dynamics.monicQuadraticEval_neg_one, eq3_planarCharPolyB hK hα hγ h,
    eq3_planarCharPolyC hK hα hγ h]
  ring

private lemma eq3_eval_one_neg_of_neg {r K α γ c h : ℝ}
    (hK : 0 < K) (hα : 0 < α) (hγ : 0 < γ) (hc : 0 < c) (hr : 0 < r) (hh : 0 < h)
    (hθ : stabilityThreshold α γ K c < 0) :
    Dynamics.monicQuadraticEval
      (Dynamics.planarCharPolyB (discreteLVMap r K α γ c h) (eq3 r K α γ c))
      (Dynamics.planarCharPolyC (discreteLVMap r K α γ c h) (eq3 r K α γ c)) 1 < 0 := by
  rw [eq3_eval_one hK.ne' hα.ne' hγ.ne' h]
  have hT_pos : 0 < coexistenceTrace r c α γ K := by
    simp only [coexistenceTrace_apply]
    positivity
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_pos hh) hθ) hT_pos

private lemma eq3_ricker_eq_lv_predicates {r K α γ c h : ℝ}
    (hr : r ≠ 0) (hK : K ≠ 0) (hα : α ≠ 0) (hγ : γ ≠ 0) (hc : c ≠ 0) (hh : h ≠ 0) :
    (Dynamics.IsPlanarAttractingFixedPt (discreteRickerMap r K α γ c h) (eq3 r K α γ c) ↔
      Dynamics.IsPlanarAttractingFixedPt (discreteLVMap r K α γ c h) (eq3 r K α γ c)) ∧
    (Dynamics.IsPlanarHyperbolicFixedPt (discreteRickerMap r K α γ c h) (eq3 r K α γ c) ↔
      Dynamics.IsPlanarHyperbolicFixedPt (discreteLVMap r K α γ c h) (eq3 r K α γ c)) ∧
    (Dynamics.IsPlanarSaddleFixedPt (discreteRickerMap r K α γ c h) (eq3 r K α γ c) ↔
      Dynamics.IsPlanarSaddleFixedPt (discreteLVMap r K α γ c h) (eq3 r K α γ c)) ∧
    (Dynamics.IsPlanarRepellingFixedPt (discreteRickerMap r K α γ c h) (eq3 r K α γ c) ↔
      Dynamics.IsPlanarRepellingFixedPt (discreteLVMap r K α γ c h) (eq3 r K α γ c)) := by
  have hjac : Dynamics.planarJacobianMatrix (discreteRickerMap r K α γ c h) (eq3 r K α γ c) =
      Dynamics.planarJacobianMatrix (discreteLVMap r K α γ c h) (eq3 r K α γ c) := by
    rw [planarJacobianMatrix_discreteRickerMap, planarJacobianMatrix_discreteLVMap,
      discreteRickerJacobianMat_eq_discreteLVJacobianMat_at_eq3 hK hα hγ h]
  have heig : ∀ μ, Dynamics.IsPlanarJacobianEigenvalue (discreteRickerMap r K α γ c h)
      (eq3 r K α γ c) μ ↔
      Dynamics.IsPlanarJacobianEigenvalue (discreteLVMap r K α γ c h) (eq3 r K α γ c) μ :=
    fun μ ↦ by simp only [Dynamics.isPlanarJacobianEigenvalue_def, hjac]
  have hfixR := isFixedPt_discreteRickerMap_eq3 (h := h) hr hK hα hγ hc hh
  have hfixL := isFixedPt_discreteLVMap_eq3 (h := h) hr hK hα hγ hc hh
  have hdiffR := (hasFDerivAt_discreteRickerMap r K α γ c h (eq3 r K α γ c)).differentiableAt
  have hdiffL := (hasFDerivAt_discreteLVMap r K α γ c h (eq3 r K α γ c)).differentiableAt
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Dynamics.isPlanarAttractingFixedPt_iff, hfixR, hfixL, hdiffR, hdiffL, true_and, heig]
  · simp only [Dynamics.isPlanarHyperbolicFixedPt_iff, hfixR, hfixL, hdiffR, hdiffL, true_and, heig]
  · simp only [Dynamics.isPlanarSaddleFixedPt_iff, Dynamics.isPlanarHyperbolicFixedPt_iff,
      Dynamics.isPlanarAttractingFixedPt_iff, Dynamics.isPlanarRepellingFixedPt_iff,
      hfixR, hfixL, hdiffR, hdiffL, true_and, heig]
  · simp only [Dynamics.isPlanarRepellingFixedPt_iff, hfixR, hfixL, hdiffR, hdiffL, true_and, heig]

/-- In the oscillatory coexistence regime $0 < \theta$ and $T < 4\theta$, the auxiliary quantity
$1 + hT(h\theta - 1)$ is strictly positive for all step sizes $h$ (Section 3, item (iii) and
Equation ). -/
theorem one_add_step_mul_trace_pos_of_sub_four_mul_lt
    {θ T : ℝ} (hθ : 0 < θ) (hT : 0 < T) (hosc : T < 4 * θ) (h : ℝ) :
    0 < 1 + h * T * (h * θ - 1) := by
  have hid : 4 * θ * (1 + h * T * (h * θ - 1)) = T * (2 * h * θ - 1) ^ 2 + (4 * θ - T) := by ring
  have hrhs : 0 < T * (2 * h * θ - 1) ^ 2 + (4 * θ - T) := by
    have hsq : 0 ≤ T * (2 * h * θ - 1) ^ 2 := mul_nonneg hT.le (sq_nonneg _)
    linarith
  nlinarith

private lemma eq3_eval_neg_one_factor {θ T : ℝ} (hdisc : T * (T - 4 * θ) ≥ 0) (h : ℝ) :
    let s := Real.sqrt (T * (T - 4 * θ))
    4 - 2 * h * T + h ^ 2 * θ * T = 4 * (1 - h * (T + s) / 4) * (1 - h * (T - s) / 4) := by
  intro s
  have hs2 : s ^ 2 = T * (T - 4 * θ) := Real.sq_sqrt hdisc
  have hprod : (T + s) * (T - s) = 4 * θ * T := by nlinarith [hs2]
  calc 4 - 2 * h * T + h ^ 2 * θ * T
      = 4 - 2 * h * T + h ^ 2 * (4 * θ * T) / 4 := by ring
    _ = 4 - 2 * h * T + h ^ 2 * ((T + s) * (T - s)) / 4 := by rw [hprod]
    _ = 4 * (1 - h * (T + s) / 4) * (1 - h * (T - s) / 4) := by ring

private lemma eq3_real_root_bounds {θ T : ℝ} (hθ : 0 < θ) (hT : 0 < T) (hgt : 4 * θ < T) :
    let s := Real.sqrt (T * (T - 4 * θ))
    0 < s ∧ (T + s) * (T - s) = 4 * θ * T ∧ 0 < T - s := by
  intro s
  have hdisc : 0 < T * (T - 4 * θ) := mul_pos hT (sub_pos.mpr hgt)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc
  have hs2 : s ^ 2 = T * (T - 4 * θ) := Real.sq_sqrt hdisc.le
  have hprod : (T + s) * (T - s) = 4 * θ * T := by nlinarith [hs2]
  exact ⟨hs_pos, hprod, by nlinarith⟩

/-- Complete step-size characterization of asymptotic stability at $E_3$ for `discreteLVMap`:
for positive model parameters and $h > 0$, $E_3$ is attracting if and only if $\theta > 0$ and
$h$ satisfies the sharp step-size bound in each discriminant regime (Section 3 items (i)–(iii),
Equation , and Table 1). -/
theorem isPlanarAttractingFixedPt_discreteLVMap_eq3_iff
    {r K α γ c h : ℝ} (hr : 0 < r) (hK : 0 < K) (hα : 0 < α) (hγ : 0 < γ)
    (hc : 0 < c) (hh : 0 < h) :
    Dynamics.IsPlanarAttractingFixedPt (discreteLVMap r K α γ c h) (eq3 r K α γ c) ↔
      0 < stabilityThreshold α γ K c ∧
        ((coexistenceTrace r c α γ K = 4 * stabilityThreshold α γ K c ∧
            h < 4 / coexistenceTrace r c α γ K) ∨
          (4 * stabilityThreshold α γ K c < coexistenceTrace r c α γ K ∧
            h < 4 / (coexistenceTrace r c α γ K +
              Real.sqrt (coexistenceTrace r c α γ K *
                (coexistenceTrace r c α γ K - 4 * stabilityThreshold α γ K c)))) ∨
          (coexistenceTrace r c α γ K < 4 * stabilityThreshold α γ K c ∧
            h < 1 / stabilityThreshold α γ K c)) := by
  rw [Dynamics.isPlanarAttractingFixedPt_iff_jury
      (isFixedPt_discreteLVMap_eq3 (h := h) hr.ne' hK.ne' hα.ne' hγ.ne' hc.ne' hh.ne')
      (hasFDerivAt_discreteLVMap r K α γ c h (eq3 r K α γ c)).differentiableAt,
    eq3_eval_one hK.ne' hα.ne' hγ.ne' h, eq3_eval_neg_one hK.ne' hα.ne' hγ.ne' h,
    eq3_planarCharPolyC hK.ne' hα.ne' hγ.ne' h]
  set θ := stabilityThreshold α γ K c
  set T := coexistenceTrace r c α γ K
  have hT_pos : 0 < T := by simp only [T, coexistenceTrace_apply]; positivity
  have hF1_iff : 0 < h ^ 2 * θ * T ↔ 0 < θ := by
    have hh2T : 0 < h ^ 2 * T := by positivity
    exact ⟨fun hpos ↦ by by_contra hle; push Not at hle; nlinarith, fun hθ ↦ by positivity⟩
  have hC_iff : 1 + h * T * (h * θ - 1) < 1 ↔ h * θ < 1 := by
    have hhT : 0 < h * T := mul_pos hh hT_pos
    exact ⟨fun hlt ↦ by by_contra hge; push Not at hge; nlinarith, fun hlt ↦ by nlinarith⟩
  rw [hF1_iff, hC_iff]
  constructor
  · rintro ⟨hθ, hFm1, hhθ⟩
    refine ⟨hθ, ?_⟩
    have hh_inv : h < 1 / θ := (lt_div_iff₀ hθ).mpr hhθ
    rcases lt_trichotomy T (4 * θ) with hlt | heq | hgt
    · exact Or.inr (Or.inr ⟨hlt, hh_inv⟩)
    · refine Or.inl ⟨heq, ?_⟩
      have h4T : 4 / T = 1 / θ := by rw [heq, div_eq_div_iff (by positivity) hθ.ne']; ring
      rwa [h4T]
    · refine Or.inr (Or.inl ⟨hgt, ?_⟩)
      obtain ⟨hs_pos, hprod, hTms_pos⟩ := eq3_real_root_bounds hθ hT_pos hgt
      set s := Real.sqrt (T * (T - 4 * θ))
      have hfac := eq3_eval_neg_one_factor (mul_pos hT_pos (sub_pos.mpr hgt)).le h
      dsimp only at hfac; rw [hfac] at hFm1
      have h2_pos : 0 < 1 - h * (T - s) / 4 := by
        have hlt_inv : h * (T - s) < 4 := by
          have : h * (T - s) * (T + s) < 4 * (T + s) := by
            calc h * (T - s) * (T + s) = (h * θ) * (4 * T) := by linear_combination h * hprod
              _ < 1 * (4 * T) := by nlinarith
              _ < 4 * (T + s) := by linarith
          nlinarith
        linarith
      have h1_pos : 0 < 1 - h * (T + s) / 4 := by by_contra hle; push Not at hle; nlinarith
      rw [lt_div_iff₀ (by linarith)]; linarith
  · rintro ⟨hθ, ⟨heq, hh4⟩ | ⟨hgt, hhs⟩ | ⟨hlt, hh_inv⟩⟩
    · have h4T : 4 / T = 1 / θ := by rw [heq, div_eq_div_iff (by positivity) hθ.ne']; ring
      have hhθ : h * θ < 1 := (lt_div_iff₀ hθ).mp (h4T ▸ hh4)
      have hFm1 : 0 < 4 - 2 * h * T + h ^ 2 * θ * T := by
        have hid : 4 - 2 * h * T + h ^ 2 * θ * T = 4 * (1 - h * θ) ^ 2 := by rw [heq]; ring
        rw [hid]; have : 0 < 1 - h * θ := sub_pos.mpr hhθ; positivity
      exact ⟨hθ, hFm1, hhθ⟩
    · obtain ⟨hs_pos, hprod, hTms_pos⟩ := eq3_real_root_bounds hθ hT_pos hgt
      set s := Real.sqrt (T * (T - 4 * θ))
      have h1_lt : h * (T + s) < 4 := (lt_div_iff₀ (by linarith)).mp hhs
      have hhθ : h * θ < 1 := by
        have : 4 * (h * θ) < 4 := by nlinarith
        linarith
      have h2_lt : h * (T - s) < 4 := by nlinarith
      have hfac := eq3_eval_neg_one_factor (mul_pos hT_pos (sub_pos.mpr hgt)).le h
      dsimp only at hfac; refine ⟨hθ, ?_, hhθ⟩; rw [hfac]
      have : 0 < 1 - h * (T + s) / 4 := by linarith
      have : 0 < 1 - h * (T - s) / 4 := by linarith
      positivity
    · have hhθ : h * θ < 1 := (lt_div_iff₀ hθ).mp hh_inv
      have hFm1 : 0 < 4 - 2 * h * T + h ^ 2 * θ * T := by
        have hid : θ * (4 - 2 * h * T + h ^ 2 * θ * T) =
            T * (h * θ - 1) ^ 2 + (4 * θ - T) := by ring
        have hrhs : 0 < T * (h * θ - 1) ^ 2 + (4 * θ - T) := by
          have : 0 ≤ T * (h * θ - 1) ^ 2 := mul_nonneg hT_pos.le (sq_nonneg _); linarith
        nlinarith
      exact ⟨hθ, hFm1, hhθ⟩

/-- Complete step-size characterization of asymptotic stability at $E_3$ for `discreteRickerMap`
(Section 3 items (i)–(iii), Equation , and Table 1). -/
theorem isPlanarAttractingFixedPt_discreteRickerMap_eq3_iff
    {r K α γ c h : ℝ} (hr : 0 < r) (hK : 0 < K) (hα : 0 < α) (hγ : 0 < γ)
    (hc : 0 < c) (hh : 0 < h) :
    Dynamics.IsPlanarAttractingFixedPt (discreteRickerMap r K α γ c h) (eq3 r K α γ c) ↔
      0 < stabilityThreshold α γ K c ∧
        ((coexistenceTrace r c α γ K = 4 * stabilityThreshold α γ K c ∧
            h < 4 / coexistenceTrace r c α γ K) ∨
          (4 * stabilityThreshold α γ K c < coexistenceTrace r c α γ K ∧
            h < 4 / (coexistenceTrace r c α γ K +
              Real.sqrt (coexistenceTrace r c α γ K *
                (coexistenceTrace r c α γ K - 4 * stabilityThreshold α γ K c)))) ∨
          (coexistenceTrace r c α γ K < 4 * stabilityThreshold α γ K c ∧
            h < 1 / stabilityThreshold α γ K c)) := by
  rw [(eq3_ricker_eq_lv_predicates hr.ne' hK.ne' hα.ne' hγ.ne' hc.ne' hh.ne').1]
  exact isPlanarAttractingFixedPt_discreteLVMap_eq3_iff hr hK hα hγ hc hh

/-- Topological local asymptotic stability of $E_3$ for `discreteRickerMap` under the step-size
criteria of Section 3. -/
theorem isDiscreteLocallyAsymptoticallyStable_discreteRickerMap_eq3
    {r K α γ c h : ℝ} (hr : 0 < r) (hK : 0 < K) (hα : 0 < α) (hγ : 0 < γ)
    (hc : 0 < c) (hh : 0 < h)
    (hcond : 0 < stabilityThreshold α γ K c ∧
      ((coexistenceTrace r c α γ K = 4 * stabilityThreshold α γ K c ∧
          h < 4 / coexistenceTrace r c α γ K) ∨
        (4 * stabilityThreshold α γ K c < coexistenceTrace r c α γ K ∧
          h < 4 / (coexistenceTrace r c α γ K +
            Real.sqrt (coexistenceTrace r c α γ K *
              (coexistenceTrace r c α γ K - 4 * stabilityThreshold α γ K c)))) ∨
        (coexistenceTrace r c α γ K < 4 * stabilityThreshold α γ K c ∧
          h < 1 / stabilityThreshold α γ K c))) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (discreteRickerMap r K α γ c h)
      (eq3 r K α γ c) :=
  isDiscreteLocallyAsymptoticallyStable_of_isPlanarAttractingFixedPt
    ((isPlanarAttractingFixedPt_discreteRickerMap_eq3_iff hr hK hα hγ hc hh).mpr hcond)

/-- Topological local asymptotic stability of $E_3$ for `discreteLVMap` under the step-size
criteria of Section 3. -/
theorem isDiscreteLocallyAsymptoticallyStable_discreteLVMap_eq3
    {r K α γ c h : ℝ} (hr : 0 < r) (hK : 0 < K) (hα : 0 < α) (hγ : 0 < γ)
    (hc : 0 < c) (hh : 0 < h)
    (hcond : 0 < stabilityThreshold α γ K c ∧
      ((coexistenceTrace r c α γ K = 4 * stabilityThreshold α γ K c ∧
          h < 4 / coexistenceTrace r c α γ K) ∨
        (4 * stabilityThreshold α γ K c < coexistenceTrace r c α γ K ∧
          h < 4 / (coexistenceTrace r c α γ K +
            Real.sqrt (coexistenceTrace r c α γ K *
              (coexistenceTrace r c α γ K - 4 * stabilityThreshold α γ K c)))) ∨
        (coexistenceTrace r c α γ K < 4 * stabilityThreshold α γ K c ∧
          h < 1 / stabilityThreshold α γ K c))) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (discreteLVMap r K α γ c h)
      (eq3 r K α γ c) :=
  isDiscreteLocallyAsymptoticallyStable_of_isPlanarAttractingFixedPt
    ((isPlanarAttractingFixedPt_discreteLVMap_eq3_iff hr hK hα hγ hc hh).mpr hcond)

/-- On the oscillatory stability boundary $h = 1 / \theta$ (with $0 < \theta$ and
$T \le 4\theta$), every Jacobian eigenvalue of `discreteLVMap` at $E_3$ has unit modulus
$|\mu| = 1$ (Section 3, item (iii)). -/
theorem norm_eigenvalue_eq_one_at_inv_threshold_discreteLVMap
    {r K α γ c h : ℝ} (hr : 0 < r) (hK : 0 < K) (hα : 0 < α) (hγ : 0 < γ) (hc : 0 < c)
    (hθ : 0 < stabilityThreshold α γ K c)
    (hle : coexistenceTrace r c α γ K ≤ 4 * stabilityThreshold α γ K c)
    (hh : h = 1 / stabilityThreshold α γ K c) {μ : ℂ}
    (hμ : Dynamics.IsPlanarJacobianEigenvalue (discreteLVMap r K α γ c h) (eq3 r K α γ c) μ) :
    ‖μ‖ = 1 := by
  rw [Dynamics.isPlanarJacobianEigenvalue_iff_quad_eq_zero,
    eq3_planarCharPolyB hK.ne' hα.ne' hγ.ne' h, eq3_planarCharPolyC hK.ne' hα.ne' hγ.ne' h] at hμ
  set θ := stabilityThreshold α γ K c
  set T := coexistenceTrace r c α γ K
  have hT_pos : 0 < T := by simp only [T, coexistenceTrace_apply]; positivity
  have hhθ : h * θ = 1 := by rw [hh, one_div_mul_cancel hθ.ne']
  have hC1 : 1 + h * T * (h * θ - 1) = 1 := by rw [hhθ]; ring
  rw [hC1] at hμ
  set B := h * T - 2
  have hB_gt : -2 < B := by
    have : 0 < h * T := by rw [hh]; positivity
    dsimp only [B]; linarith
  have hB_le : B ≤ 2 := by
    have hmul : h * T ≤ 4 := by rw [hh, one_div_mul_eq_div, div_le_iff₀ hθ]; linarith
    dsimp only [B]; linarith
  rcases eq_or_lt_of_le hB_le with hB2 | hB_lt
  · rw [hB2] at hμ
    have hfac : μ ^ 2 + ((2 : ℝ) : ℂ) * μ + ((1 : ℝ) : ℂ) = (μ + 1) ^ 2 := by push_cast; ring
    rw [hfac, sq_eq_zero_iff, add_eq_zero_iff_eq_neg] at hμ; rw [hμ, norm_neg, norm_one]
  · obtain ⟨z₁, z₂, hroots⟩ := Dynamics.exists_isQuadraticRootPair B 1
    have hcirc := (Dynamics.jury_nonreal_unit_circle_iff hroots).mpr ⟨hB_gt, hB_lt, rfl⟩
    rcases hroots.quad_eq_zero_iff.mp hμ with rfl | rfl
    · exact hcirc.2.2.1
    · exact hcirc.2.2.2

/-- On the oscillatory stability boundary $h = 1 / \theta$ (with $0 < \theta$ and
$T \le 4\theta$), every Jacobian eigenvalue of `discreteRickerMap` at $E_3$ has unit modulus
$|\mu| = 1$ (Section 3, item (iii)). -/
theorem norm_eigenvalue_eq_one_at_inv_threshold_discreteRickerMap
    {r K α γ c h : ℝ} (hr : 0 < r) (hK : 0 < K) (hα : 0 < α) (hγ : 0 < γ) (hc : 0 < c)
    (hθ : 0 < stabilityThreshold α γ K c)
    (hle : coexistenceTrace r c α γ K ≤ 4 * stabilityThreshold α γ K c)
    (hh : h = 1 / stabilityThreshold α γ K c) {μ : ℂ}
    (hμ : Dynamics.IsPlanarJacobianEigenvalue (discreteRickerMap r K α γ c h) (eq3 r K α γ c) μ) :
    ‖μ‖ = 1 := by
  have hjac : Dynamics.planarJacobianMatrix (discreteRickerMap r K α γ c h) (eq3 r K α γ c) =
      Dynamics.planarJacobianMatrix (discreteLVMap r K α γ c h) (eq3 r K α γ c) := by
    rw [planarJacobianMatrix_discreteRickerMap, planarJacobianMatrix_discreteLVMap,
      discreteRickerJacobianMat_eq_discreteLVJacobianMat_at_eq3 hK.ne' hα.ne' hγ.ne' h]
  simp only [Dynamics.isPlanarJacobianEigenvalue_def, hjac] at hμ
  exact norm_eigenvalue_eq_one_at_inv_threshold_discreteLVMap hr hK hα hγ hc hθ hle hh hμ

/-- Saddle characterization at $E_3$ for `discreteLVMap` in the real-root regime
$0 < \theta$ and $4\theta < T$ (Table 1). -/
theorem isPlanarSaddleFixedPt_discreteLVMap_eq3_of_four_mul_lt
    {r K α γ c h : ℝ} (hr : 0 < r) (hK : 0 < K) (hα : 0 < α) (hγ : 0 < γ)
    (hc : 0 < c) (hh : 0 < h)
    (hθ : 0 < stabilityThreshold α γ K c)
    (hgt : 4 * stabilityThreshold α γ K c < coexistenceTrace r c α γ K) :
    Dynamics.IsPlanarSaddleFixedPt (discreteLVMap r K α γ c h) (eq3 r K α γ c) ↔
      4 / (coexistenceTrace r c α γ K +
        Real.sqrt (coexistenceTrace r c α γ K *
          (coexistenceTrace r c α γ K - 4 * stabilityThreshold α γ K c))) < h ∧
      h < 4 / (coexistenceTrace r c α γ K -
        Real.sqrt (coexistenceTrace r c α γ K *
          (coexistenceTrace r c α γ K - 4 * stabilityThreshold α γ K c))) := by
  set θ := stabilityThreshold α γ K c
  set T := coexistenceTrace r c α γ K
  have hT_pos : 0 < T := by simp only [T, coexistenceTrace_apply]; positivity
  have hF1 : 0 < Dynamics.monicQuadraticEval
      (Dynamics.planarCharPolyB (discreteLVMap r K α γ c h) (eq3 r K α γ c))
      (Dynamics.planarCharPolyC (discreteLVMap r K α γ c h) (eq3 r K α γ c)) 1 := by
    rw [eq3_eval_one hK.ne' hα.ne' hγ.ne' h]; positivity
  obtain ⟨z₁, z₂, hroots⟩ := Dynamics.exists_isQuadraticRootPair
    (Dynamics.planarCharPolyB (discreteLVMap r K α γ c h) (eq3 r K α γ c))
    (Dynamics.planarCharPolyC (discreteLVMap r K α γ c h) (eq3 r K α γ c))
  have hsaddle_iff : Dynamics.IsPlanarSaddleFixedPt (discreteLVMap r K α γ c h) (eq3 r K α γ c) ↔
      Dynamics.monicQuadraticEval
        (Dynamics.planarCharPolyB (discreteLVMap r K α γ c h) (eq3 r K α γ c))
        (Dynamics.planarCharPolyC (discreteLVMap r K α γ c h) (eq3 r K α γ c)) (-1) < 0 := by
    rw [Dynamics.isPlanarSaddleFixedPt_iff_exists_eigenvalues,
      ← Dynamics.jury_saddle_roots_of_pos_iff hroots hF1]
    simp only [isFixedPt_discreteLVMap_eq3 (h := h) hr.ne' hK.ne' hα.ne' hγ.ne' hc.ne' hh.ne',
      (hasFDerivAt_discreteLVMap r K α γ c h (eq3 r K α γ c)).differentiableAt, true_and,
      Dynamics.isPlanarJacobianEigenvalue_iff_of_isQuadraticRootPair hroots]
    constructor
    · rintro ⟨μ₁, μ₂, hμ₁, hμ₂, hlt, hgt'⟩
      rcases hμ₁ with rfl | rfl <;> rcases hμ₂ with rfl | rfl
      · exact absurd (hgt'.trans hlt) (lt_irrefl 1)
      · exact Or.inl ⟨hlt, hgt'⟩
      · exact Or.inr ⟨hlt, hgt'⟩
      · exact absurd (hgt'.trans hlt) (lt_irrefl 1)
    · rintro (⟨h1, h2⟩ | ⟨h2, h1⟩)
      · exact ⟨z₁, z₂, Or.inl rfl, Or.inr rfl, h1, h2⟩
      · exact ⟨z₂, z₁, Or.inr rfl, Or.inl rfl, h2, h1⟩
  rw [hsaddle_iff, eq3_eval_neg_one hK.ne' hα.ne' hγ.ne' h]
  obtain ⟨hs_pos, _, hTms_pos⟩ := eq3_real_root_bounds hθ hT_pos hgt
  set s := Real.sqrt (T * (T - 4 * θ))
  have hfac := eq3_eval_neg_one_factor (mul_pos hT_pos (sub_pos.mpr hgt)).le h
  dsimp only at hfac
  rw [hfac, div_lt_iff₀ (by linarith), lt_div_iff₀ hTms_pos]
  constructor
  · intro hneg
    have hlt_opp : h * (T - s) < h * (T + s) := by nlinarith
    by_cases h1 : 4 < h * (T + s)
    · refine ⟨h1, ?_⟩; by_contra hge; push Not at hge; nlinarith
    · push Not at h1; have : h * (T - s) < 4 := lt_of_lt_of_le hlt_opp h1; exfalso; nlinarith
  · rintro ⟨h1, h2⟩; nlinarith

/-- Saddle characterization at $E_3$ for `discreteRickerMap` in the real-root regime
$0 < \theta$ and $4\theta < T$ (Table 1). -/
theorem isPlanarSaddleFixedPt_discreteRickerMap_eq3_of_four_mul_lt
    {r K α γ c h : ℝ} (hr : 0 < r) (hK : 0 < K) (hα : 0 < α) (hγ : 0 < γ)
    (hc : 0 < c) (hh : 0 < h)
    (hθ : 0 < stabilityThreshold α γ K c)
    (hgt : 4 * stabilityThreshold α γ K c < coexistenceTrace r c α γ K) :
    Dynamics.IsPlanarSaddleFixedPt (discreteRickerMap r K α γ c h) (eq3 r K α γ c) ↔
      4 / (coexistenceTrace r c α γ K +
        Real.sqrt (coexistenceTrace r c α γ K *
          (coexistenceTrace r c α γ K - 4 * stabilityThreshold α γ K c))) < h ∧
      h < 4 / (coexistenceTrace r c α γ K -
        Real.sqrt (coexistenceTrace r c α γ K *
          (coexistenceTrace r c α γ K - 4 * stabilityThreshold α γ K c))) := by
  rw [(eq3_ricker_eq_lv_predicates hr.ne' hK.ne' hα.ne' hγ.ne' hc.ne' hh.ne').2.2.1]
  exact isPlanarSaddleFixedPt_discreteLVMap_eq3_of_four_mul_lt hr hK hα hγ hc hh hθ hgt

/-- Non-hyperbolicity characterization at $E_3$ for `discreteLVMap` in the real-root regime
$0 < \theta$ and $4\theta < T$ (Table 1). -/
theorem not_isPlanarHyperbolicFixedPt_discreteLVMap_eq3_of_four_mul_lt
    {r K α γ c h : ℝ} (hr : 0 < r) (hK : 0 < K) (hα : 0 < α) (hγ : 0 < γ)
    (hc : 0 < c) (hh : 0 < h)
    (hθ : 0 < stabilityThreshold α γ K c)
    (hgt : 4 * stabilityThreshold α γ K c < coexistenceTrace r c α γ K) :
    ¬ Dynamics.IsPlanarHyperbolicFixedPt (discreteLVMap r K α γ c h) (eq3 r K α γ c) ↔
      h = 4 / (coexistenceTrace r c α γ K +
        Real.sqrt (coexistenceTrace r c α γ K *
          (coexistenceTrace r c α γ K - 4 * stabilityThreshold α γ K c))) ∨
      h = 4 / (coexistenceTrace r c α γ K -
        Real.sqrt (coexistenceTrace r c α γ K *
          (coexistenceTrace r c α γ K - 4 * stabilityThreshold α γ K c))) := by
  set θ := stabilityThreshold α γ K c
  set T := coexistenceTrace r c α γ K
  have hT_pos : 0 < T := by simp only [T, coexistenceTrace_apply]; positivity
  obtain ⟨hs_pos, hprod, hTms_pos⟩ := eq3_real_root_bounds hθ hT_pos hgt
  set s := Real.sqrt (T * (T - 4 * θ))
  let r₁ : ℝ := 1 - h * (T - s) / 2
  let r₂ : ℝ := 1 - h * (T + s) / 2
  have hroots : Dynamics.IsQuadraticRootPair
      (Dynamics.planarCharPolyB (discreteLVMap r K α γ c h) (eq3 r K α γ c))
      (Dynamics.planarCharPolyC (discreteLVMap r K α γ c h) (eq3 r K α γ c))
      (r₁ : ℂ) (r₂ : ℂ) := by
    rw [Dynamics.isQuadraticRootPair_iff, eq3_planarCharPolyB hK.ne' hα.ne' hγ.ne' h,
      eq3_planarCharPolyC hK.ne' hα.ne' hγ.ne' h]
    refine ⟨?_, ?_⟩
    · exact_mod_cast (by dsimp only [r₁, r₂, T]; ring : r₁ + r₂ = -(h * T - 2))
    · exact_mod_cast (by
        have hmul : r₁ * r₂ = 1 - h * T + h ^ 2 * ((T + s) * (T - s)) / 4 := by
          dsimp only [r₁, r₂]; ring
        rw [hmul, hprod]; dsimp only [T, θ]; ring : r₁ * r₂ = 1 + h * T * (h * θ - 1))
  rw [Dynamics.isPlanarHyperbolicFixedPt_iff]
  simp only [isFixedPt_discreteLVMap_eq3 (h := h) hr.ne' hK.ne' hα.ne' hγ.ne' hc.ne' hh.ne',
    (hasFDerivAt_discreteLVMap r K α γ c h (eq3 r K α γ c)).differentiableAt, true_and,
    Dynamics.isPlanarJacobianEigenvalue_iff_of_isQuadraticRootPair hroots,
    forall_eq_or_imp, forall_eq, Complex.norm_real, Real.norm_eq_abs, not_and_or,
    Classical.not_not]
  have hr1_lt : r₁ < 1 := by dsimp only [r₁]; nlinarith
  have hr2_lt : r₂ < 1 := by dsimp only [r₂]; nlinarith
  have h1_pos : 0 < h * (T - s) := mul_pos hh hTms_pos
  have h2_pos : 0 < h * (T + s) := by positivity
  have hr1_eq : |r₁| = 1 ↔ h = 4 / (T - s) := by
    rw [eq_div_iff hTms_pos.ne']
    exact ⟨fun h1 ↦ by
        rcases (abs_eq (by positivity : (0 : ℝ) ≤ 1)).mp h1 with hpos | hneg
        · dsimp only [r₁] at hpos; linarith
        · dsimp only [r₁] at hneg; linarith,
      fun heq ↦ by have : r₁ = -1 := (by dsimp only [r₁]; linarith); rw [this, abs_neg, abs_one]⟩
  have hr2_eq : |r₂| = 1 ↔ h = 4 / (T + s) := by
    rw [eq_div_iff (by linarith)]
    exact ⟨fun h1 ↦ by
        rcases (abs_eq (by positivity : (0 : ℝ) ≤ 1)).mp h1 with hpos | hneg
        · dsimp only [r₂] at hpos; linarith
        · dsimp only [r₂] at hneg; linarith,
      fun heq ↦ by have : r₂ = -1 := (by dsimp only [r₂]; linarith); rw [this, abs_neg, abs_one]⟩
  rw [hr1_eq, hr2_eq, or_comm]

/-- Non-hyperbolicity characterization at $E_3$ for `discreteRickerMap` in the real-root regime
$0 < \theta$ and $4\theta < T$ (Table 1). -/
theorem not_isPlanarHyperbolicFixedPt_discreteRickerMap_eq3_of_four_mul_lt
    {r K α γ c h : ℝ} (hr : 0 < r) (hK : 0 < K) (hα : 0 < α) (hγ : 0 < γ)
    (hc : 0 < c) (hh : 0 < h)
    (hθ : 0 < stabilityThreshold α γ K c)
    (hgt : 4 * stabilityThreshold α γ K c < coexistenceTrace r c α γ K) :
    ¬ Dynamics.IsPlanarHyperbolicFixedPt (discreteRickerMap r K α γ c h) (eq3 r K α γ c) ↔
      h = 4 / (coexistenceTrace r c α γ K +
        Real.sqrt (coexistenceTrace r c α γ K *
          (coexistenceTrace r c α γ K - 4 * stabilityThreshold α γ K c))) ∨
      h = 4 / (coexistenceTrace r c α γ K -
        Real.sqrt (coexistenceTrace r c α γ K *
          (coexistenceTrace r c α γ K - 4 * stabilityThreshold α γ K c))) := by
  rw [(eq3_ricker_eq_lv_predicates hr.ne' hK.ne' hα.ne' hγ.ne' hc.ne' hh.ne').2.1]
  exact not_isPlanarHyperbolicFixedPt_discreteLVMap_eq3_of_four_mul_lt hr hK hα hγ hc hh hθ hgt

private lemma eq3_eval_neg_one_sign_of_neg
    {θ T h : ℝ} (hθ : θ < 0) (hT : 0 < T) (hh : 0 < h) :
    let hcrit := 4 / (T + Real.sqrt (T * (T - 4 * θ)))
    (Dynamics.monicQuadraticEval (h * T - 2) (1 + h * T * (h * θ - 1)) (-1) = 0 ↔ h = hcrit) ∧
    (0 < Dynamics.monicQuadraticEval (h * T - 2) (1 + h * T * (h * θ - 1)) (-1) ↔ h < hcrit) ∧
    (Dynamics.monicQuadraticEval (h * T - 2) (1 + h * T * (h * θ - 1)) (-1) < 0 ↔ hcrit < h) := by
  intro hcrit
  have hdisc : 0 < T * (T - 4 * θ) := by nlinarith
  set s := Real.sqrt (T * (T - 4 * θ))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc
  have hs2 : s ^ 2 = T * (T - 4 * θ) := Real.sq_sqrt hdisc.le
  have hs_gt_T : T < s := by nlinarith [hs2]
  have heval : Dynamics.monicQuadraticEval (h * T - 2) (1 + h * T * (h * θ - 1)) (-1) =
      4 * (1 - h * (T + s) / 4) * (1 - h * (T - s) / 4) := by
    rw [Dynamics.monicQuadraticEval_neg_one]
    have hfac := eq3_eval_neg_one_factor hdisc.le h
    dsimp only at hfac; linarith
  have h2_pos : 0 < 1 - h * (T - s) / 4 := by nlinarith
  have hTs_pos : 0 < T + s := by linarith
  rw [heval]
  refine ⟨?_, ?_, ?_⟩
  · rw [eq_div_iff hTs_pos.ne']
    exact ⟨fun h0 ↦ (by rcases mul_eq_zero.mp h0 with h1 | h2 <;> linarith),
      fun heq ↦ (by rw [show 1 - h * (T + s) / 4 = 0 by linarith]; ring)⟩
  · rw [lt_div_iff₀ hTs_pos]
    exact ⟨fun hpos ↦ (by by_contra hge; push Not at hge; nlinarith),
      fun hlt ↦ mul_pos (mul_pos (by norm_num) (by linarith)) h2_pos⟩
  · rw [div_lt_iff₀ hTs_pos]
    exact ⟨fun hneg ↦ (by by_contra hle; push Not at hle; nlinarith),
      fun hgt ↦ mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (by linarith)) h2_pos⟩

private lemma eq3_lv_neg_threshold_classifications
    {r K α γ c h : ℝ} (hr : 0 < r) (hK : 0 < K) (hα : 0 < α) (hγ : 0 < γ)
    (hc : 0 < c) (hh : 0 < h) (hθ : stabilityThreshold α γ K c < 0) :
    let hcrit := 4 / (coexistenceTrace r c α γ K +
      Real.sqrt (coexistenceTrace r c α γ K *
        (coexistenceTrace r c α γ K - 4 * stabilityThreshold α γ K c)))
    (¬ Dynamics.IsPlanarHyperbolicFixedPt (discreteLVMap r K α γ c h) (eq3 r K α γ c) ↔
      h = hcrit) ∧
    (Dynamics.IsPlanarSaddleFixedPt (discreteLVMap r K α γ c h) (eq3 r K α γ c) ↔ h < hcrit) ∧
    (Dynamics.IsPlanarRepellingFixedPt (discreteLVMap r K α γ c h) (eq3 r K α γ c) ↔
      hcrit < h) := by
  have hfix := isFixedPt_discreteLVMap_eq3 (h := h) hr.ne' hK.ne' hα.ne' hγ.ne' hc.ne' hh.ne'
  have hdiff := (hasFDerivAt_discreteLVMap r K α γ c h (eq3 r K α γ c)).differentiableAt
  have hF1 := eq3_eval_one_neg_of_neg hK hα hγ hc hr hh hθ
  have hT_pos : 0 < coexistenceTrace r c α γ K := by simp only [coexistenceTrace_apply]; positivity
  obtain ⟨h0, hpos, hneg⟩ := eq3_eval_neg_one_sign_of_neg hθ hT_pos hh
  refine ⟨?_, ?_, ?_⟩
  · rw [Dynamics.not_isPlanarHyperbolicFixedPt_iff_of_eval_one_neg hfix hdiff hF1,
      eq3_planarCharPolyB hK.ne' hα.ne' hγ.ne' h, eq3_planarCharPolyC hK.ne' hα.ne' hγ.ne' h]
    exact h0
  · rw [Dynamics.isPlanarSaddleFixedPt_iff_of_eval_one_neg hfix hdiff hF1,
      eq3_planarCharPolyB hK.ne' hα.ne' hγ.ne' h, eq3_planarCharPolyC hK.ne' hα.ne' hγ.ne' h]
    exact hpos
  · rw [Dynamics.isPlanarRepellingFixedPt_iff_of_eval_one_neg hfix hdiff hF1,
      eq3_planarCharPolyB hK.ne' hα.ne' hγ.ne' h, eq3_planarCharPolyC hK.ne' hα.ne' hγ.ne' h]
    exact hneg

/-- Non-hyperbolicity characterization at $E_3$ for `discreteLVMap` when $\theta < 0$:
$E_3$ is non-hyperbolic if and only if $h = -2/\lambda_2 = 4 / (T + \sqrt{T(T - 4\theta)})$
(Section 3 and Table 1). -/
theorem not_isPlanarHyperbolicFixedPt_discreteLVMap_eq3_of_neg
    {r K α γ c h : ℝ} (hr : 0 < r) (hK : 0 < K) (hα : 0 < α) (hγ : 0 < γ)
    (hc : 0 < c) (hh : 0 < h) (hθ : stabilityThreshold α γ K c < 0) :
    ¬ Dynamics.IsPlanarHyperbolicFixedPt (discreteLVMap r K α γ c h) (eq3 r K α γ c) ↔
      h = 4 / (coexistenceTrace r c α γ K +
        Real.sqrt (coexistenceTrace r c α γ K *
          (coexistenceTrace r c α γ K - 4 * stabilityThreshold α γ K c))) :=
  (eq3_lv_neg_threshold_classifications hr hK hα hγ hc hh hθ).1

/-- Non-hyperbolicity characterization at $E_3$ for `discreteRickerMap` when $\theta < 0$
(Section 3 and Table 1). -/
theorem not_isPlanarHyperbolicFixedPt_discreteRickerMap_eq3_of_neg
    {r K α γ c h : ℝ} (hr : 0 < r) (hK : 0 < K) (hα : 0 < α) (hγ : 0 < γ)
    (hc : 0 < c) (hh : 0 < h) (hθ : stabilityThreshold α γ K c < 0) :
    ¬ Dynamics.IsPlanarHyperbolicFixedPt (discreteRickerMap r K α γ c h) (eq3 r K α γ c) ↔
      h = 4 / (coexistenceTrace r c α γ K +
        Real.sqrt (coexistenceTrace r c α γ K *
          (coexistenceTrace r c α γ K - 4 * stabilityThreshold α γ K c))) := by
  rw [(eq3_ricker_eq_lv_predicates hr.ne' hK.ne' hα.ne' hγ.ne' hc.ne' hh.ne').2.1]
  exact not_isPlanarHyperbolicFixedPt_discreteLVMap_eq3_of_neg hr hK hα hγ hc hh hθ

/-- Saddle characterization at $E_3$ for `discreteLVMap` when $\theta < 0$:
$E_3$ is a saddle point if and only if $h < 4 / (T + \sqrt{T(T - 4\theta)})$. -/
theorem isPlanarSaddleFixedPt_discreteLVMap_eq3_of_neg
    {r K α γ c h : ℝ} (hr : 0 < r) (hK : 0 < K) (hα : 0 < α) (hγ : 0 < γ)
    (hc : 0 < c) (hh : 0 < h) (hθ : stabilityThreshold α γ K c < 0) :
    Dynamics.IsPlanarSaddleFixedPt (discreteLVMap r K α γ c h) (eq3 r K α γ c) ↔
      h < 4 / (coexistenceTrace r c α γ K +
        Real.sqrt (coexistenceTrace r c α γ K *
          (coexistenceTrace r c α γ K - 4 * stabilityThreshold α γ K c))) :=
  (eq3_lv_neg_threshold_classifications hr hK hα hγ hc hh hθ).2.1

/-- Saddle characterization at $E_3$ for `discreteRickerMap` when $\theta < 0$. -/
theorem isPlanarSaddleFixedPt_discreteRickerMap_eq3_of_neg
    {r K α γ c h : ℝ} (hr : 0 < r) (hK : 0 < K) (hα : 0 < α) (hγ : 0 < γ)
    (hc : 0 < c) (hh : 0 < h) (hθ : stabilityThreshold α γ K c < 0) :
    Dynamics.IsPlanarSaddleFixedPt (discreteRickerMap r K α γ c h) (eq3 r K α γ c) ↔
      h < 4 / (coexistenceTrace r c α γ K +
        Real.sqrt (coexistenceTrace r c α γ K *
          (coexistenceTrace r c α γ K - 4 * stabilityThreshold α γ K c))) := by
  rw [(eq3_ricker_eq_lv_predicates hr.ne' hK.ne' hα.ne' hγ.ne' hc.ne' hh.ne').2.2.1]
  exact isPlanarSaddleFixedPt_discreteLVMap_eq3_of_neg hr hK hα hγ hc hh hθ

/-- Repelling characterization at $E_3$ for `discreteLVMap` when $\theta < 0$:
$E_3$ is a repelling fixed point if and only if $4 / (T + \sqrt{T(T - 4\theta)}) < h$. -/
theorem isPlanarRepellingFixedPt_discreteLVMap_eq3_of_neg
    {r K α γ c h : ℝ} (hr : 0 < r) (hK : 0 < K) (hα : 0 < α) (hγ : 0 < γ)
    (hc : 0 < c) (hh : 0 < h) (hθ : stabilityThreshold α γ K c < 0) :
    Dynamics.IsPlanarRepellingFixedPt (discreteLVMap r K α γ c h) (eq3 r K α γ c) ↔
      4 / (coexistenceTrace r c α γ K +
        Real.sqrt (coexistenceTrace r c α γ K *
          (coexistenceTrace r c α γ K - 4 * stabilityThreshold α γ K c))) < h :=
  (eq3_lv_neg_threshold_classifications hr hK hα hγ hc hh hθ).2.2

/-- Repelling characterization at $E_3$ for `discreteRickerMap` when $\theta < 0$. -/
theorem isPlanarRepellingFixedPt_discreteRickerMap_eq3_of_neg
    {r K α γ c h : ℝ} (hr : 0 < r) (hK : 0 < K) (hα : 0 < α) (hγ : 0 < γ)
    (hc : 0 < c) (hh : 0 < h) (hθ : stabilityThreshold α γ K c < 0) :
    Dynamics.IsPlanarRepellingFixedPt (discreteRickerMap r K α γ c h) (eq3 r K α γ c) ↔
      4 / (coexistenceTrace r c α γ K +
        Real.sqrt (coexistenceTrace r c α γ K *
          (coexistenceTrace r c α γ K - 4 * stabilityThreshold α γ K c))) < h := by
  rw [(eq3_ricker_eq_lv_predicates hr.ne' hK.ne' hα.ne' hγ.ne' hc.ne' hh.ne').2.2.2]
  exact isPlanarRepellingFixedPt_discreteLVMap_eq3_of_neg hr hK hα hγ hc hh hθ

/-- At the threshold $\theta = 0$, the Jacobian eigenvalues of `discreteLVMap` at $E_3$ are
$1$ and $1 - hT$ (Section 3 and Table 1). -/
theorem isPlanarJacobianEigenvalue_discreteLVMap_eq3_of_threshold_eq_zero
    {r K α γ c : ℝ} (hK : K ≠ 0) (hα : α ≠ 0) (hγ : γ ≠ 0)
    (hθ : stabilityThreshold α γ K c = 0) (h : ℝ) (μ : ℂ) :
    Dynamics.IsPlanarJacobianEigenvalue (discreteLVMap r K α γ c h) (eq3 r K α γ c) μ ↔
      μ = 1 ∨ μ = ((1 - h * coexistenceTrace r c α γ K : ℝ) : ℂ) := by
  have hroots : Dynamics.IsQuadraticRootPair
      (Dynamics.planarCharPolyB (discreteLVMap r K α γ c h) (eq3 r K α γ c))
      (Dynamics.planarCharPolyC (discreteLVMap r K α γ c h) (eq3 r K α γ c))
      1 ((1 - h * coexistenceTrace r c α γ K : ℝ) : ℂ) := by
    rw [Dynamics.isQuadraticRootPair_iff, eq3_planarCharPolyB hK hα hγ h,
      eq3_planarCharPolyC hK hα hγ h, hθ]
    push_cast
    exact ⟨by ring, by ring⟩
  exact Dynamics.isPlanarJacobianEigenvalue_iff_of_isQuadraticRootPair hroots

/-- At the threshold $\theta = 0$, the Jacobian eigenvalues of `discreteRickerMap` at $E_3$ are
$1$ and $1 - hT$ (Section 3 and Table 1). -/
theorem isPlanarJacobianEigenvalue_discreteRickerMap_eq3_of_threshold_eq_zero
    {r K α γ c : ℝ} (hK : K ≠ 0) (hα : α ≠ 0) (hγ : γ ≠ 0)
    (hθ : stabilityThreshold α γ K c = 0) (h : ℝ) (μ : ℂ) :
    Dynamics.IsPlanarJacobianEigenvalue (discreteRickerMap r K α γ c h) (eq3 r K α γ c) μ ↔
      μ = 1 ∨ μ = ((1 - h * coexistenceTrace r c α γ K : ℝ) : ℂ) := by
  have hjac : Dynamics.planarJacobianMatrix (discreteRickerMap r K α γ c h) (eq3 r K α γ c) =
      Dynamics.planarJacobianMatrix (discreteLVMap r K α γ c h) (eq3 r K α γ c) := by
    rw [planarJacobianMatrix_discreteRickerMap, planarJacobianMatrix_discreteLVMap,
      discreteRickerJacobianMat_eq_discreteLVJacobianMat_at_eq3 hK hα hγ h]
  simp only [Dynamics.isPlanarJacobianEigenvalue_def, hjac]
  exact isPlanarJacobianEigenvalue_discreteLVMap_eq3_of_threshold_eq_zero hK hα hγ hθ h μ

/-- At the threshold $\theta = 0$, $E_3$ is non-hyperbolic for `discreteLVMap` because $1$ is
an eigenvalue (Section 3 and Table 1). -/
theorem not_isPlanarHyperbolicFixedPt_discreteLVMap_eq3_of_threshold_eq_zero
    {r K α γ c : ℝ} (hK : K ≠ 0) (hα : α ≠ 0) (hγ : γ ≠ 0)
    (hθ : stabilityThreshold α γ K c = 0) (h : ℝ) :
    ¬ Dynamics.IsPlanarHyperbolicFixedPt (discreteLVMap r K α γ c h) (eq3 r K α γ c) := by
  intro hhyp
  have heig : Dynamics.IsPlanarJacobianEigenvalue (discreteLVMap r K α γ c h)
      (eq3 r K α γ c) 1 :=
    (isPlanarJacobianEigenvalue_discreteLVMap_eq3_of_threshold_eq_zero hK hα hγ hθ h 1).mpr
      (Or.inl rfl)
  exact hhyp.2.2 1 heig norm_one

/-- At the threshold $\theta = 0$, $E_3$ is non-hyperbolic for `discreteRickerMap` because $1$ is
an eigenvalue (Section 3 and Table 1). -/
theorem not_isPlanarHyperbolicFixedPt_discreteRickerMap_eq3_of_threshold_eq_zero
    {r K α γ c : ℝ} (hK : K ≠ 0) (hα : α ≠ 0) (hγ : γ ≠ 0)
    (hθ : stabilityThreshold α γ K c = 0) (h : ℝ) :
    ¬ Dynamics.IsPlanarHyperbolicFixedPt (discreteRickerMap r K α γ c h) (eq3 r K α γ c) := by
  intro hhyp
  have heig : Dynamics.IsPlanarJacobianEigenvalue (discreteRickerMap r K α γ c h)
      (eq3 r K α γ c) 1 :=
    (isPlanarJacobianEigenvalue_discreteRickerMap_eq3_of_threshold_eq_zero hK hα hγ hθ h 1).mpr
      (Or.inl rfl)
  exact hhyp.2.2 1 heig norm_one

/-- When $\theta = 0$ and $h > 0$ with $h \neq 2 / T$, the second eigenvalue $1 - hT$ at $E_3$
lies off the unit circle ($|1 - hT| \neq 1$), so $1$ is the unique unit-modulus eigenvalue
(Section 3 and Table 1). -/
theorem second_eigenvalue_norm_ne_one_discrete_eq3_of_threshold_eq_zero
    {r K α γ c h : ℝ} (hr : 0 < r) (hK : 0 < K) (hα : 0 < α) (hγ : 0 < γ)
    (hc : 0 < c) (hh : 0 < h) (hne : h ≠ 2 / coexistenceTrace r c α γ K) :
    ‖((1 - h * coexistenceTrace r c α γ K : ℝ) : ℂ)‖ ≠ 1 := by
  set T := coexistenceTrace r c α γ K
  have hT_pos : 0 < T := by
    simp only [T, coexistenceTrace_apply]; positivity
  rw [Complex.norm_real, Real.norm_eq_abs]
  intro heq
  rcases (abs_eq (by positivity : (0 : ℝ) ≤ 1)).mp heq with hpos | hneg
  · have : h * T = 0 := by linarith
    rcases mul_eq_zero.mp this with hh0 | hT0
    · exact hh.ne' hh0
    · exact hT_pos.ne' hT0
  · exact hne ((eq_div_iff hT_pos.ne').mpr (by linarith))

end CoexistenceEquilibriumE3

end

end Papers.arxiv_2303_00967
