module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manabendra Sharma, Gustavo S. Vicente,
   Leila L. Graef, Rudnei O. Ramos, Anzhong Wang, "Quantum geometric formulation of Brans-Dicke
   theory for Bianchi I spacetime", arXiv:2309.01080 (v3), https://arxiv.org/abs/2309.01080v3,
   DOI: https://doi.org/10.1103/PhysRevD.111.043501. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.ODE.ExistUnique
public import Papers.arxiv_2309_01080.BianchiISpacetime
public import Papers.arxiv_2309_01080.ClassicalDynamics
public import Papers.arxiv_2309_01080.HamiltonianBDT
public import Papers.arxiv_2309_01080.MuAScheme
public import Papers.arxiv_2309_01080.MuBScheme

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Local ODE Singularity Avoidance, Bounce Geometry, and Section V Dynamics

Formalization of the remaining analytical and numerical-scenario claims in Sections 2, 4, and 5
of Sharma, Vicente, Graef, Ramos, and Wang (`arXiv:2309.01080v3`):

* Non-vacuity witness for `ashtekarBDTScalarConstraint_eq_adm` on a genuine anisotropic,
  non-zero-curvature spatial metric (`q = diag(1, 4, 9)`, `spatialR = -1/6`, `q̇ = diag(2, 4, 6)`).
* Open regular phase-space locus `regularLocus` / `posPhiLocus`, explicit `C¹` representation of
  the Hamiltonian vector fields for `effectiveHamiltonianA` and `effectiveHamiltonianB`, local
  Cauchy-Lipschitz integral-curve existence (`exists_integralCurve_singularityAvoidanceA`,
  `exists_integralCurve_singularityAvoidanceB`), and non-vacuous instantiation of
  `area_pos_uniform_bound_along_integralCurve` (`Eq. 4.17`) and
  `integralCurve_volume_lower_bound` (`Eq. 4.22`).
* Bounce turning-point characterization (`volume_hasDerivAt_iff_avgHubble` and isotropic LQC
  critical-density characterization `lqc_bounce_iff_density_eq_critical`).
* Exact on-shell constraint solvers (`exists_onShell_muA`, `exists_onShell_muB`) and Section V
  initial-data realizations `(a)` LQC (`φ = 1, φ̇ = 0`), `(b)` BDT (`ω = 2e5, φ = 1.5, φ̇ = 0`),
  `(c)` BDT (`ω = 2e5, φ = 1, φ̇ = 5.5e-5`), `(d)` BDT (`ω = 2e5, φ = 1, φ̇ = -5.5e-5`) at
  `c₀ = -0.13`, `c₁ = -0.12`, `p = (1000, 2000, 3000)` in both schemes.
* Exact `φ̇ ↦ -φ̇` reflection invariance of `ρ_eff` and initial on-shell `𝒢₂` / `sin θ₂`, together
  with exact quantification of the `O(φ̇)` linear asymmetry in `p_I'` (`Eq. 4.7`) and `H`, and an
  explicit Section V on-shell asymmetry witness (`sectionV_phiDot_asymmetry_muA`).
-/

public section

namespace Papers.arxiv_2309_01080

open Filter Matrix TauCeti
open scoped ContDiff Topology

/-! ### 1. Non-Vacuity Witness for General Ashtekar–ADM Equivalence (`Section 2`) -/

/-- Non-degenerate anisotropic witness (`q = diag(1, 4, 9)`, `e = diag(1, 1/2, 1/3)`, `φ = 2`,
`spatialR = -1/6`, `q̇ = diag(2, 4, 6)`) jointly satisfying all hypotheses of
`ashtekarBDTScalarConstraint_eq_adm` with nonvanishing curvature and velocity. -/
theorem exists_anisotropic_ashtekar_adm_witness :
    ∃ ωBD γ φ spatialR gradSqPhi lapPhi N φdot shiftDotGradPhi : ℝ,
      ∃ q qdot shiftDeriv e : Matrix (Fin 3) (Fin 3) ℝ,
      ∃ F : Fin 3 → Fin 3 → Fin 3 → ℝ,
      φ ≠ 0 ∧ q 0 0 ≠ q 1 1 ∧ q 1 1 ≠ q 2 2 ∧ spatialR ≠ 0 ∧
      IsUnit q.det ∧ 0 < q.det ∧ q⁻¹ = e * eᵀ ∧
      (φ / (2 * Real.sqrt q.det)) *
          (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
            (F j a b - γ ^ 2 * ∑ m : Fin 3, ∑ n : Fin 3,
              Matrix.leviCivita3 j m n * ((∑ c : Fin 3, e c m *
                (rescaledExtrinsicCurvature N φ shiftDotGradPhi q qdot shiftDeriv φdot a c)) *
                (∑ d : Fin 3, e d n *
                (rescaledExtrinsicCurvature N φ shiftDotGradPhi q qdot shiftDeriv φdot b d)))) *
              Matrix.leviCivita3 j k l * (Real.sqrt q.det * e a k) * (Real.sqrt q.det * e b l)) =
          -(Real.sqrt q.det / 2) * φ * spatialR ∧
      let KtildeMat := rescaledExtrinsicCurvature N φ shiftDotGradPhi q qdot shiftDeriv φdot;
      let KtildeTriad : Fin 3 → Fin 3 → ℝ := fun i a ↦ ∑ c : Fin 3, e c i * KtildeMat a c;
      let E : Fin 3 → Fin 3 → ℝ := fun a i ↦ Real.sqrt q.det * e a i;
      let p := admMetricMomentum N φ shiftDotGradPhi q qdot shiftDeriv φdot;
      let pPhi := admScalarMomentum ωBD N φ shiftDotGradPhi q qdot shiftDeriv φdot;
      ashtekarBDTScalarConstraint ωBD γ φ (Real.sqrt q.det) pPhi gradSqPhi lapPhi F E
          KtildeTriad =
        admBDTScalarConstraint ωBD φ spatialR gradSqPhi lapPhi q p pPhi := by
  let q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 4, 9]
  let e : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, (1 / 2 : ℝ), (1 / 3 : ℝ)]
  let qdot : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 4, 6]
  let shiftDeriv : Matrix (Fin 3) (Fin 3) ℝ := 0
  let Kt := rescaledExtrinsicCurvature 1 2 0 q qdot shiftDeriv 1
  let KtT : Fin 3 → Fin 3 → ℝ := fun i a ↦ ∑ c : Fin 3, e c i * Kt a c
  let F : Fin 3 → Fin 3 → Fin 3 → ℝ := fun j a b ↦
    (if j = 0 ∧ a = 1 ∧ b = 2 then (1 : ℝ) else 0) +
      ∑ m : Fin 3, ∑ n : Fin 3, Matrix.leviCivita3 j m n * (KtT m a * KtT n b)
  have hdet : q.det = 36 := by rw [Matrix.det_diagonal, Fin.prod_univ_three]; norm_num
  have hdetPos : (0 : ℝ) < q.det := by rw [hdet]; norm_num
  have hdetUnit : IsUnit q.det := by rw [hdet]; exact Ne.isUnit (by norm_num)
  have hsqrt : Real.sqrt q.det = 6 := by
    rw [hdet, show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hee : q * (e * eᵀ) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [q, e, Matrix.mul_apply, Matrix.diagonal_apply] <;> norm_num
  have he : q⁻¹ = e * eᵀ := Matrix.inv_eq_right_inv hee
  have hF : ((2 : ℝ) / (2 * Real.sqrt q.det)) *
      (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
        (F j a b - (1 : ℝ) ^ 2 * ∑ m : Fin 3, ∑ n : Fin 3,
          Matrix.leviCivita3 j m n * (KtT m a * KtT n b)) *
          Matrix.leviCivita3 j k l * (Real.sqrt q.det * e a k) * (Real.sqrt q.det * e b l)) =
      -(Real.sqrt q.det / 2) * (2 : ℝ) * (-(1 / 6 : ℝ)) := by
    have hsub : ∀ j a b,
        F j a b - (1 : ℝ) ^ 2 * ∑ m : Fin 3, ∑ n : Fin 3,
          Matrix.leviCivita3 j m n * (KtT m a * KtT n b) =
        if j = 0 ∧ a = 1 ∧ b = 2 then (1 : ℝ) else 0 := fun j a b ↦ by
      simp only [F, one_pow, one_mul, add_sub_cancel_right]
    simp_rw [hsub, hsqrt]
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      ite_true, ite_false, zero_mul, add_zero, zero_add, one_mul, e, Matrix.diagonal_apply]
    simp; norm_num
  refine ⟨1, 1, 2, -(1 / 6 : ℝ), 0, 0, 1, 1, 0, q, qdot, shiftDeriv, e, F,
    by norm_num, by norm_num [q], by norm_num [q], by norm_num,
    hdetUnit, hdetPos, he, hF, ?_⟩
  exact ashtekarBDTScalarConstraint_eq_adm (by norm_num) hdetUnit hdetPos he F hF

/-! ### 2. Open Regular Locus and Local ODE Existence (`Sections 4 & 5`) -/

/-- Open regular locus `{z | coordPhi z.1 ≠ 0 ∧ ∀ m, 0 < coordArea m z.1}` where effective
Hamiltonians and their vector fields are smooth (`C¹`). -/
@[nolint defsWithUnderscore]
def regularLocus : Set BianchiIMatterPhaseSpace :=
  {z | coordPhi z.1 ≠ 0 ∧ ∀ m, 0 < coordArea m z.1}

/-- Open positive-scalar regular locus `{z | 0 < coordPhi z.1 ∧ ∀ m, 0 < coordArea m z.1}`. -/
@[nolint defsWithUnderscore]
def posPhiLocus : Set BianchiIMatterPhaseSpace :=
  {z | 0 < coordPhi z.1 ∧ ∀ m, 0 < coordArea m z.1}

private lemma continuous_coordArea1 (i : Fin 3) :
    Continuous fun z : BianchiIMatterPhaseSpace ↦ coordArea i z.1 := by
  have hfun : (fun z : BianchiIMatterPhaseSpace ↦ coordArea i z.1) =
      fun z ↦ z.1.1.2 (EuclideanSpace.basisFun (Fin 3) ℝ i) :=
    funext fun z ↦ coordArea_apply i z.1
  rw [hfun]
  exact (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 3) ℝ i)).continuous).comp
    continuous_snd).comp (continuous_fst.comp continuous_fst)

private lemma continuous_coordPhi1 :
    Continuous fun z : BianchiIMatterPhaseSpace ↦ coordPhi z.1 := by
  have hfun : (fun z : BianchiIMatterPhaseSpace ↦ coordPhi z.1) = fun z ↦ z.1.2.1 :=
    funext fun z ↦ coordPhi_apply z.1
  rw [hfun]
  exact (continuous_fst.comp continuous_snd).comp continuous_fst

theorem isOpen_regularLocus : IsOpen regularLocus := by
  have hEq : regularLocus =
      {z : BianchiIMatterPhaseSpace | coordPhi z.1 ≠ 0} ∩
        ⋂ m : Fin 3, {z : BianchiIMatterPhaseSpace | 0 < coordArea m z.1} := by
    ext z; simp [regularLocus]
  rw [hEq]
  exact ((isOpen_ne (x := (0 : ℝ))).preimage continuous_coordPhi1).inter
    (isOpen_iInter_of_finite fun m ↦ isOpen_lt continuous_const (continuous_coordArea1 m))

theorem isOpen_posPhiLocus : IsOpen posPhiLocus := by
  have hEq : posPhiLocus =
      {z : BianchiIMatterPhaseSpace | 0 < coordPhi z.1} ∩
        ⋂ m : Fin 3, {z : BianchiIMatterPhaseSpace | 0 < coordArea m z.1} := by
    ext z; simp [posPhiLocus]
  rw [hEq]
  exact (isOpen_lt continuous_const continuous_coordPhi1).inter
    (isOpen_iInter_of_finite fun m ↦ isOpen_lt continuous_const (continuous_coordArea1 m))

private lemma bianchiIMatterPhaseSpace_ext {x y : BianchiIMatterPhaseSpace}
    (hc : ∀ i, coordConn i x.1 = coordConn i y.1)
    (hp : ∀ i, coordArea i x.1 = coordArea i y.1)
    (hφ : coordPhi x.1 = coordPhi y.1) (hπφ : coordPiPhi x.1 = coordPiPhi y.1)
    (hΦ : coordMatterPhi x = coordMatterPhi y) (hPΦ : coordPiMatterPhi x = coordPiMatterPhi y) :
    x = y := by
  have hcEq : x.1.1.1 = y.1.1.1 := by
    ext i; simpa only [coordConn_apply] using hc i
  have hpEq : x.1.1.2 = y.1.1.2 := by
    refine ContinuousLinearMap.ext fun u ↦ ?_
    have hu : u = ∑ i : Fin 3, u i • EuclideanSpace.basisFun (Fin 3) ℝ i := by
      ext j; fin_cases j <;> simp [Fin.sum_univ_three, EuclideanSpace.basisFun_apply]
    rw [hu, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← coordArea_apply, ← coordArea_apply,
        hp i]
  have hφEq : x.1.2.1 = y.1.2.1 := by simpa only [coordPhi_apply] using hφ
  have hpiPhiEq : x.1.2.2 = y.1.2.2 := ContinuousLinearMap.ext fun r ↦ by
    rw [show r = r • (1 : ℝ) by simp, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← coordPiPhi_apply, ← coordPiPhi_apply, hπφ]
  have hΦEq : x.2.1 = y.2.1 := by simpa only [coordMatterPhi_apply] using hΦ
  have hPEq : x.2.2 = y.2.2 := ContinuousLinearMap.ext fun r ↦ by
    rw [show r = r • (1 : ℝ) by simp, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← coordPiMatterPhi_apply, ← coordPiMatterPhi_apply, hPΦ]
  exact Prod.ext (Prod.ext (Prod.ext hcEq hpEq) (Prod.ext hφEq hpiPhiEq)) (Prod.ext hΦEq hPEq)

private noncomputable def bianchi11L : BianchiIMatterPhaseSpace →L[ℝ]
    EuclideanSpace ℝ (Fin 3) × StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) :=
  (ContinuousLinearMap.fst ℝ
    (EuclideanSpace ℝ (Fin 3) × StrongDual ℝ (EuclideanSpace ℝ (Fin 3)))
    (ℝ × StrongDual ℝ ℝ)).comp
    (ContinuousLinearMap.fst ℝ BianchiIPhaseSpace (ℝ × StrongDual ℝ ℝ))

private noncomputable def bianchi12L : BianchiIMatterPhaseSpace →L[ℝ] ℝ × StrongDual ℝ ℝ :=
  (ContinuousLinearMap.snd ℝ
    (EuclideanSpace ℝ (Fin 3) × StrongDual ℝ (EuclideanSpace ℝ (Fin 3)))
    (ℝ × StrongDual ℝ ℝ)).comp
    (ContinuousLinearMap.fst ℝ BianchiIPhaseSpace (ℝ × StrongDual ℝ ℝ))

private noncomputable def connL (i : Fin 3) : BianchiIMatterPhaseSpace →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3))
    (StrongDual ℝ (EuclideanSpace ℝ (Fin 3)))).comp bianchi11L)

private noncomputable def areaL (i : Fin 3) : BianchiIMatterPhaseSpace →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 3) ℝ i)).comp
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3))
      (StrongDual ℝ (EuclideanSpace ℝ (Fin 3)))).comp bianchi11L)

private noncomputable def phiL : BianchiIMatterPhaseSpace →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (StrongDual ℝ ℝ)).comp bianchi12L

private noncomputable def piPhiL : BianchiIMatterPhaseSpace →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp
    ((ContinuousLinearMap.snd ℝ ℝ (StrongDual ℝ ℝ)).comp bianchi12L)

private noncomputable def piMatterPhiL : BianchiIMatterPhaseSpace →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp ((ContinuousLinearMap.snd ℝ ℝ (StrongDual ℝ ℝ)).comp
    (ContinuousLinearMap.snd ℝ BianchiIPhaseSpace (ℝ × StrongDual ℝ ℝ)))

private lemma connL_eq (i : Fin 3) (z : BianchiIMatterPhaseSpace) :
    connL i z = coordConn i z.1 := by
  rw [coordConn_apply]; rfl

private lemma areaL_eq (i : Fin 3) (z : BianchiIMatterPhaseSpace) :
    areaL i z = coordArea i z.1 := by
  rw [coordArea_apply]; rfl

private lemma phiL_eq (z : BianchiIMatterPhaseSpace) :
    phiL z = coordPhi z.1 := by
  rw [coordPhi_apply]; rfl

private lemma piPhiL_eq (z : BianchiIMatterPhaseSpace) : piPhiL z = coordPiPhi z.1 := by
  rw [coordPiPhi_apply]; rfl

private lemma piMatterPhiL_eq (z : BianchiIMatterPhaseSpace) :
    piMatterPhiL z = coordPiMatterPhi z := by
  rw [coordPiMatterPhi_apply]; rfl

private lemma contDiffAt_conn (i : Fin 3) (z : BianchiIMatterPhaseSpace) :
    ContDiffAt ℝ 1 (fun x : BianchiIMatterPhaseSpace ↦ coordConn i x.1) z :=
  (connL i).contDiff.contDiffAt.congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ (connL_eq i x).symm)

private lemma contDiffAt_area (i : Fin 3) (z : BianchiIMatterPhaseSpace) :
    ContDiffAt ℝ 1 (fun x : BianchiIMatterPhaseSpace ↦ coordArea i x.1) z :=
  (areaL i).contDiff.contDiffAt.congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ (areaL_eq i x).symm)

private lemma contDiffAt_phi (z : BianchiIMatterPhaseSpace) :
    ContDiffAt ℝ 1 (fun x : BianchiIMatterPhaseSpace ↦ coordPhi x.1) z :=
  phiL.contDiff.contDiffAt.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ (phiL_eq x).symm)

private lemma contDiffAt_piPhi (z : BianchiIMatterPhaseSpace) :
    ContDiffAt ℝ 1 (fun x : BianchiIMatterPhaseSpace ↦ coordPiPhi x.1) z :=
  piPhiL.contDiff.contDiffAt.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ (piPhiL_eq x).symm)

private lemma contDiffAt_piMatterPhi (z : BianchiIMatterPhaseSpace) :
    ContDiffAt ℝ 1 coordPiMatterPhi z :=
  piMatterPhiL.contDiff.contDiffAt.congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ (piMatterPhiL_eq x).symm)

private noncomputable def buildVecField
    (dc dp : Fin 3 → BianchiIMatterPhaseSpace → ℝ)
    (dphi dpiPhi dPhi dPiPhi : BianchiIMatterPhaseSpace → ℝ)
    (z : BianchiIMatterPhaseSpace) : BianchiIMatterPhaseSpace :=
  (((∑ i : Fin 3, dc i z • EuclideanSpace.basisFun (Fin 3) ℝ i,
      ∑ i : Fin 3, dp i z • EuclideanSpace.proj i),
    (dphi z, dpiPhi z • ContinuousLinearMap.id ℝ ℝ)),
   (dPhi z, dPiPhi z • ContinuousLinearMap.id ℝ ℝ))

private lemma buildVecField_coords
    (dc dp : Fin 3 → BianchiIMatterPhaseSpace → ℝ)
    (dphi dpiPhi dPhi dPiPhi : BianchiIMatterPhaseSpace → ℝ)
    (z : BianchiIMatterPhaseSpace) :
    (∀ i, coordConn i (buildVecField dc dp dphi dpiPhi dPhi dPiPhi z).1 = dc i z) ∧
    (∀ i, coordArea i (buildVecField dc dp dphi dpiPhi dPhi dPiPhi z).1 = dp i z) ∧
    coordPhi (buildVecField dc dp dphi dpiPhi dPhi dPiPhi z).1 = dphi z ∧
    coordPiPhi (buildVecField dc dp dphi dpiPhi dPhi dPiPhi z).1 = dpiPhi z ∧
    coordMatterPhi (buildVecField dc dp dphi dpiPhi dPhi dPiPhi z) = dPhi z ∧
    coordPiMatterPhi (buildVecField dc dp dphi dpiPhi dPhi dPiPhi z) = dPiPhi z := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_, ?_, ?_, ?_⟩
  · simp [buildVecField, coordConn_apply, EuclideanSpace.basisFun_apply, Pi.single_apply]
  · simp [buildVecField, coordArea_apply, EuclideanSpace.proj, EuclideanSpace.basisFun_apply]
  · simp [buildVecField, coordPhi_apply]
  · simp [buildVecField, coordPiPhi_apply]
  · simp [buildVecField, coordMatterPhi_apply]
  · simp [buildVecField, coordPiMatterPhi_apply]

private lemma contDiffAt_buildVecField
    {dc dp : Fin 3 → BianchiIMatterPhaseSpace → ℝ}
    {dphi dpiPhi dPhi dPiPhi : BianchiIMatterPhaseSpace → ℝ} {z : BianchiIMatterPhaseSpace}
    (hdc : ∀ i, ContDiffAt ℝ 1 (dc i) z) (hdp : ∀ i, ContDiffAt ℝ 1 (dp i) z)
    (hdphi : ContDiffAt ℝ 1 dphi z) (hdpiPhi : ContDiffAt ℝ 1 dpiPhi z)
    (hdPhi : ContDiffAt ℝ 1 dPhi z) (hdPiPhi : ContDiffAt ℝ 1 dPiPhi z) :
    ContDiffAt ℝ 1 (buildVecField dc dp dphi dpiPhi dPhi dPiPhi) z := by
  have h11 : ContDiffAt ℝ 1
      (fun x ↦ ∑ i : Fin 3, dc i x • EuclideanSpace.basisFun (Fin 3) ℝ i) z :=
    ContDiffAt.sum fun i _ ↦ (hdc i).smul_const (EuclideanSpace.basisFun (Fin 3) ℝ i)
  have h12 : ContDiffAt ℝ 1
      (fun x ↦ ∑ i : Fin 3, dp i x • EuclideanSpace.proj (𝕜 := ℝ) i) z :=
    ContDiffAt.sum fun i _ ↦ (hdp i).smul_const (EuclideanSpace.proj (𝕜 := ℝ) i)
  have h2 := hdphi.prodMk (hdpiPhi.smul_const (ContinuousLinearMap.id ℝ ℝ))
  have h3 := hdPhi.prodMk (hdPiPhi.smul_const (ContinuousLinearMap.id ℝ ℝ))
  exact ((h11.prodMk h12).prodMk h2).prodMk h3

private lemma contDiffAt_muBarA {Δ : ℝ} (hΔ : 0 < Δ) (i : Fin 3)
    {z : BianchiIMatterPhaseSpace} (hp : 0 < coordArea i z.1) :
    ContDiffAt ℝ 1 (fun x : BianchiIMatterPhaseSpace ↦ muBarA Δ (coordArea i x.1)) z := by
  have hdiv : ContDiffAt ℝ 1 (fun x : BianchiIMatterPhaseSpace ↦ Δ / coordArea i x.1) z :=
    (contDiffAt_const (c := Δ)).div (contDiffAt_area i z) hp.ne'
  have hsq : ContDiffAt ℝ 1
      (fun x : BianchiIMatterPhaseSpace ↦ Real.sqrt (Δ / coordArea i x.1)) z :=
    hdiv.sqrt (div_pos hΔ hp).ne'
  exact hsq.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ muBarA_def Δ (coordArea i x.1))

private lemma contDiffAt_polyTermA {Δ : ℝ} (hΔ : 0 < Δ) (i : Fin 3)
    {z : BianchiIMatterPhaseSpace} (hp : 0 < coordArea i z.1) :
    ContDiffAt ℝ 1 (fun x : BianchiIMatterPhaseSpace ↦
      polyTermA Δ (coordConn i x.1) (coordArea i x.1)) z := by
  have hμ := contDiffAt_muBarA hΔ i hp
  have hPoly : ContDiffAt ℝ 1 (fun x : BianchiIMatterPhaseSpace ↦
      coordArea i x.1 *
        (Real.sin (muBarA Δ (coordArea i x.1) * coordConn i x.1) /
          muBarA Δ (coordArea i x.1))) z :=
    (contDiffAt_area i z).mul
      (((hμ.mul (contDiffAt_conn i z)).sin).div hμ (muBarA_pos hΔ hp).ne')
  exact hPoly.congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ polyTermA_def Δ (coordConn i x.1) (coordArea i x.1))

private lemma fin3_cases_loc (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp

private lemma contDiffAt_muBarB {Δ : ℝ} (hΔ : 0 < Δ) {z : BianchiIMatterPhaseSpace}
    (hp : ∀ m, 0 < coordArea m z.1) (i : Fin 3) :
    ContDiffAt ℝ 1 (fun x : BianchiIMatterPhaseSpace ↦
      muBarB Δ (coordArea 0 x.1) (coordArea 1 x.1) (coordArea 2 x.1) i) z := by
  rcases fin3_cases_loc i with rfl | rfl | rfl
  · simp_rw [muBarB_zero]
    exact (((contDiffAt_const (c := Δ)).mul (contDiffAt_area 0 z)).div
      ((contDiffAt_area 1 z).mul (contDiffAt_area 2 z))
      (mul_pos (hp 1) (hp 2)).ne').sqrt (div_pos (mul_pos hΔ (hp 0))
        (mul_pos (hp 1) (hp 2))).ne'
  · simp_rw [muBarB_one]
    exact (((contDiffAt_const (c := Δ)).mul (contDiffAt_area 1 z)).div
      ((contDiffAt_area 0 z).mul (contDiffAt_area 2 z))
      (mul_pos (hp 0) (hp 2)).ne').sqrt (div_pos (mul_pos hΔ (hp 1))
        (mul_pos (hp 0) (hp 2))).ne'
  · simp_rw [muBarB_two]
    exact (((contDiffAt_const (c := Δ)).mul (contDiffAt_area 2 z)).div
      ((contDiffAt_area 0 z).mul (contDiffAt_area 1 z))
      (mul_pos (hp 0) (hp 1)).ne').sqrt (div_pos (mul_pos hΔ (hp 2))
        (mul_pos (hp 0) (hp 1))).ne'

private lemma contDiffAt_polyTermB {Δ : ℝ} (hΔ : 0 < Δ) {z : BianchiIMatterPhaseSpace}
    (hp : ∀ m, 0 < coordArea m z.1) (i : Fin 3) :
    ContDiffAt ℝ 1 (fun x : BianchiIMatterPhaseSpace ↦
      polyTermB Δ (fun m ↦ coordConn m x.1) (fun m ↦ coordArea m x.1) i) z := by
  have hμ := contDiffAt_muBarB hΔ hp i
  have hPoly : ContDiffAt ℝ 1 (fun x : BianchiIMatterPhaseSpace ↦
      coordArea i x.1 *
        (Real.sin (muBarB Δ (coordArea 0 x.1) (coordArea 1 x.1) (coordArea 2 x.1) i *
            coordConn i x.1) /
          muBarB Δ (coordArea 0 x.1) (coordArea 1 x.1) (coordArea 2 x.1) i)) z :=
    (contDiffAt_area i z).mul
      (((hμ.mul (contDiffAt_conn i z)).sin).div hμ (muBarB_pos hΔ hp i).ne')
  exact hPoly.congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦
      polyTermB_def Δ (fun m ↦ coordConn m x.1) (fun m ↦ coordArea m x.1) i)

private noncomputable def hamConnA (ωBD γ Δ : ℝ) (i : Fin 3)
    (x : BianchiIMatterPhaseSpace) : ℝ :=
  let c := fun m ↦ coordConn m x.1; let p := fun m ↦ coordArea m x.1
  let g := fun m ↦ polyTermA Δ (c m) (p m)
  let φ := coordPhi x.1; let πφ := coordPiPhi x.1
  let sG := g 0 + g 1 + g 2; let θ := sG + γ * πφ * φ
  (-(1 / (γ * φ))) * ((sG - g i) - (2 / (3 + 2 * ωBD)) * θ) *
    ((3 / 2 : ℝ) * (Real.sin (muBarA Δ (p i) * c i) / muBarA Δ (p i)) -
      (c i / 2) * Real.cos (muBarA Δ (p i) * c i))

private noncomputable def hamAreaA (ωBD γ Δ : ℝ) (i : Fin 3)
    (x : BianchiIMatterPhaseSpace) : ℝ :=
  let c := fun m ↦ coordConn m x.1; let p := fun m ↦ coordArea m x.1
  let g := fun m ↦ polyTermA Δ (c m) (p m)
  let φ := coordPhi x.1; let πφ := coordPiPhi x.1
  let sG := g 0 + g 1 + g 2; let θ := sG + γ * πφ * φ
  (p i / (γ * φ)) * Real.cos (muBarA Δ (p i) * c i) * ((sG - g i) - (2 / (3 + 2 * ωBD)) * θ)

private noncomputable def hamPhiA (ωBD γ Δ : ℝ) (x : BianchiIMatterPhaseSpace) : ℝ :=
  let g := fun m ↦ polyTermA Δ (coordConn m x.1) (coordArea m x.1)
  (2 / (γ * (3 + 2 * ωBD))) * (g 0 + g 1 + g 2 + γ * coordPiPhi x.1 * coordPhi x.1)

private noncomputable def hamPiPhiA (ωBD γ Δ : ℝ) (x : BianchiIMatterPhaseSpace) : ℝ :=
  let g := fun m ↦ polyTermA Δ (coordConn m x.1) (coordArea m x.1)
  let φ := coordPhi x.1; let πφ := coordPiPhi x.1
  (-(1 / (γ ^ 2 * φ ^ 2))) * (g 0 * g 1 + g 1 * g 2 + g 0 * g 2 +
    (γ * πφ * φ) ^ 2 / (3 + 2 * ωBD) - (g 0 + g 1 + g 2) ^ 2 / (3 + 2 * ωBD))

private noncomputable def hamVecFieldA (ωBD γ Δ : ℝ) :
    BianchiIMatterPhaseSpace → BianchiIMatterPhaseSpace :=
  buildVecField (hamConnA ωBD γ Δ) (hamAreaA ωBD γ Δ) (hamPhiA ωBD γ Δ) (hamPiPhiA ωBD γ Δ)
    coordPiMatterPhi (fun _ ↦ 0)

private noncomputable def hamConnB (ωBD γ Δ : ℝ) (i : Fin 3)
    (x : BianchiIMatterPhaseSpace) : ℝ :=
  let c := fun m ↦ coordConn m x.1; let p := fun m ↦ coordArea m x.1
  let μ := fun m ↦ muBarB Δ (p 0) (p 1) (p 2) m; let G := fun m ↦ polyTermB Δ c p m
  let φ := coordPhi x.1; let πφ := coordPiPhi x.1; let S := G 0 + G 1 + G 2 + γ * πφ * φ
  (-(1 / (γ * φ))) * ∑ m : Fin 3,
    (if m = i then (1 / 2 : ℝ) * (Real.sin (μ m * c m) / μ m + c m * Real.cos (μ m * c m))
     else (p m / (2 * p i)) * (Real.sin (μ m * c m) / μ m - c m * Real.cos (μ m * c m))) *
    (G 0 + G 1 + G 2 - G m - (2 / (3 + 2 * ωBD)) * S)

private noncomputable def hamAreaB (ωBD γ Δ : ℝ) (i : Fin 3)
    (x : BianchiIMatterPhaseSpace) : ℝ :=
  let c := fun m ↦ coordConn m x.1; let p := fun m ↦ coordArea m x.1
  let μ := fun m ↦ muBarB Δ (p 0) (p 1) (p 2) m; let G := fun m ↦ polyTermB Δ c p m
  let φ := coordPhi x.1; let πφ := coordPiPhi x.1
  (p i / (φ * γ)) * Real.cos (μ i * c i) *
    (G 0 + G 1 + G 2 - G i - (2 / (3 + 2 * ωBD)) * (G 0 + G 1 + G 2 + γ * πφ * φ))

private noncomputable def hamPhiB (ωBD γ Δ : ℝ) (x : BianchiIMatterPhaseSpace) : ℝ :=
  let G := fun m ↦ polyTermB Δ (fun k ↦ coordConn k x.1) (fun k ↦ coordArea k x.1) m
  (2 / (γ * (3 + 2 * ωBD))) * (G 0 + G 1 + G 2 + γ * coordPiPhi x.1 * coordPhi x.1)

private noncomputable def hamPiPhiB (ωBD γ Δ : ℝ) (x : BianchiIMatterPhaseSpace) : ℝ :=
  let G := fun m ↦ polyTermB Δ (fun k ↦ coordConn k x.1) (fun k ↦ coordArea k x.1) m
  let φ := coordPhi x.1; let πφ := coordPiPhi x.1
  (-(1 / (γ ^ 2 * φ ^ 2))) * (G 0 * G 1 + G 1 * G 2 + G 0 * G 2 +
    (γ * πφ * φ) ^ 2 / (3 + 2 * ωBD) - (G 0 + G 1 + G 2) ^ 2 / (3 + 2 * ωBD))

private noncomputable def hamVecFieldB (ωBD γ Δ : ℝ) :
    BianchiIMatterPhaseSpace → BianchiIMatterPhaseSpace :=
  buildVecField (hamConnB ωBD γ Δ) (hamAreaB ωBD γ Δ) (hamPhiB ωBD γ Δ) (hamPiPhiB ωBD γ Δ)
    coordPiMatterPhi (fun _ ↦ 0)

private lemma contDiffAt_hamVecFieldA {ωBD γ Δ : ℝ} (hΔ : 0 < Δ) (hγ : γ ≠ 0)
    {z : BianchiIMatterPhaseSpace} (hz : z ∈ regularLocus) :
    ContDiffAt ℝ 1 (hamVecFieldA ωBD γ Δ) z := by
  have hφ : coordPhi z.1 ≠ 0 := hz.1
  have hp : ∀ m, 0 < coordArea m z.1 := hz.2
  have hg (m : Fin 3) := contDiffAt_polyTermA hΔ m (hp m)
  have hμ (m : Fin 3) := contDiffAt_muBarA hΔ m (hp m)
  have hφC := contDiffAt_phi z
  have hπφC := contDiffAt_piPhi z
  have hγφ : γ * coordPhi z.1 ≠ 0 := mul_ne_zero hγ hφ
  have hγφ2 : γ ^ 2 * coordPhi z.1 ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hγ) (pow_ne_zero 2 hφ)
  have hsG : ContDiffAt ℝ 1 (fun x : BianchiIMatterPhaseSpace ↦
      polyTermA Δ (coordConn 0 x.1) (coordArea 0 x.1) +
        polyTermA Δ (coordConn 1 x.1) (coordArea 1 x.1) +
        polyTermA Δ (coordConn 2 x.1) (coordArea 2 x.1)) z :=
    ((hg 0).add (hg 1)).add (hg 2)
  have hθ : ContDiffAt ℝ 1 (fun x : BianchiIMatterPhaseSpace ↦
      polyTermA Δ (coordConn 0 x.1) (coordArea 0 x.1) +
        polyTermA Δ (coordConn 1 x.1) (coordArea 1 x.1) +
        polyTermA Δ (coordConn 2 x.1) (coordArea 2 x.1) +
        γ * coordPiPhi x.1 * coordPhi x.1) z :=
    hsG.add (((contDiffAt_const (c := γ)).mul hπφC).mul hφC)
  have hpre : ContDiffAt ℝ 1
      (fun x : BianchiIMatterPhaseSpace ↦ -(1 / (γ * coordPhi x.1))) z :=
    ((contDiffAt_const (c := (1 : ℝ))).div ((contDiffAt_const (c := γ)).mul hφC) hγφ).neg
  refine contDiffAt_buildVecField (hdc := fun i ↦ ?_) (hdp := fun i ↦ ?_) ?_ ?_
    (contDiffAt_piMatterPhi z) contDiffAt_const
  · have harg := (hμ i).mul (contDiffAt_conn i z)
    have hbr : ContDiffAt ℝ 1 (fun x : BianchiIMatterPhaseSpace ↦
        (3 / 2 : ℝ) * (Real.sin (muBarA Δ (coordArea i x.1) * coordConn i x.1) /
          muBarA Δ (coordArea i x.1)) -
          (coordConn i x.1 / 2) * Real.cos (muBarA Δ (coordArea i x.1) * coordConn i x.1)) z :=
      ((contDiffAt_const (c := (3 / 2 : ℝ))).mul
        (harg.sin.div (hμ i) (muBarA_pos hΔ (hp i)).ne')).sub
        (((contDiffAt_conn i z).div_const 2).mul harg.cos)
    exact (hpre.mul ((hsG.sub (hg i)).sub
      ((contDiffAt_const (c := (2 / (3 + 2 * ωBD)))).mul hθ))).mul hbr
  · have hfac : ContDiffAt ℝ 1
        (fun x : BianchiIMatterPhaseSpace ↦ coordArea i x.1 / (γ * coordPhi x.1)) z :=
      (contDiffAt_area i z).div ((contDiffAt_const (c := γ)).mul hφC) hγφ
    have hcos := ((hμ i).mul (contDiffAt_conn i z)).cos
    exact (hfac.mul hcos).mul ((hsG.sub (hg i)).sub
      ((contDiffAt_const (c := (2 / (3 + 2 * ωBD)))).mul hθ))
  · exact (contDiffAt_const (c := (2 / (γ * (3 + 2 * ωBD))))).mul hθ
  · have hquad := (((hg 0).mul (hg 1)).add ((hg 1).mul (hg 2))).add ((hg 0).mul (hg 2))
    have hpre2 : ContDiffAt ℝ 1
        (fun x : BianchiIMatterPhaseSpace ↦ -(1 / (γ ^ 2 * coordPhi x.1 ^ 2))) z :=
      ((contDiffAt_const (c := (1 : ℝ))).div
        ((contDiffAt_const (c := γ ^ 2)).mul (hφC.pow 2)) hγφ2).neg
    have hkin := (((contDiffAt_const (c := γ)).mul hπφC).mul hφC).pow 2 |>.div_const
      (3 + 2 * ωBD)
    exact hpre2.mul ((hquad.add hkin).sub ((hsG.pow 2).div_const (3 + 2 * ωBD)))

private lemma contDiffAt_hamVecFieldB {ωBD γ Δ : ℝ} (hΔ : 0 < Δ) (hγ : γ ≠ 0)
    {z : BianchiIMatterPhaseSpace} (hz : z ∈ regularLocus) :
    ContDiffAt ℝ 1 (hamVecFieldB ωBD γ Δ) z := by
  have hφ : coordPhi z.1 ≠ 0 := hz.1
  have hp : ∀ m, 0 < coordArea m z.1 := hz.2
  have hg (m : Fin 3) := contDiffAt_polyTermB hΔ hp m
  have hμ (m : Fin 3) := contDiffAt_muBarB hΔ hp m
  have hφC := contDiffAt_phi z
  have hπφC := contDiffAt_piPhi z
  have hγφ : γ * coordPhi z.1 ≠ 0 := mul_ne_zero hγ hφ
  have hφγ : coordPhi z.1 * γ ≠ 0 := mul_ne_zero hφ hγ
  have hγφ2 : γ ^ 2 * coordPhi z.1 ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hγ) (pow_ne_zero 2 hφ)
  have hsG : ContDiffAt ℝ 1 (fun x : BianchiIMatterPhaseSpace ↦
      polyTermB Δ (fun m ↦ coordConn m x.1) (fun m ↦ coordArea m x.1) 0 +
        polyTermB Δ (fun m ↦ coordConn m x.1) (fun m ↦ coordArea m x.1) 1 +
        polyTermB Δ (fun m ↦ coordConn m x.1) (fun m ↦ coordArea m x.1) 2) z :=
    ((hg 0).add (hg 1)).add (hg 2)
  have hS : ContDiffAt ℝ 1 (fun x : BianchiIMatterPhaseSpace ↦
      polyTermB Δ (fun m ↦ coordConn m x.1) (fun m ↦ coordArea m x.1) 0 +
        polyTermB Δ (fun m ↦ coordConn m x.1) (fun m ↦ coordArea m x.1) 1 +
        polyTermB Δ (fun m ↦ coordConn m x.1) (fun m ↦ coordArea m x.1) 2 +
        γ * coordPiPhi x.1 * coordPhi x.1) z :=
    hsG.add (((contDiffAt_const (c := γ)).mul hπφC).mul hφC)
  have hpre : ContDiffAt ℝ 1
      (fun x : BianchiIMatterPhaseSpace ↦ -(1 / (γ * coordPhi x.1))) z :=
    ((contDiffAt_const (c := (1 : ℝ))).div ((contDiffAt_const (c := γ)).mul hφC) hγφ).neg
  refine contDiffAt_buildVecField (hdc := fun i ↦ ?_) (hdp := fun i ↦ ?_) ?_ ?_
    (contDiffAt_piMatterPhi z) contDiffAt_const
  · refine hpre.mul (ContDiffAt.sum fun m _ ↦ ?_)
    have hcoeff : ContDiffAt ℝ 1 (fun x : BianchiIMatterPhaseSpace ↦
        let c := fun k ↦ coordConn k x.1; let p := fun k ↦ coordArea k x.1
        let μ := fun k ↦ muBarB Δ (p 0) (p 1) (p 2) k
        if m = i then (1 / 2 : ℝ) * (Real.sin (μ m * c m) / μ m + c m * Real.cos (μ m * c m))
        else (p m / (2 * p i)) * (Real.sin (μ m * c m) / μ m - c m * Real.cos (μ m * c m))) z := by
      by_cases hm : m = i
      · subst hm; simp only [↓reduceIte]
        have harg := (hμ m).mul (contDiffAt_conn m z)
        have hs : ContDiffAt ℝ 1 (fun x : BianchiIMatterPhaseSpace ↦
            Real.sin (muBarB Δ (coordArea 0 x.1) (coordArea 1 x.1) (coordArea 2 x.1) m *
              coordConn m x.1) /
              muBarB Δ (coordArea 0 x.1) (coordArea 1 x.1) (coordArea 2 x.1) m) z :=
          harg.sin.div (hμ m) (muBarB_pos hΔ hp m).ne'
        have hc := (contDiffAt_conn m z).mul harg.cos
        exact (contDiffAt_const (c := (1 / 2 : ℝ))).mul (hs.add hc)
      · simp only [hm, ↓reduceIte]
        have harg := (hμ m).mul (contDiffAt_conn m z)
        have hs : ContDiffAt ℝ 1 (fun x : BianchiIMatterPhaseSpace ↦
            Real.sin (muBarB Δ (coordArea 0 x.1) (coordArea 1 x.1) (coordArea 2 x.1) m *
              coordConn m x.1) /
              muBarB Δ (coordArea 0 x.1) (coordArea 1 x.1) (coordArea 2 x.1) m) z :=
          harg.sin.div (hμ m) (muBarB_pos hΔ hp m).ne'
        have hc := (contDiffAt_conn m z).mul harg.cos
        have hp2 : 2 * coordArea i z.1 ≠ 0 := mul_ne_zero two_ne_zero (hp i).ne'
        exact ((contDiffAt_area m z).div
          ((contDiffAt_const (c := (2 : ℝ))).mul (contDiffAt_area i z)) hp2).mul (hs.sub hc)
    exact hcoeff.mul ((hsG.sub (hg m)).sub
      ((contDiffAt_const (c := (2 / (3 + 2 * ωBD)))).mul hS))
  · have hfac : ContDiffAt ℝ 1
        (fun x : BianchiIMatterPhaseSpace ↦ coordArea i x.1 / (coordPhi x.1 * γ)) z :=
      (contDiffAt_area i z).div (hφC.mul (contDiffAt_const (c := γ))) hφγ
    have hcos := ((hμ i).mul (contDiffAt_conn i z)).cos
    exact (hfac.mul hcos).mul ((hsG.sub (hg i)).sub
      ((contDiffAt_const (c := (2 / (3 + 2 * ωBD)))).mul hS))
  · exact (contDiffAt_const (c := (2 / (γ * (3 + 2 * ωBD))))).mul hS
  · have hquad := (((hg 0).mul (hg 1)).add ((hg 1).mul (hg 2))).add ((hg 0).mul (hg 2))
    have hpre2 : ContDiffAt ℝ 1
        (fun x : BianchiIMatterPhaseSpace ↦ -(1 / (γ ^ 2 * coordPhi x.1 ^ 2))) z :=
      ((contDiffAt_const (c := (1 : ℝ))).div
        ((contDiffAt_const (c := γ ^ 2)).mul (hφC.pow 2)) hγφ2).neg
    have hkin := (((contDiffAt_const (c := γ)).mul hπφC).mul hφC).pow 2 |>.div_const
      (3 + 2 * ωBD)
    exact hpre2.mul ((hquad.add hkin).sub ((hsG.pow 2).div_const (3 + 2 * ωBD)))

private lemma hamVecFieldA_eq_on_regularLocus {ωBD γ Δ : ℝ} (hΔ : 0 < Δ) (hγ : γ ≠ 0)
    (hβ : 3 + 2 * ωBD ≠ 0) {z : BianchiIMatterPhaseSpace} (hz : z ∈ regularLocus) :
    (bianchiIMatterSymplecticForm hγ).hamiltonianVectorField
      (effectiveHamiltonianA ωBD γ Δ) z = hamVecFieldA ωBD γ Δ z := by
  have hX := hamiltonianVectorField_effectiveHamiltonianA hΔ hγ hβ hz.1 hz.2
  have hB := buildVecField_coords (hamConnA ωBD γ Δ) (hamAreaA ωBD γ Δ)
    (hamPhiA ωBD γ Δ) (hamPiPhiA ωBD γ Δ) coordPiMatterPhi (fun _ ↦ 0) z
  dsimp only [hamConnA, hamAreaA, hamPhiA, hamPiPhiA] at hB
  dsimp only at hX
  exact bianchiIMatterPhaseSpace_ext (fun i ↦ (hX.1 i).trans (hB.1 i).symm)
    (fun i ↦ (hX.2.1 i).trans (hB.2.1 i).symm) (hX.2.2.1.trans hB.2.2.1.symm)
    (hX.2.2.2.1.trans hB.2.2.2.1.symm) (hX.2.2.2.2.1.trans hB.2.2.2.2.1.symm)
    (hX.2.2.2.2.2.trans hB.2.2.2.2.2.symm)

private lemma hamVecFieldB_eq_on_regularLocus {ωBD γ Δ : ℝ} (hΔ : 0 < Δ) (hγ : γ ≠ 0)
    (hβ : 3 + 2 * ωBD ≠ 0) {z : BianchiIMatterPhaseSpace} (hz : z ∈ regularLocus) :
    (bianchiIMatterSymplecticForm hγ).hamiltonianVectorField
      (effectiveHamiltonianB ωBD γ Δ) z = hamVecFieldB ωBD γ Δ z := by
  have hX := hamiltonianVectorField_effectiveHamiltonianB_components hΔ hγ hβ hz.1 hz.2
  have hc (i : Fin 3) := poissonBracket_conn_effectiveHamiltonianB hΔ hγ hβ hz.1 hz.2 i
  have ha (i : Fin 3) := poissonBracket_area_effectiveHamiltonianB hΔ hγ hβ hz.1 hz.2 i
  have hφ := poissonBracket_phi_effectiveHamiltonianB hΔ hγ hβ hz.1 hz.2
  have hπφ := poissonBracket_piPhi_effectiveHamiltonianB hΔ hγ hβ hz.1 hz.2
  have hB := buildVecField_coords (hamConnB ωBD γ Δ) (hamAreaB ωBD γ Δ)
    (hamPhiB ωBD γ Δ) (hamPiPhiB ωBD γ Δ) coordPiMatterPhi (fun _ ↦ 0) z
  dsimp only [hamConnB, hamAreaB, hamPhiB, hamPiPhiB] at hB
  dsimp only at hX hc ha hφ hπφ
  exact bianchiIMatterPhaseSpace_ext
    (fun i ↦ (hX.1 i).trans ((hc i).trans (hB.1 i).symm))
    (fun i ↦ (hX.2.1 i).trans ((ha i).trans (hB.2.1 i).symm))
    (hX.2.2.1.trans (hφ.trans hB.2.2.1.symm))
    (hX.2.2.2.1.trans (hπφ.trans hB.2.2.2.1.symm))
    (hX.2.2.2.2.1.trans hB.2.2.2.2.1.symm)
    (hX.2.2.2.2.2.trans hB.2.2.2.2.2.symm)

private lemma shrink_interval_mem_open {E : Type*} [TopologicalSpace E] {z : ℝ → E}
    {U : Set E} (hU : IsOpen U) {τ₀ ε₀ : ℝ} (hε₀ : 0 < ε₀) (hz₀ : z τ₀ ∈ U)
    (hzCont : ∀ τ ∈ Set.Ioo (τ₀ - ε₀) (τ₀ + ε₀), ContinuousAt z τ) :
    ∃ ε > 0, ε ≤ ε₀ ∧ ∀ τ ∈ Set.Ioo (τ₀ - ε) (τ₀ + ε), z τ ∈ U := by
  have hCont0 : ContinuousAt z τ₀ := hzCont τ₀ ⟨by linarith, by linarith⟩
  have hMem : z ⁻¹' U ∈ 𝓝 τ₀ := hCont0.preimage_mem_nhds (hU.mem_nhds hz₀)
  obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhds_iff.mp hMem
  refine ⟨min ε₀ δ, lt_min hε₀ hδ, min_le_left _ _, fun τ hτ ↦ hBall ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
  exact ⟨lt_of_lt_of_le (by linarith [hτ.2, min_le_right ε₀ δ]) le_rfl,
    by linarith [hτ.1, min_le_right ε₀ δ]⟩

/-- **Local ODE existence and singularity avoidance in `\bar{\mu}_A` (`Eqs. 4.6–4.9, 4.14, 4.17`)**:
starting from any regular on-shell initial datum `z₀` with nonzero `𝒢_I(z₀)`, there exists a local
integral curve `z` on `(τ₀ - ε, τ₀ + ε)` solving all five quantum Hamilton ODEs, conserving
`C_eff = 0`, `P_Φ`, and `𝒢_I`, and obeying `0 < (|𝒢_I(z₀)| √Δ)^(2/3) ≤ p_I(τ)` uniformly. -/
theorem exists_integralCurve_singularityAvoidanceA {ωBD γ Δ τ₀ : ℝ}
    (hΔ : 0 < Δ) (hγ : γ ≠ 0) (hβ : 3 + 2 * ωBD ≠ 0) {z₀ : BianchiIMatterPhaseSpace}
    (hφ : coordPhi z₀.1 ≠ 0) (hp : ∀ m, 0 < coordArea m z₀.1)
    (hH₀ : effectiveHamiltonianA ωBD γ Δ z₀ = 0)
    (hG : ∀ i, mathcalGA Δ (coordConn i z₀.1) (coordArea i z₀.1) ≠ 0) :
    ∃ (ε : ℝ) (z : ℝ → BianchiIMatterPhaseSpace), 0 < ε ∧ z τ₀ = z₀ ∧
      (∀ τ ∈ Set.Ioo (τ₀ - ε) (τ₀ + ε),
        HasDerivAt z ((bianchiIMatterSymplecticForm hγ).hamiltonianVectorField
          (effectiveHamiltonianA ωBD γ Δ) (z τ)) τ) ∧
      (∀ τ ∈ Set.Ioo (τ₀ - ε) (τ₀ + ε),
        effectiveHamiltonianA ωBD γ Δ (z τ) = 0 ∧
        coordPiMatterPhi (z τ) = coordPiMatterPhi z₀ ∧
        ∀ i, 0 < (|mathcalGA Δ (coordConn i z₀.1) (coordArea i z₀.1)| * Real.sqrt Δ) ^
            ((2 : ℝ) / 3) ∧
          (|mathcalGA Δ (coordConn i z₀.1) (coordArea i z₀.1)| * Real.sqrt Δ) ^
            ((2 : ℝ) / 3) ≤ coordArea i (z τ).1) := by
  have hz₀ : z₀ ∈ regularLocus := ⟨hφ, hp⟩
  have hCD : ContDiffAt ℝ 1
      ((bianchiIMatterSymplecticForm hγ).hamiltonianVectorField
        (effectiveHamiltonianA ωBD γ Δ)) z₀ := by
    refine (contDiffAt_hamVecFieldA (ωBD := ωBD) hΔ hγ hz₀).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_regularLocus.mem_nhds hz₀] with w hw
    exact hamVecFieldA_eq_on_regularLocus hΔ hγ hβ hw
  obtain ⟨z, hz0, ε₀, hε₀, hzDeriv⟩ :=
    hCD.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ τ₀
  obtain ⟨ε, hε, hεle, hReg⟩ := shrink_interval_mem_open isOpen_regularLocus hε₀
    (by rw [hz0]; exact hz₀) (fun τ hτ ↦ (hzDeriv τ hτ).continuousAt)
  let s := Set.Ioo (τ₀ - ε) (τ₀ + ε)
  have hτ₀s : τ₀ ∈ s := ⟨by linarith, by linarith⟩
  have hDerivS : ∀ τ ∈ s, HasDerivWithinAt z
      ((bianchiIMatterSymplecticForm hγ).hamiltonianVectorField
        (effectiveHamiltonianA ωBD γ Δ) (z τ)) s τ :=
    fun τ hτ ↦ (hzDeriv τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩).hasDerivWithinAt
  have hEoms := integralCurve_effectiveHamiltonianA_eoms hΔ hγ hβ isPreconnected_Ioo hDerivS hReg
  refine ⟨ε, z, hε, hz0, fun τ hτ ↦ hzDeriv τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩,
    fun τ hτ ↦ ?_⟩
  refine ⟨(hEoms.1 τ₀ hτ₀s τ hτ).trans (by rw [hz0]; exact hH₀),
    (hEoms.2.1 τ₀ hτ₀s τ hτ).trans (by rw [hz0]), fun i ↦ ?_⟩
  have hBd := area_pos_uniform_bound_along_integralCurve hΔ hγ hβ isPreconnected_Ioo hDerivS hReg
    i hτ₀s (by rw [hz0]; exact hG i)
  rw [hz0] at hBd
  exact ⟨hBd.1, hBd.2 τ hτ⟩

/-- **Local ODE existence and singularity avoidance in `\bar{\mu}_B` (`Eqs. 4.18–4.22`)**:
starting from any regular positive-scalar on-shell datum `z₀`, there exists a local integral curve
`z` on `(τ₀ - ε, τ₀ + ε)` solving all five quantum Hamilton ODEs, conserving `C_eff^B = 0` and
`P_Φ`, obeying `0 ≤ ρ_eff(τ) ≤ ρ_c`, and satisfying the uniform lower bound
`γ² Δ (coordPhi z₀.1 / 2) P_Φ(z₀)² / 6 ≤ p₀(τ) p₁(τ) p₂(τ)` (strictly positive when `P_Φ ≠ 0`). -/
theorem exists_integralCurve_singularityAvoidanceB {ωBD γ Δ τ₀ : ℝ}
    (hΔ : 0 < Δ) (hγ : γ ≠ 0) (hβ : 0 < 3 + 2 * ωBD) {z₀ : BianchiIMatterPhaseSpace}
    (hφ : 0 < coordPhi z₀.1) (hp : ∀ m, 0 < coordArea m z₀.1)
    (hH₀ : effectiveHamiltonianB ωBD γ Δ z₀ = 0) :
    ∃ (ε : ℝ) (z : ℝ → BianchiIMatterPhaseSpace), 0 < ε ∧ z τ₀ = z₀ ∧
      (∀ τ ∈ Set.Ioo (τ₀ - ε) (τ₀ + ε),
        HasDerivAt z ((bianchiIMatterSymplecticForm hγ).hamiltonianVectorField
          (effectiveHamiltonianB ωBD γ Δ) (z τ)) τ) ∧
      (∀ τ ∈ Set.Ioo (τ₀ - ε) (τ₀ + ε),
        effectiveHamiltonianB ωBD γ Δ (z τ) = 0 ∧
        coordPiMatterPhi (z τ) = coordPiMatterPhi z₀ ∧
        (let p := fun m ↦ coordArea m (z τ).1;
         let φ := coordPhi (z τ).1; let PΦ := coordPiMatterPhi (z τ);
         let φ' := (bianchiIMatterSymplecticForm hγ).poissonBracket
           (fun w : BianchiIMatterPhaseSpace ↦ coordPhi w.1)
           (effectiveHamiltonianB ωBD γ Δ) (z τ);
         let φdot := φ' / Real.sqrt (p 0 * p 1 * p 2);
         0 ≤ effectiveEnergyDensityB ωBD φ φdot PΦ p ∧
           effectiveEnergyDensityB ωBD φ φdot PΦ p ≤ criticalDensity γ Δ) ∧
        γ ^ 2 * Δ * (coordPhi z₀.1 / 2) * coordPiMatterPhi z₀ ^ 2 / 6 ≤
          coordArea 0 (z τ).1 * coordArea 1 (z τ).1 * coordArea 2 (z τ).1) := by
  have hz₀ : z₀ ∈ regularLocus := ⟨hφ.ne', hp⟩
  have hCD : ContDiffAt ℝ 1
      ((bianchiIMatterSymplecticForm hγ).hamiltonianVectorField
        (effectiveHamiltonianB ωBD γ Δ)) z₀ := by
    refine (contDiffAt_hamVecFieldB (ωBD := ωBD) hΔ hγ hz₀).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_regularLocus.mem_nhds hz₀] with w hw
    exact hamVecFieldB_eq_on_regularLocus hΔ hγ hβ.ne' hw
  obtain ⟨z, hz0, ε₀, hε₀, hzDeriv⟩ :=
    hCD.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ τ₀
  let φ₀ := coordPhi z₀.1 / 2
  have hφ₀Pos : 0 < φ₀ := by positivity
  let U : Set BianchiIMatterPhaseSpace :=
    {w | φ₀ < coordPhi w.1} ∩ ⋂ m : Fin 3, {w | 0 < coordArea m w.1}
  have hUOpen : IsOpen U :=
    (isOpen_lt continuous_const continuous_coordPhi1).inter
      (isOpen_iInter_of_finite fun m ↦ isOpen_lt continuous_const (continuous_coordArea1 m))
  have hz₀U : z τ₀ ∈ U := by
    rw [hz0]
    exact ⟨show φ₀ < coordPhi z₀.1 from by dsimp only [φ₀]; linarith, Set.mem_iInter.mpr hp⟩
  obtain ⟨ε, hε, hεle, hReg⟩ := shrink_interval_mem_open hUOpen hε₀ hz₀U
    (fun τ hτ ↦ (hzDeriv τ hτ).continuousAt)
  let s := Set.Ioo (τ₀ - ε) (τ₀ + ε)
  have hτ₀s : τ₀ ∈ s := ⟨by linarith, by linarith⟩
  have hDerivS : ∀ τ ∈ s, HasDerivWithinAt z
      ((bianchiIMatterSymplecticForm hγ).hamiltonianVectorField
        (effectiveHamiltonianB ωBD γ Δ) (z τ)) s τ :=
    fun τ hτ ↦ (hzDeriv τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩).hasDerivWithinAt
  refine ⟨ε, z, hε, hz0, fun τ hτ ↦ hzDeriv τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩,
    fun τ hτ ↦ ?_⟩
  have hRegArea : ∀ t ∈ s, ∀ m, 0 < coordArea m (z t).1 := fun t ht ↦
    Set.mem_iInter.mp (hReg t ht).2
  have hCons := integralCurve_effectiveHamiltonianB_conserved hΔ hγ hβ.ne' isPreconnected_Ioo
    hDerivS (fun t ht ↦ (hφ₀Pos.trans (hReg t ht).1).ne') hRegArea hτ₀s hτ
  have hVol := integralCurve_volume_lower_bound hΔ hγ hβ hφ₀Pos isPreconnected_Ioo hDerivS
    (fun t ht ↦ (hReg t ht).1.le) hRegArea hτ₀s hτ (by rw [hz0]; exact hH₀)
  rw [hz0] at hCons hVol
  have hDens := effectiveEnergyDensityB_mem_Icc hΔ hγ hβ (hφ₀Pos.trans (hReg τ hτ).1)
    (hRegArea τ hτ) (hCons.1.trans hH₀)
  exact ⟨hCons.1.trans hH₀, hCons.2, hDens, hVol⟩

/-! ### 3. Volume Turning-Point & Isotropic Bounce Characterization (`Sections 4 & 5`) -/

/-- Along any integral curve in the regular locus, the conformal derivative of the physical spatial
volume `V = p₀ p₁ p₂` satisfies `V' = 6 V^(3/2) H` (in both `μ̄_A` and `μ̄_B`). Thus `V'(τ) = 0`
precisely at `H(τ) = 0`. -/
theorem volume_hasDerivAt_iff_avgHubble {p : Fin 3 → ℝ → ℝ} {p' : Fin 3 → ℝ} {τ H : ℝ}
    (hpPos : ∀ m, 0 < p m τ) (hpDeriv : ∀ m, HasDerivAt (p m) (p' m) τ)
    (hH : (p' 0 / p 0 τ + p' 1 / p 1 τ + p' 2 / p 2 τ) /
        (6 * Real.sqrt (p 0 τ * p 1 τ * p 2 τ)) = H) :
    let V := p 0 τ * p 1 τ * p 2 τ;
    HasDerivAt (fun s ↦ p 0 s * p 1 s * p 2 s) (6 * V * Real.sqrt V * H) τ ∧
      (6 * V * Real.sqrt V * H = 0 ↔ H = 0) := by
  have hVPos : 0 < p 0 τ * p 1 τ * p 2 τ := mul_pos (mul_pos (hpPos 0) (hpPos 1)) (hpPos 2)
  have hSqrtPos : 0 < Real.sqrt (p 0 τ * p 1 τ * p 2 τ) := Real.sqrt_pos.mpr hVPos
  have hDeriv := ((hpDeriv 0).mul (hpDeriv 1)).mul (hpDeriv 2)
  dsimp only [Pi.mul_apply] at hDeriv
  have hEq : (p' 0 * p 1 τ + p 0 τ * p' 1) * p 2 τ + p 0 τ * p 1 τ * p' 2 =
      6 * (p 0 τ * p 1 τ * p 2 τ) * Real.sqrt (p 0 τ * p 1 τ * p 2 τ) * H := by
    rw [← hH]
    have h6 : 6 * Real.sqrt (p 0 τ * p 1 τ * p 2 τ) ≠ 0 := by positivity
    calc (p' 0 * p 1 τ + p 0 τ * p' 1) * p 2 τ + p 0 τ * p 1 τ * p' 2
        = (p 0 τ * p 1 τ * p 2 τ) * (p' 0 / p 0 τ + p' 1 / p 1 τ + p' 2 / p 2 τ) := by
          field_simp [(hpPos 0).ne', (hpPos 1).ne', (hpPos 2).ne']
      _ = 6 * (p 0 τ * p 1 τ * p 2 τ) * Real.sqrt (p 0 τ * p 1 τ * p 2 τ) *
            ((p' 0 / p 0 τ + p' 1 / p 1 τ + p' 2 / p 2 τ) /
              (6 * Real.sqrt (p 0 τ * p 1 τ * p 2 τ))) := by
          field_simp [h6]
  rw [hEq] at hDeriv
  refine ⟨hDeriv, ⟨fun h0 ↦ (mul_eq_zero.mp h0).resolve_left (by positivity),
    fun h0 ↦ by rw [h0, mul_zero]⟩⟩

/-- **Isotropic LQC bounce density theorem**: along any isotropic LQC trajectory (`φ = 1`, `φ' = 0`,
`μ̄_I c̃_I = θ`) with nonzero matter momentum `P_Φ ≠ 0`, `H = 0` holds if and only if
`ρ = ρ_c`. -/
theorem lqc_bounce_iff_density_eq_critical {ωBD γ Δ θ : ℝ} (hΔ : 0 < Δ) (hγ : γ ≠ 0)
    (hβ : 3 + 2 * ωBD ≠ 0) {z : BianchiIMatterPhaseSpace} (hp : ∀ m, 0 < coordArea m z.1)
    (hφ : coordPhi z.1 = 1)
    (hφdot : (bianchiIMatterSymplecticForm hγ).poissonBracket
      (fun w : BianchiIMatterPhaseSpace ↦ coordPhi w.1) (effectiveHamiltonianB ωBD γ Δ) z = 0)
    (hH : effectiveHamiltonianB ωBD γ Δ z = 0)
    (hIso : ∀ i, muBarB Δ (coordArea 0 z.1) (coordArea 1 z.1) (coordArea 2 z.1) i *
      coordConn i z.1 = θ)
    (hP : coordPiMatterPhi z ≠ 0) :
    let c := fun m ↦ coordConn m z.1; let p := fun m ↦ coordArea m z.1;
    let ρ := coordPiMatterPhi z ^ 2 / (2 * p 0 * p 1 * p 2);
    avgHubbleB γ Δ 1 0 c p = 0 ↔ ρ = criticalDensity γ Δ := by
  intro c p ρ
  have hFr := modifiedFriedmannB_lqc_isotropic_eq hΔ hγ hβ hp hφ hφdot hH hIso
  change avgHubbleB γ Δ 1 0 c p ^ 2 = (1 / 3 : ℝ) * ρ * (1 - ρ / criticalDensity γ Δ) at hFr
  have hp0 := hp 0; have hp1 := hp 1; have hp2 := hp 2
  have hρPos : 0 < ρ := by dsimp only [ρ]; positivity
  have hρcPos : 0 < criticalDensity γ Δ := criticalDensity_pos hγ hΔ
  rw [← sq_eq_zero_iff (a := avgHubbleB γ Δ 1 0 c p), hFr]
  constructor
  · intro h0
    rcases mul_eq_zero.mp h0 with hL | hR
    · linarith
    · have h1 : ρ / criticalDensity γ Δ = 1 := by linarith
      exact (div_eq_one_iff_eq hρcPos.ne').mp h1
  · intro hEq; rw [hEq, div_self hρcPos.ne', sub_self, mul_zero]

/-! ### 4. Section V On-Shell Constraint Solvers and Initial Conditions `(a)–(d)` -/

private noncomputable def makePhasePoint (c p : Fin 3 → ℝ) (φ πφ Φ PΦ : ℝ) :
    BianchiIMatterPhaseSpace :=
  (((WithLp.toLp 2 c, ∑ i : Fin 3, p i • EuclideanSpace.proj i),
    (φ, πφ • ContinuousLinearMap.id ℝ ℝ)), (Φ, PΦ • ContinuousLinearMap.id ℝ ℝ))

private lemma makePhasePoint_coords (c p : Fin 3 → ℝ) (φ πφ Φ PΦ : ℝ) :
    (∀ i, coordConn i (makePhasePoint c p φ πφ Φ PΦ).1 = c i) ∧
    (∀ i, coordArea i (makePhasePoint c p φ πφ Φ PΦ).1 = p i) ∧
    coordPhi (makePhasePoint c p φ πφ Φ PΦ).1 = φ ∧
    coordPiPhi (makePhasePoint c p φ πφ Φ PΦ).1 = πφ ∧
    coordMatterPhi (makePhasePoint c p φ πφ Φ PΦ) = Φ ∧
    coordPiMatterPhi (makePhasePoint c p φ πφ Φ PΦ) = PΦ := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_, ?_, ?_, ?_⟩
  · simp [makePhasePoint, coordConn_apply]
  · simp [makePhasePoint, coordArea_apply, EuclideanSpace.basisFun_apply]
  · simp [makePhasePoint, coordPhi_apply]
  · simp [makePhasePoint, coordPiPhi_apply]
  · simp [makePhasePoint, coordMatterPhi_apply]
  · simp [makePhasePoint, coordPiMatterPhi_apply]

/-- General on-shell constraint solver in the `\bar{\mu}_A` scheme: for any `c₀, c₁, p > 0, φ ≠ 0,
\dot{\phi}, P_\Phi` with `G₀ + G₁ ≠ 0` and required `G₂` within the polymerization amplitude
`p₂^(3/2) / √Δ`, there exists `z` solving `C_{\rm eff} = 0` and matching `\dot{\phi}` exactly. -/
theorem exists_onShell_muA {ωBD γ Δ c₀ c₁ φ φdot PΦ : ℝ} (hΔ : 0 < Δ) (hγ : γ ≠ 0)
    (hβ : 3 + 2 * ωBD ≠ 0) (hφ : φ ≠ 0) {p : Fin 3 → ℝ} (hp : ∀ m, 0 < p m)
    (hGsum : polyTermA Δ c₀ (p 0) + polyTermA Δ c₁ (p 1) ≠ 0)
    (hAmp : |((γ ^ 2 * (3 + 2 * ωBD) / 4) * (p 0 * p 1 * p 2) * φdot ^ 2 +
        (γ ^ 2 * φ / 2) * PΦ ^ 2 - polyTermA Δ c₀ (p 0) * polyTermA Δ c₁ (p 1)) /
        (polyTermA Δ c₀ (p 0) + polyTermA Δ c₁ (p 1))| ≤
      p 2 ^ ((3 : ℝ) / 2) / Real.sqrt Δ) :
    ∃ z : BianchiIMatterPhaseSpace,
      coordConn 0 z.1 = c₀ ∧ coordConn 1 z.1 = c₁ ∧
      (∀ m, coordArea m z.1 = p m) ∧ coordPhi z.1 = φ ∧ coordPiMatterPhi z = PΦ ∧
      (bianchiIMatterSymplecticForm hγ).poissonBracket
          (fun w : BianchiIMatterPhaseSpace ↦ coordPhi w.1)
          (effectiveHamiltonianA ωBD γ Δ) z /
        Real.sqrt (p 0 * p 1 * p 2) = φdot ∧
      effectiveHamiltonianA ωBD γ Δ z = 0 := by
  let g0 := polyTermA Δ c₀ (p 0); let g1 := polyTermA Δ c₁ (p 1)
  let target := ((γ ^ 2 * (3 + 2 * ωBD) / 4) * (p 0 * p 1 * p 2) * φdot ^ 2 +
    (γ ^ 2 * φ / 2) * PΦ ^ 2 - g0 * g1) / (g0 + g1)
  let M2 := p 2 ^ ((3 : ℝ) / 2) / Real.sqrt Δ
  have hM2 : 0 < M2 := div_pos (Real.rpow_pos_of_pos (hp 2) _) (Real.sqrt_pos.mpr hΔ)
  have hRatio : target / M2 ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp <| by
    rw [abs_div, abs_of_pos hM2]; exact (div_le_one hM2).mpr hAmp
  obtain ⟨θ2, -, hSin2⟩ := intermediate_value_Icc (by linarith [Real.pi_pos] :
      -(Real.pi / 2) ≤ Real.pi / 2) Real.continuous_sin.continuousOn
    (by rw [Real.sin_neg, Real.sin_pi_div_two]; exact hRatio)
  let μ2 := muBarA Δ (p 2)
  have hμ2 : 0 < μ2 := muBarA_pos hΔ (hp 2)
  let c : Fin 3 → ℝ := ![c₀, c₁, θ2 / μ2]
  let S := (γ * (3 + 2 * ωBD) / 2) * Real.sqrt (p 0 * p 1 * p 2) * φdot
  let πφ := (S - (g0 + g1 + target)) / (γ * φ)
  let z := makePhasePoint c p φ πφ 0 PΦ
  have hCoords := makePhasePoint_coords c p φ πφ 0 PΦ
  have hProdPos : 0 < p 0 * p 1 * p 2 := mul_pos (mul_pos (hp 0) (hp 1)) (hp 2)
  have hc0 : c 0 = c₀ := rfl; have hc1 : c 1 = c₁ := rfl
  have hg2 : polyTermA Δ (c 2) (p 2) = target := by
    rw [polyTermA_eq_rpow hΔ (c 2) (hp 2)]
    change M2 * Real.sin (μ2 * (θ2 / μ2)) = target
    rw [mul_div_cancel₀ _ hμ2.ne', hSin2, mul_div_cancel₀ _ hM2.ne']
  have hS : polyTermA Δ (coordConn 0 z.1) (coordArea 0 z.1) +
      polyTermA Δ (coordConn 1 z.1) (coordArea 1 z.1) +
      polyTermA Δ (coordConn 2 z.1) (coordArea 2 z.1) +
      γ * coordPiPhi z.1 * coordPhi z.1 = S := by
    rw [hCoords.1 0, hCoords.1 1, hCoords.1 2, hCoords.2.1 0, hCoords.2.1 1, hCoords.2.1 2,
      hCoords.2.2.1, hCoords.2.2.2.1, hc0, hc1, hg2]
    change g0 + g1 + target + γ * πφ * φ = S
    dsimp only [πφ]; field_simp [hγ, hφ]; ring
  refine ⟨z, hCoords.1 0, hCoords.1 1, hCoords.2.1, hCoords.2.2.1, hCoords.2.2.2.2.2, ?_, ?_⟩
  · have hPB := poissonBracket_phi_effectiveHamiltonianA (ωBD := ωBD) (γ := γ) (Δ := Δ)
      hΔ hγ hβ (by rw [hCoords.2.2.1]; exact hφ) (fun m ↦ by rw [hCoords.2.1 m]; exact hp m)
    dsimp only at hPB; rw [hPB, hS]; dsimp only [S]
    field_simp [hγ, hβ, (Real.sqrt_pos.mpr hProdPos).ne']
  · rw [effectiveHamiltonianA_def, hS, hCoords.1 0, hCoords.1 1, hCoords.1 2,
      hCoords.2.1 0, hCoords.2.1 1, hCoords.2.1 2, hCoords.2.2.1, hCoords.2.2.2.2.2, hc0, hc1, hg2]
    change -(1 / (γ ^ 2 * φ)) * (g0 * g1 + g1 * target + g0 * target) +
      1 / ((3 + 2 * ωBD) * γ ^ 2 * φ) * S ^ 2 + PΦ ^ 2 / 2 = 0
    have hSqrtSq : Real.sqrt (p 0 * p 1 * p 2) ^ 2 = p 0 * p 1 * p 2 :=
      Real.sq_sqrt hProdPos.le
    have hMain : -(1 / (γ ^ 2 * φ)) * (g0 * g1 + g1 * target + g0 * target) +
        1 / ((3 + 2 * ωBD) * γ ^ 2 * φ) * S ^ 2 + PΦ ^ 2 / 2 =
        -(1 / (γ ^ 2 * φ)) * (g0 * g1 + (g0 + g1) * target) +
          (3 + 2 * ωBD) / (4 * φ) * (Real.sqrt (p 0 * p 1 * p 2) ^ 2) * φdot ^ 2 + PΦ ^ 2 / 2 := by
      dsimp only [S]; field_simp [hγ, hβ, hφ]; ring
    rw [hMain, hSqrtSq]
    dsimp only [target]
    rw [mul_div_cancel₀ _ hGsum]
    field_simp [hγ, hφ]; ring

/-- General on-shell constraint solver in the `\bar{\mu}_B` scheme: for any `c₀, c₁, p > 0, φ ≠ 0,
\dot{\phi}, P_\Phi` with `G₀ + G₁ ≠ 0` and required `G₂` within `√(p₀ p₁ p₂ / Δ)`, there exists `z`
solving `C_{\rm eff}^B = 0` and matching `\dot{\phi}` exactly. -/
theorem exists_onShell_muB {ωBD γ Δ c₀ c₁ φ φdot PΦ : ℝ} (hΔ : 0 < Δ) (hγ : γ ≠ 0)
    (hβ : 3 + 2 * ωBD ≠ 0) (hφ : φ ≠ 0) {p : Fin 3 → ℝ} (hp : ∀ m, 0 < p m)
    (hGsum : polyTermB Δ ![c₀, c₁, 0] p 0 + polyTermB Δ ![c₀, c₁, 0] p 1 ≠ 0)
    (hAmp : |((γ ^ 2 * (3 + 2 * ωBD) / 4) * (p 0 * p 1 * p 2) * φdot ^ 2 +
        (γ ^ 2 * φ / 2) * PΦ ^ 2 -
        polyTermB Δ ![c₀, c₁, 0] p 0 * polyTermB Δ ![c₀, c₁, 0] p 1) /
        (polyTermB Δ ![c₀, c₁, 0] p 0 + polyTermB Δ ![c₀, c₁, 0] p 1)| ≤
      Real.sqrt (p 0 * p 1 * p 2 / Δ)) :
    ∃ z : BianchiIMatterPhaseSpace,
      coordConn 0 z.1 = c₀ ∧ coordConn 1 z.1 = c₁ ∧
      (∀ m, coordArea m z.1 = p m) ∧ coordPhi z.1 = φ ∧ coordPiMatterPhi z = PΦ ∧
      (bianchiIMatterSymplecticForm hγ).poissonBracket
          (fun w : BianchiIMatterPhaseSpace ↦ coordPhi w.1)
          (effectiveHamiltonianB ωBD γ Δ) z /
        Real.sqrt (p 0 * p 1 * p 2) = φdot ∧
      effectiveHamiltonianB ωBD γ Δ z = 0 := by
  let g0 := polyTermB Δ ![c₀, c₁, 0] p 0; let g1 := polyTermB Δ ![c₀, c₁, 0] p 1
  let target := ((γ ^ 2 * (3 + 2 * ωBD) / 4) * (p 0 * p 1 * p 2) * φdot ^ 2 +
    (γ ^ 2 * φ / 2) * PΦ ^ 2 - g0 * g1) / (g0 + g1)
  have hProdPos : 0 < p 0 * p 1 * p 2 := mul_pos (mul_pos (hp 0) (hp 1)) (hp 2)
  let M2 := Real.sqrt (p 0 * p 1 * p 2 / Δ)
  have hM2 : 0 < M2 := Real.sqrt_pos.mpr (div_pos hProdPos hΔ)
  have hRatio : target / M2 ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp <| by
    rw [abs_div, abs_of_pos hM2]; exact (div_le_one hM2).mpr hAmp
  obtain ⟨θ2, -, hSin2⟩ := intermediate_value_Icc (by linarith [Real.pi_pos] :
      -(Real.pi / 2) ≤ Real.pi / 2) Real.continuous_sin.continuousOn
    (by rw [Real.sin_neg, Real.sin_pi_div_two]; exact hRatio)
  let μ2 := muBarB Δ (p 0) (p 1) (p 2) 2
  have hμ2 : 0 < μ2 := muBarB_pos hΔ hp 2
  let c : Fin 3 → ℝ := ![c₀, c₁, θ2 / μ2]
  let S := (γ * (3 + 2 * ωBD) / 2) * Real.sqrt (p 0 * p 1 * p 2) * φdot
  let πφ := (S - (g0 + g1 + target)) / (γ * φ)
  let z := makePhasePoint c p φ πφ 0 PΦ
  have hCoords := makePhasePoint_coords c p φ πφ 0 PΦ
  have hg0 : polyTermB Δ c p 0 = g0 := by simp [polyTermB_def, c, g0]
  have hg1 : polyTermB Δ c p 1 = g1 := by simp [polyTermB_def, c, g1]
  have hg2 : polyTermB Δ c p 2 = target := by
    rw [polyTermB_eq_sqrt_mul_sin hΔ hp 2]
    change M2 * Real.sin (μ2 * (θ2 / μ2)) = target
    rw [mul_div_cancel₀ _ hμ2.ne', hSin2, mul_div_cancel₀ _ hM2.ne']
  have hS : polyTermB Δ (fun m ↦ coordConn m z.1) (fun m ↦ coordArea m z.1) 0 +
      polyTermB Δ (fun m ↦ coordConn m z.1) (fun m ↦ coordArea m z.1) 1 +
      polyTermB Δ (fun m ↦ coordConn m z.1) (fun m ↦ coordArea m z.1) 2 +
      γ * coordPiPhi z.1 * coordPhi z.1 = S := by
    have hcon : (fun m ↦ coordConn m z.1) = c := funext hCoords.1
    have har : (fun m ↦ coordArea m z.1) = p := funext hCoords.2.1
    rw [hcon, har, hg0, hg1, hg2, hCoords.2.2.1, hCoords.2.2.2.1]
    dsimp only [πφ]; field_simp [hγ, hφ]; ring
  refine ⟨z, hCoords.1 0, hCoords.1 1, hCoords.2.1, hCoords.2.2.1, hCoords.2.2.2.2.2, ?_, ?_⟩
  · have hPB := poissonBracket_phi_effectiveHamiltonianB (ωBD := ωBD) (γ := γ) (Δ := Δ)
      hΔ hγ hβ (by rw [hCoords.2.2.1]; exact hφ) (fun m ↦ by rw [hCoords.2.1 m]; exact hp m)
    dsimp only at hPB; rw [hPB, hS]; dsimp only [S]
    field_simp [hγ, hβ, (Real.sqrt_pos.mpr hProdPos).ne']
  · rw [effectiveHamiltonianB_def, hS]
    have hcon : (fun m ↦ coordConn m z.1) = c := funext hCoords.1
    have har : (fun m ↦ coordArea m z.1) = p := funext hCoords.2.1
    rw [hcon, har, hg0, hg1, hg2, hCoords.2.2.1, hCoords.2.2.2.2.2]
    have hSqrtSq : Real.sqrt (p 0 * p 1 * p 2) ^ 2 = p 0 * p 1 * p 2 :=
      Real.sq_sqrt hProdPos.le
    have hMain : -(1 / (γ ^ 2 * φ)) * (g0 * g1 + g1 * target + g0 * target) +
        1 / ((3 + 2 * ωBD) * γ ^ 2 * φ) * S ^ 2 + PΦ ^ 2 / 2 =
        -(1 / (γ ^ 2 * φ)) * (g0 * g1 + (g0 + g1) * target) +
          (3 + 2 * ωBD) / (4 * φ) * (Real.sqrt (p 0 * p 1 * p 2) ^ 2) * φdot ^ 2 + PΦ ^ 2 / 2 := by
      dsimp only [S]; field_simp [hγ, hβ, hφ]; ring
    rw [hMain, hSqrtSq]
    dsimp only [target]
    rw [mul_div_cancel₀ _ hGsum]
    field_simp [hγ, hφ]; ring

private lemma polyTerm_neg_bounds {μ x p : ℝ} (hμ : 0 < μ) (hp : 0 < p) (hx : 0 ≤ x)
    (hxpi : μ * x ≤ Real.pi / 2) :
    -(p * x) ≤ p * (Real.sin (μ * (-x)) / μ) ∧
      p * (Real.sin (μ * (-x)) / μ) ≤ -(p * x / 2) := by
  have harg : 0 ≤ μ * x := mul_nonneg hμ.le hx
  have h1 : Real.sin (μ * x) ≤ μ * x := Real.sin_le harg
  have h2 : (μ * x) / 2 ≤ Real.sin (μ * x) := by
    have hPi := Real.pi_lt_four
    have hmul := Real.mul_le_sin harg hxpi
    have hfrac : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
      rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith
    nlinarith [mul_le_mul_of_nonneg_right hfrac harg]
  rw [mul_neg, Real.sin_neg]
  have hdiv1 : -(μ * x) / μ ≤ -Real.sin (μ * x) / μ := by gcongr
  have hdiv2 : -Real.sin (μ * x) / μ ≤ -(μ * x / 2) / μ := by gcongr
  have hc1 : p * (-(μ * x) / μ) = -(p * x) := by field_simp [hμ.ne']
  have hc2 : p * (-(μ * x / 2) / μ) = -(p * x / 2) := by field_simp [hμ.ne']
  exact ⟨by rw [← hc1]; gcongr, by rw [← hc2]; gcongr⟩

private lemma secV_polyTermA_bounds {Δ : ℝ} (hΔ : 0 < Δ) (hΔle : Δ ≤ 36) :
    let p : Fin 3 → ℝ := ![1000, 2000, 3000];
    let g0 := polyTermA Δ (-(13 / 100 : ℝ)) (p 0);
    let g1 := polyTermA Δ (-(12 / 100 : ℝ)) (p 1);
    -130 ≤ g0 ∧ g0 ≤ -65 ∧ -240 ≤ g1 ∧ g1 ≤ -120 ∧
      27000 ≤ p 2 ^ ((3 : ℝ) / 2) / Real.sqrt Δ := by
  intro p g0 g1
  have hPi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hb0 := polyTerm_neg_bounds (muBarA_pos hΔ (by norm_num : (0 : ℝ) < 1000))
    (by norm_num : (0 : ℝ) < 1000) (by norm_num : (0 : ℝ) ≤ 13 / 100) (by
      have hmu : muBarA Δ 1000 ≤ 1 := by
        rw [muBarA_def]
        exact Real.sqrt_le_one.mpr ((div_le_one (by norm_num)).mpr (by linarith))
      nlinarith)
  have hb1 := polyTerm_neg_bounds (muBarA_pos hΔ (by norm_num : (0 : ℝ) < 2000))
    (by norm_num : (0 : ℝ) < 2000) (by norm_num : (0 : ℝ) ≤ 12 / 100) (by
      have hmu : muBarA Δ 2000 ≤ 1 := by
        rw [muBarA_def]
        exact Real.sqrt_le_one.mpr ((div_le_one (by norm_num)).mpr (by linarith))
      nlinarith)
  have hM2 : 27000 ≤ p 2 ^ ((3 : ℝ) / 2) / Real.sqrt Δ := by
    change 27000 ≤ (3000 : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt Δ
    have hnum : (162000 : ℝ) ≤ (3000 : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
        Real.rpow_one, ← Real.sqrt_eq_rpow]
      have : (54 : ℝ) ≤ Real.sqrt 3000 := (Real.le_sqrt' (by norm_num)).mpr (by norm_num)
      linarith
    have hsqrt_pos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ
    have hsqrt_le : Real.sqrt Δ ≤ 6 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    calc (27000 : ℝ) = 162000 / 6 := by norm_num
      _ ≤ (3000 : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt Δ :=
          div_le_div₀ (by positivity) hnum hsqrt_pos hsqrt_le
  change -130 ≤ polyTermA Δ (-(13 / 100 : ℝ)) 1000 ∧
    polyTermA Δ (-(13 / 100 : ℝ)) 1000 ≤ -65 ∧
    -240 ≤ polyTermA Δ (-(12 / 100 : ℝ)) 2000 ∧
    polyTermA Δ (-(12 / 100 : ℝ)) 2000 ≤ -120 ∧ _
  rw [polyTermA_def, polyTermA_def]
  exact ⟨by linarith [hb0.1], by linarith [hb0.2], by linarith [hb1.1], by linarith [hb1.2], hM2⟩

private lemma secV_polyTermB_bounds {Δ : ℝ} (hΔ : 0 < Δ) (hΔle : Δ ≤ 36) :
    let p : Fin 3 → ℝ := ![1000, 2000, 3000];
    let c : Fin 3 → ℝ := ![-(13 / 100 : ℝ), -(12 / 100 : ℝ), 0];
    let g0 := polyTermB Δ c p 0; let g1 := polyTermB Δ c p 1;
    -130 ≤ g0 ∧ g0 ≤ -65 ∧ -240 ≤ g1 ∧ g1 ≤ -120 ∧
      12800 ≤ Real.sqrt (p 0 * p 1 * p 2 / Δ) := by
  intro p c g0 g1
  have hp : ∀ m, 0 < p m := fun m ↦ by fin_cases m <;> norm_num [p]
  have hPi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hV_lo : (12800 : ℝ) ≤ Real.sqrt (p 0 * p 1 * p 2 / Δ) := by
    rw [show (p 0 * p 1 * p 2 / Δ : ℝ) = 6000000000 / Δ by norm_num [p]]
    exact (Real.le_sqrt' (by norm_num)).mpr ((le_div_iff₀ hΔ).mpr (by nlinarith))
  have hb0 := polyTerm_neg_bounds (muBarB_pos hΔ hp 0) (hp 0)
    (by norm_num : (0 : ℝ) ≤ 13 / 100) (by
      have hle : muBarB Δ (p 0) (p 1) (p 2) 0 ≤ 1 := by
        rw [muBarB_zero]
        exact Real.sqrt_le_one.mpr ((div_le_one (by norm_num [p])).mpr (by norm_num [p]; linarith))
      nlinarith)
  have hb1 := polyTerm_neg_bounds (muBarB_pos hΔ hp 1) (hp 1)
    (by norm_num : (0 : ℝ) ≤ 12 / 100) (by
      have hle : muBarB Δ (p 0) (p 1) (p 2) 1 ≤ 1 := by
        rw [muBarB_one]
        exact Real.sqrt_le_one.mpr ((div_le_one (by norm_num [p])).mpr (by norm_num [p]; linarith))
      nlinarith)
  change -130 ≤ polyTermB Δ c p 0 ∧ polyTermB Δ c p 0 ≤ -65 ∧
    -240 ≤ polyTermB Δ c p 1 ∧ polyTermB Δ c p 1 ≤ -120 ∧ _
  rw [polyTermB_def, polyTermB_def]
  change -130 ≤ 1000 * (Real.sin (muBarB Δ (p 0) (p 1) (p 2) 0 * -(13 / 100)) / _) ∧
    1000 * (Real.sin (muBarB Δ (p 0) (p 1) (p 2) 0 * -(13 / 100)) / _) ≤ -65 ∧
    -240 ≤ 2000 * (Real.sin (muBarB Δ (p 0) (p 1) (p 2) 1 * -(12 / 100)) / _) ∧
    2000 * (Real.sin (muBarB Δ (p 0) (p 1) (p 2) 1 * -(12 / 100)) / _) ≤ -120 ∧ _
  have hp0 : p 0 = 1000 := rfl; have hp1 : p 1 = 2000 := rfl
  simp only [hp0, hp1] at hb0 hb1 ⊢
  exact ⟨by linarith [hb0.1], by linarith [hb0.2], by linarith [hb1.1], by linarith [hb1.2], hV_lo⟩

/-- **Section V on-shell initial data `(a)–(d)` in `\bar{\mu}_A`**:
for any `0 < Δ ≤ 36` and `γ ≠ 0` with `|γ| ≤ 1` (covering both unit parameters `γ = Δ = 1` and
standard LQC values `γ ≈ 0.2375, Δ = 4π√3 γ`), all four initial-condition regimes (`LQC (1, 0)`,
`BDT (1.5, 0)`, `BDT (1, +5.5e-5)`, `BDT (1, -5.5e-5)` with `ω = 2×10⁵`) at `c₀ = -0.13`,
`c₁ = -0.12`, `p = (1000, 2000, 3000)`, `P_Φ = 0` admit exact on-shell phase-space points; whenever
`1/5 ≤ |γ|`, all three invariants `𝒢_I` are nonzero, launching local nonsingular ODE integral curves
via `exists_integralCurve_singularityAvoidanceA`. -/
theorem sectionV_initial_conditions_muA {γ Δ : ℝ} (hΔ : 0 < Δ) (hΔle : Δ ≤ 36)
    (hγ : γ ≠ 0) (hγhi : |γ| ≤ 1) :
    let p : Fin 3 → ℝ := ![1000, 2000, 3000];
    let cases : Fin 4 → ℝ × ℝ × ℝ :=
      ![(200000, 1, 0), (200000, 3 / 2, 0),
        (200000, 1, 11 / 200000), (200000, 1, -(11 / 200000))];
    ∀ k : Fin 4, ∃ z : BianchiIMatterPhaseSpace,
      coordConn 0 z.1 = -(13 / 100 : ℝ) ∧ coordConn 1 z.1 = -(12 / 100 : ℝ) ∧
      (∀ m, coordArea m z.1 = p m) ∧
      coordPhi z.1 = (cases k).2.1 ∧ coordPiMatterPhi z = 0 ∧
      (bianchiIMatterSymplecticForm hγ).poissonBracket
          (fun w : BianchiIMatterPhaseSpace ↦ coordPhi w.1)
          (effectiveHamiltonianA (cases k).1 γ Δ) z /
        Real.sqrt (p 0 * p 1 * p 2) = (cases k).2.2 ∧
      effectiveHamiltonianA (cases k).1 γ Δ z = 0 ∧
      ((1 / 5 : ℝ) ≤ |γ| →
        ∀ i : Fin 3, mathcalGA Δ (coordConn i z.1) (coordArea i z.1) ≠ 0) := by
  intro p cases k
  have hp : ∀ m, 0 < p m := fun m ↦ by fin_cases m <;> norm_num [p]
  have hB := secV_polyTermA_bounds hΔ hΔle
  dsimp only [p] at hB
  rcases hB with ⟨hg0_lo, hg0_hi, hg1_lo, hg1_hi, hM2⟩
  set g0 := polyTermA Δ (-(13 / 100 : ℝ)) (p 0)
  set g1 := polyTermA Δ (-(12 / 100 : ℝ)) (p 1)
  have hGsum_lt : g0 + g1 ≤ -185 := by linarith
  have hGsum_gt : -370 ≤ g0 + g1 := by linarith
  have hGprod_lo : 7800 ≤ g0 * g1 := by nlinarith
  have hGprod_hi : g0 * g1 ≤ 31200 := by nlinarith
  have hγsq : γ ^ 2 ≤ 1 := by
    rw [← sq_abs γ]
    nlinarith [abs_nonneg γ]
  have hAmp_aux : ∀ φdot : ℝ, φdot ^ 2 ≤ (11 / 200000 : ℝ) ^ 2 →
      |((γ ^ 2 * (3 + 2 * (200000 : ℝ)) / 4) * (p 0 * p 1 * p 2) * φdot ^ 2 +
        (γ ^ 2 * (cases k).2.1 / 2) * 0 ^ 2 - g0 * g1) / (g0 + g1)| ≤
      p 2 ^ ((3 : ℝ) / 2) / Real.sqrt Δ := by
    intro φdot hφsq
    have hnum_abs : |((γ ^ 2 * (3 + 2 * (200000 : ℝ)) / 4) * (p 0 * p 1 * p 2) * φdot ^ 2 +
        (γ ^ 2 * (cases k).2.1 / 2) * 0 ^ 2 - g0 * g1)| ≤ 1850000 := by
      have hProd : (p 0 * p 1 * p 2 : ℝ) = 6000000000 := by norm_num [p]
      rw [hProd, abs_le]
      have h1 : (0 : ℝ) ≤ (γ ^ 2 * (3 + 2 * (200000 : ℝ)) / 4) * 6000000000 * φdot ^ 2 := by
        positivity
      have h2 : (γ ^ 2 * (3 + 2 * (200000 : ℝ)) / 4) * 6000000000 * φdot ^ 2 ≤
          ((1 : ℝ) * (3 + 2 * (200000 : ℝ)) / 4) * 6000000000 * (11 / 200000 : ℝ) ^ 2 := by
        gcongr
      constructor <;> linarith
    rw [abs_div]
    have hden_abs : (185 : ℝ) ≤ |g0 + g1| := by rw [abs_of_neg (by linarith)]; linarith
    calc |((γ ^ 2 * (3 + 2 * (200000 : ℝ)) / 4) * (p 0 * p 1 * p 2) * φdot ^ 2 +
            (γ ^ 2 * (cases k).2.1 / 2) * 0 ^ 2 - g0 * g1)| / |g0 + g1|
        ≤ 1850000 / 185 := div_le_div₀ (by norm_num) hnum_abs (by norm_num) hden_abs
      _ ≤ p 2 ^ ((3 : ℝ) / 2) / Real.sqrt Δ := by linarith
  have hβ : 3 + 2 * (cases k).1 ≠ 0 := by fin_cases k <;> norm_num [cases]
  have hφ : (cases k).2.1 ≠ 0 := by fin_cases k <;> norm_num [cases]
  have hω : (cases k).1 = 200000 := by fin_cases k <;> rfl
  have hφdot : (cases k).2.2 ^ 2 ≤ (11 / 200000 : ℝ) ^ 2 := by fin_cases k <;> norm_num [cases]
  obtain ⟨z, hc0, hc1, hpEq, hφEq, hPΦ, hVel, hHam⟩ :=
    exists_onShell_muA hΔ hγ hβ hφ hp (by linarith : g0 + g1 ≠ 0)
      (by rw [hω]; exact hAmp_aux _ hφdot)
  refine ⟨z, hc0, hc1, hpEq, hφEq, hPΦ, hVel, hHam, fun hγlo i ↦ ?_⟩
  rcases fin3_cases_loc i with rfl | rfl | rfl
  · rw [mathcalGA_def, hc0, hpEq 0]; change g0 ≠ 0; linarith
  · rw [mathcalGA_def, hc1, hpEq 1]; change g1 ≠ 0; linarith
  · have hS : polyTermA Δ (coordConn 0 z.1) (coordArea 0 z.1) +
        polyTermA Δ (coordConn 1 z.1) (coordArea 1 z.1) +
        polyTermA Δ (coordConn 2 z.1) (coordArea 2 z.1) +
        γ * coordPiPhi z.1 * coordPhi z.1 =
        ((γ * (3 + 2 * (cases k).1) / 2) * Real.sqrt (p 0 * p 1 * p 2)) * (cases k).2.2 := by
      have hPB := poissonBracket_phi_effectiveHamiltonianA hΔ hγ hβ
        (by rw [hφEq]; exact hφ) (fun m ↦ by rw [hpEq m]; exact hp m)
      dsimp only at hPB; rw [hPB] at hVel
      have hSqrt0 : Real.sqrt (p 0 * p 1 * p 2) ≠ 0 :=
        (Real.sqrt_pos.mpr (mul_pos (mul_pos (hp 0) (hp 1)) (hp 2))).ne'
      field_simp [hγ, hβ, hSqrt0] at hVel ⊢; linarith
    intro hG2
    rw [mathcalGA_def] at hG2
    rw [effectiveHamiltonianA_def, hS, hG2, hc0, hc1, hpEq 0, hpEq 1, hφEq, hPΦ] at hHam
    change -(1 / (γ ^ 2 * (cases k).2.1)) * (g0 * g1 + g1 * 0 + g0 * 0) +
      1 / ((3 + 2 * (cases k).1) * γ ^ 2 * (cases k).2.1) *
        ((γ * (3 + 2 * (cases k).1) / 2 * Real.sqrt (p 0 * p 1 * p 2)) *
          (cases k).2.2) ^ 2 + 0 ^ 2 / 2 = 0 at hHam
    have hSqrtSq : Real.sqrt (p 0 * p 1 * p 2) ^ 2 = p 0 * p 1 * p 2 :=
      Real.sq_sqrt (mul_pos (mul_pos (hp 0) (hp 1)) (hp 2)).le
    have hProd : (p 0 * p 1 * p 2 : ℝ) = 6000000000 := by norm_num [p]
    have hZ : -(g0 * g1) +
        γ ^ 2 * ((3 + 2 * (cases k).1) / 4 * (p 0 * p 1 * p 2) * (cases k).2.2 ^ 2) = 0 := by
      have hM : (-(1 / (γ ^ 2 * (cases k).2.1)) * (g0 * g1 + g1 * 0 + g0 * 0) +
          1 / ((3 + 2 * (cases k).1) * γ ^ 2 * (cases k).2.1) *
            ((γ * (3 + 2 * (cases k).1) / 2 * Real.sqrt (p 0 * p 1 * p 2)) *
              (cases k).2.2) ^ 2 + 0 ^ 2 / 2) * (γ ^ 2 * (cases k).2.1) = 0 := by
        rw [hHam, zero_mul]
      have hM2 : -(g0 * g1) + γ ^ 2 * ((3 + 2 * (cases k).1) / 4 *
          (Real.sqrt (p 0 * p 1 * p 2) ^ 2) * (cases k).2.2 ^ 2) = 0 := by
        calc -(g0 * g1) + γ ^ 2 * ((3 + 2 * (cases k).1) / 4 *
              (Real.sqrt (p 0 * p 1 * p 2) ^ 2) * (cases k).2.2 ^ 2)
            = _ := by field_simp [hγ, hβ, hφ]; ring
          _ = 0 := hM
      rwa [hSqrtSq] at hM2
    have hBal : γ ^ 2 * ((3 + 2 * (cases k).1) / 4 * (p 0 * p 1 * p 2) * (cases k).2.2 ^ 2) =
        g0 * g1 := by linarith
    have hγsq_lo : (1 / 25 : ℝ) ≤ γ ^ 2 := by
      rw [← sq_abs γ]
      nlinarith
    fin_cases k <;> simp only [cases, hProd] at hBal
    · norm_num at hBal; rcases hBal with h0 | h1 <;> linarith
    · norm_num at hBal; rcases hBal with h0 | h1 <;> linarith
    · have hK : (1 / 25 : ℝ) * ((3 + 2 * (200000 : ℝ)) / 4 * 6000000000 *
          (11 / 200000 : ℝ) ^ 2) ≤
          γ ^ 2 * ((3 + 2 * (200000 : ℝ)) / 4 * 6000000000 * (11 / 200000 : ℝ) ^ 2) := by
        gcongr
      norm_num at hBal hK; linarith
    · have hK : (1 / 25 : ℝ) * ((3 + 2 * (200000 : ℝ)) / 4 * 6000000000 *
          (-(11 / 200000 : ℝ)) ^ 2) ≤
          γ ^ 2 * ((3 + 2 * (200000 : ℝ)) / 4 * 6000000000 * (-(11 / 200000 : ℝ)) ^ 2) := by
        gcongr
      norm_num at hBal hK; linarith

/-- **Section V on-shell initial data `(a)–(d)` in `\bar{\mu}_B`**:
for any `0 < Δ ≤ 36` and `γ ≠ 0` with `|γ| ≤ 1` (covering both unit parameters `γ = Δ = 1` and
standard LQC values `γ ≈ 0.2375, Δ = 4π√3 γ`), all four regimes (`LQC (1, 0)`, `BDT (1.5, 0)`,
`BDT (1, +5.5e-5)`, `BDT (1, -5.5e-5)` with `ω = 2×10⁵`) at `c₀ = -0.13`, `c₁ = -0.12`,
`p = (1000, 2000, 3000)`, `P_Φ = 0` admit exact on-shell phase-space points in `\bar{\mu}_B`. -/
theorem sectionV_initial_conditions_muB {γ Δ : ℝ} (hΔ : 0 < Δ) (hΔle : Δ ≤ 36)
    (hγ : γ ≠ 0) (hγhi : |γ| ≤ 1) :
    let p : Fin 3 → ℝ := ![1000, 2000, 3000];
    let cases : Fin 4 → ℝ × ℝ × ℝ :=
      ![(200000, 1, 0), (200000, 3 / 2, 0),
        (200000, 1, 11 / 200000), (200000, 1, -(11 / 200000))];
    ∀ k : Fin 4, ∃ z : BianchiIMatterPhaseSpace,
      coordConn 0 z.1 = -(13 / 100 : ℝ) ∧ coordConn 1 z.1 = -(12 / 100 : ℝ) ∧
      (∀ m, coordArea m z.1 = p m) ∧
      coordPhi z.1 = (cases k).2.1 ∧ coordPiMatterPhi z = 0 ∧
      (bianchiIMatterSymplecticForm hγ).poissonBracket
          (fun w : BianchiIMatterPhaseSpace ↦ coordPhi w.1)
          (effectiveHamiltonianB (cases k).1 γ Δ) z /
        Real.sqrt (p 0 * p 1 * p 2) = (cases k).2.2 ∧
      effectiveHamiltonianB (cases k).1 γ Δ z = 0 := by
  intro p cases k
  have hp : ∀ m, 0 < p m := fun m ↦ by fin_cases m <;> norm_num [p]
  have hB := secV_polyTermB_bounds hΔ hΔle
  dsimp only [p] at hB
  rcases hB with ⟨hg0_lo, hg0_hi, hg1_lo, hg1_hi, hM2⟩
  set g0 := polyTermB Δ ![-(13 / 100 : ℝ), -(12 / 100 : ℝ), 0] p 0
  set g1 := polyTermB Δ ![-(13 / 100 : ℝ), -(12 / 100 : ℝ), 0] p 1
  have hGsum_lt : g0 + g1 ≤ -185 := by linarith
  have hβ : 3 + 2 * (cases k).1 ≠ 0 := by fin_cases k <;> norm_num [cases]
  have hφ : (cases k).2.1 ≠ 0 := by fin_cases k <;> norm_num [cases]
  have hω : (cases k).1 = 200000 := by fin_cases k <;> rfl
  have hφdot : (cases k).2.2 ^ 2 ≤ (11 / 200000 : ℝ) ^ 2 := by fin_cases k <;> norm_num [cases]
  have hγsq : γ ^ 2 ≤ 1 := by
    rw [← sq_abs γ]
    nlinarith [abs_nonneg γ]
  have hAmp : |((γ ^ 2 * (3 + 2 * (cases k).1) / 4) * (p 0 * p 1 * p 2) * (cases k).2.2 ^ 2 +
      (γ ^ 2 * (cases k).2.1 / 2) * 0 ^ 2 - g0 * g1) / (g0 + g1)| ≤
      Real.sqrt (p 0 * p 1 * p 2 / Δ) := by
    rw [hω]
    have hnum_abs : |((γ ^ 2 * (3 + 2 * (200000 : ℝ)) / 4) * (p 0 * p 1 * p 2) *
        (cases k).2.2 ^ 2 + (γ ^ 2 * (cases k).2.1 / 2) * 0 ^ 2 - g0 * g1)| ≤ 1850000 := by
      have hProd : (p 0 * p 1 * p 2 : ℝ) = 6000000000 := by norm_num [p]
      rw [hProd, abs_le]
      have h1 : (0 : ℝ) ≤ (γ ^ 2 * (3 + 2 * (200000 : ℝ)) / 4) * 6000000000 *
          (cases k).2.2 ^ 2 := by positivity
      have h2 : (γ ^ 2 * (3 + 2 * (200000 : ℝ)) / 4) * 6000000000 * (cases k).2.2 ^ 2 ≤
          ((1 : ℝ) * (3 + 2 * (200000 : ℝ)) / 4) * 6000000000 * (11 / 200000 : ℝ) ^ 2 := by
        gcongr
      have hGprod_lo : 7800 ≤ g0 * g1 := by nlinarith
      have hGprod_hi : g0 * g1 ≤ 31200 := by nlinarith
      constructor <;> linarith
    rw [abs_div]
    have hden_abs : (185 : ℝ) ≤ |g0 + g1| := by rw [abs_of_neg (by linarith)]; linarith
    calc _ ≤ 1850000 / 185 := div_le_div₀ (by norm_num) hnum_abs (by norm_num) hden_abs
      _ ≤ Real.sqrt (p 0 * p 1 * p 2 / Δ) := by linarith
  exact exists_onShell_muB hΔ hγ hβ hφ hp (by linarith : g0 + g1 ≠ 0) hAmp

example :
    let γ : ℝ := 19 / 80;
    let Δ : ℝ := 4 * Real.pi * Real.sqrt 3 * γ;
    (0 < Δ ∧ Δ ≤ 36 ∧ (1 / 5 : ℝ) ≤ |γ| ∧ |γ| ≤ 1) ∧
      (0 < (1 : ℝ) ∧ (1 : ℝ) ≤ 36 ∧ (1 / 5 : ℝ) ≤ |(1 : ℝ)| ∧ |(1 : ℝ)| ≤ 1) := by
  have hPi : Real.pi < 4 := Real.pi_lt_four
  have hPi0 : 0 < Real.pi := Real.pi_pos
  have hSq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hSq3_lt : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  refine ⟨⟨by positivity, ?_, by norm_num, by norm_num⟩, by norm_num⟩
  nlinarith

/-! ### 5. Exact `\dot{\phi} \mapsto -\dot{\phi}` Invariance vs. Linear Asymmetry (`Section 5`) -/

/-- Exact sign-reversal invariance of `effectiveEnergyDensityA` and `effectiveEnergyDensityB`
under `\dot{\phi} \mapsto -\dot{\phi}`, together with exact invariance of the on-shell `𝒢₂`
constraint equation `(G₀ + G₁) G₂ + G₀ G₁ = γ² p₀ p₁ p₂ ρ_eff`. -/
theorem phiDot_neg_invariance (ωBD γ φ φdot PΦ : ℝ) (p : Fin 3 → ℝ) :
    effectiveEnergyDensityA ωBD φ (-φdot) PΦ p = effectiveEnergyDensityA ωBD φ φdot PΦ p ∧
    effectiveEnergyDensityB ωBD φ (-φdot) PΦ p = effectiveEnergyDensityB ωBD φ φdot PΦ p ∧
    ((γ ^ 2 * (3 + 2 * ωBD) / 4) * (p 0 * p 1 * p 2) * (-φdot) ^ 2 +
      (γ ^ 2 * φ / 2) * PΦ ^ 2) =
      ((γ ^ 2 * (3 + 2 * ωBD) / 4) * (p 0 * p 1 * p 2) * φdot ^ 2 +
        (γ ^ 2 * φ / 2) * PΦ ^ 2) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [effectiveEnergyDensityA_def, effectiveEnergyDensityB_def, neg_sq]

/-- **Exact linear-in-`\dot{\phi}` asymmetry of `H` and `p_I'` (`Eqs. 4.7, 4.11, 4.23`)**:
while `ρ_eff` and the initial on-shell `𝒢₂` are even in `\dot{\phi}`, both `avgHubbleA` and
`avgHubbleB` carry an odd term linear in `\dot{\phi}`, so `\dot{\phi} \mapsto -\dot{\phi}` shifts
`H` by `(\dot{\phi}/(3\phi)) ∑ cos θ_I` whenever `\dot{\phi} ≠ 0` and `∑ cos θ_I ≠ 0`. -/
theorem avgHubble_phiDot_neg_diff {γ Δ φ φdot : ℝ} (hφ : φ ≠ 0) (c p : Fin 3 → ℝ) :
    let θA := fun i ↦ muBarA Δ (p i) * c i;
    let θB := fun i ↦ muBarB Δ (p 0) (p 1) (p 2) i * c i;
    avgHubbleA γ Δ φ φdot c p - avgHubbleA γ Δ φ (-φdot) c p =
      -(φdot / (3 * φ)) * (Real.cos (θA 0) + Real.cos (θA 1) + Real.cos (θA 2)) ∧
    avgHubbleB γ Δ φ φdot c p - avgHubbleB γ Δ φ (-φdot) c p =
      -(φdot / (3 * φ)) * (Real.cos (θB 0) + Real.cos (θB 1) + Real.cos (θB 2)) ∧
    (φdot ≠ 0 → Real.cos (θA 0) + Real.cos (θA 1) + Real.cos (θA 2) ≠ 0 →
      avgHubbleA γ Δ φ (-φdot) c p ≠ avgHubbleA γ Δ φ φdot c p) ∧
    (φdot ≠ 0 → Real.cos (θB 0) + Real.cos (θB 1) + Real.cos (θB 2) ≠ 0 →
      avgHubbleB γ Δ φ (-φdot) c p ≠ avgHubbleB γ Δ φ φdot c p) := by
  intro θA θB
  have hDiffA : avgHubbleA γ Δ φ φdot c p - avgHubbleA γ Δ φ (-φdot) c p =
      -(φdot / (3 * φ)) * (Real.cos (θA 0) + Real.cos (θA 1) + Real.cos (θA 2)) := by
    simp only [avgHubbleA_def, θA]; field_simp [hφ]; ring
  have hDiffB : avgHubbleB γ Δ φ φdot c p - avgHubbleB γ Δ φ (-φdot) c p =
      -(φdot / (3 * φ)) * (Real.cos (θB 0) + Real.cos (θB 1) + Real.cos (θB 2)) := by
    simp only [avgHubbleB_def, θB]; field_simp [hφ]; ring
  refine ⟨hDiffA, hDiffB, fun hφd hcos heq ↦ ?_, fun hφd hcos heq ↦ ?_⟩
  · have h0 : -(φdot / (3 * φ)) * (Real.cos (θA 0) + Real.cos (θA 1) + Real.cos (θA 2)) = 0 := by
      rw [← hDiffA, heq, sub_self]
    rcases mul_eq_zero.mp h0 with h1 | h2
    · exact hφd (by simpa [hφ] using div_eq_zero_iff.mp (neg_eq_zero.mp h1))
    · exact hcos h2
  · have h0 : -(φdot / (3 * φ)) * (Real.cos (θB 0) + Real.cos (θB 1) + Real.cos (θB 2)) = 0 := by
      rw [← hDiffB, heq, sub_self]
    rcases mul_eq_zero.mp h0 with h1 | h2
    · exact hφd (by simpa [hφ] using div_eq_zero_iff.mp (neg_eq_zero.mp h1))
    · exact hcos h2

private lemma secV_cos_pos_of_small {p x : ℝ} (hp1 : (1 : ℝ) ≤ p) (hx : |x| ≤ 1) :
    0 < Real.cos (muBarA 1 p * x) := by
  refine Real.cos_pos_of_mem_Ioo ?_
  have hμPos : 0 < muBarA 1 p := muBarA_pos one_pos (by linarith)
  have hμLe : muBarA 1 p ≤ 1 := by
    rw [muBarA_def]; exact Real.sqrt_le_one.mpr ((div_le_one (by linarith)).mpr hp1)
  have hPi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hx' := abs_le.mp hx
  have hm1 : -(1 : ℝ) ≤ muBarA 1 p * x := by nlinarith
  have hm2 : muBarA 1 p * x ≤ 1 := by nlinarith
  exact ⟨by linarith, by linarith⟩

/-- **Section V on-shell `\dot{\phi} \mapsto -\dot{\phi}` asymmetry witness**: for the exact
initial data of Section V `(c)` and `(d)` (`c₀ = -0.13`, `c₁ = -0.12`, `p = (1000, 2000, 3000)`,
`ω = 2×10⁵`, `φ = 1`, `P_Φ = 0`, `φ̇ = ±5.5×10⁻⁵`), there exist matching on-shell points `z₊, z₋`
with identical `c, p, φ, P_Φ` and identical `ρ_eff`, yet `avgHubbleA(z₋) ≠ avgHubbleA(z₊)` and
`p₀'(z₋) ≠ p₀'(z₊)`. -/
theorem sectionV_phiDot_asymmetry_muA :
    let p : Fin 3 → ℝ := ![1000, 2000, 3000];
    let φdot : ℝ := 11 / 200000;
    ∃ zPlus zMinus : BianchiIMatterPhaseSpace,
      (∀ i, coordConn i zPlus.1 = coordConn i zMinus.1) ∧
      coordConn 0 zPlus.1 = -(13 / 100 : ℝ) ∧ coordConn 1 zPlus.1 = -(12 / 100 : ℝ) ∧
      (∀ m, coordArea m zPlus.1 = p m) ∧ (∀ m, coordArea m zMinus.1 = p m) ∧
      coordPhi zPlus.1 = 1 ∧ coordPhi zMinus.1 = 1 ∧
      coordPiMatterPhi zPlus = 0 ∧ coordPiMatterPhi zMinus = 0 ∧
      effectiveHamiltonianA 200000 1 1 zPlus = 0 ∧
      effectiveHamiltonianA 200000 1 1 zMinus = 0 ∧
      (bianchiIMatterSymplecticForm one_ne_zero).poissonBracket
          (fun w : BianchiIMatterPhaseSpace ↦ coordPhi w.1)
          (effectiveHamiltonianA 200000 1 1) zPlus / Real.sqrt (p 0 * p 1 * p 2) = φdot ∧
      (bianchiIMatterSymplecticForm one_ne_zero).poissonBracket
          (fun w : BianchiIMatterPhaseSpace ↦ coordPhi w.1)
          (effectiveHamiltonianA 200000 1 1) zMinus / Real.sqrt (p 0 * p 1 * p 2) = -φdot ∧
      avgHubbleA 1 1 1 (-φdot) (fun i ↦ coordConn i zMinus.1) p ≠
        avgHubbleA 1 1 1 φdot (fun i ↦ coordConn i zPlus.1) p ∧
      (bianchiIMatterSymplecticForm one_ne_zero).poissonBracket
          (fun w : BianchiIMatterPhaseSpace ↦ coordArea 0 w.1)
          (effectiveHamiltonianA 200000 1 1) zMinus ≠
        (bianchiIMatterSymplecticForm one_ne_zero).poissonBracket
          (fun w : BianchiIMatterPhaseSpace ↦ coordArea 0 w.1)
          (effectiveHamiltonianA 200000 1 1) zPlus := by
  intro p φdot
  have hp : ∀ m, 0 < p m := fun m ↦ by fin_cases m <;> norm_num [p]
  have hB := secV_polyTermA_bounds one_pos (by norm_num)
  dsimp only [p] at hB
  rcases hB with ⟨hg0_lo, hg0_hi, hg1_lo, hg1_hi, hM2⟩
  set g0 := polyTermA 1 (-(13 / 100 : ℝ)) (p 0)
  set g1 := polyTermA 1 (-(12 / 100 : ℝ)) (p 1)
  let target := ((1 ^ 2 * (3 + 2 * (200000 : ℝ)) / 4) * (p 0 * p 1 * p 2) * φdot ^ 2 -
    g0 * g1) / (g0 + g1)
  let M2 := p 2 ^ ((3 : ℝ) / 2) / Real.sqrt 1
  have hM2Pos : 0 < M2 := div_pos (Real.rpow_pos_of_pos (hp 2) _) (Real.sqrt_pos.mpr one_pos)
  have hGsum_lt : g0 + g1 ≤ -185 := by linarith
  have hGsum_ne : g0 + g1 ≠ 0 := by linarith
  have hProd : (p 0 * p 1 * p 2 : ℝ) = 6000000000 := by norm_num [p]
  have hGprod_lo : 7800 ≤ g0 * g1 := by nlinarith
  have hGprod_hi : g0 * g1 ≤ 31200 := by nlinarith
  have hnum_abs : |((1 ^ 2 * (3 + 2 * (200000 : ℝ)) / 4) * (p 0 * p 1 * p 2) * φdot ^ 2 -
      g0 * g1)| ≤ 1850000 := by
    have hKin : (1 ^ 2 * (3 + 2 * (200000 : ℝ)) / 4) * 6000000000 * φdot ^ 2 ≤ 1816000 := by
      norm_num [φdot]
    have hKin0 : 0 ≤ (1 ^ 2 * (3 + 2 * (200000 : ℝ)) / 4) * 6000000000 * φdot ^ 2 := by
      positivity
    rw [hProd, abs_le]; constructor <;> linarith
  have hden_abs : (185 : ℝ) ≤ |g0 + g1| := by rw [abs_of_neg (by linarith)]; linarith
  have hAmp : |target| ≤ M2 := by
    dsimp only [target]; rw [abs_div]
    calc _ ≤ 1850000 / 185 := div_le_div₀ (by norm_num) hnum_abs (by norm_num) hden_abs
      _ ≤ M2 := by dsimp only [M2]; linarith
  have hRatio : target / M2 ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp <| by
    rw [abs_div, abs_of_pos hM2Pos]; exact (div_le_one hM2Pos).mpr hAmp
  obtain ⟨θ2, hθ2, hSin2⟩ := intermediate_value_Icc (by linarith [Real.pi_pos] :
      -(Real.pi / 2) ≤ Real.pi / 2) Real.continuous_sin.continuousOn
    (by rw [Real.sin_neg, Real.sin_pi_div_two]; exact hRatio)
  let μ2 := muBarA 1 (p 2)
  have hμ2 : 0 < μ2 := muBarA_pos one_pos (hp 2)
  let c : Fin 3 → ℝ := ![-(13 / 100 : ℝ), -(12 / 100 : ℝ), θ2 / μ2]
  let S := (1 * (3 + 2 * (200000 : ℝ)) / 2) * Real.sqrt (p 0 * p 1 * p 2) * φdot
  let zPlus := makePhasePoint c p 1 (S - (g0 + g1 + target)) 0 0
  let zMinus := makePhasePoint c p 1 (-S - (g0 + g1 + target)) 0 0
  have hCp := makePhasePoint_coords c p 1 (S - (g0 + g1 + target)) 0 0
  have hCm := makePhasePoint_coords c p 1 (-S - (g0 + g1 + target)) 0 0
  have hc0 : c 0 = -(13 / 100 : ℝ) := rfl; have hc1 : c 1 = -(12 / 100 : ℝ) := rfl
  have hg2 : polyTermA 1 (c 2) (p 2) = target := by
    rw [polyTermA_eq_rpow one_pos (c 2) (hp 2)]
    change M2 * Real.sin (μ2 * (θ2 / μ2)) = target
    rw [mul_div_cancel₀ _ hμ2.ne', hSin2, mul_div_cancel₀ _ hM2Pos.ne']
  have hSp : polyTermA 1 (coordConn 0 zPlus.1) (coordArea 0 zPlus.1) +
      polyTermA 1 (coordConn 1 zPlus.1) (coordArea 1 zPlus.1) +
      polyTermA 1 (coordConn 2 zPlus.1) (coordArea 2 zPlus.1) +
      1 * coordPiPhi zPlus.1 * coordPhi zPlus.1 = S := by
    rw [hCp.1 0, hCp.1 1, hCp.1 2, hCp.2.1 0, hCp.2.1 1, hCp.2.1 2,
      hCp.2.2.1, hCp.2.2.2.1, hc0, hc1, hg2]
    change g0 + g1 + target + 1 * (S - (g0 + g1 + target)) * 1 = S; ring
  have hSm : polyTermA 1 (coordConn 0 zMinus.1) (coordArea 0 zMinus.1) +
      polyTermA 1 (coordConn 1 zMinus.1) (coordArea 1 zMinus.1) +
      polyTermA 1 (coordConn 2 zMinus.1) (coordArea 2 zMinus.1) +
      1 * coordPiPhi zMinus.1 * coordPhi zMinus.1 = -S := by
    rw [hCm.1 0, hCm.1 1, hCm.1 2, hCm.2.1 0, hCm.2.1 1, hCm.2.1 2,
      hCm.2.2.1, hCm.2.2.2.1, hc0, hc1, hg2]
    change g0 + g1 + target + 1 * (-S - (g0 + g1 + target)) * 1 = -S; ring
  have hProdPos : 0 < p 0 * p 1 * p 2 := by rw [hProd]; norm_num
  have hSqrtSq : Real.sqrt (p 0 * p 1 * p 2) ^ 2 = p 0 * p 1 * p 2 := Real.sq_sqrt hProdPos.le
  have hSqrt0 : Real.sqrt (p 0 * p 1 * p 2) ≠ 0 := (Real.sqrt_pos.mpr hProdPos).ne'
  have hβ : (3 + 2 * (200000 : ℝ)) ≠ 0 := by norm_num
  have hHamVal : -(1 / (1 ^ 2 * 1)) * (g0 * g1 + g1 * target + g0 * target) +
      1 / ((3 + 2 * (200000 : ℝ)) * 1 ^ 2 * 1) * S ^ 2 + 0 ^ 2 / 2 = 0 := by
    have hMain : -(1 / (1 ^ 2 * 1)) * (g0 * g1 + g1 * target + g0 * target) +
        1 / ((3 + 2 * (200000 : ℝ)) * 1 ^ 2 * 1) * S ^ 2 + 0 ^ 2 / 2 =
        -(g0 * g1 + (g0 + g1) * target) +
          (3 + 2 * (200000 : ℝ)) / 4 * (Real.sqrt (p 0 * p 1 * p 2) ^ 2) * φdot ^ 2 := by
      dsimp only [S]; field_simp [hβ]; ring
    rw [hMain, hSqrtSq]; dsimp only [target]; field_simp [hGsum_ne]; ring
  have hHamP : effectiveHamiltonianA 200000 1 1 zPlus = 0 := by
    rw [effectiveHamiltonianA_def, hSp, hCp.1 0, hCp.1 1, hCp.1 2, hCp.2.1 0, hCp.2.1 1,
      hCp.2.1 2, hCp.2.2.1, hCp.2.2.2.2.2, hc0, hc1, hg2]
    exact hHamVal
  have hHamM : effectiveHamiltonianA 200000 1 1 zMinus = 0 := by
    rw [effectiveHamiltonianA_def, hSm, hCm.1 0, hCm.1 1, hCm.1 2, hCm.2.1 0, hCm.2.1 1,
      hCm.2.1 2, hCm.2.2.1, hCm.2.2.2.2.2, hc0, hc1, hg2]
    simpa only [neg_sq] using hHamVal
  have hPBp := poissonBracket_phi_effectiveHamiltonianA (ωBD := 200000) (γ := 1) (Δ := 1)
    one_pos one_ne_zero hβ (by rw [hCp.2.2.1]; exact one_ne_zero)
    (fun m ↦ by rw [hCp.2.1 m]; exact hp m)
  have hPBm := poissonBracket_phi_effectiveHamiltonianA (ωBD := 200000) (γ := 1) (Δ := 1)
    one_pos one_ne_zero hβ (by rw [hCm.2.2.1]; exact one_ne_zero)
    (fun m ↦ by rw [hCm.2.1 m]; exact hp m)
  dsimp only at hPBp hPBm
  have hVelP : (bianchiIMatterSymplecticForm one_ne_zero).poissonBracket
      (fun w : BianchiIMatterPhaseSpace ↦ coordPhi w.1) (effectiveHamiltonianA 200000 1 1)
      zPlus / Real.sqrt (p 0 * p 1 * p 2) = φdot := by
    rw [hPBp, hSp]; dsimp only [S]; field_simp [hβ, hSqrt0]
  have hVelM : (bianchiIMatterSymplecticForm one_ne_zero).poissonBracket
      (fun w : BianchiIMatterPhaseSpace ↦ coordPhi w.1) (effectiveHamiltonianA 200000 1 1)
      zMinus / Real.sqrt (p 0 * p 1 * p 2) = -φdot := by
    rw [hPBm, hSm]; dsimp only [S]; field_simp [hβ, hSqrt0]
  have hcos0Pos : 0 < Real.cos (muBarA 1 (p 0) * c 0) := by
    rw [hc0]; exact secV_cos_pos_of_small (by norm_num [p]) (by norm_num)
  have hcos1Pos : 0 < Real.cos (muBarA 1 (p 1) * c 1) := by
    rw [hc1]; exact secV_cos_pos_of_small (by norm_num [p]) (by norm_num)
  have hcos2Nonneg : 0 ≤ Real.cos (muBarA 1 (p 2) * c 2) := by
    have hθ : muBarA 1 (p 2) * c 2 = θ2 := by
      change μ2 * (θ2 / μ2) = θ2; exact mul_div_cancel₀ _ hμ2.ne'
    rw [hθ]; exact Real.cos_nonneg_of_mem_Icc hθ2
  have hcosSumNe : Real.cos (muBarA 1 (p 0) * c 0) + Real.cos (muBarA 1 (p 1) * c 1) +
      Real.cos (muBarA 1 (p 2) * c 2) ≠ 0 := by linarith
  have hHubbleDiff := (avgHubble_phiDot_neg_diff (γ := 1) (Δ := 1) (φ := 1) (φdot := φdot)
    one_ne_zero c p).2.2.1 (by norm_num [φdot]) hcosSumNe
  have hcEqP : (fun i ↦ coordConn i zPlus.1) = c := funext hCp.1
  have hcEqM : (fun i ↦ coordConn i zMinus.1) = c := funext hCm.1
  have hpA0 := poissonBracket_area_effectiveHamiltonianA (ωBD := 200000) (γ := 1) (Δ := 1)
    one_pos one_ne_zero hβ (by rw [hCp.2.2.1]; exact one_ne_zero)
    (fun m ↦ by rw [hCp.2.1 m]; exact hp m)
    (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
  have hmA0 := poissonBracket_area_effectiveHamiltonianA (ωBD := 200000) (γ := 1) (Δ := 1)
    one_pos one_ne_zero hβ (by rw [hCm.2.2.1]; exact one_ne_zero)
    (fun m ↦ by rw [hCm.2.1 m]; exact hp m)
    (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
  dsimp only at hpA0 hmA0
  have hAreaNe : (bianchiIMatterSymplecticForm one_ne_zero).poissonBracket
      (fun w : BianchiIMatterPhaseSpace ↦ coordArea 0 w.1) (effectiveHamiltonianA 200000 1 1)
      zMinus ≠
      (bianchiIMatterSymplecticForm one_ne_zero).poissonBracket
        (fun w : BianchiIMatterPhaseSpace ↦ coordArea 0 w.1) (effectiveHamiltonianA 200000 1 1)
        zPlus := by
    rw [hpA0, hmA0, hSp, hSm, hCp.2.1 0, hCm.2.1 0, hCp.2.1 1, hCm.2.1 1, hCp.2.1 2, hCm.2.1 2,
      hCp.1 0, hCm.1 0, hCp.1 1, hCm.1 1, hCp.1 2, hCm.1 2, hCp.2.2.1, hCm.2.2.1]
    intro heq
    have hdiff : (p 0 / (1 * 1) * Real.cos (muBarA 1 (p 0) * c 0) *
        (polyTermA 1 (c 1) (p 1) + polyTermA 1 (c 2) (p 2) -
          2 / (3 + 2 * (200000 : ℝ)) * S)) -
      (p 0 / (1 * 1) * Real.cos (muBarA 1 (p 0) * c 0) *
        (polyTermA 1 (c 1) (p 1) + polyTermA 1 (c 2) (p 2) -
          2 / (3 + 2 * (200000 : ℝ)) * (-S))) = 0 := by linarith
    have hfac : -(4 / (3 + 2 * (200000 : ℝ))) * p 0 * Real.cos (muBarA 1 (p 0) * c 0) * S = 0 := by
      linarith
    have hS0 : S ≠ 0 := by
      dsimp only [S]; exact mul_ne_zero (mul_ne_zero (by norm_num) hSqrt0) (by norm_num [φdot])
    have h0 : p 0 = 0 ∨ Real.cos (muBarA 1 (p 0) * c 0) = 0 ∨ S = 0 := by
      rcases mul_eq_zero.mp hfac with h123 | hS'
      · rcases mul_eq_zero.mp h123 with h12 | hcos'
        · rcases mul_eq_zero.mp h12 with h1 | hp0'
          · norm_num at h1
          · exact Or.inl hp0'
        · exact Or.inr (Or.inl hcos')
      · exact Or.inr (Or.inr hS')
    rcases h0 with hp0' | hcos' | hS'
    · exact (hp 0).ne' hp0'
    · exact hcos0Pos.ne' hcos'
    · exact hS0 hS'
  exact ⟨zPlus, zMinus, fun i ↦ (hCp.1 i).trans (hCm.1 i).symm, hCp.1 0, hCp.1 1,
    hCp.2.1, hCm.2.1, hCp.2.2.1, hCm.2.2.1, hCp.2.2.2.2.2, hCm.2.2.2.2.2,
    hHamP, hHamM, hVelP, hVelM, by simpa only [hcEqP, hcEqM] using hHubbleDiff, hAreaNe⟩

end Papers.arxiv_2309_01080
