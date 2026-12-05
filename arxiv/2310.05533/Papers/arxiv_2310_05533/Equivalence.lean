module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holger R Dullin, "The Lagrange top and the
   fifth Painlev\'e equation", arXiv:2310.05533 (v1), https://arxiv.org/abs/2310.05533v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_05533.PainleveV
public import Papers.arxiv_2310_05533.LagrangeTop
public import TauCeti.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius
public import TauCeti.Geometry.Symplectic.Cotangent.StrongDual

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Equivalence Between the Lagrange Top and the Fifth Painlevé Equation

Formalization of Section 4 of Holger R. Dullin, *"The Lagrange top and the fifth Painlevé
equation"* (`arXiv:2310.05533v1`), proving under standard Lean axioms the equivalence between
the non-autonomous Lagrange top and the trigonometric and standard forms of $P_V$.

## Main declarations

- **Round $\mathrm{SO}(3)$ metric, Hopf coordinates, $S^3(2\sqrt{I_1})$ curvature, and double
  cover**: `roundSO3MetricMatrix`, `quadForm_roundSO3MetricMatrix`, `hopfAngleJacobian`,
  `hopfAngleJacobian_transpose_mul_roundSO3MetricMatrix_mul`,
  `roundS3_hasConstantSectionalCurvature`, `roundS3_ricciTensor`, `roundS3_scalarCurvature`,
  `unitQuatToSO3`, `hopfS3Point`, `unitQuatToSO3_neg`, `unitQuatToSO3_eq_iff`,
  `unitQuatToSO3_surjective`, `unitQuatToSO3_hopfS3Point`, `norm_deriv_hopfS3Point_eq`,
  `roundS3_inner_mfderiv_hopfS3Point`.
- **Hopf symplectic transform & Hamiltonian**: `hopfAngleEquiv`, `hopfPhaseEquiv`,
  `isSymplectomorphism_hopfPhaseEquiv`, `strongDualCotangentSymplecticForm_hopfPhaseEquiv`,
  `hopfPhaseEquiv_snd_single_zero`, `hopfPhaseEquiv_snd_single_two`, `lagrangeTopHopfHam`,
  `lagrangeTopHopfHam_eq_lagrangeTopHam`, `lagrangeTopHopfEffPot`,
  `deriv_lagrangeTopHopfEffPot_eq_mul_deriv_lagrangeTopEffPot`.
- **Harmonic Lagrange top $\leftrightarrow P_V$**: `harmonicLagrangeTimePot`,
  `theorem1_harmonicLagrangeTop_to_trigPainleveV`,
  `theorem1_trigPainleveV_to_harmonicLagrangeTop`, `theorem1_harmonicLagrangeTop_to_painleveV`.
- **Linear time-dependent inertia $I_1(t) = a + b t \leftrightarrow$ degenerate $P_V$**:
  `linearInertia`, `theorem2_linearInertiaLagrangeTop_to_trigPainleveV`,
  `theorem2_trigPainleveV_to_linearInertiaLagrangeTop`,
  `theorem2_linearInertiaLagrangeTop_to_painleveV`.
- **Non-degenerate intended-domain witnesses**: `theorem1_nondegenerate_witness`,
  `theorem2_nondegenerate_witness`.

## Source correspondence & errata

Matches Section 4 (`PainleveLagrange.tex`, `arXiv:2310.05533v1`, lines 197–288). In the proof
of the first equivalence, the value $3 / (2 I_1)$ is the scalar curvature of the round sphere
$S^3(2\sqrt{I_1})$ (whereas its sectional curvature is $1 / (4 I_1)$ and Ricci factor is
$1 / (2 I_1)$). In the proof of the linear-inertia equivalence, matching the coefficient
$-\frac{1}{2}\gamma e^\tau \cos y$ of the trigonometric $P_V$ potential requires
$\gamma = -2 a g / b^2$ rather than $a g / b^2$.
-/

public section

namespace Papers.arxiv_2310_05533

open Bundle Matrix Metric Module Set
open scoped ContDiff InnerProductSpace Manifold Matrix Quaternion Topology

/-! ### 1. Round $\mathrm{SO}(3)$ metric, $S^3(2\sqrt{I_1})$ curvature, and double cover -/

section RoundMetricAndDoubleCover

private lemma cos_half_sq_sub_sin_half_sq (x : ℝ) :
    Real.cos (x / 2) ^ 2 - Real.sin (x / 2) ^ 2 = Real.cos x := by
  simpa [two_mul] using (Real.cos_two_mul' (x / 2)).symm

private lemma two_sin_half_cos_half (x : ℝ) :
    2 * Real.sin (x / 2) * Real.cos (x / 2) = Real.sin x := by
  simpa [two_mul] using (Real.sin_two_mul (x / 2)).symm

/-- Metric tensor matrix of the round $\mathrm{SO}(3)$ metric
$I_1 (d\theta^2 + d\varphi^2 + d\psi^2 + 2\cos\theta \, d\varphi \, d\psi)$ in coordinates
$(\varphi, \theta, \psi)$. -/
@[expose] noncomputable def roundSO3MetricMatrix (I₁ θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![I₁, 0, I₁ * Real.cos θ; 0, I₁, 0; I₁ * Real.cos θ, 0, I₁]

/-- Definitional expansion of `roundSO3MetricMatrix`. -/
theorem roundSO3MetricMatrix_def (I₁ θ : ℝ) :
    roundSO3MetricMatrix I₁ θ =
      !![I₁, 0, I₁ * Real.cos θ; 0, I₁, 0; I₁ * Real.cos θ, 0, I₁] := rfl

/-- Entrywise evaluation of `roundSO3MetricMatrix`. -/
@[simp, grind =]
theorem roundSO3MetricMatrix_apply (I₁ θ : ℝ) (i j : Fin 3) :
    roundSO3MetricMatrix I₁ θ i j =
      !![I₁, 0, I₁ * Real.cos θ; 0, I₁, 0; I₁ * Real.cos θ, 0, I₁] i j := rfl

/-- Symmetry of `roundSO3MetricMatrix`. -/
theorem roundSO3MetricMatrix_transpose (I₁ θ : ℝ) :
    (roundSO3MetricMatrix I₁ θ)ᵀ = roundSO3MetricMatrix I₁ θ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `roundSO3MetricMatrix` is symmetric. -/
theorem isSymm_roundSO3MetricMatrix (I₁ θ : ℝ) : (roundSO3MetricMatrix I₁ θ).IsSymm :=
  roundSO3MetricMatrix_transpose I₁ θ

/-- Half the quadratic form of `roundSO3MetricMatrix I₁ θ` equals the round rotational kinetic
energy `lagrangeRotKinetic I₁ I₁ θ`. -/
theorem quadForm_roundSO3MetricMatrix (I₁ θ : ℝ) (v : Fin 3 → ℝ) :
    (1 / 2 : ℝ) * (v ⬝ᵥ (roundSO3MetricMatrix I₁ θ *ᵥ v)) =
      lagrangeRotKinetic I₁ I₁ θ v := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, roundSO3MetricMatrix_apply,
    lagrangeRotKinetic_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linear_combination -((1 / 2 : ℝ) * I₁ * v 0 ^ 2) * Real.sin_sq_add_cos_sq θ

/-- Jacobian matrix $\partial(\varphi, \theta, \psi) / \partial(\varphi_+, \theta, \varphi_-)$
for the Hopf angle change $\varphi_\pm = \varphi \pm \psi$. -/
@[expose] noncomputable def hopfAngleJacobian : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 2, 0, 1 / 2; 0, 1, 0; 1 / 2, 0, -(1 / 2)]

/-- Definitional expansion of `hopfAngleJacobian`. -/
theorem hopfAngleJacobian_def :
    hopfAngleJacobian = !![1 / 2, 0, 1 / 2; 0, 1, 0; 1 / 2, 0, -(1 / 2)] := rfl

/-- Entrywise evaluation of `hopfAngleJacobian`. -/
@[simp, grind =]
theorem hopfAngleJacobian_apply (i j : Fin 3) :
    hopfAngleJacobian i j = !![1 / 2, 0, 1 / 2; 0, 1, 0; 1 / 2, 0, -(1 / 2)] i j := rfl

/-- Diagonalization of the round $\mathrm{SO}(3)$ metric in Hopf coordinates $(\varphi_+, \theta,
\varphi_-)$: $ds^2 = I_1 (d\theta^2 + \cos^2(\theta/2)\,d\varphi_+^2 +
\sin^2(\theta/2)\,d\varphi_-^2)$. -/
theorem hopfAngleJacobian_transpose_mul_roundSO3MetricMatrix_mul (I₁ θ : ℝ) :
    hopfAngleJacobianᵀ * roundSO3MetricMatrix I₁ θ * hopfAngleJacobian =
      Matrix.diagonal ![I₁ * Real.cos (θ / 2) ^ 2, I₁, I₁ * Real.sin (θ / 2) ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      hopfAngleJacobian_apply, roundSO3MetricMatrix_apply] <;>
    try ring1
  · linear_combination -((1 / 2 : ℝ) * I₁) * cos_half_sq_sub_sin_half_sq θ -
      ((1 / 2 : ℝ) * I₁) * Real.cos_sq_add_sin_sq (θ / 2)
  · linear_combination ((1 / 2 : ℝ) * I₁) * cos_half_sq_sub_sin_half_sq θ -
      ((1 / 2 : ℝ) * I₁) * Real.cos_sq_add_sin_sq (θ / 2)

/-- The round 3-sphere $S^3(2\sqrt{I_1})$ has constant sectional curvature $1 / (4 I_1)$ for
$I_1 > 0$. -/
theorem roundS3_hasConstantSectionalCurvature {I₁ : ℝ} (hI₁ : 0 < I₁) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      TauCeti.finrank_euclideanSpace_fin_succ_fact 3
    let _ : RiemannianBundle
        (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ TangentSpace (𝓡 3) x) :=
      ⟨(TauCeti.sphereRoundMetricOfRadius (2 * Real.sqrt I₁) (by positivity)).toRiemannianMetric⟩
    CovariantDerivative.HasConstantSectionalCurvature
      (CovariantDerivative.leviCivitaConnection (𝓡 3)
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 3))
      (4 * I₁)⁻¹ := by
  intro _ _
  have hsq : (2 * Real.sqrt I₁) ^ 2 = 4 * I₁ := by
    rw [mul_pow, Real.sq_sqrt hI₁.le]; norm_num
  simpa only [hsq] using TauCeti.hasConstantSectionalCurvature_sphereRoundMetricOfRadius
    (E := EuclideanSpace ℝ (Fin 4)) (n := 3) (r := 2 * Real.sqrt I₁) (by positivity)

/-- The Ricci tensor of the round 3-sphere $S^3(2\sqrt{I_1})$ equals $(1 / (2 I_1))$ times its
Riemannian inner product. -/
theorem roundS3_ricciTensor {I₁ : ℝ} (hI₁ : 0 < I₁)
    (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      TauCeti.finrank_euclideanSpace_fin_succ_fact 3
    let _ : RiemannianBundle
        (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ TangentSpace (𝓡 3) x) :=
      ⟨(TauCeti.sphereRoundMetricOfRadius (2 * Real.sqrt I₁) (by positivity)).toRiemannianMetric⟩
    ∀ u v : TangentSpace (𝓡 3) p,
      (CovariantDerivative.leviCivitaConnection (𝓡 3)
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).ricciTensor p u v =
        (1 / (2 * I₁)) * inner ℝ u v := by
  intro _ _ u v
  have hsq : (2 * Real.sqrt I₁) ^ 2 = 4 * I₁ := by
    rw [mul_pow, Real.sq_sqrt hI₁.le]; norm_num
  have hcurv := ContMDiffRiemannianMetric.IsConstantCurvatureTensor.curvatureTensor_eq _ _
    (TauCeti.isConstantCurvatureTensor_sphereRoundMetricOfRadius
      (E := EuclideanSpace ℝ (Fin 4)) (n := 3) (r := 2 * Real.sqrt I₁) (by positivity))
  have hric := CovariantDerivative.ricciTensor_eq_of_curvatureTensor_eq_smul_inner_sub
    (cov := CovariantDerivative.leviCivitaConnection (𝓡 3)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) p ((2 * Real.sqrt I₁) ^ 2)⁻¹ (hcurv p)
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 3) p) = 3 := by
    rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
  have heval := congrArg (fun B ↦ B u v) hric
  simp only [LinearMap.smul_apply, innerₗ_apply_apply, smul_eq_mul, hdim, hsq] at heval
  rw [heval]; field_simp [hI₁.ne']; ring

/-- The scalar curvature of the round 3-sphere $S^3(2\sqrt{I_1})$ is $3 / (2 I_1)$ (matching the
number $3 / (2 I_1)$ cited in the source text). -/
theorem roundS3_scalarCurvature {I₁ : ℝ} (hI₁ : 0 < I₁)
    (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      TauCeti.finrank_euclideanSpace_fin_succ_fact 3
    (TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin 4)) (n := 3)
      (2 * Real.sqrt I₁) (by positivity)).scalarCurvature p = 3 / (2 * I₁) := by
  intro _
  have hsq : (2 * Real.sqrt I₁) ^ 2 = 4 * I₁ := by
    rw [mul_pow, Real.sq_sqrt hI₁.le]; norm_num
  rw [TauCeti.scalarCurvature_sphereRoundMetricOfRadius, hsq]
  field_simp [hI₁.ne']; norm_num

private noncomputable def quatRotMat (q : ℍ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![q.re ^ 2 + q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2, 2 * (q.imI * q.imJ - q.re * q.imK),
      2 * (q.imI * q.imK + q.re * q.imJ);
    2 * (q.imI * q.imJ + q.re * q.imK), q.re ^ 2 - q.imI ^ 2 + q.imJ ^ 2 - q.imK ^ 2,
      2 * (q.imJ * q.imK - q.re * q.imI);
    2 * (q.imI * q.imK - q.re * q.imJ), 2 * (q.imJ * q.imK + q.re * q.imI),
      q.re ^ 2 - q.imI ^ 2 - q.imJ ^ 2 + q.imK ^ 2]

private lemma quatRotMat_mul (p q : ℍ) :
    quatRotMat (p * q) = quatRotMat p * quatRotMat q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatRotMat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private lemma quatRotMat_transpose (q : ℍ) : (quatRotMat q)ᵀ = quatRotMat (star q) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [quatRotMat] <;> ring

private lemma quatRotMat_one : quatRotMat 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [quatRotMat]

private lemma quatRotMat_mem_SO3 {q : ℍ} (hq : q.normSq = 1) :
    quatRotMat q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have horth : quatRotMat q * (quatRotMat q)ᵀ = 1 := by
    rw [quatRotMat_transpose, ← quatRotMat_mul, Quaternion.self_mul_star, hq, Quaternion.coe_one,
      quatRotMat_one]
  have hdet : (quatRotMat q).det = 1 := by
    have hn : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := by
      simpa only [Quaternion.normSq_def', ← sq] using hq
    have hid : (quatRotMat q).det = (q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) ^ 3 := by
      rw [Matrix.det_fin_three]; simp [quatRotMat]; ring
    rw [hid, hn, one_pow]
  exact Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff _ _).mpr horth, hdet⟩

private noncomputable def toQuat (q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℍ :=
  Quaternion.linearIsometryEquivTuple.symm q.1

private lemma normSq_toQuat (q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (toQuat q).normSq = 1 := by
  have hnorm : ‖toQuat q‖ = 1 := by
    rw [toQuat, LinearIsometryEquiv.norm_map, mem_sphere_zero_iff_norm.mp q.2]
  rw [Quaternion.normSq_eq_norm_mul_self, hnorm, mul_one]

/-- Double covering map $S^3 \to \mathrm{SO}(3)$ sending a unit quaternion
$q = q_0 + q_1 i + q_2 j + q_3 k \in S^3 \subset \mathbb{R}^4$ to the rotation matrix
$v \mapsto q v \bar q$. -/
noncomputable def unitQuatToSO3 (q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨quatRotMat (toQuat q), quatRotMat_mem_SO3 (normSq_toQuat q)⟩

/-- Definitional expansion of `unitQuatToSO3`. -/
theorem unitQuatToSO3_def (q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (unitQuatToSO3 q : Matrix (Fin 3) (Fin 3) ℝ) =
      !![q.1 0 ^ 2 + q.1 1 ^ 2 - q.1 2 ^ 2 - q.1 3 ^ 2, 2 * (q.1 1 * q.1 2 - q.1 0 * q.1 3),
          2 * (q.1 1 * q.1 3 + q.1 0 * q.1 2);
        2 * (q.1 1 * q.1 2 + q.1 0 * q.1 3), q.1 0 ^ 2 - q.1 1 ^ 2 + q.1 2 ^ 2 - q.1 3 ^ 2,
          2 * (q.1 2 * q.1 3 - q.1 0 * q.1 1);
        2 * (q.1 1 * q.1 3 - q.1 0 * q.1 2), 2 * (q.1 2 * q.1 3 + q.1 0 * q.1 1),
          q.1 0 ^ 2 - q.1 1 ^ 2 - q.1 2 ^ 2 + q.1 3 ^ 2] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Entrywise formula for `unitQuatToSO3` in ambient coordinates `(q 0, q 1, q 2, q 3)`. -/
@[simp, grind =]
theorem unitQuatToSO3_apply (q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (i j : Fin 3) :
    (unitQuatToSO3 q : Matrix (Fin 3) (Fin 3) ℝ) i j =
      !![q.1 0 ^ 2 + q.1 1 ^ 2 - q.1 2 ^ 2 - q.1 3 ^ 2, 2 * (q.1 1 * q.1 2 - q.1 0 * q.1 3),
          2 * (q.1 1 * q.1 3 + q.1 0 * q.1 2);
        2 * (q.1 1 * q.1 2 + q.1 0 * q.1 3), q.1 0 ^ 2 - q.1 1 ^ 2 + q.1 2 ^ 2 - q.1 3 ^ 2,
          2 * (q.1 2 * q.1 3 - q.1 0 * q.1 1);
        2 * (q.1 1 * q.1 3 - q.1 0 * q.1 2), 2 * (q.1 2 * q.1 3 + q.1 0 * q.1 1),
          q.1 0 ^ 2 - q.1 1 ^ 2 - q.1 2 ^ 2 + q.1 3 ^ 2] i j := by
  rw [unitQuatToSO3_def]

/-- Antipodal invariance of the double cover: `unitQuatToSO3 (-q) = unitQuatToSO3 q`. -/
theorem unitQuatToSO3_neg (q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    unitQuatToSO3 (-q) = unitQuatToSO3 q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unitQuatToSO3_apply, coe_neg_sphere]

/-- Exact 2-to-1 fiber characterization of `unitQuatToSO3`: two points of $S^3$ have the same
image in $\mathrm{SO}(3)$ iff they are equal or antipodal. -/
theorem unitQuatToSO3_eq_iff (q₁ q₂ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    unitQuatToSO3 q₁ = unitQuatToSO3 q₂ ↔ q₁ = q₂ ∨ q₁ = -q₂ := by
  constructor
  · intro h
    have hmat : quatRotMat (toQuat q₁ * star (toQuat q₂)) = 1 := by
      have h1 : quatRotMat (toQuat q₁) = quatRotMat (toQuat q₂) := congrArg Subtype.val h
      rw [quatRotMat_mul, h1, ← quatRotMat_mul, Quaternion.self_mul_star, normSq_toQuat q₂,
        Quaternion.coe_one, quatRotMat_one]
    set u := toQuat q₁ * star (toQuat q₂)
    have hun : u.re ^ 2 + u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2 = 1 := by
      have hn : u.normSq = 1 := by
        simp only [u, map_mul, Quaternion.normSq_star, normSq_toQuat, mul_one]
      simpa only [Quaternion.normSq_def', ← sq] using hn
    have h00 : u.re ^ 2 + u.imI ^ 2 - u.imJ ^ 2 - u.imK ^ 2 = 1 := by
      simpa [quatRotMat] using congrFun₂ hmat 0 0
    have h11 : u.re ^ 2 - u.imI ^ 2 + u.imJ ^ 2 - u.imK ^ 2 = 1 := by
      simpa [quatRotMat] using congrFun₂ hmat 1 1
    have h22 : u.re ^ 2 - u.imI ^ 2 - u.imJ ^ 2 + u.imK ^ 2 = 1 := by
      simpa [quatRotMat] using congrFun₂ hmat 2 2
    have himI : u.imI = 0 := by nlinarith
    have himJ : u.imJ = 0 := by nlinarith
    have himK : u.imK = 0 := by nlinarith
    have hre : u.re = 1 ∨ u.re = -1 := sq_eq_one_iff.mp (by nlinarith)
    have hmul_q₂ : u * toQuat q₂ = toQuat q₁ := by
      dsimp only [u]
      rw [mul_assoc, Quaternion.star_mul_self, normSq_toQuat, Quaternion.coe_one, mul_one]
    rcases hre with hre1 | hre1
    · left
      have hu1 : u = 1 := by ext <;> simp [hre1, himI, himJ, himK]
      rw [hu1, one_mul] at hmul_q₂
      exact Subtype.ext (Quaternion.linearIsometryEquivTuple.symm.injective hmul_q₂.symm)
    · right
      have hu1 : u = -1 := by ext <;> simp [hre1, himI, himJ, himK]
      rw [hu1, neg_one_mul] at hmul_q₂
      dsimp only [toQuat] at hmul_q₂
      exact Subtype.ext (Quaternion.linearIsometryEquivTuple.symm.injective
        (by rw [coe_neg_sphere, map_neg, hmul_q₂]))
  · rintro (rfl | rfl)
    · exact rfl
    · exact unitQuatToSO3_neg q₂

/-- Hopf parametrization of the unit 3-sphere $S^3 \subset \mathbb{R}^4$. -/
@[expose] noncomputable def hopfS3Point (θ φPlus φMinus : ℝ) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨!₂[Real.cos (θ / 2) * Real.cos (φPlus / 2), Real.sin (θ / 2) * Real.cos (φMinus / 2),
      Real.sin (θ / 2) * Real.sin (φMinus / 2), Real.cos (θ / 2) * Real.sin (φPlus / 2)], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    have hsq :
        (Real.cos (θ / 2) * Real.cos (φPlus / 2)) ^ 2 +
          (Real.sin (θ / 2) * Real.cos (φMinus / 2)) ^ 2 +
          (Real.sin (θ / 2) * Real.sin (φMinus / 2)) ^ 2 +
          (Real.cos (θ / 2) * Real.sin (φPlus / 2)) ^ 2 = 1 := by
      linear_combination Real.cos (θ / 2) ^ 2 * Real.cos_sq_add_sin_sq (φPlus / 2) +
        Real.sin (θ / 2) ^ 2 * Real.cos_sq_add_sin_sq (φMinus / 2) +
        Real.cos_sq_add_sin_sq (θ / 2)
    simp [Fin.sum_univ_four, hsq]⟩

/-- Ambient coordinate evaluation of `hopfS3Point`. -/
@[simp, grind =]
theorem hopfS3Point_apply (θ φPlus φMinus : ℝ) :
    (hopfS3Point θ φPlus φMinus : EuclideanSpace ℝ (Fin 4)) =
      !₂[Real.cos (θ / 2) * Real.cos (φPlus / 2), Real.sin (θ / 2) * Real.cos (φMinus / 2),
        Real.sin (θ / 2) * Real.sin (φMinus / 2), Real.cos (θ / 2) * Real.sin (φPlus / 2)] :=
  rfl

private noncomputable def quatZ (α : ℝ) : ℍ := ⟨Real.cos (α / 2), 0, 0, Real.sin (α / 2)⟩
private noncomputable def quatX (θ : ℝ) : ℍ := ⟨Real.cos (θ / 2), Real.sin (θ / 2), 0, 0⟩

private lemma quatRotMat_quatZ (α : ℝ) : quatRotMat (quatZ α) = Dynamics.rotMatZ α := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatRotMat, quatZ, Dynamics.rotMatZ_apply]
  · linear_combination cos_half_sq_sub_sin_half_sq α
  · linear_combination two_sin_half_cos_half α
  · linear_combination two_sin_half_cos_half α
  · linear_combination cos_half_sq_sub_sin_half_sq α

private lemma quatRotMat_quatX (θ : ℝ) : quatRotMat (quatX θ) = Dynamics.rotMatX θ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatRotMat, quatX, Dynamics.rotMatX_apply]
  · linear_combination cos_half_sq_sub_sin_half_sq θ
  · linear_combination two_sin_half_cos_half θ
  · linear_combination two_sin_half_cos_half θ
  · linear_combination cos_half_sq_sub_sin_half_sq θ

private lemma toQuat_hopfS3Point (φ θ ψ : ℝ) :
    toQuat (hopfS3Point θ (φ + ψ) (φ - ψ)) = quatZ φ * quatX θ * quatZ ψ := by
  have hplus : (φ + ψ) / 2 = φ / 2 + ψ / 2 := by ring
  have hminus : (φ - ψ) / 2 = φ / 2 - ψ / 2 := by ring
  ext <;> simp only [toQuat, hopfS3Point_apply, Quaternion.linearIsometryEquivTuple_symm_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, quatZ, quatX, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, hplus, hminus, Real.cos_add, Real.sin_add,
    Real.cos_sub, Real.sin_sub] <;> ring

/-- Compatibility of the double cover $S^3 \to \mathrm{SO}(3)$ with the Hopf parametrization and
$Z$–$X$–$Z$ Euler angles: `unitQuatToSO3 (hopfS3Point θ (φ + ψ) (φ - ψ)) = eulerZXZ φ θ ψ`. -/
theorem unitQuatToSO3_hopfS3Point (φ θ ψ : ℝ) :
    unitQuatToSO3 (hopfS3Point θ (φ + ψ) (φ - ψ)) =
      ⟨Dynamics.eulerZXZ φ θ ψ, Dynamics.eulerZXZ_mem_specialOrthogonalGroup φ θ ψ⟩ := by
  ext i j
  change quatRotMat (toQuat (hopfS3Point θ (φ + ψ) (φ - ψ))) i j = Dynamics.eulerZXZ φ θ ψ i j
  rw [toQuat_hopfS3Point, quatRotMat_mul, quatRotMat_mul, quatRotMat_quatZ, quatRotMat_quatX,
    quatRotMat_quatZ, Dynamics.eulerZXZ_def]

/-- Surjectivity of the double covering map `unitQuatToSO3 : S³ → SO(3)`. -/
theorem unitQuatToSO3_surjective : Function.Surjective unitQuatToSO3 := by
  intro R
  obtain ⟨φ, θ, ψ, _, _, hR⟩ := Dynamics.exists_eulerZXZ_eq R.2
  refine ⟨hopfS3Point θ (φ + ψ) (φ - ψ), Subtype.ext ?_⟩
  simpa [hR] using congrArg Subtype.val (unitQuatToSO3_hopfS3Point φ θ ψ)

private noncomputable def hopfS3Tangent (θ φPlus φMinus θ' φp' φm' : ℝ) :
    EuclideanSpace ℝ (Fin 4) :=
  !₂[-(θ' / 2) * Real.sin (θ / 2) * Real.cos (φPlus / 2) -
        (φp' / 2) * Real.cos (θ / 2) * Real.sin (φPlus / 2),
      (θ' / 2) * Real.cos (θ / 2) * Real.cos (φMinus / 2) -
        (φm' / 2) * Real.sin (θ / 2) * Real.sin (φMinus / 2),
      (θ' / 2) * Real.cos (θ / 2) * Real.sin (φMinus / 2) +
        (φm' / 2) * Real.sin (θ / 2) * Real.cos (φMinus / 2),
      -(θ' / 2) * Real.sin (θ / 2) * Real.sin (φPlus / 2) +
        (φp' / 2) * Real.cos (θ / 2) * Real.cos (φPlus / 2)]

private lemma hasDerivAt_hopfS3Point_coe {φ θ ψ : ℝ → ℝ} {φ' θ' ψ' t : ℝ}
    (hφ : HasDerivAt φ φ' t) (hθ : HasDerivAt θ θ' t) (hψ : HasDerivAt ψ ψ' t) :
    HasDerivAt (fun s ↦ (hopfS3Point (θ s) (φ s + ψ s) (φ s - ψ s) : EuclideanSpace ℝ (Fin 4)))
      (hopfS3Tangent (θ t) (φ t + ψ t) (φ t - ψ t) θ' (φ' + ψ') (φ' - ψ')) t := by
  have hθ2 : HasDerivAt (fun s ↦ θ s / 2) (θ' / 2) t := hθ.div_const 2
  have hp2 : HasDerivAt (fun s ↦ (φ s + ψ s) / 2) ((φ' + ψ') / 2) t := (hφ.add hψ).div_const 2
  have hm2 : HasDerivAt (fun s ↦ (φ s - ψ s) / 2) ((φ' - ψ') / 2) t := (hφ.sub hψ).div_const 2
  have hpi : HasDerivAt
      (fun s ↦ ((hopfS3Point (θ s) (φ s + ψ s) (φ s - ψ s) :
        EuclideanSpace ℝ (Fin 4)) : Fin 4 → ℝ))
      (hopfS3Tangent (θ t) (φ t + ψ t) (φ t - ψ t) θ' (φ' + ψ') (φ' - ψ') : Fin 4 → ℝ) t := by
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    · simpa [hopfS3Tangent] using (hθ2.cos.fun_mul hp2.cos).congr_deriv (by ring)
    · simpa [hopfS3Tangent] using (hθ2.sin.fun_mul hm2.cos).congr_deriv (by ring)
    · simpa [hopfS3Tangent] using (hθ2.sin.fun_mul hm2.sin).congr_deriv (by ring)
    · simpa [hopfS3Tangent] using (hθ2.cos.fun_mul hp2.sin).congr_deriv (by ring)
  exact ((WithLp.linearEquiv 2 ℝ
    (Fin 4 → ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hpi)

/-- Ambient Euclidean metric pullback: along any differentiable Euler-angle curve, the squared
ambient speed on $S^3(2\sqrt{I_1})$ equals $2 T_{\mathrm{rot}}$ for $I_3 = I_1$. -/
theorem norm_deriv_hopfS3Point_eq (I₁ : ℝ) {φ θ ψ : ℝ → ℝ} {φ' θ' ψ' t : ℝ}
    (hφ : HasDerivAt φ φ' t) (hθ : HasDerivAt θ θ' t) (hψ : HasDerivAt ψ ψ' t) :
    (1 / 2 : ℝ) * (2 * Real.sqrt (max 0 I₁)) ^ 2 *
        ‖deriv (fun s ↦ (hopfS3Point (θ s) (φ s + ψ s) (φ s - ψ s) :
          EuclideanSpace ℝ (Fin 4))) t‖ ^ 2 =
      lagrangeRotKinetic (max 0 I₁) (max 0 I₁) (θ t) ![φ', θ', ψ'] := by
  rw [(hasDerivAt_hopfS3Point_coe hφ hθ hψ).deriv]
  have hnorm2 :
      ‖hopfS3Tangent (θ t) (φ t + ψ t) (φ t - ψ t) θ' (φ' + ψ') (φ' - ψ')‖ ^ 2 =
        (1 / 4 : ℝ) * (θ' ^ 2 + φ' ^ 2 + ψ' ^ 2 + 2 * Real.cos (θ t) * φ' * ψ') := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [hopfS3Tangent, Real.norm_eq_abs, sq_abs, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination
      ((θ' / 2) ^ 2 * Real.sin (θ t / 2) ^ 2 + ((φ' + ψ') / 2) ^ 2 * Real.cos (θ t / 2) ^ 2) *
        Real.cos_sq_add_sin_sq ((φ t + ψ t) / 2) +
      ((θ' / 2) ^ 2 * Real.cos (θ t / 2) ^ 2 + ((φ' - ψ') / 2) ^ 2 * Real.sin (θ t / 2) ^ 2) *
        Real.cos_sq_add_sin_sq ((φ t - ψ t) / 2) +
      ((θ' / 2) ^ 2 + (φ' / 2) ^ 2 + (ψ' / 2) ^ 2) * Real.sin_sq_add_cos_sq (θ t / 2) +
      (1 / 2 : ℝ) * φ' * ψ' * cos_half_sq_sub_sin_half_sq (θ t)
  have hsq : (2 * Real.sqrt (max 0 I₁)) ^ 2 = 4 * max 0 I₁ := by
    rw [mul_pow, Real.sq_sqrt (le_max_left 0 I₁)]; norm_num
  rw [hnorm2, hsq, lagrangeRotKinetic_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  linear_combination -((1 / 2 : ℝ) * max 0 I₁ * φ' ^ 2) * Real.sin_sq_add_cos_sq (θ t)

private lemma mdifferentiableAt_codRestrict_sphere {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = n + 1)]
    {f : ℝ → sphere (0 : E) 1} {t : ℝ} (hf : DifferentiableAt ℝ (fun s ↦ (f s : E)) t) :
    MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) f t := by
  rw [mdifferentiableAt_iff]
  refine ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hf.continuousAt, ?_⟩
  simp only [extChartAt, chartAt, ChartedSpace.chartAt]
  let U : (ℝ ∙ (-(f t) : E))ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n
      (ne_zero_of_mem_unit_sphere (-f t))).repr
  have hmem : (f t : E) ∈ {x : E | innerSL ℝ (-(f t : E)) x ≠ (1 : ℝ)} := by
    change ⟪-(f t : E), (f t : E)⟫_ℝ ≠ 1
    rw [inner_neg_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (f t), one_pow]
    norm_num
  have hst : DifferentiableAt ℝ (stereoToFun (-(f t : E))) (f t : E) :=
    (contDiffOn_stereoToFun (n := 1) |>.contDiffAt
      ((isOpen_ne.preimage (innerSL ℝ (-(f t : E))).continuous).mem_nhds hmem)).differentiableAt
      one_ne_zero
  exact ((U.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt).comp _ hst).comp t
    hf |>.differentiableWithinAt

/-- Intrinsic Riemannian metric pullback: for $I_1 > 0$, half the squared Riemannian speed of
$s \mapsto \mathrm{hopfS3Point}(\theta(s), \varphi(s) + \psi(s), \varphi(s) - \psi(s))$ with
respect to `TauCeti.sphereRoundMetricOfRadius (2 * Real.sqrt I₁)` equals
`lagrangeRotKinetic I₁ I₁ (θ t) ![φ', θ', ψ']`. -/
theorem roundS3_inner_mfderiv_hopfS3Point {I₁ : ℝ} (hI₁ : 0 < I₁)
    {φ θ ψ : ℝ → ℝ} {φ' θ' ψ' t : ℝ}
    (hφ : HasDerivAt φ φ' t) (hθ : HasDerivAt θ θ' t) (hψ : HasDerivAt ψ ψ' t) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      TauCeti.finrank_euclideanSpace_fin_succ_fact 3
    let γ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
      fun s ↦ hopfS3Point (θ s) (φ s + ψ s) (φ s - ψ s)
    let v : TangentSpace (𝓡 3) (γ t) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1
    (1 / 2 : ℝ) * (TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin 4)) (n := 3)
        (2 * Real.sqrt I₁) (by positivity)).inner (γ t) v v =
      lagrangeRotKinetic I₁ I₁ (θ t) ![φ', θ', ψ'] := by
  intro _ γ v
  have hcoe_diff : DifferentiableAt ℝ (fun s ↦ (γ s : EuclideanSpace ℝ (Fin 4))) t :=
    (hasDerivAt_hopfS3Point_coe hφ hθ hψ).differentiableAt
  have hγ_mdiff : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ t :=
    mdifferentiableAt_codRestrict_sphere hcoe_diff
  have hi_mdiff : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) (γ t) :=
    (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 4)) (n := 3) (m := 1)
      (γ t)).mdifferentiableAt one_ne_zero
  have hcomp : mvfderiv (𝓡 3) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      EuclideanSpace ℝ (Fin 4)) (γ t) v =
      deriv (fun s ↦ (γ s : EuclideanSpace ℝ (Fin 4))) t := by
    rw [mvfderiv_apply_eq_mfderiv_apply, ← ContinuousLinearMap.comp_apply,
      ← mfderiv_comp t hi_mdiff hγ_mdiff]
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (fun s ↦ (γ s : EuclideanSpace ℝ (Fin 4))) t 1 = _
    rw [mfderiv_eq_fderiv]; exact fderiv_apply_one_eq_deriv
  rw [TauCeti.sphereRoundMetricOfRadius_inner, TauCeti.inner_tangentSpace_sphere, hcomp,
    real_inner_self_eq_norm_sq, ← mul_assoc]
  have hmax : max 0 I₁ = I₁ := max_eq_right hI₁.le
  dsimp only [γ]
  simpa [hmax] using norm_deriv_hopfS3Point_eq I₁ hφ hθ hψ

end RoundMetricAndDoubleCover

/-! ### 2. Hopf symplectic transformation and Hamiltonian `eqn:Ham` -/

section HopfSymplectic

/-- Linear coordinate equivalence $(\varphi, \theta, \psi) \mapsto (\varphi + \psi, \theta,
\varphi - \psi)$ introducing Hopf angles $\varphi_\pm = \varphi \pm \psi$. -/
@[expose] noncomputable def hopfAngleEquiv : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) where
  toFun q := ![q 0 + q 2, q 1, q 0 - q 2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring
  invFun u := ![(u 0 + u 2) / 2, u 1, (u 0 - u 2) / 2]
  left_inv q := by ext i; fin_cases i <;> simp
  right_inv u := by ext i; fin_cases i <;> simp <;> ring
  continuous_toFun := continuous_pi fun i ↦ by fin_cases i <;> fun_prop
  continuous_invFun := continuous_pi fun i ↦ by fin_cases i <;> fun_prop

/-- Evaluation formula for `hopfAngleEquiv`. -/
@[simp, grind =]
theorem hopfAngleEquiv_apply (q : Fin 3 → ℝ) :
    hopfAngleEquiv q = ![q 0 + q 2, q 1, q 0 - q 2] := rfl

/-- Inverse evaluation formula for `hopfAngleEquiv`. -/
@[simp, grind =]
theorem hopfAngleEquiv_symm_apply (u : Fin 3 → ℝ) :
    hopfAngleEquiv.symm u = ![(u 0 + u 2) / 2, u 1, (u 0 - u 2) / 2] := rfl

/-- Cotangent lift of `hopfAngleEquiv` to phase space
`(Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)`. -/
@[expose] noncomputable def hopfPhaseEquiv :
    ((Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)) ≃L[ℝ]
      ((Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)) :=
  hopfAngleEquiv.cotangent

/-- Definitional expansion of `hopfPhaseEquiv`. -/
theorem hopfPhaseEquiv_def : hopfPhaseEquiv = hopfAngleEquiv.cotangent := rfl

/-- First component of `hopfPhaseEquiv`. -/
@[simp, grind =]
theorem hopfPhaseEquiv_fst (z : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)) :
    (hopfPhaseEquiv z).1 = hopfAngleEquiv z.1 := by
  rw [hopfPhaseEquiv_def, ContinuousLinearEquiv.cotangent_apply_fst]

/-- Second component of `hopfPhaseEquiv` evaluated on `w`. -/
@[simp, grind =]
theorem hopfPhaseEquiv_snd_apply (z : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)) (w : Fin 3 → ℝ) :
    (hopfPhaseEquiv z).2 w = z.2 (hopfAngleEquiv.symm w) := by
  rw [hopfPhaseEquiv_def, ContinuousLinearEquiv.cotangent_apply_snd_apply]

/-- `hopfPhaseEquiv` is a linear symplectomorphism preserving
`TauCeti.strongDualCotangentSymplecticForm`. -/
theorem isSymplectomorphism_hopfPhaseEquiv :
    TauCeti.SymplecticForm.IsSymplectomorphism
      TauCeti.strongDualCotangentSymplecticForm TauCeti.strongDualCotangentSymplecticForm
      hopfPhaseEquiv.toLinearEquiv :=
  hopfAngleEquiv.isSymplectomorphism_cotangent

/-- Pointwise preservation of `TauCeti.strongDualCotangentSymplecticForm` by `hopfPhaseEquiv`. -/
theorem strongDualCotangentSymplecticForm_hopfPhaseEquiv
    (x y : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)) :
    TauCeti.strongDualCotangentSymplecticForm (hopfPhaseEquiv x) (hopfPhaseEquiv y) =
      TauCeti.strongDualCotangentSymplecticForm x y :=
  hopfAngleEquiv.strongDualCotangentSymplecticForm_cotangent x y

private lemma hopfAngleEquiv_symm_single_zero :
    hopfAngleEquiv.symm (Pi.single 0 1) =
      (1 / 2 : ℝ) • Pi.single 0 1 + (1 / 2 : ℝ) • Pi.single 2 1 := by
  ext i; fin_cases i <;> simp

private lemma hopfAngleEquiv_symm_single_one :
    hopfAngleEquiv.symm (Pi.single 1 1) = Pi.single 1 1 := by
  ext i; fin_cases i <;> simp

private lemma hopfAngleEquiv_symm_single_two :
    hopfAngleEquiv.symm (Pi.single 2 1) =
      (1 / 2 : ℝ) • Pi.single 0 1 - (1 / 2 : ℝ) • Pi.single 2 1 := by
  ext i; fin_cases i <;> simp; norm_num

/-- Momentum $p_+ = (p_\varphi + p_\psi)/2$ under `hopfPhaseEquiv`. -/
theorem hopfPhaseEquiv_snd_single_zero (z : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)) :
    (hopfPhaseEquiv z).2 (Pi.single 0 1) =
      (z.2 (Pi.single 0 1) + z.2 (Pi.single 2 1)) / 2 := by
  rw [hopfPhaseEquiv_snd_apply, hopfAngleEquiv_symm_single_zero, map_add, map_smul, map_smul]
  simp only [smul_eq_mul]; ring

/-- Momentum $p_\theta$ is invariant under `hopfPhaseEquiv`. -/
theorem hopfPhaseEquiv_snd_single_one (z : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)) :
    (hopfPhaseEquiv z).2 (Pi.single 1 1) = z.2 (Pi.single 1 1) := by
  rw [hopfPhaseEquiv_snd_apply, hopfAngleEquiv_symm_single_one]

/-- Momentum $p_- = (p_\varphi - p_\psi)/2$ under `hopfPhaseEquiv`. -/
theorem hopfPhaseEquiv_snd_single_two (z : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)) :
    (hopfPhaseEquiv z).2 (Pi.single 2 1) =
      (z.2 (Pi.single 0 1) - z.2 (Pi.single 2 1)) / 2 := by
  rw [hopfPhaseEquiv_snd_apply, hopfAngleEquiv_symm_single_two, map_sub, map_smul, map_smul]
  simp only [smul_eq_mul]; ring

/-- Lagrange-top Hamiltonian in Hopf momenta $p_{\mathrm{hopf}} = (p_+, p_\theta, p_-)$. -/
@[expose] noncomputable def lagrangeTopHopfHam (I₁ I₃ : ℝ) (U : ℝ → ℝ) (θ : ℝ)
    (pHopf : Fin 3 → ℝ) : ℝ :=
  (1 / (2 * I₁)) *
      (pHopf 1 ^ 2 + pHopf 0 ^ 2 / Real.cos (θ / 2) ^ 2 + pHopf 2 ^ 2 / Real.sin (θ / 2) ^ 2) +
    (1 / 2 : ℝ) * (1 / I₃ - 1 / I₁) * (pHopf 0 - pHopf 2) ^ 2 + U (Real.cos θ)

/-- Definitional expansion of `lagrangeTopHopfHam`. -/
theorem lagrangeTopHopfHam_def (I₁ I₃ : ℝ) (U : ℝ → ℝ) (θ : ℝ) (pHopf : Fin 3 → ℝ) :
    lagrangeTopHopfHam I₁ I₃ U θ pHopf = (1 / (2 * I₁)) *
      (pHopf 1 ^ 2 + pHopf 0 ^ 2 / Real.cos (θ / 2) ^ 2 + pHopf 2 ^ 2 / Real.sin (θ / 2) ^ 2) +
      (1 / 2 : ℝ) * (1 / I₃ - 1 / I₁) * (pHopf 0 - pHopf 2) ^ 2 + U (Real.cos θ) := rfl

/-- Evaluation formula for `lagrangeTopHopfHam`. -/
@[simp, grind =]
theorem lagrangeTopHopfHam_apply (I₁ I₃ : ℝ) (U : ℝ → ℝ) (θ : ℝ) (pHopf : Fin 3 → ℝ) :
    lagrangeTopHopfHam I₁ I₃ U θ pHopf = (1 / (2 * I₁)) *
      (pHopf 1 ^ 2 + pHopf 0 ^ 2 / Real.cos (θ / 2) ^ 2 + pHopf 2 ^ 2 / Real.sin (θ / 2) ^ 2) +
      (1 / 2 : ℝ) * (1 / I₃ - 1 / I₁) * (pHopf 0 - pHopf 2) ^ 2 + U (Real.cos θ) := rfl

private lemma sin_ne_zero_iff_half {θ : ℝ} :
    Real.sin θ ≠ 0 ↔ Real.sin (θ / 2) ≠ 0 ∧ Real.cos (θ / 2) ≠ 0 := by
  rw [← two_sin_half_cos_half θ]; simp [mul_eq_zero, not_or]

private lemma hopf_kinetic_eq_euler_kinetic {θ : ℝ} (hsin : Real.sin θ ≠ 0) (p₀ p₂ : ℝ) :
    ((p₀ + p₂) / 2) ^ 2 / Real.cos (θ / 2) ^ 2 +
        ((p₀ - p₂) / 2) ^ 2 / Real.sin (θ / 2) ^ 2 =
      (1 / Real.sin θ ^ 2) * (p₀ ^ 2 + p₂ ^ 2 - 2 * p₀ * p₂ * Real.cos θ) := by
  obtain ⟨hs, hc⟩ := sin_ne_zero_iff_half.mp hsin
  rw [← two_sin_half_cos_half θ, ← cos_half_sq_sub_sin_half_sq θ]
  field_simp [hs, hc]
  linear_combination (p₀ ^ 2 + p₂ ^ 2) * Real.sin_sq_add_cos_sq (θ / 2)

/-- Equivalence between `lagrangeTopHopfHam` and `lagrangeTopHam` away from $\sin\theta = 0$. -/
theorem lagrangeTopHopfHam_eq_lagrangeTopHam (I₁ I₃ : ℝ) (U : ℝ → ℝ) {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (p : Fin 3 → ℝ) :
    lagrangeTopHopfHam I₁ I₃ U θ ![(p 0 + p 2) / 2, p 1, (p 0 - p 2) / 2] =
      lagrangeTopHam I₁ I₃ U θ p := by
  simp only [lagrangeTopHopfHam_apply, lagrangeTopHam_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [add_assoc (p 1 ^ 2), hopf_kinetic_eq_euler_kinetic hsin (p 0) (p 2)]
  ring

/-- Phase-space equivalence of `lagrangeTopHopfHam` under `hopfPhaseEquiv` and
`lagrangeTopPhaseHam`. -/
theorem lagrangeTopHopfHam_hopfPhaseEquiv (I₁ I₃ : ℝ) (U : ℝ → ℝ)
    {z : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)} (hsin : Real.sin (z.1 1) ≠ 0) :
    lagrangeTopHopfHam I₁ I₃ U ((hopfPhaseEquiv z).1 1)
        (fun i ↦ (hopfPhaseEquiv z).2 (Pi.single i 1)) =
      lagrangeTopPhaseHam I₁ I₃ U z := by
  have hq : (hopfPhaseEquiv z).1 1 = z.1 1 := by simp
  have hp : (fun i : Fin 3 ↦ (hopfPhaseEquiv z).2 (Pi.single i 1)) =
      ![(z.2 (Pi.single 0 1) + z.2 (Pi.single 2 1)) / 2, z.2 (Pi.single 1 1),
        (z.2 (Pi.single 0 1) - z.2 (Pi.single 2 1)) / 2] := by
    ext i; fin_cases i
    · exact hopfPhaseEquiv_snd_single_zero z
    · exact hopfPhaseEquiv_snd_single_one z
    · exact hopfPhaseEquiv_snd_single_two z
  rw [hq, hp, lagrangeTopHopfHam_eq_lagrangeTopHam I₁ I₃ U hsin (fun i ↦ z.2 (Pi.single i 1)),
    lagrangeTopPhaseHam_apply]

/-- Reduced Hopf effective potential
$U_{\mathrm{eff}}(\cos\theta) = \frac{p_+^2}{2\cos^2(\theta/2)} +
\frac{p_-^2}{2\sin^2(\theta/2)} + I_1 U(\cos\theta)$ after time scaling $\tau = t / I_1$. -/
@[expose] noncomputable def lagrangeTopHopfEffPot (I₁ : ℝ) (U : ℝ → ℝ)
    (pPlus pMinus θ : ℝ) : ℝ :=
  pPlus ^ 2 / (2 * Real.cos (θ / 2) ^ 2) + pMinus ^ 2 / (2 * Real.sin (θ / 2) ^ 2) +
    I₁ * U (Real.cos θ)

/-- Definitional expansion of `lagrangeTopHopfEffPot`. -/
theorem lagrangeTopHopfEffPot_def (I₁ : ℝ) (U : ℝ → ℝ) (pPlus pMinus θ : ℝ) :
    lagrangeTopHopfEffPot I₁ U pPlus pMinus θ =
      pPlus ^ 2 / (2 * Real.cos (θ / 2) ^ 2) + pMinus ^ 2 / (2 * Real.sin (θ / 2) ^ 2) +
        I₁ * U (Real.cos θ) := rfl

/-- Evaluation formula for `lagrangeTopHopfEffPot`. -/
@[simp, grind =]
theorem lagrangeTopHopfEffPot_apply (I₁ : ℝ) (U : ℝ → ℝ) (pPlus pMinus θ : ℝ) :
    lagrangeTopHopfEffPot I₁ U pPlus pMinus θ =
      pPlus ^ 2 / (2 * Real.cos (θ / 2) ^ 2) + pMinus ^ 2 / (2 * Real.sin (θ / 2) ^ 2) +
        I₁ * U (Real.cos θ) := rfl

/-- Exact relation between `lagrangeTopHopfEffPot` and `lagrangeTopEffPot` away from
$\sin\theta = 0$ and $I_1 = 0$. -/
theorem lagrangeTopHopfEffPot_eq_mul_lagrangeTopEffPot_sub {I₁ : ℝ} (hI₁ : I₁ ≠ 0) (I₃ : ℝ)
    (U : ℝ → ℝ) (pPlus pMinus : ℝ) {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    lagrangeTopHopfEffPot I₁ U pPlus pMinus θ =
      I₁ * lagrangeTopEffPot I₁ I₃ U (pPlus + pMinus) (pPlus - pMinus) θ -
        I₁ * lagrangeTopAsymmetry I₁ I₃ (pPlus - pMinus) := by
  have hkin := hopf_kinetic_eq_euler_kinetic hsin (pPlus + pMinus) (pPlus - pMinus)
  rw [show (pPlus + pMinus + (pPlus - pMinus)) / 2 = pPlus by ring,
    show (pPlus + pMinus - (pPlus - pMinus)) / 2 = pMinus by ring] at hkin
  simp only [lagrangeTopHopfEffPot_apply, lagrangeTopEffPot_apply, lagrangeTopAsymmetry_apply]
  have hk : pPlus ^ 2 / (2 * Real.cos (θ / 2) ^ 2) + pMinus ^ 2 / (2 * Real.sin (θ / 2) ^ 2) =
      (1 / 2 : ℝ) * (1 / Real.sin θ ^ 2 * ((pPlus + pMinus) ^ 2 + (pPlus - pMinus) ^ 2 -
        2 * (pPlus + pMinus) * (pPlus - pMinus) * Real.cos θ)) := by rw [← hkin]; ring
  rw [hk]; field_simp [hI₁]; ring

/-- Exact derivative relation between `lagrangeTopHopfEffPot` and `lagrangeTopEffPot` away from
$\sin\theta = 0$ and $I_1 = 0$. -/
theorem deriv_lagrangeTopHopfEffPot_eq_mul_deriv_lagrangeTopEffPot {I₁ : ℝ} (hI₁ : I₁ ≠ 0)
    (I₃ : ℝ) (U : ℝ → ℝ) (pPlus pMinus : ℝ) {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    deriv (lagrangeTopHopfEffPot I₁ U pPlus pMinus) θ =
      I₁ * deriv (lagrangeTopEffPot I₁ I₃ U (pPlus + pMinus) (pPlus - pMinus)) θ := by
  have hev : lagrangeTopHopfEffPot I₁ U pPlus pMinus =ᶠ[𝓝 θ] fun x ↦
      I₁ * lagrangeTopEffPot I₁ I₃ U (pPlus + pMinus) (pPlus - pMinus) x -
        I₁ * lagrangeTopAsymmetry I₁ I₃ (pPlus - pMinus) := by
    filter_upwards [(isOpen_ne.preimage Real.continuous_sin).mem_nhds hsin] with x hx
    exact lagrangeTopHopfEffPot_eq_mul_lagrangeTopEffPot_sub hI₁ I₃ U pPlus pMinus hx
  rw [hev.deriv_eq, deriv_sub_const, deriv_const_mul_field]

end HopfSymplectic

/-! ### 3. Theorem 1: Harmonic Lagrange top $\leftrightarrow$ Trigonometric $P_V$ and $P_V$ -/

section TheoremOne

/-- Time-dependent harmonic potential $U(t, z) = -(\frac{1}{2} \gamma e^{t/I_1} z +
\frac{1}{4} \delta e^{2 t / I_1} z^2) / I_1$ matching trigonometric $P_V$. -/
@[expose] noncomputable def harmonicLagrangeTimePot (γ δ I₁ t z : ℝ) : ℝ :=
  harmonicPotential (-(γ * Real.exp (t / I₁)) / (2 * I₁))
    (-(δ * Real.exp (2 * t / I₁)) / (4 * I₁)) z

/-- Definitional expansion of `harmonicLagrangeTimePot`. -/
theorem harmonicLagrangeTimePot_def (γ δ I₁ t z : ℝ) :
    harmonicLagrangeTimePot γ δ I₁ t z =
      harmonicPotential (-(γ * Real.exp (t / I₁)) / (2 * I₁))
        (-(δ * Real.exp (2 * t / I₁)) / (4 * I₁)) z := rfl

/-- Evaluation formula for `harmonicLagrangeTimePot`. -/
@[simp, grind =]
theorem harmonicLagrangeTimePot_apply (γ δ I₁ t z : ℝ) :
    harmonicLagrangeTimePot γ δ I₁ t z =
      -(γ * Real.exp (t / I₁)) / (2 * I₁) * z +
        -(δ * Real.exp (2 * t / I₁)) / (4 * I₁) * z ^ 2 := rfl

/-- Matching `lagrangeTopHopfEffPot` with the trigonometric $P_V$ potential `V_trig`. -/
theorem lagrangeTopHopfEffPot_harmonicLagrangeTimePot {I₁ : ℝ} (hI₁ : I₁ ≠ 0)
    (γ δ pPlus pMinus t θ : ℝ) :
    lagrangeTopHopfEffPot I₁ (harmonicLagrangeTimePot γ δ I₁ t) pPlus pMinus θ =
      V_trig (-pMinus ^ 2) (-pPlus ^ 2) γ δ (t / I₁) θ := by
  simp only [lagrangeTopHopfEffPot_apply, harmonicLagrangeTimePot_apply, V_trig_def]
  rw [show 2 * (t / I₁) = 2 * t / I₁ by ring]; field_simp [hI₁]; ring

private lemma deriv_lagrangeTopEffPot_harmonicLagrangeTimePot {I₁ : ℝ} (hI₁ : I₁ ≠ 0) (I₃ : ℝ)
    (γ δ pPlus pMinus t : ℝ) {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    deriv (lagrangeTopEffPot I₁ I₃ (harmonicLagrangeTimePot γ δ I₁ t)
        (pPlus + pMinus) (pPlus - pMinus)) θ =
      V_trig_deriv (-pMinus ^ 2) (-pPlus ^ 2) γ δ (t / I₁) θ / I₁ := by
  obtain ⟨hs, hc⟩ := sin_ne_zero_iff_half.mp hsin
  have hd : deriv (lagrangeTopHopfEffPot I₁ (harmonicLagrangeTimePot γ δ I₁ t) pPlus pMinus) θ =
      V_trig_deriv (-pMinus ^ 2) (-pPlus ^ 2) γ δ (t / I₁) θ := by
    have hfun : lagrangeTopHopfEffPot I₁ (harmonicLagrangeTimePot γ δ I₁ t) pPlus pMinus =
        V_trig (-pMinus ^ 2) (-pPlus ^ 2) γ δ (t / I₁) :=
      funext (lagrangeTopHopfEffPot_harmonicLagrangeTimePot hI₁ γ δ pPlus pMinus t)
    rw [hfun, (hasDerivAt_V_trig (-pMinus ^ 2) (-pPlus ^ 2) γ δ (t / I₁) hs hc).deriv]
  rw [deriv_lagrangeTopHopfEffPot_eq_mul_deriv_lagrangeTopEffPot hI₁ I₃ _ _ _ hsin] at hd
  exact (eq_div_iff hI₁).mpr (by linarith)

private lemma contDiffOn_two_of_hasDerivAt {y y' y'' : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hy : ∀ t ∈ s, HasDerivAt y (y' t) t) (hy' : ∀ t ∈ s, HasDerivAt (deriv y) (y'' t) t)
    (hy'' : ContinuousOn y'' s) : ContDiffOn ℝ 2 y s := by
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hs]
  refine ⟨fun t ht ↦ (hy t ht).differentiableAt.differentiableWithinAt, fun h ↦ by simp at h, ?_⟩
  rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen hs]
  refine ⟨fun t ht ↦ (hy' t ht).differentiableAt.differentiableWithinAt, fun h ↦ by simp at h, ?_⟩
  rw [contDiffOn_zero]
  exact hy''.congr fun t ht ↦ (hy' t ht).deriv

private lemma continuousOn_V_trig_deriv {kInfSq kZeroSq γ δ : ℝ} {y : ℝ → ℝ} {s : Set ℝ}
    (hy : ContinuousOn y s)
    (htrig : ∀ τ ∈ s, Real.sin (y τ / 2) ≠ 0 ∧ Real.cos (y τ / 2) ≠ 0) :
    ContinuousOn (fun τ ↦ -V_trig_deriv kInfSq kZeroSq γ δ τ (y τ)) s := by
  simp only [V_trig_deriv_def]
  have hy2 : ContinuousOn (fun τ ↦ y τ / 2) s := hy.div_const 2
  have h1 : ContinuousOn (fun τ ↦ kInfSq * Real.cos (y τ / 2) /
      (2 * Real.sin (y τ / 2) ^ 3)) s :=
    (continuousOn_const.mul (Real.continuous_cos.comp_continuousOn hy2)).div
      (continuousOn_const.mul ((Real.continuous_sin.comp_continuousOn hy2).pow 3))
      fun τ hτ ↦ mul_ne_zero two_ne_zero (pow_ne_zero 3 (htrig τ hτ).1)
  have h2 : ContinuousOn (fun τ ↦ kZeroSq * Real.sin (y τ / 2) /
      (2 * Real.cos (y τ / 2) ^ 3)) s :=
    (continuousOn_const.mul (Real.continuous_sin.comp_continuousOn hy2)).div
      (continuousOn_const.mul ((Real.continuous_cos.comp_continuousOn hy2).pow 3))
      fun τ hτ ↦ mul_ne_zero two_ne_zero (pow_ne_zero 3 (htrig τ hτ).2)
  have h3 : ContinuousOn (fun τ ↦ γ * Real.exp τ / 2 * Real.sin (y τ)) s :=
    ((continuousOn_const.mul Real.continuous_exp.continuousOn).div_const 2).mul
      (Real.continuous_sin.comp_continuousOn hy)
  have h4 : ContinuousOn (fun τ ↦ δ * Real.exp (2 * τ) / 2 * Real.cos (y τ) * Real.sin (y τ)) s :=
    (((continuousOn_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).continuousOn).div_const 2).mul
      (Real.continuous_cos.comp_continuousOn hy)).mul (Real.continuous_sin.comp_continuousOn hy)
  exact (((h1.sub h2).add h3).add h4).neg

private lemma exists_phi_psi_lift {I₁ : ℝ → ℝ} {I₃ : ℝ} (hI₃ : I₃ ≠ 0) {U : ℝ → ℝ → ℝ}
    {θ pθ : ℝ → ℝ} {s : Set ℝ} (hs_open : IsOpen s) (hs_conn : IsPreconnected s)
    (hI₁_cont : ContinuousOn I₁ s) (hθ_cont : ContinuousOn θ s)
    (hreg : ∀ t ∈ s, I₁ t ≠ 0 ∧ Real.sin (θ t) ≠ 0)
    (hU : ∀ t ∈ s, DifferentiableAt ℝ (U t) (Real.cos (θ t)))
    (pPlus pMinus : ℝ) (hdθ : ∀ t ∈ s, HasDerivAt θ (pθ t / I₁ t) t)
    (hdpθ : ∀ t ∈ s, HasDerivAt pθ
      (-deriv (lagrangeTopEffPot (I₁ t) I₃ (U t) (pPlus + pMinus) (pPlus - pMinus)) (θ t)) t) :
    ∃ φ ψ : ℝ → ℝ,
      IsLagrangeTopHamSolOn I₁ (fun _ ↦ I₃) U
        (fun t ↦ ![φ t, θ t, ψ t]) (fun t ↦ ![pPlus + pMinus, pθ t, pPlus - pMinus]) s := by
  by_cases hs_ne : s.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hs_ne
    let fφ : ℝ → ℝ :=
      fun u ↦ (pPlus + pMinus - (pPlus - pMinus) * Real.cos (θ u)) / (I₁ u * Real.sin (θ u) ^ 2)
    let fψ : ℝ → ℝ := fun u ↦
      (pPlus - pMinus - (pPlus + pMinus) * Real.cos (θ u)) / (I₁ u * Real.sin (θ u) ^ 2) +
        (1 / I₃ - 1 / I₁ u) * (pPlus - pMinus)
    have hden : ∀ u ∈ s, I₁ u * Real.sin (θ u) ^ 2 ≠ 0 :=
      fun u hu ↦ mul_ne_zero (hreg u hu).1 (pow_ne_zero 2 (hreg u hu).2)
    have hfφ_cont : ContinuousOn fφ s :=
      (continuousOn_const.sub (continuousOn_const.mul (Real.continuous_cos.comp_continuousOn
        hθ_cont))).div (hI₁_cont.mul ((Real.continuous_sin.comp_continuousOn hθ_cont).pow 2)) hden
    have hfψ_cont : ContinuousOn fψ s :=
      ((continuousOn_const.sub (continuousOn_const.mul (Real.continuous_cos.comp_continuousOn
        hθ_cont))).div (hI₁_cont.mul ((Real.continuous_sin.comp_continuousOn hθ_cont).pow 2))
        hden).add ((continuousOn_const.sub (continuousOn_const.div hI₁_cont fun u hu ↦
          (hreg u hu).1)).mul continuousOn_const)
    refine ⟨fun t ↦ ∫ u in t₀..t, fφ u, fun t ↦ ∫ u in t₀..t, fψ u, ?_⟩
    rw [isLagrangeTopHamSolOn_iff_coords]
    refine ⟨hs_open, fun t ht ↦ ⟨(hreg t ht).1, hI₃, (hreg t ht).2⟩, fun t ht ↦ hU t ht,
      fun t ht ↦ ?_⟩
    have huicc : uIcc t₀ t ⊆ s := (isPreconnected_iff_ordConnected.1 hs_conn).uIcc_subset ht₀ ht
    have hφ_der := intervalIntegral.integral_hasDerivAt_right
      (hfφ_cont.mono huicc).intervalIntegrable (hfφ_cont.stronglyMeasurableAtFilter hs_open t ht)
      (hfφ_cont.continuousAt (hs_open.mem_nhds ht))
    have hψ_der := intervalIntegral.integral_hasDerivAt_right
      (hfψ_cont.mono huicc).intervalIntegrable (hfψ_cont.stronglyMeasurableAtFilter hs_open t ht)
      (hfψ_cont.continuousAt (hs_open.mem_nhds ht))
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    exact ⟨hφ_der, hdθ t ht, hψ_der, hasDerivAt_const t (pPlus + pMinus), hdpθ t ht,
      hasDerivAt_const t (pPlus - pMinus)⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hs_ne; subst hs_ne
    exact ⟨0, 0, by simp [isLagrangeTopHamSolOn_iff]⟩

/-- **Harmonic Lagrange top to trigonometric $P_V$:** any local solution of the harmonic Lagrange
top with constant $I_1 \neq 0$ and time-dependent potential `harmonicLagrangeTimePot γ δ I₁`
produces a solution $y(\tau) = \theta(I_1 \tau)$ of trigonometric $P_V$ with
$\kappa_\infty^2 = -p_-^2$, $\kappa_0^2 = -p_+^2$. -/
theorem theorem1_harmonicLagrangeTop_to_trigPainleveV
    {I₁ I₃ γ δ : ℝ} (hI₁ : I₁ ≠ 0) {q p : ℝ → Fin 3 → ℝ} {s : Set ℝ}
    (hs_conn : IsPreconnected s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (hsol : IsLagrangeTopHamSolOn (fun _ ↦ I₁) (fun _ ↦ I₃)
      (harmonicLagrangeTimePot γ δ I₁) q p s) :
    let pPlus := (p t₀ 0 + p t₀ 2) / 2
    let pMinus := (p t₀ 0 - p t₀ 2) / 2
    IsTrigPainleveVOn (-pMinus ^ 2) (-pPlus ^ 2) γ δ
      (fun τ ↦ q (I₁ * τ) 1) ((fun t ↦ t / I₁) '' s) := by
  intro pPlus pMinus
  let s' : Set ℝ := (fun t ↦ t / I₁) '' s
  let y : ℝ → ℝ := fun τ ↦ q (I₁ * τ) 1
  have hs'_eq : s' = (fun τ ↦ I₁ * τ) ⁻¹' s := by
    ext τ; exact ⟨by rintro ⟨t, ht, rfl⟩; simpa [mul_div_cancel₀ _ hI₁] using ht,
      fun hτ ↦ ⟨I₁ * τ, hτ, mul_div_cancel_left₀ τ hI₁⟩⟩
  have hs'_open : IsOpen s' := by
    rw [hs'_eq]; exact hsol.1.preimage (continuous_const.mul continuous_id)
  have hmem : ∀ {τ : ℝ}, τ ∈ s' → I₁ * τ ∈ s := fun hτ ↦ by rw [hs'_eq] at hτ; exact hτ
  have htrig : ∀ τ ∈ s', Real.sin (y τ / 2) ≠ 0 ∧ Real.cos (y τ / 2) ≠ 0 := fun τ hτ ↦
    sin_ne_zero_iff_half.mp (hsol.2.1 (I₁ * τ) (hmem hτ)).2.2
  have hp0_eq : ∀ {τ : ℝ}, τ ∈ s' → p (I₁ * τ) 0 = pPlus + pMinus := fun hτ ↦ by
    have hc := hsol.pPhi_const Subset.rfl hs_conn (hmem hτ) ht₀
    dsimp only [pPlus, pMinus]; linarith
  have hp2_eq : ∀ {τ : ℝ}, τ ∈ s' → p (I₁ * τ) 2 = pPlus - pMinus := fun hτ ↦ by
    have hc := hsol.pPsi_const Subset.rfl hs_conn (hmem hτ) ht₀
    dsimp only [pPlus, pMinus]; linarith
  have hy_der : ∀ τ ∈ s', HasDerivAt y (p (I₁ * τ) 1) τ := fun τ hτ ↦ by
    refine ((hsol.hasDerivAt_theta (hmem hτ)).comp τ
      ((hasDerivAt_id τ).const_mul I₁)).congr_deriv ?_
    change (p (I₁ * τ) 1 / I₁) * (I₁ * 1) = p (I₁ * τ) 1; field_simp [hI₁]
  have hyd_der : ∀ τ ∈ s',
      HasDerivAt (deriv y) (-V_trig_deriv (-pMinus ^ 2) (-pPlus ^ 2) γ δ τ (y τ)) τ := by
    intro τ hτ
    have hev : deriv y =ᶠ[𝓝 τ] fun u ↦ p (I₁ * u) 1 := by
      filter_upwards [hs'_open.mem_nhds hτ] with u hu; exact (hy_der u hu).deriv
    have hcomp := (hsol.hasDerivAt_pTheta (hmem hτ)).comp τ ((hasDerivAt_id τ).const_mul I₁)
    rw [hp0_eq hτ, hp2_eq hτ, deriv_lagrangeTopEffPot_harmonicLagrangeTimePot hI₁ I₃ γ δ pPlus
      pMinus (I₁ * τ) (hsol.2.1 (I₁ * τ) (hmem hτ)).2.2, mul_div_cancel_left₀ τ hI₁] at hcomp
    refine (hcomp.congr_of_eventuallyEq hev).congr_deriv ?_
    change -(V_trig_deriv (-pMinus ^ 2) (-pPlus ^ 2) γ δ τ (y τ) / I₁) * (I₁ * 1) = _
    field_simp [hI₁]
  exact ⟨hs'_open, contDiffOn_two_of_hasDerivAt hs'_open hy_der hyd_der
    (continuousOn_V_trig_deriv (fun τ hτ ↦ (hy_der τ hτ).continuousAt.continuousWithinAt) htrig),
    htrig, fun τ hτ ↦ (hyd_der τ hτ).deriv⟩

/-- **Trigonometric $P_V$ to harmonic Lagrange top:** any local solution $y(\tau)$ of
trigonometric $P_V$ on a preconnected open set lifts to a full 3-DOF trajectory $(q(t), p(t))$ of
the harmonic Lagrange top with $I_1 \neq 0, I_3 \neq 0$ and time-dependent potential
`harmonicLagrangeTimePot`. -/
theorem theorem1_trigPainleveV_to_harmonicLagrangeTop
    {I₁ I₃ γ δ : ℝ} (hI₁ : I₁ ≠ 0) (hI₃ : I₃ ≠ 0) (pPlus pMinus : ℝ)
    {y : ℝ → ℝ} {s : Set ℝ} (hs_conn : IsPreconnected s)
    (hy : IsTrigPainleveVOn (-pMinus ^ 2) (-pPlus ^ 2) γ δ y s) :
    ∃ φ ψ : ℝ → ℝ,
      IsLagrangeTopHamSolOn (fun _ ↦ I₁) (fun _ ↦ I₃) (harmonicLagrangeTimePot γ δ I₁)
        (fun t ↦ ![φ t, y (t / I₁), ψ t])
        (fun t ↦ ![pPlus + pMinus, deriv y (t / I₁), pPlus - pMinus])
        ((fun τ ↦ I₁ * τ) '' s) := by
  let s' : Set ℝ := (fun τ ↦ I₁ * τ) '' s
  have hs'_eq : s' = (fun t ↦ t / I₁) ⁻¹' s := by
    ext t; exact ⟨by rintro ⟨τ, hτ, rfl⟩; simpa [mul_div_cancel_left₀ τ hI₁] using hτ,
      fun ht ↦ ⟨t / I₁, ht, mul_div_cancel₀ t hI₁⟩⟩
  have hs'_open : IsOpen s' := by
    rw [hs'_eq]; exact hy.isOpen.preimage (continuous_id.div_const I₁)
  have hmem : ∀ {t : ℝ}, t ∈ s' → t / I₁ ∈ s := fun ht ↦ by rw [hs'_eq] at ht; exact ht
  have hd_scale : ∀ t : ℝ, HasDerivAt (fun x ↦ x / I₁) (1 / I₁) t := fun t ↦ by
    simpa using (hasDerivAt_id t).div_const I₁
  have hθ_der : ∀ t ∈ s', HasDerivAt (fun x ↦ y (x / I₁)) (deriv y (t / I₁) / I₁) t :=
    fun t ht ↦ by
      have hy_diff := (hy.contDiffOn.contDiffAt (hy.isOpen.mem_nhds (hmem ht))).differentiableAt
        (by norm_num)
      refine (hy_diff.hasDerivAt.comp t (hd_scale t)).congr_deriv ?_; ring
  have hpθ_der : ∀ t ∈ s', HasDerivAt (fun x ↦ deriv y (x / I₁))
      (-deriv (lagrangeTopEffPot I₁ I₃ (harmonicLagrangeTimePot γ δ I₁ t)
        (pPlus + pMinus) (pPlus - pMinus)) (y (t / I₁))) t := fun t ht ↦ by
    have hyd_diff := ((hy.contDiffOn.deriv_of_isOpen hy.isOpen (by norm_num)).contDiffAt
      (hy.isOpen.mem_nhds (hmem ht))).differentiableAt one_ne_zero
    have hsin := sin_ne_zero_iff_half.mpr
      ⟨hy.sin_half_ne_zero (hmem ht), hy.cos_half_ne_zero (hmem ht)⟩
    have hcomp := hyd_diff.hasDerivAt.comp t (hd_scale t)
    rw [hy.deriv_deriv_eq (hmem ht)] at hcomp
    refine hcomp.congr_deriv ?_
    rw [deriv_lagrangeTopEffPot_harmonicLagrangeTimePot hI₁ I₃ γ δ pPlus pMinus t hsin]; ring
  exact exists_phi_psi_lift hI₃ hs'_open
    (hs_conn.image _ (continuous_const.mul continuous_id).continuousOn) continuousOn_const
    (fun t ht ↦ (hθ_der t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ ⟨hI₁, sin_ne_zero_iff_half.mpr
      ⟨hy.sin_half_ne_zero (hmem ht), hy.cos_half_ne_zero (hmem ht)⟩⟩)
    (fun _ _ ↦ (hasDerivAt_harmonicPotential _ _ _).differentiableAt)
    pPlus pMinus hθ_der hpθ_der

/-- **Harmonic Lagrange top to standard $P_V$:** $w(\zeta) = -\cot^2(\theta(I_1 \log \zeta) / 2)$
solves the standard fifth Painlevé equation with $\alpha = -p_-^2 / 2$, $\beta = p_+^2 / 2$. -/
theorem theorem1_harmonicLagrangeTop_to_painleveV
    {I₁ I₃ γ δ : ℝ} (hI₁ : I₁ ≠ 0) {q p : ℝ → Fin 3 → ℝ} {s : Set ℝ}
    (hs_conn : IsPreconnected s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (hsol : IsLagrangeTopHamSolOn (fun _ ↦ I₁) (fun _ ↦ I₃)
      (harmonicLagrangeTimePot γ δ I₁) q p s) :
    let pPlus := (p t₀ 0 + p t₀ 2) / 2
    let pMinus := (p t₀ 0 - p t₀ 2) / 2
    IsPainleveVOn (-pMinus ^ 2 / 2) (pPlus ^ 2 / 2) γ δ
      (fun ζ ↦ -(Real.cos (q (I₁ * Real.log ζ) 1 / 2) /
        Real.sin (q (I₁ * Real.log ζ) 1 / 2)) ^ 2)
      (Real.exp '' ((fun t ↦ t / I₁) '' s)) := by
  intro pPlus pMinus
  have htrig := theorem1_harmonicLagrangeTop_to_trigPainleveV hI₁ hs_conn ht₀ hsol
  simpa only [neg_neg] using
    isModifiedPainleveVOn_iff_isPainleveVOn.mp htrig.isModifiedPainleveVOn_neg_cot_sq

end TheoremOne

/-! ### 4. Theorem 2: Linear inertia $I_1(t) = a + b t \leftrightarrow$ degenerate $P_V$ -/

section TheoremTwo

/-- Linearly time-dependent transverse moment of inertia $I_1(t) = a + b t$. -/
@[expose] def linearInertia (a b t : ℝ) : ℝ := a + b * t

/-- Definitional expansion of `linearInertia`. -/
theorem linearInertia_def (a b t : ℝ) : linearInertia a b t = a + b * t := rfl

/-- Evaluation formula for `linearInertia`. -/
@[simp, grind =]
theorem linearInertia_apply (a b t : ℝ) : linearInertia a b t = a + b * t := rfl

/-- Derivative of `linearInertia a b`. -/
theorem hasDerivAt_linearInertia (a b t : ℝ) : HasDerivAt (linearInertia a b) b t := by
  have hfn : linearInertia a b = fun x ↦ a + b * x := funext (linearInertia_apply a b)
  rw [hfn]
  exact ((hasDerivAt_const t a).fun_add ((hasDerivAt_id t).const_mul b)).congr_deriv (by ring)

/-- Matching `lagrangeTopHopfEffPot` with degenerate ($\delta = 0$) `V_trig` under
$I_1 = a e^\tau$. -/
theorem lagrangeTopHopfEffPot_linearInertia {b : ℝ} (hb : b ≠ 0) (a g pPlus pMinus τ θ : ℝ) :
    (1 / b ^ 2) * lagrangeTopHopfEffPot (a * Real.exp τ) (harmonicPotential g 0)
        pPlus pMinus θ =
      V_trig (-(pMinus / b) ^ 2) (-(pPlus / b) ^ 2) (-2 * a * g / b ^ 2) 0 τ θ := by
  simp only [lagrangeTopHopfEffPot_apply, harmonicPotential_apply, V_trig_def]
  field_simp [hb]; ring

private lemma deriv_lagrangeTopEffPot_linearInertia {a b g I₃ pPlus pMinus I₁ τ : ℝ}
    (hI₁ : I₁ ≠ 0) (hb : b ≠ 0) (hI₁_eq : I₁ = a * Real.exp τ) {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    deriv (lagrangeTopEffPot I₁ I₃ (harmonicPotential g 0) (pPlus + pMinus) (pPlus - pMinus)) θ =
      (b ^ 2 / I₁) *
        V_trig_deriv (-(pMinus / b) ^ 2) (-(pPlus / b) ^ 2) (-2 * a * g / b ^ 2) 0 τ θ := by
  obtain ⟨hs, hc⟩ := sin_ne_zero_iff_half.mp hsin
  have hfun : (fun x ↦ (1 / b ^ 2) *
      lagrangeTopHopfEffPot I₁ (harmonicPotential g 0) pPlus pMinus x) =
      V_trig (-(pMinus / b) ^ 2) (-(pPlus / b) ^ 2) (-2 * a * g / b ^ 2) 0 τ := by
    ext x; rw [hI₁_eq]; exact lagrangeTopHopfEffPot_linearInertia hb a g pPlus pMinus τ x
  have hd : (1 / b ^ 2) *
      deriv (lagrangeTopHopfEffPot I₁ (harmonicPotential g 0) pPlus pMinus) θ =
      V_trig_deriv (-(pMinus / b) ^ 2) (-(pPlus / b) ^ 2) (-2 * a * g / b ^ 2) 0 τ θ := by
    rw [← deriv_const_mul_field, hfun,
      (hasDerivAt_V_trig (-(pMinus / b) ^ 2) (-(pPlus / b) ^ 2) (-2 * a * g / b ^ 2) 0 τ hs
        hc).deriv]
  rw [deriv_lagrangeTopHopfEffPot_eq_mul_deriv_lagrangeTopEffPot hI₁ I₃ _ _ _ hsin] at hd
  calc deriv (lagrangeTopEffPot I₁ I₃ (harmonicPotential g 0) (pPlus + pMinus) (pPlus - pMinus)) θ
      = (b ^ 2 / I₁) * ((1 / b ^ 2) * (I₁ * deriv (lagrangeTopEffPot I₁ I₃ (harmonicPotential g 0)
          (pPlus + pMinus) (pPlus - pMinus)) θ)) := by field_simp [hI₁, hb]
    _ = _ := by rw [hd]

/-- **Linear-inertia Lagrange top to degenerate trigonometric $P_V$:** for $a > 0$, $b \neq 0$,
and $I_1(t) = a + b t > 0$ on `s`, any local solution of the Lagrange top with linear moment of
inertia $I_1(t)$ and gravity potential $U(z) = g z$ yields via $\tau = \log((a + b t)/a)$ a
solution of degenerate ($\delta = 0$) trigonometric $P_V$ with $\gamma = -2 a g / b^2$. -/
theorem theorem2_linearInertiaLagrangeTop_to_trigPainleveV
    {a b I₃ g : ℝ} (ha : 0 < a) (hb : b ≠ 0) {q p : ℝ → Fin 3 → ℝ} {s : Set ℝ}
    (hs_conn : IsPreconnected s) (hpos : ∀ t ∈ s, 0 < linearInertia a b t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (hsol : IsLagrangeTopHamSolOn (linearInertia a b) (fun _ ↦ I₃)
      (fun _ ↦ harmonicPotential g 0) q p s) :
    let pPlus := (p t₀ 0 + p t₀ 2) / 2
    let pMinus := (p t₀ 0 - p t₀ 2) / 2
    IsTrigPainleveVOn (-(pMinus / b) ^ 2) (-(pPlus / b) ^ 2) (-2 * a * g / b ^ 2) 0
      (fun τ ↦ q (a * (Real.exp τ - 1) / b) 1)
      ((fun t ↦ Real.log (linearInertia a b t / a)) '' s) := by
  intro pPlus pMinus
  let tMap : ℝ → ℝ := fun τ ↦ a * (Real.exp τ - 1) / b
  let s' : Set ℝ := (fun t ↦ Real.log (linearInertia a b t / a)) '' s
  let y : ℝ → ℝ := fun τ ↦ q (tMap τ) 1
  have hI_eq : ∀ τ : ℝ, linearInertia a b (tMap τ) = a * Real.exp τ := fun τ ↦ by
    dsimp only [tMap, linearInertia_apply]; field_simp [hb]; ring
  have hs'_eq : s' = tMap ⁻¹' s := by
    ext τ; constructor
    · rintro ⟨t, ht, rfl⟩
      have heq : tMap (Real.log (linearInertia a b t / a)) = t := by
        dsimp only [tMap]; rw [Real.exp_log (div_pos (hpos t ht) ha), linearInertia_apply]
        field_simp [ha.ne', hb]; ring
      change tMap (Real.log (linearInertia a b t / a)) ∈ s; rwa [heq]
    · intro hτ; refine ⟨tMap τ, hτ, ?_⟩
      change Real.log (linearInertia a b (tMap τ) / a) = τ
      rw [hI_eq τ, mul_div_cancel_left₀ _ ha.ne', Real.log_exp]
  have hs'_open : IsOpen s' := by
    rw [hs'_eq]
    exact hsol.1.preimage
      ((continuous_const.mul (Real.continuous_exp.sub continuous_const)).div_const b)
  have hmem : ∀ {τ : ℝ}, τ ∈ s' → tMap τ ∈ s := fun hτ ↦ by rw [hs'_eq] at hτ; exact hτ
  have htrig : ∀ τ ∈ s', Real.sin (y τ / 2) ≠ 0 ∧ Real.cos (y τ / 2) ≠ 0 := fun τ hτ ↦
    sin_ne_zero_iff_half.mp (hsol.2.1 (tMap τ) (hmem hτ)).2.2
  have hp0_eq : ∀ {τ : ℝ}, τ ∈ s' → p (tMap τ) 0 = pPlus + pMinus := fun hτ ↦ by
    have hc := hsol.pPhi_const Subset.rfl hs_conn (hmem hτ) ht₀
    dsimp only [pPlus, pMinus]; linarith
  have hp2_eq : ∀ {τ : ℝ}, τ ∈ s' → p (tMap τ) 2 = pPlus - pMinus := fun hτ ↦ by
    have hc := hsol.pPsi_const Subset.rfl hs_conn (hmem hτ) ht₀
    dsimp only [pPlus, pMinus]; linarith
  have htMap_der : ∀ τ : ℝ, HasDerivAt tMap (a * Real.exp τ / b) τ := fun τ ↦ by
    simpa [tMap] using (((Real.hasDerivAt_exp τ).sub_const 1).const_mul a).div_const b
  have hy_der : ∀ τ ∈ s', HasDerivAt y (p (tMap τ) 1 / b) τ := fun τ hτ ↦ by
    refine ((hsol.hasDerivAt_theta (hmem hτ)).comp τ (htMap_der τ)).congr_deriv ?_
    rw [hI_eq τ]; field_simp [ha.ne', hb, (Real.exp_pos τ).ne']
  have hyd_der : ∀ τ ∈ s', HasDerivAt (deriv y)
      (-V_trig_deriv (-(pMinus / b) ^ 2) (-(pPlus / b) ^ 2) (-2 * a * g / b ^ 2) 0 τ (y τ))
      τ := by
    intro τ hτ
    have hev : deriv y =ᶠ[𝓝 τ] fun u ↦ p (tMap u) 1 / b := by
      filter_upwards [hs'_open.mem_nhds hτ] with u hu; exact (hy_der u hu).deriv
    have hcomp := ((hsol.hasDerivAt_pTheta (hmem hτ)).comp τ (htMap_der τ)).div_const b
    rw [hp0_eq hτ, hp2_eq hτ, deriv_lagrangeTopEffPot_linearInertia
      (hsol.2.1 (tMap τ) (hmem hτ)).1 hb (hI_eq τ) (hsol.2.1 (tMap τ) (hmem hτ)).2.2,
      hI_eq τ] at hcomp
    refine (hcomp.congr_of_eventuallyEq hev).congr_deriv ?_
    dsimp only [y]; have hexp := (Real.exp_pos τ).ne'; field_simp [ha.ne', hb, hexp]
  exact ⟨hs'_open, contDiffOn_two_of_hasDerivAt hs'_open hy_der hyd_der
    (continuousOn_V_trig_deriv (fun τ hτ ↦ (hy_der τ hτ).continuousAt.continuousWithinAt) htrig),
    htrig, fun τ hτ ↦ (hyd_der τ hτ).deriv⟩

/-- **Degenerate trigonometric $P_V$ to linear-inertia Lagrange top:** any local solution
$y(\tau)$ of degenerate ($\delta = 0$) trigonometric $P_V$ on a preconnected open set lifts to a
3-DOF trajectory of the Lagrange top with linear moment of inertia $I_1(t) = a + b t$ ($a > 0,
b \neq 0$) and gravity $U(z) = g z$. -/
theorem theorem2_trigPainleveV_to_linearInertiaLagrangeTop
    {a b I₃ g : ℝ} (ha : 0 < a) (hb : b ≠ 0) (hI₃ : I₃ ≠ 0) (pPlus pMinus : ℝ)
    {y : ℝ → ℝ} {s : Set ℝ} (hs_conn : IsPreconnected s)
    (hy : IsTrigPainleveVOn (-(pMinus / b) ^ 2) (-(pPlus / b) ^ 2) (-2 * a * g / b ^ 2) 0 y s) :
    ∃ φ ψ : ℝ → ℝ,
      IsLagrangeTopHamSolOn (linearInertia a b) (fun _ ↦ I₃) (fun _ ↦ harmonicPotential g 0)
        (fun t ↦ ![φ t, y (Real.log (linearInertia a b t / a)), ψ t])
        (fun t ↦ ![pPlus + pMinus, b * deriv y (Real.log (linearInertia a b t / a)),
          pPlus - pMinus])
        ((fun τ ↦ a * (Real.exp τ - 1) / b) '' s) := by
  let τMap : ℝ → ℝ := fun t ↦ Real.log (linearInertia a b t / a)
  let s' : Set ℝ := (fun τ ↦ a * (Real.exp τ - 1) / b) '' s
  have hs'_eq : s' = {t : ℝ | 0 < linearInertia a b t} ∩ τMap ⁻¹' s := by
    ext t; constructor
    · rintro ⟨τ, hτ, rfl⟩; dsimp only
      have hI : linearInertia a b (a * (Real.exp τ - 1) / b) = a * Real.exp τ := by
        simp only [linearInertia_apply]; field_simp [hb]; ring
      refine ⟨by change 0 < linearInertia a b _; rw [hI]; positivity, ?_⟩
      change τMap (a * (Real.exp τ - 1) / b) ∈ s
      dsimp only [τMap]; rw [hI, mul_div_cancel_left₀ _ ha.ne', Real.log_exp]; exact hτ
    · rintro ⟨hpos, hmem⟩; refine ⟨τMap t, hmem, ?_⟩
      dsimp only [τMap]; rw [Real.exp_log (div_pos hpos ha), linearInertia_apply]
      field_simp [ha.ne', hb]; ring
  have hpos_open : IsOpen {t : ℝ | 0 < linearInertia a b t} :=
    isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_id))
  have hτMap_cont : ContinuousOn τMap {t : ℝ | 0 < linearInertia a b t} :=
    ContinuousOn.log ((continuous_const.add (continuous_const.mul continuous_id)).div_const
      a).continuousOn fun t ht ↦ (div_pos ht ha).ne'
  have hs'_open : IsOpen s' := by
    rw [hs'_eq]; exact hτMap_cont.isOpen_inter_preimage hpos_open hy.isOpen
  have hpos : ∀ {t : ℝ}, t ∈ s' → 0 < linearInertia a b t := fun ht ↦ by
    rw [hs'_eq] at ht; exact ht.1
  have hmem : ∀ {t : ℝ}, t ∈ s' → τMap t ∈ s := fun ht ↦ by rw [hs'_eq] at ht; exact ht.2
  have hτMap_der : ∀ {t : ℝ}, t ∈ s' → HasDerivAt τMap (b / linearInertia a b t) t :=
    fun {t} ht ↦ by
      refine ((Real.hasDerivAt_log (div_pos (hpos ht) ha).ne').comp t
        ((hasDerivAt_linearInertia a b t).div_const a)).congr_deriv ?_
      have hI := (hpos ht).ne'; field_simp [ha.ne', hI]
  have hθ_der : ∀ t ∈ s', HasDerivAt (fun x ↦ y (τMap x))
      (b * deriv y (τMap t) / linearInertia a b t) t := fun t ht ↦ by
    have hy_diff := (hy.contDiffOn.contDiffAt (hy.isOpen.mem_nhds (hmem ht))).differentiableAt
      (by norm_num)
    refine (hy_diff.hasDerivAt.comp t (hτMap_der ht)).congr_deriv ?_; ring
  have hpθ_der : ∀ t ∈ s', HasDerivAt (fun x ↦ b * deriv y (τMap x))
      (-deriv (lagrangeTopEffPot (linearInertia a b t) I₃ (harmonicPotential g 0)
        (pPlus + pMinus) (pPlus - pMinus)) (y (τMap t))) t := fun t ht ↦ by
    have hyd_diff := ((hy.contDiffOn.deriv_of_isOpen hy.isOpen (by norm_num)).contDiffAt
      (hy.isOpen.mem_nhds (hmem ht))).differentiableAt one_ne_zero
    have hsin := sin_ne_zero_iff_half.mpr
      ⟨hy.sin_half_ne_zero (hmem ht), hy.cos_half_ne_zero (hmem ht)⟩
    have hI_eq : linearInertia a b t = a * Real.exp (τMap t) := by
      dsimp only [τMap]; rw [Real.exp_log (div_pos (hpos ht) ha), mul_div_cancel₀ _ ha.ne']
    have hcomp := (hyd_diff.hasDerivAt.comp t (hτMap_der ht)).const_mul b
    rw [hy.deriv_deriv_eq (hmem ht)] at hcomp
    refine hcomp.congr_deriv ?_
    rw [deriv_lagrangeTopEffPot_linearInertia (hpos ht).ne' hb hI_eq hsin]; ring
  exact exists_phi_psi_lift hI₃ hs'_open
    (hs_conn.image _ ((continuous_const.mul (Real.continuous_exp.sub continuous_const)).div_const
      b).continuousOn)
    (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
    (fun t ht ↦ (hθ_der t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ ⟨(hpos ht).ne', sin_ne_zero_iff_half.mpr
      ⟨hy.sin_half_ne_zero (hmem ht), hy.cos_half_ne_zero (hmem ht)⟩⟩)
    (fun _ _ ↦ (hasDerivAt_harmonicPotential _ _ _).differentiableAt)
    pPlus pMinus hθ_der hpθ_der

/-- **Linear-inertia Lagrange top to standard degenerate $P_V$:** for $I_1(t) = a + b t > 0$,
$w(\zeta) = -\cot^2(\theta(a(\zeta - 1)/b)/2)$ solves standard $P_V$ with
$\alpha = -(p_- / b)^2 / 2$, $\beta = (p_+ / b)^2 / 2$, $\gamma = -2 a g / b^2$, $\delta = 0$. -/
theorem theorem2_linearInertiaLagrangeTop_to_painleveV
    {a b I₃ g : ℝ} (ha : 0 < a) (hb : b ≠ 0) {q p : ℝ → Fin 3 → ℝ} {s : Set ℝ}
    (hs_conn : IsPreconnected s) (hpos : ∀ t ∈ s, 0 < linearInertia a b t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (hsol : IsLagrangeTopHamSolOn (linearInertia a b) (fun _ ↦ I₃)
      (fun _ ↦ harmonicPotential g 0) q p s) :
    let pPlus := (p t₀ 0 + p t₀ 2) / 2
    let pMinus := (p t₀ 0 - p t₀ 2) / 2
    IsPainleveVOn (-(pMinus / b) ^ 2 / 2) ((pPlus / b) ^ 2 / 2) (-2 * a * g / b ^ 2) 0
      (fun ζ ↦ -(Real.cos (q (a * (ζ - 1) / b) 1 / 2) /
        Real.sin (q (a * (ζ - 1) / b) 1 / 2)) ^ 2)
      ((fun t ↦ linearInertia a b t / a) '' s) := by
  intro pPlus pMinus
  have htrig := theorem2_linearInertiaLagrangeTop_to_trigPainleveV ha hb hs_conn hpos ht₀ hsol
  have hpv := isModifiedPainleveVOn_iff_isPainleveVOn.mp htrig.isModifiedPainleveVOn_neg_cot_sq
  have himg : Real.exp '' ((fun t ↦ Real.log (linearInertia a b t / a)) '' s) =
      (fun t ↦ linearInertia a b t / a) '' s := by
    ext ζ; constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, (Real.exp_log (div_pos (hpos t ht) ha)).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨Real.log (linearInertia a b t / a), mem_image_of_mem _ ht,
        Real.exp_log (div_pos (hpos t ht) ha)⟩
  rw [himg, neg_neg] at hpv
  refine hpv.congr fun ζ hζ ↦ ?_
  rcases hζ with ⟨t, ht, rfl⟩
  dsimp only; rw [Real.exp_log (div_pos (hpos t ht) ha)]

end TheoremTwo

/-! ### 5. Non-degenerate intended-domain witnesses -/

section Witnesses

/-- Non-degenerate intended-domain witness for the harmonic equivalence: a genuine
time-dependent harmonic Lagrange top trajectory with $I_1 = 2 \neq I_3 = 3$, $\delta = 4 \neq 0$,
$p_\varphi = 0$, $p_\psi = 2$, and $\theta \equiv \pi / 2$ on `Set.univ`, corresponding to the
seed solution of trigonometric $P_V$. -/
theorem theorem1_nondegenerate_witness :
    let q : ℝ → Fin 3 → ℝ := fun t ↦ ![0, Real.pi / 2, (2 / 3 : ℝ) * t]
    let p : ℝ → Fin 3 → ℝ := fun _ ↦ ![0, 0, 2]
    IsLagrangeTopHamSolOn (fun _ ↦ 2) (fun _ ↦ 3) (harmonicLagrangeTimePot 0 4 2) q p Set.univ ∧
      IsTrigPainleveVOn (-1) (-1) 0 4 (fun τ ↦ q (2 * τ) 1) Set.univ ∧
      IsPainleveVOn (-1 / 2) (1 / 2) 0 4 (fun _ ↦ -1) (Ioi 0) := by
  intro q p
  have htrig : IsTrigPainleveVOn (-1) (-1) 0 4 (fun _ ↦ Real.pi / 2) Set.univ :=
    (isTrigPainleveVOn_const_pi_div_two_iff isOpen_univ ⟨0, mem_univ _⟩).mpr ⟨rfl, rfl⟩
  have hsin : Real.sin (Real.pi / 2) = 1 := Real.sin_pi_div_two
  have hcos : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
  have hsol : IsLagrangeTopHamSolOn (fun _ ↦ 2) (fun _ ↦ 3) (harmonicLagrangeTimePot 0 4 2)
      q p Set.univ := by
    rw [isLagrangeTopHamSolOn_iff_coords]
    refine ⟨isOpen_univ, fun _ _ ↦ ⟨by norm_num, by norm_num, by simp [q, hsin]⟩,
      fun _ _ ↦ (hasDerivAt_harmonicPotential _ _ _).differentiableAt, fun t _ ↦ ?_⟩
    have hd_eff : deriv (lagrangeTopEffPot 2 3 (harmonicLagrangeTimePot 0 4 2 t) 0 2)
        (Real.pi / 2) = 0 := by
      have h1 := deriv_lagrangeTopEffPot_harmonicLagrangeTimePot (I₁ := 2) (by norm_num) 3 0 4
        1 (-1) t (by rw [hsin]; norm_num)
      have h2 : deriv (lagrangeTopEffPot 2 3 (harmonicLagrangeTimePot 0 4 2 t) 0 2)
          (Real.pi / 2) = V_trig_deriv (-1) (-1) 0 4 (t / 2) (Real.pi / 2) / 2 := by
        simpa [show (1 + (-1 : ℝ)) = 0 by ring, show (1 - (-1 : ℝ)) = 2 by ring] using h1
      rw [h2, V_trig_deriv_def, hsin, hcos, show Real.pi / 2 / 2 = Real.pi / 4 by ring,
        Real.sin_pi_div_four, Real.cos_pi_div_four]; ring
    have hψ : HasDerivAt (fun τ ↦ (2 / 3 : ℝ) * τ) (2 / 3 : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (2 / 3 : ℝ)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [q, p, hsin, hcos] using hasDerivAt_const t (0 : ℝ)
    · simpa [q, p] using hasDerivAt_const t (Real.pi / 2)
    · refine hψ.congr_deriv ?_; dsimp [q, p]; rw [hsin, hcos]; norm_num
    · simpa [p] using hasDerivAt_const t (0 : ℝ)
    · simpa [q, p, hd_eff] using hasDerivAt_const t (0 : ℝ)
    · simpa [p] using hasDerivAt_const t (2 : ℝ)
  refine ⟨hsol, by simpa [q] using htrig, ?_⟩
  have htr := theorem1_harmonicLagrangeTop_to_painleveV (I₁ := 2) (by norm_num)
    isPreconnected_univ (mem_univ 0) hsol
  have himg : Real.exp '' ((fun t : ℝ ↦ t / 2) '' Set.univ) = Ioi 0 := by
    ext ζ; exact ⟨by rintro ⟨τ, _, rfl⟩; exact Real.exp_pos τ,
      fun hζ ↦ ⟨Real.log ζ, ⟨2 * Real.log ζ, mem_univ _, by ring⟩, Real.exp_log hζ⟩⟩
  rw [himg] at htr
  have hconst : EqOn (fun ζ ↦ -(Real.cos (q (2 * Real.log ζ) 1 / 2) /
      Real.sin (q (2 * Real.log ζ) 1 / 2)) ^ 2) (fun _ ↦ -1) (Ioi 0) := fun ζ _ ↦ by
    have h4 : Real.pi / 2 / 2 = Real.pi / 4 := by ring
    simp [q, h4, Real.sin_pi_div_four, Real.cos_pi_div_four]
  simpa [p] using htr.congr hconst

/-- Non-degenerate intended-domain witness for the linear-inertia equivalence: a genuine
non-constant local trajectory of the Lagrange top with linear moment of inertia $I_1(t) = 1 + t$,
$I_3 = 2$, nonzero gravity $g = 1$, $p_\varphi = p_\psi = 0$, and $y''(0) = 1 \neq 0$, lifted via
Picard–Lindelöf existence
(`ContDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀`) and
`theorem2_trigPainleveV_to_linearInertiaLagrangeTop`. -/
theorem theorem2_nondegenerate_witness :
    ∃ (ε : ℝ) (_ : 0 < ε) (φ θ ψ pθ : ℝ → ℝ),
      let s := (fun τ ↦ Real.exp τ - 1) '' Ioo (-ε) ε
      IsOpen s ∧ (0 : ℝ) ∈ s ∧
        IsLagrangeTopHamSolOn (linearInertia 1 1) (fun _ ↦ 2) (fun _ ↦ harmonicPotential 1 0)
          (fun t ↦ ![φ t, θ t, ψ t]) (fun t ↦ ![0, pθ t, 0]) s ∧
        IsTrigPainleveVOn 0 0 (-2) 0 (fun τ ↦ θ (Real.exp τ - 1)) (Ioo (-ε) ε) ∧
        deriv (deriv (fun τ ↦ θ (Real.exp τ - 1))) 0 = 1 := by
  let F : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x ↦ ![1, x 2, Real.exp (x 0) * Real.sin (x 1)]
  let x₀ : Fin 3 → ℝ := ![0, Real.pi / 2, 0]
  have hF_cd : ContDiff ℝ 1 F := contDiff_pi.mpr fun i ↦ by
    fin_cases i
    · exact contDiff_const
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).contDiff
    · exact (Real.contDiff_exp.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).contDiff).mul
        (Real.contDiff_sin.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).contDiff)
  obtain ⟨α, hα0, ε₀, hε₀, hα_der⟩ :=
    ContDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀
      (hF_cd.contDiffAt (x := x₀)) 0
  let y : ℝ → ℝ := fun τ ↦ α τ 1
  have hcont_y : ContinuousAt y 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).continuous.continuousAt.comp
      (hα_der 0 (by simp [hε₀])).continuousAt
  have hy0 : y 0 = Real.pi / 2 := by simp [y, hα0, x₀]
  have hnhds : ∀ᶠ τ in 𝓝 (0 : ℝ), Real.sin (y τ / 2) ≠ 0 ∧ Real.cos (y τ / 2) ≠ 0 := by
    have hps : 0 < Real.sin (y 0 / 2) := by
      rw [hy0, show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four]; positivity
    have hpc : 0 < Real.cos (y 0 / 2) := by
      rw [hy0, show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four]; positivity
    filter_upwards
      [((Real.continuous_sin.continuousAt.comp (hcont_y.div_const 2)).eventually
        (isOpen_Ioi.mem_nhds hps)),
      ((Real.continuous_cos.continuousAt.comp (hcont_y.div_const 2)).eventually
        (isOpen_Ioi.mem_nhds hpc))] with τ hs hc
    exact ⟨hs.ne', hc.ne'⟩
  obtain ⟨η, hη_pos, hη_mem⟩ := Metric.mem_nhds_iff.mp hnhds
  let ε := min ε₀ η
  have hε : 0 < ε := lt_min hε₀ hη_pos
  have hIoo_sub : Ioo (-ε) ε ⊆ Ioo (0 - ε₀) (0 + ε₀) := by
    rw [zero_sub, zero_add]
    exact Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hα_x : ∀ τ ∈ Ioo (-ε) ε, α τ 0 = τ := fun τ hτ ↦ by
    have hdiff : ∀ u ∈ Ioo (-ε) ε, HasDerivAt (fun s ↦ α s 0 - s) 0 u := fun u hu ↦ by
      simpa [F] using (hasDerivAt_pi.mp (hα_der u (hIoo_sub hu)) 0).fun_sub (hasDerivAt_id u)
    have hd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s ↦ α s 0 - s)
      (f' := fun _ ↦ 0) (C := 0) (x := 0) (y := τ)
      (fun u hu ↦ (hdiff u hu).hasDerivWithinAt) (fun _ _ ↦ by simp) (convex_Ioo (-ε) ε)
      (mem_Ioo.mpr ⟨neg_lt_zero.mpr hε, hε⟩) hτ
    have h0 : α 0 0 - 0 = 0 := by simp [hα0, x₀]
    have hsub : α τ 0 - τ - (α 0 0 - 0) = 0 := by simpa [sub_eq_zero] using hd
    linarith
  have htrig : ∀ τ ∈ Ioo (-ε) ε, Real.sin (y τ / 2) ≠ 0 ∧ Real.cos (y τ / 2) ≠ 0 :=
    fun τ hτ ↦ hη_mem (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨(neg_le_neg (min_le_right ε₀ η)).trans_lt hτ.1,
        hτ.2.trans_le (min_le_right ε₀ η)⟩)
  have hy_der : ∀ τ ∈ Ioo (-ε) ε, HasDerivAt y (α τ 2) τ := fun τ hτ ↦ by
    simpa [y, F] using hasDerivAt_pi.mp (hα_der τ (hIoo_sub hτ)) 1
  have hyd_der : ∀ τ ∈ Ioo (-ε) ε,
      HasDerivAt (deriv y) (-V_trig_deriv 0 0 (-2) 0 τ (y τ)) τ := fun τ hτ ↦ by
    have hev : deriv y =ᶠ[𝓝 τ] fun u ↦ α u 2 := by
      filter_upwards [isOpen_Ioo.mem_nhds hτ] with u hu; exact (hy_der u hu).deriv
    have h2 := hasDerivAt_pi.mp (hα_der τ (hIoo_sub hτ)) 2
    have hval : F (α τ) 2 = -V_trig_deriv 0 0 (-2) 0 τ (y τ) := by
      simp only [F, V_trig_deriv_def, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        hα_x τ hτ, y]
      ring
    rw [hval] at h2; exact h2.congr_of_eventuallyEq hev
  have hy_trig : IsTrigPainleveVOn 0 0 (-2) 0 y (Ioo (-ε) ε) :=
    ⟨isOpen_Ioo, contDiffOn_two_of_hasDerivAt isOpen_Ioo hy_der hyd_der
      (continuousOn_V_trig_deriv (fun τ hτ ↦ (hy_der τ hτ).continuousAt.continuousWithinAt)
        htrig), htrig, fun τ hτ ↦ (hyd_der τ hτ).deriv⟩
  have hy_trig' : IsTrigPainleveVOn (-(0 / 1 : ℝ) ^ 2) (-(0 / 1 : ℝ) ^ 2)
      (-2 * 1 * 1 / 1 ^ 2) 0 y (Ioo (-ε) ε) := by simpa using hy_trig
  obtain ⟨φ, ψ, hsol⟩ := theorem2_trigPainleveV_to_linearInertiaLagrangeTop
    (a := 1) (b := 1) (I₃ := 2) (g := 1) zero_lt_one one_ne_zero two_ne_zero 0 0
    isPreconnected_Ioo hy_trig'
  let θ : ℝ → ℝ := fun t ↦ y (Real.log (linearInertia 1 1 t / 1))
  let pθ : ℝ → ℝ := fun t ↦ 1 * deriv y (Real.log (linearInertia 1 1 t / 1))
  have hs_open : IsOpen ((fun τ ↦ Real.exp τ - 1) '' Ioo (-ε) ε) := by
    have heq : (fun τ ↦ Real.exp τ - 1) '' Ioo (-ε) ε =
        Ioo (Real.exp (-ε) - 1) (Real.exp ε - 1) := by
      ext t; constructor
      · rintro ⟨τ, hτ, rfl⟩
        exact ⟨sub_lt_sub_right (Real.exp_lt_exp.mpr hτ.1) 1,
          sub_lt_sub_right (Real.exp_lt_exp.mpr hτ.2) 1⟩
      · intro ht
        have hpos : 0 < t + 1 := lt_trans (Real.exp_pos (-ε)) (by linarith [ht.1])
        refine ⟨Real.log (t + 1), ⟨(Real.lt_log_iff_exp_lt hpos).mpr (by linarith [ht.1]),
          (Real.log_lt_iff_lt_exp hpos).mpr (by linarith [ht.2])⟩, ?_⟩
        change Real.exp (Real.log (t + 1)) - 1 = t
        rw [Real.exp_log hpos]; ring
    rw [heq]; exact isOpen_Ioo
  have hθ_eq : (fun τ ↦ θ (Real.exp τ - 1)) = y := by ext τ; simp [θ, linearInertia_apply]
  have hy''0 : deriv (deriv y) 0 = 1 := by
    rw [hy_trig.deriv_deriv_eq (by simp [hε]), V_trig_deriv_def, hy0, Real.exp_zero,
      Real.sin_pi_div_two]; ring
  exact ⟨ε, hε, φ, θ, ψ, pθ, hs_open, ⟨0, by simp [hε], by simp⟩, by simpa [θ, pθ] using hsol,
    by simpa [hθ_eq] using hy_trig, by simpa [hθ_eq] using hy''0⟩

/-- **Erratum 3 counterexample (`arXiv:2310.05533v1`, Theorem 2 proof, line 285):**
for the non-degenerate linear-inertia trajectory of `theorem2_nondegenerate_witness` with
$I_1(t) = a + b t = 1 + t$ ($a = 1, b = 1$) and gravity $U(z) = g z = 1 \cdot z$ ($g = 1$), the
printed formula $\gamma_{\mathrm{printed}} = a g / b^2 = 1$ fails to satisfy `IsTrigPainleveVOn`
(whereas the repaired parameter $\gamma = -2 a g / b^2 = -2$ holds). -/
theorem theorem2_printed_gamma_fails_witness :
    ∃ (ε : ℝ) (_ : 0 < ε) (φ θ ψ pθ : ℝ → ℝ),
      let s := (fun τ ↦ Real.exp τ - 1) '' Ioo (-ε) ε
      IsOpen s ∧ (0 : ℝ) ∈ s ∧
        IsLagrangeTopHamSolOn (linearInertia 1 1) (fun _ ↦ 2) (fun _ ↦ harmonicPotential 1 0)
          (fun t ↦ ![φ t, θ t, ψ t]) (fun t ↦ ![0, pθ t, 0]) s ∧
        ¬ IsTrigPainleveVOn 0 0 (1 * 1 / (1 : ℝ) ^ 2) 0
          (fun τ ↦ θ (Real.exp τ - 1)) (Ioo (-ε) ε) := by
  rcases theorem2_nondegenerate_witness with
    ⟨ε, hε, φ, θ, ψ, pθ, hs_open, h0_mem, hsol, hy_trig, hy''0⟩
  refine ⟨ε, hε, φ, θ, ψ, pθ, hs_open, h0_mem, hsol, fun h_printed ↦ ?_⟩
  have h0_Ioo : (0 : ℝ) ∈ Ioo (-ε) ε := by simp [hε]
  have h_true := hy_trig.deriv_deriv_eq h0_Ioo
  have h_bad := h_printed.deriv_deriv_eq h0_Ioo
  simp only [V_trig_deriv_def, Real.exp_zero, sub_self] at h_true h_bad
  have hsin_ne : Real.sin (θ 0) ≠ 0 := by
    intro hs0
    rw [hs0] at h_true
    norm_num at h_true
    linarith
  have hdiff : (-3 / 2 : ℝ) * Real.sin (θ 0) = 0 := by linarith
  exact absurd (mul_eq_zero.mp hdiff) (by simp [hsin_ne])

end Witnesses

end Papers.arxiv_2310_05533
