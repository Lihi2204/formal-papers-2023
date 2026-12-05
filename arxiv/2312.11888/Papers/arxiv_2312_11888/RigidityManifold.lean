module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Fang, Xiaolei Li, Lihua Xie,
   "Angle-Displacement Rigidity Theory with Application to Distributed Network Localization",
   arXiv:2312.11888 (v1), https://arxiv.org/abs/2312.11888, DOI:
   https://doi.org/10.1109/TAC.2020.3012630. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.CayleyTransform
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2312_11888.RigidityProperties

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# Local Fiber Manifold Chart and Global Fiber Counterexample

This module formalizes the $K_5$ counterexample to the global fiber/rank claim of Theorem 2 in
`bare_jrnl.tex` (`arXiv:2312.11888v1`, lines 546–561) together with the sharp local 7-dimensional
smooth chart and orbit characterization via the real orthogonal Cayley transform and the Inverse
Function Theorem under standard Lean axioms.

## Main declarations

- **Skew-symmetric and Cayley calculus**: `skewMat`, `skewFromVec`, `skewFromVec_mem`,
  `skewFromVecEquiv`, `orthCayley_skewFromVec_eq`.
- **$K_5$ counterexample**: `k5BasePoints`, `k5AngleWeights`, `k5DispWeights`,
  `k5BasePoints_weights_valid`, `k5BasePoints_noncollinear`, `k5BasePoints_angleDispFun_eq_zero`,
  `k5BasePoints_isInfinitesimallyAngleDispRigid`, `k5BasePoints_zero_mem_preimage`,
  `k5BasePoints_not_areDirectlySimilar_zero`, `k5BasePoints_finrank_range_zero_lt`,
  `theorem2_counterexample_k5`.
- **Sharp local manifold repairs**: `orbit_subset_preimage_angleDispFun`,
  `finrank_ker_rigidityMap_of_areDirectlySimilar`,
  `finrank_range_rigidityMap_of_areDirectlySimilar`,
  `local_preimage_smooth_chart_of_isInfinitesimallyAngleDispRigid`,
  `local_preimage_eq_orbit_of_isInfinitesimallyAngleDispRigid`.

## Source correspondence

Formalized from `bare_jrnl.tex` (`arXiv:2312.11888v1`):
- Section III.B: Theorem 2 (`Property of Infinitesimally Angle-displacement Rigid`, lines 546–561).

## Formalization notes

Theorem 2 in `bare_jrnl.tex` (`arXiv:2312.11888v1`, lines 546–561) asserts globally that if a
complete network $(\kappa, p)$ is infinitesimally angle-displacement rigid, then
$f_\kappa^{-1}(f_\kappa(p))$ equals $\{s(I_n \otimes Q)p + \mathbf{1}_n \otimes t \mid s \ne 0,
Q \in \mathrm{SO}(3), t \in \mathbb{R}^3\}$ and is a 7-dimensional manifold with
$\mathrm{Rank}(\partial f_\kappa(q)/\partial q) = 3n - 7$ everywhere on the fiber. This fails
globally at degenerate configurations (e.g., $q = 0$, where $f_\kappa(0) = 0 = f_\kappa(p)$ while
$\mathrm{Rank}(R^\kappa(0)) \le 3 < 8$ on $K_5$). Counterexamples and sharp local/chart repairs
via the real orthogonal Cayley transform are formalized below.
-/

@[expose] public section

open scoped ContDiff InnerProductSpace EuclideanGeometry Matrix Topology

namespace Papers.arxiv_2312_11888

/-! ### Skew-Symmetric Parametrization and Cayley Transform Calculus -/

section CounterexampleAndRepairs

/-- Skew-symmetric $3 \times 3$ matrix associated with a parameter vector `a : Fin 3 → ℝ`. -/
def skewMat (a : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => match i, j with
    | 0, 1 => a 0 | 0, 2 => a 1 | 1, 0 => -a 0 | 1, 2 => a 2
    | 2, 0 => -a 1 | 2, 1 => -a 2 | _, _ => 0

/-- Linear parametrization of `3 × 3` real skew-symmetric matrices by `Fin 3 → ℝ`. -/
noncomputable def skewFromVec : (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ where
  toFun := skewMat
  map_add' a b := by ext i j; fin_cases i <;> fin_cases j <;> simp [skewMat] <;> ring
  map_smul' c a := by ext i j; fin_cases i <;> fin_cases j <;> simp [skewMat]

/-- Every matrix in the image of `skewFromVec` is skew-adjoint. -/
lemma skewFromVec_mem (a : Fin 3 → ℝ) :
    skewFromVec a ∈ skewAdjoint (Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [Matrix.mem_skewAdjoint_matrix_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skewFromVec, skewMat]

/-- Linear equivalence between `Fin 3 → ℝ` and
`skewAdjoint.submodule ℝ (Matrix (Fin 3) (Fin 3) ℝ)`. -/
noncomputable def skewFromVecEquiv :
    (Fin 3 → ℝ) ≃ₗ[ℝ] ↥(skewAdjoint.submodule ℝ (Matrix (Fin 3) (Fin 3) ℝ)) where
  toFun a := ⟨skewFromVec a, skewFromVec_mem a⟩
  invFun A := ![A.1 0 1, A.1 0 2, A.1 1 2]
  left_inv a := by ext k; fin_cases k <;> rfl
  right_inv A := Subtype.ext <| by
    have hAt : (A.1)ᵀ = -A.1 := Matrix.mem_skewAdjoint_matrix_iff.mp A.2
    ext i j
    have hij := congrFun (congrFun hAt i) j
    fin_cases i <;> fin_cases j <;> simp [skewFromVec, skewMat] at hij ⊢ <;> linarith
  map_add' a b := Subtype.ext (skewFromVec.map_add a b)
  map_smul' c a := Subtype.ext (skewFromVec.map_smul c a)

/-- Explicit rational quadratic expansion of `Matrix.orthCayley (skewFromVec a)`. -/
lemma orthCayley_skewFromVec_eq (a : Fin 3 → ℝ) :
    let A := skewFromVec a
    let d : ℝ := 1 + a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2
    Matrix.orthCayley A = 1 - (2 * d⁻¹) • A + (2 * d⁻¹) • (A * A) := by
  intro A d
  have hd : d ≠ 0 := by dsimp [d]; positivity
  have hcube : A * A * A = -(a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) • A := by
    ext i j
    simp_rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp [A, skewFromVec, skewMat] <;> ring
  have hmul : (d • (1 : Matrix (Fin 3) (Fin 3) ℝ) - (2 : ℝ) • A + (2 : ℝ) • (A * A)) *
      (1 + A) = d • (1 - A) := by
    rw [show (d • 1 - (2 : ℝ) • A + (2 : ℝ) • (A * A)) * (1 + A) = d • 1 + d • A - (2 : ℝ) • A -
      (2 : ℝ) • (A * A) + (2 : ℝ) • (A * A) + (2 : ℝ) • (A * A * A) by
        simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul,
          Matrix.one_mul, Matrix.mul_assoc]
        abel,
      hcube]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have : d - 2 - 2 * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) = -d := by dsimp [d]; ring
    simp
    linear_combination A i j * this
  have hu : IsUnit (1 + A).det := (Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.isUnit_one_add_of_mem_skewAdjoint (skewFromVec_mem a))
  have hq : Matrix.orthCayley A =
      d⁻¹ • (d • (1 : Matrix (Fin 3) (Fin 3) ℝ) - (2 : ℝ) • A + (2 : ℝ) • (A * A)) := by
    calc
      Matrix.orthCayley A = (1 - A) * (1 + A)⁻¹ := rfl
      _ = d⁻¹ • ((d • (1 - A)) * (1 + A)⁻¹) := by
          rw [Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hd, one_smul]
      _ = d⁻¹ • (d • 1 - (2 : ℝ) • A + (2 : ℝ) • (A * A)) := by
          rw [← hmul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
  rw [hq]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [mul_add, mul_sub, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  ring

private lemma contDiff_orthCayley_toEuclideanLin (x : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ ⊤ (fun a : Fin 3 → ℝ => (Matrix.orthCayley (skewFromVec a)).toEuclideanLin x) := by
  let toLp3 := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap
  have hc : ∀ k : Fin 3, ContDiff ℝ ⊤ (fun a : Fin 3 → ℝ => a k) :=
    fun k => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).contDiff
  have hinv : ContDiff ℝ ⊤ (fun a : Fin 3 → ℝ => (1 + a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2)⁻¹) :=
    (((contDiff_const.add ((hc 0).pow 2)).add ((hc 1).pow 2)).add ((hc 2).pow 2)).inv
      (fun a => by positivity)
  have hA : ∀ r c : Fin 3, ContDiff ℝ ⊤ (fun a : Fin 3 → ℝ => skewFromVec a r c) := by
    intro r c
    fin_cases r <;> fin_cases c <;> simp only [skewFromVec, skewMat,
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
    all_goals first | exact contDiff_const | exact hc _ | exact (hc _).neg
  have hM : ∀ r c : Fin 3,
      ContDiff ℝ ⊤ (fun a : Fin 3 → ℝ => Matrix.orthCayley (skewFromVec a) r c) := by
    intro r c
    simp_rw [orthCayley_skewFromVec_eq]
    have hAA : ContDiff ℝ ⊤ (fun a : Fin 3 → ℝ => (skewFromVec a * skewFromVec a) r c) := by
      simp only [Matrix.mul_apply, Fin.sum_univ_three]
      exact (((hA r 0).mul (hA 0 c)).add ((hA r 1).mul (hA 1 c))).add ((hA r 2).mul (hA 2 c))
    simpa [Pi.sub_def, Pi.add_def] using (contDiff_const.sub ((contDiff_const.mul hinv).mul
      (hA r c))).add ((contDiff_const.mul hinv).mul hAA)
  rw [show (fun a : Fin 3 → ℝ => (Matrix.orthCayley (skewFromVec a)).toEuclideanLin x) =
      fun a => toLp3 (fun i => ∑ j : Fin 3, Matrix.orthCayley (skewFromVec a) i j * x.ofLp j) by
    ext a i; simp [toLp3, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]]
  exact toLp3.contDiff.comp (contDiff_pi' fun i =>
    ContDiff.sum fun j _ => (hM i j).mul contDiff_const)

private noncomputable def skewApplyCLM (x : EuclideanSpace ℝ (Fin 3)) :
    (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun da => ((-2 : ℝ) • skewFromVec da).toEuclideanLin x
      map_add' := fun a b => by simp [map_add]
      map_smul' := fun c a => by simp [map_smul, smul_comm (-2 : ℝ) c] }

private noncomputable def skewEntryCLM (c : ℝ) (i j : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun da => c * skewFromVec da i j
      map_add' := fun a b => by simp [map_add]; ring
      map_smul' := fun r a => by simp [map_smul]; ring }

private lemma hasFDerivAt_orthCayley_toEuclideanLin (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun a : Fin 3 → ℝ => (Matrix.orthCayley (skewFromVec a)).toEuclideanLin x)
      (skewApplyCLM x) 0 := by
  let toLp3 := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap
  let d : (Fin 3 → ℝ) → ℝ := fun a => 1 + a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2
  have hsq : ∀ k : Fin 3, HasFDerivAt (fun a : Fin 3 → ℝ => a k ^ 2)
      (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) 0 := fun k => by
    have hk := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).hasFDerivAt
      (x := (0 : Fin 3 → ℝ))
    simpa only [pow_two, ContinuousLinearMap.proj_apply, Pi.zero_apply, zero_smul, add_zero]
      using hk.fun_mul hk
  have hd : HasFDerivAt d (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) 0 := by
    simpa [d] using
      (((hasFDerivAt_const (1 : ℝ) (0 : Fin 3 → ℝ)).fun_add (hsq 0)).fun_add (hsq 1)).fun_add
        (hsq 2)
  have h2inv : HasFDerivAt (fun a : Fin 3 → ℝ => 2 * (d a)⁻¹) (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) 0 := by
    simpa using ((hasFDerivAt_inv' (𝕜 := ℝ) (by norm_num [d])).comp (0 : Fin 3 → ℝ) hd).const_mul 2
  have hA : ∀ r c : Fin 3, HasFDerivAt (fun a : Fin 3 → ℝ => skewFromVec a r c)
      (skewEntryCLM 1 r c) 0 := fun r c => by
    simpa [skewEntryCLM] using (skewEntryCLM 1 r c).hasFDerivAt (x := (0 : Fin 3 → ℝ))
  have hentry : ∀ i j : Fin 3, HasFDerivAt
      (fun a : Fin 3 → ℝ => Matrix.orthCayley (skewFromVec a) i j) (skewEntryCLM (-2) i j) 0 := by
    intro i j
    have h0 : skewFromVec (0 : Fin 3 → ℝ) = 0 := map_zero _
    have hAA : HasFDerivAt (fun a : Fin 3 → ℝ => (skewFromVec a * skewFromVec a) i j)
        (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) 0 := by
      simp only [Matrix.mul_apply]
      refine (HasFDerivAt.fun_sum (u := Finset.univ) fun k _ => ?_).congr_fderiv
        Finset.sum_const_zero
      exact ((hA i k).fun_mul (hA k j)).congr_fderiv (by simp [h0])
    have ht1 : HasFDerivAt (fun a : Fin 3 → ℝ => (2 * (d a)⁻¹) * skewFromVec a i j)
        (skewEntryCLM 2 i j) 0 := by
      refine (h2inv.fun_mul (hA i j)).congr_fderiv ?_
      ext da
      dsimp [d]
      simp [skewEntryCLM, skewFromVec, skewMat]
    have ht2 : HasFDerivAt
        (fun a : Fin 3 → ℝ => (2 * (d a)⁻¹) * (skewFromVec a * skewFromVec a) i j)
        (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) 0 :=
      (h2inv.fun_mul hAA).congr_fderiv (by ext da; simp [skewFromVec, skewMat])
    rw [show (fun a : Fin 3 → ℝ => Matrix.orthCayley (skewFromVec a) i j) = fun a =>
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j - (2 * (d a)⁻¹) * skewFromVec a i j) +
          (2 * (d a)⁻¹) * (skewFromVec a * skewFromVec a) i j by
      ext a; simp [d, orthCayley_skewFromVec_eq]]
    exact (((hasFDerivAt_const _ (0 : Fin 3 → ℝ)).fun_sub ht1).fun_add ht2).congr_fderiv
      (by ext da; simp [skewEntryCLM])
  rw [show (fun a : Fin 3 → ℝ => (Matrix.orthCayley (skewFromVec a)).toEuclideanLin x) =
      fun a => toLp3 (fun i => ∑ j : Fin 3, Matrix.orthCayley (skewFromVec a) i j * x.ofLp j) by
    ext a i; simp [toLp3, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]]
  refine (toLp3.hasFDerivAt.comp (0 : Fin 3 → ℝ) (hasFDerivAt_pi.mpr fun i =>
    HasFDerivAt.fun_sum fun j _ => (hentry i j).mul_const (x.ofLp j))).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro da
  ext i
  suffices hsum : ∑ j : Fin 3, x.ofLp j * (2 * skewFromVec da i j) =
      2 * ∑ j : Fin 3, skewFromVec da i j * x.ofLp j by
    simpa [skewApplyCLM, skewEntryCLM, toLp3, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      using hsum
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-! ### Global Fiber Counterexample on $K_5$ -/

/-- Five-node configuration in general position in $\mathbb{R}^3$. -/
noncomputable def k5BasePoints : Fin 5 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![0, 0, 0]
  | 1 => WithLp.toLp 2 ![1, 0, 0]
  | 2 => WithLp.toLp 2 ![0, 1, 0]
  | 3 => WithLp.toLp 2 ![0, 0, 1]
  | 4 => WithLp.toLp 2 ![1, 1, 1]

/-- Definitional values of `k5BasePoints`. -/
theorem k5BasePoints_def :
    k5BasePoints = ![WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![1, 0, 0],
      WithLp.toLp 2 ![0, 1, 0], WithLp.toLp 2 ![0, 0, 1], WithLp.toLp 2 ![1, 1, 1]] := by
  ext v a
  fin_cases v <;> fin_cases a <;> rfl

/-- Canonical angle weights for `k5BasePoints`. -/
noncomputable def k5AngleWeights : Fin 5 × Fin 5 × Fin 5 → ℝ × ℝ :=
  fun t => canonicalAnglePairWeights k5BasePoints t.1 t.2.1 t.2.2

/-- Canonical displacement weights for `k5BasePoints`. -/
noncomputable def k5DispWeights : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5 → Fin 4 → ℝ :=
  fun t => canonicalDispWeights k5BasePoints t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2

/-- All weights `(k5AngleWeights, k5DispWeights)` satisfy the paper's nondegeneracy conditions. -/
theorem k5BasePoints_weights_valid :
    (∀ t, (k5AngleWeights t).1 ^ 2 + (k5AngleWeights t).2 ^ 2 ≠ 0) ∧
      (∀ t, k5DispWeights t ≠ 0) :=
  ⟨fun t => (isAnglePairConstraint_canonicalAnglePairWeights k5BasePoints t.1 t.2.1 t.2.2).2,
   fun t => (isDispConstraint_canonicalDispWeights k5BasePoints
     t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2).2⟩

/-- Vertices `0, 1, 2` of `k5BasePoints` are not collinear. -/
theorem k5BasePoints_noncollinear :
    ¬ Collinear ℝ ({k5BasePoints 0, k5BasePoints 1,
      k5BasePoints 2} : Set (EuclideanSpace ℝ (Fin 3))) := by
  intro hcol
  obtain ⟨d, hd⟩ := (collinear_iff_of_mem (Set.mem_insert (k5BasePoints 0) _)).mp hcol
  obtain ⟨r1, hr1⟩ := hd (k5BasePoints 1) (by simp)
  obtain ⟨r2, hr2⟩ := hd (k5BasePoints 2) (by simp)
  have h1x := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v.ofLp 0) hr1
  have h1y := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v.ofLp 1) hr1
  have h2x := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v.ofLp 0) hr2
  have h2y := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v.ofLp 1) hr2
  simp only [k5BasePoints, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero] at h1x h1y h2x h2y
  rcases mul_eq_zero.mp h1y.symm with rfl | h1y0
  · simp at h1x
  · rcases mul_eq_zero.mp h2x.symm with rfl | h2x0
    · simp at h2y
    · simp [h2x0] at h1x

/-- `k5BasePoints` lies in the zero set of `angleDispFun`. -/
theorem k5BasePoints_angleDispFun_eq_zero :
    angleDispFun (⊤ : SimpleGraph (Fin 5)) k5AngleWeights k5DispWeights k5BasePoints = 0 :=
  angleDispFun_canonical_eq_zero (⊤ : SimpleGraph (Fin 5)) k5BasePoints

/-- `k5BasePoints` is infinitesimally angle-displacement rigid on $K_5$. -/
theorem k5BasePoints_isInfinitesimallyAngleDispRigid :
    IsInfinitesimallyAngleDispRigid (⊤ : SimpleGraph (Fin 5))
      k5AngleWeights k5DispWeights k5BasePoints := by
  let p := k5BasePoints
  let w := k5AngleWeights
  let μ := k5DispWeights
  rw [isInfinitesimallyAngleDispRigid_iff_finrank_ker_eq_seven (⊤ : SimpleGraph (Fin 5))
    k5BasePoints_angleDispFun_eq_zero k5BasePoints_noncollinear]
  have hle := trivialMotionSubspace_le_ker_rigidityMapOn
    (angleTripleFinset (⊤ : SimpleGraph (Fin 5))) (dispTupleFinset (⊤ : SimpleGraph (Fin 5)))
    w μ k5BasePoints_angleDispFun_eq_zero
  suffices hge : LinearMap.ker (rigidityMap (⊤ : SimpleGraph (Fin 5)) w μ p) ≤
      trivialMotionSubspace p by
    rw [le_antisymm hge hle]
    exact finrank_trivialMotionSubspace_eq_seven_of_not_collinear k5BasePoints_noncollinear
  intro dq hdq
  let t0 := dq 0
  let s0 := (dq 1 - dq 0).ofLp 0
  let a0 : Fin 3 → ℝ :=
    ![2⁻¹ * (dq 1 - dq 0).ofLp 1, 2⁻¹ * (dq 1 - dq 0).ofLp 2, 2⁻¹ * (dq 2 - dq 0).ofLp 2]
  let triv : Fin 5 → EuclideanSpace ℝ (Fin 3) := fun v =>
    s0 • p v + ((-2 : ℝ) • skewFromVec a0).toEuclideanLin (p v) + t0
  have htriv_mem : triv ∈ trivialMotionSubspace p := (mem_trivialMotionSubspace_iff p triv).mpr
    ⟨s0, (-2 : ℝ) • skewFromVec a0, t0, (skewAdjoint.submodule ℝ _).smul_mem _
      (skewFromVec_mem a0), fun _ => rfl⟩
  let dq' := dq - triv
  have hdq'_ker : dq' ∈ LinearMap.ker (rigidityMap (⊤ : SimpleGraph (Fin 5)) w μ p) :=
    sub_mem hdq (hle htriv_mem)
  have h0' : dq' 0 = 0 := by
    ext r
    fin_cases r <;> simp [dq', triv, t0, s0, a0, skewFromVec, skewMat, p, k5BasePoints,
      Matrix.toLpLin_apply]
  have h1' : dq' 1 = 0 := by
    ext r
    fin_cases r <;> simp [dq', triv, t0, s0, a0, skewFromVec, skewMat, p, k5BasePoints,
      Matrix.toLpLin_apply, Matrix.vecHead]
  have h2z : (dq' 2).ofLp 2 = 0 := by
    simp [dq', triv, t0, s0, a0, skewFromVec, skewMat, p, k5BasePoints,
      Matrix.toLpLin_apply, Matrix.vecHead, Matrix.vecTail]
  have hd01234 : dispVecEval (μ (0, 1, 2, 3, 4)) dq' (0, 1, 2, 3, 4) = 0 := by
    have hm : (0, 1, 2, 3, 4) ∈ dispTupleFinset (⊤ : SimpleGraph (Fin 5)) := by
      rw [mem_dispTupleFinset]
      decide
    ext r
    simpa [rigidityMap_def, rigidityMapOn_def] using
      congrArg (· (Sum.inr (⟨(0, 1, 2, 3, 4), hm⟩, r))) (LinearMap.mem_ker.mp hdq'_ker)
  have hμc := isDispConstraint_canonicalDispWeights p 0 1 2 3 4
  have hμ0 : μ (0, 1, 2, 3, 4) = fun idx =>
      if idx = 3 then μ (0, 1, 2, 3, 4) 3 else -μ (0, 1, 2, 3, 4) 3 := by
    have hx := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v.ofLp 0) hμc.1
    have hy := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v.ofLp 1) hμc.1
    have hz := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v.ofLp 2) hμc.1
    simp only [p, k5BasePoints, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hx hy hz
    dsimp only [μ, k5DispWeights]
    ext idx
    fin_cases idx <;> simp <;> linarith
  have hμ3ne : μ (0, 1, 2, 3, 4) 3 ≠ 0 := fun h3 => hμc.2 <| by
    change μ (0, 1, 2, 3, 4) = 0
    rw [hμ0]
    ext idx
    simp [h3]
  have hd4 : dq' 4 = dq' 2 + dq' 3 := by
    have hv := hd01234
    rw [dispVecEval_def, h0', h1', sub_zero, sub_zero, sub_zero, sub_zero, smul_zero, zero_add]
      at hv
    have h1 : μ (0, 1, 2, 3, 4) 1 = -μ (0, 1, 2, 3, 4) 3 := by
      have h := congrFun hμ0 1
      simpa using h
    have h2 : μ (0, 1, 2, 3, 4) 2 = -μ (0, 1, 2, 3, 4) 3 := by
      have h := congrFun hμ0 2
      simpa using h
    ext r
    have hr := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v.ofLp r) hv
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hr ⊢
    rw [h1, h2] at hr
    linarith [(mul_eq_zero.mp (show μ (0, 1, 2, 3, 4) 3 *
      ((dq' 4).ofLp r - (dq' 2).ofLp r - (dq' 3).ofLp r) = 0 by linarith)).resolve_left hμ3ne]
  have hang : ∀ i j k : Fin 5, (i, j, k) ∈ angleTripleFinset (⊤ : SimpleGraph (Fin 5)) →
      anglePairDeriv (w (i, j, k)) p dq' (i, j, k) = 0 := fun i j k ht => by
    simpa [rigidityMap_def, rigidityMapOn_def] using
      congrArg (· (Sum.inl ⟨(i, j, k), ht⟩)) (LinearMap.mem_ker.mp hdq'_ker)
  have ha012 := hang 0 1 2 (by rw [mem_angleTripleFinset]; decide)
  have ha013 := hang 0 1 3 (by rw [mem_angleTripleFinset]; decide)
  have ha023 := hang 0 2 3 (by rw [mem_angleTripleFinset]; decide)
  have ha123 := hang 1 2 3 (by rw [mem_angleTripleFinset]; decide)
  have ha014 := hang 0 1 4 (by rw [mem_angleTripleFinset]; decide)
  have hw : w (0, 1, 2) = (1, 0) ∧ w (0, 1, 3) = (1, 0) ∧ w (0, 2, 3) = (1, 0) ∧
      w (1, 2, 3) = (1, -1) ∧ w (0, 1, 4) = (1, -2⁻¹) := by
    simp [w, k5AngleWeights, canonicalAnglePairWeights_def, k5BasePoints, PiLp.inner_apply,
      Fin.sum_univ_three]
    norm_num
  rcases hw with ⟨hw012, hw013, hw023, hw123, hw014⟩
  rw [hw012, anglePairDeriv_eq_inner_diff, h0', h1'] at ha012
  rw [hw013, anglePairDeriv_eq_inner_diff, h0', h1'] at ha013
  rw [hw023, anglePairDeriv_eq_inner_diff, h0'] at ha023
  rw [hw123, anglePairDeriv_eq_inner_diff, h1'] at ha123
  rw [hw014, anglePairDeriv_eq_inner_diff, h0', h1', hd4] at ha014
  simp only [p, k5BasePoints, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply,
    PiLp.add_apply, PiLp.zero_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, h2z] at ha012 ha013 ha023 ha123 ha014
  have h2x : (dq' 2).ofLp 0 = 0 := by linarith
  have h3x : (dq' 3).ofLp 0 = 0 := by linarith
  have h3y : (dq' 3).ofLp 1 = 0 := by linarith
  have h2y3z : (dq' 2).ofLp 1 - 3 * (dq' 3).ofLp 2 = 0 := by linarith
  have h2y_plus_3z : (dq' 2).ofLp 1 + (dq' 3).ofLp 2 = 0 := by linarith
  have h2y : (dq' 2).ofLp 1 = 0 := by linarith
  have h3z : (dq' 3).ofLp 2 = 0 := by linarith
  have hdq'0 : dq' = 0 := by
    ext v r
    fin_cases v
    · simp [h0']
    · simp [h1']
    · fin_cases r <;> simp [h2x, h2y, h2z]
    · fin_cases r <;> simp [h3x, h3y, h3z]
    · change (dq' 4).ofLp r = 0
      rw [hd4]
      fin_cases r <;> simp [h2x, h2y, h2z, h3x, h3y, h3z]
  rw [sub_eq_zero.mp hdq'0]
  exact htriv_mem

/-- The zero configuration lies in `(angleDispFun ⊤ k5AngleWeights k5DispWeights)⁻¹' {f(p)}`. -/
theorem k5BasePoints_zero_mem_preimage :
    angleDispFun (⊤ : SimpleGraph (Fin 5)) k5AngleWeights k5DispWeights 0 =
      angleDispFun (⊤ : SimpleGraph (Fin 5)) k5AngleWeights k5DispWeights k5BasePoints := by
  rw [k5BasePoints_angleDispFun_eq_zero, angleDispFun_def]
  exact angleDispFunOn_const _ _ _ _ 0

/-- The zero configuration is not directly similar to `k5BasePoints`. -/
theorem k5BasePoints_not_areDirectlySimilar_zero : ¬ AreDirectlySimilar k5BasePoints 0 := by
  rintro ⟨s, Q, t, hs, hQ, hq⟩
  have h0 := hq 0
  have h1 := hq 1
  rw [Pi.zero_apply] at h0 h1
  have hdiff : (0 : EuclideanSpace ℝ (Fin 3)) =
      s • Q.toEuclideanLin (k5BasePoints 1 - k5BasePoints 0) := by
    calc
      (0 : EuclideanSpace ℝ (Fin 3)) = 0 - 0 := (sub_self 0).symm
      _ = s • Q.toEuclideanLin (k5BasePoints 1) + t -
            (s • Q.toEuclideanLin (k5BasePoints 0) + t) := by rw [← h1, ← h0]
      _ = s • Q.toEuclideanLin (k5BasePoints 1 - k5BasePoints 0) := by
          rw [map_sub, smul_sub]
          abel
  have hn := congrArg norm hdiff.symm
  rw [norm_smul, norm_toEuclideanLin_of_mem_specialOrthogonalGroup hQ, norm_zero,
    mul_eq_zero] at hn
  have h10 := sub_eq_zero.mp (norm_eq_zero.mp (hn.resolve_left (norm_ne_zero_iff.mpr hs)))
  have hx := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v.ofLp 0) h10
  simp [k5BasePoints] at hx

/-- At `0`, `rank (R(0)) ≤ 3 < 8 = 3 * 5 - 7`, refuting global rank `3n - 7` on the fiber. -/
theorem k5BasePoints_finrank_range_zero_lt :
    Module.finrank ℝ (LinearMap.range (rigidityMap (⊤ : SimpleGraph (Fin 5))
      k5AngleWeights k5DispWeights 0)) < 3 * Fintype.card (Fin 5) - 7 := by
  let param : (Fin 4 → EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] (Fin 5 → EuclideanSpace ℝ (Fin 3)) :=
    { toFun := fun d v => match v with
        | 0 => d 0
        | 1 => d 1
        | 2 => d 2
        | 3 => d 3
        | 4 => d 1 + d 2 + d 3 - (2 : ℝ) • d 0
      map_add' := fun x y => funext fun v => by fin_cases v <;> simp; module
      map_smul' := fun c x => funext fun v => by fin_cases v <;> simp; module }
  have hparam_inj : Function.Injective param := fun x y hxy => funext fun i => by
    fin_cases i <;> [exact congrFun hxy 0; exact congrFun hxy 1;
      exact congrFun hxy 2; exact congrFun hxy 3]
  have hle : LinearMap.range param ≤ LinearMap.ker (rigidityMap (⊤ : SimpleGraph (Fin 5))
      k5AngleWeights k5DispWeights 0) := by
    rintro _ ⟨d, rfl⟩
    rw [LinearMap.mem_ker]
    ext row
    rcases row with ⟨⟨i, j, k⟩, ht⟩ | ⟨⟨⟨i, j, k, h, l⟩, ht⟩, b⟩
    · simp [rigidityMap_def, rigidityMapOn_def, anglePairDeriv_def]
    · have hμc := isDispConstraint_canonicalDispWeights k5BasePoints i j k h l
      let M : Matrix (Fin 3) (Fin 3) ℝ :=
        Matrix.of fun r (c : Fin 3) => (![d 1 - d 0, d 2 - d 0, d 3 - d 0] c).ofLp r
      have hlin : ∀ v : Fin 5, param d v = M.toEuclideanLin (k5BasePoints v) + d 0 := fun v => by
        ext r
        fin_cases v
        · simp [param, k5BasePoints, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            Fin.sum_univ_three]
        · rw [PiLp.add_apply, Matrix.toLpLin_apply]
          dsimp [param]
          simp only [k5BasePoints, M, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            PiLp.sub_apply]
          ring
        · rw [PiLp.add_apply, Matrix.toLpLin_apply]
          dsimp [param]
          simp only [k5BasePoints, M, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            PiLp.sub_apply]
          ring
        · rw [PiLp.add_apply, Matrix.toLpLin_apply]
          dsimp [param]
          simp only [k5BasePoints, M, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            PiLp.sub_apply]
          ring
        · rw [PiLp.add_apply, Matrix.toLpLin_apply]
          dsimp [param]
          simp only [k5BasePoints, M, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            PiLp.sub_apply]
          ring
      have hvec : dispVecEval (k5DispWeights (i, j, k, h, l)) (param d) (i, j, k, h, l) = 0 := by
        rw [dispVecEval_def, hlin j, hlin i, hlin k, hlin h, hlin l]
        have hs : ∀ a b : Fin 5, M.toEuclideanLin (k5BasePoints a) + d 0 -
            (M.toEuclideanLin (k5BasePoints b) + d 0) =
            M.toEuclideanLin (k5BasePoints a - k5BasePoints b) := fun a b => by
          rw [map_sub]
          abel
        simp only [hs, ← map_smul, ← map_add]
        dsimp only [k5DispWeights]
        rw [hμc.1, map_zero]
      change (dispVecEval (k5DispWeights (i, j, k, h, l)) (param d) (i, j, k, h, l)).ofLp b = 0
      rw [hvec]
      rfl
  have h12 : 12 ≤ Module.finrank ℝ (LinearMap.ker (rigidityMap (⊤ : SimpleGraph (Fin 5))
      k5AngleWeights k5DispWeights 0)) := by
    calc
      12 = Module.finrank ℝ (Fin 4 → EuclideanSpace ℝ (Fin 3)) := by
        rw [Module.finrank_pi_fintype, Fin.sum_univ_four, finrank_euclideanSpace_fin]
      _ = Module.finrank ℝ (LinearMap.range param) :=
        (LinearEquiv.ofInjective param hparam_inj).finrank_eq
      _ ≤ _ := Submodule.finrank_mono hle
  have hrk := LinearMap.finrank_range_add_finrank_ker
    (rigidityMap (⊤ : SimpleGraph (Fin 5)) k5AngleWeights k5DispWeights 0)
  rw [finrank_configSpace, Fintype.card_fin] at hrk
  have : Fintype.card (Fin 5) = 5 := Fintype.card_fin 5
  omega

/-- Bundled global counterexample to the unamended complete-graph fiber/rank claim on $K_5$. -/
theorem theorem2_counterexample_k5 :
    IsInfinitesimallyAngleDispRigid (⊤ : SimpleGraph (Fin 5))
      k5AngleWeights k5DispWeights k5BasePoints ∧
    ((∀ t, (k5AngleWeights t).1 ^ 2 + (k5AngleWeights t).2 ^ 2 ≠ 0) ∧
      (∀ t, k5DispWeights t ≠ 0)) ∧
    angleDispFun (⊤ : SimpleGraph (Fin 5)) k5AngleWeights k5DispWeights 0 =
      angleDispFun (⊤ : SimpleGraph (Fin 5)) k5AngleWeights k5DispWeights k5BasePoints ∧
    ¬ AreDirectlySimilar k5BasePoints 0 ∧
    Module.finrank ℝ (LinearMap.range (rigidityMap (⊤ : SimpleGraph (Fin 5))
      k5AngleWeights k5DispWeights 0)) < 3 * Fintype.card (Fin 5) - 7 :=
  ⟨k5BasePoints_isInfinitesimallyAngleDispRigid, k5BasePoints_weights_valid,
   k5BasePoints_zero_mem_preimage, k5BasePoints_not_areDirectlySimilar_zero,
   k5BasePoints_finrank_range_zero_lt⟩

/-! ### Sharp Orbit Inclusion and Local 7-Dimensional Manifold Chart -/

section SharpRepairs

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The direct similarity orbit of `p` is contained in the fiber `(angleDispFun G w μ)⁻¹' {f(p)}`
whenever `angleDispFun G w μ p = 0`. -/
theorem orbit_subset_preimage_angleDispFun (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V × V × V → ℝ × ℝ) (μ : V × V × V × V × V → Fin 4 → ℝ)
    {p : V → EuclideanSpace ℝ (Fin 3)} (hp : angleDispFun G w μ p = 0) :
    { q | AreDirectlySimilar p q } ⊆
      (angleDispFun G w μ)⁻¹' {angleDispFun G w μ p} := by
  intro q hq
  rw [Set.mem_preimage, Set.mem_singleton_iff, hp]
  exact angleDispFun_eq_zero_of_areDirectlySimilar G w μ hp hq

variable [DecidableRel (⊤ : SimpleGraph V).Adj]

/-- Every configuration directly similar to an infinitesimally rigid complete-graph configuration
has kernel dimension `7`. -/
theorem finrank_ker_rigidityMap_of_areDirectlySimilar
    {w : V × V × V → ℝ × ℝ} {μ : V × V × V × V × V → Fin 4 → ℝ}
    {p q : V → EuclideanSpace ℝ (Fin 3)}
    (hrig : IsInfinitesimallyAngleDispRigid (⊤ : SimpleGraph V) w μ p)
    (hpq : AreDirectlySimilar p q) :
    Module.finrank ℝ (LinearMap.ker (rigidityMap (⊤ : SimpleGraph V) w μ q)) = 7 := by
  rw [rigidityMap_def, finrank_ker_rigidityMapOn_of_areDirectlySimilar _ _ w μ hpq]
  exact hrig.2

/-- Every configuration directly similar to an infinitesimally rigid complete-graph configuration
has rigidity-operator rank `3 * card V - 7`. -/
theorem finrank_range_rigidityMap_of_areDirectlySimilar
    {w : V × V × V → ℝ × ℝ} {μ : V × V × V × V × V → Fin 4 → ℝ}
    {p q : V → EuclideanSpace ℝ (Fin 3)}
    (hrig : IsInfinitesimallyAngleDispRigid (⊤ : SimpleGraph V) w μ p)
    (hpq : AreDirectlySimilar p q) :
    Module.finrank ℝ (LinearMap.range (rigidityMap (⊤ : SimpleGraph V) w μ q)) =
      3 * Fintype.card V - 7 := by
  have h := LinearMap.finrank_range_add_finrank_ker (rigidityMap (⊤ : SimpleGraph V) w μ q)
  rw [finrank_ker_rigidityMap_of_areDirectlySimilar hrig hpq, finrank_configSpace] at h
  omega

/-- Sharp local and 7-dimensional smooth chart repair for infinitesimally angle-displacement
rigid complete networks via the real orthogonal Cayley transform and inverse function theorem. -/
theorem local_preimage_smooth_chart_of_isInfinitesimallyAngleDispRigid
    {w : V × V × V → ℝ × ℝ} {μ : V × V × V × V × V → Fin 4 → ℝ}
    {p : V → EuclideanSpace ℝ (Fin 3)}
    (hrig : IsInfinitesimallyAngleDispRigid (⊤ : SimpleGraph V) w μ p) :
    ∃ (U : Set (V → EuclideanSpace ℝ (Fin 3)))
      (W : Set (ℝ × (Fin 3 → ℝ) × EuclideanSpace ℝ (Fin 3)))
      (chart : (V → EuclideanSpace ℝ (Fin 3)) → ℝ × (Fin 3 → ℝ) × EuclideanSpace ℝ (Fin 3))
      (invChart : ℝ × (Fin 3 → ℝ) × EuclideanSpace ℝ (Fin 3) → (V → EuclideanSpace ℝ (Fin 3))),
      IsOpen U ∧ p ∈ U ∧ IsOpen W ∧ 0 ∈ W ∧
        ContDiff ℝ ⊤ chart ∧ ContDiffOn ℝ ⊤ invChart W ∧
        (∀ q ∈ U, angleDispFun (⊤ : SimpleGraph V) w μ q =
            angleDispFun (⊤ : SimpleGraph V) w μ p ↔ AreDirectlySimilar p q) ∧
        (∀ q ∈ U, angleDispFun (⊤ : SimpleGraph V) w μ q = 0 →
            chart q ∈ W ∧ invChart (chart q) = q) ∧
        (∀ u ∈ W, invChart u ∈ U ∧ angleDispFun (⊤ : SimpleGraph V) w μ (invChart u) = 0 ∧
            chart (invChart u) = u) ∧
        (∀ q ∈ U, angleDispFun (⊤ : SimpleGraph V) w μ q = 0 →
            Module.finrank ℝ (LinearMap.ker (rigidityMap (⊤ : SimpleGraph V) w μ q)) = 7 ∧
            Module.finrank ℝ (LinearMap.range (rigidityMap (⊤ : SimpleGraph V) w μ q)) =
              3 * Fintype.card V - 7) := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let Cfg := V → E3
  let P := ℝ × (Fin 3 → ℝ) × E3
  have hp0 := angleDispFun_eq_zero_of_isInfinitesimallyAngleDispRigid (⊤ : SimpleGraph V) hrig
  have htriv7 : Module.finrank ℝ (trivialMotionSubspace p) = 7 := by rw [← hrig.1]; exact hrig.2
  obtain ⟨i, j, k, hnc⟩ := exists_not_collinear_of_finrank_trivialMotionSubspace_eq_seven htriv7
  let K_lp := (trivialMotionSubspace p).map configToLp.toLinearMap
  let eKLp : P ≃L[ℝ] K_lp := ((((LinearEquiv.refl ℝ ℝ).prodCongr (skewFromVecEquiv.prodCongr
    (LinearEquiv.refl ℝ E3))).trans (trivialMotionLinearEquivOfNotCollinear hnc)).trans
    ((trivialMotionSubspace p).equivMapOfInjective configToLp.toLinearMap
      configToLp.injective)).toContinuousLinearEquiv
  let R := LinearMap.range (rigidityMap (⊤ : SimpleGraph V) w μ p)
  let πK : Cfg →L[ℝ] P := eKLp.symm.toContinuousLinearMap.comp
    (K_lp.orthogonalProjectionOnto.comp configToLp.toContinuousLinearMap)
  let πR := R.orthogonalProjectionOnto
  let G : Cfg → P × R := fun q => (πK (q - p), πR (angleDispFun (⊤ : SimpleGraph V) w μ q))
  let DG : Cfg →L[ℝ] P × R := πK.prod (πR.comp (angleDispDerivCLM
    (angleTripleFinset (⊤ : SimpleGraph V)) (dispTupleFinset (⊤ : SimpleGraph V)) w μ p))
  have hG_cd : ContDiff ℝ ⊤ G := (πK.contDiff.comp (contDiff_id.sub contDiff_const)).prodMk
    (πR.contDiff.comp (contDiff_angleDispFunOn _ _ w μ))
  have hG_fd : HasFDerivAt G DG p :=
    ((πK.hasFDerivAt.comp p ((hasFDerivAt_id p).sub
      (hasFDerivAt_const p p))).congr_fderiv
      (by apply ContinuousLinearMap.ext; intro dq; simp)).prodMk
      (πR.hasFDerivAt.comp p (hasFDerivAt_angleDispFunOn _ _ w μ p))
  have hDG_inj : Function.Injective DG := by
    rw [injective_iff_map_eq_zero]
    intro dq hdq
    have h1 := congrArg Prod.fst hdq
    have h2 := congrArg Prod.snd hdq
    dsimp [DG] at h1 h2
    have hR0 : rigidityMap (⊤ : SimpleGraph V) w μ p dq = 0 := congrArg Subtype.val
      ((R.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, ⟨dq, rfl⟩⟩).symm.trans h2)
    have hidK := K_lp.orthogonalProjectionOnto_mem_subspace_eq_self
      ⟨_, Submodule.mem_map_of_mem (by rw [← hrig.1]; exact LinearMap.mem_ker.mpr hR0)⟩
    have hproj0 : K_lp.orthogonalProjectionOnto (configToLp dq) = 0 := by
      have h1' : eKLp.symm (K_lp.orthogonalProjectionOnto (configToLp dq)) = 0 := by
        simpa [πK] using h1
      exact (eKLp.symm.map_eq_zero_iff).mp h1'
    exact configToLp.injective (congrArg Subtype.val (hidK.symm.trans hproj0))
  have hdim_eq : Module.finrank ℝ Cfg = Module.finrank ℝ (P × R) := by
    have hP7 : Module.finrank ℝ P = 7 := by
      dsimp [P, E3]
      rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, Module.finrank_pi_fintype,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, Module.finrank_self,
        finrank_euclideanSpace_fin]
      norm_num
    have hRK := LinearMap.finrank_range_add_finrank_ker (rigidityMap (⊤ : SimpleGraph V) w μ p)
    change Module.finrank ℝ R + Module.finrank ℝ (LinearMap.ker _) = _ at hRK
    rw [hrig.2, finrank_configSpace] at hRK
    rw [Module.finrank_prod, hP7, finrank_configSpace]
    omega
  let eDG : Cfg ≃L[ℝ] P × R := (LinearEquiv.ofBijective DG.toLinearMap
    ⟨hDG_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp
      hDG_inj⟩).toContinuousLinearEquiv
  obtain ⟨Θ, hΘ_eq, hpΘ, _, _⟩ := TauCeti.ContDiffOn.exists_openPartialHomeomorph
    hG_cd.contDiffOn isOpen_univ trivial le_top (e := eDG) (by rw [hG_fd.fderiv]; ext dq <;> rfl)
  let Φ : P → Cfg := fun ⟨s, a, t⟩ v =>
    (1 + s) • (Matrix.orthCayley (skewFromVec a)).toEuclideanLin (p v) + t
  have hΦ0 : Φ 0 = p := funext fun v => by
    change (1 + (0 : ℝ)) • (Matrix.orthCayley (skewFromVec 0)).toEuclideanLin (p v) + 0 = p v
    have hs0 : skewFromVec (0 : Fin 3 → ℝ) = 0 := map_zero _
    simp [hs0, Matrix.orthCayley_zero]
  have hΦ_cd : ContDiff ℝ ⊤ Φ := contDiff_pi' fun v => ((contDiff_const.add contDiff_fst).smul
    ((contDiff_orthCayley_toEuclideanLin (p v)).comp (contDiff_fst.comp contDiff_snd))).add
      (contDiff_snd.comp contDiff_snd)
  let pr1 := ContinuousLinearMap.fst ℝ ℝ ((Fin 3 → ℝ) × E3)
  let pr21 := (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) E3).comp (ContinuousLinearMap.snd ℝ ℝ _)
  let pr22 := (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) E3).comp (ContinuousLinearMap.snd ℝ ℝ _)
  have hΦ_fd : HasFDerivAt Φ (configToLp.symm.toContinuousLinearMap.comp
      ((Submodule.subtypeL K_lp).comp eKLp.toContinuousLinearMap)) 0 := by
    have hΦ_v : ∀ v : V, HasFDerivAt (fun x : P => Φ x v)
        (pr1.smulRight (p v) + (skewApplyCLM (p v)).comp pr21 + pr22) 0 := fun v => by
      have hs_fd : HasFDerivAt (fun x : P => 1 + x.1) pr1 0 :=
        ((hasFDerivAt_const (1 : ℝ) (0 : P)).fun_add pr1.hasFDerivAt).congr_fderiv (by simp)
      have ha_fd := (hasFDerivAt_orthCayley_toEuclideanLin (p v)).comp (0 : P)
        (g := fun a : Fin 3 → ℝ => (Matrix.orthCayley (skewFromVec a)).toEuclideanLin (p v))
        pr21.hasFDerivAt
      have h0 : skewFromVec (0 : Fin 3 → ℝ) = 0 := map_zero _
      refine ((hs_fd.smul ha_fd).fun_add pr22.hasFDerivAt).congr_fderiv ?_
      simp [h0, Matrix.orthCayley_zero, add_comm]
    refine (hasFDerivAt_pi.mpr hΦ_v).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro ⟨ds, da, dt⟩
    ext v r
    have hsk : ∀ x a, skewApplyCLM x a = ((-2 : ℝ) • skewFromVec a).toEuclideanLin x :=
      fun _ _ => rfl
    change (pr1.smulRight (p v) (ds, da, dt) + (skewApplyCLM (p v)).comp pr21 (ds, da, dt) +
        pr22 (ds, da, dt)).ofLp r =
      (ds • p v + ((-2 : ℝ) • skewFromVec da).toEuclideanLin (p v) + dt).ofLp r
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, hsk, pr1, pr21, pr22]
    rfl
  let h : P → P := fun u => (G (Φ u)).1
  have hh_cd : ContDiff ℝ ⊤ h := contDiff_fst.comp (hG_cd.comp hΦ_cd)
  have hh_fd : HasFDerivAt h (ContinuousLinearMap.id ℝ P) 0 := by
    refine ((hΦ0 ▸ hG_fd).comp (0 : P) hΦ_fd).fst.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro u
    have hid := K_lp.orthogonalProjectionOnto_mem_subspace_eq_self (eKLp u)
    change eKLp.symm (K_lp.orthogonalProjectionOnto (configToLp (configToLp.symm
      (eKLp u : EuclideanSpace ℝ (V × Fin 3))))) = u
    rw [configToLp.apply_symm_apply, hid, eKLp.symm_apply_apply]
  let S₀ : Set P := { u : P | |u.1| < 1 } ∩ Φ ⁻¹' Θ.source
  have hS₀_open : IsOpen S₀ := (isOpen_lt (continuous_abs.comp continuous_fst)
    continuous_const).inter (Θ.open_source.preimage hΦ_cd.continuous)
  obtain ⟨Ψ, hΨ_eq, h0Ψ, hΨ_sub, hΨ_symm⟩ := TauCeti.ContDiffOn.exists_openPartialHomeomorph
    hh_cd.contDiffOn hS₀_open (⟨by simp, by simpa [hΦ0] using hpΘ⟩ : (0 : P) ∈ S₀) le_top
    (e := ContinuousLinearEquiv.refl ℝ P) (by rw [hh_fd.fderiv]; rfl)
  let chart : Cfg → P := fun q => (G q).1
  let invChart : P → Cfg := fun u => Φ (Ψ.symm u)
  let U : Set Cfg := Θ.source ∩ chart ⁻¹' Ψ.target
  have hU_open := Θ.open_source.inter (Ψ.open_target.preimage (contDiff_fst.comp hG_cd).continuous)
  have hpU : p ∈ U := ⟨hpΘ, by
    rw [Set.mem_preimage]
    have hpG : chart p = Ψ 0 := by change (G p).1 = Ψ 0; rw [← hΦ0, hΨ_eq]
    rw [hpG]
    exact Ψ.map_source h0Ψ⟩
  have hΦ_sim : ∀ u ∈ S₀, AreDirectlySimilar p (Φ u) := by
    rintro ⟨s, a, t⟩ hu
    have hs_abs : |s| < 1 := hu.1
    exact ⟨1 + s, Matrix.orthCayley (skewFromVec a), t, by linarith [neg_lt_of_abs_lt hs_abs],
      Matrix.orthCayley_mem_specialOrthogonalGroup (skewFromVec_mem a), fun _ => rfl⟩
  have hinv_mem : ∀ u ∈ Ψ.target, invChart u ∈ U ∧
      angleDispFun (⊤ : SimpleGraph V) w μ (invChart u) = 0 ∧ chart (invChart u) = u := by
    intro u hu
    have hvS := hΨ_sub (Ψ.map_target hu)
    have hcu : chart (invChart u) = u := by
      change h (Ψ.symm u) = u
      rw [← hΨ_eq]
      exact Ψ.right_inv hu
    exact ⟨⟨hvS.2, by simpa [hcu] using hu⟩,
      angleDispFun_eq_zero_of_areDirectlySimilar _ w μ hp0 (hΦ_sim _ hvS), hcu⟩
  have hq_inv : ∀ q ∈ U, angleDispFun (⊤ : SimpleGraph V) w μ q = 0 → q = invChart (chart q) := by
    intro q hqU hq0
    have hi := hinv_mem (chart q) hqU.2
    have hGq : G q = G (invChart (chart q)) := Prod.ext hi.2.2.symm <| by
      change πR (angleDispFun _ w μ q) = πR (angleDispFun _ w μ (invChart (chart q)))
      rw [hq0, hi.2.1]
    have hinj := Θ.injOn hqU.1 hi.1.1
    rw [hΘ_eq] at hinj
    exact hinj hGq
  refine ⟨U, Ψ.target, chart, invChart, hU_open, hpU, Ψ.open_target, ?_,
    contDiff_fst.comp hG_cd, hΦ_cd.comp_contDiffOn hΨ_symm, ?_,
    fun q hqU hq0 => ⟨hqU.2, (hq_inv q hqU hq0).symm⟩, hinv_mem, fun q hqU hq0 => ?_⟩
  · have h0h : h 0 = 0 := by simp [h, hΦ0, G, πK]
    change (0 : P) ∈ Ψ.target
    rw [← h0h, ← hΨ_eq]
    exact Ψ.map_source h0Ψ
  · intro q hqU
    rw [hp0]
    exact ⟨fun hq0 => by rw [hq_inv q hqU hq0]; exact hΦ_sim _ (hΨ_sub (Ψ.map_target hqU.2)),
      fun hpq => angleDispFun_eq_zero_of_areDirectlySimilar _ w μ hp0 hpq⟩
  · have hpq : AreDirectlySimilar p q := by
      rw [hq_inv q hqU hq0]
      exact hΦ_sim _ (hΨ_sub (Ψ.map_target hqU.2))
    exact ⟨finrank_ker_rigidityMap_of_areDirectlySimilar hrig hpq,
      finrank_range_rigidityMap_of_areDirectlySimilar hrig hpq⟩

/-- Local orbit characterization for infinitesimally angle-displacement rigid complete networks:
on an open neighborhood `U` of `p`, `f(q) = f(p)` if and only if `AreDirectlySimilar p q`. -/
theorem local_preimage_eq_orbit_of_isInfinitesimallyAngleDispRigid
    {w : V × V × V → ℝ × ℝ} {μ : V × V × V × V × V → Fin 4 → ℝ}
    {p : V → EuclideanSpace ℝ (Fin 3)}
    (hrig : IsInfinitesimallyAngleDispRigid (⊤ : SimpleGraph V) w μ p) :
    ∃ U : Set (V → EuclideanSpace ℝ (Fin 3)), IsOpen U ∧ p ∈ U ∧
      ∀ q ∈ U, angleDispFun (⊤ : SimpleGraph V) w μ q =
        angleDispFun (⊤ : SimpleGraph V) w μ p ↔ AreDirectlySimilar p q := by
  obtain ⟨U, _, _, _, hU, hpU, _, _, _, _, hiff, _⟩ :=
    local_preimage_smooth_chart_of_isInfinitesimallyAngleDispRigid hrig
  exact ⟨U, hU, hpU, hiff⟩

end SharpRepairs
end CounterexampleAndRepairs

end Papers.arxiv_2312_11888
