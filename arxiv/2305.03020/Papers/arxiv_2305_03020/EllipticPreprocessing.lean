module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastian Zapf, Johannes Haubner, Lukas
   Baumgärtner, Stephan Schmidt, "Medical Image Registration Using Optimal Control of a Linear
   Hyperbolic Transport Equation with a DG Discretization", arXiv:2305.03020,
   https://arxiv.org/abs/2305.03020, DOI: https://doi.org/10.1137/23m1570727. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03020.Optimization
public import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Elliptic Velocity Pre-Processing and Cholesky `L²`–`ℓ²` Mass-Matrix Transformation

Formalizes Section 3.3 of Zapf, Haubner, Baumgärtner, and Schmidt (`arXiv:2305.03020`), under
standard Lean axioms: elliptic pre-processing (`ellipticPreprocBilin`, `IsEllipticPreprocWeakSol`,
`ellipticPreprocSolL`, `ellipticPreprocWeakSol_existsUnique`, `ellipticPreprocWeakSol_unique`,
`ellipticPreprocWeakSol_witness_nonzero`, `isEllipticPreprocWeakSol_iff_isMinOn`,
`sobolevH10Vec_frontierTrace_eq_zero`, `sobolevH10Vec_frontierTrace_eq_zero_of_convex`,
`ellipticPreprocWeakSol_bump_witness_1d`) and Cholesky `L²`–`ℓ²` scaling (`choleskyControlToDof`,
`choleskyInnerProduct_eq`, `posDefCholeskyInnerProduct_eq`, `lumpedMassCholeskyInnerProduct_eq`,
`femMassMatrix_velocityL2Reg_eq`, `lumpedMassCholesky_witness`).

## Formalization Notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_03020

open Filter Function Matrix MeasureTheory Metric Set Topology
open scoped Distributions Gradient InnerProductSpace Matrix NNReal

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

section EllipticVelocityPreprocessing

private def preprocValL {d : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) :
    TauCeti.PDE.SobolevH10Vec Ω →L[ℝ]
      PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
  (TauCeti.PDE.sobolevH1VecValueL (Ω := Ω)).comp (TauCeti.PDE.sobolevH10VecInclL (Ω := Ω))

private def preprocGradL {d : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) :
    TauCeti.PDE.SobolevH10Vec Ω →L[ℝ] PiLp 2 (fun _ : Fin d ↦
      PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))) :=
  (TauCeti.PDE.sobolevGradL (Ω := Ω)).comp (TauCeti.PDE.sobolevH10VecInclL (Ω := Ω))

private def realInnerBilinL {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] :
    H →L[ℝ] H →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun x ↦
        { toFun := fun y ↦ ⟪x, y⟫_ℝ
          map_add' := fun y₁ y₂ ↦ inner_add_right x y₁ y₂
          map_smul' := fun c y ↦ by simp [inner_smul_right] }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ inner_add_left x₁ x₂ y
      map_smul' := fun c x ↦ LinearMap.ext fun y ↦ by simp [inner_smul_left] }
    1 fun x y ↦ by simpa [one_mul] using abs_real_inner_le_norm x y

/-- Continuous weak bilinear form for the elliptic velocity pre-processing equation
`α v - β Δv = ṽ` on `H¹₀(Ω; ℝ^d)` (`\eqref{math:velocity-pre--processing}`, Section 3.3):
`a_{α,β}(u, v) = α ⟪u, v⟫_{L²(Ω)^d} + β ⟪∇u, ∇v⟫_{L²(Ω)^{d×d}}`. -/
def ellipticPreprocBilin {d : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (α β : ℝ) :
    TauCeti.PDE.SobolevH10Vec Ω →L[ℝ] TauCeti.PDE.SobolevH10Vec Ω →L[ℝ] ℝ :=
  α • realInnerBilinL.bilinearComp (preprocValL Ω) (preprocValL Ω) +
    β • realInnerBilinL.bilinearComp (preprocGradL Ω) (preprocGradL Ω)

@[simp]
theorem ellipticPreprocBilin_apply {d : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) (α β : ℝ)
    (u v : TauCeti.PDE.SobolevH10Vec Ω) :
    ellipticPreprocBilin Ω α β u v =
      α * ⟪TauCeti.PDE.sobolevH1VecValueL (TauCeti.PDE.sobolevH10VecInclL u),
            TauCeti.PDE.sobolevH1VecValueL (TauCeti.PDE.sobolevH10VecInclL v)⟫_ℝ +
        β * ⟪TauCeti.PDE.sobolevGradL (TauCeti.PDE.sobolevH10VecInclL u),
              TauCeti.PDE.sobolevGradL (TauCeti.PDE.sobolevH10VecInclL v)⟫_ℝ := by rfl

theorem ellipticPreprocBilin_symm {d : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) (α β : ℝ)
    (u v : TauCeti.PDE.SobolevH10Vec Ω) :
    ellipticPreprocBilin Ω α β u v = ellipticPreprocBilin Ω α β v u := by
  simp only [ellipticPreprocBilin_apply]; congr 1 <;> congr 1 <;> exact real_inner_comm _ _

private theorem ellipticPreprocBilin_self_eq {d : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) (α β : ℝ)
    (u : TauCeti.PDE.SobolevH10Vec Ω) :
    ellipticPreprocBilin Ω α β u u =
      α * ‖TauCeti.PDE.sobolevH1VecValueL (TauCeti.PDE.sobolevH10VecInclL u)‖ ^ 2 +
        β * ‖TauCeti.PDE.sobolevGradL (TauCeti.PDE.sobolevH10VecInclL u)‖ ^ 2 := by
  simp only [ellipticPreprocBilin_apply, real_inner_self_eq_norm_sq]

theorem ellipticPreprocBilin_self_nonneg {d : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (u : TauCeti.PDE.SobolevH10Vec Ω) :
    0 ≤ ellipticPreprocBilin Ω α β u u := by rw [ellipticPreprocBilin_self_eq]; positivity

/-- Weak solution predicate on canonical `H¹₀(Ω; ℝ^d)` for the homogeneous Dirichlet elliptic
velocity pre-processing system `α v - β Δv = ṽ` (`\eqref{math:velocity-pre--processing}`,
Section 3.3). -/
@[expose] def IsEllipticPreprocWeakSol {d : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) (α β : ℝ)
    (vtilde : PiLp 2 (fun _ : Fin d ↦
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (v : TauCeti.PDE.SobolevH10Vec Ω) : Prop :=
  ∀ w : TauCeti.PDE.SobolevH10Vec Ω,
    ellipticPreprocBilin Ω α β v w =
      ⟪vtilde, TauCeti.PDE.sobolevH1VecValueL (TauCeti.PDE.sobolevH10VecInclL w)⟫_ℝ

/-- Coercivity of `ellipticPreprocBilin Ω α β` on any open set `Ω ⊆ ℝ^d` when `α > 0` and
`β > 0`, with coercivity constant `min α β`. -/
theorem ellipticPreprocBilin_isCoercive_of_pos {d : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) : IsCoercive (ellipticPreprocBilin Ω α β) := by
  refine ⟨min α β, lt_min hα hβ, fun u ↦ ?_⟩
  rw [ellipticPreprocBilin_self_eq]
  let x := TauCeti.PDE.sobolevH10VecInclL u
  have hmin : min α β * ‖u‖ * ‖u‖ ≤
      min α β * (‖TauCeti.PDE.sobolevH1VecValueL x‖ ^ 2 + ‖TauCeti.PDE.sobolevGradL x‖ ^ 2) := by
    rw [mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (norm_nonneg u) (TauCeti.PDE.norm_sobolevH10VecInclL u).ge 2).trans_eq
        (TauCeti.PDE.norm_sobolevH1Vec_sq_eq x)) (lt_min hα hβ).le
  linarith [mul_le_mul_of_nonneg_right (min_le_left α β)
    (sq_nonneg ‖TauCeti.PDE.sobolevH1VecValueL x‖),
    mul_le_mul_of_nonneg_right (min_le_right α β) (sq_nonneg ‖TauCeti.PDE.sobolevGradL x‖)]

/-- Coercivity of `ellipticPreprocBilin Ω α β` on any bounded open set `Ω ⊆ ℝ^d` for `α ≥ 0`
and `β > 0` via `TauCeti.PDE.poincare_sobolevH10Vec`. -/
theorem ellipticPreprocBilin_isCoercive_of_isBounded {d : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    IsCoercive (ellipticPreprocBilin Ω α β) := by
  obtain ⟨C, hC, hP⟩ := TauCeti.PDE.poincare_sobolevH10Vec hΩ
  refine ⟨β * C, mul_pos hβ hC, fun u ↦ ?_⟩
  rw [ellipticPreprocBilin_self_eq]
  have hval : 0 ≤ α * ‖TauCeti.PDE.sobolevH1VecValueL (TauCeti.PDE.sobolevH10VecInclL u)‖ ^ 2 :=
    by positivity
  have hgrad : β * C * ‖u‖ * ‖u‖ ≤
      β * ‖TauCeti.PDE.sobolevGradL (TauCeti.PDE.sobolevH10VecInclL u)‖ ^ 2 := by
    rw [mul_assoc (β * C), ← sq, mul_assoc β C]; exact mul_le_mul_of_nonneg_left (hP u) hβ.le
  linarith

private def dualPullbackL {H L : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    [SeminormedAddCommGroup L] [NormedSpace ℝ L] (T : H →L[ℝ] L) :
    StrongDual ℝ L →L[ℝ] StrongDual ℝ H :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ φ.comp T
      map_add' := fun φ₁ φ₂ ↦ ContinuousLinearMap.add_comp φ₁ φ₂ T
      map_smul' := fun c φ ↦ ContinuousLinearMap.smul_comp c φ T }
    ‖T‖ fun φ ↦ by rw [mul_comm]; exact ContinuousLinearMap.opNorm_comp_le φ T

private def preprocForcingL {d : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    [CompleteSpace (TauCeti.PDE.SobolevH10Vec Ω)] :
    PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) →L[ℝ]
      TauCeti.PDE.SobolevH10Vec Ω :=
  (InnerProductSpace.toDual ℝ (TauCeti.PDE.SobolevH10Vec Ω)).symm.toLinearIsometry
    |>.toContinuousLinearMap.comp ((dualPullbackL (preprocValL Ω)).comp
      (InnerProductSpace.toDual ℝ _).toLinearIsometry.toContinuousLinearMap)

private theorem inner_preprocForcingL {d : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    [CompleteSpace (TauCeti.PDE.SobolevH10Vec Ω)]
    (vtilde : PiLp 2 (fun _ : Fin d ↦
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (w : TauCeti.PDE.SobolevH10Vec Ω) :
    ⟪preprocForcingL Ω vtilde, w⟫_ℝ =
      ⟪vtilde, TauCeti.PDE.sobolevH1VecValueL (TauCeti.PDE.sobolevH10VecInclL w)⟫_ℝ := by
  dsimp only [preprocForcingL, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    dualPullbackL, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [InnerProductSpace.toDual_symm_apply]; rfl

/-- Continuous linear solution operator `ṽ ↦ v` from `L²(Ω)^d` to `H¹₀(Ω; ℝ^d)` for
`α v - β Δv = ṽ` (`\eqref{math:velocity-pre--processing}`, Section 3.3). -/
def ellipticPreprocSolL {d : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 < β)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) →L[ℝ]
      TauCeti.PDE.SobolevH10Vec Ω :=
  (ellipticPreprocBilin_isCoercive_of_isBounded Ω hα hβ
    hΩ).continuousLinearEquivOfBilin.symm.toContinuousLinearMap.comp (preprocForcingL Ω)

/-- `ellipticPreprocSolL` maps every `ṽ ∈ L²(Ω)^d` to a weak solution in `H¹₀(Ω; ℝ^d)`. -/
theorem ellipticPreprocSolL_isWeakSol {d : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) (α β : ℝ)
    (hα : 0 ≤ α) (hβ : 0 < β) (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (vtilde : PiLp 2 (fun _ : Fin d ↦
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))) :
    IsEllipticPreprocWeakSol Ω α β vtilde (ellipticPreprocSolL Ω α β hα hβ hΩ vtilde) := fun w ↦ by
  have hcoerc := ellipticPreprocBilin_isCoercive_of_isBounded Ω hα hβ hΩ
  change ellipticPreprocBilin Ω α β
    (hcoerc.continuousLinearEquivOfBilin.symm (preprocForcingL Ω vtilde)) w = _
  rw [← hcoerc.continuousLinearEquivOfBilin_apply,
    hcoerc.continuousLinearEquivOfBilin.apply_symm_apply]
  exact inner_preprocForcingL Ω vtilde w

/-- **Existence and uniqueness of weak solutions to elliptic velocity pre-processing
(`\eqref{math:velocity-pre--processing}`, Section 3.3)**: for `α ≥ 0`, `β > 0`, and bounded open
`Ω ⊆ ℝ^d`, every `vtilde ∈ L²(Ω)^d` admits a unique weak solution `v ∈ H¹₀(Ω; ℝ^d)`. -/
theorem ellipticPreprocWeakSol_existsUnique {d : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (vtilde : PiLp 2 (fun _ : Fin d ↦
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))) :
    ∃! v : TauCeti.PDE.SobolevH10Vec Ω, IsEllipticPreprocWeakSol Ω α β vtilde v := by
  let v := ellipticPreprocSolL Ω α β hα hβ hΩ vtilde
  have hv := ellipticPreprocSolL_isWeakSol Ω α β hα hβ hΩ vtilde
  refine ⟨v, hv, fun v' hv' ↦ ?_⟩
  obtain ⟨c, hc, hcoerc⟩ := ellipticPreprocBilin_isCoercive_of_isBounded Ω hα hβ hΩ
  have hzero : ellipticPreprocBilin Ω α β (v' - v) (v' - v) = 0 := by
    rw [show ellipticPreprocBilin Ω α β (v' - v) (v' - v) =
        ellipticPreprocBilin Ω α β v' (v' - v) - ellipticPreprocBilin Ω α β v (v' - v) by
      simp_rw [ellipticPreprocBilin_apply, map_sub, inner_sub_left]; ring]
    exact sub_eq_zero.mpr ((hv' (v' - v)).trans (hv (v' - v)).symm)
  have hle := hcoerc (v' - v); rw [hzero] at hle
  by_contra hne; exact (mul_pos (mul_pos hc (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
    (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).not_ge hle

/-- **Uniqueness of weak solutions to elliptic velocity pre-processing
(`\eqref{math:velocity-pre--processing}`, Section 3.3)** for `α ≥ 0` and `β > 0` on bounded open
`Ω ⊆ ℝ^d`. -/
theorem ellipticPreprocWeakSol_unique {d : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (vtilde : PiLp 2 (fun _ : Fin d ↦
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    {v₁ v₂ : TauCeti.PDE.SobolevH10Vec Ω} (hsol₁ : IsEllipticPreprocWeakSol Ω α β vtilde v₁)
    (hsol₂ : IsEllipticPreprocWeakSol Ω α β vtilde v₂) : v₁ = v₂ := by
  obtain ⟨_, _, hv_uniq⟩ := ellipticPreprocWeakSol_existsUnique Ω hα hβ hΩ vtilde
  exact (hv_uniq v₁ hsol₁).trans (hv_uniq v₂ hsol₂).symm

/-- **Non-degenerate intended-domain witness**: on the bounded open unit ball `B(0, 1) ⊆ ℝ^1`,
there exists a nonzero forcing `vtilde ≠ 0` whose unique weak solutions to
`α v - β Δv = ṽ` in `H¹₀(Ω; ℝ^1)` are nonzero both for `(α, β) = (0, 1)` and for
`(α, β) = (1/2, 1/2)`. -/
theorem ellipticPreprocWeakSol_witness_nonzero :
    ∃ (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)))
      (vtilde : PiLp 2 (fun _ : Fin 1 ↦
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))))),
      Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))) ∧ vtilde ≠ 0 ∧
        (∃ v : TauCeti.PDE.SobolevH10Vec Ω, v ≠ 0 ∧ IsEllipticPreprocWeakSol Ω 0 1 vtilde v ∧
          ∀ v' : TauCeti.PDE.SobolevH10Vec Ω, IsEllipticPreprocWeakSol Ω 0 1 vtilde v' → v' = v) ∧
        (∃ v : TauCeti.PDE.SobolevH10Vec Ω,
          v ≠ 0 ∧ IsEllipticPreprocWeakSol Ω (1 / 2) (1 / 2) vtilde v ∧
          ∀ v' : TauCeti.PDE.SobolevH10Vec Ω,
            IsEllipticPreprocWeakSol Ω (1 / 2) (1 / 2) vtilde v' → v' = v) := by
  let Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  have hΩ_bd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))) := Metric.isBounded_ball
  obtain ⟨w₀, hw₀⟩ := TauCeti.W1p0.exists_value_ne_zero (mu := volume) (Omega := Ω) (p := 2)
    ⟨0, Metric.mem_ball_self zero_lt_one⟩
  let u : TauCeti.PDE.SobolevH10Vec Ω := WithLp.toLp 2 (fun _ : Fin 1 ↦ w₀)
  let vtilde := TauCeti.PDE.sobolevH1VecValueL (TauCeti.PDE.sobolevH10VecInclL u)
  have hu : vtilde ≠ 0 := fun h0 ↦ hw₀ <| by
    have hcomp := congrArg (fun f ↦ f 0) h0
    rwa [TauCeti.PDE.sobolevH1VecValueL_apply, TauCeti.PDE.sobolevH10VecInclL_apply,
      PiLp.zero_apply] at hcomp
  have hinner_ne : ⟪vtilde, vtilde⟫_ℝ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hw : ∀ {α β : ℝ}, 0 ≤ α → 0 < β → ∃ v : TauCeti.PDE.SobolevH10Vec Ω,
      v ≠ 0 ∧ IsEllipticPreprocWeakSol Ω α β vtilde v ∧
        ∀ v' : TauCeti.PDE.SobolevH10Vec Ω, IsEllipticPreprocWeakSol Ω α β vtilde v' → v' = v :=
    fun {α β} hα hβ ↦ by
      obtain ⟨v, hv_sol, hv_uniq⟩ := ellipticPreprocWeakSol_existsUnique Ω hα hβ hΩ_bd vtilde
      refine ⟨v, fun h0 ↦ hinner_ne ((show ellipticPreprocBilin Ω α β v u = 0 by
        rw [h0]; simp_rw [ellipticPreprocBilin_apply, map_zero, inner_zero_left]; ring).symm.trans
        (hv_sol u)).symm, hv_sol, hv_uniq⟩
  exact ⟨Ω, vtilde, hΩ_bd, hu, hw le_rfl zero_lt_one, hw (by norm_num) (by norm_num)⟩

private theorem real_quad_min_eq (a d : ℝ) {b c e : ℝ} (hc : 0 ≤ c)
    (hmin : ∀ t : ℝ,
      (1 / 2 : ℝ) * a - d ≤ (1 / 2 : ℝ) * (a + 2 * t * b + t ^ 2 * c) - (d + t * e)) :
    b = e := by
  let x : ℝ := b - e; let q : ℝ := (1 / 2 : ℝ) * c
  have hq : 0 ≤ q := by positivity
  have hden : 0 < q + 1 := by linarith
  have hle : 0 ≤ (-x / (q + 1)) * x + (-x / (q + 1)) ^ 2 * q := by
    have ht := hmin (-x / (q + 1)); dsimp only [x, q]; linarith
  rw [show (-x / (q + 1)) * x + (-x / (q + 1)) ^ 2 * q = -(x ^ 2 / (q + 1) ^ 2) by
    field_simp [hden.ne']; ring] at hle
  have hdiv := div_mul_cancel₀ (x ^ 2) (sq_pos_of_pos hden).ne'
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [hdiv, sq_nonneg x]))

private theorem real_inner_add_smul {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (t : ℝ) (a b : H) :
    ⟪a + t • b, a + t • b⟫_ℝ = ⟪a, a⟫_ℝ + 2 * t * ⟪a, b⟫_ℝ + t ^ 2 * ⟪b, b⟫_ℝ := by
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    conj_trivial, real_inner_comm b a]; ring

private theorem ellipticPreprocBilin_add_smul {d : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) (α β t : ℝ)
    (v w : TauCeti.PDE.SobolevH10Vec Ω) :
    ellipticPreprocBilin Ω α β (v + t • w) (v + t • w) =
      ellipticPreprocBilin Ω α β v v + 2 * t * ellipticPreprocBilin Ω α β v w +
        t ^ 2 * ellipticPreprocBilin Ω α β w w := by
  simp_rw [ellipticPreprocBilin_apply]
  have hVi := (congrArg (fun z ↦ ⟪z, z⟫_ℝ) (by simp only [map_add, map_smul] :
    TauCeti.PDE.sobolevH1VecValueL (TauCeti.PDE.sobolevH10VecInclL (v + t • w)) =
      TauCeti.PDE.sobolevH1VecValueL (TauCeti.PDE.sobolevH10VecInclL v) +
        t • TauCeti.PDE.sobolevH1VecValueL (TauCeti.PDE.sobolevH10VecInclL w))).trans
    (real_inner_add_smul t _ _)
  have hGi := (congrArg (fun z ↦ ⟪z, z⟫_ℝ) (by simp only [map_add, map_smul] :
    TauCeti.PDE.sobolevGradL (TauCeti.PDE.sobolevH10VecInclL (v + t • w)) =
      TauCeti.PDE.sobolevGradL (TauCeti.PDE.sobolevH10VecInclL v) +
        t • TauCeti.PDE.sobolevGradL (TauCeti.PDE.sobolevH10VecInclL w))).trans
    (real_inner_add_smul t _ _)
  exact (congrArg₂ (· + ·) (congrArg (α * ·) hVi) (congrArg (β * ·) hGi)).trans (by ring)

private theorem real_quad_sub_le {a_ww a_vv a_wv l_w l_v : ℝ}
    (h0 : 0 ≤ a_ww + 2 * (-1 : ℝ) * a_wv + (-1 : ℝ) ^ 2 * a_vv)
    (hvw : a_wv = l_w) (hvv : a_vv = l_v) :
    (1 / 2 : ℝ) * a_vv - l_v ≤ (1 / 2 : ℝ) * a_ww - l_w := by
  norm_num at h0; linarith

/-- **Variational Dirichlet energy minimization equivalence**
(`\eqref{math:velocity-pre--processing}`, Section 3.3): for `α ≥ 0` and `β ≥ 0`,
`v ∈ H¹₀(Ω; ℝ^d)` is a weak solution to `α v - β Δv = ṽ` iff `v` minimizes the quadratic
energy `w ↦ (1 / 2) * a_{α,β}(w, w) - ⟪ṽ, w⟫_{L²(Ω)^d}` over `H¹₀(Ω; ℝ^d)`. -/
theorem isEllipticPreprocWeakSol_iff_isMinOn {d : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (vtilde : PiLp 2 (fun _ : Fin d ↦
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (v : TauCeti.PDE.SobolevH10Vec Ω) :
    IsEllipticPreprocWeakSol Ω α β vtilde v ↔
      IsMinOn (fun w : TauCeti.PDE.SobolevH10Vec Ω ↦
        (1 / 2 : ℝ) * ellipticPreprocBilin Ω α β w w -
          ⟪vtilde, TauCeti.PDE.sobolevH1VecValueL (TauCeti.PDE.sobolevH10VecInclL w)⟫_ℝ)
        Set.univ v := by
  constructor
  · intro hv w _
    have h0 := (ellipticPreprocBilin_self_nonneg Ω hα hβ (w + (-1 : ℝ) • v)).trans_eq
      (ellipticPreprocBilin_add_smul Ω α β (-1) w v)
    exact real_quad_sub_le h0 ((ellipticPreprocBilin_symm Ω α β w v).trans (hv w)) (hv v)
  · intro hmin w
    refine real_quad_min_eq (ellipticPreprocBilin Ω α β v v)
      ⟪vtilde, TauCeti.PDE.sobolevH1VecValueL (TauCeti.PDE.sobolevH10VecInclL v)⟫_ℝ
      (ellipticPreprocBilin_self_nonneg Ω hα hβ w) fun t ↦ ?_
    refine (hmin (mem_univ (v + t • w))).trans_eq ?_
    exact congrArg₂ (· - ·)
      (congrArg ((1 / 2 : ℝ) * ·) (ellipticPreprocBilin_add_smul Ω α β t v w))
      (by simp only [map_add, map_smul, inner_add_right, inner_smul_right])

/-- **Homogeneous Dirichlet boundary trace vanishing on `H¹₀(Ω; ℝ^d)`** (Section 3.3). -/
theorem sobolevH10Vec_frontierTrace_eq_zero {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {Ω' : TopologicalSpace.Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ' : (Ω' : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω' : Set (WithLp 2 (ℝ × E))))
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E))
    (hΩ : (Ω' : Set (WithLp 2 (ℝ × E))) = g.symm ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (v : TauCeti.PDE.SobolevH10Vec Ω) (i : Fin d) :
    TauCeti.W1p.frontierTrace (by simp) hΩ' hb
      (TauCeti.W1p.compAffineIsometryEquivL g.symm hΩ (v i : TauCeti.W1p volume Ω 2)) = 0 :=
  (TauCeti.W1p.mem_w1p0Submodule_iff_frontierTrace_compAffineIsometryEquivL_eq_zero (by simp)
    hΩ' hb g hΩ (v i : TauCeti.W1p volume Ω 2)).mp (v i).property

/-- **Automatic Lipschitz regularity and zero boundary trace on bounded open convex domains**:
any bounded open convex domain `Ω ⊆ ℝ^d` (such as the cropped 3D MRI box) mapped into
`WithLp 2 (ℝ × E)` by an affine isometry `g` automatically satisfies `IsLipschitzDomainWith L`
via `Convex.exists_isLipschitzDomainWith_image_of_isBounded` and has zero
`TauCeti.W1p.frontierTrace` for every `v : TauCeti.PDE.SobolevH10Vec Ω`. -/
theorem sobolevH10Vec_frontierTrace_eq_zero_of_convex {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) :
    let Ω' : TopologicalSpace.Opens (WithLp 2 (ℝ × E)) :=
      ⟨g '' (Ω : Set (EuclideanSpace ℝ (Fin d))), g.toHomeomorph.isOpenMap _ Ω.isOpen⟩
    ∃ (L : ℝ≥0) (hΩ' : (Ω' : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
      (hb' : Bornology.IsBounded (Ω' : Set (WithLp 2 (ℝ × E))))
      (hΩ : (Ω' : Set (WithLp 2 (ℝ × E))) = g.symm ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      ∀ (v : TauCeti.PDE.SobolevH10Vec Ω) (i : Fin d),
        TauCeti.W1p.frontierTrace (by simp) hΩ' hb'
          (TauCeti.W1p.compAffineIsometryEquivL g.symm hΩ (v i : TauCeti.W1p volume Ω 2)) = 0 := by
  intro Ω'
  obtain ⟨L, hΩ'⟩ := hconv.exists_isLipschitzDomainWith_image_of_isBounded Ω.isOpen hb g
  have hb' : Bornology.IsBounded (Ω' : Set (WithLp 2 (ℝ × E))) :=
    g.lipschitzWith.isBounded_image hb
  have hΩ : (Ω' : Set (WithLp 2 (ℝ × E))) = g.symm ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    Set.ext fun y ↦ ⟨fun ⟨x, hx, hxy⟩ ↦ by rwa [Set.mem_preimage, ← hxy, g.symm_apply_apply],
      fun hy ↦ ⟨g.symm y, hy, g.apply_symm_apply y⟩⟩
  exact ⟨L, hΩ', hb', hΩ,
    fun v i ↦ sobolevH10Vec_frontierTrace_eq_zero (Ω' := Ω') hΩ' hb' g hΩ v i⟩

private theorem bump_witness_1d_hdφ_ae
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1))} (φΩ dφ : 𝓓(Ω, ℝ))
    (hdφ : ∀ x, lineDeriv ℝ (φΩ : _ → ℝ) x (EuclideanSpace.single (0 : Fin 1) 1) = dφ x)
    (u : TauCeti.PDE.SobolevH10Vec Ω)
    (hu₀ : (u 0 : TauCeti.W1p volume Ω 2) = TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φΩ) :
    TauCeti.PDE.w1pPartialDerivL 0 (u 0 : TauCeti.W1p volume Ω 2) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))] (dφ : _ → ℝ) := by
  have hgrad_ae : TauCeti.W1p.gradient (u 0 : TauCeti.W1p volume Ω 2) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))] ∇ (φΩ : _ → ℝ) := by
    rw [hu₀, TauCeti.W1p.gradient_ofTestFunctionₗ]
    exact TauCeti.gradientTestFunctionLp_apply_ae 2 φΩ
  filter_upwards [TauCeti.PDE.w1pPartialDerivL_apply_ae 0 (u 0 : TauCeti.W1p volume Ω 2),
    hgrad_ae] with x hx1 hx2
  rw [hx1, hx2, ← InnerProductSpace.toDual_apply_apply, toDual_gradient,
    ← (φΩ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, hdφ x]

private theorem bump_witness_1d_hgrad_inner
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1))} (φΩ dφ : 𝓓(Ω, ℝ))
    (hdφ : ∀ x, lineDeriv ℝ (φΩ : _ → ℝ) x (EuclideanSpace.single (0 : Fin 1) 1) = dφ x)
    (u w : TauCeti.PDE.SobolevH10Vec Ω)
    (hu₀ : (u 0 : TauCeti.W1p volume Ω 2) = TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φΩ) :
    ⟪TauCeti.PDE.sobolevGradL (TauCeti.PDE.sobolevH10VecInclL u),
      TauCeti.PDE.sobolevGradL (TauCeti.PDE.sobolevH10VecInclL w)⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 1))), (dφ : _ → ℝ) x •
        (innerSL ℝ (TauCeti.W1p.gradient (w 0 : TauCeti.W1p volume Ω 2) x)
          (EuclideanSpace.single (0 : Fin 1) 1)) ∂volume := by
  rw [PiLp.inner_apply, Fin.sum_univ_one, PiLp.inner_apply, Fin.sum_univ_one, L2.inner_def]
  simp_rw [TauCeti.PDE.sobolevGradL_apply, TauCeti.PDE.sobolevH10VecInclL_apply]
  refine integral_congr_ae ?_
  filter_upwards [bump_witness_1d_hdφ_ae φΩ dφ hdφ u hu₀,
    TauCeti.PDE.w1pPartialDerivL_apply_ae 0 (w 0 : TauCeti.W1p volume Ω 2)] with x hxu hxw
  rw [RCLike.inner_apply, conj_trivial]
  exact (congrArg₂ (· * ·) hxw hxu).trans
    (by simp only [innerSL_apply_apply, smul_eq_mul, mul_comm])

private theorem bump_witness_1d_h2
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1))} (φΩ dφ ddφ : 𝓓(Ω, ℝ))
    (hdφ : ∀ x, lineDeriv ℝ (φΩ : _ → ℝ) x (EuclideanSpace.single (0 : Fin 1) 1) = dφ x)
    (hddφ : ∀ x, lineDeriv ℝ (dφ : _ → ℝ) x (EuclideanSpace.single (0 : Fin 1) 1) = ddφ x)
    (u w : TauCeti.PDE.SobolevH10Vec Ω)
    (hu₀ : (u 0 : TauCeti.W1p volume Ω 2) = TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φΩ) :
    ⟪TauCeti.PDE.sobolevGradL (TauCeti.PDE.sobolevH10VecInclL u),
      TauCeti.PDE.sobolevGradL (TauCeti.PDE.sobolevH10VecInclL w)⟫_ℝ =
      -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 1))), (ddφ : _ → ℝ) x *
        TauCeti.W1p.value (w 0 : TauCeti.W1p volume Ω 2) x ∂volume := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have hibp := ((TauCeti.W1p.hasWeakFDerivOn (w 0 : TauCeti.W1p volume Ω 2)).hasWeakLineDerivOn
    e₀).integral_lineDeriv_smul_eq_neg_integral_smul dφ
  have hgrad_inner := bump_witness_1d_hgrad_inner φΩ dφ hdφ u w hu₀
  have hset1 := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume)
    (s := (Ω : Set (EuclideanSpace ℝ (Fin 1)))) (f := fun x ↦ (dφ : _ → ℝ) x •
      (innerSL ℝ (TauCeti.W1p.gradient (w 0 : TauCeti.W1p volume Ω 2) x) e₀))
    fun x hx ↦ by rw [dφ.zero_on_compl hx, Pi.zero_apply, zero_smul]
  have hset2 := (setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume)
    (s := (Ω : Set (EuclideanSpace ℝ (Fin 1)))) (f := fun x ↦ (ddφ : _ → ℝ) x *
      TauCeti.W1p.value (w 0 : TauCeti.W1p volume Ω 2) x)
    fun x hx ↦ by rw [ddφ.zero_on_compl hx, Pi.zero_apply, zero_mul]).symm
  rw [hgrad_inner, hset1, ← neg_eq_iff_eq_neg.mpr hibp]
  simp_rw [show ∀ x, lineDeriv ℝ (dφ : _ → ℝ) x e₀ = (ddφ : _ → ℝ) x from hddφ, smul_eq_mul]
  exact congrArg Neg.neg hset2

private theorem bump_witness_1d_hrhs
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1))} (α β : ℝ) (φΩ ddφ vtilde0 : 𝓓(Ω, ℝ))
    (hvtilde0 : ∀ x, (vtilde0 : _ → ℝ) x = α * φΩ x - β * ddφ x)
    (w : TauCeti.PDE.SobolevH10Vec Ω) :
    ⟪WithLp.toLp 2 (fun _ : Fin 1 ↦ TauCeti.testFunctionLp (mu := volume) 2 vtilde0),
      TauCeti.PDE.sobolevH1VecValueL (TauCeti.PDE.sobolevH10VecInclL w)⟫_ℝ =
      α * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 1))), (φΩ : _ → ℝ) x *
        TauCeti.W1p.value (w 0 : TauCeti.W1p volume Ω 2) x ∂volume +
      β * -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 1))), (ddφ : _ → ℝ) x *
        TauCeti.W1p.value (w 0 : TauCeti.W1p volume Ω 2) x ∂volume := by
  let valw := TauCeti.W1p.value (w 0 : TauCeti.W1p volume Ω 2)
  rw [PiLp.inner_apply, Fin.sum_univ_one, L2.inner_def]
  simp_rw [TauCeti.PDE.sobolevH1VecValueL_apply, TauCeti.PDE.sobolevH10VecInclL_apply]
  have heq_int : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 1))),
        ⟪TauCeti.testFunctionLp (mu := volume) 2 vtilde0 x, (valw x : ℝ)⟫_ℝ ∂volume =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 1))),
        (α * ((φΩ : _ → ℝ) x * valw x) + (-β) * ((ddφ : _ → ℝ) x * valw x)) ∂volume := by
    refine integral_congr_ae ?_; filter_upwards
      [TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 vtilde0] with x hx
    rw [RCLike.inner_apply, conj_trivial, hx, hvtilde0 x]; ring
  have hi1 : Integrable (fun x ↦ α * ((φΩ : _ → ℝ) x * valw x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) := by
    simpa [mul_assoc] using
      ((TauCeti.memLp_testFunction 2 φΩ).integrable_mul (Lp.memLp valw)).const_mul α
  have hi2 : Integrable (fun x ↦ (-β) * ((ddφ : _ → ℝ) x * valw x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) := by
    simpa [mul_assoc] using
      ((TauCeti.memLp_testFunction 2 ddφ).integrable_mul (Lp.memLp valw)).const_mul (-β)
  change ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 1))), _ ∂volume = _
  rw [heq_int, integral_add hi1 hi2, integral_const_mul, integral_const_mul]; ring

private theorem bump_witness_1d_hsol
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1))} (α β : ℝ)
    (φΩ dφ ddφ vtilde0 : 𝓓(Ω, ℝ))
    (hdφ : ∀ x, lineDeriv ℝ (φΩ : _ → ℝ) x (EuclideanSpace.single (0 : Fin 1) 1) = dφ x)
    (hddφ : ∀ x, lineDeriv ℝ (dφ : _ → ℝ) x (EuclideanSpace.single (0 : Fin 1) 1) = ddφ x)
    (hvtilde0 : ∀ x, (vtilde0 : _ → ℝ) x = α * φΩ x - β * ddφ x)
    (u : TauCeti.PDE.SobolevH10Vec Ω)
    (hu₀ : (u 0 : TauCeti.W1p volume Ω 2) = TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φΩ) :
    IsEllipticPreprocWeakSol Ω α β
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ TauCeti.testFunctionLp (mu := volume) 2 vtilde0)) u :=
  fun w ↦ by
    have h1 : ⟪TauCeti.PDE.sobolevH1VecValueL (TauCeti.PDE.sobolevH10VecInclL u),
          TauCeti.PDE.sobolevH1VecValueL (TauCeti.PDE.sobolevH10VecInclL w)⟫_ℝ =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 1))), (φΩ : _ → ℝ) x *
          TauCeti.W1p.value (w 0 : TauCeti.W1p volume Ω 2) x ∂volume := by
      rw [PiLp.inner_apply, Fin.sum_univ_one, L2.inner_def]
      simp_rw [TauCeti.PDE.sobolevH1VecValueL_apply, TauCeti.PDE.sobolevH10VecInclL_apply]
      refine integral_congr_ae ?_; filter_upwards
        [TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) φΩ] with x hx
      rw [RCLike.inner_apply, conj_trivial, hu₀, hx, mul_comm]
    have h2 := bump_witness_1d_h2 φΩ dφ ddφ hdφ hddφ u w hu₀
    have hrhs := bump_witness_1d_hrhs α β φΩ ddφ vtilde0 hvtilde0 w
    rw [ellipticPreprocBilin_apply]
    exact (congrArg₂ (· + ·) (congrArg (α * ·) h1) (congrArg (β * ·) h2)).trans hrhs.symm

private theorem bump_witness_1d_sol {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1))}
    (hΩ_bd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1)))) (φΩ : 𝓓(Ω, ℝ))
    (u : TauCeti.PDE.SobolevH10Vec Ω)
    (hu₀ : (u 0 : TauCeti.W1p volume Ω 2) = TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φΩ)
    (hu_ne : u ≠ 0) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) :
    ∃ vtilde : PiLp 2 (fun _ : Fin 1 ↦
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1))))),
      vtilde ≠ 0 ∧ IsEllipticPreprocWeakSol Ω α β vtilde u := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let dφ : 𝓓(Ω, ℝ) := TestFunction.lineDerivCLM ℝ e₀ φΩ
  let ddφ : 𝓓(Ω, ℝ) := TestFunction.lineDerivCLM ℝ e₀ dφ
  let vtilde0 : 𝓓(Ω, ℝ) := α • φΩ - β • ddφ
  let vtilde : PiLp 2 (fun _ : Fin 1 ↦
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1))))) :=
    WithLp.toLp 2 (fun _ : Fin 1 ↦ TauCeti.testFunctionLp (mu := volume) 2 vtilde0)
  have hld (f : 𝓓(Ω, ℝ)) (x) : lineDeriv ℝ (f : _ → ℝ) x e₀ = TestFunction.lineDerivCLM ℝ e₀ f x :=
    (TestFunction.lineDerivCLM_apply_of_le (k := (⊤ : ℕ∞)) (n := (⊤ : ℕ∞)) (by simp)).symm
  have hsol := bump_witness_1d_hsol α β φΩ dφ ddφ vtilde0 (hld φΩ) (hld dφ) (fun _ ↦ by
    simp only [vtilde0, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]) u hu₀
  refine ⟨vtilde, fun h0 ↦ ?_, hsol⟩
  obtain ⟨c, hc, hcoerc⟩ := ellipticPreprocBilin_isCoercive_of_isBounded Ω hα hβ hΩ_bd
  have hle := hcoerc u
  have h0' : WithLp.toLp 2 (fun _ : Fin 1 ↦ TauCeti.testFunctionLp (mu := volume) 2 vtilde0) =
      0 := h0
  rw [show ellipticPreprocBilin Ω α β u u = 0 by rw [hsol u, h0', inner_zero_left]] at hle
  exact (mul_pos (mul_pos hc (norm_pos_iff.mpr hu_ne)) (norm_pos_iff.mpr hu_ne)).not_ge hle

private theorem bump_witness_1d_lip (φ : ℝ → ℝ) (hφ_cs : HasCompactSupport φ)
    (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ∃ L : ℝ≥0, LipschitzWith L
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ φ (x 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
  obtain ⟨C, hC⟩ := hφ_cs.isCompact.exists_bound_of_continuousOn
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp
      (hφ_cd.continuous_fderiv (by simp))).continuousOn
  let L : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  have hφ_lip : LipschitzWith L φ :=
    lipschitzWith_of_nnNorm_deriv_le (hφ_cd.differentiable (by simp)) fun t ↦ by
      by_cases ht : t ∈ tsupport φ
      · exact show ‖deriv φ t‖ ≤ max C 0 from (hC t ht).trans (le_max_left _ _)
      · rw [notMem_tsupport_iff_eventuallyEq] at ht; simp [ht.deriv_eq]
  let coord0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hcoord0_lip : LipschitzWith 1 coord0 := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    exact (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (x - y) 0)
  refine ⟨L, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  change dist (φ (x 0) • e₀) (φ (y 0) • e₀) ≤ ↑L * ‖x - y‖
  rw [dist_eq_norm, show φ (x 0) • e₀ - φ (y 0) • e₀ = (φ (coord0 x) - φ (coord0 y)) • e₀ by
    simp [coord0, sub_smul], norm_smul, Real.norm_eq_abs, show ‖e₀‖ = 1 from by
      rw [EuclideanSpace.norm_eq]; simp [e₀], mul_one, ← Real.dist_eq]
  simpa only [mul_one, Function.comp_apply, dist_eq_norm] using
    (hφ_lip.comp hcoord0_lip).dist_le_mul x y

private theorem bump_witness_1d_core
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)))
    (hΩ_eq : (Ω : Set (EuclideanSpace ℝ (Fin 1))) = {x | x 0 ∈ Ioo (0 : ℝ) 1})
    (hΩ_bd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))))
    (φ : ℝ → ℝ) (hφ_ts : tsupport φ ⊆ Ioo (0 : ℝ) 1)
    (hφ_val : φ (1 / 2) = 1) (L : ℝ≥0)
    (hv_lip : LipschitzWith L
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ φ (x 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))
    (φΩ : 𝓓(Ω, ℝ)) (hφΩ : ∀ x, φΩ x = φ (x 0)) :
    ∃ (v : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (u : TauCeti.PDE.SobolevH10Vec Ω),
      LipschitzWith L v ∧ (∀ x, v x = φ (x 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ∧
      (∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin 1))), v x = 0) ∧
      v ≠ 0 ∧ u ≠ 0 ∧
      (∀ i : Fin 1, (fun x ↦ v x i) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))]
        (TauCeti.PDE.sobolevH1VecValueL (TauCeti.PDE.sobolevH10VecInclL u) i :
          EuclideanSpace ℝ (Fin 1) → ℝ)) ∧
      ∀ {α β : ℝ}, 0 ≤ α → 0 < β →
        ∃ vtilde : PiLp 2 (fun _ : Fin 1 ↦
          Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1))))),
          vtilde ≠ 0 ∧ IsEllipticPreprocWeakSol Ω α β vtilde u := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let v : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ φ (x 0) • e₀
  let x₀ : EuclideanSpace ℝ (Fin 1) := (1 / 2 : ℝ) • e₀
  have hv_bdry : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin 1))), v x = 0 := fun x hx ↦ by
    have hnot : x 0 ∉ tsupport φ := fun h ↦ (Ω.isOpen.frontier_eq ▸ hx).2 (hΩ_eq.symm ▸ hφ_ts h)
    simp [v, image_eq_zero_of_notMem_tsupport hnot]
  have hv_ne : v ≠ 0 := fun h0 ↦ one_ne_zero <| by
    have hval : φ (1 / 2) * 1 = 0 := by
      simpa [v, x₀, e₀] using congrArg (fun f ↦ f x₀ 0) h0
    rwa [hφ_val, mul_one] at hval
  let u₀ : TauCeti.W1p0 volume Ω 2 :=
    ⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φΩ, TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φΩ⟩
  let u : TauCeti.PDE.SobolevH10Vec Ω := WithLp.toLp 2 (fun _ : Fin 1 ↦ u₀)
  have hu₀ : (u 0 : TauCeti.W1p volume Ω 2) = TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φΩ := rfl
  have hu_ne : u ≠ 0 := fun h0 ↦ one_ne_zero <| by
    have hφ0 : φΩ = 0 := TauCeti.W1p.ofTestFunctionₗ_injective
      (by simpa [hu₀] using congrArg (fun f ↦ (f 0 : TauCeti.W1p volume Ω 2)) h0)
    have hx : φ (1 / 2) = 0 := by
      have h1 : φΩ x₀ = 0 := DFunLike.congr_fun hφ0 x₀
      rw [hφΩ x₀] at h1
      simpa [x₀, e₀] using h1
    exact hφ_val.symm.trans hx
  have hae_vu : ∀ i : Fin 1,
      (fun x ↦ v x i) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))]
        (TauCeti.PDE.sobolevH1VecValueL (TauCeti.PDE.sobolevH10VecInclL u) i :
          EuclideanSpace ℝ (Fin 1) → ℝ) := by
    intro i; obtain rfl := Fin.eq_zero i
    have hv0 : (fun x ↦ v x 0) = (φΩ : _ → ℝ) := funext fun x ↦ by simp [v, e₀, hφΩ x]
    have hval_u : TauCeti.PDE.sobolevH1VecValueL (TauCeti.PDE.sobolevH10VecInclL u) 0 =
        TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φΩ) := by
      rw [TauCeti.PDE.sobolevH1VecValueL_apply, TauCeti.PDE.sobolevH10VecInclL_apply, hu₀]
    have h_ae : (TauCeti.PDE.sobolevH1VecValueL (TauCeti.PDE.sobolevH10VecInclL u) 0 :
          EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))]
        (φΩ : _ → ℝ) := by rw [hval_u]; exact TauCeti.W1p.value_ofTestFunctionₗ_ae φΩ
    exact (Filter.EventuallyEq.of_eq hv0).trans h_ae.symm
  exact ⟨v, u, hv_lip, fun _ ↦ rfl, hv_bdry, hv_ne, hu_ne, hae_vu,
    fun {α β} hα hβ ↦ bump_witness_1d_sol hΩ_bd φΩ u hu₀ hu_ne hα hβ⟩

private def bump1d_Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)) :=
  ⟨{x | x 0 ∈ Ioo (0 : ℝ) 1},
    isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous⟩

private theorem bump1d_Ω_eq :
    (bump1d_Ω : Set (EuclideanSpace ℝ (Fin 1))) = {x | x 0 ∈ Ioo (0 : ℝ) 1} := rfl

private theorem bump1d_Ω_sub : (bump1d_Ω : Set (EuclideanSpace ℝ (Fin 1))) ⊆ Metric.ball 0 1 := by
  intro x hx; rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
  simpa [Real.sqrt_sq_eq_abs] using abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩

private theorem bump1d_exists_testFunction
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)))
    (hΩ_eq : (Ω : Set (EuclideanSpace ℝ (Fin 1))) = {x | x 0 ∈ Ioo (0 : ℝ) 1})
    (hΩ_sub : (Ω : Set (EuclideanSpace ℝ (Fin 1))) ⊆ Metric.ball 0 1)
    (φ : ℝ → ℝ) (hφ_ts : tsupport φ ⊆ Ioo (0 : ℝ) 1)
    (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ) : ∃ φΩ : 𝓓(Ω, ℝ), ∀ x, φΩ x = φ (x 0) := by
  have hts_sub : tsupport (fun x : EuclideanSpace ℝ (Fin 1) ↦ φ (x 0)) ⊆ Ω := by
    intro x hx
    rw [hΩ_eq]
    exact hφ_ts <| by
      by_contra hnot
      exact (notMem_tsupport_iff_eventuallyEq.mpr
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.continuousAt.eventually
          (notMem_tsupport_iff_eventuallyEq.mp hnot))) hx
  have hφΩ_cs : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin 1) ↦ φ (x 0)) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).of_isClosed_subset
      (isClosed_tsupport _) ((hts_sub.trans hΩ_sub).trans Metric.ball_subset_closedBall)
  exact ⟨⟨fun x ↦ φ (x 0), hφ_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff,
    hφΩ_cs, hts_sub⟩, fun _ ↦ rfl⟩

private theorem bump_witness_1d_of_open
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)))
    (hΩ_eq : (Ω : Set (EuclideanSpace ℝ (Fin 1))) = {x | x 0 ∈ Ioo (0 : ℝ) 1})
    (hΩ_sub : (Ω : Set (EuclideanSpace ℝ (Fin 1))) ⊆ Metric.ball 0 1) :
    ∃ (φ : ℝ → ℝ)
      (v : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (L : ℝ≥0)
      (u : TauCeti.PDE.SobolevH10Vec Ω),
      (Ω : Set (EuclideanSpace ℝ (Fin 1))) =
        {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Ioo (0 : ℝ) 1} ∧
      Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))) ∧
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ LipschitzWith L v ∧
      (∀ x, v x = φ (x 0) • EuclideanSpace.single (0 : Fin 1) 1) ∧
      (∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin 1))), v x = 0) ∧
      v ≠ 0 ∧ u ≠ 0 ∧
      (∀ i : Fin 1, (fun x ↦ v x i) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))]
        (TauCeti.PDE.sobolevH1VecValueL (TauCeti.PDE.sobolevH10VecInclL u) i :
          EuclideanSpace ℝ (Fin 1) → ℝ)) ∧
      ∀ {α β : ℝ}, 0 ≤ α → 0 < β →
        ∃ vtilde : PiLp 2 (fun _ : Fin 1 ↦
          Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1))))),
          vtilde ≠ 0 ∧ IsEllipticPreprocWeakSol Ω α β vtilde u :=
  have hΩ_bd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))) :=
    Metric.isBounded_ball.subset hΩ_sub
  (exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
    (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))).elim
    fun φ ⟨hφ_ts, hφ_cs, hφ_cd, _, hφ_val⟩ ↦
  (bump_witness_1d_lip φ hφ_cs hφ_cd).elim fun L hv_lip ↦
  (bump1d_exists_testFunction Ω hΩ_eq hΩ_sub φ hφ_ts hφ_cd).elim fun φΩ hφΩ ↦
  (bump_witness_1d_core Ω hΩ_eq hΩ_bd φ hφ_ts hφ_val L hv_lip φΩ hφΩ).elim fun v hv ↦
  hv.elim fun u hcore ↦
  ⟨φ, v, L, u, hΩ_eq, hΩ_bd, hφ_cd, hcore⟩

/-- **Concrete `TestFunction` Lipschitz weak-solution witness in 1D** (Section 3.3):
on `Ω = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Ioo 0 1}`, a smooth bump function `φ` supported in
`(0, 1)` yields a globally Lipschitz boundary-vanishing field `v x = φ (x 0) • e₀ ≠ 0` and an
element `u : TauCeti.PDE.SobolevH10Vec Ω` (`u ≠ 0`) agreeing with `v` a.e. on `Ω` such that for
every `α ≥ 0` and `β > 0` there exists `ṽ ≠ 0` solving `IsEllipticPreprocWeakSol Ω α β ṽ u`. -/
theorem ellipticPreprocWeakSol_bump_witness_1d :
    ∃ (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1))) (φ : ℝ → ℝ)
      (v : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (L : ℝ≥0)
      (u : TauCeti.PDE.SobolevH10Vec Ω),
      (Ω : Set (EuclideanSpace ℝ (Fin 1))) =
        {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Ioo (0 : ℝ) 1} ∧
      Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))) ∧
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ LipschitzWith L v ∧
      (∀ x, v x = φ (x 0) • EuclideanSpace.single (0 : Fin 1) 1) ∧
      (∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin 1))), v x = 0) ∧
      v ≠ 0 ∧ u ≠ 0 ∧
      (∀ i : Fin 1, (fun x ↦ v x i) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))]
        (TauCeti.PDE.sobolevH1VecValueL (TauCeti.PDE.sobolevH10VecInclL u) i :
          EuclideanSpace ℝ (Fin 1) → ℝ)) ∧
      ∀ {α β : ℝ}, 0 ≤ α → 0 < β →
        ∃ vtilde : PiLp 2 (fun _ : Fin 1 ↦
          Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1))))),
          vtilde ≠ 0 ∧ IsEllipticPreprocWeakSol Ω α β vtilde u :=
  ⟨bump1d_Ω, bump_witness_1d_of_open bump1d_Ω bump1d_Ω_eq bump1d_Ω_sub⟩

end EllipticVelocityPreprocessing

section CholeskyTransformation

/-- Linear transformation between Euclidean optimization controls `v̂ ∈ ℝ^n` and finite element
degrees of freedom `ṽ = 𝒞⁻¹ v̂` (`\eqref{math:L2l2transform}`, Section 3.3). -/
@[expose] def choleskyControlToDof {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (vhat : Fin n → ℝ) : Fin n → ℝ := C⁻¹ *ᵥ vhat

/-- **Cholesky `L^2`–`\ell^2` inner-product preservation (`\eqref{math:L2l2transform}`)**:
If `𝒞ᵀ 𝒞 = ℳ` with `𝒞` invertible and `ṽ_i = 𝒞⁻¹ v̂_i`, then `ṽ₁ᵀ ℳ ṽ₂ = v̂₁ · v̂₂`. -/
theorem choleskyInnerProduct_eq {n : ℕ} {M C : Matrix (Fin n) (Fin n) ℝ}
    (hM : Cᵀ * C = M) (hC : IsUnit C.det) (vhat₁ vhat₂ : Fin n → ℝ) :
    choleskyControlToDof C vhat₁ ⬝ᵥ (M *ᵥ choleskyControlToDof C vhat₂) = vhat₁ ⬝ᵥ vhat₂ := by
  simp only [choleskyControlToDof]
  have hinv : ∀ x, C *ᵥ (C⁻¹ *ᵥ x) = x := fun x ↦ by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv C hC, one_mulVec]
  rw [← hM, ← mulVec_mulVec, hinv vhat₂, dotProduct_mulVec, vecMul_transpose, hinv vhat₁]

/-- **Quadratic regularization equivalence (`\mathcal{R}(v(ṽ)) = v̂ · v̂`, Section 3.3)**. -/
theorem choleskyNormSq_eq {n : ℕ} {M C : Matrix (Fin n) (Fin n) ℝ}
    (hM : Cᵀ * C = M) (hC : IsUnit C.det) (vhat : Fin n → ℝ) :
    choleskyControlToDof C vhat ⬝ᵥ (M *ᵥ choleskyControlToDof C vhat) = vhat ⬝ᵥ vhat :=
  choleskyInnerProduct_eq hM hC vhat vhat

/-- Instantiation of `choleskyInnerProduct_eq` on `A : TauCeti.PosDefMatrix p`. -/
theorem posDefCholeskyInnerProduct_eq {p : ℕ} (A : TauCeti.PosDefMatrix p)
    (vhat₁ vhat₂ : Fin p → ℝ) :
    let C := (TauCeti.cholesky A).1ᵀ
    choleskyControlToDof C vhat₁ ⬝ᵥ ((A.1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ
      choleskyControlToDof C vhat₂) = vhat₁ ⬝ᵥ vhat₂ := by
  intro C; refine choleskyInnerProduct_eq
    (by simp only [C, transpose_transpose]; exact TauCeti.cholesky_mul_transpose A)
    (IsUnit.mk0 C.det (show 0 < C.det by
      simp only [C, det_transpose]; rw [Matrix.det_of_isLowerTriangular _ (TauCeti.cholesky A).2.1]
      exact Finset.prod_pos fun i _ ↦ (TauCeti.cholesky A).2.2 i).ne') vhat₁ vhat₂

/-- Instantiation of `choleskyInnerProduct_eq` on `ℳ = diag(m)` with `𝒞 = diag(√m)`. -/
theorem lumpedMassCholeskyInnerProduct_eq {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    (vhat₁ vhat₂ : Fin n → ℝ) :
    let C := Matrix.diagonal (fun i ↦ Real.sqrt (m i))
    choleskyControlToDof C vhat₁ ⬝ᵥ (Matrix.diagonal m *ᵥ choleskyControlToDof C vhat₂) =
      vhat₁ ⬝ᵥ vhat₂ := by
  intro C; refine choleskyInnerProduct_eq
    (by simp only [C, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
        congr 1 with i; exact Real.mul_self_sqrt (hm i).le)
    (IsUnit.mk0 C.det (show 0 < C.det by
      simp only [C, Matrix.det_diagonal]
      exact Finset.prod_pos fun i _ ↦ Real.sqrt_pos.mpr (hm i)).ne') vhat₁ vhat₂

/-- **Finite element `L^2`–`\ell^2` regularization equivalence
(`velocityL2Reg μΩ vtilde = vhat ⬝ᵥ vhat`, `\eqref{math:L2l2transform}`, Section 3.3)**. -/
theorem femMassMatrix_velocityL2Reg_eq {E F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [MeasurableSpace E] (μΩ : Measure E) {n : ℕ}
    (ψ : Fin n → E → F) {M C : Matrix (Fin n) (Fin n) ℝ}
    (hM_entry : ∀ i j, M i j = ∫ x, ⟪ψ i x, ψ j x⟫_ℝ ∂μΩ)
    (hint : ∀ i j, Integrable (fun x ↦ ⟪ψ i x, ψ j x⟫_ℝ) μΩ)
    (hM : Cᵀ * C = M) (hC : IsUnit C.det) (vhat : Fin n → ℝ) :
    velocityL2Reg μΩ (fun x ↦ ∑ i, choleskyControlToDof C vhat i • ψ i x) = vhat ⬝ᵥ vhat := by
  let c : Fin n → ℝ := choleskyControlToDof C vhat
  have hint_mul (i j) : Integrable (fun x ↦ c i * c j * ⟪ψ i x, ψ j x⟫_ℝ) μΩ :=
    (hint i j).const_mul (c i * c j)
  have h_expand (x : E) : ‖∑ i, c i • ψ i x‖ ^ 2 = ∑ i, ∑ j, c i * c j * ⟪ψ i x, ψ j x⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [real_inner_smul_left, real_inner_smul_right]; ring
  calc velocityL2Reg μΩ (fun x ↦ ∑ i, c i • ψ i x)
      = ∫ x, (∑ i, ∑ j, c i * c j * ⟪ψ i x, ψ j x⟫_ℝ) ∂μΩ := by
          rw [velocityL2Reg_def]; congr 1 with x; exact h_expand x
    _ = ∑ i, ∫ x, (∑ j, c i * c j * ⟪ψ i x, ψ j x⟫_ℝ) ∂μΩ := integral_finsetSum Finset.univ
          fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hint_mul i j
    _ = ∑ i, ∑ j, ∫ x, c i * c j * ⟪ψ i x, ψ j x⟫_ℝ ∂μΩ :=
          Finset.sum_congr rfl fun i _ ↦ integral_finsetSum Finset.univ fun j _ ↦ hint_mul i j
    _ = ∑ i, ∑ j, c i * c j * M i j := Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, hM_entry i j]
    _ = c ⬝ᵥ (M *ᵥ c) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = vhat ⬝ᵥ vhat := choleskyNormSq_eq hM hC vhat

/-- **Concrete 1D 2-voxel piecewise-constant Cholesky witness** (Section 3.3):
on `Ω = (0, 3)` partitioned into disjoint voxels `(0, 1)` and `(1, 3)` of lengths `1` and `2`,
instantiates `femMassMatrix_velocityL2Reg_eq` and `lumpedMassCholeskyInnerProduct_eq` with
`M = diag(1, 2)`, `C = diag(1, √2)`, and nonzero controls `vhat₁, vhat₂ ≠ 0`. -/
theorem lumpedMassCholesky_witness :
    ∃ (μΩ : Measure ℝ) (ψ : Fin 2 → ℝ → ℝ) (m : Fin 2 → ℝ) (_ : ∀ i, 0 < m i)
      (M C : Matrix (Fin 2) (Fin 2) ℝ) (vhat₁ vhat₂ : Fin 2 → ℝ),
      vhat₁ ≠ 0 ∧ vhat₂ ≠ 0 ∧ M = Matrix.diagonal m ∧
      C = Matrix.diagonal (fun i ↦ Real.sqrt (m i)) ∧
      (∀ i j, M i j = ∫ x, ⟪ψ i x, ψ j x⟫_ℝ ∂μΩ) ∧
      (∀ i j, Integrable (fun x ↦ ⟪ψ i x, ψ j x⟫_ℝ) μΩ) ∧
      Cᵀ * C = M ∧ IsUnit C.det ∧
      velocityL2Reg μΩ (fun x ↦ ∑ i, choleskyControlToDof C vhat₁ i • ψ i x) = vhat₁ ⬝ᵥ vhat₁ ∧
      choleskyControlToDof C vhat₁ ⬝ᵥ (Matrix.diagonal m *ᵥ choleskyControlToDof C vhat₂) =
        vhat₁ ⬝ᵥ vhat₂ := by
  let s₀ : Set ℝ := Ioo 0 1; let s₁ : Set ℝ := Ioo 1 3
  let Ω : Set ℝ := Ioo 0 3; let μΩ : Measure ℝ := volume.restrict Ω
  let ψ : Fin 2 → ℝ → ℝ := ![s₀.indicator (fun _ ↦ (1 : ℝ)), s₁.indicator (fun _ ↦ (1 : ℝ))]
  let m : Fin 2 → ℝ := ![1, 2]; have hm : ∀ i, 0 < m i := fun i ↦ by fin_cases i <;> norm_num [m]
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal m
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun i ↦ Real.sqrt (m i))
  let vhat₁ : Fin 2 → ℝ := ![2, 3]; let vhat₂ : Fin 2 → ℝ := ![1, -1]
  have h1_ne : vhat₁ ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num [vhat₁] at this
  have h2_ne : vhat₂ ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num [vhat₂] at this
  have hdisj : Disjoint s₀ s₁ := Set.disjoint_left.mpr fun _ hx0 hx1 ↦ by linarith [hx0.2, hx1.1]
  have h_off (x : ℝ) : ψ 0 x * ψ 1 x = 0 := by
    by_cases hx0 : x ∈ s₀ <;> [simp [ψ, hx0, Set.disjoint_left.mp hdisj hx0]; simp [ψ, hx0]]
  have hid0 : (fun x ↦ ⟪ψ 0 x, ψ 0 x⟫_ℝ) = s₀.indicator (fun _ ↦ (1 : ℝ)) := by
    ext x; rw [RCLike.inner_apply, conj_trivial]; by_cases hx : x ∈ s₀ <;> simp [ψ, hx]
  have hid1 : (fun x ↦ ⟪ψ 1 x, ψ 1 x⟫_ℝ) = s₁.indicator (fun _ ↦ (1 : ℝ)) := by
    ext x; rw [RCLike.inner_apply, conj_trivial]; by_cases hx : x ∈ s₁ <;> simp [ψ, hx]
  have hid01 : (fun x ↦ ⟪ψ 0 x, ψ 1 x⟫_ℝ) = fun _ ↦ 0 := funext fun x ↦ by
    rw [RCLike.inner_apply, conj_trivial, mul_comm, h_off x]
  have hid10 : (fun x ↦ ⟪ψ 1 x, ψ 0 x⟫_ℝ) = fun _ ↦ 0 := funext fun x ↦ by
    rw [RCLike.inner_apply, conj_trivial, h_off x]
  have h_meas {a b : ℝ} (hab : a ≤ b) (hs : Ioo a b ⊆ Ω) :
      Integrable ((Ioo a b).indicator (fun _ ↦ (1 : ℝ))) μΩ ∧
        ∫ x, (Ioo a b).indicator (fun _ ↦ (1 : ℝ)) x ∂μΩ = b - a := by
    have hfin : μΩ (Ioo a b) = ENNReal.ofReal (b - a) := by rw [Measure.restrict_apply
      measurableSet_Ioo, inter_eq_left.mpr hs, Real.volume_Ioo]
    refine ⟨(integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const
      (by rw [hfin]; exact ENNReal.ofReal_lt_top.ne)), ?_⟩
    rw [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def, hfin, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  have hm0 := h_meas (a := 0) (b := 1) (by norm_num) (Ioo_subset_Ioo le_rfl (by norm_num))
  have hm1 := h_meas (a := 1) (b := 3) (by norm_num) (Ioo_subset_Ioo (by norm_num) le_rfl)
  have hM_entry (i j) : M i j = ∫ x, ⟪ψ i x, ψ j x⟫_ℝ ∂μΩ := by
    fin_cases i <;> fin_cases j
    · change M 0 0 = ∫ x, ⟪ψ 0 x, ψ 0 x⟫_ℝ ∂μΩ; rw [hid0, hm0.2]; simp [M, m]
    · change M 0 1 = ∫ x, ⟪ψ 0 x, ψ 1 x⟫_ℝ ∂μΩ; rw [hid01, integral_zero]; simp [M]
    · change M 1 0 = ∫ x, ⟪ψ 1 x, ψ 0 x⟫_ℝ ∂μΩ; rw [hid10, integral_zero]; simp [M]
    · change M 1 1 = ∫ x, ⟪ψ 1 x, ψ 1 x⟫_ℝ ∂μΩ; rw [hid1, hm1.2]; simp [M, m]; norm_num
  have hint (i j) : Integrable (fun x ↦ ⟪ψ i x, ψ j x⟫_ℝ) μΩ := by
    fin_cases i <;> fin_cases j
    · change Integrable (fun x ↦ ⟪ψ 0 x, ψ 0 x⟫_ℝ) μΩ; rw [hid0]; exact hm0.1
    · change Integrable (fun x ↦ ⟪ψ 0 x, ψ 1 x⟫_ℝ) μΩ; rw [hid01]; exact integrable_zero _ _ _
    · change Integrable (fun x ↦ ⟪ψ 1 x, ψ 0 x⟫_ℝ) μΩ; rw [hid10]; exact integrable_zero _ _ _
    · change Integrable (fun x ↦ ⟪ψ 1 x, ψ 1 x⟫_ℝ) μΩ; rw [hid1]; exact hm1.1
  have hM : Cᵀ * C = M := by simp only [C, M, Matrix.diagonal_transpose,
    Matrix.diagonal_mul_diagonal]; congr 1 with i; exact Real.mul_self_sqrt (hm i).le
  have hC : IsUnit C.det := IsUnit.mk0 C.det (by simp only [C, Matrix.det_diagonal]; exact
    (Finset.prod_pos fun i _ ↦ Real.sqrt_pos.mpr (hm i)).ne')
  exact ⟨μΩ, ψ, m, hm, M, C, vhat₁, vhat₂, h1_ne, h2_ne, rfl, rfl, hM_entry, hint, hM, hC,
    femMassMatrix_velocityL2Reg_eq μΩ ψ hM_entry hint hM hC vhat₁,
    lumpedMassCholeskyInnerProduct_eq hm vhat₁ vhat₂⟩

end CholeskyTransformation

end Papers.arxiv_2305_03020

end
