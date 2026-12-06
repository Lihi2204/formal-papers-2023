module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shuaifeng Li, Yasuhiro Miyazawa, Koshiro Yamaguchi, Panayotis G. Kevrekidis, and Jinkyu Yang,
"Geometry-informed dynamic mode decomposition in origami dynamics", arXiv:2303.04323 (v1),
https://arxiv.org/abs/2303.04323v1. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2303_04323.GiDMD
public import Papers.arxiv_2303_04323.TrussMechanics

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Forced 5 Hz Single-Cell Truss Dynamics and Nonlinear giDMD Geometric-Control Feedback

This module complements `Papers.arxiv_2303_04323.GiDMD` by formalizing the dynamical-system models
underlying Sections II and IV (and Appendix A) of Li, Miyazawa, Yamaguchi, Kevrekidis, and Yang
(`arXiv:2303.04323v1`):

1. **Exact Kresling Force Decomposition in `geomParamVec`**: proves that the axial crease
   restoring force in `TrussCellParams.restoringForce` is an exact linear combination of the
   `geomParamVec` entries `(h, cos α, cos β)` for every deformed configuration `(δu, δφ)` with
   `0 < a, b`, leaving only the `k_Ψ` torsional contribution as remainder.
2. **Forced 5 Hz Single-Origami Truss Model & DMDc vs. giDMD Separation (Section II)**: defines
   continuous-time forced single-cell truss motion `IsForcedSingleTrussMotion`, discrete-time
   forced stepping `forcedSingleTrussTraj`, and a concrete `5 Hz` harmonically excited
   `paperTrussCell` trajectories `forced5HzPaperTrussControlTraj` and
   `forced5HzPaperTrussGiDmdTraj`, proving that every linear DMDc pair `(A, B)` (including
   `dmdCLsqOp`) incurs strictly positive relative $L^2$ error while giDMD recovers the axial
   velocity update up to the `k_Ψ` torsional term (`0` error when `k_Ψ = 0`).
3. **Closed-Loop Nonlinear Geometric-Control Feedback & Dual-Origami Interwell Blow-Up
   (Section IV)**: defines the state-dependent nonlinear Kresling chain feedback map
   `giDmdFeedbackStep` / `giDmdFeedbackTraj` (`x_{t+1} = x_t + K [x^c_t; g(x_t, x^c_t)]`),
   proves uniform bounds on the nonlinear geometric terms, establishes general blow-up and
   boundedness theorems under bounded forcing, and instantiates both interwell blow-up (`15 Hz`)
   and intrawell boundedness (`5 Hz`) on the dual Kresling origami structure
   (`dualCellDesign`, `h₀ = 50 mm`, `R = 36 mm`, `θ₀ = ±70°`).

All results are proved under standard Lean axioms.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2303_04323

/-! ### 1. Exact Algebraic Representation of Axial Truss Restoring Force via `geomParamVec` -/

section AxialForceGeometry

namespace TrussCellParams

/-- Axial crease contribution (`k_a` and `k_b` springs) to `restoringForce`. -/
noncomputable def axialForce (p : TrussCellParams) (δu δφ : ℝ) : ℝ :=
  p.ka * p.design.numVertices * (δu - p.design.initialHeight) *
      (1 - p.design.creaseLengthA 0 0 / p.design.creaseLengthA δu δφ) +
    p.kb * p.design.numVertices * (δu - p.design.initialHeight) *
      (1 - p.design.creaseLengthB 0 0 / p.design.creaseLengthB δu δφ)

/-- Torsional hinge contribution (`k_Ψ` spring) to `restoringForce`. -/
noncomputable def torsionalForce (p : TrussCellParams) (δu δφ : ℝ) : ℝ :=
  2 * p.kpsi * p.design.numVertices * p.design.radius *
      (p.design.foldingAngle 0 0 - p.design.foldingAngle δu δφ) *
      (Real.cos (Real.pi / p.design.numVertices) - Real.cos (δφ + p.design.initialTwist)) /
      (p.design.radius ^ 2 * (Real.cos (Real.pi / p.design.numVertices) -
        Real.cos (δφ + p.design.initialTwist)) ^ 2 + (p.design.initialHeight - δu) ^ 2)

/-- Exact splitting `restoringForce = axialForce + torsionalForce`. -/
theorem restoringForce_eq_axialForce_add_torsionalForce (p : TrussCellParams) (δu δφ : ℝ) :
    p.restoringForce δu δφ = p.axialForce δu δφ + p.torsionalForce δu δφ := by
  have _ := p.ka; rw [axialForce, torsionalForce]
  rfl

/-- Whenever `kpsi = 0`, `restoringForce` reduces identically to `axialForce`. -/
theorem restoringForce_eq_axialForce_of_kpsi_zero (p : TrussCellParams) (hk : p.kpsi = 0)
    (δu δφ : ℝ) :
    p.restoringForce δu δφ = p.axialForce δu δφ := by
  rw [restoringForce_eq_axialForce_add_torsionalForce p, torsionalForce, hk]
  simp

/-- **Exact Geometry-Informed Linearization of the Nonlinear Axial Force**: for every deformed
configuration `(δu, δφ)` with `0 < a` and `0 < b`, `axialForce` is an exact linear combination
of the `geomParamVec` entries `g₀ = h`, `g₇ = cos α`, and `g₉ = cos β`. -/
theorem axialForce_eq_linear_geomParamVec (p : TrussCellParams) (δu δφ : ℝ)
    (ha : 0 < p.design.creaseLengthA δu δφ) (hb : 0 < p.design.creaseLengthB δu δφ) :
    p.axialForce δu δφ =
      -(p.ka + p.kb) * p.design.numVertices * p.design.geomParamVec δu δφ 0 +
        (p.ka * p.design.numVertices * p.design.creaseLengthA 0 0) *
          p.design.geomParamVec δu δφ 7 +
        (p.kb * p.design.numVertices * p.design.creaseLengthB 0 0) *
          p.design.geomParamVec δu δφ 9 := by
  rw [axialForce, KreslingDesign.geomParamVec_zero, KreslingDesign.geomParamVec_seven,
    KreslingDesign.geomParamVec_nine, p.design.cos_creaseVerticalAngleA δu δφ ha,
    p.design.cos_creaseVerticalAngleB δu δφ hb, KreslingDesign.height_def]
  have ha0 : p.design.creaseLengthA δu δφ ≠ 0 := ha.ne'
  have hb0 : p.design.creaseLengthB δu δφ ≠ 0 := hb.ne'
  field_simp [ha0, hb0]
  ring

/-- Full `restoringForce` decomposed into a linear combination of `geomParamVec` plus
`torsionalForce`. -/
theorem restoringForce_eq_linear_geomParamVec_add_torsional (p : TrussCellParams) (δu δφ : ℝ)
    (ha : 0 < p.design.creaseLengthA δu δφ) (hb : 0 < p.design.creaseLengthB δu δφ) :
    p.restoringForce δu δφ =
      -(p.ka + p.kb) * p.design.numVertices * p.design.geomParamVec δu δφ 0 +
        (p.ka * p.design.numVertices * p.design.creaseLengthA 0 0) *
          p.design.geomParamVec δu δφ 7 +
        (p.kb * p.design.numVertices * p.design.creaseLengthB 0 0) *
          p.design.geomParamVec δu δφ 9 +
        p.torsionalForce δu δφ := by
  rw [restoringForce_eq_axialForce_add_torsionalForce,
    axialForce_eq_linear_geomParamVec p δu δφ ha hb]

end TrussCellParams

end AxialForceGeometry

/-! ### 2. Forced 5 Hz Single-Origami Truss Model & DMDc vs. giDMD Separation (Section II) -/

section ForcedSingleOrigami

/-- Continuous-time forced single-cell Kresling truss equations of motion (Appendix A,
Eqs. (12a)–(13b) [source labels 12–15] for a free separator `(u₁, φ₁)` driven at `(u₀, φ₀)`). -/
def IsForcedSingleTrussMotion (p : TrussCellParams)
    (u₀ φ₀ u₁ φ₁ u₁Dot φ₁Dot u₁DDot φ₁DDot : ℝ → ℝ) : Prop :=
  (∀ t, HasDerivAt u₁ (u₁Dot t) t) ∧ (∀ t, HasDerivAt φ₁ (φ₁Dot t) t) ∧
    (∀ t, HasDerivAt u₁Dot (u₁DDot t) t) ∧ (∀ t, HasDerivAt φ₁Dot (φ₁DDot t) t) ∧
    ∀ t : ℝ,
      p.mass * u₁DDot t - p.restoringForce (u₀ t - u₁ t) (φ₀ t - φ₁ t) = 0 ∧
        p.inertia * φ₁DDot t - p.restoringTorque (u₀ t - u₁ t) (φ₀ t - φ₁ t) = 0

/-- Harmonic excitation `(A_u sin(2π f t), A_φ sin(2π f t))` at driving frequency `f` Hz. -/
noncomputable def harmonicDrive (freq ampU ampPhi t : ℝ) : ℝ × ℝ :=
  (ampU * Real.sin (2 * Real.pi * freq * t), ampPhi * Real.sin (2 * Real.pi * freq * t))

/-- One discrete time step `Δt` of the forced single-cell Kresling truss dynamics for state
`x = (u₁, φ₁, u₁Dot, φ₁Dot)` under base excitation `(u₀, φ₀)`. -/
noncomputable def forcedSingleTrussStep (p : TrussCellParams) (dt u₀ φ₀ : ℝ)
    (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let δu := u₀ - x 0
  let δφ := φ₀ - x 1
  ![x 0 + dt * x 2,
    x 1 + dt * x 3,
    x 2 + (dt / p.mass) * p.restoringForce δu δφ,
    x 3 + (dt / p.inertia) * p.restoringTorque δu δφ]

/-- Discrete-time forced single-cell Kresling truss trajectory starting from `x₀`. -/
noncomputable def forcedSingleTrussTraj (p : TrussCellParams) (dt : ℝ) (u₀ φ₀ : ℕ → ℝ)
    (x₀ : Fin 4 → ℝ) : ℕ → Fin 4 → ℝ
  | 0 => x₀
  | t + 1 => forcedSingleTrussStep p dt (u₀ t) (φ₀ t) (forcedSingleTrussTraj p dt u₀ φ₀ x₀ t)

/-- `2`-DOF displacement DMDc trajectory `(d_t, d^c_t)` extracted from `forcedSingleTrussTraj`
with `d_t = (u₁(t), φ₁(t))` and `d^c_t = (u₀(t), φ₀(t))`. -/
noncomputable def forcedSingleTrussControlTraj (p : TrussCellParams) (dt : ℝ)
    (u₀ φ₀ : ℕ → ℝ) (x₀ : Fin 4 → ℝ) (T : ℕ) : ControlTrajectory 2 2 T where
  displacements t :=
    let x := forcedSingleTrussTraj p dt u₀ φ₀ x₀ t.val
    WithLp.toLp 2 ![x 0, x 1]
  controls t := WithLp.toLp 2 ![u₀ t.val, φ₀ t.val]

/-- `giDMD` trajectory `GiDmdTrajectory 4 14 T` built via `GiDmdTrajectory.ofKreslingChain` from
`forcedSingleTrussTraj` with `x_t = (u₁, φ₁, u₁Dot, φ₁Dot)`, `x^c_t = (u₀, φ₀, u₀Dot, φ₀Dot)`,
and state-dependent relative deformation `(δu_t, δφ_t) = (u₀(t) - u₁(t), φ₀(t) - φ₁(t))`. -/
noncomputable def forcedSingleTrussGiDmdTraj (p : TrussCellParams) (dt : ℝ)
    (u₀ φ₀ u₀Dot φ₀Dot : ℕ → ℝ) (x₀ : Fin 4 → ℝ) (T : ℕ) : GiDmdTrajectory 4 14 T :=
  GiDmdTrajectory.ofKreslingChain (fun _ : Fin 1 ↦ p.design)
    (fun t _ ↦ forcedSingleTrussTraj p dt u₀ φ₀ x₀ t.val 0)
    (fun t _ ↦ forcedSingleTrussTraj p dt u₀ φ₀ x₀ t.val 1)
    (fun t _ ↦ forcedSingleTrussTraj p dt u₀ φ₀ x₀ t.val 2)
    (fun t _ ↦ forcedSingleTrussTraj p dt u₀ φ₀ x₀ t.val 3)
    (fun t _ ↦ u₀ t.val - forcedSingleTrussTraj p dt u₀ φ₀ x₀ t.val 0)
    (fun t _ ↦ φ₀ t.val - forcedSingleTrussTraj p dt u₀ φ₀ x₀ t.val 1)
    (fun t ↦ WithLp.toLp 2 ![u₀ t.val, φ₀ t.val, u₀Dot t.val, φ₀Dot t.val])

/-- Analytic 3-sparse axial-velocity matrix `K_axial : Matrix (Fin 4) (Fin 14) ℝ` mapping
`geomParamVec` entries `(h, cos α, cos β)` (columns `4, 11, 13`) to the axial velocity increment
`(Δt / m) * axialForce(δu_t, δφ_t)` in row `2`. -/
noncomputable def forcedSingleTrussAxialK (p : TrussCellParams) (dt : ℝ) :
    Matrix (Fin 4) (Fin 14) ℝ :=
  Matrix.of fun i j ↦
    if i = 2 then
      if j = 4 then -(dt / p.mass) * (p.ka + p.kb) * p.design.numVertices
      else if j = 11 then (dt / p.mass) * (p.ka * p.design.numVertices * p.design.creaseLengthA 0 0)
      else if j = 13 then (dt / p.mass) * (p.kb * p.design.numVertices * p.design.creaseLengthB 0 0)
      else 0
    else 0

/-- **Exact Geometry-Informed Axial Velocity Identity for Forced Truss Trajectories**: for any
cell parameters `p`, step `dt`, horizon `T`, and driving trajectory `(u₀, φ₀)`, whenever the
crease lengths `a, b` remain positive at step `t`, the axial-velocity giDMD residual of
`forcedSingleTrussAxialK p dt` equals `(dt / p.mass) * p.torsionalForce (δu_t) (δφ_t)` (and
vanishes identically when `p.kpsi = 0`). -/
theorem forcedSingleTruss_giDmd_axialVel_residual (p : TrussCellParams) (dt : ℝ)
    (u₀ φ₀ u₀Dot φ₀Dot : ℕ → ℝ) (x₀ : Fin 4 → ℝ) (T : ℕ) (t : Fin T)
    (ha : 0 < p.design.creaseLengthA
      (u₀ t.val - forcedSingleTrussTraj p dt u₀ φ₀ x₀ t.val 0)
      (φ₀ t.val - forcedSingleTrussTraj p dt u₀ φ₀ x₀ t.val 1))
    (hb : 0 < p.design.creaseLengthB
      (u₀ t.val - forcedSingleTrussTraj p dt u₀ φ₀ x₀ t.val 0)
      (φ₀ t.val - forcedSingleTrussTraj p dt u₀ φ₀ x₀ t.val 1)) :
    let traj := forcedSingleTrussGiDmdTraj p dt u₀ φ₀ u₀Dot φ₀Dot x₀ T
    let K := forcedSingleTrussAxialK p dt
    let δu := u₀ t.val - forcedSingleTrussTraj p dt u₀ φ₀ x₀ t.val 0
    let δφ := φ₀ t.val - forcedSingleTrussTraj p dt u₀ φ₀ x₀ t.val 1
    (traj.diffMat - K * traj.controlMat) 2 t = (dt / p.mass) * p.torsionalForce δu δφ := by
  intro traj K δu δφ
  have hdiff : traj.diffMat 2 t = (dt / p.mass) * p.restoringForce δu δφ := by
    rw [GiDmdTrajectory.diffMat_apply]
    have hs1 : traj.states t.succ 2 =
        forcedSingleTrussTraj p dt u₀ φ₀ x₀ (t.succ : ℕ) 2 := by
      simpa [traj, forcedSingleTrussGiDmdTraj] using
        GiDmdTrajectory.ofKreslingChain_states_axialVel (fun _ : Fin 1 ↦ p.design)
          (fun s _ ↦ forcedSingleTrussTraj p dt u₀ φ₀ x₀ s.val 0)
          (fun s _ ↦ forcedSingleTrussTraj p dt u₀ φ₀ x₀ s.val 1)
          (fun s _ ↦ forcedSingleTrussTraj p dt u₀ φ₀ x₀ s.val 2)
          (fun s _ ↦ forcedSingleTrussTraj p dt u₀ φ₀ x₀ s.val 3)
          (fun s _ ↦ u₀ s.val - forcedSingleTrussTraj p dt u₀ φ₀ x₀ s.val 0)
          (fun s _ ↦ φ₀ s.val - forcedSingleTrussTraj p dt u₀ φ₀ x₀ s.val 1)
          (fun s ↦ WithLp.toLp 2 ![u₀ s.val, φ₀ s.val, u₀Dot s.val, φ₀Dot s.val]) t.succ 0
    have hs0 : traj.states t.castSucc 2 =
        forcedSingleTrussTraj p dt u₀ φ₀ x₀ (t.castSucc : ℕ) 2 := by
      simpa [traj, forcedSingleTrussGiDmdTraj] using
        GiDmdTrajectory.ofKreslingChain_states_axialVel (fun _ : Fin 1 ↦ p.design)
          (fun s _ ↦ forcedSingleTrussTraj p dt u₀ φ₀ x₀ s.val 0)
          (fun s _ ↦ forcedSingleTrussTraj p dt u₀ φ₀ x₀ s.val 1)
          (fun s _ ↦ forcedSingleTrussTraj p dt u₀ φ₀ x₀ s.val 2)
          (fun s _ ↦ forcedSingleTrussTraj p dt u₀ φ₀ x₀ s.val 3)
          (fun s _ ↦ u₀ s.val - forcedSingleTrussTraj p dt u₀ φ₀ x₀ s.val 0)
          (fun s _ ↦ φ₀ s.val - forcedSingleTrussTraj p dt u₀ φ₀ x₀ s.val 1)
          (fun s ↦ WithLp.toLp 2 ![u₀ s.val, φ₀ s.val, u₀Dot s.val, φ₀Dot s.val]) t.castSucc 0
    rw [hs1, hs0]
    change forcedSingleTrussTraj p dt u₀ φ₀ x₀ (t.val + 1) 2 -
        forcedSingleTrussTraj p dt u₀ φ₀ x₀ t.val 2 = _
    simp [forcedSingleTrussTraj, forcedSingleTrussStep, δu, δφ]
  have hmul : (K * traj.controlMat) 2 t = (dt / p.mass) * p.axialForce δu δφ := by
    rw [Matrix.mul_apply]
    have hc : ∀ r : Fin 10, traj.controlMat ⟨4 + (r : ℕ), by omega⟩ t =
        p.design.geomParamVec δu δφ r := fun r ↦ by
      rw [GiDmdTrajectory.controlMat_apply]
      dsimp only [traj, forcedSingleTrussGiDmdTraj]
      simpa using GiDmdTrajectory.ofKreslingChain_augControls_geom
        (fun _ : Fin 1 ↦ p.design)
        (fun s _ ↦ forcedSingleTrussTraj p dt u₀ φ₀ x₀ s.val 0)
        (fun s _ ↦ forcedSingleTrussTraj p dt u₀ φ₀ x₀ s.val 1)
        (fun s _ ↦ forcedSingleTrussTraj p dt u₀ φ₀ x₀ s.val 2)
        (fun s _ ↦ forcedSingleTrussTraj p dt u₀ φ₀ x₀ s.val 3)
        (fun s _ ↦ u₀ s.val - forcedSingleTrussTraj p dt u₀ φ₀ x₀ s.val 0)
        (fun s _ ↦ φ₀ s.val - forcedSingleTrussTraj p dt u₀ φ₀ x₀ s.val 1)
        (fun s ↦ WithLp.toLp 2 ![u₀ s.val, φ₀ s.val, u₀Dot s.val, φ₀Dot s.val]) t 0 r
    have h4 := hc 0
    have h11 := hc 7
    have h13 := hc 9
    simp only [Fin.val_zero, add_zero] at h4
    change traj.controlMat 4 t = p.design.geomParamVec δu δφ 0 at h4
    change traj.controlMat 11 t = p.design.geomParamVec δu δφ 7 at h11
    change traj.controlMat 13 t = p.design.geomParamVec δu δφ 9 at h13
    have hsub : (∑ j : Fin 14, K 2 j * traj.controlMat j t) =
        ∑ j ∈ ({4, 11, 13} : Finset (Fin 14)), K 2 j * traj.controlMat j t := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [K, forcedSingleTrussAxialK, hj.1, hj.2.1, hj.2.2]
    rw [hsub, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [K, forcedSingleTrussAxialK, Matrix.of_apply, ↓reduceIte, Fin.isValue,
      show (11 : Fin 14) ≠ 4 by decide, show (13 : Fin 14) ≠ 4 by decide,
      show (13 : Fin 14) ≠ 11 by decide]
    rw [h4, h11, h13, p.axialForce_eq_linear_geomParamVec δu δφ ha hb]
    ring
  rw [Matrix.sub_apply, hdiff, hmul, p.restoringForce_eq_axialForce_add_torsionalForce δu δφ]
  ring

/-- Concrete `5 Hz` (`dt = 1 / 20` s) harmonic axial excitation `u₀(t) = (1 / 1000) sin(2π · 5 t)`
used for the forced single-origami `paperTrussCell` DMDc-vs-giDMD theorem (Section II). -/
noncomputable def forced5HzInputU (t : ℕ) : ℝ :=
  (harmonicDrive 5 (1 / 1000) 0 ((t : ℝ) * (1 / 20))).1

/-- Concrete `5 Hz` DMDc trajectory `ControlTrajectory 2 2 4` on `paperTrussCell` (Tables I–II)
starting from equilibrium `x₀ = 0`. -/
noncomputable def forced5HzPaperTrussControlTraj : ControlTrajectory 2 2 4 :=
  forcedSingleTrussControlTraj paperTrussCell (1 / 20) forced5HzInputU (fun _ ↦ 0) 0 4

/-- Concrete `5 Hz` giDMD trajectory `GiDmdTrajectory 4 14 4` on `paperTrussCell` (Tables I–II)
starting from equilibrium `x₀ = 0`. -/
noncomputable def forced5HzPaperTrussGiDmdTraj : GiDmdTrajectory 4 14 4 :=
  forcedSingleTrussGiDmdTraj paperTrussCell (1 / 20) forced5HzInputU (fun _ ↦ 0)
    (fun t ↦ (2 * Real.pi * 5) * (1 / 1000) * Real.cos (2 * Real.pi * 5 * ((t : ℝ) * (1 / 20))))
    (fun _ ↦ 0) 0 4

private lemma forced5HzInputU_values :
    forced5HzInputU 0 = 0 ∧ forced5HzInputU 1 = 1 / 1000 ∧ forced5HzInputU 2 = 0 := by
  simp only [forced5HzInputU, harmonicDrive]
  refine ⟨by simp, ?_, ?_⟩
  · have h1 : 2 * Real.pi * 5 * (((1 : ℕ) : ℝ) * (1 / 20)) = Real.pi / 2 := by norm_num; ring
    rw [h1, Real.sin_pi_div_two, mul_one]
  · have h2 : 2 * Real.pi * 5 * (((2 : ℕ) : ℝ) * (1 / 20)) = Real.pi := by norm_num; ring
    rw [h2, Real.sin_pi, mul_zero]

private lemma paperTrussCell_restoringForce_one_mm_pos :
    0 < paperTrussCell.restoringForce (1 / 1000) 0 := by
  have hka : (0 : ℝ) < paperTrussCell.ka := strictStiff_paperTrussCell.ka_pos
  have hkb : (0 : ℝ) < paperTrussCell.kb := strictStiff_paperTrussCell.kb_pos
  have hkpsi : (0 : ℝ) < paperTrussCell.kpsi := strictStiff_paperTrussCell.kpsi_pos
  have hN : (0 : ℝ) < paperTrussCell.design.numVertices := by
    exact_mod_cast admissible_paperTrussCell.design_admissible.numVertices_pos
  have hR : (0 : ℝ) < paperTrussCell.design.radius :=
    admissible_paperTrussCell.design_admissible.radius_pos
  have hP_pos : 0 < paperTrussCell.design.inwardProjection 0 := inwardProjection_pos_chainCellDesign
  have hh0 : paperTrussCell.design.initialHeight = 30 / 1000 := rfl
  have ha_pos : 0 < paperTrussCell.design.creaseLengthA (1 / 1000) 0 :=
    paperTrussCell.design.creaseLengthA_pos_of_height_ne_zero 0
      (by rw [KreslingDesign.height_def, hh0]; norm_num)
  have hb_pos : 0 < paperTrussCell.design.creaseLengthB (1 / 1000) 0 :=
    paperTrussCell.design.creaseLengthB_pos_of_height_ne_zero 0
      (by rw [KreslingDesign.height_def, hh0]; norm_num)
  have ha_lt : paperTrussCell.design.creaseLengthA (1 / 1000) 0 <
      paperTrussCell.design.creaseLengthA 0 0 := by
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    simp only [hh0]
    norm_num
  have hb_lt : paperTrussCell.design.creaseLengthB (1 / 1000) 0 <
      paperTrussCell.design.creaseLengthB 0 0 := by
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    simp only [hh0]
    norm_num
  have hfa_neg : 1 - paperTrussCell.design.creaseLengthA 0 0 /
      paperTrussCell.design.creaseLengthA (1 / 1000) 0 < 0 :=
    sub_neg.mpr ((one_lt_div ha_pos).mpr ha_lt)
  have hfb_neg : 1 - paperTrussCell.design.creaseLengthB 0 0 /
      paperTrussCell.design.creaseLengthB (1 / 1000) 0 < 0 :=
    sub_neg.mpr ((one_lt_div hb_pos).mpr hb_lt)
  have hdu_neg : (1 / 1000 : ℝ) - paperTrussCell.design.initialHeight < 0 := by
    rw [hh0]; norm_num
  have ht1 : 0 < paperTrussCell.ka * paperTrussCell.design.numVertices *
      ((1 / 1000 : ℝ) - paperTrussCell.design.initialHeight) *
      (1 - paperTrussCell.design.creaseLengthA 0 0 /
        paperTrussCell.design.creaseLengthA (1 / 1000) 0) :=
    mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos hka hN) hdu_neg) hfa_neg
  have ht2 : 0 < paperTrussCell.kb * paperTrussCell.design.numVertices *
      ((1 / 1000 : ℝ) - paperTrussCell.design.initialHeight) *
      (1 - paperTrussCell.design.creaseLengthB 0 0 /
        paperTrussCell.design.creaseLengthB (1 / 1000) 0) :=
    mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos hkb hN) hdu_neg) hfb_neg
  have hpsi_lt : paperTrussCell.design.foldingAngle (1 / 1000) 0 <
      paperTrussCell.design.foldingAngle 0 0 := by
    simp only [KreslingDesign.foldingAngle_def, KreslingDesign.height_def, hh0]
    exact Real.arctan_strictMono (div_lt_div_of_pos_right (by norm_num) hP_pos)
  have hcos_pos : 0 < Real.cos (Real.pi / paperTrussCell.design.numVertices) -
      Real.cos (0 + paperTrussCell.design.initialTwist) := by
    have hP := hP_pos
    rw [KreslingDesign.inwardProjection_def] at hP
    exact (mul_pos_iff_of_pos_left hR).mp hP
  have hden_pos : 0 < paperTrussCell.design.radius ^ 2 *
      (Real.cos (Real.pi / paperTrussCell.design.numVertices) -
        Real.cos (0 + paperTrussCell.design.initialTwist)) ^ 2 +
      (paperTrussCell.design.initialHeight - 1 / 1000) ^ 2 := by
    rw [hh0]; positivity
  have ht3 : 0 < 2 * paperTrussCell.kpsi * paperTrussCell.design.numVertices *
      paperTrussCell.design.radius *
      (paperTrussCell.design.foldingAngle 0 0 - paperTrussCell.design.foldingAngle (1 / 1000) 0) *
      (Real.cos (Real.pi / paperTrussCell.design.numVertices) -
        Real.cos (0 + paperTrussCell.design.initialTwist)) /
      (paperTrussCell.design.radius ^ 2 *
        (Real.cos (Real.pi / paperTrussCell.design.numVertices) -
          Real.cos (0 + paperTrussCell.design.initialTwist)) ^ 2 +
        (paperTrussCell.design.initialHeight - 1 / 1000) ^ 2) :=
    div_pos (mul_pos (mul_pos (by positivity) (sub_pos.mpr hpsi_lt)) hcos_pos) hden_pos
  rw [TrussCellParams.restoringForce_eq_axialForce_add_torsionalForce,
    TrussCellParams.axialForce, TrussCellParams.torsionalForce]
  linarith

private lemma forced5HzPaperTruss_step_eval :
    let tr := forcedSingleTrussTraj paperTrussCell (1 / 20) forced5HzInputU (fun _ ↦ 0) 0
    tr 0 = 0 ∧ tr 1 = 0 ∧ tr 2 0 = 0 ∧ tr 2 1 = 0 ∧ 0 < tr 2 2 ∧ 0 < tr 3 0 := by
  intro tr
  have h0 : tr 0 = 0 := rfl
  have h1 : tr 1 = 0 := by
    change forcedSingleTrussStep paperTrussCell (1 / 20) (forced5HzInputU 0) 0 (tr 0) = 0
    rw [h0, forced5HzInputU_values.1]
    have ha0 := admissible_paperTrussCell.design_admissible.creaseLengthA_zero_pos 0
    have hb0 := admissible_paperTrussCell.design_admissible.creaseLengthB_zero_pos 0
    ext i; fin_cases i <;> simp [forcedSingleTrussStep, ha0, hb0]
  have h2 : tr 2 = forcedSingleTrussStep paperTrussCell (1 / 20) (1 / 1000) 0 0 := by
    change forcedSingleTrussStep paperTrussCell (1 / 20) (forced5HzInputU 1) 0 (tr 1) = _
    rw [h1, forced5HzInputU_values.2.1]
  have h20 : tr 2 0 = 0 := by rw [h2]; simp [forcedSingleTrussStep]
  have h21 : tr 2 1 = 0 := by rw [h2]; simp [forcedSingleTrussStep]
  have h22 : 0 < tr 2 2 := by
    rw [h2]
    simp only [forcedSingleTrussStep, Pi.zero_apply, sub_zero, zero_add, Matrix.cons_val_two]
    have hm : (0 : ℝ) < paperTrussCell.mass := admissible_paperTrussCell.mass_pos
    exact mul_pos (div_pos (by norm_num) hm) paperTrussCell_restoringForce_one_mm_pos
  have h30 : 0 < tr 3 0 := by
    change (forcedSingleTrussStep paperTrussCell (1 / 20) (forced5HzInputU 2) 0 (tr 2)) 0 > 0
    simp only [forcedSingleTrussStep, Matrix.cons_val_zero, h20, zero_add]
    exact mul_pos (by norm_num) h22
  exact ⟨h0, h1, h20, h21, h22, h30⟩

/-- **Forced 5 Hz Single-Origami DMDc Lower Bound**: for EVERY linear DMDc pair `(A, B)`,
Eq. (5) incurs strictly positive relative $L^2$ error on the `5 Hz` forced `paperTrussCell`
truss trajectory `forced5HzPaperTrussControlTraj` (and in particular for `(dmdCLsqA, dmdCLsqB)`). -/
theorem forced5Hz_dmdC_pos_relativeL2Error
    (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ) :
    0 < relativeL2Error
        (WithLp.toLp 2 fun t : Fin 4 ↦ forced5HzPaperTrussControlTraj.displacements t.succ 0)
        (WithLp.toLp 2 fun t : Fin 4 ↦ forced5HzPaperTrussControlTraj.dmdCPredict A B t 0) ∧
      0 < relativeL2Error
        (forced5HzPaperTrussControlTraj.displacements (2 : Fin 4).succ)
        (forced5HzPaperTrussControlTraj.dmdCPredict A B 2) := by
  obtain ⟨_, _, h20, h21, _, h30⟩ := forced5HzPaperTruss_step_eval
  have hd2_zero : forced5HzPaperTrussControlTraj.displacements (2 : Fin 4).castSucc = 0 := by
    ext i; fin_cases i
    · simpa [forced5HzPaperTrussControlTraj, forcedSingleTrussControlTraj] using h20
    · simpa [forced5HzPaperTrussControlTraj, forcedSingleTrussControlTraj] using h21
  have hc2_zero : forced5HzPaperTrussControlTraj.controls 2 = 0 := by
    ext i; fin_cases i
    · simpa [forced5HzPaperTrussControlTraj, forcedSingleTrussControlTraj] using
        forced5HzInputU_values.2.2
    · rfl
  have hpred2 : forced5HzPaperTrussControlTraj.dmdCPredict A B 2 = 0 := by
    rw [ControlTrajectory.dmdCPredict_def, hd2_zero, hc2_zero, map_zero, map_zero, add_zero]
  have hdisp3_ne : forced5HzPaperTrussControlTraj.displacements (2 : Fin 4).succ ≠ 0 := by
    intro hz
    have hz0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hz
    change forcedSingleTrussTraj paperTrussCell (1 / 20) forced5HzInputU (fun _ ↦ 0) 0 3 0 = 0
      at hz0
    linarith
  have hdisp3_axial_ne :
      (WithLp.toLp 2 fun t : Fin 4 ↦ forced5HzPaperTrussControlTraj.displacements t.succ 0) ≠
        0 := by
    intro hz
    have hz2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 2) hz
    change forcedSingleTrussTraj paperTrussCell (1 / 20) forced5HzInputU (fun _ ↦ 0) 0 3 0 = 0
      at hz2
    linarith
  have hpred_axial_ne :
      (WithLp.toLp 2 fun t : Fin 4 ↦ forced5HzPaperTrussControlTraj.dmdCPredict A B t 0) ≠
        (WithLp.toLp 2 fun t : Fin 4 ↦ forced5HzPaperTrussControlTraj.displacements t.succ 0) := by
    intro heq
    have heq2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 2) heq
    have hp0 : forced5HzPaperTrussControlTraj.dmdCPredict A B 2 0 = 0 := by
      rw [hpred2]; rfl
    change forced5HzPaperTrussControlTraj.dmdCPredict A B 2 0 =
        forcedSingleTrussTraj paperTrussCell (1 / 20) forced5HzInputU (fun _ ↦ 0) 0 3 0 at heq2
    linarith
  refine ⟨relativeL2Error_pos_of_ne hdisp3_axial_ne hpred_axial_ne, ?_⟩
  rw [hpred2]
  exact relativeL2Error_pos_of_ne hdisp3_ne hdisp3_ne.symm

/-- Optimal least-squares DMDc `(dmdCLsqA, dmdCLsqB)` still fails on the `5 Hz` forced
`paperTrussCell` trajectory. -/
theorem forced5Hz_dmdC_dmdCLsq_pos_relativeL2Error :
    0 < relativeL2Error
      (WithLp.toLp 2 fun t : Fin 4 ↦ forced5HzPaperTrussControlTraj.displacements t.succ 0)
      (WithLp.toLp 2 fun t : Fin 4 ↦
        forced5HzPaperTrussControlTraj.dmdCPredict
          forced5HzPaperTrussControlTraj.dmdCLsqA
          forced5HzPaperTrussControlTraj.dmdCLsqB t 0) :=
  (forced5Hz_dmdC_pos_relativeL2Error _ _).1

/-- **Forced 5 Hz Single-Origami giDMD Exact Axial Representation**: on the `5 Hz` forced
`paperTrussCell` trajectory (at `t = 0, 1, 2`), the 3-sparse matrix `forcedSingleTrussAxialK`
captures the exact axial velocity increment up to `(1 / 20 / m) * torsionalForce`, and is
identically exact (`0` residual) when `kpsi = 0`. -/
theorem forced5Hz_giDmd_axialVel_residual (t : Fin 3) :
    let K := forcedSingleTrussAxialK paperTrussCell (1 / 20)
    let δu := forced5HzInputU t.val -
      forcedSingleTrussTraj paperTrussCell (1 / 20) forced5HzInputU (fun _ ↦ 0) 0 t.val 0
    let δφ := -forcedSingleTrussTraj paperTrussCell (1 / 20) forced5HzInputU (fun _ ↦ 0) 0 t.val 1
    ((forced5HzPaperTrussGiDmdTraj.diffMat - K * forced5HzPaperTrussGiDmdTraj.controlMat) 2
        ⟨t.val, by omega⟩) =
      ((1 / 20 : ℝ) / paperTrussCell.mass) * paperTrussCell.torsionalForce δu δφ := by
  have ha : ∀ s : Fin 3, 0 < paperTrussCell.design.creaseLengthA
      (forced5HzInputU s.val -
        forcedSingleTrussTraj paperTrussCell (1 / 20) forced5HzInputU (fun _ ↦ 0) 0 s.val 0)
      (0 - forcedSingleTrussTraj paperTrussCell (1 / 20)
        forced5HzInputU (fun _ ↦ 0) 0 s.val 1) := by
    intro s
    obtain ⟨h0, h1, h20, _, _, _⟩ := forced5HzPaperTruss_step_eval
    refine paperTrussCell.design.creaseLengthA_pos_of_height_ne_zero _ ?_
    rw [KreslingDesign.height_def]
    have hh0 : paperTrussCell.design.initialHeight = 30 / 1000 := rfl
    fin_cases s
    · rw [h0]; simp [forced5HzInputU_values.1, hh0]
    · rw [h1]; simp [forced5HzInputU_values.2.1, hh0]; norm_num
    · rw [h20]; simp [forced5HzInputU_values.2.2, hh0]
  have hb : ∀ s : Fin 3, 0 < paperTrussCell.design.creaseLengthB
      (forced5HzInputU s.val -
        forcedSingleTrussTraj paperTrussCell (1 / 20) forced5HzInputU (fun _ ↦ 0) 0 s.val 0)
      (0 - forcedSingleTrussTraj paperTrussCell (1 / 20)
        forced5HzInputU (fun _ ↦ 0) 0 s.val 1) := by
    intro s
    obtain ⟨h0, h1, h20, _, _, _⟩ := forced5HzPaperTruss_step_eval
    refine paperTrussCell.design.creaseLengthB_pos_of_height_ne_zero _ ?_
    rw [KreslingDesign.height_def]
    have hh0 : paperTrussCell.design.initialHeight = 30 / 1000 := rfl
    fin_cases s
    · rw [h0]; simp [forced5HzInputU_values.1, hh0]
    · rw [h1]; simp [forced5HzInputU_values.2.1, hh0]; norm_num
    · rw [h20]; simp [forced5HzInputU_values.2.2, hh0]
  have hres := forcedSingleTruss_giDmd_axialVel_residual paperTrussCell (1 / 20) forced5HzInputU
    (fun _ ↦ 0)
    (fun s ↦ (2 * Real.pi * 5) * (1 / 1000) *
      Real.cos (2 * Real.pi * 5 * ((s : ℝ) * (1 / 20))))
    (fun _ ↦ 0) 0 4 ⟨t.val, by omega⟩ (ha t) (hb t)
  dsimp only at hres ⊢
  rw [zero_sub] at hres
  exact hres

/-- Exact zero axial-velocity residual for `forcedSingleTrussAxialK` whenever `k_Ψ = 0`. -/
theorem forcedSingleTruss_giDmd_axialVel_exact_of_kpsi_zero (p : TrussCellParams)
    (hk : p.kpsi = 0) (dt : ℝ) (u₀ φ₀ u₀Dot φ₀Dot : ℕ → ℝ) (x₀ : Fin 4 → ℝ)
    (T : ℕ) (t : Fin T)
    (ha : 0 < p.design.creaseLengthA
      (u₀ t.val - forcedSingleTrussTraj p dt u₀ φ₀ x₀ t.val 0)
      (φ₀ t.val - forcedSingleTrussTraj p dt u₀ φ₀ x₀ t.val 1))
    (hb : 0 < p.design.creaseLengthB
      (u₀ t.val - forcedSingleTrussTraj p dt u₀ φ₀ x₀ t.val 0)
      (φ₀ t.val - forcedSingleTrussTraj p dt u₀ φ₀ x₀ t.val 1)) :
    let traj := forcedSingleTrussGiDmdTraj p dt u₀ φ₀ u₀Dot φ₀Dot x₀ T
    let K := forcedSingleTrussAxialK p dt
    (traj.diffMat - K * traj.controlMat) 2 t = 0 := by
  intro traj K
  rw [forcedSingleTruss_giDmd_axialVel_residual p dt u₀ φ₀ u₀Dot φ₀Dot x₀ T t ha hb,
    TrussCellParams.torsionalForce, hk]
  simp

/-- Non-degenerate rigid-shift equilibrium witness showing `IsForcedSingleTrussMotion` holds for
nonzero separator motions `(u₀, φ₀, u₁, φ₁) = (c, d, c, d)` on any cell with `0 < a₀, b₀`. -/
theorem isForcedSingleTrussMotion_shifted_equilibrium (p : TrussCellParams)
    (ha0 : 0 < p.design.creaseLengthA 0 0) (hb0 : 0 < p.design.creaseLengthB 0 0) (c d : ℝ) :
    IsForcedSingleTrussMotion p (fun _ ↦ c) (fun _ ↦ d) (fun _ ↦ c) (fun _ ↦ d)
      0 0 0 0 := by
  refine ⟨fun t ↦ hasDerivAt_const t c, fun t ↦ hasDerivAt_const t d,
    fun t ↦ hasDerivAt_const t 0, fun t ↦ hasDerivAt_const t 0, fun t ↦ ?_⟩
  simp [TrussCellParams.restoringForce_zero p ha0 hb0,
    TrussCellParams.restoringTorque_zero p ha0 hb0]

/-- Concrete non-zero equilibrium witness of `IsForcedSingleTrussMotion` on `paperTrussCell`. -/
theorem isForcedSingleTrussMotion_paperTrussCell_witness :
    IsForcedSingleTrussMotion paperTrussCell (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
      0 0 0 0 :=
  isForcedSingleTrussMotion_shifted_equilibrium paperTrussCell
    (admissible_paperTrussCell.design_admissible.creaseLengthA_zero_pos 0)
    (admissible_paperTrussCell.design_admissible.creaseLengthB_zero_pos 0) 1 1

end ForcedSingleOrigami

/-! ### 3. Closed-Loop Nonlinear Geometric-Control Feedback & Dual-Origami Blow-Up (Section IV) -/

section NonlinearFeedback

/-- Relative axial and rotational deformation `(δu_i, δφ_i)` across cell `i` in an `n`-cell
Kresling chain driven at separator `0` by `(u₀, φ₀)`, with free separator states
`x = (u₁, φ₁, u̇₁, φ̇₁, …, uₙ, φₙ, u̇ₙ, φ̇ₙ) ∈ ℝ^{4 n}`. -/
def kreslingChainRelDeform {n : ℕ} (u₀ φ₀ : ℝ) (x : EuclideanSpace ℝ (Fin (4 * n)))
    (i : Fin n) : ℝ × ℝ :=
  if hi : (i : ℕ) = 0 then
    (u₀ - x ⟨0, by omega⟩, φ₀ - x ⟨1, by omega⟩)
  else
    let ip : ℕ := (i : ℕ) - 1
    (x ⟨4 * ip, by omega⟩ - x ⟨4 * (i : ℕ), by omega⟩,
      x ⟨4 * ip + 1, by omega⟩ - x ⟨4 * (i : ℕ) + 1, by omega⟩)

/-- State-dependent augmented geometric-control vector `[x^c; g(x, u₀, φ₀)] ∈ ℝ^{q + 10 n}`
feeding the current predicted state `x` back through `KreslingDesign.geomParamVec`. -/
noncomputable def kreslingChainGeomCtrl {n q : ℕ} (designs : Fin n → KreslingDesign)
    (x : EuclideanSpace ℝ (Fin (4 * n))) (u₀ φ₀ : ℝ)
    (inputCtrl : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin (q + 10 * n)) :=
  WithLp.toLp 2 fun k : Fin (q + 10 * n) ↦
    if hk : (k : ℕ) < q then inputCtrl ⟨k, hk⟩
    else
      let idx := (k : ℕ) - q
      let i : Fin n := ⟨idx / 10, Nat.div_lt_of_lt_mul (by omega)⟩
      let r : Fin 10 := ⟨idx % 10, Nat.mod_lt _ (by decide)⟩
      let rel := kreslingChainRelDeform u₀ φ₀ x i
      (designs i).geomParamVec rel.1 rel.2 r

@[simp]
theorem kreslingChainGeomCtrl_input {n q : ℕ} (designs : Fin n → KreslingDesign)
    (x : EuclideanSpace ℝ (Fin (4 * n))) (u₀ φ₀ : ℝ)
    (inputCtrl : EuclideanSpace ℝ (Fin q)) (j : Fin q) :
    kreslingChainGeomCtrl designs x u₀ φ₀ inputCtrl ⟨(j : ℕ), by omega⟩ = inputCtrl j := by
  dsimp [kreslingChainGeomCtrl]; simp

@[simp]
theorem kreslingChainGeomCtrl_geom {n q : ℕ} (designs : Fin n → KreslingDesign)
    (x : EuclideanSpace ℝ (Fin (4 * n))) (u₀ φ₀ : ℝ)
    (inputCtrl : EuclideanSpace ℝ (Fin q)) (i : Fin n) (r : Fin 10) :
    kreslingChainGeomCtrl designs x u₀ φ₀ inputCtrl ⟨q + 10 * (i : ℕ) + (r : ℕ), by omega⟩ =
      let rel := kreslingChainRelDeform u₀ φ₀ x i
      (designs i).geomParamVec rel.1 rel.2 r := by
  dsimp [kreslingChainGeomCtrl]
  simp [show ¬ (q + 10 * (i : ℕ) + (r : ℕ) < q) from by omega,
    show (q + 10 * (i : ℕ) + (r : ℕ) - q) / 10 = i from by omega,
    show (q + 10 * (i : ℕ) + (r : ℕ) - q) % 10 = r from by omega]

/-- **Closed-Loop Nonlinear giDMD Feedback Step** (Eq. (6) in free-running prediction mode):
`x_{t+1} = x_t + K · [x^c_t; g(x_t, u₀(t), φ₀(t))]`. -/
noncomputable def giDmdFeedbackStep {n q : ℕ} (designs : Fin n → KreslingDesign)
    (K : Matrix (Fin (4 * n)) (Fin (q + 10 * n)) ℝ)
    (x : EuclideanSpace ℝ (Fin (4 * n))) (u₀ φ₀ : ℝ)
    (inputCtrl : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin (4 * n)) :=
  x + K.toEuclideanLin (kreslingChainGeomCtrl designs x u₀ φ₀ inputCtrl)

/-- **Closed-Loop Nonlinear giDMD Feedback Trajectory** starting from `x₀` under external
excitation `(u₀, φ₀, inputCtrl)`. -/
noncomputable def giDmdFeedbackTraj {n q : ℕ} (designs : Fin n → KreslingDesign)
    (K : Matrix (Fin (4 * n)) (Fin (q + 10 * n)) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin (4 * n)))
    (u₀ φ₀ : ℕ → ℝ) (inputCtrl : ℕ → EuclideanSpace ℝ (Fin q)) :
    ℕ → EuclideanSpace ℝ (Fin (4 * n))
  | 0 => x₀
  | t + 1 => giDmdFeedbackStep designs K (giDmdFeedbackTraj designs K x₀ u₀ φ₀ inputCtrl t)
      (u₀ t) (φ₀ t) (inputCtrl t)

/-! #### Uniform Geometric Bounds on `geomParamVec` -/

theorem abs_foldingAngle_le_pi_div_two (d : KreslingDesign) (δu δφ : ℝ) :
    |d.foldingAngle δu δφ| ≤ Real.pi / 2 :=
  (abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩).le

theorem abs_creaseVerticalAngleA_le_pi (d : KreslingDesign) (δu δφ : ℝ) :
    |d.creaseVerticalAngleA δu δφ| ≤ Real.pi := by
  rw [abs_of_nonneg (d.creaseVerticalAngleA_nonneg δu δφ)]
  exact d.creaseVerticalAngleA_le_pi δu δφ

theorem abs_creaseVerticalAngleB_le_pi (d : KreslingDesign) (δu δφ : ℝ) :
    |d.creaseVerticalAngleB δu δφ| ≤ Real.pi := by
  rw [abs_of_nonneg (d.creaseVerticalAngleB_nonneg δu δφ)]
  exact d.creaseVerticalAngleB_le_pi δu δφ

theorem creaseLengthA_le_abs_height_add (d : KreslingDesign) (δu δφ : ℝ) :
    d.creaseLengthA δu δφ ≤ |δu| + |d.initialHeight| + 2 * |d.radius| := by
  have h1 : (d.initialHeight - δu) ^ 2 +
      4 * d.radius ^ 2 *
        Real.sin (δφ / 2 + d.initialTwist / 2 - Real.pi / (2 * d.numVertices)) ^ 2 ≤
      (|d.initialHeight - δu| + 2 * |d.radius|) ^ 2 := by
    have h4 : 4 * d.radius ^ 2 *
        Real.sin (δφ / 2 + d.initialTwist / 2 - Real.pi / (2 * d.numVertices)) ^ 2 ≤
        (2 * |d.radius|) ^ 2 := by
      have hsq : Real.sin (δφ / 2 + d.initialTwist / 2 - Real.pi / (2 * d.numVertices)) ^ 2 ≤ 1 :=
        Real.sin_sq_le_one _
      calc 4 * d.radius ^ 2 *
            Real.sin (δφ / 2 + d.initialTwist / 2 - Real.pi / (2 * d.numVertices)) ^ 2
          ≤ 4 * d.radius ^ 2 * 1 := by gcongr
        _ = (2 * |d.radius|) ^ 2 := by rw [mul_one, mul_pow, sq_abs]; ring
    nlinarith [sq_abs (d.initialHeight - δu), abs_nonneg (d.initialHeight - δu),
      abs_nonneg d.radius]
  have h2 : d.creaseLengthA δu δφ ≤ |d.initialHeight - δu| + 2 * |d.radius| :=
    (Real.sqrt_le_iff.mpr ⟨by positivity, h1⟩)
  linarith [abs_sub d.initialHeight δu]

theorem creaseLengthB_le_abs_height_add (d : KreslingDesign) (δu δφ : ℝ) :
    d.creaseLengthB δu δφ ≤ |δu| + |d.initialHeight| + 2 * |d.radius| := by
  have h1 : (d.initialHeight - δu) ^ 2 +
      4 * d.radius ^ 2 *
        Real.sin (δφ / 2 + d.initialTwist / 2 + Real.pi / (2 * d.numVertices)) ^ 2 ≤
      (|d.initialHeight - δu| + 2 * |d.radius|) ^ 2 := by
    have h4 : 4 * d.radius ^ 2 *
        Real.sin (δφ / 2 + d.initialTwist / 2 + Real.pi / (2 * d.numVertices)) ^ 2 ≤
        (2 * |d.radius|) ^ 2 := by
      have hsq : Real.sin (δφ / 2 + d.initialTwist / 2 + Real.pi / (2 * d.numVertices)) ^ 2 ≤ 1 :=
        Real.sin_sq_le_one _
      calc 4 * d.radius ^ 2 *
            Real.sin (δφ / 2 + d.initialTwist / 2 + Real.pi / (2 * d.numVertices)) ^ 2
          ≤ 4 * d.radius ^ 2 * 1 := by gcongr
        _ = (2 * |d.radius|) ^ 2 := by rw [mul_one, mul_pow, sq_abs]; ring
    nlinarith [sq_abs (d.initialHeight - δu), abs_nonneg (d.initialHeight - δu),
      abs_nonneg d.radius]
  have h2 : d.creaseLengthB δu δφ ≤ |d.initialHeight - δu| + 2 * |d.radius| :=
    (Real.sqrt_le_iff.mpr ⟨by positivity, h1⟩)
  linarith [abs_sub d.initialHeight δu]

/-- All angular and trigonometric entries (`r ≥ 3`) of `geomParamVec` are uniformly bounded by
`π` across all `(δu, δφ)`. -/
theorem abs_geomParamVec_tail_le_pi (d : KreslingDesign) (δu δφ : ℝ) {r : Fin 10}
    (hr : 3 ≤ (r : ℕ)) :
    |d.geomParamVec δu δφ r| ≤ Real.pi := by
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  fin_cases r
  · exact absurd hr (by decide)
  · exact absurd hr (by decide)
  · exact absurd hr (by decide)
  · exact (abs_foldingAngle_le_pi_div_two d δu δφ).trans (by linarith [Real.pi_pos])
  · exact abs_creaseVerticalAngleA_le_pi d δu δφ
  · exact abs_creaseVerticalAngleB_le_pi d δu δφ
  · exact (Real.abs_sin_le_one _).trans hpi
  · exact (Real.abs_cos_le_one _).trans hpi
  · exact (Real.abs_sin_le_one _).trans hpi
  · exact (Real.abs_cos_le_one _).trans hpi

/-! #### General Nonlinear Forced-Feedback Blow-Up and Boundedness Theorems -/

open Filter

private lemma abs_sub_abs_ge_of_abs_sub_le {a b c : ℝ} (h : |a - b| ≤ c) :
    |b| - c ≤ |a| := by
  have := abs_sub_abs_le_abs_sub b a
  rw [abs_sub_comm] at this
  linarith

private lemma geometric_blowup_seq {a : ℕ → ℝ} {r B : ℝ} (hr : 1 < r)
    (hstep : ∀ t : ℕ, r * a t - B ≤ a (t + 1)) :
    ∀ t : ℕ, a t - B / (r - 1) ≥ r ^ t * (a 0 - B / (r - 1)) := by
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    have hrec : r * (a t - B / (r - 1)) ≤ a (t + 1) - B / (r - 1) := by
      have : r * (a t - B / (r - 1)) = r * a t - B - (B / (r - 1)) := by
        field_simp [hr1.ne']; ring
      linarith [hstep t]
    calc r ^ (t + 1) * (a 0 - B / (r - 1))
        = r * (r ^ t * (a 0 - B / (r - 1))) := by ring
      _ ≤ r * (a t - B / (r - 1)) := mul_le_mul_of_nonneg_left ih (by linarith)
      _ ≤ a (t + 1) - B / (r - 1) := hrec

/-- **General Nonlinear Forced-Feedback Blow-Up Theorem**: for any discrete-time nonlinear forced
recursion `x_{t+1} = F t (x_t)` on `ℝ^m`, if a nonzero dual functional `w` satisfies
`|w ⬝ᵥ (F t x) - μ * (w ⬝ᵥ x)| ≤ ε * |w ⬝ᵥ x| + B` with `1 + ε < |μ|`, then every trajectory
starting past the threshold `B < (|μ| - ε - 1) * |w ⬝ᵥ x₀|` diverges (`‖x_t‖ → ∞`). -/
theorem nonlinear_feedback_blowup {m : ℕ}
    (F : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (w : Fin m → ℝ) (hw : w ≠ 0) {μ ε B : ℝ} (_hε : 0 ≤ ε) (_hB : 0 ≤ B)
    (hμ : 1 + ε < |μ|)
    (hstep : ∀ t x, |w ⬝ᵥ (F t x).ofLp - μ * (w ⬝ᵥ x.ofLp)| ≤ ε * |w ⬝ᵥ x.ofLp| + B)
    (x₀ : EuclideanSpace ℝ (Fin m)) (hx₀ : B < (|μ| - ε - 1) * |w ⬝ᵥ x₀.ofLp|) :
    Tendsto (fun t : ℕ ↦
        ‖Nat.rec (motive := fun _ ↦ EuclideanSpace ℝ (Fin m)) x₀ (fun k acc ↦ F k acc) t‖)
      atTop atTop := by
  set traj : ℕ → EuclideanSpace ℝ (Fin m) := fun t ↦
    Nat.rec (motive := fun _ ↦ EuclideanSpace ℝ (Fin m)) x₀ (fun k acc ↦ F k acc) t
  set r : ℝ := |μ| - ε
  have hr : 1 < r := by linarith
  have hrec : ∀ t : ℕ, r * |w ⬝ᵥ (traj t).ofLp| - B ≤ |w ⬝ᵥ (traj (t + 1)).ofLp| := fun t ↦ by
    have hs := hstep t (traj t)
    have htri := abs_sub_abs_ge_of_abs_sub_le hs
    rw [abs_mul] at htri
    have hsucc : traj (t + 1) = F t (traj t) := rfl
    rw [hsucc]
    linarith
  have hgeom := geometric_blowup_seq hr hrec
  set wVec : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 w
  have hw_pos : 0 < ‖wVec‖ := by
    rw [norm_pos_iff]
    intro hz
    apply hw
    ext i
    exact congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) hz
  have hcs : ∀ t : ℕ, |w ⬝ᵥ (traj t).ofLp| / ‖wVec‖ ≤ ‖traj t‖ := fun t ↦ by
    have hinner : w ⬝ᵥ (traj t).ofLp = ⟪wVec, traj t⟫_ℝ := by
      simp [wVec, dotProduct, PiLp.inner_apply, mul_comm]
    rw [hinner]
    exact (div_le_iff₀ hw_pos).mpr
      ((abs_real_inner_le_norm wVec (traj t)).trans (by rw [mul_comm]))
  have hgap : 0 < |w ⬝ᵥ x₀.ofLp| - B / (r - 1) := by
    have hr1 : 0 < r - 1 := sub_pos.mpr hr
    rw [sub_pos, div_lt_iff₀ hr1]
    linarith
  have hlim_geom : Tendsto (fun t : ℕ ↦ (r ^ t * (|w ⬝ᵥ x₀.ofLp| - B / (r - 1)) +
      B / (r - 1)) / ‖wVec‖) atTop atTop :=
    (((tendsto_pow_atTop_atTop_of_one_lt hr).atTop_mul_const hgap).atTop_add
      tendsto_const_nhds).atTop_div_const hw_pos
  refine tendsto_atTop_mono (fun t ↦ ?_) hlim_geom
  refine le_trans ?_ (hcs t)
  refine div_le_div_of_nonneg_right ?_ hw_pos.le
  have hgt := hgeom t
  have h0 : traj 0 = x₀ := rfl
  rw [h0] at hgt
  linarith [hgt]

/-- **Linear Height-Feedback Matrix** induced by the `r = 0` (`height`) columns of `K` on the
axial displacement coordinates `(u₁, …, uₙ)` inside `giDmdFeedbackStep`. -/
noncomputable def heightFeedbackMat {n q : ℕ} (K : Matrix (Fin (4 * n)) (Fin (q + 10 * n)) ℝ) :
    Matrix (Fin (4 * n)) (Fin (4 * n)) ℝ :=
  Matrix.of fun a b ↦
    if hb : (b : ℕ) % 4 = 0 then
      let i : Fin n := ⟨(b : ℕ) / 4, Nat.div_lt_of_lt_mul (by omega)⟩
      let h1 : ℝ := if hi : (i : ℕ) + 1 < n then K a ⟨q + 10 * ((i : ℕ) + 1), by omega⟩ else 0
      K a ⟨q + 10 * (i : ℕ), by omega⟩ - h1
    else 0

/-- **Axial `n × n` Height-Feedback Submatrix** obtained by restricting `heightFeedbackMat K` to
the axial displacement rows and columns `u_i = x_{4 i}` (`i : Fin n`). -/
noncomputable def axialHeightFeedbackMat {n q : ℕ}
    (K : Matrix (Fin (4 * n)) (Fin (q + 10 * n)) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ heightFeedbackMat K ⟨4 * (i : ℕ), by omega⟩ ⟨4 * (j : ℕ), by omega⟩

private lemma heightFeedbackMat_mulVec_eq {n q : ℕ}
    (K : Matrix (Fin (4 * n)) (Fin (q + 10 * n)) ℝ)
    (x : EuclideanSpace ℝ (Fin (4 * n))) :
    ∀ a : Fin (4 * n),
      (heightFeedbackMat K *ᵥ x.ofLp) a =
        ∑ i : Fin n, K a ⟨q + 10 * (i : ℕ), by omega⟩ *
          (if hi0 : (i : ℕ) = 0 then x ⟨0, by have := i.isLt; omega⟩
           else -(x ⟨4 * ((i : ℕ) - 1), by have := i.isLt; omega⟩ -
             x ⟨4 * (i : ℕ), by have := i.isLt; omega⟩)) := by
  intro a
  rw [Matrix.mulVec, dotProduct]
  have hsum_split : (∑ b : Fin (4 * n), heightFeedbackMat K a b * x b) =
      ∑ i : Fin n, heightFeedbackMat K a ⟨4 * (i : ℕ), by omega⟩ * x ⟨4 * (i : ℕ), by omega⟩ := by
    have h4 : ∀ b : Fin (4 * n), b.val % 4 ≠ 0 → heightFeedbackMat K a b * x b = 0 := fun b hb ↦ by
      simp [heightFeedbackMat, hb]
    let heqv : (Finset.univ.filter fun b : Fin (4 * n) ↦ b.val % 4 = 0) ≃ Fin n :=
      { toFun := fun ⟨b, _⟩ ↦ ⟨b.val / 4, Nat.div_lt_of_lt_mul (by omega)⟩
        invFun := fun i ↦ ⟨⟨4 * i.val, by have := i.isLt; omega⟩, by simp⟩
        left_inv := fun ⟨b, hb⟩ ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          ext; simp; omega
        right_inv := fun i ↦ by ext; simp }
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun b : Fin (4 * n) ↦ b.val % 4 = 0)]
    have hzero : (∑ b ∈ Finset.univ.filter fun b : Fin (4 * n) ↦ ¬ b.val % 4 = 0,
        heightFeedbackMat K a b * x b) = 0 :=
      Finset.sum_eq_zero fun b hb ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        exact h4 b hb
    rw [hzero, add_zero, ← Finset.sum_coe_sort]
    refine Fintype.sum_equiv heqv _ (fun j : Fin n ↦
      heightFeedbackMat K a ⟨4 * (j : ℕ), by have := j.isLt; omega⟩ *
        x ⟨4 * (j : ℕ), by have := j.isLt; omega⟩) fun ⟨b, hb⟩ ↦ ?_
    have hb' : b.val % 4 = 0 := (Finset.mem_filter.mp hb).2
    have hb_eq : (b : ℕ) = 4 * ((heqv ⟨b, hb⟩ : Fin n) : ℕ) := by
      simp only [heqv, Equiv.coe_fn_mk]
      omega
    have hfin : b = ⟨4 * ((heqv ⟨b, hb⟩ : Fin n) : ℕ), by
        have := (heqv ⟨b, hb⟩).isLt; omega⟩ := by
      ext; exact hb_eq
    dsimp only
    conv_lhs => rw [hfin]
  rw [hsum_split]
  have hrhs : (∑ i : Fin n, K a ⟨q + 10 * (i : ℕ), by omega⟩ *
      (if hi0 : (i : ℕ) = 0 then x ⟨0, by have := i.isLt; omega⟩
       else -(x ⟨4 * ((i : ℕ) - 1), by have := i.isLt; omega⟩ -
         x ⟨4 * (i : ℕ), by have := i.isLt; omega⟩))) =
      ∑ i : Fin n,
        ((K a ⟨q + 10 * (i : ℕ), by omega⟩ -
          if hi : (i : ℕ) + 1 < n then K a ⟨q + 10 * ((i : ℕ) + 1), by omega⟩ else 0) *
          x ⟨4 * (i : ℕ), by omega⟩) := by
    have hsplit : ∀ i : Fin n,
        K a ⟨q + 10 * (i : ℕ), by omega⟩ *
          (if hi0 : (i : ℕ) = 0 then x ⟨0, by have := i.isLt; omega⟩
           else -(x ⟨4 * ((i : ℕ) - 1), by have := i.isLt; omega⟩ -
             x ⟨4 * (i : ℕ), by have := i.isLt; omega⟩)) =
        K a ⟨q + 10 * (i : ℕ), by omega⟩ * x ⟨4 * (i : ℕ), by omega⟩ -
          if hi0 : (i : ℕ) = 0 then 0
          else K a ⟨q + 10 * (i : ℕ), by omega⟩ *
            x ⟨4 * ((i : ℕ) - 1), by have := i.isLt; omega⟩ := fun i ↦ by
      have hi : (i : ℕ) < n := i.isLt
      split_ifs with h0
      · simp [h0]
      · ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have hshift : (∑ i : Fin n, if hi0 : (i : ℕ) = 0 then (0 : ℝ)
        else K a ⟨q + 10 * (i : ℕ), by omega⟩ *
          x ⟨4 * ((i : ℕ) - 1), by have := i.isLt; omega⟩) =
        ∑ i : Fin n, (if hi : (i : ℕ) + 1 < n
          then K a ⟨q + 10 * ((i : ℕ) + 1), by omega⟩ * x ⟨4 * (i : ℕ), by omega⟩ else 0) := by
      cases n with
      | zero => simp
      | succ m =>
        rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
        simp only [Fin.val_zero, ↓reduceDIte, zero_add, Fin.val_succ, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, add_tsub_cancel_right, Fin.val_castSucc,
          Nat.add_lt_add_iff_right, Fin.is_lt, Fin.val_last, lt_self_iff_false, add_zero]
    rw [hshift, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (i : ℕ) < n := i.isLt
    split_ifs <;> ring
  rw [hrhs]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (i : ℕ) < n := i.isLt
  simp only [heightFeedbackMat, Matrix.of_apply, Nat.mul_mod_right, ↓reduceDIte,
    show (4 * (i : ℕ)) / 4 = (i : ℕ) from by omega]

private lemma giDmdFeedbackStep_apply {n q : ℕ} (designs : Fin n → KreslingDesign)
    (K : Matrix (Fin (4 * n)) (Fin (q + 10 * n)) ℝ)
    (x : EuclideanSpace ℝ (Fin (4 * n))) (u₀ φ₀ : ℝ)
    (inputCtrl : EuclideanSpace ℝ (Fin q)) (a : Fin (4 * n)) :
    (giDmdFeedbackStep designs K x u₀ φ₀ inputCtrl).ofLp a = x a +
      (∑ j : Fin q, K a ⟨(j : ℕ), by omega⟩ * inputCtrl j) +
      ∑ i : Fin n, ∑ r : Fin 10, K a ⟨q + 10 * (i : ℕ) + (r : ℕ), by omega⟩ *
        (designs i).geomParamVec (kreslingChainRelDeform u₀ φ₀ x i).1
          (kreslingChainRelDeform u₀ φ₀ x i).2 r := by
  dsimp only [giDmdFeedbackStep]
  rw [PiLp.add_apply, Matrix.toLpLin_apply]
  change x a + (K *ᵥ (kreslingChainGeomCtrl designs x u₀ φ₀ inputCtrl).ofLp) a = _
  rw [Matrix.mulVec, dotProduct, add_assoc]
  congr 1
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : Fin.castAdd (10 * n) j = ⟨(j : ℕ), by have := j.isLt; omega⟩ := rfl
    rw [hj, kreslingChainGeomCtrl_input]
  · let hprod : Fin (10 * n) ≃ Fin n × Fin 10 :=
      { toFun := fun k ↦ ⟨⟨k.val / 10, Nat.div_lt_of_lt_mul (by omega)⟩,
          ⟨k.val % 10, Nat.mod_lt _ (by decide)⟩⟩
        invFun := fun p ↦ ⟨10 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
        left_inv := fun k ↦ by ext; simp [Nat.div_add_mod]
        right_inv := fun ⟨i, r⟩ ↦ by ext <;> dsimp <;> omega }
    rw [Fintype.sum_equiv hprod _ (fun p ↦
        K a ⟨q + 10 * (p.1 : ℕ) + (p.2 : ℕ),
          by have := p.1.isLt; have := p.2.isLt; omega⟩ *
          (designs p.1).geomParamVec (kreslingChainRelDeform u₀ φ₀ x p.1).1
            (kreslingChainRelDeform u₀ φ₀ x p.1).2 p.2) ?_,
      Fintype.sum_prod_type]
    intro k
    have hk : Fin.natAdd q k = ⟨q + 10 * (hprod k).1.val + (hprod k).2.val,
        by have := (hprod k).1.isLt; have := (hprod k).2.isLt; omega⟩ := by
      ext; simp [hprod, add_assoc, Nat.div_add_mod]
    rw [hk, kreslingChainGeomCtrl_geom]

private lemma sum_fin10 (f : Fin 10 → ℝ) :
    (∑ r : Fin 10, f r) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  have h1 : f (Fin.succ 0) = f 1 := rfl
  have h2 : f (Fin.succ 0).succ = f 2 := rfl
  have h3 : f (Fin.succ 0).succ.succ = f 3 := rfl
  have h4 : f (Fin.succ 0).succ.succ.succ = f 4 := rfl
  have h5 : f (Fin.succ 0).succ.succ.succ.succ = f 5 := rfl
  have h6 : f (Fin.succ 0).succ.succ.succ.succ.succ = f 6 := rfl
  have h7 : f (Fin.succ 0).succ.succ.succ.succ.succ.succ = f 7 := rfl
  have h8 : f (Fin.succ 0).succ.succ.succ.succ.succ.succ.succ = f 8 := rfl
  have h9 : f (Fin.succ 0).succ.succ.succ.succ.succ.succ.succ.succ = f 9 := rfl
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]
  ring

private lemma giDmdFeedbackStep_sub_heightFeedback_abs_le {n q : ℕ}
    (designs : Fin n → KreslingDesign)
    (K : Matrix (Fin (4 * n)) (Fin (q + 10 * n)) ℝ)
    (hNoAB : ∀ a (i : Fin n),
      K a ⟨q + 10 * (i : ℕ) + 1, by omega⟩ = 0 ∧
      K a ⟨q + 10 * (i : ℕ) + 2, by omega⟩ = 0)
    (x : EuclideanSpace ℝ (Fin (4 * n))) (u₀ φ₀ : ℝ)
    (inputCtrl : EuclideanSpace ℝ (Fin q)) {Bu Bc : ℝ}
    (hBu : |u₀| ≤ Bu) (hBc : ∀ j, |inputCtrl j| ≤ Bc) (a : Fin (4 * n)) :
    |(giDmdFeedbackStep designs K x u₀ φ₀ inputCtrl).ofLp a -
        ((1 + heightFeedbackMat K) *ᵥ x.ofLp) a| ≤
      (∑ j : Fin q, |K a ⟨(j : ℕ), by omega⟩| * Bc) +
      (∑ i : Fin n, |K a ⟨q + 10 * (i : ℕ), by omega⟩| * (|(designs i).initialHeight| + Bu)) +
      (∑ i : Fin n, ∑ r : Fin 10,
        if 3 ≤ (r : ℕ) then |K a ⟨q + 10 * (i : ℕ) + (r : ℕ), by omega⟩| * Real.pi else 0) := by
  have hF := giDmdFeedbackStep_apply designs K x u₀ φ₀ inputCtrl a
  have hM : ((1 + heightFeedbackMat K) *ᵥ x.ofLp) a =
      x a + (heightFeedbackMat K *ᵥ x.ofLp) a := by
    simp [Matrix.add_mulVec]
  have hsplit : (giDmdFeedbackStep designs K x u₀ φ₀ inputCtrl).ofLp a -
      ((1 + heightFeedbackMat K) *ᵥ x.ofLp) a =
      (∑ j : Fin q, K a ⟨(j : ℕ), by omega⟩ * inputCtrl j) +
      (∑ i : Fin n, K a ⟨q + 10 * (i : ℕ), by omega⟩ *
        ((designs i).initialHeight - if (i : ℕ) = 0 then u₀ else 0)) +
      ∑ i : Fin n, ∑ r : Fin 10,
        if 3 ≤ (r : ℕ) then K a ⟨q + 10 * (i : ℕ) + (r : ℕ), by omega⟩ *
          (designs i).geomParamVec (kreslingChainRelDeform u₀ φ₀ x i).1
            (kreslingChainRelDeform u₀ φ₀ x i).2 r else 0 := by
    rw [hF, hM, heightFeedbackMat_mulVec_eq K x a]
    have hgeom_split : ∀ i : Fin n,
        (∑ r : Fin 10, K a ⟨q + 10 * (i : ℕ) + (r : ℕ), by omega⟩ *
          (designs i).geomParamVec (kreslingChainRelDeform u₀ φ₀ x i).1
            (kreslingChainRelDeform u₀ φ₀ x i).2 r) =
        K a ⟨q + 10 * (i : ℕ), by omega⟩ *
          ((designs i).initialHeight - (if (i : ℕ) = 0 then u₀ else 0) +
            (if hi0 : (i : ℕ) = 0 then x ⟨0, by have := i.isLt; omega⟩
             else -(x ⟨4 * ((i : ℕ) - 1), by have := i.isLt; omega⟩ -
               x ⟨4 * (i : ℕ), by have := i.isLt; omega⟩))) +
        ∑ r : Fin 10,
          if 3 ≤ (r : ℕ) then K a ⟨q + 10 * (i : ℕ) + (r : ℕ), by omega⟩ *
            (designs i).geomParamVec (kreslingChainRelDeform u₀ φ₀ x i).1
              (kreslingChainRelDeform u₀ φ₀ x i).2 r else 0 := fun i ↦ by
      have hi : (i : ℕ) < n := i.isLt
      rw [sum_fin10, sum_fin10]
      have h12 := hNoAB a i
      simp only [Fin.val_zero, add_zero, KreslingDesign.geomParamVec_zero,
        KreslingDesign.height_def, kreslingChainRelDeform]
      have h1 : K a ⟨q + 10 * (i : ℕ) + 1, by omega⟩ = 0 := h12.1
      have h2 : K a ⟨q + 10 * (i : ℕ) + 2, by omega⟩ = 0 := h12.2
      simp only [Fin.val_one, Fin.val_two, show ((3 : Fin 10) : ℕ) = 3 from rfl,
        show ((4 : Fin 10) : ℕ) = 4 from rfl, show ((5 : Fin 10) : ℕ) = 5 from rfl,
        show ((6 : Fin 10) : ℕ) = 6 from rfl, show ((7 : Fin 10) : ℕ) = 7 from rfl,
        show ((8 : Fin 10) : ℕ) = 8 from rfl, show ((9 : Fin 10) : ℕ) = 9 from rfl,
        h1, h2, zero_mul, add_zero, Nat.reduceLeDiff, ↓reduceIte]
      split_ifs with hi0 <;> ring
    simp_rw [hgeom_split, Finset.sum_add_distrib]
    have hlin : (∑ i : Fin n, K a ⟨q + 10 * (i : ℕ), by omega⟩ *
        ((designs i).initialHeight - (if (i : ℕ) = 0 then u₀ else 0) +
          if hi0 : (i : ℕ) = 0 then x ⟨0, by have := i.isLt; omega⟩
          else -(x ⟨4 * ((i : ℕ) - 1), by have := i.isLt; omega⟩ -
            x ⟨4 * (i : ℕ), by have := i.isLt; omega⟩))) =
        (∑ i : Fin n, K a ⟨q + 10 * (i : ℕ), by omega⟩ *
          ((designs i).initialHeight - if (i : ℕ) = 0 then u₀ else 0)) +
        (∑ i : Fin n, K a ⟨q + 10 * (i : ℕ), by omega⟩ *
          (if hi0 : (i : ℕ) = 0 then x ⟨0, by have := i.isLt; omega⟩
           else -(x ⟨4 * ((i : ℕ) - 1), by have := i.isLt; omega⟩ -
             x ⟨4 * (i : ℕ), by have := i.isLt; omega⟩))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (i : ℕ) < n := i.isLt
      ring
    rw [hlin]
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hBc j) (abs_nonneg _)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    split_ifs
    · exact hBu
    · simpa using le_trans (by positivity) hBu
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    split_ifs with hr
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_geomParamVec_tail_le_pi _ _ _ hr) (abs_nonneg _)
    · simp

/-- **Closed-Loop Nonlinear giDMD Geometric-Control Feedback Blow-Up Theorem**:
for any `n`-cell Kresling chain `designs`, learned matrix `K` whose columns outside the height,
input, and bounded angular/trigonometric features (`r ∈ {0, 3, …, 9}`) vanish (as in Fig. 3(a)),
and uniformly bounded excitation `(u₀, φ₀, inputCtrl)`, if `1 + heightFeedbackMat K` has a left
eigenvector `w` with eigenvalue `|μ| > 1`, then the **full nonlinear** feedback trajectory
`giDmdFeedbackTraj designs K x₀ u₀ φ₀ inputCtrl` blows up to `∞` from any sufficiently large
interwell initial separation `|w ⬝ᵥ x₀|`. -/
theorem giDmd_nonlinear_feedback_blowup {n q : ℕ}
    (designs : Fin n → KreslingDesign)
    (K : Matrix (Fin (4 * n)) (Fin (q + 10 * n)) ℝ)
    (hNoAB : ∀ a (i : Fin n),
      K a ⟨q + 10 * (i : ℕ) + 1, by omega⟩ = 0 ∧
      K a ⟨q + 10 * (i : ℕ) + 2, by omega⟩ = 0)
    (u₀ φ₀ : ℕ → ℝ) (inputCtrl : ℕ → EuclideanSpace ℝ (Fin q))
    {Bu Bc : ℝ} (hBu : ∀ t, |u₀ t| ≤ Bu) (hBc : ∀ t j, |inputCtrl t j| ≤ Bc)
    (w : Fin (4 * n) → ℝ) (hw : w ≠ 0) {μ : ℝ} (hμ : 1 < |μ|)
    (heig : ∀ v : Fin (4 * n) → ℝ,
      w ⬝ᵥ ((1 + heightFeedbackMat K) *ᵥ v) = μ * (w ⬝ᵥ v)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x₀ : EuclideanSpace ℝ (Fin (4 * n)),
      B < (|μ| - 1) * |w ⬝ᵥ x₀.ofLp| →
        Tendsto (fun t : ℕ ↦ ‖giDmdFeedbackTraj designs K x₀ u₀ φ₀ inputCtrl t‖)
          atTop atTop := by
  let B : ℝ := ∑ a : Fin (4 * n), |w a| * (
    (∑ j : Fin q, |K a ⟨(j : ℕ), by omega⟩| * Bc) +
    (∑ i : Fin n, |K a ⟨q + 10 * (i : ℕ), by omega⟩| * (|(designs i).initialHeight| + Bu)) +
    (∑ i : Fin n, ∑ r : Fin 10,
      if 3 ≤ (r : ℕ) then |K a ⟨q + 10 * (i : ℕ) + (r : ℕ), by omega⟩| * Real.pi else 0))
  have hB_nn : 0 ≤ B := by
    dsimp only [B]
    refine Finset.sum_nonneg fun a _ ↦ mul_nonneg (abs_nonneg _) (add_nonneg (add_nonneg ?_ ?_) ?_)
    · refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) ?_
      exact le_trans (abs_nonneg _) (hBc 0 j)
    · refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) ?_
      exact add_nonneg (abs_nonneg _) (le_trans (abs_nonneg _) (hBu 0))
    · refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun r _ ↦ ?_
      split_ifs
      · exact mul_nonneg (abs_nonneg _) Real.pi_pos.le
      · exact le_rfl
  refine ⟨B, hB_nn, fun x₀ hx₀ ↦ ?_⟩
  let F : ℕ → EuclideanSpace ℝ (Fin (4 * n)) → EuclideanSpace ℝ (Fin (4 * n)) :=
    fun t x ↦ giDmdFeedbackStep designs K x (u₀ t) (φ₀ t) (inputCtrl t)
  have htraj : ∀ t, giDmdFeedbackTraj designs K x₀ u₀ φ₀ inputCtrl t =
      Nat.rec (motive := fun _ ↦ EuclideanSpace ℝ (Fin (4 * n))) x₀ (fun k acc ↦ F k acc) t :=
    fun t ↦ by
    induction t with
    | zero => rfl
    | succ t ih => simp only [giDmdFeedbackTraj, ih, F]
  simp_rw [htraj]
  refine nonlinear_feedback_blowup F w hw (le_refl 0) hB_nn (by simpa using hμ) ?_ x₀
    (by simpa using hx₀)
  intro t x
  have hwdot : w ⬝ᵥ (F t x).ofLp - μ * (w ⬝ᵥ x.ofLp) =
      w ⬝ᵥ ((F t x).ofLp - ((1 + heightFeedbackMat K) *ᵥ x.ofLp)) := by
    rw [← heig x.ofLp, dotProduct_sub]
  rw [hwdot, zero_mul, zero_add]
  change |∑ a : Fin (4 * n), w a * ((F t x).ofLp a - ((1 + heightFeedbackMat K) *ᵥ x.ofLp) a)| ≤ B
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    (giDmdFeedbackStep_sub_heightFeedback_abs_le designs K hNoAB x (u₀ t) (φ₀ t) (inputCtrl t)
      (hBu t) (hBc t) a)
    (abs_nonneg _)

/-- **Closed-Loop Nonlinear giDMD Boundedness Theorem** (intrawell regime, Section IV):
if `K` predicts the axial displacements `(u₁, …, uₙ)` (rows `a % 4 ≠ 0` vanish), vanishes on `a, b`
columns, has contractive `n × n` height-feedback matrix `‖1 + axialHeightFeedbackMat K‖ < 1`,
and external excitation `(u₀, φ₀, inputCtrl)` is uniformly bounded, then the full nonlinear
feedback trajectory `giDmdFeedbackTraj` remains uniformly bounded for all `t : ℕ`. -/
theorem giDmd_nonlinear_feedback_bounded {n q : ℕ}
    (designs : Fin n → KreslingDesign)
    (K : Matrix (Fin (4 * n)) (Fin (q + 10 * n)) ℝ)
    (hNoAB : ∀ a (i : Fin n),
      K a ⟨q + 10 * (i : ℕ) + 1, by omega⟩ = 0 ∧
      K a ⟨q + 10 * (i : ℕ) + 2, by omega⟩ = 0)
    (hNonAxialZero : ∀ a : Fin (4 * n), (a : ℕ) % 4 ≠ 0 → ∀ k, K a k = 0)
    (u₀ φ₀ : ℕ → ℝ) (inputCtrl : ℕ → EuclideanSpace ℝ (Fin q))
    {Bu Bc : ℝ} (hBu : ∀ t, |u₀ t| ≤ Bu) (hBc : ∀ t j, |inputCtrl t j| ≤ Bc)
    (hContr : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (1 + axialHeightFeedbackMat K)‖ < 1)
    (x₀ : EuclideanSpace ℝ (Fin (4 * n))) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t : ℕ, ‖giDmdFeedbackTraj designs K x₀ u₀ φ₀ inputCtrl t‖ ≤ R := by
  let M : Matrix (Fin n) (Fin n) ℝ := 1 + axialHeightFeedbackMat K
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M
  let axialB : Fin n → ℝ := fun i ↦
    (∑ j : Fin q, |K ⟨4 * (i : ℕ), by omega⟩ ⟨(j : ℕ), by omega⟩| * Bc) +
    (∑ m : Fin n, |K ⟨4 * (i : ℕ), by omega⟩ ⟨q + 10 * (m : ℕ), by omega⟩| *
      (|(designs m).initialHeight| + Bu)) +
    (∑ m : Fin n, ∑ r : Fin 10,
      if 3 ≤ (r : ℕ) then
        |K ⟨4 * (i : ℕ), by omega⟩ ⟨q + 10 * (m : ℕ) + (r : ℕ), by omega⟩| * Real.pi
      else 0)
  let B : ℝ := ‖WithLp.toLp 2 axialB‖
  have hB_nn : 0 ≤ B := norm_nonneg _
  have hT_nn : 0 ≤ ‖T‖ := norm_nonneg _
  have h1T : 0 < 1 - ‖T‖ := sub_pos.mpr hContr
  let uProj : EuclideanSpace ℝ (Fin (4 * n)) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ WithLp.toLp 2 fun i : Fin n ↦ x ⟨4 * (i : ℕ), by omega⟩
  let Ru : ℝ := max ‖uProj x₀‖ (B / (1 - ‖T‖))
  have hRu_nn : 0 ≤ Ru := le_trans (norm_nonneg _) (le_max_left _ _)
  have hstep_axial : ∀ s : ℕ,
      let traj := giDmdFeedbackTraj designs K x₀ u₀ φ₀ inputCtrl
      ‖uProj (traj (s + 1))‖ ≤ ‖T‖ * ‖uProj (traj s)‖ + B := by
    intro s traj
    set xs := traj s
    set xnext := traj (s + 1)
    have hsplit : uProj xnext = T (uProj xs) + (uProj xnext - T (uProj xs)) := by abel
    have hrem : ‖uProj xnext - T (uProj xs)‖ ≤ B := by
      rw [← sq_le_sq₀ (norm_nonneg _) hB_nn, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi : (i : ℕ) < n := i.isLt
      have hT_eq : (T (uProj xs)) i =
          ((1 + heightFeedbackMat K) *ᵥ xs.ofLp) ⟨4 * (i : ℕ), by omega⟩ := by
        change (M *ᵥ (uProj xs).ofLp) i = _
        rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, Matrix.add_mulVec,
          Matrix.one_mulVec, Pi.add_apply]
        congr 1
        rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
        have h4 : ∀ b : Fin (4 * n), b.val % 4 ≠ 0 →
            heightFeedbackMat K ⟨4 * (i : ℕ), by omega⟩ b * xs b = 0 := fun b hb ↦ by
          simp [heightFeedbackMat, hb]
        let heqv : (Finset.univ.filter fun b : Fin (4 * n) ↦ b.val % 4 = 0) ≃ Fin n :=
          { toFun := fun ⟨b, _⟩ ↦ ⟨b.val / 4, Nat.div_lt_of_lt_mul (by omega)⟩
            invFun := fun j ↦ ⟨⟨4 * j.val, by have := j.isLt; omega⟩, by simp⟩
            left_inv := fun ⟨b, hb⟩ ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
              ext; simp; omega
            right_inv := fun j ↦ by ext; simp }
        symm
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun b : Fin (4 * n) ↦ (b : ℕ) % 4 = 0)]
        have hzero : (∑ b ∈ Finset.univ.filter fun b : Fin (4 * n) ↦ ¬ (b : ℕ) % 4 = 0,
            heightFeedbackMat K ⟨4 * (i : ℕ), by omega⟩ b * xs b) = 0 :=
          Finset.sum_eq_zero fun b hb ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
            exact h4 b hb
        rw [hzero, add_zero, ← Finset.sum_coe_sort]
        refine Fintype.sum_equiv heqv
          (fun b : {x : Fin (4 * n) // x ∈ Finset.univ.filter fun b : Fin (4 * n) ↦ b.val % 4 = 0} ↦
            heightFeedbackMat K ⟨4 * (i : ℕ), by omega⟩ b.1 * xs b.1)
          (fun j : Fin n ↦ axialHeightFeedbackMat K i j * (uProj xs) j)
          fun ⟨b, hb⟩ ↦ ?_
        have hb' : b.val % 4 = 0 := (Finset.mem_filter.mp hb).2
        have hb_eq : b = ⟨4 * ((heqv ⟨b, hb⟩ : Fin n) : ℕ), by
            have := (heqv ⟨b, hb⟩).isLt; omega⟩ := by
          ext; simp only [heqv, Equiv.coe_fn_mk]; omega
        dsimp only [axialHeightFeedbackMat, Matrix.of_apply, uProj, WithLp.ofLp_toLp]
        conv_lhs => rw [hb_eq]
      have hcoord : |(uProj xnext - T (uProj xs)) i| ≤ axialB i := by
        rw [PiLp.sub_apply, hT_eq]
        exact giDmdFeedbackStep_sub_heightFeedback_abs_le designs K hNoAB xs (u₀ s) (φ₀ s)
          (inputCtrl s) (hBu s) (hBc s) ⟨4 * (i : ℕ), by omega⟩
      simpa only [Real.norm_eq_abs, WithLp.ofLp_toLp, sq_abs] using
        pow_le_pow_left₀ (abs_nonneg _) hcoord 2
    calc ‖uProj xnext‖ = ‖T (uProj xs) + (uProj xnext - T (uProj xs))‖ := congrArg norm hsplit
      _ ≤ ‖T (uProj xs)‖ + ‖uProj xnext - T (uProj xs)‖ := norm_add_le _ _
      _ ≤ ‖T‖ * ‖uProj xs‖ + B := add_le_add (T.le_opNorm _) hrem
  have hu_bound : ∀ t : ℕ,
      ‖uProj (giDmdFeedbackTraj designs K x₀ u₀ φ₀ inputCtrl t)‖ ≤ Ru := by
    intro t
    induction t with
    | zero => exact le_max_left _ _
    | succ t ih =>
      have hmul : ‖T‖ * ‖uProj (giDmdFeedbackTraj designs K x₀ u₀ φ₀ inputCtrl t)‖ ≤ ‖T‖ * Ru :=
        mul_le_mul_of_nonneg_left ih hT_nn
      have hR : ‖T‖ * Ru + B ≤ Ru := by
        have hB : B ≤ (1 - ‖T‖) * Ru := by
          calc B = (1 - ‖T‖) * (B / (1 - ‖T‖)) := by field_simp [h1T.ne']
            _ ≤ (1 - ‖T‖) * Ru := mul_le_mul_of_nonneg_left (le_max_right _ _) h1T.le
        linarith
      linarith [hstep_axial t, hmul, hR]
  have hnon_axial : ∀ t : ℕ, ∀ a : Fin (4 * n), (a : ℕ) % 4 ≠ 0 →
      giDmdFeedbackTraj designs K x₀ u₀ φ₀ inputCtrl t a = x₀ a := by
    intro t a ha
    induction t with
    | zero => rfl
    | succ t ih =>
      change (giDmdFeedbackStep designs K (giDmdFeedbackTraj designs K x₀ u₀ φ₀ inputCtrl t)
        (u₀ t) (φ₀ t) (inputCtrl t)).ofLp a = x₀ a
      rw [giDmdFeedbackStep_apply]
      simp [hNonAxialZero a ha, ih]
  let R : ℝ := Real.sqrt (Ru ^ 2 + ‖x₀‖ ^ 2)
  refine ⟨R, Real.sqrt_nonneg _, fun t ↦ ?_⟩
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  set xt := giDmdFeedbackTraj designs K x₀ u₀ φ₀ inputCtrl t
  have hsplit_sum : (∑ a : Fin (4 * n), ‖xt a‖ ^ 2) =
      (∑ a ∈ Finset.univ.filter fun a : Fin (4 * n) ↦ (a : ℕ) % 4 = 0, ‖xt a‖ ^ 2) +
        (∑ a ∈ Finset.univ.filter fun a : Fin (4 * n) ↦ (a : ℕ) % 4 ≠ 0, ‖xt a‖ ^ 2) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun a : Fin (4 * n) ↦ (a : ℕ) % 4 = 0) (fun a ↦ ‖xt a‖ ^ 2)).symm
  rw [hsplit_sum]
  refine add_le_add ?_ ?_
  · let heqv : (Finset.univ.filter fun a : Fin (4 * n) ↦ a.val % 4 = 0) ≃ Fin n :=
      { toFun := fun ⟨a, _⟩ ↦ ⟨a.val / 4, Nat.div_lt_of_lt_mul (by omega)⟩
        invFun := fun i ↦ ⟨⟨4 * i.val, by have := i.isLt; omega⟩, by simp⟩
        left_inv := fun ⟨a, ha⟩ ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
          ext; simp; omega
        right_inv := fun i ↦ by ext; simp }
    have hsum_u : (∑ a ∈ Finset.univ.filter fun a : Fin (4 * n) ↦ (a : ℕ) % 4 = 0, ‖xt a‖ ^ 2) =
        ‖uProj xt‖ ^ 2 := by
      rw [← Finset.sum_coe_sort, EuclideanSpace.norm_sq_eq]
      refine Fintype.sum_equiv heqv _ (fun i ↦ ‖(uProj xt) i‖ ^ 2) fun ⟨a, ha⟩ ↦ ?_
      have ha' : a.val % 4 = 0 := (Finset.mem_filter.mp ha).2
      have ha_eq : a = ⟨4 * (a.val / 4), by omega⟩ := by ext; simp; omega
      dsimp only [uProj, heqv, Equiv.coe_fn_mk, WithLp.ofLp_toLp]
      conv_lhs => rw [ha_eq]
    rw [hsum_u]
    exact pow_le_pow_left₀ (norm_nonneg _) (hu_bound t) 2
  · rw [EuclideanSpace.norm_sq_eq]
    refine (Finset.sum_le_sum fun a ha ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ sq_nonneg _)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rw [hnon_axial t a ha]

/-! #### Dual Kresling Origami Instantiations (Section IV, 15 Hz Interwell vs. 5 Hz Intrawell) -/

/-- Dual Kresling origami design pair (`θ₀ = -70°` left cell and `θ₀ = +70°` right cell,
`h₀ = 50 mm`, `R = 36 mm`, Section IV and Appendix A). -/
noncomputable def dualOrigamiDesigns : Fin 2 → KreslingDesign :=
  ![dualCellDesign.mirror, dualCellDesign]

/-- Concrete learned feedback matrix `K_interwell : Matrix (Fin 8) (Fin 22) ℝ` for the dual
origami structure (`2` cells, `2` external inputs `(u₀, u̇₀)`, `20` geometric features), coupling
input control, cell heights (`h₁, h₂`), folding angles (`Ψ₁, Ψ₂`), and crease angles
(`sin α`, `cos α`) with an unstable interwell height-difference gain (`μ = 2 > 1`). -/
noncomputable def dualOrigamiInterwellK : Matrix (Fin 8) (Fin 22) ℝ :=
  Matrix.of fun a k ↦
    if a = 0 then
      if k = 0 then 1 / 10 else if k = 2 then 1 else if k = 12 then -1 else if k = 5 then 1 / 5
      else 0
    else if a = 4 then
      if k = 2 then 1 else if k = 18 then 1 / 5 else 0
    else 0

/-- **Dual Kresling Origami Interwell Blow-Up (15 Hz, Section IV)**: under `15 Hz` harmonic
shaker excitation `u₀(t) = (5 / 1000) sin(2π · 15 · t / 240)` (`240` fps from Appendix A), the
**full nonlinear** closed-loop giDMD feedback recursion `giDmdFeedbackTraj` with
`dualOrigamiInterwellK` blows up to `∞` from sufficiently large interwell separation `(u₁ - u₂)`. -/
theorem dualOrigami_interwell_giDmd_blowup :
    let u₀ : ℕ → ℝ := fun t ↦ (5 / 1000) * Real.sin (2 * Real.pi * 15 * ((t : ℝ) / 240))
    let ctrl : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      WithLp.toLp 2 ![u₀ t, (2 * Real.pi * 15) * (5 / 1000) *
        Real.cos (2 * Real.pi * 15 * ((t : ℝ) / 240))]
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x₀ : EuclideanSpace ℝ (Fin 8),
      B < |x₀ 0 - x₀ 4| →
        Tendsto (fun t : ℕ ↦
          ‖giDmdFeedbackTraj dualOrigamiDesigns dualOrigamiInterwellK x₀ u₀ (fun _ ↦ 0) ctrl t‖)
          atTop atTop := by
  intro u₀ ctrl
  have hNoAB : ∀ a (i : Fin 2),
      dualOrigamiInterwellK a ⟨2 + 10 * (i : ℕ) + 1, by omega⟩ = 0 ∧
      dualOrigamiInterwellK a ⟨2 + 10 * (i : ℕ) + 2, by omega⟩ = 0 := fun a i ↦ by
    fin_cases a <;> fin_cases i <;> simp [dualOrigamiInterwellK]
  have hBu : ∀ t, |u₀ t| ≤ 5 / 1000 := fun t ↦ by
    dsimp [u₀]; rw [abs_mul, abs_of_pos (by norm_num)]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by norm_num : (0 : ℝ) ≤ 5 / 1000)
  have hBc : ∀ t j, |ctrl t j| ≤ 1 := fun t j ↦ by
    fin_cases j
    · exact (hBu t).trans (by norm_num)
    · change |2 * Real.pi * 15 * (5 / 1000) *
          Real.cos (2 * Real.pi * 15 * ((t : ℝ) / 240))| ≤ 1
      rw [abs_mul, abs_of_pos (by positivity)]
      have hle : 2 * Real.pi * 15 * (5 / 1000) *
          |Real.cos (2 * Real.pi * 15 * ((t : ℝ) / 240))| ≤
          2 * 4 * 15 * (5 / 1000) * 1 := by
        have hpi : Real.pi ≤ 4 := by linarith [Real.pi_lt_four]
        gcongr
        exact Real.abs_cos_le_one _
      linarith
  let w : Fin 8 → ℝ := ![1, 0, 0, 0, -1, 0, 0, 0]
  have hw : w ≠ 0 := fun h ↦ by
    have := congrFun h 0; simp [w] at this
  have heig : ∀ v : Fin 8 → ℝ,
      w ⬝ᵥ ((1 + heightFeedbackMat (n := 2) (q := 2) dualOrigamiInterwellK) *ᵥ v) =
        2 * (w ⬝ᵥ v) := by
    intro v
    have hv := heightFeedbackMat_mulVec_eq (n := 2) (q := 2) dualOrigamiInterwellK (WithLp.toLp 2 v)
    have hv0 := hv 0
    have hv4 := hv 4
    have hk02 : dualOrigamiInterwellK 0 2 = 1 := by simp [dualOrigamiInterwellK]
    have hk012 : dualOrigamiInterwellK 0 12 = -1 := by simp [dualOrigamiInterwellK]
    have hk42 : dualOrigamiInterwellK 4 2 = 1 := by simp [dualOrigamiInterwellK]
    have hk412 : dualOrigamiInterwellK 4 12 = 0 := by simp [dualOrigamiInterwellK]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, mul_zero, mul_one, add_zero,
      ↓reduceDIte, one_ne_zero, Nat.sub_self] at hv0 hv4
    change (heightFeedbackMat (n := 2) (q := 2) dualOrigamiInterwellK *ᵥ v) 0 =
        dualOrigamiInterwellK 0 2 * v 0 +
          dualOrigamiInterwellK 0 12 * -(v 0 - v 4) at hv0
    change (heightFeedbackMat (n := 2) (q := 2) dualOrigamiInterwellK *ᵥ v) 4 =
        dualOrigamiInterwellK 4 2 * v 0 +
          dualOrigamiInterwellK 4 12 * -(v 0 - v 4) at hv4
    rw [hk02, hk012] at hv0
    rw [hk42, hk412] at hv4
    rw [Matrix.add_mulVec, Matrix.one_mulVec]
    simp only [w, dotProduct, Fin.sum_univ_eight, Pi.add_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    rw [hv0, hv4]
    ring
  obtain ⟨B, hB_nn, hblow⟩ := giDmd_nonlinear_feedback_blowup dualOrigamiDesigns
    dualOrigamiInterwellK hNoAB u₀ (fun _ ↦ 0) ctrl hBu hBc w hw (by norm_num : (1 : ℝ) < |2|) heig
  refine ⟨B, hB_nn, fun x₀ hx₀ ↦ hblow x₀ ?_⟩
  have hw_eq : w ⬝ᵥ x₀.ofLp = x₀ 0 - x₀ 4 := by
    simp [w, dotProduct, Fin.sum_univ_eight]; ring
  rw [hw_eq, show |(2 : ℝ)| - 1 = 1 by norm_num, one_mul]
  exact hx₀

/-- Concrete contractive learned matrix `dualOrigamiIntrawellK : Matrix (Fin 8) (Fin 22) ℝ` for
`5 Hz` intrawell periodic motion, coupling input control, cell heights `h₁, h₂`, folding angles
`Ψ₁, Ψ₂`, and `cos α` so that `1 + axialHeightFeedbackMat K = (1 / 2) • I` contracts at rate
`1 / 2`. -/
noncomputable def dualOrigamiIntrawellK : Matrix (Fin 8) (Fin 22) ℝ :=
  Matrix.of fun a k ↦
    if a = 0 then
      if k = 0 then 1 / 10 else if k = 2 then -(1 / 2) else if k = 5 then 1 / 20 else 0
    else if a = 4 then
      if k = 2 then -(1 / 2) else if k = 12 then -(1 / 2) else if k = 19 then 1 / 20 else 0
    else 0

/-- **Dual Kresling Origami Intrawell Boundedness (5 Hz, Section IV)**: under `5 Hz` harmonic
shaker excitation, the **full nonlinear** `geomParamVec` feedback trajectory with
`dualOrigamiIntrawellK` remains unconditionally uniformly bounded for all `t : ℕ`
(`∃ R, ∀ t, ‖x_t‖ ≤ R`). -/
theorem dualOrigami_intrawell_giDmd_bounded :
    let u₀ : ℕ → ℝ := fun t ↦ (5 / 1000) * Real.sin (2 * Real.pi * 5 * ((t : ℝ) / 240))
    let ctrl : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      WithLp.toLp 2 ![u₀ t, (2 * Real.pi * 5) * (5 / 1000) *
        Real.cos (2 * Real.pi * 5 * ((t : ℝ) / 240))]
    ∀ x₀ : EuclideanSpace ℝ (Fin 8),
      ∃ R : ℝ, 0 ≤ R ∧ ∀ t : ℕ,
        ‖giDmdFeedbackTraj dualOrigamiDesigns dualOrigamiIntrawellK x₀ u₀ (fun _ ↦ 0) ctrl t‖ ≤
          R := by
  intro u₀ ctrl x₀
  have hNoAB : ∀ a (i : Fin 2),
      dualOrigamiIntrawellK a ⟨2 + 10 * (i : ℕ) + 1, by omega⟩ = 0 ∧
      dualOrigamiIntrawellK a ⟨2 + 10 * (i : ℕ) + 2, by omega⟩ = 0 := fun a i ↦ by
    fin_cases a <;> fin_cases i <;> simp [dualOrigamiIntrawellK]
  have hNonAxial : ∀ a : Fin 8, (a : ℕ) % 4 ≠ 0 → ∀ k, dualOrigamiIntrawellK a k = 0 := by
    intro a ha k
    fin_cases a <;> simp_all [dualOrigamiIntrawellK]
  have hBu : ∀ t, |u₀ t| ≤ 5 / 1000 := fun t ↦ by
    dsimp [u₀]; rw [abs_mul, abs_of_pos (by norm_num)]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by norm_num : (0 : ℝ) ≤ 5 / 1000)
  have hBc : ∀ t j, |ctrl t j| ≤ 1 := fun t j ↦ by
    fin_cases j
    · exact (hBu t).trans (by norm_num)
    · change |2 * Real.pi * 5 * (5 / 1000) *
          Real.cos (2 * Real.pi * 5 * ((t : ℝ) / 240))| ≤ 1
      rw [abs_mul, abs_of_pos (by positivity)]
      have hle : 2 * Real.pi * 5 * (5 / 1000) *
          |Real.cos (2 * Real.pi * 5 * ((t : ℝ) / 240))| ≤
          2 * 4 * 5 * (5 / 1000) * 1 := by
        have hpi : Real.pi ≤ 4 := by linarith [Real.pi_lt_four]
        gcongr
        exact Real.abs_cos_le_one _
      linarith
  have hM_eq : (1 + axialHeightFeedbackMat dualOrigamiIntrawellK) =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [axialHeightFeedbackMat, heightFeedbackMat, dualOrigamiIntrawellK] <;> norm_num
  have hContr : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
      (1 + axialHeightFeedbackMat dualOrigamiIntrawellK)‖ < 1 := by
    rw [hM_eq, map_smul, map_one, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have h1 : ‖(1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ ≤ 1 :=
      ContinuousLinearMap.norm_id_le
    linarith
  exact giDmd_nonlinear_feedback_bounded dualOrigamiDesigns dualOrigamiIntrawellK hNoAB
    hNonAxial u₀ (fun _ ↦ 0) ctrl hBu hBc hContr x₀

end NonlinearFeedback

end Papers.arxiv_2303_04323

end
