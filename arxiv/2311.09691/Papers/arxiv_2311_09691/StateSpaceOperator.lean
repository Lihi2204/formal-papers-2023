module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Kalosha, Yevgeniia Yevgenieva,
   Alexander Zuyev, "Partial Stabilization of an Orbiting Satellite Model with a Flexible
   Attachment", arXiv:2311.09691, https://arxiv.org/abs/2311.09691v1, DOI:
   https://doi.org/10.1007/s10958-025-07875-1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PartialStability
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2311_09691.BeamEquations

/-!
# Infinite-Dimensional State Hilbert Space and Closed-Loop Operator

Hilbert space formulation $X = H^2_{\mathrm{cl}}(0, \ell) \times L^2(0, \ell) \times
H^2_{\mathrm{cl}}(0, \ell) \times L^2(0, \ell) \times \mathbb{R}^3 \times \mathbb{R}^3 \times
\mathbb{R}$ equipped with the energy-inertia-quaternion weighted inner product
$\langle \cdot, \cdot \rangle_X$, completeness proof via the Volterra isomorphism
`Sobolev.clampedH2EquivLp`, dense cantilever-clamped operator domain $D(F) \subset X$,
nonlinear closed-loop operator $F : D(F) \to X$, equivalence of rows 2 and 4 with the truncated
beam equations under closed-loop Euler torques, abstract Cauchy problem $\dot{\bm{\xi}} =
F\bm{\xi}$, and orbital equilibrium
$\hat{\bm{\xi}} = (0, 0, 0, 0, -\omega_0, 0, 0, 0, 0, 0, 1)^T \in D(F)$.

## Main declarations

* `Papers.arxiv_2311_09691.SatelliteState`: state Hilbert space $X$ with
  `NormedAddCommGroup`, `InnerProductSpace ℝ`, and `CompleteSpace` instances.
* `Papers.arxiv_2311_09691.SatelliteState.inner_eq`,
  `Papers.arxiv_2311_09691.SatelliteState.norm_sq_eq`: explicit weighted inner-product and
  squared-norm expansions matching Section 4 of the paper.
* `Papers.arxiv_2311_09691.DomainFElement`, `Papers.arxiv_2311_09691.DomainFElement.toState`,
  `Papers.arxiv_2311_09691.InDomainF`, `Papers.arxiv_2311_09691.dense_inDomainF`:
  operator domain $D(F)$ built from `Sobolev.cantileverH4Submodule` and
  `Sobolev.clampedH2Submodule`, injective canonical embedding into $X$, and density in $X$.
* `Papers.arxiv_2311_09691.closedLoopOp`,
  `Papers.arxiv_2311_09691.closedLoopOp_v₁_eq_truncatedBeamAccRHS₁`,
  `Papers.arxiv_2311_09691.closedLoopOp_v₂_eq_truncatedBeamAccRHS₂`:
  closed-loop operator $F : D(F) \to X$ and exact equivalence with the coupled PDE-ODE system.
* `Papers.arxiv_2311_09691.equilibriumDomainF`, `Papers.arxiv_2311_09691.equilibriumState`,
  `Papers.arxiv_2311_09691.closedLoopOp_equilibrium`,
  `Papers.arxiv_2311_09691.isUnitAttitude_equilibrium`,
  `Papers.arxiv_2311_09691.closedLoopVectorField`,
  `Papers.arxiv_2311_09691.IsClosedLoopClassicalTrajectory`,
  `Papers.arxiv_2311_09691.IsClosedLoopWellPosed`,
  `Papers.arxiv_2311_09691.equilibrium_isClosedLoopClassicalTrajectory`:
  orbital equilibrium $\hat{\bm{\xi}} \in D(F)$, proof that $F(\hat{\bm{\xi}}) = 0$, abstract
  closed-loop trajectory predicate, well-posedness predicate (Assumption A1), and global forward
  equilibrium trajectory witness.

## Source correspondence

* `satellite.tex` (`arXiv:2311.09691v1`):
  * Section `\ref{sec_abstract}`, Abstract representation of the closed-loop system
    (definition of $X$, $\langle\cdot,\cdot\rangle_X$, , $F$, $D(F)$):
    `Papers.arxiv_2311_09691.SatelliteState`,
    `Papers.arxiv_2311_09691.SatelliteState.inner_eq`,
    `Papers.arxiv_2311_09691.SatelliteState.norm_sq_eq`,
    `Papers.arxiv_2311_09691.DomainFElement`,
    `Papers.arxiv_2311_09691.dense_inDomainF`,
    `Papers.arxiv_2311_09691.closedLoopOp`,
    `Papers.arxiv_2311_09691.IsClosedLoopClassicalTrajectory`.
  * Section `\ref{sec_thm}`, Equilibrium `\eqref{equil}` and Assumption A1:
    `Papers.arxiv_2311_09691.equilibriumDomainF`,
    `Papers.arxiv_2311_09691.equilibriumState`,
    `Papers.arxiv_2311_09691.closedLoopOp_equilibrium`,
    `Papers.arxiv_2311_09691.IsClosedLoopWellPosed`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Sobolev TauCeti TopologicalSpace
open scoped InnerProductSpace ContDiff Distributions Topology

namespace Papers.arxiv_2311_09691

/-! ### 1. State Hilbert space `X` with weighted energy-inertia-quaternion inner product -/

/-- State tuple `ξ = (w₁, v₁, w₂, v₂, ω, q, q₄)^T` in the infinite-dimensional Hilbert space
`X = H^2_cl(0, ℓ) × L^2(0, ℓ) × H^2_cl(0, ℓ) × L^2(0, ℓ) × ℝ³ × ℝ³ × ℝ`. -/
@[ext]
structure SatelliteState (P : SatelliteParams) (hP : P.IsPhysical) where
  /-- First transverse beam deflection `w₁ ∈ H^2_cl(0, ℓ)`. -/
  w₁ : clampedH2Submodule hP.ℓ_pos
  /-- First transverse beam velocity `v₁ ∈ L^2(0, ℓ)`. -/
  v₁ : Lp ℝ 2 (volume.restrict (Ioo 0 P.ℓ))
  /-- Second transverse beam deflection `w₂ ∈ H^2_cl(0, ℓ)`. -/
  w₂ : clampedH2Submodule hP.ℓ_pos
  /-- Second transverse beam velocity `v₂ ∈ L^2(0, ℓ)`. -/
  v₂ : Lp ℝ 2 (volume.restrict (Ioo 0 P.ℓ))
  /-- Body-frame angular velocity `ω = (ω₁, ω₂, ω₃)^T ∈ ℝ³`. -/
  omega : EuclideanSpace ℝ (Fin 3)
  /-- Vector part `q = (q₁, q₂, q₃)^T ∈ ℝ³` of the attitude quaternion. -/
  q : EuclideanSpace ℝ (Fin 3)
  /-- Scalar part `q₄ ∈ ℝ` of the attitude quaternion. -/
  q4 : ℝ

namespace SatelliteState

section LinearStructure

variable {P : SatelliteParams} {hP : P.IsPhysical}

/-- Zero element of `SatelliteState P hP`. -/
instance instZero : Zero (SatelliteState P hP) where
  zero := ⟨0, 0, 0, 0, 0, 0, 0⟩

/-- Componentwise addition on `SatelliteState P hP`. -/
instance instAdd : Add (SatelliteState P hP) where
  add ξ η := ⟨ξ.w₁ + η.w₁, ξ.v₁ + η.v₁, ξ.w₂ + η.w₂, ξ.v₂ + η.v₂,
    ξ.omega + η.omega, ξ.q + η.q, ξ.q4 + η.q4⟩

/-- Componentwise negation on `SatelliteState P hP`. -/
instance instNeg : Neg (SatelliteState P hP) where
  neg ξ := ⟨-ξ.w₁, -ξ.v₁, -ξ.w₂, -ξ.v₂, -ξ.omega, -ξ.q, -ξ.q4⟩

/-- Componentwise subtraction on `SatelliteState P hP`. -/
instance instSub : Sub (SatelliteState P hP) where
  sub ξ η := ⟨ξ.w₁ - η.w₁, ξ.v₁ - η.v₁, ξ.w₂ - η.w₂, ξ.v₂ - η.v₂,
    ξ.omega - η.omega, ξ.q - η.q, ξ.q4 - η.q4⟩

/-- Real scalar multiplication on `SatelliteState P hP`. -/
instance instSMul : SMul ℝ (SatelliteState P hP) where
  smul c ξ := ⟨c • ξ.w₁, c • ξ.v₁, c • ξ.w₂, c • ξ.v₂, c • ξ.omega, c • ξ.q, c • ξ.q4⟩

@[simp] theorem zero_w₁ : (0 : SatelliteState P hP).w₁ = 0 := by rfl
@[simp] theorem zero_v₁ : (0 : SatelliteState P hP).v₁ = 0 := by rfl
@[simp] theorem zero_w₂ : (0 : SatelliteState P hP).w₂ = 0 := by rfl
@[simp] theorem zero_v₂ : (0 : SatelliteState P hP).v₂ = 0 := by rfl
@[simp] theorem zero_omega : (0 : SatelliteState P hP).omega = 0 := by rfl
@[simp] theorem zero_q : (0 : SatelliteState P hP).q = 0 := by rfl
@[simp] theorem zero_q4 : (0 : SatelliteState P hP).q4 = 0 := by rfl

@[simp] theorem add_w₁ (ξ η : SatelliteState P hP) : (ξ + η).w₁ = ξ.w₁ + η.w₁ := by rfl
@[simp] theorem add_v₁ (ξ η : SatelliteState P hP) : (ξ + η).v₁ = ξ.v₁ + η.v₁ := by rfl
@[simp] theorem add_w₂ (ξ η : SatelliteState P hP) : (ξ + η).w₂ = ξ.w₂ + η.w₂ := by rfl
@[simp] theorem add_v₂ (ξ η : SatelliteState P hP) : (ξ + η).v₂ = ξ.v₂ + η.v₂ := by rfl
@[simp] theorem add_omega (ξ η : SatelliteState P hP) : (ξ + η).omega = ξ.omega + η.omega := by rfl
@[simp] theorem add_q (ξ η : SatelliteState P hP) : (ξ + η).q = ξ.q + η.q := by rfl
@[simp] theorem add_q4 (ξ η : SatelliteState P hP) : (ξ + η).q4 = ξ.q4 + η.q4 := by rfl

@[simp] theorem neg_w₁ (ξ : SatelliteState P hP) : (-ξ).w₁ = -ξ.w₁ := by rfl
@[simp] theorem neg_v₁ (ξ : SatelliteState P hP) : (-ξ).v₁ = -ξ.v₁ := by rfl
@[simp] theorem neg_w₂ (ξ : SatelliteState P hP) : (-ξ).w₂ = -ξ.w₂ := by rfl
@[simp] theorem neg_v₂ (ξ : SatelliteState P hP) : (-ξ).v₂ = -ξ.v₂ := by rfl
@[simp] theorem neg_omega (ξ : SatelliteState P hP) : (-ξ).omega = -ξ.omega := by rfl
@[simp] theorem neg_q (ξ : SatelliteState P hP) : (-ξ).q = -ξ.q := by rfl
@[simp] theorem neg_q4 (ξ : SatelliteState P hP) : (-ξ).q4 = -ξ.q4 := by rfl

@[simp] theorem sub_w₁ (ξ η : SatelliteState P hP) : (ξ - η).w₁ = ξ.w₁ - η.w₁ := by rfl
@[simp] theorem sub_v₁ (ξ η : SatelliteState P hP) : (ξ - η).v₁ = ξ.v₁ - η.v₁ := by rfl
@[simp] theorem sub_w₂ (ξ η : SatelliteState P hP) : (ξ - η).w₂ = ξ.w₂ - η.w₂ := by rfl
@[simp] theorem sub_v₂ (ξ η : SatelliteState P hP) : (ξ - η).v₂ = ξ.v₂ - η.v₂ := by rfl
@[simp] theorem sub_omega (ξ η : SatelliteState P hP) : (ξ - η).omega = ξ.omega - η.omega := by rfl
@[simp] theorem sub_q (ξ η : SatelliteState P hP) : (ξ - η).q = ξ.q - η.q := by rfl
@[simp] theorem sub_q4 (ξ η : SatelliteState P hP) : (ξ - η).q4 = ξ.q4 - η.q4 := by rfl

@[simp] theorem smul_w₁ (c : ℝ) (ξ : SatelliteState P hP) : (c • ξ).w₁ = c • ξ.w₁ := by rfl
@[simp] theorem smul_v₁ (c : ℝ) (ξ : SatelliteState P hP) : (c • ξ).v₁ = c • ξ.v₁ := by rfl
@[simp] theorem smul_w₂ (c : ℝ) (ξ : SatelliteState P hP) : (c • ξ).w₂ = c • ξ.w₂ := by rfl
@[simp] theorem smul_v₂ (c : ℝ) (ξ : SatelliteState P hP) : (c • ξ).v₂ = c • ξ.v₂ := by rfl
@[simp] theorem smul_omega (c : ℝ) (ξ : SatelliteState P hP) : (c • ξ).omega = c • ξ.omega := by rfl
@[simp] theorem smul_q (c : ℝ) (ξ : SatelliteState P hP) : (c • ξ).q = c • ξ.q := by rfl
@[simp] theorem smul_q4 (c : ℝ) (ξ : SatelliteState P hP) : (c • ξ).q4 = c • ξ.q4 := by rfl

/-- `AddCommGroup` structure on `SatelliteState P hP`. -/
instance instAddCommGroup : AddCommGroup (SatelliteState P hP) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]

/-- Real `Module` structure on `SatelliteState P hP`. -/
instance instModule : Module ℝ (SatelliteState P hP) where
  one_smul a := by ext <;> simp
  mul_smul r s a := by ext <;> simp [mul_smul, mul_assoc]
  smul_zero r := by ext <;> simp
  smul_add r a b := by ext <;> simp [smul_add, mul_add]
  add_smul r s a := by ext <;> simp [add_smul, add_mul]
  zero_smul a := by ext <;> simp

end LinearStructure

/-- Pair of `L^2(0, ℓ)` spaces equipped with the `L^2`-product inner product. -/
abbrev L2BeamPair (P : SatelliteParams) :=
  WithLp 2 (Lp ℝ 2 (volume.restrict (Ioo 0 P.ℓ)) × Lp ℝ 2 (volume.restrict (Ioo 0 P.ℓ)))

/-- Rigid-body and quaternion `ℝ³ × ℝ³ × ℝ` space equipped with the `L^2`-product inner product. -/
abbrev RigidQuatSpace :=
  WithLp 2 (EuclideanSpace ℝ (Fin 3) × WithLp 2 (EuclideanSpace ℝ (Fin 3) × ℝ))

/-- Auxiliary `L^2`-product Hilbert space isometric to `SatelliteState P hP` under the
weighted inner product `⟨·, ·⟩_X`. -/
abbrev WeightedL2Carrier (P : SatelliteParams) :=
  WithLp 2 (L2BeamPair P × WithLp 2 (L2BeamPair P × RigidQuatSpace))

/-- Weighting linear equivalence `SatelliteState P hP ≃ₗ[ℝ] WeightedL2Carrier P` rescaling each
block by the square root of its physical energy/inertia/quaternion weight. -/
def weightedL2LinearEquiv (P : SatelliteParams) (hP : P.IsPhysical) :
    SatelliteState P hP ≃ₗ[ℝ] WeightedL2Carrier P where
  toFun ξ := WithLp.toLp 2
    (WithLp.toLp 2
      (Real.sqrt P.EI • clampedH2EquivLp hP.ℓ_pos ξ.w₁, Real.sqrt P.ρA • ξ.v₁),
     WithLp.toLp 2
       (WithLp.toLp 2
          (Real.sqrt P.EI • clampedH2EquivLp hP.ℓ_pos ξ.w₂, Real.sqrt P.ρA • ξ.v₂),
        WithLp.toLp 2
          (WithLp.toLp 2
            ![Real.sqrt P.I₁ * ξ.omega 0, Real.sqrt P.I₂ * ξ.omega 1, Real.sqrt P.I₃ * ξ.omega 2],
           WithLp.toLp 2 (Real.sqrt P.κ • ξ.q, Real.sqrt P.κ * ξ.q4))))
  invFun z :=
    let p1 := WithLp.ofLp (WithLp.ofLp z).1
    let r1 := WithLp.ofLp (WithLp.ofLp z).2
    let p2 := WithLp.ofLp r1.1
    let rq := WithLp.ofLp r1.2
    let qpair := WithLp.ofLp rq.2
    { w₁ := (clampedH2EquivLp hP.ℓ_pos).symm ((Real.sqrt P.EI)⁻¹ • p1.1)
      v₁ := (Real.sqrt P.ρA)⁻¹ • p1.2
      w₂ := (clampedH2EquivLp hP.ℓ_pos).symm ((Real.sqrt P.EI)⁻¹ • p2.1)
      v₂ := (Real.sqrt P.ρA)⁻¹ • p2.2
      omega := WithLp.toLp 2 ![(Real.sqrt P.I₁)⁻¹ * rq.1 0,
        (Real.sqrt P.I₂)⁻¹ * rq.1 1, (Real.sqrt P.I₃)⁻¹ * rq.1 2]
      q := (Real.sqrt P.κ)⁻¹ • qpair.1
      q4 := (Real.sqrt P.κ)⁻¹ * qpair.2 }
  left_inv ξ := by
    have hEI : Real.sqrt (P.youngModulus * P.areaInertia) ≠ 0 :=
      (Real.sqrt_pos.mpr hP.EI_pos).ne'
    have hρA : Real.sqrt (P.ρ * P.A) ≠ 0 := (Real.sqrt_pos.mpr hP.ρA_pos).ne'
    have hI₁ : Real.sqrt P.I₁ ≠ 0 := (Real.sqrt_pos.mpr hP.I₁_pos).ne'
    have hI₂ : Real.sqrt P.I₂ ≠ 0 := (Real.sqrt_pos.mpr hP.I₂_pos).ne'
    have hI₃ : Real.sqrt P.I₃ ≠ 0 := (Real.sqrt_pos.mpr hP.I₃_pos).ne'
    have hκ : Real.sqrt P.κ ≠ 0 := (Real.sqrt_pos.mpr hP.κ_pos).ne'
    ext
    · simp [smul_smul, inv_mul_cancel₀ hEI]
    · simp [smul_smul, inv_mul_cancel₀ hρA]
    · simp [smul_smul, inv_mul_cancel₀ hEI]
    · simp [smul_smul, inv_mul_cancel₀ hρA]
    · rename_i i
      fin_cases i <;> simp [← mul_assoc, inv_mul_cancel₀ hI₁, inv_mul_cancel₀ hI₂,
        inv_mul_cancel₀ hI₃]
    · simp [smul_smul, inv_mul_cancel₀ hκ]
    · simp [← mul_assoc, inv_mul_cancel₀ hκ]
  right_inv z := by
    have hEI : Real.sqrt (P.youngModulus * P.areaInertia) ≠ 0 :=
      (Real.sqrt_pos.mpr hP.EI_pos).ne'
    have hρA : Real.sqrt (P.ρ * P.A) ≠ 0 := (Real.sqrt_pos.mpr hP.ρA_pos).ne'
    have hI₁ : Real.sqrt P.I₁ ≠ 0 := (Real.sqrt_pos.mpr hP.I₁_pos).ne'
    have hI₂ : Real.sqrt P.I₂ ≠ 0 := (Real.sqrt_pos.mpr hP.I₂_pos).ne'
    have hI₃ : Real.sqrt P.I₃ ≠ 0 := (Real.sqrt_pos.mpr hP.I₃_pos).ne'
    have hκ : Real.sqrt P.κ ≠ 0 := (Real.sqrt_pos.mpr hP.κ_pos).ne'
    rcases z with ⟨⟨a₁, a₂⟩, ⟨⟨a₃, a₄⟩, ⟨a₅, ⟨a₆, a₇⟩⟩⟩⟩
    apply (WithLp.ofLp_injective (p := 2))
    refine Prod.ext
      ((WithLp.ofLp_injective (p := 2)) (Prod.ext
        (by simp [smul_smul, mul_inv_cancel₀ hEI])
        (by simp [smul_smul, mul_inv_cancel₀ hρA])))
      ((WithLp.ofLp_injective (p := 2)) (Prod.ext
        ((WithLp.ofLp_injective (p := 2)) (Prod.ext
          (by simp [smul_smul, mul_inv_cancel₀ hEI])
          (by simp [smul_smul, mul_inv_cancel₀ hρA])))
        ((WithLp.ofLp_injective (p := 2)) (Prod.ext ?_
          ((WithLp.ofLp_injective (p := 2)) (Prod.ext
            (by simp [smul_smul, mul_inv_cancel₀ hκ])
            (by simp [← mul_assoc, mul_inv_cancel₀ hκ])))))))
    ext i
    fin_cases i <;> simp [← mul_assoc, mul_inv_cancel₀ hI₁, mul_inv_cancel₀ hI₂,
      mul_inv_cancel₀ hI₃]
  map_add' ξ η := by
    apply (WithLp.ofLp_injective (p := 2))
    refine Prod.ext
      ((WithLp.ofLp_injective (p := 2)) (Prod.ext (by simp [map_add, smul_add])
        (by simp [smul_add])))
      ((WithLp.ofLp_injective (p := 2)) (Prod.ext
        ((WithLp.ofLp_injective (p := 2)) (Prod.ext (by simp [map_add, smul_add])
          (by simp [smul_add])))
        ((WithLp.ofLp_injective (p := 2)) (Prod.ext ?_
          ((WithLp.ofLp_injective (p := 2)) (Prod.ext (by simp [smul_add])
            (by simp [mul_add])))))))
    ext i
    fin_cases i <;> simp [mul_add]
  map_smul' c ξ := by
    apply (WithLp.ofLp_injective (p := 2))
    refine Prod.ext
      ((WithLp.ofLp_injective (p := 2)) (Prod.ext (by simp [map_smul, smul_smul, mul_comm])
        (by simp [smul_smul, mul_comm])))
      ((WithLp.ofLp_injective (p := 2)) (Prod.ext
        ((WithLp.ofLp_injective (p := 2)) (Prod.ext (by simp [map_smul, smul_smul, mul_comm])
          (by simp [smul_smul, mul_comm])))
        ((WithLp.ofLp_injective (p := 2)) (Prod.ext ?_
          ((WithLp.ofLp_injective (p := 2)) (Prod.ext (by simp [smul_smul, mul_comm])
            (by simp [RingHom.id_apply]; ring)))))))
    ext i
    fin_cases i <;> simp [RingHom.id_apply] <;> ring

/-- Inner-product core induced on `SatelliteState P hP` by `weightedL2LinearEquiv`. -/
@[instance_reducible]
def weightedInnerCore (P : SatelliteParams) (hP : P.IsPhysical) :
    InnerProductSpace.Core ℝ (SatelliteState P hP) where
  inner ξ η := inner ℝ (weightedL2LinearEquiv P hP ξ) (weightedL2LinearEquiv P hP η)
  conj_inner_symm ξ η := inner_conj_symm _ _
  re_inner_nonneg ξ := inner_self_nonneg
  definite ξ h := (weightedL2LinearEquiv P hP).injective (by simpa using inner_self_eq_zero.mp h)
  add_left ξ₁ ξ₂ η := by rw [map_add, inner_add_left]
  smul_left ξ η r := by rw [map_smul, inner_smul_left]

/-- `NormedAddCommGroup` structure on `SatelliteState P hP` induced by `weightedInnerCore P hP`. -/
noncomputable instance instNormedAddCommGroup (P : SatelliteParams) (hP : P.IsPhysical) :
    NormedAddCommGroup (SatelliteState P hP) :=
  (weightedInnerCore P hP).toNormedAddCommGroup

/-- `InnerProductSpace ℝ` structure on `SatelliteState P hP` induced by `weightedInnerCore P hP`. -/
noncomputable instance instInnerProductSpace (P : SatelliteParams) (hP : P.IsPhysical) :
    InnerProductSpace ℝ (SatelliteState P hP) :=
  InnerProductSpace.ofCore (weightedInnerCore P hP).toCore

/-- Linear isometry equivalence between `SatelliteState P hP` and `WeightedL2Carrier P`. -/
def weightedL2LinearIsometryEquiv (P : SatelliteParams) (hP : P.IsPhysical) :
    SatelliteState P hP ≃ₗᵢ[ℝ] WeightedL2Carrier P where
  toLinearEquiv := weightedL2LinearEquiv P hP
  norm_map' ξ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    rfl

/-- Completeness of `SatelliteState P hP` transported from `WeightedL2Carrier P`. -/
instance instCompleteSpace (P : SatelliteParams) (hP : P.IsPhysical) :
    CompleteSpace (SatelliteState P hP) :=
  (weightedL2LinearIsometryEquiv P hP).toIsometryEquiv.completeSpace

private lemma inner_fin3_eq_sum (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
  ring

private lemma weightedL2LinearEquiv_apply {P : SatelliteParams} (hP : P.IsPhysical)
    (ξ : SatelliteState P hP) :
    weightedL2LinearEquiv P hP ξ = WithLp.toLp 2
      (WithLp.toLp 2
        (Real.sqrt P.EI • clampedH2EquivLp hP.ℓ_pos ξ.w₁, Real.sqrt P.ρA • ξ.v₁),
       WithLp.toLp 2
         (WithLp.toLp 2
            (Real.sqrt P.EI • clampedH2EquivLp hP.ℓ_pos ξ.w₂, Real.sqrt P.ρA • ξ.v₂),
          WithLp.toLp 2
            (WithLp.toLp 2
              ![Real.sqrt P.I₁ * ξ.omega 0, Real.sqrt P.I₂ * ξ.omega 1,
                Real.sqrt P.I₃ * ξ.omega 2],
             WithLp.toLp 2 (Real.sqrt P.κ • ξ.q, Real.sqrt P.κ * ξ.q4)))) :=
  rfl

/-- **Weighted inner product formula on `X` (Section 4 of `arXiv:2311.09691v1`):**
`⟨ξ, η⟩_X = ρ A (⟨v₁, v̄₁⟩_{L²} + ⟨v₂, v̄₂⟩_{L²}) + E I (⟨w₁'', w̄₁''⟩_{L²} + ⟨w₂'', w̄₂''⟩_{L²}) +`
`I₁ ω₁ ω̄₁ + I₂ ω₂ ω̄₂ + I₃ ω₃ ω̄₃ + κ (q₁ q̄₁ + q₂ q̄₂ + q₃ q̄₃ + q₄ q̄₄)`. -/
theorem inner_eq {P : SatelliteParams} {hP : P.IsPhysical} (ξ η : SatelliteState P hP) :
    inner ℝ ξ η =
      P.ρA * (inner ℝ ξ.v₁ η.v₁ + inner ℝ ξ.v₂ η.v₂) +
        P.EI * (inner ℝ (secondDerivLp 0 P.ℓ 2 ξ.w₁.1) (secondDerivLp 0 P.ℓ 2 η.w₁.1) +
          inner ℝ (secondDerivLp 0 P.ℓ 2 ξ.w₂.1) (secondDerivLp 0 P.ℓ 2 η.w₂.1)) +
        (P.I₁ * (ξ.omega 0 * η.omega 0) + P.I₂ * (ξ.omega 1 * η.omega 1) +
          P.I₃ * (ξ.omega 2 * η.omega 2)) +
        P.κ * (ξ.q 0 * η.q 0 + ξ.q 1 * η.q 1 + ξ.q 2 * η.q 2 + ξ.q4 * η.q4) := by
  change inner ℝ (weightedL2LinearEquiv P hP ξ) (weightedL2LinearEquiv P hP η) = _
  rw [weightedL2LinearEquiv_apply, weightedL2LinearEquiv_apply]
  simp only [WithLp.prod_inner_apply, inner_smul_left, inner_smul_right,
    RCLike.inner_apply, starRingEnd_apply, star_trivial,
    inner_fin3_eq_sum, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one]
  rw [clampedH2EquivLp_apply, clampedH2EquivLp_apply, clampedH2EquivLp_apply,
    clampedH2EquivLp_apply]
  have hEI : Real.sqrt P.EI * Real.sqrt P.EI = P.EI := Real.mul_self_sqrt hP.EI_pos.le
  have hρA : Real.sqrt P.ρA * Real.sqrt P.ρA = P.ρA := Real.mul_self_sqrt hP.ρA_pos.le
  have hI₁ : Real.sqrt P.I₁ * Real.sqrt P.I₁ = P.I₁ := Real.mul_self_sqrt hP.I₁_pos.le
  have hI₂ : Real.sqrt P.I₂ * Real.sqrt P.I₂ = P.I₂ := Real.mul_self_sqrt hP.I₂_pos.le
  have hI₃ : Real.sqrt P.I₃ * Real.sqrt P.I₃ = P.I₃ := Real.mul_self_sqrt hP.I₃_pos.le
  have hκ : Real.sqrt P.κ * Real.sqrt P.κ = P.κ := Real.mul_self_sqrt hP.κ_pos.le
  calc
    Real.sqrt P.EI * (Real.sqrt P.EI * inner ℝ (secondDerivLp 0 P.ℓ 2 ξ.w₁.1)
          (secondDerivLp 0 P.ℓ 2 η.w₁.1)) +
        Real.sqrt P.ρA * (Real.sqrt P.ρA * inner ℝ ξ.v₁ η.v₁) +
      (Real.sqrt P.EI * (Real.sqrt P.EI * inner ℝ (secondDerivLp 0 P.ℓ 2 ξ.w₂.1)
          (secondDerivLp 0 P.ℓ 2 η.w₂.1)) +
        Real.sqrt P.ρA * (Real.sqrt P.ρA * inner ℝ ξ.v₂ η.v₂) +
        (Real.sqrt P.I₁ * ξ.omega 0 * (Real.sqrt P.I₁ * η.omega 0) +
          Real.sqrt P.I₂ * ξ.omega 1 * (Real.sqrt P.I₂ * η.omega 1) +
          Real.sqrt P.I₃ * ξ.omega 2 * (Real.sqrt P.I₃ * η.omega 2) +
          (Real.sqrt P.κ * (Real.sqrt P.κ * (ξ.q 0 * η.q 0 + ξ.q 1 * η.q 1 + ξ.q 2 * η.q 2)) +
            Real.sqrt P.κ * η.q4 * (Real.sqrt P.κ * ξ.q4))))
      = (Real.sqrt P.ρA * Real.sqrt P.ρA) * (inner ℝ ξ.v₁ η.v₁ + inner ℝ ξ.v₂ η.v₂) +
          (Real.sqrt P.EI * Real.sqrt P.EI) *
            (inner ℝ (secondDerivLp 0 P.ℓ 2 ξ.w₁.1) (secondDerivLp 0 P.ℓ 2 η.w₁.1) +
              inner ℝ (secondDerivLp 0 P.ℓ 2 ξ.w₂.1) (secondDerivLp 0 P.ℓ 2 η.w₂.1)) +
          ((Real.sqrt P.I₁ * Real.sqrt P.I₁) * (ξ.omega 0 * η.omega 0) +
            (Real.sqrt P.I₂ * Real.sqrt P.I₂) * (ξ.omega 1 * η.omega 1) +
            (Real.sqrt P.I₃ * Real.sqrt P.I₃) * (ξ.omega 2 * η.omega 2)) +
          (Real.sqrt P.κ * Real.sqrt P.κ) *
            (ξ.q 0 * η.q 0 + ξ.q 1 * η.q 1 + ξ.q 2 * η.q 2 + ξ.q4 * η.q4) := by ring
    _ = _ := by rw [hρA, hEI, hI₁, hI₂, hI₃, hκ]

/-- **Weighted squared-norm expansion on `X`:**
`‖ξ‖_X² = ρ A (‖v₁‖² + ‖v₂‖²) + E I (‖w₁''‖² + ‖w₂''‖²) +`
`I₁ ω₁² + I₂ ω₂² + I₃ ω₃² + κ (q₁² + q₂² + q₃² + q₄²)`. -/
theorem norm_sq_eq {P : SatelliteParams} {hP : P.IsPhysical} (ξ : SatelliteState P hP) :
    ‖ξ‖ ^ 2 =
      P.ρA * (‖ξ.v₁‖ ^ 2 + ‖ξ.v₂‖ ^ 2) +
        P.EI * (‖secondDerivLp 0 P.ℓ 2 ξ.w₁.1‖ ^ 2 +
          ‖secondDerivLp 0 P.ℓ 2 ξ.w₂.1‖ ^ 2) +
        (P.I₁ * ξ.omega 0 ^ 2 + P.I₂ * ξ.omega 1 ^ 2 + P.I₃ * ξ.omega 2 ^ 2) +
        P.κ * (ξ.q 0 ^ 2 + ξ.q 1 ^ 2 + ξ.q 2 ^ 2 + ξ.q4 ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, inner_eq, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

end SatelliteState

/-! ### 2. Dense operator domain `D(F) ⊂ X` and nonlinear closed-loop operator `F` -/

/-- Element of the dense operator domain
`D(F) = {ξ ∈ X : w_j ∈ H^4_cant(0, ℓ), v_j ∈ H^2_cl(0, ℓ), ω, q ∈ ℝ³, q₄ ∈ ℝ}`. -/
@[ext]
structure DomainFElement (P : SatelliteParams) (hP : P.IsPhysical) where
  /-- First beam deflection `w₁ ∈ H^4_cant(0, ℓ)`. -/
  w₁ : cantileverH4Submodule hP.ℓ_pos
  /-- First beam velocity `v₁ ∈ H^2_cl(0, ℓ)`. -/
  v₁ : clampedH2Submodule hP.ℓ_pos
  /-- Second beam deflection `w₂ ∈ H^4_cant(0, ℓ)`. -/
  w₂ : cantileverH4Submodule hP.ℓ_pos
  /-- Second beam velocity `v₂ ∈ H^2_cl(0, ℓ)`. -/
  v₂ : clampedH2Submodule hP.ℓ_pos
  /-- Body-frame angular velocity `ω ∈ ℝ³`. -/
  omega : EuclideanSpace ℝ (Fin 3)
  /-- Vector part `q ∈ ℝ³` of the attitude quaternion. -/
  q : EuclideanSpace ℝ (Fin 3)
  /-- Scalar part `q₄ ∈ ℝ` of the attitude quaternion. -/
  q4 : ℝ

namespace DomainFElement

/-- Canonical embedding `D(F) → X` forgetting fourth-order and velocity regularity. -/
def toState {P : SatelliteParams} {hP : P.IsPhysical} (d : DomainFElement P hP) :
    SatelliteState P hP where
  w₁ := cantileverToClampedH2L hP.ℓ_pos d.w₁
  v₁ := Wkp.value 2 d.v₁.1
  w₂ := cantileverToClampedH2L hP.ℓ_pos d.w₂
  v₂ := Wkp.value 2 d.v₂.1
  omega := d.omega
  q := d.q
  q4 := d.q4

@[simp] theorem toState_w₁ {P : SatelliteParams} {hP : P.IsPhysical} (d : DomainFElement P hP) :
    d.toState.w₁ = cantileverToClampedH2L hP.ℓ_pos d.w₁ := by rfl

@[simp] theorem toState_v₁ {P : SatelliteParams} {hP : P.IsPhysical} (d : DomainFElement P hP) :
    d.toState.v₁ = Wkp.value 2 d.v₁.1 := by rfl

@[simp] theorem toState_w₂ {P : SatelliteParams} {hP : P.IsPhysical} (d : DomainFElement P hP) :
    d.toState.w₂ = cantileverToClampedH2L hP.ℓ_pos d.w₂ := by rfl

@[simp] theorem toState_v₂ {P : SatelliteParams} {hP : P.IsPhysical} (d : DomainFElement P hP) :
    d.toState.v₂ = Wkp.value 2 d.v₂.1 := by rfl

@[simp] theorem toState_omega {P : SatelliteParams} {hP : P.IsPhysical} (d : DomainFElement P hP) :
    d.toState.omega = d.omega := by rfl

@[simp] theorem toState_q {P : SatelliteParams} {hP : P.IsPhysical} (d : DomainFElement P hP) :
    d.toState.q = d.q := by rfl

@[simp] theorem toState_q4 {P : SatelliteParams} {hP : P.IsPhysical} (d : DomainFElement P hP) :
    d.toState.q4 = d.q4 := by rfl

/-- Injectivity of the canonical embedding `D(F) → X`. -/
theorem toState_injective {P : SatelliteParams} {hP : P.IsPhysical} :
    Function.Injective (toState (P := P) (hP := hP)) := by
  intro d₁ d₂ h
  have hw₁ : d₁.w₁ = d₂.w₁ :=
    cantileverToClampedH2L_injective hP.ℓ_pos (congrArg SatelliteState.w₁ h)
  have hw₂ : d₁.w₂ = d₂.w₂ :=
    cantileverToClampedH2L_injective hP.ℓ_pos (congrArg SatelliteState.w₂ h)
  have hv₁ : d₁.v₁ = d₂.v₁ :=
    Subtype.ext (Wkp.ext 2 (congrArg SatelliteState.v₁ h))
  have hv₂ : d₁.v₂ = d₂.v₂ :=
    Subtype.ext (Wkp.ext 2 (congrArg SatelliteState.v₂ h))
  ext
  · exact congrArg Subtype.val hw₁
  · exact congrArg Subtype.val hv₁
  · exact congrArg Subtype.val hw₂
  · exact congrArg Subtype.val hv₂
  · exact congrArg (fun ξ : SatelliteState P hP ↦ ξ.omega _) h
  · exact congrArg (fun ξ : SatelliteState P hP ↦ ξ.q _) h
  · exact congrArg SatelliteState.q4 h

end DomainFElement

/-- Membership predicate `ξ ∈ D(F)` in the state Hilbert space `X`. -/
def InDomainF {P : SatelliteParams} {hP : P.IsPhysical} (ξ : SatelliteState P hP) : Prop :=
  ∃ d : DomainFElement P hP, d.toState = ξ

/-- Equivalence characterizing `InDomainF`. -/
theorem inDomainF_iff {P : SatelliteParams} {hP : P.IsPhysical} (ξ : SatelliteState P hP) :
    InDomainF ξ ↔ ∃ d : DomainFElement P hP, d.toState = ξ := by
  exact Iff.rfl

private lemma denseRange_clampedH2_value {ℓ : ℝ} (hℓ : 0 < ℓ) :
    DenseRange (fun v : clampedH2Submodule hℓ ↦ Wkp.value 2 v.1) := by
  let Ω : Opens ℝ := ⟨Ioo 0 ℓ, isOpen_Ioo⟩
  let S : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) :=
    Submodule.span ℝ (Set.range (fun φ : 𝓓(Ω, ℝ) ↦ testFunctionLp (mu := volume) 2 φ))
  have hdense_lp :
      DenseRange (fun φ : 𝓓(Ω, ℝ) ↦ testFunctionLp (mu := volume) 2 φ) := by
    have hsub_dense : Dense (S : Set (Lp ℝ 2 (volume.restrict (Ioo 0 ℓ)))) := by
      rw [Submodule.dense_iff_topologicalClosure_eq_top,
        Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
      intro f hf; apply Lp.ext
      change ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), (f : ℝ → ℝ) x = (0 : Lp ℝ 2 _) x
      rw [ae_restrict_iff' isOpen_Ioo.measurableSet]
      have h0 := IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero isOpen_Ioo
        (Lp.locallyIntegrableOn f (by simp)) fun g hg hgc hgs ↦ ?_
      · filter_upwards [h0, (ae_restrict_iff' isOpen_Ioo.measurableSet).1
          (Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 ℓ)))] with x hx1 hx2 hmem
        rw [hx1 hmem, hx2 hmem]; simp
      · let phi : 𝓓(Ω, ℝ) := ⟨g, hg, hgc, hgs⟩
        have hinner : inner ℝ (testFunctionLp (mu := volume) 2 phi) f = 0 :=
          hf _ (Submodule.subset_span ⟨phi, rfl⟩)
        rw [L2.inner_def] at hinner
        change (∫ a in Ioo 0 ℓ, (f : ℝ → ℝ) a *
          (testFunctionLp (mu := volume) 2 phi : ℝ → ℝ) a) = 0 at hinner
        have hint_eq : ∫ x, g x • f x ∂volume = ∫ x in Ioo 0 ℓ, g x • f x ∂volume := by
          rw [← integral_indicator isOpen_Ioo.measurableSet]
          congr 1; symm; apply Set.indicator_eq_self.2
          exact (Function.support_smul_subset_left g fun x ↦ f x).trans
            ((Function.support_subset_iff'.2 fun x hx ↦
              image_eq_zero_of_notMem_tsupport (fun hc ↦ hx (hgs hc))).trans (subset_refl _))
        rw [hint_eq]
        have hcongr : ∫ x in Ioo 0 ℓ, (testFunctionLp (mu := volume) 2 phi x) * f x =
            ∫ x in Ioo 0 ℓ, g x • f x := by
          refine setIntegral_congr_ae isOpen_Ioo.measurableSet ?_
          filter_upwards [(ae_restrict_iff' isOpen_Ioo.measurableSet).1
            (testFunctionLp_apply_ae (mu := volume) 2 phi)] with x hx hmem
          rw [hx hmem, smul_eq_mul]; rfl
        rw [← hcongr]; simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using hinner
    have hrange_eq : (S : Set (Lp ℝ 2 (volume.restrict (Ioo 0 ℓ)))) =
        Set.range (fun φ : 𝓓(Ω, ℝ) ↦ testFunctionLp (mu := volume) 2 φ) := by
      refine subset_antisymm ?_ Submodule.subset_span
      intro x hx
      induction hx using Submodule.span_induction with
      | mem _ h => exact h
      | zero =>
          refine ⟨0, Lp.ext ?_⟩
          filter_upwards [testFunctionLp_apply_ae (mu := volume) 2 (0 : 𝓓(Ω, ℝ)),
            Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 ℓ))] with t ht h0
          rw [ht, h0]; simp
      | add _ _ _ _ h1 h2 =>
          rcases h1 with ⟨φ₁, rfl⟩; rcases h2 with ⟨φ₂, rfl⟩
          exact ⟨φ₁ + φ₂, testFunctionLp_add 2 φ₁ φ₂⟩
      | smul c _ _ h1 =>
          rcases h1 with ⟨φ₁, rfl⟩; exact ⟨c • φ₁, testFunctionLp_smul 2 c φ₁⟩
    rw [denseRange_iff_closure_range, ← hrange_eq, ← Submodule.topologicalClosure_coe,
      Submodule.dense_iff_topologicalClosure_eq_top.mp hsub_dense]
    simp
  refine hdense_lp.mono ?_
  rintro _ ⟨φ, rfl⟩
  have h0_not_supp : (0 : ℝ) ∉ tsupport (φ : ℝ → ℝ) := fun h0 ↦ by
    have hmem := φ.tsupport_subset h0
    exact lt_irrefl 0 hmem.1
  have hφ_ev0 : (φ : ℝ → ℝ) =ᶠ[𝓝 0] 0 := by
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds h0_not_supp] with x hx
    exact image_eq_zero_of_notMem_tsupport hx
  obtain ⟨u, h0, h1, _, _, _⟩ :=
    exists_four_of_contDiffOn_Icc (p := 2) hℓ (φ.contDiff.of_le (by simp)).contDiffOn
  let v₀ := lowerOrder4To2L 0 ℓ 2 u
  have ha0 : traceLeft0L hℓ v₀ = 0 := by
    rw [traceLeft0L_apply, h0 ⟨0, left_mem_Icc.2 hℓ.le⟩, iteratedDerivWithin_zero]
    exact hφ_ev0.eq_of_nhds
  have ha1 : traceLeft1L hℓ v₀ = 0 := by
    rw [traceLeft1L_apply, h1 ⟨0, left_mem_Icc.2 hℓ.le⟩,
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hℓ)
        ((φ.contDiff.of_le (by simp)).contDiffAt) (left_mem_Icc.2 hℓ.le),
      iteratedDeriv_one, hφ_ev0.deriv_eq]; simp
  let v : clampedH2Submodule hℓ :=
    ⟨v₀, (mem_clampedH2Submodule_iff (hab := hℓ)).mpr ⟨ha0, ha1⟩⟩
  refine ⟨v, Lp.ext ?_⟩
  have hae := W1p.value_ae_eq_intervalRepresentativeL hℓ (Wkp.lowerOrder 1 v₀)
  have hv_val := congrArg (fun f : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ)) ↦ (f : ℝ → ℝ))
    (Wkp.value_lowerOrder_one v₀)
  rw [hv_val] at hae
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo,
    testFunctionLp_apply_ae (mu := volume) 2 φ] with t ht hmem hφt
  change (Wkp.value 2 v₀ : ℝ → ℝ) t = _
  rw [ht, projIcc_of_mem hℓ.le (Ioo_subset_Icc_self hmem),
    h0 ⟨t, Ioo_subset_Icc_self hmem⟩, iteratedDerivWithin_zero, hφt]

/-- **Density of `D(F)` in `X`:** every state in `X` is a limit of states in `D(F)`. -/
theorem dense_inDomainF (P : SatelliteParams) (hP : P.IsPhysical) :
    Dense {ξ : SatelliteState P hP | InDomainF ξ} := by
  have hcant := denseRange_cantileverToClampedH2L hP.ℓ_pos
  have hv_dense := denseRange_clampedH2_value hP.ℓ_pos
  rw [Metric.dense_iff]
  intro ξ r hr
  set C : ℝ := 2 * P.ρA + 2 * P.EI
  have hC : 0 < C := by dsimp [C]; have := hP.ρA_pos; have := hP.EI_pos; linarith
  set δ : ℝ := r / (Real.sqrt C + 1)
  have hδ : 0 < δ := div_pos hr (by positivity)
  obtain ⟨_, ⟨w₁, rfl⟩, hw₁⟩ :=
    Metric.mem_closure_iff.1 (hcant.closure_range ▸ Set.mem_univ ξ.w₁) δ hδ
  obtain ⟨_, ⟨w₂, rfl⟩, hw₂⟩ :=
    Metric.mem_closure_iff.1 (hcant.closure_range ▸ Set.mem_univ ξ.w₂) δ hδ
  obtain ⟨_, ⟨v₁, rfl⟩, hv₁⟩ :=
    Metric.mem_closure_iff.1 (hv_dense.closure_range ▸ Set.mem_univ ξ.v₁) δ hδ
  obtain ⟨_, ⟨v₂, rfl⟩, hv₂⟩ :=
    Metric.mem_closure_iff.1 (hv_dense.closure_range ▸ Set.mem_univ ξ.v₂) δ hδ
  let d : DomainFElement P hP := ⟨w₁, v₁, w₂, v₂, ξ.omega, ξ.q, ξ.q4⟩
  refine ⟨d.toState, ?_, ⟨d, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hdiff : d.toState - ξ =
      ⟨cantileverToClampedH2L hP.ℓ_pos w₁ - ξ.w₁, Wkp.value 2 v₁.1 - ξ.v₁,
       cantileverToClampedH2L hP.ℓ_pos w₂ - ξ.w₂, Wkp.value 2 v₂.1 - ξ.v₂, 0, 0, 0⟩ := by
    ext <;> simp [d]
  have hsq : ‖d.toState - ξ‖ ^ 2 =
      P.ρA * (‖Wkp.value 2 v₁.1 - ξ.v₁‖ ^ 2 + ‖Wkp.value 2 v₂.1 - ξ.v₂‖ ^ 2) +
        P.EI * (‖secondDerivLp 0 P.ℓ 2
            (cantileverToClampedH2L hP.ℓ_pos w₁ - ξ.w₁).1‖ ^ 2 +
          ‖secondDerivLp 0 P.ℓ 2
            (cantileverToClampedH2L hP.ℓ_pos w₂ - ξ.w₂).1‖ ^ 2) := by
    rw [SatelliteState.norm_sq_eq]
    simp [hdiff]
  have hsec_le : ∀ u : clampedH2Submodule hP.ℓ_pos,
      ‖secondDerivLp 0 P.ℓ 2 u.1‖ ^ 2 ≤ ‖u‖ ^ 2 := fun u ↦ by
    have hpyth := norm_sq_h2_eq_pythagorean 0 P.ℓ u.1
    change ‖secondDerivLp 0 P.ℓ 2 u.1‖ ^ 2 ≤ ‖u.1‖ ^ 2
    nlinarith [sq_nonneg ‖Wkp.value 2 u.1‖,
      sq_nonneg ‖W1p.gradient (Wkp.lowerOrder 1 u.1)‖]
  have hw₁_le : ‖cantileverToClampedH2L hP.ℓ_pos w₁ - ξ.w₁‖ ≤ δ := by
    rw [← dist_eq_norm, dist_comm]; exact hw₁.le
  have hw₂_le : ‖cantileverToClampedH2L hP.ℓ_pos w₂ - ξ.w₂‖ ≤ δ := by
    rw [← dist_eq_norm, dist_comm]; exact hw₂.le
  have hv₁_le : ‖Wkp.value 2 v₁.1 - ξ.v₁‖ ≤ δ := by
    rw [← dist_eq_norm, dist_comm]; exact hv₁.le
  have hv₂_le : ‖Wkp.value 2 v₂.1 - ξ.v₂‖ ≤ δ := by
    rw [← dist_eq_norm, dist_comm]; exact hv₂.le
  have hw₁_lt : ‖secondDerivLp 0 P.ℓ 2 (cantileverToClampedH2L hP.ℓ_pos w₁ - ξ.w₁).1‖ ^ 2 ≤
      δ ^ 2 :=
    (hsec_le _).trans (pow_le_pow_left₀ (norm_nonneg _) hw₁_le 2)
  have hw₂_lt : ‖secondDerivLp 0 P.ℓ 2 (cantileverToClampedH2L hP.ℓ_pos w₂ - ξ.w₂).1‖ ^ 2 ≤
      δ ^ 2 :=
    (hsec_le _).trans (pow_le_pow_left₀ (norm_nonneg _) hw₂_le 2)
  have hv₁_lt : ‖Wkp.value 2 v₁.1 - ξ.v₁‖ ^ 2 ≤ δ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hv₁_le 2
  have hv₂_lt : ‖Wkp.value 2 v₂.1 - ξ.v₂‖ ^ 2 ≤ δ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hv₂_le 2
  have hbound : ‖d.toState - ξ‖ ^ 2 ≤ C * δ ^ 2 := by
    rw [hsq]; dsimp [C]
    simp only [Submodule.coe_sub] at hw₁_lt hw₂_lt
    nlinarith [hP.ρA_pos, hP.EI_pos]
  have hsqrt := Real.sqrt_le_sqrt hbound
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hC.le, Real.sqrt_sq hδ.le] at hsqrt
  refine hsqrt.trans_lt ?_
  dsimp [δ]
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith [Real.sqrt_nonneg C]

/-- **Nonlinear closed-loop state-space operator `F : D(F) → X` (`\eqref{eq:abstr}`, Section 4):**
maps `ξ = (w₁, v₁, w₂, v₂, ω, q, q₄)^T ∈ D(F)` to the 11-component state derivative `F ξ ∈ X`. -/
def closedLoopOp (P : SatelliteParams) (G : FeedbackGains) (hP : P.IsPhysical)
    (d : DomainFElement P hP) : SatelliteState P hP :=
  let w₁c := (cantileverToClampedH2L hP.ℓ_pos d.w₁).1
  let w₂c := (cantileverToClampedH2L hP.ℓ_pos d.w₂).1
  let v₁L := Wkp.value 2 d.v₁.1
  let v₂L := Wkp.value 2 d.v₂.1
  let g₁ := gamma1 P hP.ℓ_pos v₂L
  let g₂ := gamma2 P hP.ℓ_pos v₁L
  let g₃ := gamma3 hP.ℓ_pos w₁c w₂c v₁L v₂L
  { w₁ := d.v₁
    v₁ := -(P.EI / P.ρA) • fourthDerivLp 0 P.ℓ 2 d.w₁.1 +
      (2 * d.omega 2) • v₂L + (G.ν₂ * g₂) • coordLp P hP.ℓ_pos -
      (G.ν₃ * g₃) • Wkp.value 2 w₂c
    w₂ := d.v₂
    v₂ := -(P.EI / P.ρA) • fourthDerivLp 0 P.ℓ 2 d.w₂.1 -
      (2 * d.omega 2) • v₁L - (G.ν₁ * g₁) • coordLp P hP.ℓ_pos +
      (G.ν₃ * g₃) • Wkp.value 2 w₁c
    omega := WithLp.toLp 2 ![d.omega 1 * d.omega 2 - G.ν₁ * g₁,
      -d.omega 0 * d.omega 2 - G.ν₂ * g₂, -G.ν₃ * g₃]
    q := reducedQuatVecRHS P.ω₀ d.omega d.q d.q4
    q4 := reducedQuatScalarRHS P.ω₀ d.omega d.q d.q4 }

private lemma closedLoopOp_v₁ (P : SatelliteParams) (G : FeedbackGains) (hP : P.IsPhysical)
    (d : DomainFElement P hP) :
    (closedLoopOp P G hP d).v₁ =
      -(P.EI / P.ρA) • fourthDerivLp 0 P.ℓ 2 d.w₁.1 +
        (2 * d.omega 2) • Wkp.value 2 d.v₂.1 +
        (G.ν₂ * gamma2 P hP.ℓ_pos (Wkp.value 2 d.v₁.1)) • coordLp P hP.ℓ_pos -
        (G.ν₃ * gamma3 hP.ℓ_pos (cantileverToClampedH2L hP.ℓ_pos d.w₁).1
          (cantileverToClampedH2L hP.ℓ_pos d.w₂).1
          (Wkp.value 2 d.v₁.1) (Wkp.value 2 d.v₂.1)) •
          Wkp.value 2 (cantileverToClampedH2L hP.ℓ_pos d.w₂).1 :=
  rfl

private lemma closedLoopOp_v₂ (P : SatelliteParams) (G : FeedbackGains) (hP : P.IsPhysical)
    (d : DomainFElement P hP) :
    (closedLoopOp P G hP d).v₂ =
      -(P.EI / P.ρA) • fourthDerivLp 0 P.ℓ 2 d.w₂.1 -
        (2 * d.omega 2) • Wkp.value 2 d.v₁.1 -
        (G.ν₁ * gamma1 P hP.ℓ_pos (Wkp.value 2 d.v₂.1)) • coordLp P hP.ℓ_pos +
        (G.ν₃ * gamma3 hP.ℓ_pos (cantileverToClampedH2L hP.ℓ_pos d.w₁).1
          (cantileverToClampedH2L hP.ℓ_pos d.w₂).1
          (Wkp.value 2 d.v₁.1) (Wkp.value 2 d.v₂.1)) •
          Wkp.value 2 (cantileverToClampedH2L hP.ℓ_pos d.w₁).1 :=
  rfl

private lemma closedLoopOp_omega (P : SatelliteParams) (G : FeedbackGains) (hP : P.IsPhysical)
    (d : DomainFElement P hP) :
    (closedLoopOp P G hP d).omega =
      WithLp.toLp 2
        ![d.omega 1 * d.omega 2 - G.ν₁ * gamma1 P hP.ℓ_pos (Wkp.value 2 d.v₂.1),
          -d.omega 0 * d.omega 2 - G.ν₂ * gamma2 P hP.ℓ_pos (Wkp.value 2 d.v₁.1),
          -G.ν₃ * gamma3 hP.ℓ_pos (cantileverToClampedH2L hP.ℓ_pos d.w₁).1
            (cantileverToClampedH2L hP.ℓ_pos d.w₂).1
            (Wkp.value 2 d.v₁.1) (Wkp.value 2 d.v₂.1)] :=
  rfl

private lemma closedLoopOp_q (P : SatelliteParams) (G : FeedbackGains) (hP : P.IsPhysical)
    (d : DomainFElement P hP) :
    (closedLoopOp P G hP d).q = reducedQuatVecRHS P.ω₀ d.omega d.q d.q4 :=
  rfl

private lemma closedLoopOp_q4 (P : SatelliteParams) (G : FeedbackGains) (hP : P.IsPhysical)
    (d : DomainFElement P hP) :
    (closedLoopOp P G hP d).q4 = reducedQuatScalarRHS P.ω₀ d.omega d.q d.q4 :=
  rfl

/-- First beam deflection component of `closedLoopOp`. -/
@[simp] theorem closedLoopOp_w₁ (P : SatelliteParams) (G : FeedbackGains) (hP : P.IsPhysical)
    (d : DomainFElement P hP) :
    (closedLoopOp P G hP d).w₁ = d.v₁ := by
  rfl

/-- Second beam deflection component of `closedLoopOp`. -/
@[simp] theorem closedLoopOp_w₂ (P : SatelliteParams) (G : FeedbackGains) (hP : P.IsPhysical)
    (d : DomainFElement P hP) :
    (closedLoopOp P G hP d).w₂ = d.v₂ := by
  rfl

/-- Equivalence of the `v₁`-component of `closedLoopOp` with `truncatedBeamAccRHS₁` under
closed-loop Euler angular acceleration (`Section 4`). -/
theorem closedLoopOp_v₁_eq_truncatedBeamAccRHS₁ (P : SatelliteParams) (G : FeedbackGains)
    (hP : P.IsPhysical) (d : DomainFElement P hP) :
    (closedLoopOp P G hP d).v₁ =
      truncatedBeamAccRHS₁ P hP.ℓ_pos d.omega
        (eulerSysRHS P d.omega d.q d.q4
          (feedbackControl P G hP.ℓ_pos
            (cantileverToClampedH2L hP.ℓ_pos d.w₁).1
            (cantileverToClampedH2L hP.ℓ_pos d.w₂).1
            (Wkp.value 2 d.v₁.1) (Wkp.value 2 d.v₂.1) d.omega d.q d.q4))
        d.w₁ (cantileverToClampedH2L hP.ℓ_pos d.w₂) (Wkp.value 2 d.v₂.1) := by
  rw [eulerSysRHS_feedbackControl hP G hP.ℓ_pos, truncatedBeamAccRHS₁_def, closedLoopOp_v₁]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  module

/-- Equivalence of the `v₂`-component of `closedLoopOp` with `truncatedBeamAccRHS₂` under
closed-loop Euler angular acceleration (`Section 4`). -/
theorem closedLoopOp_v₂_eq_truncatedBeamAccRHS₂ (P : SatelliteParams) (G : FeedbackGains)
    (hP : P.IsPhysical) (d : DomainFElement P hP) :
    (closedLoopOp P G hP d).v₂ =
      truncatedBeamAccRHS₂ P hP.ℓ_pos d.omega
        (eulerSysRHS P d.omega d.q d.q4
          (feedbackControl P G hP.ℓ_pos
            (cantileverToClampedH2L hP.ℓ_pos d.w₁).1
            (cantileverToClampedH2L hP.ℓ_pos d.w₂).1
            (Wkp.value 2 d.v₁.1) (Wkp.value 2 d.v₂.1) d.omega d.q d.q4))
        d.w₂ (cantileverToClampedH2L hP.ℓ_pos d.w₁) (Wkp.value 2 d.v₁.1) := by
  rw [eulerSysRHS_feedbackControl hP G hP.ℓ_pos, truncatedBeamAccRHS₂_def, closedLoopOp_v₂]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  module

/-! ### 3. Orbital equilibrium, abstract trajectory, and Assumption A1 -/

/-- Domain element `ξ̂ ∈ D(F)` corresponding to the circular-orbit rigid-body equilibrium
`(0, 0, 0, 0, -ω₀, 0, 0, 0, 0, 0, 1)^T` (`\eqref{equil}`). -/
def equilibriumDomainF (P : SatelliteParams) (hP : P.IsPhysical) : DomainFElement P hP where
  w₁ := 0
  v₁ := 0
  w₂ := 0
  v₂ := 0
  omega := -P.ω₀ • EuclideanSpace.single 0 1
  q := 0
  q4 := 1

private lemma equilibriumDomainF_w₁ (P : SatelliteParams) (hP : P.IsPhysical) :
    (equilibriumDomainF P hP).w₁ = 0 :=
  rfl

private lemma equilibriumDomainF_v₁ (P : SatelliteParams) (hP : P.IsPhysical) :
    (equilibriumDomainF P hP).v₁ = 0 :=
  rfl

private lemma equilibriumDomainF_w₂ (P : SatelliteParams) (hP : P.IsPhysical) :
    (equilibriumDomainF P hP).w₂ = 0 :=
  rfl

private lemma equilibriumDomainF_v₂ (P : SatelliteParams) (hP : P.IsPhysical) :
    (equilibriumDomainF P hP).v₂ = 0 :=
  rfl

private lemma equilibriumDomainF_omega (P : SatelliteParams) (hP : P.IsPhysical) :
    (equilibriumDomainF P hP).omega = -P.ω₀ • EuclideanSpace.single 0 1 :=
  rfl

private lemma equilibriumDomainF_q (P : SatelliteParams) (hP : P.IsPhysical) :
    (equilibriumDomainF P hP).q = 0 :=
  rfl

private lemma equilibriumDomainF_q4 (P : SatelliteParams) (hP : P.IsPhysical) :
    (equilibriumDomainF P hP).q4 = 1 :=
  rfl

/-- Equilibrium state `ξ̂ ∈ X` (`\eqref{equil}`). -/
def equilibriumState (P : SatelliteParams) (hP : P.IsPhysical) : SatelliteState P hP :=
  (equilibriumDomainF P hP).toState

@[simp] theorem equilibriumState_w₁ (P : SatelliteParams) (hP : P.IsPhysical) :
    (equilibriumState P hP).w₁ = 0 := by
  change (equilibriumDomainF P hP).toState.w₁ = 0
  rw [DomainFElement.toState_w₁, equilibriumDomainF_w₁, map_zero]

@[simp] theorem equilibriumState_v₁ (P : SatelliteParams) (hP : P.IsPhysical) :
    (equilibriumState P hP).v₁ = Wkp.value 2 (0 : Wkp volume ⟨Ioo 0 P.ℓ, isOpen_Ioo⟩ 2 2) := by
  rfl

@[simp] theorem equilibriumState_w₂ (P : SatelliteParams) (hP : P.IsPhysical) :
    (equilibriumState P hP).w₂ = 0 := by
  change (equilibriumDomainF P hP).toState.w₂ = 0
  rw [DomainFElement.toState_w₂, equilibriumDomainF_w₂, map_zero]

@[simp] theorem equilibriumState_v₂ (P : SatelliteParams) (hP : P.IsPhysical) :
    (equilibriumState P hP).v₂ = Wkp.value 2 (0 : Wkp volume ⟨Ioo 0 P.ℓ, isOpen_Ioo⟩ 2 2) := by
  rfl

@[simp] theorem equilibriumState_omega (P : SatelliteParams) (hP : P.IsPhysical) :
    (equilibriumState P hP).omega = -P.ω₀ • EuclideanSpace.single 0 1 := by
  rfl

@[simp] theorem equilibriumState_q (P : SatelliteParams) (hP : P.IsPhysical) :
    (equilibriumState P hP).q = 0 := by
  rfl

@[simp] theorem equilibriumState_q4 (P : SatelliteParams) (hP : P.IsPhysical) :
    (equilibriumState P hP).q4 = 1 := by
  rfl

/-- The orbital equilibrium `ξ̂` lies on the unit attitude quaternion sphere. -/
theorem isUnitAttitude_equilibrium (P : SatelliteParams) (hP : P.IsPhysical) :
    IsUnitAttitude (equilibriumState P hP).q (equilibriumState P hP).q4 := by
  rw [equilibriumState_q, equilibriumState_q4]
  exact isUnitAttitude_zero_one

/-- `F(ξ̂) = 0`: `ξ̂` is an exact equilibrium of the closed-loop operator `F`. -/
@[simp]
theorem closedLoopOp_equilibrium (P : SatelliteParams) (G : FeedbackGains) (hP : P.IsPhysical) :
    closedLoopOp P G hP (equilibriumDomainF P hP) = 0 := by
  have hv0 : Wkp.value 2 (0 : Wkp volume ⟨Ioo 0 P.ℓ, isOpen_Ioo⟩ 2 2) = 0 := by
    let z0 : Wkp volume ⟨Ioo 0 P.ℓ, isOpen_Ioo⟩ 2 2 := 0
    have hpyth := norm_sq_h2_eq_pythagorean 0 P.ℓ z0
    have hz : ‖z0‖ ^ 2 = 0 := by simp [z0]
    have hsq0 : ‖Wkp.value 2 z0‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖Wkp.value 2 z0‖,
        sq_nonneg ‖W1p.gradient (Wkp.lowerOrder 1 z0)‖,
        sq_nonneg ‖secondDerivLp 0 P.ℓ 2 z0‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hf0 : fourthDerivLp 0 P.ℓ 2 (0 : Wkp volume ⟨Ioo 0 P.ℓ, isOpen_Ioo⟩ 2 4) = 0 := by
    rw [← fourthDerivLpL_apply]
    exact map_zero (fourthDerivLpL (a := 0) (b := P.ℓ) (p := 2))
  have hw10 : (cantileverToClampedH2L hP.ℓ_pos (equilibriumDomainF P hP).w₁).1 = 0 := by
    rw [equilibriumDomainF_w₁, map_zero, Submodule.coe_zero]
  have hw20 : (cantileverToClampedH2L hP.ℓ_pos (equilibriumDomainF P hP).w₂).1 = 0 := by
    rw [equilibriumDomainF_w₂, map_zero, Submodule.coe_zero]
  have hv10 : Wkp.value 2 (equilibriumDomainF P hP).v₁.1 = 0 := by
    rw [equilibriumDomainF_v₁, Submodule.coe_zero, hv0]
  have hv20 : Wkp.value 2 (equilibriumDomainF P hP).v₂.1 = 0 := by
    rw [equilibriumDomainF_v₂, Submodule.coe_zero, hv0]
  ext
  · rw [closedLoopOp_w₁, equilibriumDomainF_v₁, SatelliteState.zero_w₁]
  · rw [closedLoopOp_v₁, hw20, hv10, hv20, equilibriumDomainF_w₁, equilibriumDomainF_omega,
      SatelliteState.zero_v₁, Submodule.coe_zero, hf0]
    simp
  · rw [closedLoopOp_w₂, equilibriumDomainF_v₂, SatelliteState.zero_w₂]
  · rw [closedLoopOp_v₂, hw10, hv10, hv20, equilibriumDomainF_w₂, equilibriumDomainF_omega,
      SatelliteState.zero_v₂, Submodule.coe_zero, hf0]
    simp
  · rename_i i
    rw [closedLoopOp_omega, hw10, hw20, hv10, hv20, equilibriumDomainF_omega,
      SatelliteState.zero_omega]
    fin_cases i <;> simp
  · rename_i i
    rw [closedLoopOp_q, equilibriumDomainF_omega, equilibriumDomainF_q, equilibriumDomainF_q4,
      SatelliteState.zero_q, reducedQuatVecRHS_def]
    fin_cases i <;> simp
  · rw [closedLoopOp_q4, equilibriumDomainF_omega, equilibriumDomainF_q, equilibriumDomainF_q4,
      SatelliteState.zero_q4, reducedQuatScalarRHS_def]
    simp

/-- Extension of `F : D(F) → X` to `X → X` (vanishing outside `D(F)`), coinciding with
`closedLoopOp P G hP d` on every `d.toState`. -/
def closedLoopVectorField (P : SatelliteParams) (G : FeedbackGains) (hP : P.IsPhysical)
    (ξ : SatelliteState P hP) : SatelliteState P hP := by
  classical
  exact if h : InDomainF ξ then closedLoopOp P G hP (Classical.choose h) else 0

/-- On `d.toState`, `closedLoopVectorField` equals `closedLoopOp P G hP d`. -/
@[simp]
theorem closedLoopVectorField_toState (P : SatelliteParams) (G : FeedbackGains)
    (hP : P.IsPhysical) (d : DomainFElement P hP) :
    closedLoopVectorField P G hP d.toState = closedLoopOp P G hP d := by
  have hex : InDomainF d.toState := ⟨d, rfl⟩
  dsimp [closedLoopVectorField]
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  congr 1
  exact DomainFElement.toState_injective (Classical.choose_spec hex)

/-- Classical trajectory predicate on `I ⊆ ℝ` for the abstract Cauchy problem `ξ̇(t) = F ξ(t)`
(`\eqref{eq:abstr}`): at every `t ∈ I`, `ξ(t) = d(t).toState ∈ D(F)` and
`HasDerivWithinAt ξ (closedLoopOp P G hP (d t)) I t`. -/
def IsClosedLoopClassicalTrajectory (P : SatelliteParams) (G : FeedbackGains)
    (hP : P.IsPhysical) (I : Set ℝ) (ξ : ℝ → SatelliteState P hP) : Prop :=
  ∀ t ∈ I, ∃ d : DomainFElement P hP,
    d.toState = ξ t ∧ HasDerivWithinAt ξ (closedLoopOp P G hP d) I t

/-- Every `IsClosedLoopClassicalTrajectory` is an `ODE.IsClassicalTrajectory` of
`closedLoopVectorField P G hP` on the domain `{ξ | InDomainF ξ}`. -/
theorem IsClosedLoopClassicalTrajectory.toODEClassicalTrajectory {P : SatelliteParams}
    {G : FeedbackGains} {hP : P.IsPhysical} {I : Set ℝ} {ξ : ℝ → SatelliteState P hP}
    (h : IsClosedLoopClassicalTrajectory P G hP I ξ) :
    ODE.IsClassicalTrajectory {ξ : SatelliteState P hP | InDomainF ξ}
      (fun u : {ξ : SatelliteState P hP | InDomainF ξ} ↦
        closedLoopVectorField P G hP u.1) I ξ := by
  intro t ht
  obtain ⟨d, hd_eq, hd_deriv⟩ := h t ht
  refine ⟨⟨d, hd_eq⟩, ?_⟩
  dsimp only
  rwa [← hd_eq, closedLoopVectorField_toState]

/-- The stationary equilibrium trajectory `t ↦ ξ̂` is a global classical forward trajectory of
`ξ̇ = F ξ` on `[0, +∞)`. -/
theorem equilibrium_isClosedLoopClassicalTrajectory (P : SatelliteParams) (G : FeedbackGains)
    (hP : P.IsPhysical) :
    IsClosedLoopClassicalTrajectory P G hP (Ici 0) (fun _ ↦ equilibriumState P hP) := by
  intro t _
  refine ⟨equilibriumDomainF P hP, rfl, ?_⟩
  rw [closedLoopOp_equilibrium]
  exact hasDerivWithinAt_const t (Ici 0) (equilibriumState P hP)

/-- **Assumption A1 (Well-posedness on `I = [0, +∞)`):**
the abstract Cauchy problem `ξ̇ = F ξ`, `ξ(0) = ξ₀ ∈ X` is globally well-posed on `[0, +∞)` in the
sense of `ODE.IsGloballyWellPosed` on `{ξ | InDomainF ξ}`. -/
abbrev IsClosedLoopWellPosed (P : SatelliteParams) (G : FeedbackGains) (hP : P.IsPhysical) : Prop :=
  ODE.IsGloballyWellPosed {ξ : SatelliteState P hP | InDomainF ξ}
    (fun u : {ξ : SatelliteState P hP | InDomainF ξ} ↦ closedLoopVectorField P G hP u.1)

end Papers.arxiv_2311_09691
