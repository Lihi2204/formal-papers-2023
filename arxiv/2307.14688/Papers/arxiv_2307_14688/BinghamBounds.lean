module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Christian Helanow and Josefin Ahlkrona,
"Theoretical results on a block preconditioner used in ice-sheet modeling: eigenvalue bounds for
singular power-law fluids", arXiv:2307.14688 (v1), https://arxiv.org/abs/2307.14688. Original
paper copyright (c) 2023 Christian Helanow and Josefin Ahlkrona, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
copyright holders is implied. See README.md. -/

public import Papers.arxiv_2307_14688.GalerkinInfSup

/-!
# Preconditioned Schur Eigenvalue Bounds for Regularized Bingham--Power-Law Viscosity

Formalizes in Lean with standard axioms the Section 1 and Section 3 comparison theory for the
bounded-below regularized Bingham/Carreau-type power-law viscosity
`ν_B(Du) = ν_min + ν₀ (ε² + |Du|²)^{(p - 2) / 2}` (`\label{eq:binghamvisco}`, eq. (2)) and the
Grinevich--Olshanskii (2009) / He--Neytcheva--Vuik (2015) eigenvalue enclosures for `M⁻¹ S` and
`M_ν⁻¹ S` (equations (18)--(19), lines 314--327) from `arXiv:2307.14688v1`
(`HelanowAhlkrona2023.tex`):

1. **Bingham nonlinear and linearized viscous forms (`binghamNuMax`, `binghamNonlinearViscousForm`,
   `binghamLinearizedViscousForm`, `hasDerivAt_binghamNonlinearViscousForm`)**:
   additive decomposition `a'_B(u^k)(δu, v) = ν_min (Dδu, Dv)_Ω + a'(u^k)(δu, v)`, exact
   Gâteaux derivative at `γ = 1`, uniform coercivity `ν_min ‖Du‖² ≤ a'_B(u^k)(u, u)` valid for all
   `0 ≤ 1 + γ(p - 2)` (including the regularized Bingham case `p = 1, γ = 1`), and upper bound
   `a'_B(u^k)(u, u) ≤ ‖ν_B^{1/2} Du‖² ≤ ν_{B, max} ‖Du‖²` where `ν_{B, max} = ν_min + ν_max`.
2. **Equation (18) bounds for `M⁻¹ S` (`bingham_M_schur_quadForm_bounds`,
   `bingham_M_eigenvalue_bounds`)**:
   for both Picard (`γ = 0`) and Newton (`γ = 1`, including `p = 1`),
   `c₀² / ν_{B, max} ≤ λ ≤ 1 / ν_min`.
3. **Equation (19) bounds for `M_{ν_B}⁻¹ S` (`bingham_Mnu_picard_eigenvalue_bounds`,
   `bingham_Mnu_eigenvalue_bounds`, `bingham_Mnu_newton_bingham_eigenvalue_bounds`)**:
   `c_B² ≤ λ ≤ d` for Picard (`γ = 0`), and `c_B² ≤ λ ≤ ν_{B, max} / ν_min` for general
   `0 ≤ 1 + γ(p - 2)` including Newton Bingham (`γ = 1, p = 1`).

## Main declarations

* `Papers.«arxiv-2307.14688».binghamNuMax`
* `Papers.«arxiv-2307.14688».binghamNonlinearViscousForm`
* `Papers.«arxiv-2307.14688».binghamLinearizedViscousForm`
* `Papers.«arxiv-2307.14688».hasDerivAt_binghamNonlinearViscousForm`
* `Papers.«arxiv-2307.14688».binghamViscousMatrix`
* `Papers.«arxiv-2307.14688».binghamWeightedPressureMassMatrix`
* `Papers.«arxiv-2307.14688».binghamWeightedStrainInnerMatrix`
* `Papers.«arxiv-2307.14688».binghamSchurMatrix`
* `Papers.«arxiv-2307.14688».discreteBinghamWeightedInfSupConst`
* `Papers.«arxiv-2307.14688».bingham_M_eigenvalue_bounds`
* `Papers.«arxiv-2307.14688».bingham_Mnu_picard_eigenvalue_bounds`
* `Papers.«arxiv-2307.14688».bingham_Mnu_eigenvalue_bounds`
* `Papers.«arxiv-2307.14688».bingham_Mnu_newton_bingham_eigenvalue_bounds`

## Source correspondence

Formalizes `arXiv:2307.14688v1` (`HelanowAhlkrona2023.tex`):
* Section 1, eq. (2) (`\label{eq:binghamvisco}`, lines 127--132) and Section 3, eqs. (18)--(19)
  (lines 314--327).
-/

public section

noncomputable section

namespace Papers.arxiv_2307_14688

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti TauCeti.PDE
open scoped ENNReal InnerProductSpace Matrix NNReal

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### Section 1: Regularized Bingham Viscous Forms and Two-Sided Bounds -/

section BinghamForms

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Maximum Bingham--power-law viscosity `ν_{B, max} = ν_min + ν_max = ν_min + ν₀ ε^{p - 2}`
attained at vanishing strain rate (`\label{eq:binghamvisco}`, line 128). -/
def binghamNuMax (ν_min ν₀ ε p : ℝ) : ℝ :=
  ν_min + nuMax ν₀ ε p

theorem binghamNuMax_def (ν_min ν₀ ε p : ℝ) :
    binghamNuMax ν_min ν₀ ε p = ν_min + nuMax ν₀ ε p := by rfl

/-- Positivity `0 < ν_min + ν_max` whenever `0 < ν_min`, `0 ≤ ν₀`, and `0 < ε`. -/
theorem binghamNuMax_pos {ν_min ν₀ ε : ℝ} (hmin : 0 < ν_min) (hν : 0 ≤ ν₀) (hε : 0 < ε)
    (p : ℝ) :
    0 < binghamNuMax ν_min ν₀ ε p :=
  add_pos_of_pos_of_nonneg hmin (nuMax_nonneg hν hε p)

/-- Almost-everywhere strong measurability of `binghamPowerLawViscosity`. -/
theorem aestronglyMeasurable_binghamPowerLawViscosity (ν_min ν₀ ε p : ℝ) (u_k : SobolevH1Vec Ω) :
    AEStronglyMeasurable (binghamPowerLawViscosity ν_min ν₀ ε p u_k)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  rw [binghamPowerLawViscosity_def]
  exact aestronglyMeasurable_const.add (aestronglyMeasurable_powerLawViscosity ν₀ ε p u_k)

/-- Pointwise two-sided bounds `ν_min ≤ ν_B(Du^k)(x) ≤ ν_min + ν_max` for `0 ≤ ν₀`, `0 < ε`,
and `p ≤ 2`. -/
theorem binghamPowerLawViscosity_le_and_le (ν_min : ℝ) {ν₀ ε p : ℝ}
    (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2)
    (u_k : SobolevH1Vec Ω) (x : EuclideanSpace ℝ (Fin d)) :
    ν_min ≤ binghamPowerLawViscosity ν_min ν₀ ε p u_k x ∧
      binghamPowerLawViscosity ν_min ν₀ ε p u_k x ≤ binghamNuMax ν_min ν₀ ε p := by
  rw [binghamPowerLawViscosity_apply, binghamNuMax_def]
  exact ⟨le_add_of_nonneg_right (powerLawViscosity_nonneg hν hε p u_k x),
    add_le_add_right (powerLawViscosity_le_nuMax hν hε hp u_k x) ν_min⟩

private theorem ae_norm_binghamPowerLawViscosity_le_binghamNuMax
    {ν_min ν₀ ε p : ℝ} (hmin : 0 ≤ ν_min) (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2)
    (u_k : SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ‖binghamPowerLawViscosity ν_min ν₀ ε p u_k x‖ ≤ binghamNuMax ν_min ν₀ ε p :=
  Filter.Eventually.of_forall fun x ↦ by
    have hbd := binghamPowerLawViscosity_le_and_le ν_min hν hε hp u_k x
    rw [Real.norm_of_nonneg (hmin.trans hbd.1)]
    exact hbd.2

/-- Nonlinear regularized Bingham viscous form `a_B(u)(v) = ∫_Ω (ν_min + ν(Du))(Du : Dv) dx`. -/
def binghamNonlinearViscousForm (ν_min ν₀ ε p : ℝ) (u v : SobolevH1Vec Ω) : ℝ :=
  ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
    binghamPowerLawViscosity ν_min ν₀ ε p u x * strainColon u v x

theorem binghamNonlinearViscousForm_def (ν_min ν₀ ε p : ℝ) (u v : SobolevH1Vec Ω) :
    binghamNonlinearViscousForm ν_min ν₀ ε p u v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        binghamPowerLawViscosity ν_min ν₀ ε p u x * strainColon u v x := by rfl

/-- Additive decomposition `a_B(u)(v) = ν_min ∫_Ω (Du : Dv) + a(u)(v)` for `0 ≤ ν₀`, `0 < ε`,
and `p ≤ 2`. -/
theorem binghamNonlinearViscousForm_eq {ν_min ν₀ ε p : ℝ}
    (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2) (u v : SobolevH1Vec Ω) :
    binghamNonlinearViscousForm ν_min ν₀ ε p u v =
      ν_min * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), strainColon u v x) +
        nonlinearViscousForm ν₀ ε p u v := by
  rw [binghamNonlinearViscousForm_def, nonlinearViscousForm_def, ← integral_const_mul,
    ← integral_add ((integrable_strainColon u v).const_mul ν_min)
      (integrable_nonlinearViscousForm hν hε hp u v)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [binghamPowerLawViscosity_apply, add_mul]

/-- Pointwise integrand of the linearized Bingham viscous form `a'_B(u^k)(δu, v)`. -/
def binghamLinearizedViscousIntegrand (ν_min ν₀ ε p γ : ℝ) (u_k du v : SobolevH1Vec Ω)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ν_min * strainColon du v x + linearizedViscousIntegrand ν₀ ε p γ u_k du v x

@[simp, grind =]
theorem binghamLinearizedViscousIntegrand_apply (ν_min ν₀ ε p γ : ℝ)
    (u_k du v : SobolevH1Vec Ω) (x : EuclideanSpace ℝ (Fin d)) :
    binghamLinearizedViscousIntegrand ν_min ν₀ ε p γ u_k du v x =
      ν_min * strainColon du v x + linearizedViscousIntegrand ν₀ ε p γ u_k du v x := by rfl

/-- Integrability on `Ω` of `binghamLinearizedViscousIntegrand` whenever `0 ≤ ν₀`, `0 < ε`,
and `p ≤ 2`. -/
theorem integrable_binghamLinearizedViscousIntegrand (ν_min : ℝ) {ν₀ ε p : ℝ}
    (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2) (γ : ℝ) (u_k du v : SobolevH1Vec Ω) :
    Integrable (binghamLinearizedViscousIntegrand ν_min ν₀ ε p γ u_k du v)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  ((integrable_strainColon du v).const_mul ν_min).add
    (integrable_linearizedViscousIntegrand hν hε hp γ u_k du v)

/-- Linearized Bingham viscous form
`a'_B(u^k)(δu, v) = ν_min (Dδu, Dv)_Ω + a'(u^k)(δu, v)`. -/
def binghamLinearizedViscousForm (ν_min ν₀ ε p γ : ℝ) (u_k du v : SobolevH1Vec Ω) : ℝ :=
  ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
    binghamLinearizedViscousIntegrand ν_min ν₀ ε p γ u_k du v x

theorem binghamLinearizedViscousForm_def (ν_min ν₀ ε p γ : ℝ) (u_k du v : SobolevH1Vec Ω) :
    binghamLinearizedViscousForm ν_min ν₀ ε p γ u_k du v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        binghamLinearizedViscousIntegrand ν_min ν₀ ε p γ u_k du v x := by rfl

/-- Additive decomposition `a'_B(u^k)(δu, v) = ν_min ∫_Ω (Dδu : Dv) + a'(u^k)(δu, v)`. -/
theorem binghamLinearizedViscousForm_eq (ν_min : ℝ) {ν₀ ε p : ℝ}
    (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2) (γ : ℝ) (u_k du v : SobolevH1Vec Ω) :
    binghamLinearizedViscousForm ν_min ν₀ ε p γ u_k du v =
      ν_min * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), strainColon du v x) +
        linearizedViscousForm ν₀ ε p γ u_k du v := by
  rw [binghamLinearizedViscousForm_def, linearizedViscousForm_def, ← integral_const_mul,
    ← integral_add ((integrable_strainColon du v).const_mul ν_min)
      (integrable_linearizedViscousIntegrand hν hε hp γ u_k du v)]
  rfl

/-- Symmetry `a'_B(u^k)(δu, v) = a'_B(u^k)(v, δu)`. -/
theorem binghamLinearizedViscousForm_symm (ν_min ν₀ ε p γ : ℝ) (u_k du v : SobolevH1Vec Ω) :
    binghamLinearizedViscousForm ν_min ν₀ ε p γ u_k du v =
      binghamLinearizedViscousForm ν_min ν₀ ε p γ u_k v du := by
  simp only [binghamLinearizedViscousForm_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [binghamLinearizedViscousIntegrand_apply, linearizedViscousIntegrand_apply,
    strainColon_comm du v x, mul_comm (strainColon u_k du x) (strainColon u_k v x)]

private theorem strainColon_integral_add_left {u₁ u₂ v : SobolevH1Vec Ω} :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), strainColon (u₁ + u₂) v x) =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), strainColon u₁ v x) +
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), strainColon u₂ v x) := by
  rw [← integral_add (integrable_strainColon u₁ v) (integrable_strainColon u₂ v)]
  refine integral_congr_ae ?_
  filter_upwards [ae_strainColon_add_left u₁ u₂ v] with x hx
  rw [hx]

private theorem strainColon_integral_smul_left (c : ℝ) (u v : SobolevH1Vec Ω) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), strainColon (c • u) v x) =
      c * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), strainColon u v x := by
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_strainColon_smul_left c u v] with x hx
  rw [hx]

/-- Additivity in the trial argument `δu` of `binghamLinearizedViscousForm`. -/
theorem binghamLinearizedViscousForm_add_left (ν_min : ℝ) {ν₀ ε p : ℝ}
    (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2) (γ : ℝ) (u_k du₁ du₂ v : SobolevH1Vec Ω) :
    binghamLinearizedViscousForm ν_min ν₀ ε p γ u_k (du₁ + du₂) v =
      binghamLinearizedViscousForm ν_min ν₀ ε p γ u_k du₁ v +
        binghamLinearizedViscousForm ν_min ν₀ ε p γ u_k du₂ v := by
  simp only [binghamLinearizedViscousForm_eq _ hν hε hp γ, strainColon_integral_add_left,
    linearizedViscousForm_add_left hν hε hp γ]
  ring

/-- Scalar homogeneity in the trial argument `δu` of `binghamLinearizedViscousForm`. -/
theorem binghamLinearizedViscousForm_smul_left (ν_min ν₀ ε p γ c : ℝ) (u_k du v : SobolevH1Vec Ω) :
    binghamLinearizedViscousForm ν_min ν₀ ε p γ u_k (c • du) v =
      c * binghamLinearizedViscousForm ν_min ν₀ ε p γ u_k du v := by
  rw [binghamLinearizedViscousForm_def, binghamLinearizedViscousForm_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_strainColon_smul_left c du v, ae_strainColon_smul_right c u_k du] with x h1 h2
  simp only [binghamLinearizedViscousIntegrand_apply, linearizedViscousIntegrand_apply, h1, h2]
  ring

private theorem binghamLinearizedViscousForm_add_right (ν_min : ℝ) {ν₀ ε p : ℝ}
    (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2) (γ : ℝ) (u_k du v₁ v₂ : SobolevH1Vec Ω) :
    binghamLinearizedViscousForm ν_min ν₀ ε p γ u_k du (v₁ + v₂) =
      binghamLinearizedViscousForm ν_min ν₀ ε p γ u_k du v₁ +
        binghamLinearizedViscousForm ν_min ν₀ ε p γ u_k du v₂ := by
  rw [binghamLinearizedViscousForm_symm ν_min ν₀ ε p γ u_k du (v₁ + v₂),
    binghamLinearizedViscousForm_add_left ν_min hν hε hp γ u_k v₁ v₂ du,
    binghamLinearizedViscousForm_symm ν_min ν₀ ε p γ u_k v₁ du,
    binghamLinearizedViscousForm_symm ν_min ν₀ ε p γ u_k v₂ du]

private theorem binghamLinearizedViscousForm_smul_right (ν_min ν₀ ε p γ c : ℝ)
    (u_k du v : SobolevH1Vec Ω) :
    binghamLinearizedViscousForm ν_min ν₀ ε p γ u_k du (c • v) =
      c * binghamLinearizedViscousForm ν_min ν₀ ε p γ u_k du v := by
  rw [binghamLinearizedViscousForm_symm ν_min ν₀ ε p γ u_k du (c • v),
    binghamLinearizedViscousForm_smul_left ν_min ν₀ ε p γ c u_k v du,
    binghamLinearizedViscousForm_symm ν_min ν₀ ε p γ u_k v du]

@[simp]
theorem binghamLinearizedViscousForm_zero_left (ν_min ν₀ ε p γ : ℝ) (u_k v : SobolevH1Vec Ω) :
    binghamLinearizedViscousForm ν_min ν₀ ε p γ u_k 0 v = 0 := by
  simpa only [zero_smul, zero_mul] using
    binghamLinearizedViscousForm_smul_left ν_min ν₀ ε p γ 0 u_k 0 v

/-- **Exact Gâteaux derivative of `binghamNonlinearViscousForm`**: for `0 ≤ ν₀`, `0 < ε`, `p ≤ 2`,
`d/dt|_{t = 0} a_B(u^k + t δu)(v) = a'_B(u^k)(δu, v)` at `γ = 1`. -/
theorem hasDerivAt_binghamNonlinearViscousForm (ν_min : ℝ) {ν₀ ε p : ℝ}
    (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2) (u_k du v : SobolevH1Vec Ω) :
    HasDerivAt (fun t : ℝ ↦ binghamNonlinearViscousForm ν_min ν₀ ε p (u_k + t • du) v)
      (binghamLinearizedViscousForm ν_min ν₀ ε p 1 u_k du v) 0 := by
  have hlin : (fun t : ℝ ↦
      ν_min * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), strainColon (u_k + t • du) v x) =
      fun t : ℝ ↦
        ν_min * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), strainColon u_k v x) +
          t * (ν_min * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), strainColon du v x) := by
    ext t
    rw [strainColon_integral_add_left, strainColon_integral_smul_left]
    ring
  have h1 : HasDerivAt (fun t : ℝ ↦
      ν_min * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), strainColon (u_k + t • du) v x)
      (ν_min * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), strainColon du v x) 0 := by
    rw [hlin]
    simpa only [id_eq, one_mul] using
      ((hasDerivAt_id (0 : ℝ)).mul_const _).const_add _
  have hfun : (fun t : ℝ ↦ binghamNonlinearViscousForm ν_min ν₀ ε p (u_k + t • du) v) =
      fun t : ℝ ↦
        ν_min * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), strainColon (u_k + t • du) v x) +
          nonlinearViscousForm ν₀ ε p (u_k + t • du) v :=
    funext fun t ↦ binghamNonlinearViscousForm_eq hν hε hp (u_k + t • du) v
  rw [hfun, binghamLinearizedViscousForm_eq ν_min hν hε hp 1 u_k du v]
  exact h1.add (hasDerivAt_nonlinearViscousForm hν hε hp u_k du v)

/-- Picard specialization (`γ = 0`) of `binghamLinearizedViscousForm`:
`a'_B(u^k)(δu, v) = ∫_Ω ν_B(Du^k)(x) (Dδu : Dv)(x) dx`. -/
theorem binghamLinearizedViscousForm_picard (ν_min : ℝ) {ν₀ ε p : ℝ}
    (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2) (u_k du v : SobolevH1Vec Ω) :
    binghamLinearizedViscousForm ν_min ν₀ ε p 0 u_k du v =
      weightedStrainForm (binghamPowerLawViscosity ν_min ν₀ ε p u_k) du v := by
  have hint_pw : Integrable (fun x ↦ powerLawViscosity ν₀ ε p u_k x * strainColon du v x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    refine (integrable_strainColon du v).bdd_mul (c := nuMax ν₀ ε p)
      (aestronglyMeasurable_powerLawViscosity ν₀ ε p u_k) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (powerLawViscosity_nonneg hν hε p u_k x)]
    exact powerLawViscosity_le_nuMax hν hε hp u_k x
  rw [binghamLinearizedViscousForm_eq ν_min hν hε hp 0, linearizedViscousForm_picard,
    weightedStrainForm_apply, ← integral_const_mul,
    ← integral_add ((integrable_strainColon du v).const_mul ν_min) hint_pw]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [binghamPowerLawViscosity_apply, add_mul]

/-- Picard diagonal identity (`γ = 0`): `a'_B(u^k)(u, u) = ‖ν_B^{1/2} Du‖²`. -/
theorem binghamLinearizedViscousForm_picard_self (ν_min : ℝ) {ν₀ ε p : ℝ}
    (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2) (u_k u : SobolevH1Vec Ω) :
    binghamLinearizedViscousForm ν_min ν₀ ε p 0 u_k u u =
      weightedStrainNormSq (binghamPowerLawViscosity ν_min ν₀ ε p u_k) u :=
  (binghamLinearizedViscousForm_picard ν_min hν hε hp u_k u u).trans
    (weightedStrainForm_self (binghamPowerLawViscosity ν_min ν₀ ε p u_k) u)

/-- **Uniform Bingham lower coercivity**: for `0 ≤ ν₀`, `0 < ε`, `p ≤ 2`, `0 ≤ γ`, and
`0 ≤ 1 + γ(p - 2)` (including Newton Bingham `γ = 1, p = 1`),
`ν_min ‖Du‖² ≤ a'_B(u^k)(u, u)` for every `u ∈ H¹(Ω; ℝ^d)`. -/
theorem mul_norm_symmStrain_sq_le_binghamLinearizedViscousForm_self
    (ν_min : ℝ) {ν₀ ε p γ : ℝ} (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2)
    (hγ : 0 ≤ γ) (hγp : 0 ≤ 1 + γ * (p - 2)) (u_k u : SobolevH1Vec Ω) :
    ν_min * ‖sobolevSymmStrainL u‖ ^ 2 ≤
      binghamLinearizedViscousForm ν_min ν₀ ε p γ u_k u u := by
  have hlin_nn : 0 ≤ linearizedViscousForm ν₀ ε p γ u_k u u := by
    have h1 := le_linearizedViscousForm_self hν hε hp hγ u_k u
    have h2 : 0 ≤ weightedStrainNormSq (powerLawViscosity ν₀ ε p u_k) u :=
      weightedStrainNormSq_nonneg
        (Filter.Eventually.of_forall (powerLawViscosity_nonneg hν hε p u_k)) u
    exact (mul_nonneg hγp h2).trans h1
  have hid : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), strainColon u u x =
      ‖sobolevSymmStrainL u‖ ^ 2 := by
    rw [← integral_strainNormSq_eq_norm_sq u]
    exact integral_congr_ae
      (Filter.Eventually.of_forall fun x ↦ (strainNormSq_eq_strainColon_self u x).symm)
  rw [binghamLinearizedViscousForm_eq ν_min hν hε hp γ u_k u u, hid]
  linarith

/-- **Bingham weighted upper bound**: for `0 ≤ ν₀`, `0 < ε`, `p ≤ 2`, and `0 ≤ γ`,
`a'_B(u^k)(u, u) ≤ ‖ν_B^{1/2} Du‖²` for every `u ∈ H¹(Ω; ℝ^d)`. -/
theorem binghamLinearizedViscousForm_self_le_weightedStrainNormSq
    (ν_min : ℝ) {ν₀ ε p γ : ℝ} (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2) (hγ : 0 ≤ γ)
    (u_k u : SobolevH1Vec Ω) :
    binghamLinearizedViscousForm ν_min ν₀ ε p γ u_k u u ≤
      weightedStrainNormSq (binghamPowerLawViscosity ν_min ν₀ ε p u_k) u := by
  have hid : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), strainColon u u x) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), strainNormSq u x :=
    integral_congr_ae
      (Filter.Eventually.of_forall fun x ↦ (strainNormSq_eq_strainColon_self u x).symm)
  have hw : weightedStrainNormSq (binghamPowerLawViscosity ν_min ν₀ ε p u_k) u =
      ν_min * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), strainNormSq u x) +
        weightedStrainNormSq (powerLawViscosity ν₀ ε p u_k) u := by
    rw [weightedStrainNormSq_def, weightedStrainNormSq_def, ← integral_const_mul,
      ← integral_add ((integrable_strainNormSq u).const_mul ν_min)
        (integrable_mul_strainNormSq (aestronglyMeasurable_powerLawViscosity ν₀ ε p u_k)
          (Filter.Eventually.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (powerLawViscosity_nonneg hν hε p u_k x)]
            exact powerLawViscosity_le_nuMax hν hε hp u_k x) u)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [binghamPowerLawViscosity_apply, add_mul]
  rw [binghamLinearizedViscousForm_eq ν_min hν hε hp γ u_k u u, hid, hw]
  linarith [linearizedViscousForm_self_le_weightedStrainNormSq hν hε hp hγ u_k u]

/-- **Bingham uniform upper bound**: for `0 ≤ ν_min`, `0 ≤ ν₀`, `0 < ε`, `p ≤ 2`, and `0 ≤ γ`,
`a'_B(u^k)(u, u) ≤ ν_{B, max} ‖Du‖²`. -/
theorem binghamLinearizedViscousForm_self_le_binghamNuMax_mul_norm_sq
    {ν_min ν₀ ε p γ : ℝ} (hmin : 0 ≤ ν_min) (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2)
    (hγ : 0 ≤ γ) (u_k u : SobolevH1Vec Ω) :
    binghamLinearizedViscousForm ν_min ν₀ ε p γ u_k u u ≤
      binghamNuMax ν_min ν₀ ε p * ‖sobolevSymmStrainL u‖ ^ 2 := by
  refine (binghamLinearizedViscousForm_self_le_weightedStrainNormSq
    ν_min hν hε hp hγ u_k u).trans ?_
  exact weightedStrainNormSq_le_mul_norm_symmStrain_sq
    (aestronglyMeasurable_binghamPowerLawViscosity ν_min ν₀ ε p u_k)
    (Filter.Eventually.of_forall fun x ↦
      hmin.trans (binghamPowerLawViscosity_le_and_le ν_min hν hε hp u_k x).1)
    (Filter.Eventually.of_forall fun x ↦
      (binghamPowerLawViscosity_le_and_le ν_min hν hε hp u_k x).2) u

private theorem sobolevH10VecInclL_add (v₁ v₂ : SobolevH10Vec Ω) :
    sobolevH10VecInclL (v₁ + v₂) = sobolevH10VecInclL v₁ + sobolevH10VecInclL v₂ :=
  PiLp.ext fun i ↦ by simp only [sobolevH10VecInclL_apply, PiLp.add_apply]; rfl

private theorem sobolevH10VecInclL_smul (c : ℝ) (v : SobolevH10Vec Ω) :
    sobolevH10VecInclL (c • v) = c • sobolevH10VecInclL v :=
  PiLp.ext fun i ↦ by simp only [sobolevH10VecInclL_apply, PiLp.smul_apply]; rfl

private def binghamLinearizedViscousRight (ν_min : ℝ) {ν₀ ε p : ℝ}
    (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2) (γ : ℝ)
    (u_k : SobolevH1Vec Ω) (du : SobolevH10Vec Ω) :
    SobolevH10Vec Ω →ₗ[ℝ] ℝ where
  toFun v := binghamLinearizedViscousForm ν_min ν₀ ε p γ u_k
    (sobolevH10VecInclL du) (sobolevH10VecInclL v)
  map_add' v₁ v₂ :=
    (congrArg (binghamLinearizedViscousForm ν_min ν₀ ε p γ u_k (sobolevH10VecInclL du))
      (sobolevH10VecInclL_add v₁ v₂)).trans
      (binghamLinearizedViscousForm_add_right ν_min hν hε hp γ u_k
        (sobolevH10VecInclL du) (sobolevH10VecInclL v₁) (sobolevH10VecInclL v₂))
  map_smul' c v :=
    (congrArg (binghamLinearizedViscousForm ν_min ν₀ ε p γ u_k (sobolevH10VecInclL du))
      (sobolevH10VecInclL_smul c v)).trans
      (binghamLinearizedViscousForm_smul_right ν_min ν₀ ε p γ c u_k
        (sobolevH10VecInclL du) (sobolevH10VecInclL v))

private theorem binghamLinearizedViscousRight_add (ν_min : ℝ) {ν₀ ε p : ℝ}
    (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2) (γ : ℝ)
    (u_k : SobolevH1Vec Ω) (du₁ du₂ : SobolevH10Vec Ω) :
    binghamLinearizedViscousRight ν_min hν hε hp γ u_k (du₁ + du₂) =
      binghamLinearizedViscousRight ν_min hν hε hp γ u_k du₁ +
        binghamLinearizedViscousRight ν_min hν hε hp γ u_k du₂ :=
  LinearMap.ext fun v ↦
    (congrArg (fun w ↦ binghamLinearizedViscousForm ν_min ν₀ ε p γ u_k w (sobolevH10VecInclL v))
      (sobolevH10VecInclL_add du₁ du₂)).trans
      (binghamLinearizedViscousForm_add_left ν_min hν hε hp γ u_k
        (sobolevH10VecInclL du₁) (sobolevH10VecInclL du₂) (sobolevH10VecInclL v))

private theorem binghamLinearizedViscousRight_smul (ν_min : ℝ) {ν₀ ε p : ℝ}
    (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2) (γ : ℝ)
    (u_k : SobolevH1Vec Ω) (c : ℝ) (du : SobolevH10Vec Ω) :
    binghamLinearizedViscousRight ν_min hν hε hp γ u_k (c • du) =
      (RingHom.id ℝ) c • binghamLinearizedViscousRight ν_min hν hε hp γ u_k du :=
  LinearMap.ext fun v ↦ by
    change binghamLinearizedViscousForm ν_min ν₀ ε p γ u_k
        (sobolevH10VecInclL (c • du)) (sobolevH10VecInclL v) =
      c * binghamLinearizedViscousForm ν_min ν₀ ε p γ u_k
        (sobolevH10VecInclL du) (sobolevH10VecInclL v)
    exact (congrArg
      (fun w ↦ binghamLinearizedViscousForm ν_min ν₀ ε p γ u_k w (sobolevH10VecInclL v))
      (sobolevH10VecInclL_smul c du)).trans
      (binghamLinearizedViscousForm_smul_left ν_min ν₀ ε p γ c u_k
        (sobolevH10VecInclL du) (sobolevH10VecInclL v))

/-- Bundled symmetric `ℝ`-bilinear linearized Bingham viscous form on `H¹₀(Ω; ℝ^d)`. -/
def binghamLinearizedViscousBilin (ν_min : ℝ) {ν₀ ε p : ℝ}
    (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2) (γ : ℝ) (u_k : SobolevH1Vec Ω) :
    SobolevH10Vec Ω →ₗ[ℝ] SobolevH10Vec Ω →ₗ[ℝ] ℝ where
  toFun := binghamLinearizedViscousRight ν_min hν hε hp γ u_k
  map_add' := binghamLinearizedViscousRight_add ν_min hν hε hp γ u_k
  map_smul' := binghamLinearizedViscousRight_smul ν_min hν hε hp γ u_k

@[simp, grind =]
theorem binghamLinearizedViscousBilin_apply (ν_min : ℝ) {ν₀ ε p : ℝ}
    (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2) (γ : ℝ) (u_k : SobolevH1Vec Ω)
    (du v : SobolevH10Vec Ω) :
    binghamLinearizedViscousBilin ν_min hν hε hp γ u_k du v =
      binghamLinearizedViscousForm ν_min ν₀ ε p γ u_k
        (sobolevH10VecInclL du) (sobolevH10VecInclL v) := by
  rfl

/-- Strict coercivity of `binghamLinearizedViscousBilin` on `H¹₀(Ω; ℝ^d)` over a bounded domain
`Ω ⊆ ℝ^d` when `0 < ν_min`, `0 ≤ ν₀`, `0 < ε`, `p ≤ 2`, `0 ≤ γ`, and `0 ≤ 1 + γ(p - 2)`
(including `p = 1, γ = 1`). -/
theorem binghamLinearizedViscousBilin_pos
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ν_min ν₀ ε p γ : ℝ} (hmin : 0 < ν_min) (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2)
    (hγ : 0 ≤ γ) (hγp : 0 ≤ 1 + γ * (p - 2)) (u_k : SobolevH1Vec Ω)
    {u : SobolevH10Vec Ω} (hu : u ≠ 0) :
    0 < binghamLinearizedViscousBilin ν_min hν hε hp γ u_k u u := by
  rw [binghamLinearizedViscousBilin_apply]
  have hstrain_ne : sobolevSymmStrainL (sobolevH10VecInclL u) ≠ 0 :=
    fun h0 ↦ hu (eq_zero_of_sobolevSymmStrainL_eq_zero hb h0)
  have hpos : 0 < ν_min * ‖sobolevSymmStrainL (sobolevH10VecInclL u)‖ ^ 2 :=
    mul_pos hmin (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hstrain_ne))
  exact lt_of_lt_of_le hpos
    (mul_norm_symmStrain_sq_le_binghamLinearizedViscousForm_self
      ν_min hν hε hp hγ hγp u_k (sobolevH10VecInclL u))

end BinghamForms

/-! ### Section 2: Discrete Bingham Matrices and Section 3 Eigenvalue Bounds (Eqs. (18)--(19)) -/

section BinghamMatricesAndBounds

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
variable {ι κ : Type*}

/-- Discrete linearized Bingham viscous stiffness matrix
`A_{B, i, j} = a'_B(u^k)(φ_i, φ_j)`. -/
def binghamViscousMatrix (ν_min ν₀ ε p γ : ℝ) (u_k : SobolevH1Vec Ω)
    (φ : ι → SobolevH10Vec Ω) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    binghamLinearizedViscousForm ν_min ν₀ ε p γ u_k
      (sobolevH10VecInclL (φ i)) (sobolevH10VecInclL (φ j))

@[simp, grind =]
theorem binghamViscousMatrix_apply (ν_min ν₀ ε p γ : ℝ) (u_k : SobolevH1Vec Ω)
    (φ : ι → SobolevH10Vec Ω) (i j : ι) :
    binghamViscousMatrix ν_min ν₀ ε p γ u_k φ i j =
      binghamLinearizedViscousForm ν_min ν₀ ε p γ u_k
        (sobolevH10VecInclL (φ i)) (sobolevH10VecInclL (φ j)) := by
  rfl

/-- Symmetry of `binghamViscousMatrix`. -/
theorem isSymm_binghamViscousMatrix (ν_min ν₀ ε p γ : ℝ) (u_k : SobolevH1Vec Ω)
    (φ : ι → SobolevH10Vec Ω) :
    (binghamViscousMatrix ν_min ν₀ ε p γ u_k φ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, binghamViscousMatrix_apply]
  exact binghamLinearizedViscousForm_symm ν_min ν₀ ε p γ u_k _ _

private theorem incl_finset_sum_smul_b (s : Finset ι) (v : ι → ℝ) (φ : ι → SobolevH10Vec Ω) :
    ∑ i ∈ s, v i • sobolevH10VecInclL (φ i) = sobolevH10VecInclL (∑ i ∈ s, v i • φ i) := by
  classical
  refine PiLp.ext fun k ↦ ?_
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, PiLp.add_apply, PiLp.smul_apply,
      sobolevH10VecInclL_apply] at ih ⊢
    rw [ih]
    rfl

private theorem sobolevH1_bilin_sum_right_b {F : SobolevH1Vec Ω → SobolevH1Vec Ω → ℝ}
    (hsymm : ∀ u w, F u w = F w u) (hadd : ∀ u₁ u₂ w, F (u₁ + u₂) w = F u₁ w + F u₂ w)
    (hzero : ∀ w, F 0 w = 0) (hsmul : ∀ (c : ℝ) u w, F (c • u) w = c * F u w)
    (u : SobolevH1Vec Ω) {t : Finset ι} (v : ι → ℝ) (e : ι → SobolevH1Vec Ω) :
    F u (∑ j ∈ t, v j • e j) = ∑ j ∈ t, F u (e j) * v j := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty, hsymm u 0, hzero, Finset.sum_empty]
  | insert j t hj iht =>
    rw [Finset.sum_insert hj, hsymm u (v j • e j + ∑ x ∈ t, v x • e x), hadd, hsmul,
      hsymm (e j) u, hsymm (∑ x ∈ t, v x • e x) u, iht, Finset.sum_insert hj]
    ring

private theorem sobolevH1_symm_bilin_sum_pair_b {F : SobolevH1Vec Ω → SobolevH1Vec Ω → ℝ}
    (hsymm : ∀ u w, F u w = F w u) (hadd : ∀ u₁ u₂ w, F (u₁ + u₂) w = F u₁ w + F u₂ w)
    (hzero : ∀ w, F 0 w = 0) (hsmul : ∀ (c : ℝ) u w, F (c • u) w = c * F u w)
    {s t : Finset ι} (v : ι → ℝ) (e : ι → SobolevH1Vec Ω) :
    F (∑ i ∈ s, v i • e i) (∑ j ∈ t, v j • e j) =
      ∑ i ∈ s, v i * ∑ j ∈ t, F (e i) (e j) * v j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hzero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, hadd, hsmul, ih, Finset.sum_insert hi,
      sobolevH1_bilin_sum_right_b hsymm hadd hzero hsmul]

/-- Quadratic-form evaluation `v ⬝ᵥ (A_B *ᵥ v) = a'_B(u^k)(v_h, v_h)`. -/
theorem dotProduct_binghamViscousMatrix_mulVec [Fintype ι] {ν_min ν₀ ε p : ℝ}
    (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2) (γ : ℝ)
    (u_k : SobolevH1Vec Ω) (φ : ι → SobolevH10Vec Ω) (v : ι → ℝ) :
    v ⬝ᵥ (binghamViscousMatrix ν_min ν₀ ε p γ u_k φ *ᵥ v) =
      binghamLinearizedViscousForm ν_min ν₀ ε p γ u_k
        (sobolevH10VecInclL (∑ i, v i • φ i)) (sobolevH10VecInclL (∑ i, v i • φ i)) := by
  rw [← incl_finset_sum_smul_b Finset.univ v φ,
    sobolevH1_symm_bilin_sum_pair_b
      (binghamLinearizedViscousForm_symm ν_min ν₀ ε p γ u_k)
      (binghamLinearizedViscousForm_add_left ν_min hν hε hp γ u_k)
      (binghamLinearizedViscousForm_zero_left ν_min ν₀ ε p γ u_k)
      (fun c u w ↦ binghamLinearizedViscousForm_smul_left ν_min ν₀ ε p γ c u_k u w)]
  simp only [dotProduct, Matrix.mulVec, binghamViscousMatrix_apply]

/-- Positive definiteness of `binghamViscousMatrix` on bounded domains for linearly independent `φ`
whenever `0 < ν_min`, `0 ≤ ν₀`, `0 < ε`, `p ≤ 2`, `0 ≤ γ`, and `0 ≤ 1 + γ(p - 2)`
(including `p = 1, γ = 1`). -/
theorem posDef_binghamViscousMatrix [Finite ι]
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ν_min ν₀ ε p γ : ℝ} (hmin : 0 < ν_min) (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2)
    (hγ : 0 ≤ γ) (hγp : 0 ≤ 1 + γ * (p - 2)) (u_k : SobolevH1Vec Ω)
    {φ : ι → SobolevH10Vec Ω} (hφ : LinearIndependent ℝ φ) :
    (binghamViscousMatrix ν_min ν₀ ε p γ u_k φ).PosDef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    ((Matrix.conjTranspose_eq_transpose_of_trivial _).trans
      (isSymm_binghamViscousMatrix ν_min ν₀ ε p γ u_k φ)) fun v hv ↦ ?_
  rw [star_trivial, dotProduct_binghamViscousMatrix_mulVec hν hε hp γ u_k φ v,
    ← binghamLinearizedViscousBilin_apply ν_min hν hε hp γ u_k]
  have hu_ne : (∑ i, v i • φ i) ≠ 0 := fun h0 ↦
    hv (funext fun i ↦ Fintype.linearIndependent_iff.mp hφ v h0 i)
  exact binghamLinearizedViscousBilin_pos hb hmin hν hε hp hγ hγp u_k hu_ne

/-- Discrete Bingham-viscosity-weighted strain Gram matrix
`A_{ν_B, D, i, j} = (ν_B(Du^k) Dφ_i, Dφ_j)_Ω`. -/
def binghamWeightedStrainInnerMatrix (ν_min ν₀ ε p : ℝ) (u_k : SobolevH1Vec Ω)
    (φ : ι → SobolevH10Vec Ω) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    weightedStrainForm (binghamPowerLawViscosity ν_min ν₀ ε p u_k)
      (sobolevH10VecInclL (φ i)) (sobolevH10VecInclL (φ j))

@[simp, grind =]
theorem binghamWeightedStrainInnerMatrix_apply (ν_min ν₀ ε p : ℝ) (u_k : SobolevH1Vec Ω)
    (φ : ι → SobolevH10Vec Ω) (i j : ι) :
    binghamWeightedStrainInnerMatrix ν_min ν₀ ε p u_k φ i j =
      weightedStrainForm (binghamPowerLawViscosity ν_min ν₀ ε p u_k)
        (sobolevH10VecInclL (φ i)) (sobolevH10VecInclL (φ j)) := by
  rfl

/-- Symmetry of `binghamWeightedStrainInnerMatrix`. -/
theorem isSymm_binghamWeightedStrainInnerMatrix (ν_min ν₀ ε p : ℝ) (u_k : SobolevH1Vec Ω)
    (φ : ι → SobolevH10Vec Ω) :
    (binghamWeightedStrainInnerMatrix ν_min ν₀ ε p u_k φ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, binghamWeightedStrainInnerMatrix_apply]
  exact weightedStrainForm_symm _ _ _

/-- Quadratic-form evaluation `v ⬝ᵥ (A_{ν_B, D} *ᵥ v) = ‖ν_B^{1/2} D v_h‖²`. -/
theorem dotProduct_binghamWeightedStrainInnerMatrix_mulVec [Fintype ι] {ν_min ν₀ ε p : ℝ}
    (hmin : 0 ≤ ν_min) (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2)
    (u_k : SobolevH1Vec Ω) (φ : ι → SobolevH10Vec Ω) (v : ι → ℝ) :
    v ⬝ᵥ (binghamWeightedStrainInnerMatrix ν_min ν₀ ε p u_k φ *ᵥ v) =
      weightedStrainNormSq (binghamPowerLawViscosity ν_min ν₀ ε p u_k)
        (sobolevH10VecInclL (∑ i, v i • φ i)) := by
  let b := weightedStrainBilin
    (aestronglyMeasurable_binghamPowerLawViscosity ν_min ν₀ ε p u_k)
    (ae_norm_binghamPowerLawViscosity_le_binghamNuMax hmin hν hε hp u_k)
  have h1 := Matrix.dotProduct_mulVec_galerkinStiffness b φ v v
  have hmat : Matrix.galerkinStiffness b φ =
      binghamWeightedStrainInnerMatrix ν_min ν₀ ε p u_k φ := by
    ext i j
    simp only [Matrix.galerkinStiffness_apply, b, weightedStrainBilin_apply,
      binghamWeightedStrainInnerMatrix_apply]
    exact weightedStrainForm_symm _ _ _
  rw [hmat] at h1
  exact h1.trans (weightedStrainBilin_self _ _ _)

/-- Positive definiteness of `binghamWeightedStrainInnerMatrix` for `0 < ν_min`, `0 ≤ ν₀`,
`0 < ε`, `p ≤ 2`, bounded `Ω`, and linearly independent `φ`. -/
theorem posDef_binghamWeightedStrainInnerMatrix [Finite ι]
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ν_min ν₀ ε p : ℝ} (hmin : 0 < ν_min) (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2)
    (u_k : SobolevH1Vec Ω) {φ : ι → SobolevH10Vec Ω} (hφ : LinearIndependent ℝ φ) :
    (binghamWeightedStrainInnerMatrix ν_min ν₀ ε p u_k φ).PosDef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hm := aestronglyMeasurable_binghamPowerLawViscosity ν_min ν₀ ε p u_k
  have hbd := ae_norm_binghamPowerLawViscosity_le_binghamNuMax hmin.le hν hε hp u_k
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    ((Matrix.conjTranspose_eq_transpose_of_trivial _).trans
      (isSymm_binghamWeightedStrainInnerMatrix ν_min ν₀ ε p u_k φ)) fun v hv ↦ ?_
  rw [star_trivial, dotProduct_binghamWeightedStrainInnerMatrix_mulVec hmin.le hν hε hp u_k φ v,
    ← weightedStrainBilin_self hm hbd]
  have hu_ne : (∑ i, v i • φ i) ≠ 0 := fun h0 ↦
    hv (funext fun i ↦ Fintype.linearIndependent_iff.mp hφ v h0 i)
  exact weightedStrainBilin_pos hb hm hmin
    (Filter.Eventually.of_forall fun x ↦
      (binghamPowerLawViscosity_le_and_le ν_min hν hε hp u_k x).1)
    (Filter.Eventually.of_forall fun x ↦
      (binghamPowerLawViscosity_le_and_le ν_min hν hε hp u_k x).2)
    hbd hu_ne

/-- Discrete Bingham-viscosity-scaled pressure mass matrix
`M_{ν_B, i, j} = (ν_B(Du^k)⁻¹ ψ_i, ψ_j)_Ω` (`\label{eq:Mnumatrix}`, eq. (19)). -/
def binghamWeightedPressureMassMatrix (ν_min ν₀ ε p : ℝ) (u_k : SobolevH1Vec Ω)
    (ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) : Matrix κ κ ℝ :=
  Matrix.of fun i j ↦
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (binghamPowerLawViscosity ν_min ν₀ ε p u_k x)⁻¹ * (ψ i x * ψ j x)

@[simp, grind =]
theorem binghamWeightedPressureMassMatrix_apply (ν_min ν₀ ε p : ℝ) (u_k : SobolevH1Vec Ω)
    (ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (i j : κ) :
    binghamWeightedPressureMassMatrix ν_min ν₀ ε p u_k ψ i j =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (binghamPowerLawViscosity ν_min ν₀ ε p u_k x)⁻¹ * (ψ i x * ψ j x) := by
  rfl

/-- Symmetry of `binghamWeightedPressureMassMatrix`. -/
theorem isSymm_binghamWeightedPressureMassMatrix (ν_min ν₀ ε p : ℝ) (u_k : SobolevH1Vec Ω)
    (ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    (binghamWeightedPressureMassMatrix ν_min ν₀ ε p u_k ψ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, binghamWeightedPressureMassMatrix_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  ring

/-- Quadratic-form evaluation `q ⬝ᵥ (M_{ν_B} *ᵥ q) = ‖ν_B^{-1/2} q_h‖²`. -/
theorem dotProduct_binghamWeightedPressureMassMatrix_mulVec [Fintype κ] {ν_min ν₀ ε p : ℝ}
    (hmin : 0 < ν_min) (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2) (u_k : SobolevH1Vec Ω)
    (ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (q : κ → ℝ) :
    q ⬝ᵥ (binghamWeightedPressureMassMatrix ν_min ν₀ ε p u_k ψ *ᵥ q) =
      invWeightedL2NormSq (binghamPowerLawViscosity ν_min ν₀ ε p u_k) (∑ i, q i • ψ i) := by
  let b := invWeightedPressureBilin
    (aestronglyMeasurable_binghamPowerLawViscosity ν_min ν₀ ε p u_k) hmin
    (Filter.Eventually.of_forall fun x ↦
      (binghamPowerLawViscosity_le_and_le ν_min hν hε hp u_k x).1)
  have h1 := Matrix.dotProduct_mulVec_galerkinStiffness b ψ q q
  have hmat : Matrix.galerkinStiffness b ψ =
      binghamWeightedPressureMassMatrix ν_min ν₀ ε p u_k ψ := by
    ext i j
    simp only [Matrix.galerkinStiffness_apply, b, invWeightedPressureBilin_apply,
      binghamWeightedPressureMassMatrix_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    ring
  rw [hmat] at h1
  exact h1.trans (invWeightedPressureBilin_self _ _ _ _)

private lemma ae_bingham_lo {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ν_min : ℝ) {ν₀ ε p : ℝ} (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2) (u_k : SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ν_min ≤ binghamPowerLawViscosity ν_min ν₀ ε p u_k x :=
  Filter.Eventually.of_forall fun x ↦ (binghamPowerLawViscosity_le_and_le ν_min hν hε hp u_k x).1

private lemma ae_bingham_hi {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ν_min : ℝ) {ν₀ ε p : ℝ} (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2) (u_k : SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      binghamPowerLawViscosity ν_min ν₀ ε p u_k x ≤ binghamNuMax ν_min ν₀ ε p :=
  Filter.Eventually.of_forall fun x ↦ (binghamPowerLawViscosity_le_and_le ν_min hν hε hp u_k x).2

/-- Positive definiteness of `binghamWeightedPressureMassMatrix` for `0 < ν_min`, `0 ≤ ν₀`,
`0 < ε`, `p ≤ 2`, and linearly independent `ψ`. -/
theorem posDef_binghamWeightedPressureMassMatrix [Finite κ] {ν_min ν₀ ε p : ℝ}
    (hmin : 0 < ν_min) (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2) (u_k : SobolevH1Vec Ω)
    {ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hψ : LinearIndependent ℝ ψ) :
    (binghamWeightedPressureMassMatrix ν_min ν₀ ε p u_k ψ).PosDef := by
  let _ : Fintype κ := Fintype.ofFinite κ
  have hm := aestronglyMeasurable_binghamPowerLawViscosity ν_min ν₀ ε p u_k
  have hlo := ae_bingham_lo ν_min hν hε hp u_k
  have hhi := ae_bingham_hi ν_min hν hε hp u_k
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    ((Matrix.conjTranspose_eq_transpose_of_trivial _).trans
      (isSymm_binghamWeightedPressureMassMatrix ν_min ν₀ ε p u_k ψ)) fun q hq ↦ ?_
  rw [star_trivial, dotProduct_binghamWeightedPressureMassMatrix_mulVec hmin hν hε hp u_k ψ q,
    ← invWeightedPressureBilin_self hm hmin hlo]
  have hq_ne : (∑ i, q i • ψ i) ≠ 0 := fun h0 ↦
    hq (funext fun i ↦ Fintype.linearIndependent_iff.mp hψ q h0 i)
  exact invWeightedPressureBilin_pos hm hmin hlo hhi hq_ne

/-- Discrete Bingham Stokes Schur complement `S_B = B A_B⁻¹ Bᵀ`. -/
def binghamSchurMatrix [Fintype ι] [DecidableEq ι] (ν_min ν₀ ε p γ : ℝ)
    (u_k : SobolevH1Vec Ω) (φ : ι → SobolevH10Vec Ω)
    (ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) : Matrix κ κ ℝ :=
  schurMatrix (binghamViscousMatrix ν_min ν₀ ε p γ u_k φ) (stokesDivMatrix φ ψ)

theorem binghamSchurMatrix_def [Fintype ι] [DecidableEq ι] (ν_min ν₀ ε p γ : ℝ)
    (u_k : SobolevH1Vec Ω) (φ : ι → SobolevH10Vec Ω)
    (ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    binghamSchurMatrix ν_min ν₀ ε p γ u_k φ ψ =
      schurMatrix (binghamViscousMatrix ν_min ν₀ ε p γ u_k φ) (stokesDivMatrix φ ψ) := by rfl

/-- Symmetry of `binghamSchurMatrix`. -/
theorem isSymm_binghamSchurMatrix [Fintype ι] [DecidableEq ι] (ν_min ν₀ ε p γ : ℝ)
    (u_k : SobolevH1Vec Ω) (φ : ι → SobolevH10Vec Ω)
    (ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    (binghamSchurMatrix ν_min ν₀ ε p γ u_k φ ψ).IsSymm :=
  isSymm_schurMatrix (isSymm_binghamViscousMatrix ν_min ν₀ ε p γ u_k φ) _

/-- Basis-independent discrete Bingham-viscosity-weighted inf--sup constant `c_B`
(`\label{eq:nu_infsup}`) on conforming subspaces `V_h ≤ H¹₀(Ω; ℝ^d)` and `Q_h ≤ L²(Ω)`. -/
def discreteBinghamWeightedInfSupConst (ν_min ν₀ ε p : ℝ) (u_k : SobolevH1Vec Ω)
    (V_h : Submodule ℝ (SobolevH10Vec Ω))
    (Q_h : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))) : ℝ :=
  sInf (Set.range fun q : {q : Q_h // q ≠ 0} ↦
    sSup (Set.range fun u : {u : V_h // u ≠ 0} ↦
      ⟪sobolevDivH10L (u.1 : SobolevH10Vec Ω),
        (q.1 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))⟫_ℝ /
        (Real.sqrt (weightedStrainNormSq (binghamPowerLawViscosity ν_min ν₀ ε p u_k)
            (sobolevH10VecInclL (u.1 : SobolevH10Vec Ω))) *
          Real.sqrt (invWeightedL2NormSq (binghamPowerLawViscosity ν_min ν₀ ε p u_k)
            (q.1 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))))))

private def bVelSpanEquiv [Fintype ι] {φ : ι → SobolevH10Vec Ω} (hφ : LinearIndependent ℝ φ) :
    (ι → ℝ) ≃ Submodule.span ℝ (Set.range φ) :=
  Equiv.ofBijective
    (fun v ↦ ⟨∑ i, v i • φ i,
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩)
    ⟨fun v₁ v₂ h ↦ by
      have hsub : ∑ i, (v₁ i - v₂ i) • φ i = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
        exact congrArg Subtype.val h
      ext i
      exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hφ (fun i ↦ v₁ i - v₂ i) hsub i),
     fun u ↦ by
      obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp u.2
      exact ⟨v, Subtype.ext hv⟩⟩

private theorem bVelSpanEquiv_apply [Fintype ι] {φ : ι → SobolevH10Vec Ω}
    (hφ : LinearIndependent ℝ φ) (v : ι → ℝ) :
    ((bVelSpanEquiv hφ v : Submodule.span ℝ (Set.range φ)) : SobolevH10Vec Ω) =
      ∑ i, v i • φ i :=
  congrArg Subtype.val (Equiv.ofBijective_apply _ _ v)

private theorem bVelSpanEquiv_eq_zero_iff [Fintype ι] {φ : ι → SobolevH10Vec Ω}
    (hφ : LinearIndependent ℝ φ) (v : ι → ℝ) :
    bVelSpanEquiv hφ v = 0 ↔ v = 0 :=
  ⟨fun h0 ↦ funext fun i ↦ Fintype.linearIndependent_iff.mp hφ v
      ((bVelSpanEquiv_apply hφ v).symm.trans (congrArg Subtype.val h0)) i,
   fun h0 ↦ by subst h0; apply Subtype.ext; rw [bVelSpanEquiv_apply]; simp⟩

private def bPressSpanEquiv [Fintype κ]
    {ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hψ : LinearIndependent ℝ ψ) :
    (κ → ℝ) ≃ Submodule.span ℝ (Set.range ψ) :=
  Equiv.ofBijective
    (fun q ↦ ⟨∑ i, q i • ψ i,
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩)
    ⟨fun q₁ q₂ h ↦ by
      have hsub : ∑ i, (q₁ i - q₂ i) • ψ i = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
        exact congrArg Subtype.val h
      ext i
      exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hψ (fun i ↦ q₁ i - q₂ i) hsub i),
     fun u ↦ by
      obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp u.2
      exact ⟨q, Subtype.ext hq⟩⟩

private theorem bPressSpanEquiv_apply [Fintype κ]
    {ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hψ : LinearIndependent ℝ ψ) (q : κ → ℝ) :
    ((bPressSpanEquiv hψ q : Submodule.span ℝ (Set.range ψ)) :
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) =
      ∑ i, q i • ψ i :=
  congrArg Subtype.val (Equiv.ofBijective_apply _ _ q)

private theorem bPressSpanEquiv_eq_zero_iff [Fintype κ]
    {ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hψ : LinearIndependent ℝ ψ) (q : κ → ℝ) :
    bPressSpanEquiv hψ q = 0 ↔ q = 0 :=
  ⟨fun h0 ↦ funext fun i ↦ Fintype.linearIndependent_iff.mp hψ q
      ((bPressSpanEquiv_apply hψ q).symm.trans (congrArg Subtype.val h0)) i,
   fun h0 ↦ by subst h0; apply Subtype.ext; rw [bPressSpanEquiv_apply]; simp⟩

private theorem sSup_range_comp_equiv_b {α β : Type*} (e : α ≃ β) (f : β → ℝ) :
    sSup (Set.range fun a ↦ f (e a)) = sSup (Set.range f) := by
  congr 1; ext y
  exact ⟨fun ⟨a, h⟩ ↦ ⟨e a, h⟩, fun ⟨b, h⟩ ↦ ⟨e.symm b, by simpa using h⟩⟩

private theorem sInf_range_comp_equiv_b {α β : Type*} (e : α ≃ β) (f : β → ℝ) :
    sInf (Set.range fun a ↦ f (e a)) = sInf (Set.range f) := by
  congr 1; ext y
  exact ⟨fun ⟨a, h⟩ ↦ ⟨e a, h⟩, fun ⟨b, h⟩ ↦ ⟨e.symm b, by simpa using h⟩⟩

/-- **Basis representation of `discreteBinghamWeightedInfSupConst`**: equals `Matrix.algInfSup`
of `stokesDivMatrix`, `binghamWeightedStrainInnerMatrix`, and
`binghamWeightedPressureMassMatrix`. -/
theorem discreteBinghamWeightedInfSupConst_eq_algInfSup [Fintype ι] [Fintype κ]
    {ν_min ν₀ ε p : ℝ} (hmin : 0 < ν_min) (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2)
    (u_k : SobolevH1Vec Ω)
    {φ : ι → SobolevH10Vec Ω} (hφ : LinearIndependent ℝ φ)
    {ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hψ : LinearIndependent ℝ ψ) :
    discreteBinghamWeightedInfSupConst ν_min ν₀ ε p u_k
        (Submodule.span ℝ (Set.range φ)) (Submodule.span ℝ (Set.range ψ)) =
      Matrix.algInfSup (stokesDivMatrix φ ψ)
        (binghamWeightedStrainInnerMatrix ν_min ν₀ ε p u_k φ)
        (binghamWeightedPressureMassMatrix ν_min ν₀ ε p u_k ψ) := by
  rw [← algInfSup_neg_left (stokesDivMatrix φ ψ)
    (binghamWeightedStrainInnerMatrix ν_min ν₀ ε p u_k φ)
    (binghamWeightedPressureMassMatrix ν_min ν₀ ε p u_k ψ)]
  conv_lhs => rw [discreteBinghamWeightedInfSupConst]
  conv_rhs =>
    rw [Matrix.algInfSup_def (-stokesDivMatrix φ ψ)
      (binghamWeightedStrainInnerMatrix ν_min ν₀ ε p u_k φ)
      (binghamWeightedPressureMassMatrix ν_min ν₀ ε p u_k ψ)]
  let eQ : {q : κ → ℝ // q ≠ 0} ≃ {q : Submodule.span ℝ (Set.range ψ) // q ≠ 0} :=
    Equiv.subtypeEquiv (bPressSpanEquiv hψ) fun q ↦
      not_congr (bPressSpanEquiv_eq_zero_iff hψ q).symm
  let eV : {v : ι → ℝ // v ≠ 0} ≃ {u : Submodule.span ℝ (Set.range φ) // u ≠ 0} :=
    Equiv.subtypeEquiv (bVelSpanEquiv hφ) fun v ↦
      not_congr (bVelSpanEquiv_eq_zero_iff hφ v).symm
  rw [← sInf_range_comp_equiv_b eQ]
  simp_rw [← sSup_range_comp_equiv_b eV]
  refine congrArg sInf (congrArg Set.range (funext fun q ↦
    congrArg sSup (congrArg Set.range (funext fun v ↦ ?_))))
  have heV : ((eV v).1 : SobolevH10Vec Ω) = ∑ i, v.1 i • φ i := bVelSpanEquiv_apply hφ v.1
  have heQ : ((eQ q).1 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) =
      ∑ i, q.1 i • ψ i := bPressSpanEquiv_apply hψ q.1
  simp only [heV, heQ, dotProduct_neg_stokesDivMatrix_transpose_mulVec,
    dotProduct_binghamWeightedStrainInnerMatrix_mulVec hmin.le hν hε hp u_k φ v.1,
    dotProduct_binghamWeightedPressureMassMatrix_mulVec hmin hν hε hp u_k ψ q.1]

/-- Positivity `0 < discreteBinghamWeightedInfSupConst ν_min ν₀ ε p u_k (span φ) (span ψ)` on
bounded domains whenever `κ` is nonempty, `φ` and `ψ` are linearly independent, and
`stokesDivMatrix φ ψ` has full row rank. -/
theorem discreteBinghamWeightedInfSupConst_pos [Fintype ι] [Finite κ] [Nonempty κ]
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ν_min ν₀ ε p : ℝ} (hmin : 0 < ν_min) (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2)
    (u_k : SobolevH1Vec Ω)
    {φ : ι → SobolevH10Vec Ω} (hφ : LinearIndependent ℝ φ)
    {ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hψ : LinearIndependent ℝ ψ)
    (hB : (stokesDivMatrix φ ψ).HasFullRowRank) :
    0 < discreteBinghamWeightedInfSupConst ν_min ν₀ ε p u_k
      (Submodule.span ℝ (Set.range φ)) (Submodule.span ℝ (Set.range ψ)) := by
  let _ : Fintype κ := Fintype.ofFinite κ
  rw [discreteBinghamWeightedInfSupConst_eq_algInfSup hmin hν hε hp u_k hφ hψ]
  exact Matrix.algInfSup_pos hB
    (posDef_binghamWeightedStrainInnerMatrix hb hmin hν hε hp u_k hφ)
    (posDef_binghamWeightedPressureMassMatrix hmin hν hε hp u_k hψ)

private theorem dotProduct_binghamSchurMatrix_le_of_bilin [Nonempty ι] [Fintype ι]
    [DecidableEq ι] [Fintype κ]
    {V Q : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup Q] [Module ℝ Q]
    {ν_min ν₀ ε p : ℝ} (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2) (γ : ℝ)
    (u_k : SobolevH1Vec Ω) {φ : ι → SobolevH10Vec Ω}
    {ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (bφ : Module.Basis ι ℝ V) (bψ : Module.Basis κ ℝ Q)
    (ιV : V →ₗ[ℝ] SobolevH10Vec Ω) (hιV : ∀ i : ι, ιV (bφ i) = φ i)
    (ιQ : Q →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hιQ : ∀ j : κ, ιQ (bψ j) = ψ j)
    {m : Q →ₗ[ℝ] Q →ₗ[ℝ] ℝ}
    (hA : (binghamViscousMatrix ν_min ν₀ ε p γ u_k φ).PosDef) {β : ℝ}
    (hbilin : ∀ (v_h : V) (q_h : Q),
      (divPressureForm (sobolevH10VecInclL (ιV v_h)) (ιQ q_h)) ^ 2 ≤
        β * binghamLinearizedViscousForm ν_min ν₀ ε p γ u_k
              (sobolevH10VecInclL (ιV v_h)) (sobolevH10VecInclL (ιV v_h)) *
          m q_h q_h)
    (q : κ → ℝ) :
    q ⬝ᵥ (binghamSchurMatrix ν_min ν₀ ε p γ u_k φ ψ *ᵥ q) ≤
      β * (q ⬝ᵥ (Matrix.galerkinStiffness m bψ *ᵥ q)) := by
  let aV : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    (binghamLinearizedViscousBilin ν_min hν hε hp γ u_k).compl₁₂ ιV ιV
  let bVQ : V →ₗ[ℝ] Q →ₗ[ℝ] ℝ := (divPressureBilin Ω).compl₁₂ ιV ιQ
  have hA_gal : Matrix.galerkinStiffness aV bφ = binghamViscousMatrix ν_min ν₀ ε p γ u_k φ := by
    ext i j
    simp only [Matrix.galerkinStiffness_apply, aV, LinearMap.compl₁₂_apply,
      binghamLinearizedViscousBilin_apply, binghamViscousMatrix_apply, hιV]
    exact binghamLinearizedViscousForm_symm ν_min ν₀ ε p γ u_k _ _
  have hdiv_gal : (Matrix.of fun i j ↦ bVQ (bφ j) (bψ i)) = stokesDivMatrix φ ψ := by
    ext i j
    simp only [Matrix.of_apply, bVQ, LinearMap.compl₁₂_apply, divPressureBilin_apply,
      divPressureForm_def, sobolevDivH10L_apply, stokesDivMatrix_apply, hιV, hιQ]
  have hA_pos : (Matrix.galerkinStiffness aV bφ).PosDef := by rwa [hA_gal]
  have hbilin' : ∀ (v_h : V) (q_h : Q), (bVQ v_h q_h) ^ 2 ≤ β * aV v_h v_h * m q_h q_h := by
    intro v_h q_h
    simpa only [bVQ, aV, LinearMap.compl₁₂_apply, divPressureBilin_apply,
      binghamLinearizedViscousBilin_apply] using hbilin v_h q_h
  have hup := dotProduct_schurMatrix_galerkin_le_mul_of_bilin bφ bψ hA_pos hbilin' q
  dsimp only at hup
  rw [hA_gal, hdiv_gal, ← binghamSchurMatrix_def] at hup
  exact hup

private theorem dotProduct_binghamSchurMatrix_le_of_span_bilin [Nonempty ι] [Fintype ι]
    [DecidableEq ι] [Fintype κ]
    {ν_min ν₀ ε p : ℝ} (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2) (γ : ℝ)
    (u_k : SobolevH1Vec Ω)
    {φ : ι → SobolevH10Vec Ω} (hφ : LinearIndependent ℝ φ)
    {ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hψ : LinearIndependent ℝ ψ)
    (m : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →ₗ[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →ₗ[ℝ] ℝ)
    (M : Matrix κ κ ℝ) (hM_eq : ∀ i j : κ, m (ψ j) (ψ i) = M i j)
    (hA : (binghamViscousMatrix ν_min ν₀ ε p γ u_k φ).PosDef) {β : ℝ}
    (hbilin : ∀ (v : SobolevH10Vec Ω)
      (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
      (divPressureForm (sobolevH10VecInclL v) q) ^ 2 ≤
        β * binghamLinearizedViscousForm ν_min ν₀ ε p γ u_k
              (sobolevH10VecInclL v) (sobolevH10VecInclL v) *
          m q q)
    (q : κ → ℝ) :
    q ⬝ᵥ (binghamSchurMatrix ν_min ν₀ ε p γ u_k φ ψ *ᵥ q) ≤ β * (q ⬝ᵥ (M *ᵥ q)) := by
  let V_h := Submodule.span ℝ (Set.range φ)
  let Q_h := Submodule.span ℝ (Set.range ψ)
  have hbφ (i : ι) : ((Module.Basis.span hφ) i : SobolevH10Vec Ω) = φ i :=
    congrArg Subtype.val (Module.Basis.span_apply hφ i)
  have hbψ (i : κ) :
      ((Module.Basis.span hψ) i : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) =
        ψ i :=
    congrArg Subtype.val (Module.Basis.span_apply hψ i)
  have hM_gal : Matrix.galerkinStiffness
      (m.compl₁₂ Q_h.subtype Q_h.subtype) (Module.Basis.span hψ) = M := by
    ext i j
    simp only [Matrix.galerkinStiffness_apply, LinearMap.compl₁₂_apply,
      Submodule.coe_subtype, hbψ, hM_eq]
  have hup := dotProduct_binghamSchurMatrix_le_of_bilin hν hε hp γ u_k
    (Module.Basis.span hφ) (Module.Basis.span hψ) V_h.subtype hbφ Q_h.subtype hbψ
    (m := m.compl₁₂ Q_h.subtype Q_h.subtype) hA (fun v_h q_h ↦ hbilin v_h.1 q_h.1) q
  rwa [hM_gal] at hup

private lemma sq_inner_sobolevDivH10L_le_b
    (v : SobolevH10Vec Ω) (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ⟪sobolevDivH10L v, q⟫_ℝ ^ 2 ≤ ‖sobolevDivH10L v‖ ^ 2 * ‖q‖ ^ 2 := by
  have habs : |⟪sobolevDivH10L v, q⟫_ℝ| ≤ ‖sobolevDivH10L v‖ * ‖q‖ :=
    abs_real_inner_le_norm (sobolevDivH10L v) q
  calc ⟪sobolevDivH10L v, q⟫_ℝ ^ 2
      = |⟪sobolevDivH10L v, q⟫_ℝ| ^ 2 := (sq_abs _).symm
    _ ≤ (‖sobolevDivH10L v‖ * ‖q‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = ‖sobolevDivH10L v‖ ^ 2 * ‖q‖ ^ 2 := mul_pow _ _ 2

private lemma sq_le_mul_div_of_le_b {α ip nd_sq ns_sq L W : ℝ} (hα : 0 < α) (hW : 0 ≤ W)
    (h1 : ip ^ 2 ≤ nd_sq * W) (h2 : nd_sq ≤ ns_sq) (h3 : α * ns_sq ≤ L) :
    ip ^ 2 ≤ (1 / α) * L * W := by
  have hmul : α * ip ^ 2 ≤ L * W :=
    calc α * ip ^ 2 ≤ α * (nd_sq * W) := mul_le_mul_of_nonneg_left h1 hα.le
      _ ≤ α * (ns_sq * W) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hW) hα.le
      _ = (α * ns_sq) * W := by ring
      _ ≤ L * W := mul_le_mul_of_nonneg_right h3 hW
  calc ip ^ 2 ≤ (L * W) / α := (le_div_iff₀' hα).mpr hmul
    _ = (1 / α) * L * W := by ring

private lemma sq_divPressureForm_eq_sq_inner_divH10_b
    (v : SobolevH10Vec Ω) (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    divPressureForm (sobolevH10VecInclL v) q ^ 2 = ⟪sobolevDivH10L v, q⟫_ℝ ^ 2 :=
  (congrArg (· ^ 2) (divPressureForm_def _ _)).trans
    ((neg_sq _).trans (congrArg (fun x ↦ ⟪x, q⟫_ℝ ^ 2) (sobolevDivH10L_apply v).symm))

private lemma sq_div_le_bingham_mul_norm_sq {ν_min ν₀ ε p γ : ℝ}
    (hmin : 0 < ν_min) (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2) (hγ : 0 ≤ γ)
    (hγp : 0 ≤ 1 + γ * (p - 2)) (u_k : SobolevH1Vec Ω)
    (v : SobolevH10Vec Ω)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    divPressureForm (sobolevH10VecInclL v) q ^ 2 ≤
      (1 / ν_min) * binghamLinearizedViscousForm ν_min ν₀ ε p γ u_k
          (sobolevH10VecInclL v) (sobolevH10VecInclL v) *
        ‖q‖ ^ 2 :=
  le_of_eq_of_le (sq_divPressureForm_eq_sq_inner_divH10_b v q)
    (sq_le_mul_div_of_le_b hmin (sq_nonneg ‖q‖) (sq_inner_sobolevDivH10L_le_b v q)
      (pow_le_pow_left₀ (norm_nonneg _) (norm_div_le_norm_symmStrain v) 2)
      (mul_norm_symmStrain_sq_le_binghamLinearizedViscousForm_self
        ν_min hν hε hp hγ hγp u_k (sobolevH10VecInclL v)))

private lemma sq_div_le_bingham_mul_l2Bilin {ν_min ν₀ ε p γ : ℝ}
    (hmin : 0 < ν_min) (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2) (hγ : 0 ≤ γ)
    (hγp : 0 ≤ 1 + γ * (p - 2)) (u_k : SobolevH1Vec Ω)
    (v : SobolevH10Vec Ω)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    divPressureForm (sobolevH10VecInclL v) q ^ 2 ≤
      (1 / ν_min) * binghamLinearizedViscousForm ν_min ν₀ ε p γ u_k
          (sobolevH10VecInclL v) (sobolevH10VecInclL v) *
        l2PressureBilin Ω q q :=
  le_of_le_of_eq (sq_div_le_bingham_mul_norm_sq hmin hν hε hp hγ hγp u_k v q)
    (congrArg (_ * ·) (l2PressureBilin_self q).symm)

private lemma sq_le_dim_mul_eq_mul_of_le_b {d ip wd ws L W : ℝ} (hW : 0 ≤ W)
    (h1 : ip ^ 2 ≤ wd * W) (h2 : wd ≤ d * ws) (h3 : L = ws) :
    ip ^ 2 ≤ d * L * W := by
  rw [h3]
  calc ip ^ 2 ≤ wd * W := h1
    _ ≤ (d * ws) * W := mul_le_mul_of_nonneg_right h2 hW
    _ = d * ws * W := by ring

private lemma sq_le_of_inv_mul_le_b {b q_sq W : ℝ} (hb : 0 < b) (h : b⁻¹ * q_sq ≤ W) :
    q_sq ≤ b * W := by
  calc q_sq = b * (b⁻¹ * q_sq) := by field_simp [hb.ne']
    _ ≤ b * W := mul_le_mul_of_nonneg_left h hb.le

private lemma sq_le_div_mul_of_inv_norm_sq_b {a b c d_sq nq_sq W : ℝ} (ha : 0 < a) (hc : 0 ≤ c)
    (h1 : d_sq ≤ (1 / a) * c * nq_sq) (h2 : nq_sq ≤ b * W) :
    d_sq ≤ (b / a) * c * W := by
  have hnn : 0 ≤ (1 / a) * c := mul_nonneg (one_div_nonneg.mpr ha.le) hc
  calc d_sq ≤ (1 / a) * c * nq_sq := h1
    _ ≤ (1 / a) * c * (b * W) := mul_le_mul_of_nonneg_left h2 hnn
    _ = (b / a) * c * W := by ring

private lemma sq_div_le_bingham_picard_mul_invWeightedL2 {ν_min ν₀ ε p : ℝ}
    (hmin : 0 < ν_min) (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2) (u_k : SobolevH1Vec Ω)
    (v : SobolevH10Vec Ω)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    divPressureForm (sobolevH10VecInclL v) q ^ 2 ≤
      (d : ℝ) * binghamLinearizedViscousForm ν_min ν₀ ε p 0 u_k
          (sobolevH10VecInclL v) (sobolevH10VecInclL v) *
        invWeightedL2NormSq (binghamPowerLawViscosity ν_min ν₀ ε p u_k) q := by
  have hm := aestronglyMeasurable_binghamPowerLawViscosity ν_min ν₀ ε p u_k
  have hlo := ae_bingham_lo ν_min hν hε hp u_k
  have hhi := ae_bingham_hi ν_min hν hε hp u_k
  have hnn : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ binghamPowerLawViscosity ν_min ν₀ ε p u_k x :=
    hlo.mono fun _ h ↦ hmin.le.trans h
  have hneg : divPressureForm (sobolevH10VecInclL v) q ^ 2 =
      ⟪sobolevDivL (sobolevH10VecInclL v), q⟫_ℝ ^ 2 :=
    (congrArg (· ^ 2) (divPressureForm_def _ _)).trans (neg_sq _)
  have hcs := sq_inner_sobolevDivL_le_weightedDivNormSq_mul_invWeightedL2NormSq
    hm hmin hlo hhi (sobolevH10VecInclL v) q
  have hdiv := weightedDivNormSq_le_dim_mul_weightedStrainNormSq
    hm hnn ⟨binghamNuMax ν_min ν₀ ε p, hhi⟩ (sobolevH10VecInclL v)
  have hpic := binghamLinearizedViscousForm_picard_self ν_min hν hε hp u_k (sobolevH10VecInclL v)
  have hinv_nn := invWeightedL2NormSq_nonneg hnn q
  exact le_of_eq_of_le hneg
    (sq_le_dim_mul_eq_mul_of_le_b hinv_nn hcs hdiv hpic)

private lemma sq_div_le_bingham_mul_invWeightedL2 {ν_min ν₀ ε p γ : ℝ}
    (hmin : 0 < ν_min) (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2) (hγ : 0 ≤ γ)
    (hγp : 0 ≤ 1 + γ * (p - 2)) (u_k : SobolevH1Vec Ω)
    (v : SobolevH10Vec Ω)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    divPressureForm (sobolevH10VecInclL v) q ^ 2 ≤
      (binghamNuMax ν_min ν₀ ε p / ν_min) * binghamLinearizedViscousForm ν_min ν₀ ε p γ u_k
          (sobolevH10VecInclL v) (sobolevH10VecInclL v) *
        invWeightedL2NormSq (binghamPowerLawViscosity ν_min ν₀ ε p u_k) q := by
  have hm := aestronglyMeasurable_binghamPowerLawViscosity ν_min ν₀ ε p u_k
  have hlo := ae_bingham_lo ν_min hν hε hp u_k
  have hhi := ae_bingham_hi ν_min hν hε hp u_k
  have hdiv_sq := sq_div_le_bingham_mul_norm_sq hmin hν hε hp hγ hγp u_k v q
  have hq_le := inv_mul_norm_sq_le_invWeightedL2NormSq hm hmin hlo hhi q
  have hbmax_pos := binghamNuMax_pos hmin hν hε p
  have ha_nn : 0 ≤ binghamLinearizedViscousForm ν_min ν₀ ε p γ u_k
      (sobolevH10VecInclL v) (sobolevH10VecInclL v) :=
    (mul_nonneg hmin.le (sq_nonneg _)).trans
      (mul_norm_symmStrain_sq_le_binghamLinearizedViscousForm_self
        ν_min hν hε hp hγ hγp u_k (sobolevH10VecInclL v))
  have hnorm_le : ‖q‖ ^ 2 ≤ binghamNuMax ν_min ν₀ ε p *
      invWeightedL2NormSq (binghamPowerLawViscosity ν_min ν₀ ε p u_k) q :=
    sq_le_of_inv_mul_le_b hbmax_pos hq_le
  exact sq_le_div_mul_of_inv_norm_sq_b hmin ha_nn hdiv_sq hnorm_le

/-- **Section 3 eq. (18), quadratic-form Schur enclosure for Bingham viscosity and `M`**:
for `0 < ν_min`, `0 ≤ ν₀`, `0 < ε`, `p ≤ 2`, `0 ≤ γ`, and `0 ≤ 1 + γ(p - 2)` (covering both
Picard and Newton, including `p = 1, γ = 1`):
`(c₀² / ν_{B, max}) (q ⬝ᵥ M q) ≤ q ⬝ᵥ S_B q ≤ (1 / ν_min) (q ⬝ᵥ M q)`. -/
theorem bingham_M_schur_quadForm_bounds [Fintype ι] [DecidableEq ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ]
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ν_min ν₀ ε p γ : ℝ} (hmin : 0 < ν_min) (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2)
    (hγ : 0 ≤ γ) (hγp : 0 ≤ 1 + γ * (p - 2)) (u_k : SobolevH1Vec Ω)
    {φ : ι → SobolevH10Vec Ω} (hφ : LinearIndependent ℝ φ)
    {ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hψ : LinearIndependent ℝ ψ)
    (hB : (stokesDivMatrix φ ψ).HasFullRowRank) (q : κ → ℝ) :
    let c₀ := discreteLbbConst (Submodule.span ℝ (Set.range φ)) (Submodule.span ℝ (Set.range ψ))
    let M := pressureMassMatrix ψ
    let S_B := binghamSchurMatrix ν_min ν₀ ε p γ u_k φ ψ
    (c₀ ^ 2 / binghamNuMax ν_min ν₀ ε p) * (q ⬝ᵥ (M *ᵥ q)) ≤ q ⬝ᵥ (S_B *ᵥ q) ∧
      q ⬝ᵥ (S_B *ᵥ q) ≤ (1 / ν_min) * (q ⬝ᵥ (M *ᵥ q)) := by
  intro c₀ M S_B
  have hA := posDef_binghamViscousMatrix hb hmin hν hε hp hγ hγp u_k hφ
  have hGrad := posDef_stokesGradInnerMatrix hb hφ
  have hM := posDef_pressureMassMatrix hψ
  have hbmax_pos : 0 < binghamNuMax ν_min ν₀ ε p := binghamNuMax_pos hmin hν hε p
  refine ⟨?_, ?_⟩
  · have hAT : ∀ v : ι → ℝ,
        v ⬝ᵥ (binghamViscousMatrix ν_min ν₀ ε p γ u_k φ *ᵥ v) ≤
          binghamNuMax ν_min ν₀ ε p * (v ⬝ᵥ (stokesGradInnerMatrix φ *ᵥ v)) := fun v ↦ by
      rw [dotProduct_binghamViscousMatrix_mulVec hν hε hp γ u_k φ v,
        dotProduct_stokesGradInnerMatrix_mulVec]
      have h1 := binghamLinearizedViscousForm_self_le_binghamNuMax_mul_norm_sq
        hmin.le hν hε hp hγ u_k (sobolevH10VecInclL (∑ i, v i • φ i))
      have h2 : ‖sobolevSymmStrainL (sobolevH10VecInclL (∑ i, v i • φ i))‖ ^ 2 ≤
          ‖sobolevGradL (sobolevH10VecInclL (∑ i, v i • φ i))‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_symmStrain_le_norm_grad _) 2
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hbmax_pos.le)
    have hlow := algInfSup_sq_div_mul_dotProduct_le_schurMatrix
      hB hA hGrad hM hbmax_pos hAT q
    rwa [← discreteLbbConst_eq_algInfSup hφ hψ, ← binghamSchurMatrix_def] at hlow
  · have hup := dotProduct_binghamSchurMatrix_le_of_span_bilin hν hε hp γ u_k hφ hψ
      (l2PressureBilin Ω) (pressureMassMatrix ψ)
      (fun i j ↦ (l2PressureBilin_apply (ψ j) (ψ i)).trans
        ((real_inner_comm (ψ i) (ψ j)).trans (pressureMassMatrix_apply ψ i j).symm))
      hA (β := 1 / ν_min)
      (fun v q₀ ↦ sq_div_le_bingham_mul_l2Bilin hmin hν hε hp hγ hγp u_k v q₀) q
    exact hup

/-- **Section 3 eq. (18), eigenvalue bounds for `M⁻¹ S_B`** (lines 317--320): for both Picard
(`γ = 0`) and Newton (`γ = 1`, including the regularized Bingham case `p = 1`),
`c₀² / ν_{B, max} ≤ λ ≤ 1 / ν_min` with condition ratio `≤ ν_{B, max} / (c₀² ν_min)`. -/
theorem bingham_M_eigenvalue_bounds [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Nonempty ι] [Nonempty κ]
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ν_min ν₀ ε p γ : ℝ} (hmin : 0 < ν_min) (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2)
    (hγ : 0 ≤ γ) (hγp : 0 ≤ 1 + γ * (p - 2)) (u_k : SobolevH1Vec Ω)
    {φ : ι → SobolevH10Vec Ω} (hφ : LinearIndependent ℝ φ)
    {ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hψ : LinearIndependent ℝ ψ)
    (hB : (stokesDivMatrix φ ψ).HasFullRowRank) :
    let c₀ := discreteLbbConst (Submodule.span ℝ (Set.range φ)) (Submodule.span ℝ (Set.range ψ))
    let hM := posDef_pressureMassMatrix hψ
    let S_B := binghamSchurMatrix ν_min ν₀ ε p γ u_k φ ψ
    let hS := isSymm_binghamSchurMatrix ν_min ν₀ ε p γ u_k φ ψ
    let lo := c₀ ^ 2 / binghamNuMax ν_min ν₀ ε p
    let hi := 1 / ν_min
    (∀ lam : ℝ, IsPrecondSchurEigenvalue (pressureMassMatrix ψ) S_B lam → lo ≤ lam ∧ lam ≤ hi) ∧
      lo ≤ precondSchurMinEig hM hS ∧
      precondSchurMaxEig hM hS ≤ hi ∧
      0 < precondSchurMinEig hM hS ∧
      precondSchurMaxEig hM hS / precondSchurMinEig hM hS ≤
        binghamNuMax ν_min ν₀ ε p / (c₀ ^ 2 * ν_min) := by
  intro c₀ hM S_B hS lo hi
  have hc₀_pos : 0 < c₀ := discreteLbbConst_pos hb hφ hψ hB
  have hmax_pos : 0 < binghamNuMax ν_min ν₀ ε p := binghamNuMax_pos hmin hν hε p
  have hlo_pos : 0 < lo := div_pos (sq_pos_of_ne_zero hc₀_pos.ne') hmax_pos
  have hquad := bingham_M_schur_quadForm_bounds hb hmin hν hε hp hγ hγp u_k hφ hψ hB
  have henc := precondSchur_eigenvalue_bounds_of_quadForm hM hS hlo_pos
    (fun q ↦ (hquad q).1) (fun q ↦ (hquad q).2)
  have hratio : hi / lo = binghamNuMax ν_min ν₀ ε p / (c₀ ^ 2 * ν_min) := by
    dsimp only [lo, hi]
    field_simp [hmin.ne', hc₀_pos.ne', hmax_pos.ne']
  exact ⟨henc.1, henc.2.1, henc.2.2.1, henc.2.2.2.1, hratio ▸ henc.2.2.2.2⟩

/-- **Section 3 eq. (19) left, Picard quadratic-form enclosure for `M_{ν_B}⁻¹ S_B`**:
`c_B² (q ⬝ᵥ M_{ν_B} q) ≤ q ⬝ᵥ S_B q ≤ d (q ⬝ᵥ M_{ν_B} q)` at `γ = 0` (`p ≤ 2`, incl. `p = 1`). -/
theorem bingham_Mnu_schur_quadForm_picard_bounds [Fintype ι] [DecidableEq ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ]
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ν_min ν₀ ε p : ℝ} (hmin : 0 < ν_min) (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2)
    (u_k : SobolevH1Vec Ω)
    {φ : ι → SobolevH10Vec Ω} (hφ : LinearIndependent ℝ φ)
    {ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hψ : LinearIndependent ℝ ψ)
    (hB : (stokesDivMatrix φ ψ).HasFullRowRank) (q : κ → ℝ) :
    let c_B := discreteBinghamWeightedInfSupConst ν_min ν₀ ε p u_k
      (Submodule.span ℝ (Set.range φ)) (Submodule.span ℝ (Set.range ψ))
    let M_B := binghamWeightedPressureMassMatrix ν_min ν₀ ε p u_k ψ
    let S_B := binghamSchurMatrix ν_min ν₀ ε p 0 u_k φ ψ
    c_B ^ 2 * (q ⬝ᵥ (M_B *ᵥ q)) ≤ q ⬝ᵥ (S_B *ᵥ q) ∧
      q ⬝ᵥ (S_B *ᵥ q) ≤ (d : ℝ) * (q ⬝ᵥ (M_B *ᵥ q)) := by
  intro c_B M_B S_B
  have hγp : (0 : ℝ) ≤ 1 + (0 : ℝ) * (p - 2) := by norm_num
  have hA := posDef_binghamViscousMatrix hb hmin hν hε hp le_rfl hγp u_k hφ
  have hWStr := posDef_binghamWeightedStrainInnerMatrix hb hmin hν hε hp u_k hφ
  have hMnu := posDef_binghamWeightedPressureMassMatrix hmin hν hε hp u_k hψ
  have hm := aestronglyMeasurable_binghamPowerLawViscosity ν_min ν₀ ε p u_k
  have hlo := ae_bingham_lo ν_min hν hε hp u_k
  refine ⟨?_, ?_⟩
  · have hAT : ∀ v : ι → ℝ,
        v ⬝ᵥ (binghamViscousMatrix ν_min ν₀ ε p 0 u_k φ *ᵥ v) ≤
          1 * (v ⬝ᵥ (binghamWeightedStrainInnerMatrix ν_min ν₀ ε p u_k φ *ᵥ v)) := fun v ↦ by
      rw [one_mul, dotProduct_binghamViscousMatrix_mulVec hν hε hp 0 u_k φ v,
        dotProduct_binghamWeightedStrainInnerMatrix_mulVec hmin.le hν hε hp u_k φ v,
        binghamLinearizedViscousForm_picard_self ν_min hν hε hp]
    have hlow := algInfSup_sq_div_mul_dotProduct_le_schurMatrix
      hB hA hWStr hMnu zero_lt_one hAT q
    rwa [div_one, ← discreteBinghamWeightedInfSupConst_eq_algInfSup hmin hν hε hp u_k hφ hψ,
      ← binghamSchurMatrix_def] at hlow
  · have hup := dotProduct_binghamSchurMatrix_le_of_span_bilin hν hε hp 0 u_k hφ hψ
      (invWeightedPressureBilin hm hmin hlo)
      (binghamWeightedPressureMassMatrix ν_min ν₀ ε p u_k ψ)
      (fun i j ↦ by
        rw [invWeightedPressureBilin_apply, binghamWeightedPressureMassMatrix_apply]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        ring)
      hA (β := (d : ℝ))
      (fun v q₀ ↦ le_of_le_of_eq
        (sq_div_le_bingham_picard_mul_invWeightedL2 hmin hν hε hp u_k v q₀)
        (congrArg (_ * ·) (invWeightedPressureBilin_self hm hmin hlo q₀).symm))
      q
    exact hup

/-- **Section 3 eq. (19) left, Picard eigenvalue bounds for `M_{ν_B}⁻¹ S_B`** (line 323):
for `0 < ν_min`, `0 ≤ ν₀`, `0 < ε`, `p ≤ 2` (including `p = 1`),
`c_B² ≤ λ ≤ d` with condition ratio `≤ d / c_B²`. -/
theorem bingham_Mnu_picard_eigenvalue_bounds [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Nonempty ι] [Nonempty κ]
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ν_min ν₀ ε p : ℝ} (hmin : 0 < ν_min) (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2)
    (u_k : SobolevH1Vec Ω)
    {φ : ι → SobolevH10Vec Ω} (hφ : LinearIndependent ℝ φ)
    {ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hψ : LinearIndependent ℝ ψ)
    (hB : (stokesDivMatrix φ ψ).HasFullRowRank) :
    let c_B := discreteBinghamWeightedInfSupConst ν_min ν₀ ε p u_k
      (Submodule.span ℝ (Set.range φ)) (Submodule.span ℝ (Set.range ψ))
    let hMnu := posDef_binghamWeightedPressureMassMatrix hmin hν hε hp u_k hψ
    let S_B := binghamSchurMatrix ν_min ν₀ ε p 0 u_k φ ψ
    let hS := isSymm_binghamSchurMatrix ν_min ν₀ ε p 0 u_k φ ψ
    (∀ lam : ℝ, IsPrecondSchurEigenvalue
        (binghamWeightedPressureMassMatrix ν_min ν₀ ε p u_k ψ) S_B lam →
        c_B ^ 2 ≤ lam ∧ lam ≤ (d : ℝ)) ∧
      c_B ^ 2 ≤ precondSchurMinEig hMnu hS ∧
      precondSchurMaxEig hMnu hS ≤ (d : ℝ) ∧
      0 < precondSchurMinEig hMnu hS ∧
      precondSchurMaxEig hMnu hS / precondSchurMinEig hMnu hS ≤ (d : ℝ) / c_B ^ 2 := by
  intro c_B hMnu S_B hS
  have hc_pos : 0 < c_B := discreteBinghamWeightedInfSupConst_pos hb hmin hν hε hp u_k hφ hψ hB
  have hlo_pos : 0 < c_B ^ 2 := sq_pos_of_ne_zero hc_pos.ne'
  have hquad := bingham_Mnu_schur_quadForm_picard_bounds hb hmin hν hε hp u_k hφ hψ hB
  exact precondSchur_eigenvalue_bounds_of_quadForm hMnu hS hlo_pos
    (fun q ↦ (hquad q).1) (fun q ↦ (hquad q).2)

/-- **Section 3 eq. (19) right, general quadratic-form enclosure for `M_{ν_B}⁻¹ S_B`**:
for `0 < ν_min`, `0 ≤ ν₀`, `0 < ε`, `p ≤ 2`, `0 ≤ γ`, and `0 ≤ 1 + γ(p - 2)` (including
Newton Bingham `γ = 1, p = 1`):
`c_B² (q ⬝ᵥ M_{ν_B} q) ≤ q ⬝ᵥ S_B q ≤ (ν_{B, max} / ν_min) (q ⬝ᵥ M_{ν_B} q)`. -/
theorem bingham_Mnu_schur_quadForm_bounds [Fintype ι] [DecidableEq ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ]
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ν_min ν₀ ε p γ : ℝ} (hmin : 0 < ν_min) (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2)
    (hγ : 0 ≤ γ) (hγp : 0 ≤ 1 + γ * (p - 2)) (u_k : SobolevH1Vec Ω)
    {φ : ι → SobolevH10Vec Ω} (hφ : LinearIndependent ℝ φ)
    {ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hψ : LinearIndependent ℝ ψ)
    (hB : (stokesDivMatrix φ ψ).HasFullRowRank) (q : κ → ℝ) :
    let c_B := discreteBinghamWeightedInfSupConst ν_min ν₀ ε p u_k
      (Submodule.span ℝ (Set.range φ)) (Submodule.span ℝ (Set.range ψ))
    let M_B := binghamWeightedPressureMassMatrix ν_min ν₀ ε p u_k ψ
    let S_B := binghamSchurMatrix ν_min ν₀ ε p γ u_k φ ψ
    c_B ^ 2 * (q ⬝ᵥ (M_B *ᵥ q)) ≤ q ⬝ᵥ (S_B *ᵥ q) ∧
      q ⬝ᵥ (S_B *ᵥ q) ≤ (binghamNuMax ν_min ν₀ ε p / ν_min) * (q ⬝ᵥ (M_B *ᵥ q)) := by
  intro c_B M_B S_B
  have hA := posDef_binghamViscousMatrix hb hmin hν hε hp hγ hγp u_k hφ
  have hWStr := posDef_binghamWeightedStrainInnerMatrix hb hmin hν hε hp u_k hφ
  have hMnu := posDef_binghamWeightedPressureMassMatrix hmin hν hε hp u_k hψ
  have hm := aestronglyMeasurable_binghamPowerLawViscosity ν_min ν₀ ε p u_k
  have hlo := ae_bingham_lo ν_min hν hε hp u_k
  refine ⟨?_, ?_⟩
  · have hAT : ∀ v : ι → ℝ,
        v ⬝ᵥ (binghamViscousMatrix ν_min ν₀ ε p γ u_k φ *ᵥ v) ≤
          1 * (v ⬝ᵥ (binghamWeightedStrainInnerMatrix ν_min ν₀ ε p u_k φ *ᵥ v)) := fun v ↦ by
      rw [one_mul, dotProduct_binghamViscousMatrix_mulVec hν hε hp γ u_k φ v,
        dotProduct_binghamWeightedStrainInnerMatrix_mulVec hmin.le hν hε hp u_k φ v]
      exact binghamLinearizedViscousForm_self_le_weightedStrainNormSq ν_min hν hε hp hγ u_k
        (sobolevH10VecInclL (∑ i, v i • φ i))
    have hlow := algInfSup_sq_div_mul_dotProduct_le_schurMatrix
      hB hA hWStr hMnu zero_lt_one hAT q
    rwa [div_one, ← discreteBinghamWeightedInfSupConst_eq_algInfSup hmin hν hε hp u_k hφ hψ,
      ← binghamSchurMatrix_def] at hlow
  · have hup := dotProduct_binghamSchurMatrix_le_of_span_bilin hν hε hp γ u_k hφ hψ
      (invWeightedPressureBilin hm hmin hlo)
      (binghamWeightedPressureMassMatrix ν_min ν₀ ε p u_k ψ)
      (fun i j ↦ by
        rw [invWeightedPressureBilin_apply, binghamWeightedPressureMassMatrix_apply]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        ring)
      hA (β := binghamNuMax ν_min ν₀ ε p / ν_min)
      (fun v q₀ ↦ le_of_le_of_eq
        (sq_div_le_bingham_mul_invWeightedL2 hmin hν hε hp hγ hγp u_k v q₀)
        (congrArg (_ * ·) (invWeightedPressureBilin_self hm hmin hlo q₀).symm))
      q
    exact hup

/-- **Section 3 eq. (19) right, general eigenvalue bounds for `M_{ν_B}⁻¹ S_B`** (line 323):
for `0 < ν_min`, `0 ≤ ν₀`, `0 < ε`, `p ≤ 2`, `0 ≤ γ`, and `0 ≤ 1 + γ(p - 2)`
(including `p = 1, γ = 1`), `c_B² ≤ λ ≤ ν_{B, max} / ν_min` with condition ratio
`≤ ν_{B, max} / (c_B² ν_min)`. -/
theorem bingham_Mnu_eigenvalue_bounds [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Nonempty ι] [Nonempty κ]
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ν_min ν₀ ε p γ : ℝ} (hmin : 0 < ν_min) (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2)
    (hγ : 0 ≤ γ) (hγp : 0 ≤ 1 + γ * (p - 2)) (u_k : SobolevH1Vec Ω)
    {φ : ι → SobolevH10Vec Ω} (hφ : LinearIndependent ℝ φ)
    {ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hψ : LinearIndependent ℝ ψ)
    (hB : (stokesDivMatrix φ ψ).HasFullRowRank) :
    let c_B := discreteBinghamWeightedInfSupConst ν_min ν₀ ε p u_k
      (Submodule.span ℝ (Set.range φ)) (Submodule.span ℝ (Set.range ψ))
    let hMnu := posDef_binghamWeightedPressureMassMatrix hmin hν hε hp u_k hψ
    let S_B := binghamSchurMatrix ν_min ν₀ ε p γ u_k φ ψ
    let hS := isSymm_binghamSchurMatrix ν_min ν₀ ε p γ u_k φ ψ
    let hi := binghamNuMax ν_min ν₀ ε p / ν_min
    (∀ lam : ℝ, IsPrecondSchurEigenvalue
        (binghamWeightedPressureMassMatrix ν_min ν₀ ε p u_k ψ) S_B lam →
        c_B ^ 2 ≤ lam ∧ lam ≤ hi) ∧
      c_B ^ 2 ≤ precondSchurMinEig hMnu hS ∧
      precondSchurMaxEig hMnu hS ≤ hi ∧
      0 < precondSchurMinEig hMnu hS ∧
      precondSchurMaxEig hMnu hS / precondSchurMinEig hMnu hS ≤
        binghamNuMax ν_min ν₀ ε p / (c_B ^ 2 * ν_min) := by
  intro c_B hMnu S_B hS hi
  have hc_pos : 0 < c_B := discreteBinghamWeightedInfSupConst_pos hb hmin hν hε hp u_k hφ hψ hB
  have hlo_pos : 0 < c_B ^ 2 := sq_pos_of_ne_zero hc_pos.ne'
  have hquad := bingham_Mnu_schur_quadForm_bounds hb hmin hν hε hp hγ hγp u_k hφ hψ hB
  have henc := precondSchur_eigenvalue_bounds_of_quadForm hMnu hS hlo_pos
    (fun q ↦ (hquad q).1) (fun q ↦ (hquad q).2)
  have hratio : hi / c_B ^ 2 = binghamNuMax ν_min ν₀ ε p / (c_B ^ 2 * ν_min) := by
    dsimp only [hi]
    field_simp [hmin.ne', hc_pos.ne']
  exact ⟨henc.1, henc.2.1, henc.2.2.1, henc.2.2.2.1, hratio ▸ henc.2.2.2.2⟩

/-- **Newton regularized Bingham specialization (`γ = 1, 1 ≤ p ≤ 2`)** for eq. (19) (lines 131,
323): `c_B² ≤ λ ≤ ν_{B, max} / ν_min`, valid down to the Bingham plasticity threshold `p = 1`. -/
theorem bingham_Mnu_newton_bingham_eigenvalue_bounds
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ν_min ν₀ ε p : ℝ} (hmin : 0 < ν_min) (hν : 0 ≤ ν₀) (hε : 0 < ε)
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (u_k : SobolevH1Vec Ω)
    {φ : ι → SobolevH10Vec Ω} (hφ : LinearIndependent ℝ φ)
    {ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hψ : LinearIndependent ℝ ψ)
    (hB : (stokesDivMatrix φ ψ).HasFullRowRank) :
    let c_B := discreteBinghamWeightedInfSupConst ν_min ν₀ ε p u_k
      (Submodule.span ℝ (Set.range φ)) (Submodule.span ℝ (Set.range ψ))
    let hMnu := posDef_binghamWeightedPressureMassMatrix hmin hν hε hp2 u_k hψ
    let S_B := binghamSchurMatrix ν_min ν₀ ε p 1 u_k φ ψ
    let hS := isSymm_binghamSchurMatrix ν_min ν₀ ε p 1 u_k φ ψ
    (∀ lam : ℝ, IsPrecondSchurEigenvalue
        (binghamWeightedPressureMassMatrix ν_min ν₀ ε p u_k ψ) S_B lam →
        c_B ^ 2 ≤ lam ∧ lam ≤ binghamNuMax ν_min ν₀ ε p / ν_min) ∧
      c_B ^ 2 ≤ precondSchurMinEig hMnu hS ∧
      precondSchurMaxEig hMnu hS ≤ binghamNuMax ν_min ν₀ ε p / ν_min ∧
      0 < precondSchurMinEig hMnu hS ∧
      precondSchurMaxEig hMnu hS / precondSchurMinEig hMnu hS ≤
        binghamNuMax ν_min ν₀ ε p / (c_B ^ 2 * ν_min) :=
  bingham_Mnu_eigenvalue_bounds hb hmin hν hε hp2 zero_le_one (by linarith) u_k hφ hψ hB

end BinghamMatricesAndBounds

end Papers.arxiv_2307_14688
