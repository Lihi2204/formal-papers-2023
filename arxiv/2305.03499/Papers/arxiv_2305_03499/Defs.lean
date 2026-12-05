module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Ancourt, Jacques Peter, Olivier
   Atinault, "Adjoint and direct characteristic equations for two-dimensional compressible Euler
   flows", arXiv:2305.03499 (v1), https://arxiv.org/abs/2305.03499v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Definitions for 2D Compressible Euler Direct and Adjoint Characteristic Equations

Core thermodynamic variables, 2D compressible Euler flux Jacobians, generic `8 × 8` block
Cauchy matrices, `7 × 7` cofactors, streamtrace and Mach characteristic differential forms,
and nozzle assessment integrals for `arXiv:2305.03499v1`.

## Main declarations

- Thermodynamic quantities: `density`, `velocityX`, `velocityY`, `totalEnergy`, `kineticEnergy`,
  `pressure`, `totalEnthalpy`, `entropy`, `soundSpeed`, `machNumber`, `flowAngle`,
  `prandtlMeyer`, `riemannInvariantPlus`, `riemannInvariantMinus`, `IsPhysicalState2D`,
  `IsSupersonicState2D`, `soundSpeed_sq_eq`, `one_lt_machNumber_of_isSupersonicState2D`.
- Euler flux Jacobians & generic Cauchy matrix: `eulerFluxX`, `eulerFluxY`, `eulerFluxJacX`,
  `eulerFluxJacY`, `cauchyMatrix`, `cauchyMinorX`, `cauchyMinorY`.
- Characteristic slopes & differential forms: `charSlopePlus`, `charSlopeMinus`,
  `charQuadResidual`, `streamtraceForm1`, `streamtraceForm2`, `streamtraceForm3`,
  `conservativeCharForm`, `primitiveCharForm`, `adjointStreamtraceForm1`,
  `adjointStreamtraceForm2`, `adjointCharForm`, `nozzleThrust`, `directCharIntegral`,
  `directCharSubIntegral`, `adjointStreamtraceIntegral1`, `adjointStreamtraceIntegral2`,
  `adjointCharIntegral`.

## Source correspondence

- `article_arxiv_v3.tex` §2.1 (lines 184–204): ideal-gas thermodynamic relations.
- `article_arxiv_v3.tex` §2.2–§2.5 (lines 207–491, eqs. `e_cadj`, `e_solcaua`, `e_solcaub`,
  `e_ctraj`, `e_ccp`, `e_ccm`): generic `8 × 8` block Cauchy matrix `K` and minors `K^l_{mx}`,
  `K^l_{my}`.
- `article_arxiv_v3.tex` §3.1–§3.4 (lines 502–929, eqs. `ebase`–`e_dcpcm`): primitive and
  conservative characteristic differential forms along `S`, `C^+`, and `C^-`.
- `article_arxiv_v3.tex` §4.1–§4.3 (lines 934–1120, eq. `e_thru`): nozzle thrust functional and
  characteristic assessment integrals.

## Formalization notes

See `Papers/arxiv_2305_03499/README.md` (`## Formalization Notes`) regarding
`article_arxiv_v3.tex` §2.3 (lines 378 and 389), §3.3 (line 865), and §3.3 (line 874).
-/

public section

namespace Papers.arxiv_2305_03499

open Matrix

noncomputable section

/-! ### 1. Ideal Gas Thermodynamic Relations in 2D Conservative Variables -/

/-- Density `ρ = W₀` from the 2D conservative state vector `W = (ρ, ρu, ρv, ρE)`. -/
def density (W : Fin 4 → ℝ) : ℝ := W 0

/-- Horizontal velocity component `u = (ρu) / ρ`. -/
def velocityX (W : Fin 4 → ℝ) : ℝ := W 1 / W 0

/-- Vertical velocity component `v = (ρv) / ρ`. -/
def velocityY (W : Fin 4 → ℝ) : ℝ := W 2 / W 0

/-- Specific total energy `E = (ρE) / ρ`. -/
def totalEnergy (W : Fin 4 → ℝ) : ℝ := W 3 / W 0

/-- Specific kinetic energy `E_c = (u² + v²) / 2` from velocity components `(u, v)`. -/
def kineticEnergy (u v : ℝ) : ℝ := (u ^ 2 + v ^ 2) / 2

/-- Static pressure `p = (γ - 1)(ρE - ρ E_c)` for a thermally and calorically perfect gas. -/
def pressure (γ : ℝ) (W : Fin 4 → ℝ) : ℝ :=
  (γ - 1) * (W 3 - W 0 * kineticEnergy (velocityX W) (velocityY W))

/-- Specific total enthalpy `H = E + p / ρ`. -/
def totalEnthalpy (γ : ℝ) (W : Fin 4 → ℝ) : ℝ :=
  totalEnergy W + pressure γ W / density W

/-- Specific entropy `S = c_v log(p / ρ^γ)` for constant heat capacity `c_v`. -/
def entropy (γ cv : ℝ) (W : Fin 4 → ℝ) : ℝ :=
  cv * Real.log (pressure γ W / density W ^ γ)

/-- Speed of sound `c = √(γ p / ρ)`. -/
def soundSpeed (γ : ℝ) (W : Fin 4 → ℝ) : ℝ :=
  Real.sqrt (γ * pressure γ W / density W)

/-- Local Mach number `M = √(u² + v²) / c`. -/
def machNumber (γ : ℝ) (W : Fin 4 → ℝ) : ℝ :=
  Real.sqrt (velocityX W ^ 2 + velocityY W ^ 2) / soundSpeed γ W

/-- Flow velocity angle `φ = arctan(v / u)` relative to the `x`-axis (`u ≠ 0`). -/
def flowAngle (u v : ℝ) : ℝ := Real.arctan (v / u)

/-- Prandtl–Meyer function `ν(M)` for supersonic flow (`γ > 1`, `M ≥ 1`). -/
def prandtlMeyer (γ M : ℝ) : ℝ :=
  Real.sqrt ((γ + 1) / (γ - 1)) *
    Real.arctan (Real.sqrt ((γ - 1) / (γ + 1) * (M ^ 2 - 1))) -
    Real.arctan (Real.sqrt (M ^ 2 - 1))

/-- Left-running Riemann invariant `k⁺ = φ - ν(M)` along `C⁺` characteristics. -/
def riemannInvariantPlus (γ φ M : ℝ) : ℝ := φ - prandtlMeyer γ M

/-- Right-running Riemann invariant `k⁻ = φ + ν(M)` along `C⁻` characteristics. -/
def riemannInvariantMinus (γ φ M : ℝ) : ℝ := φ + prandtlMeyer γ M

/-- Physical admissibility predicate for a 2D ideal-gas conservative state: `γ > 1`, `ρ > 0`,
and `p > 0`. -/
def IsPhysicalState2D (γ : ℝ) (W : Fin 4 → ℝ) : Prop :=
  1 < γ ∧ 0 < density W ∧ 0 < pressure γ W

/-- Supersonic physical state predicate: physical state with `u² + v² > c²`. -/
def IsSupersonicState2D (γ : ℝ) (W : Fin 4 → ℝ) : Prop :=
  IsPhysicalState2D γ W ∧
    soundSpeed γ W ^ 2 < velocityX W ^ 2 + velocityY W ^ 2

theorem density_def (W : Fin 4 → ℝ) : density W = W 0 := by unfold density; rfl
theorem velocityX_def (W : Fin 4 → ℝ) : velocityX W = W 1 / W 0 := by unfold velocityX; rfl
theorem velocityY_def (W : Fin 4 → ℝ) : velocityY W = W 2 / W 0 := by unfold velocityY; rfl
theorem totalEnergy_def (W : Fin 4 → ℝ) : totalEnergy W = W 3 / W 0 := by unfold totalEnergy; rfl
theorem kineticEnergy_def (u v : ℝ) : kineticEnergy u v = (u ^ 2 + v ^ 2) / 2 := by
  unfold kineticEnergy; rfl
theorem pressure_def (γ : ℝ) (W : Fin 4 → ℝ) :
    pressure γ W = (γ - 1) * (W 3 - W 0 * kineticEnergy (velocityX W) (velocityY W)) := by
  unfold pressure; rfl
theorem totalEnthalpy_def (γ : ℝ) (W : Fin 4 → ℝ) :
    totalEnthalpy γ W = totalEnergy W + pressure γ W / density W := by
  unfold totalEnthalpy; rfl
theorem entropy_def (γ cv : ℝ) (W : Fin 4 → ℝ) :
    entropy γ cv W = cv * Real.log (pressure γ W / density W ^ γ) := by
  unfold entropy; rfl
theorem soundSpeed_def (γ : ℝ) (W : Fin 4 → ℝ) :
    soundSpeed γ W = Real.sqrt (γ * pressure γ W / density W) := by
  unfold soundSpeed; rfl
theorem machNumber_def (γ : ℝ) (W : Fin 4 → ℝ) :
    machNumber γ W = Real.sqrt (velocityX W ^ 2 + velocityY W ^ 2) / soundSpeed γ W := by
  unfold machNumber; rfl
theorem flowAngle_def (u v : ℝ) : flowAngle u v = Real.arctan (v / u) := by
  unfold flowAngle; rfl
theorem prandtlMeyer_def (γ M : ℝ) :
    prandtlMeyer γ M =
      Real.sqrt ((γ + 1) / (γ - 1)) *
        Real.arctan (Real.sqrt ((γ - 1) / (γ + 1) * (M ^ 2 - 1))) -
        Real.arctan (Real.sqrt (M ^ 2 - 1)) := by
  unfold prandtlMeyer; rfl
theorem riemannInvariantPlus_def (γ φ M : ℝ) :
    riemannInvariantPlus γ φ M = φ - prandtlMeyer γ M := by
  unfold riemannInvariantPlus; rfl
theorem riemannInvariantMinus_def (γ φ M : ℝ) :
    riemannInvariantMinus γ φ M = φ + prandtlMeyer γ M := by
  unfold riemannInvariantMinus; rfl

@[simp]
theorem isPhysicalState2D_iff {γ : ℝ} {W : Fin 4 → ℝ} :
    IsPhysicalState2D γ W ↔ 1 < γ ∧ 0 < density W ∧ 0 < pressure γ W := by
  unfold IsPhysicalState2D; rfl

@[simp]
theorem isSupersonicState2D_iff {γ : ℝ} {W : Fin 4 → ℝ} :
    IsSupersonicState2D γ W ↔
      IsPhysicalState2D γ W ∧ soundSpeed γ W ^ 2 < velocityX W ^ 2 + velocityY W ^ 2 := by
  unfold IsSupersonicState2D; rfl

/-! ### 2. 2D Euler Fluxes, Flux Jacobians & Generic 8×8 Block Cauchy Matrix -/

/-- Inviscid 2D compressible Euler flux vector in the `x`-direction,
`F_x(W) = (ρu, ρu² + p, ρuv, (ρE + p)u)`. -/
def eulerFluxX (γ : ℝ) (W : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![W 1,
    W 1 * velocityX W + pressure γ W,
    W 1 * velocityY W,
    (W 3 + pressure γ W) * velocityX W]

/-- Inviscid 2D compressible Euler flux vector in the `y`-direction,
`F_y(W) = (ρv, ρuv, ρv² + p, (ρE + p)v)`. -/
def eulerFluxY (γ : ℝ) (W : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![W 2,
    W 2 * velocityX W,
    W 2 * velocityY W + pressure γ W,
    (W 3 + pressure γ W) * velocityY W]

/-- Exact `4 × 4` Euler flux Jacobian matrix `A = ∂F_x / ∂W` parameterized by `(γ, u, v, H)`
with `γ₁ = γ - 1` and `E_c = (u² + v²) / 2`. -/
def eulerFluxJacX (γ u v H : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let γ₁ := γ - 1
  let Ec := kineticEnergy u v
  !![0, 1, 0, 0;
     γ₁ * Ec - u ^ 2, (3 - γ) * u, -γ₁ * v, γ₁;
     -u * v, v, u, 0;
     (γ₁ * Ec - H) * u, H - γ₁ * u ^ 2, -γ₁ * u * v, γ * u]

/-- Exact `4 × 4` Euler flux Jacobian matrix `B = ∂F_y / ∂W` parameterized by `(γ, u, v, H)`
with `γ₁ = γ - 1` and `E_c = (u² + v²) / 2`. -/
def eulerFluxJacY (γ u v H : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let γ₁ := γ - 1
  let Ec := kineticEnergy u v
  !![0, 0, 1, 0;
     -u * v, v, u, 0;
     γ₁ * Ec - v ^ 2, -γ₁ * u, (3 - γ) * v, γ₁;
     (γ₁ * Ec - H) * v, -γ₁ * u * v, H - γ₁ * v ^ 2, γ * v]

theorem eulerFluxX_def (γ : ℝ) (W : Fin 4 → ℝ) :
    eulerFluxX γ W =
      ![W 1,
        W 1 * velocityX W + pressure γ W,
        W 1 * velocityY W,
        (W 3 + pressure γ W) * velocityX W] := by
  unfold eulerFluxX; rfl

theorem eulerFluxY_def (γ : ℝ) (W : Fin 4 → ℝ) :
    eulerFluxY γ W =
      ![W 2,
        W 2 * velocityX W,
        W 2 * velocityY W + pressure γ W,
        (W 3 + pressure γ W) * velocityY W] := by
  unfold eulerFluxY; rfl

theorem eulerFluxJacX_def (γ u v H : ℝ) :
    eulerFluxJacX γ u v H =
      let γ₁ := γ - 1
      let Ec := kineticEnergy u v
      !![0, 1, 0, 0;
         γ₁ * Ec - u ^ 2, (3 - γ) * u, -γ₁ * v, γ₁;
         -u * v, v, u, 0;
         (γ₁ * Ec - H) * u, H - γ₁ * u ^ 2, -γ₁ * u * v, γ * u] := by
  unfold eulerFluxJacX; rfl

theorem eulerFluxJacY_def (γ u v H : ℝ) :
    eulerFluxJacY γ u v H =
      let γ₁ := γ - 1
      let Ec := kineticEnergy u v
      !![0, 0, 1, 0;
         -u * v, v, u, 0;
         γ₁ * Ec - v ^ 2, -γ₁ * u, (3 - γ) * v, γ₁;
         (γ₁ * Ec - H) * v, -γ₁ * u * v, H - γ₁ * v ^ 2, γ * v] := by
  unfold eulerFluxJacY; rfl

@[simp]
theorem eulerFluxJacX_apply (γ u v H : ℝ) (i j : Fin 4) :
    eulerFluxJacX γ u v H i j =
      (!![0, 1, 0, 0;
          (γ - 1) * kineticEnergy u v - u ^ 2, (3 - γ) * u, -(γ - 1) * v, γ - 1;
          -u * v, v, u, 0;
          ((γ - 1) * kineticEnergy u v - H) * u, H - (γ - 1) * u ^ 2,
            -(γ - 1) * u * v, γ * u] : Matrix (Fin 4) (Fin 4) ℝ) i j := by
  unfold eulerFluxJacX; rfl

@[simp]
theorem eulerFluxJacY_apply (γ u v H : ℝ) (i j : Fin 4) :
    eulerFluxJacY γ u v H i j =
      (!![0, 0, 1, 0;
          -u * v, v, u, 0;
          (γ - 1) * kineticEnergy u v - v ^ 2, -(γ - 1) * u, (3 - γ) * v, γ - 1;
          ((γ - 1) * kineticEnergy u v - H) * v, -(γ - 1) * u * v,
            H - (γ - 1) * v ^ 2, γ * v] : Matrix (Fin 4) (Fin 4) ℝ) i j := by
  unfold eulerFluxJacY; rfl

/-- Generic `8 × 8` block Cauchy matrix
`K = [[dx · I₄, dy · I₄], [A, B]]` over any commutative ring `R`, embedding both the direct
Cauchy system `(A, B)` and the adjoint Cauchy system `(-Aᵀ, -Bᵀ)`. -/
def cauchyMatrix {R : Type*} [CommRing R] (dx dy : R)
    (A B : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) R :=
  Matrix.fromBlocks (dx • (1 : Matrix (Fin 4) (Fin 4) R))
    (dy • (1 : Matrix (Fin 4) (Fin 4) R)) A B

theorem cauchyMatrix_def {R : Type*} [CommRing R] (dx dy : R)
    (A B : Matrix (Fin 4) (Fin 4) R) :
    cauchyMatrix dx dy A B =
      Matrix.fromBlocks (dx • (1 : Matrix (Fin 4) (Fin 4) R))
        (dy • (1 : Matrix (Fin 4) (Fin 4) R)) A B := by
  unfold cauchyMatrix; rfl

/-- Unsigned `7 × 7` minor `K^l_{mx}` of `cauchyMatrix dx dy A B` obtained by deleting row
`Sum.inl l` (`l ∈ Fin 4`) and `x`-derivative column `Sum.inl m` (`m ∈ Fin 4`). -/
def cauchyMinorX {R : Type*} [CommRing R] (dx dy : R)
    (A B : Matrix (Fin 4) (Fin 4) R) (l m : Fin 4) : R :=
  (((cauchyMatrix dx dy A B).reindex finSumFinEquiv finSumFinEquiv).submatrix
    (Fin.succAbove ((finSumFinEquiv (m := 4) (n := 4) (Sum.inl l)).cast rfl))
    (Fin.succAbove ((finSumFinEquiv (m := 4) (n := 4) (Sum.inl m)).cast rfl))).det

/-- Unsigned `7 × 7` minor `K^l_{my}` of `cauchyMatrix dx dy A B` obtained by deleting row
`Sum.inl l` (`l ∈ Fin 4`) and `y`-derivative column `Sum.inr m` (`m ∈ Fin 4`). -/
def cauchyMinorY {R : Type*} [CommRing R] (dx dy : R)
    (A B : Matrix (Fin 4) (Fin 4) R) (l m : Fin 4) : R :=
  (((cauchyMatrix dx dy A B).reindex finSumFinEquiv finSumFinEquiv).submatrix
    (Fin.succAbove ((finSumFinEquiv (m := 4) (n := 4) (Sum.inl l)).cast rfl))
    (Fin.succAbove ((finSumFinEquiv (m := 4) (n := 4) (Sum.inr m)).cast rfl))).det

theorem cauchyMinorX_def {R : Type*} [CommRing R] (dx dy : R)
    (A B : Matrix (Fin 4) (Fin 4) R) (l m : Fin 4) :
    cauchyMinorX dx dy A B l m =
      (((cauchyMatrix dx dy A B).reindex finSumFinEquiv finSumFinEquiv).submatrix
        (Fin.succAbove ((finSumFinEquiv (m := 4) (n := 4) (Sum.inl l)).cast rfl))
        (Fin.succAbove ((finSumFinEquiv (m := 4) (n := 4) (Sum.inl m)).cast rfl))).det := by
  unfold cauchyMinorX; rfl

theorem cauchyMinorY_def {R : Type*} [CommRing R] (dx dy : R)
    (A B : Matrix (Fin 4) (Fin 4) R) (l m : Fin 4) :
    cauchyMinorY dx dy A B l m =
      (((cauchyMatrix dx dy A B).reindex finSumFinEquiv finSumFinEquiv).submatrix
        (Fin.succAbove ((finSumFinEquiv (m := 4) (n := 4) (Sum.inl l)).cast rfl))
        (Fin.succAbove ((finSumFinEquiv (m := 4) (n := 4) (Sum.inr m)).cast rfl))).det := by
  unfold cauchyMinorY; rfl

/-! ### 3. Characteristic Slopes & Differential Forms Along `S`, `C⁺`, and `C⁻` -/

/-- `C⁺` characteristic slope `t⁺ = (u v + c √(u² + v² - c²)) / (u² - c²)`. -/
def charSlopePlus (u v c : ℝ) : ℝ :=
  (u * v + c * Real.sqrt (u ^ 2 + v ^ 2 - c ^ 2)) / (u ^ 2 - c ^ 2)

/-- `C⁻` characteristic slope `t⁻ = (u v - c √(u² + v² - c²)) / (u² - c²)`. -/
def charSlopeMinus (u v c : ℝ) : ℝ :=
  (u * v - c * Real.sqrt (u ^ 2 + v ^ 2 - c ^ 2)) / (u ^ 2 - c ^ 2)

/-- Quadratic dispersion polynomial `(γ - 1)(1 + t²) H - ((γ - 1)(1 + t²) E_c + (t u - v)²)`
whose roots are the `C⁺` and `C⁻` characteristic slopes `t⁺` and `t⁻`. -/
def charQuadResidual (γ u v H t : ℝ) : ℝ :=
  (γ - 1) * (1 + t ^ 2) * H - ((γ - 1) * (1 + t ^ 2) * kineticEnergy u v + (t * u - v) ^ 2)

/-- First streamtrace differential form (`e_p2`), equivalent to `ρ^γ d(p / ρ^γ) = 0`:
`(2 E_c - H) dρ - u d(ρu) - v d(ρv) + d(ρE)`. -/
def streamtraceForm1 (u v H : ℝ) (dW : Fin 4 → ℝ) : ℝ :=
  let Ec := kineticEnergy u v;
  (2 * Ec - H) * dW 0 - u * dW 1 - v * dW 2 + dW 3

/-- Second streamtrace differential form (`e_p3`), obtained from `∂(ρv)/∂x` along `S`:
`((γ + 1) E_c - (γ - 1) H)(E_c dρ + d(ρE)) - (γ E_c + (2 - γ) H)(u d(ρu) + v d(ρv))`. -/
def streamtraceForm2 (γ u v H : ℝ) (dW : Fin 4 → ℝ) : ℝ :=
  let γ₁ := γ - 1;
  let Ec := kineticEnergy u v;
  ((γ + 1) * Ec - γ₁ * H) * (Ec * dW 0 + dW 3) -
    (γ * Ec + (2 - γ) * H) * (u * dW 1 + v * dW 2)

/-- Third streamtrace differential form (`e_p4`), satisfying `E_c · (e_p2) - (e_p3) = (e_p4)`:
`-E_c G dρ + u G d(ρu) + v G d(ρv) + ((γ - 1) H - γ E_c) d(ρE)` where
`G = (γ - 1) E_c + (2 - γ) H`. -/
def streamtraceForm3 (γ u v H : ℝ) (dW : Fin 4 → ℝ) : ℝ :=
  let γ₁ := γ - 1;
  let Ec := kineticEnergy u v;
  let G := γ₁ * Ec + (2 - γ) * H;
  -Ec * G * dW 0 + u * G * dW 1 + v * G * dW 2 + (γ₁ * H - γ * Ec) * dW 3

/-- Direct characteristic differential form in conservative variables (`e_dcpcm`) along `C±`:
`γ₁ E_c (u + t v) dρ - (γ u (u + t v) - 2 E_c) d(ρu) - (γ v (u + t v) - 2 E_c t) d(ρv)
  + γ₁ (u + t v) d(ρE)`. -/
def conservativeCharForm (γ u v t : ℝ) (dW : Fin 4 → ℝ) : ℝ :=
  let γ₁ := γ - 1;
  let Ec := kineticEnergy u v;
  γ₁ * Ec * (u + t * v) * dW 0 -
    (γ * u * (u + t * v) - 2 * Ec) * dW 1 -
    (γ * v * (u + t * v) - 2 * Ec * t) * dW 2 +
    γ₁ * (u + t * v) * dW 3

/-- Primitive-variable characteristic differential form (`ebase`, Appendix B) rewritten in
conservative differentials `(dρ, d(ρu), d(ρv), d(ρE))` for `ε ∈ {1, -1}` (`C⁺` vs `C⁻`):
`γ₁ E_c √(M² - 1) dρ - (ε v + γ₁ u √(M² - 1)) d(ρu) + (ε u - γ₁ v √(M² - 1)) d(ρv)
  + γ₁ √(M² - 1) d(ρE)`. -/
def primitiveCharForm (γ u v M ε : ℝ) (dW : Fin 4 → ℝ) : ℝ :=
  let γ₁ := γ - 1;
  let Ec := kineticEnergy u v;
  let s := Real.sqrt (M ^ 2 - 1);
  γ₁ * Ec * s * dW 0 -
    (ε * v + γ₁ * u * s) * dW 1 +
    (ε * u - γ₁ * v * s) * dW 2 +
    γ₁ * s * dW 3

theorem charSlopePlus_def (u v c : ℝ) :
    charSlopePlus u v c =
      (u * v + c * Real.sqrt (u ^ 2 + v ^ 2 - c ^ 2)) / (u ^ 2 - c ^ 2) := by
  unfold charSlopePlus; rfl

theorem charSlopeMinus_def (u v c : ℝ) :
    charSlopeMinus u v c =
      (u * v - c * Real.sqrt (u ^ 2 + v ^ 2 - c ^ 2)) / (u ^ 2 - c ^ 2) := by
  unfold charSlopeMinus; rfl

theorem charQuadResidual_def (γ u v H t : ℝ) :
    charQuadResidual γ u v H t =
      (γ - 1) * (1 + t ^ 2) * H -
        ((γ - 1) * (1 + t ^ 2) * kineticEnergy u v + (t * u - v) ^ 2) := by
  unfold charQuadResidual; rfl

theorem streamtraceForm1_def (u v H : ℝ) (dW : Fin 4 → ℝ) :
    streamtraceForm1 u v H dW =
      (2 * kineticEnergy u v - H) * dW 0 - u * dW 1 - v * dW 2 + dW 3 := by
  unfold streamtraceForm1; rfl

theorem streamtraceForm2_def (γ u v H : ℝ) (dW : Fin 4 → ℝ) :
    streamtraceForm2 γ u v H dW =
      ((γ + 1) * kineticEnergy u v - (γ - 1) * H) * (kineticEnergy u v * dW 0 + dW 3) -
        (γ * kineticEnergy u v + (2 - γ) * H) * (u * dW 1 + v * dW 2) := by
  unfold streamtraceForm2; rfl

theorem streamtraceForm3_def (γ u v H : ℝ) (dW : Fin 4 → ℝ) :
    streamtraceForm3 γ u v H dW =
      -kineticEnergy u v * ((γ - 1) * kineticEnergy u v + (2 - γ) * H) * dW 0 +
        u * ((γ - 1) * kineticEnergy u v + (2 - γ) * H) * dW 1 +
        v * ((γ - 1) * kineticEnergy u v + (2 - γ) * H) * dW 2 +
        ((γ - 1) * H - γ * kineticEnergy u v) * dW 3 := by
  unfold streamtraceForm3; rfl

theorem conservativeCharForm_def (γ u v t : ℝ) (dW : Fin 4 → ℝ) :
    conservativeCharForm γ u v t dW =
      (γ - 1) * kineticEnergy u v * (u + t * v) * dW 0 -
        (γ * u * (u + t * v) - 2 * kineticEnergy u v) * dW 1 -
        (γ * v * (u + t * v) - 2 * kineticEnergy u v * t) * dW 2 +
        (γ - 1) * (u + t * v) * dW 3 := by
  unfold conservativeCharForm; rfl

theorem primitiveCharForm_def (γ u v M ε : ℝ) (dW : Fin 4 → ℝ) :
    primitiveCharForm γ u v M ε dW =
      (γ - 1) * kineticEnergy u v * Real.sqrt (M ^ 2 - 1) * dW 0 -
        (ε * v + (γ - 1) * u * Real.sqrt (M ^ 2 - 1)) * dW 1 +
        (ε * u - (γ - 1) * v * Real.sqrt (M ^ 2 - 1)) * dW 2 +
        (γ - 1) * Real.sqrt (M ^ 2 - 1) * dW 3 := by
  unfold primitiveCharForm; rfl

/-! ### 4. Adjoint Characteristic Forms & Section 4 Nozzle Integrals -/

/-- First adjoint characteristic differential form along streamtraces `S`:
`E_c dψ₁ + H (u dψ₂ + v dψ₃) + H² dψ₄`. -/
def adjointStreamtraceForm1 (u v H : ℝ) (dψ : Fin 4 → ℝ) : ℝ :=
  kineticEnergy u v * dψ 0 + H * (u * dψ 1 + v * dψ 2) + H ^ 2 * dψ 3

/-- Second adjoint characteristic differential form along streamtraces `S`:
`dψ₁ + u dψ₂ + v dψ₃ + E_c dψ₄`. -/
def adjointStreamtraceForm2 (u v : ℝ) (dψ : Fin 4 → ℝ) : ℝ :=
  dψ 0 + u * dψ 1 + v * dψ 2 + kineticEnergy u v * dψ 3

/-- Adjoint characteristic differential form along `C±` characteristics (`slope = t±`):
`(u + v t) dψ₁ + (u² + v²)(dψ₂ + t dψ₃) + H (u + v t) dψ₄`. -/
def adjointCharForm (u v H t : ℝ) (dψ : Fin 4 → ℝ) : ℝ :=
  (u + v * t) * dψ 0 + (u ^ 2 + v ^ 2) * (dψ 1 + t * dψ 2) + H * (u + v * t) * dψ 3

/-- Nozzle thrust functional (`e_thru`):
`T = ∫_a^b (p_w(s) - p_∞) nx_w(s) ds + ∫_c^d (ρ_{inl}(s) u_{inl}(s)² + p_{inl}(s)) nx_{inl}(s) ds`.
-/
def nozzleThrust (pInf : ℝ) (a b c d : ℝ)
    (pw nxw ρInl uInl pInl nxInl : ℝ → ℝ) : ℝ :=
  (∫ s in a..b, (pw s - pInf) * nxw s) +
    (∫ s in c..d, (ρInl s * uInl s ^ 2 + pInl s) * nxInl s)

/-- Direct characteristic residual integral `Ξ C±` along a parameterized characteristic curve
`s ∈ [a, b]` with slope `t(s)` and derivative `dW(s) = dW/ds`. -/
def directCharIntegral (γ : ℝ) (a b : ℝ) (u v t : ℝ → ℝ)
    (dW : ℝ → Fin 4 → ℝ) : ℝ :=
  ∫ s in a..b, conservativeCharForm γ (u s) (v s) (t s) (dW s)

/-- Individual component integrals `(Ξ C±₁, Ξ C±₂, Ξ C±₃, Ξ C±₄)` summing to `Ξ C±`. -/
def directCharSubIntegral (γ : ℝ) (a b : ℝ) (u v t : ℝ → ℝ)
    (dW : ℝ → Fin 4 → ℝ) (k : Fin 4) : ℝ :=
  match k with
  | 0 => ∫ s in a..b, (γ - 1) * kineticEnergy (u s) (v s) * (u s + t s * v s) * dW s 0
  | 1 =>
      -∫ s in a..b,
        (γ * u s * (u s + t s * v s) - 2 * kineticEnergy (u s) (v s)) * dW s 1
  | 2 =>
      -∫ s in a..b,
        (γ * v s * (u s + t s * v s) - 2 * kineticEnergy (u s) (v s) * t s) * dW s 2
  | 3 => ∫ s in a..b, (γ - 1) * (u s + t s * v s) * dW s 3

/-- First adjoint streamtrace residual integral `Ξ_{adj} S¹`. -/
def adjointStreamtraceIntegral1 (a b : ℝ) (u v H : ℝ → ℝ)
    (dψ : ℝ → Fin 4 → ℝ) : ℝ :=
  ∫ s in a..b, adjointStreamtraceForm1 (u s) (v s) (H s) (dψ s)

/-- Second adjoint streamtrace residual integral `Ξ_{adj} S²`. -/
def adjointStreamtraceIntegral2 (a b : ℝ) (u v : ℝ → ℝ)
    (dψ : ℝ → Fin 4 → ℝ) : ℝ :=
  ∫ s in a..b, adjointStreamtraceForm2 (u s) (v s) (dψ s)

/-- Adjoint `C±` characteristic residual integral `Ξ_{adj} C±`. -/
def adjointCharIntegral (a b : ℝ) (u v H t : ℝ → ℝ)
    (dψ : ℝ → Fin 4 → ℝ) : ℝ :=
  ∫ s in a..b, adjointCharForm (u s) (v s) (H s) (t s) (dψ s)

theorem adjointStreamtraceForm1_def (u v H : ℝ) (dψ : Fin 4 → ℝ) :
    adjointStreamtraceForm1 u v H dψ =
      kineticEnergy u v * dψ 0 + H * (u * dψ 1 + v * dψ 2) + H ^ 2 * dψ 3 := by
  unfold adjointStreamtraceForm1; rfl

theorem adjointStreamtraceForm2_def (u v : ℝ) (dψ : Fin 4 → ℝ) :
    adjointStreamtraceForm2 u v dψ =
      dψ 0 + u * dψ 1 + v * dψ 2 + kineticEnergy u v * dψ 3 := by
  unfold adjointStreamtraceForm2; rfl

theorem adjointCharForm_def (u v H t : ℝ) (dψ : Fin 4 → ℝ) :
    adjointCharForm u v H t dψ =
      (u + v * t) * dψ 0 + (u ^ 2 + v ^ 2) * (dψ 1 + t * dψ 2) + H * (u + v * t) * dψ 3 := by
  unfold adjointCharForm; rfl

theorem nozzleThrust_def (pInf a b c d : ℝ) (pw nxw ρInl uInl pInl nxInl : ℝ → ℝ) :
    nozzleThrust pInf a b c d pw nxw ρInl uInl pInl nxInl =
      (∫ s in a..b, (pw s - pInf) * nxw s) +
        (∫ s in c..d, (ρInl s * uInl s ^ 2 + pInl s) * nxInl s) := by
  unfold nozzleThrust; rfl

theorem directCharIntegral_def (γ a b : ℝ) (u v t : ℝ → ℝ) (dW : ℝ → Fin 4 → ℝ) :
    directCharIntegral γ a b u v t dW =
      ∫ s in a..b, conservativeCharForm γ (u s) (v s) (t s) (dW s) := by
  unfold directCharIntegral; rfl

theorem adjointStreamtraceIntegral1_def (a b : ℝ) (u v H : ℝ → ℝ) (dψ : ℝ → Fin 4 → ℝ) :
    adjointStreamtraceIntegral1 a b u v H dψ =
      ∫ s in a..b, adjointStreamtraceForm1 (u s) (v s) (H s) (dψ s) := by
  unfold adjointStreamtraceIntegral1; rfl

theorem adjointStreamtraceIntegral2_def (a b : ℝ) (u v : ℝ → ℝ) (dψ : ℝ → Fin 4 → ℝ) :
    adjointStreamtraceIntegral2 a b u v dψ =
      ∫ s in a..b, adjointStreamtraceForm2 (u s) (v s) (dψ s) := by
  unfold adjointStreamtraceIntegral2; rfl

theorem adjointCharIntegral_def (a b : ℝ) (u v H t : ℝ → ℝ) (dψ : ℝ → Fin 4 → ℝ) :
    adjointCharIntegral a b u v H t dψ =
      ∫ s in a..b, adjointCharForm (u s) (v s) (H s) (t s) (dψ s) := by
  unfold adjointCharIntegral; rfl

theorem directCharSubIntegral_zero (γ a b : ℝ) (u v t : ℝ → ℝ) (dW : ℝ → Fin 4 → ℝ) :
    directCharSubIntegral γ a b u v t dW 0 =
      ∫ s in a..b, (γ - 1) * kineticEnergy (u s) (v s) * (u s + t s * v s) * dW s 0 := by
  unfold directCharSubIntegral; rfl

theorem directCharSubIntegral_one (γ a b : ℝ) (u v t : ℝ → ℝ) (dW : ℝ → Fin 4 → ℝ) :
    directCharSubIntegral γ a b u v t dW 1 =
      -∫ s in a..b,
        (γ * u s * (u s + t s * v s) - 2 * kineticEnergy (u s) (v s)) * dW s 1 := by
  unfold directCharSubIntegral; rfl

theorem directCharSubIntegral_two (γ a b : ℝ) (u v t : ℝ → ℝ) (dW : ℝ → Fin 4 → ℝ) :
    directCharSubIntegral γ a b u v t dW 2 =
      -∫ s in a..b,
        (γ * v s * (u s + t s * v s) - 2 * kineticEnergy (u s) (v s) * t s) * dW s 2 := by
  unfold directCharSubIntegral; rfl

theorem directCharSubIntegral_three (γ a b : ℝ) (u v t : ℝ → ℝ) (dW : ℝ → Fin 4 → ℝ) :
    directCharSubIntegral γ a b u v t dW 3 =
      ∫ s in a..b, (γ - 1) * (u s + t s * v s) * dW s 3 := by
  unfold directCharSubIntegral; rfl

/-- Total enthalpy identity `H = γ E - (γ - 1) E_c` for any state with `ρ ≠ 0`. -/
theorem totalEnthalpy_eq_gamma_totalEnergy_sub {γ : ℝ} {W : Fin 4 → ℝ} (hρ : density W ≠ 0) :
    totalEnthalpy γ W =
      γ * totalEnergy W - (γ - 1) * kineticEnergy (velocityX W) (velocityY W) := by
  rw [totalEnthalpy_def, totalEnergy_def, pressure_def, density_def]
  have hW0 : W 0 ≠ 0 := by simpa [density_def] using hρ
  field_simp [hW0]
  ring

/-- Enthalpy–pressure relation `H - E_c = γ p / ((γ - 1) ρ)` for `γ ≠ 1` and `ρ ≠ 0`. -/
theorem totalEnthalpy_sub_kineticEnergy {γ : ℝ} {W : Fin 4 → ℝ}
    (hγ : γ ≠ 1) (hρ : density W ≠ 0) :
    totalEnthalpy γ W - kineticEnergy (velocityX W) (velocityY W) =
      γ * pressure γ W / ((γ - 1) * density W) := by
  rw [totalEnthalpy_def, totalEnergy_def, pressure_def, density_def]
  have hW0 : W 0 ≠ 0 := by simpa [density_def] using hρ
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  field_simp [hW0, hγ1]
  ring

/-- Squared speed of sound `c² = γ p / ρ` for any physical state. -/
theorem soundSpeed_sq_eq_gamma_pressure_div_density {γ : ℝ} {W : Fin 4 → ℝ}
    (hphys : IsPhysicalState2D γ W) :
    soundSpeed γ W ^ 2 = γ * pressure γ W / density W := by
  rcases hphys with ⟨hγ, hρ, hp⟩
  rw [soundSpeed_def]
  exact Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith) hp.le) hρ.le)

/-- Thermodynamic dispersion identity `c² = (γ - 1)(H - E_c)` on `W`. -/
theorem soundSpeed_sq_eq {γ : ℝ} {W : Fin 4 → ℝ} (hphys : IsPhysicalState2D γ W) :
    soundSpeed γ W ^ 2 =
      (γ - 1) * (totalEnthalpy γ W - kineticEnergy (velocityX W) (velocityY W)) := by
  rcases hphys with ⟨hγ, hρ, hp⟩
  rw [soundSpeed_sq_eq_gamma_pressure_div_density ⟨hγ, hρ, hp⟩,
    totalEnthalpy_sub_kineticEnergy (ne_of_gt hγ) hρ.ne']
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'
  field_simp [hγ1, hρ.ne']

/-- Positivity of the speed of sound `c > 0` for any physical state. -/
theorem soundSpeed_pos {γ : ℝ} {W : Fin 4 → ℝ} (hphys : IsPhysicalState2D γ W) :
    0 < soundSpeed γ W := by
  rcases hphys with ⟨hγ, hρ, hp⟩
  rw [soundSpeed_def]
  exact Real.sqrt_pos.mpr (div_pos (mul_pos (by linarith) hp) hρ)

/-- Every supersonic physical state has local Mach number `M > 1`. -/
theorem one_lt_machNumber_of_isSupersonicState2D {γ : ℝ} {W : Fin 4 → ℝ}
    (hsup : IsSupersonicState2D γ W) : 1 < machNumber γ W := by
  rcases hsup with ⟨hphys, hvel⟩
  have hc : 0 < soundSpeed γ W := soundSpeed_pos hphys
  rw [machNumber_def, lt_div_iff₀ hc, one_mul]
  have hsq : Real.sqrt (soundSpeed γ W ^ 2) <
      Real.sqrt (velocityX W ^ 2 + velocityY W ^ 2) :=
    Real.sqrt_lt_sqrt (sq_nonneg _) hvel
  rwa [Real.sqrt_sq hc.le] at hsq

end

end Papers.arxiv_2305_03499
