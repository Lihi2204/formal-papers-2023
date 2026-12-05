module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pauline Kergus, Ion Victor Gosea, Mihaly
   Petreczky, "Loewner functions for bilinear systems", arXiv:2311.06125v2,
   https://arxiv.org/abs/2311.06125. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Preliminaries: Nonlinear Model Order Reduction Based on Loewner Functions

This file formalizes Section 2.1 of Kergus, Gosea, and
Petreczky, *Loewner functions for bilinear systems* (`arXiv:2311.06125v2`).

## Main declarations

- `Papers.arxiv_2311_06125.InputAffineSystem`: nonlinear input-affine dynamical system
  $\dot{x} = f(x) + g(x)u$, $y = h(x)$.
- `Papers.arxiv_2311_06125.LeftGenerator`, `Papers.arxiv_2311_06125.RightGenerator`:
  linear signal generators.
- `Papers.arxiv_2311_06125.SolvesControllabilityPDE`,
  `Papers.arxiv_2311_06125.SolvesObservabilityPDE`: tangential generalized controllability and
  observability PDEs.
- `Papers.arxiv_2311_06125.loewnerFun`, `Papers.arxiv_2311_06125.loewnerV`,
  `Papers.arxiv_2311_06125.loewnerW`, `Papers.arxiv_2311_06125.SolvesLeftLoewnerPDE`,
  `Papers.arxiv_2311_06125.rightLoewnerFun`, `Papers.arxiv_2311_06125.shiftedLoewnerFun`:
  nonlinear Loewner functions (`\label{eq:Loewner_function}`–`\label{eq:shifted_loewner_function}`).
- `Papers.arxiv_2311_06125.AreLoewnerEquivalentAt`: Loewner equivalence of two left/right
  Loewner function pairs in a neighborhood of the origin.
- `Papers.arxiv_2311_06125.loewnerReducedSystem`,
  `Papers.arxiv_2311_06125.reduced_model_loewnerEquivalent`: the reduced-order model built from
  the Loewner functions is Loewner equivalent to the original
  system.

## Source correspondence

- `main.tex`, lines 59–156 (`arXiv:2311.06125v2`).
- Equations (1)–(11) (`\label{eq:nonlinear_system}`–`\label{eq:loewner_eq_model}`), Definition
  1, Theorem 1.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2311_06125

open Matrix Filter Topology
open scoped Matrix

/-! ### Section 2.1: Nonlinear model order reduction based on Loewner functions -/

section NonlinearLoewner

variable {𝕜 : Type*}
variable {n m p ρ ν : Type*}

/-- A nonlinear input-affine dynamical system $\dot{x} = f(x) + g(x)u$, $y = h(x)$ with state
$x \in \mathbb{k}^n$, input $u \in \mathbb{k}^m$, and output $y \in \mathbb{k}^p$, corresponding
to `\label{eq:nonlinear_system}`. -/
@[ext]
structure InputAffineSystem (𝕜 n m p : Type*) where
  /-- The drift vector field $f : \mathbb{k}^n \to \mathbb{k}^n$. -/
  f : (n → 𝕜) → (n → 𝕜)
  /-- The input matrix field $g : \mathbb{k}^n \to \mathbb{k}^{n \times m}$. -/
  g : (n → 𝕜) → Matrix n m 𝕜
  /-- The output map $h : \mathbb{k}^n \to \mathbb{k}^p$. -/
  h : (n → 𝕜) → (p → 𝕜)

/-- The full state velocity $\dot{x} = f(x) + g(x)u$ of an input-affine system at state $x$ and
input $u$. -/
def InputAffineSystem.velocity [CommRing 𝕜] [Fintype m]
    (sys : InputAffineSystem 𝕜 n m p) (x : n → 𝕜) (u : m → 𝕜) : n → 𝕜 :=
  sys.f x + sys.g x *ᵥ u

lemma InputAffineSystem.velocity_def [CommRing 𝕜] [Fintype m]
    (sys : InputAffineSystem 𝕜 n m p) (x : n → 𝕜) (u : m → 𝕜) :
    sys.velocity x u = sys.f x + sys.g x *ᵥ u := by
  rfl

@[simp]
lemma InputAffineSystem.velocity_apply [CommRing 𝕜] [Fintype m]
    (sys : InputAffineSystem 𝕜 n m p) (x : n → 𝕜) (u : m → 𝕜) :
    sys.velocity x u = sys.f x + sys.g x *ᵥ u := by
  rw [InputAffineSystem.velocity_def]

/-- A linear signal generator $\dot{\zeta}_r = \Lambda \zeta_r + \Delta$, $v = R \zeta_r$ driving
the input of the system, corresponding to `\label{eq:left_generator}`. -/
@[ext]
structure LeftGenerator (𝕜 ρ m : Type*) where
  /-- The generator dynamics matrix $\Lambda \in \mathbb{k}^{\rho \times \rho}$. -/
  Λ : Matrix ρ ρ 𝕜
  /-- The generator output matrix $R \in \mathbb{k}^{m \times \rho}$. -/
  R : Matrix m ρ 𝕜

/-- A linear signal generator $\dot{\zeta}_l = M \zeta_l + L \chi$, $\eta = \zeta_l$ driven by the
output of the system, corresponding to `\label{eq:right_generator}`. -/
@[ext]
structure RightGenerator (𝕜 ν p : Type*) where
  /-- The generator dynamics matrix $M \in \mathbb{k}^{\nu \times \nu}$. -/
  M : Matrix ν ν 𝕜
  /-- The generator input matrix $L \in \mathbb{k}^{\nu \times p}$. -/
  L : Matrix ν p 𝕜

/-- The tangential generalized controllability PDE on a
set $U \subseteq \mathbb{k}^\rho$:
$\frac{\partial X}{\partial \zeta_r}(\zeta_r) (\Lambda \zeta_r) = f(X(\zeta_r)) +
g(X(\zeta_r)) R \zeta_r$ for $\zeta_r \in U$, with boundary condition $X(0) = 0$. -/
def SolvesControllabilityPDE [NontriviallyNormedField 𝕜] [Fintype m] [Fintype ρ]
    (sys : InputAffineSystem 𝕜 n m p) (genR : LeftGenerator 𝕜 ρ m)
    (X : (ρ → 𝕜) → (n → 𝕜)) (U : Set (ρ → 𝕜)) : Prop :=
  X 0 = 0 ∧
    ∀ ζ_r ∈ U, DifferentiableAt 𝕜 X ζ_r ∧
      fderiv 𝕜 X ζ_r (genR.Λ *ᵥ ζ_r) =
        sys.f (X ζ_r) + sys.g (X ζ_r) *ᵥ (genR.R *ᵥ ζ_r)

lemma solvesControllabilityPDE_def [NontriviallyNormedField 𝕜] [Fintype m] [Fintype ρ]
    (sys : InputAffineSystem 𝕜 n m p) (genR : LeftGenerator 𝕜 ρ m)
    (X : (ρ → 𝕜) → (n → 𝕜)) (U : Set (ρ → 𝕜)) :
    SolvesControllabilityPDE sys genR X U =
      (X 0 = 0 ∧
        ∀ ζ_r ∈ U, DifferentiableAt 𝕜 X ζ_r ∧
          fderiv 𝕜 X ζ_r (genR.Λ *ᵥ ζ_r) =
            sys.f (X ζ_r) + sys.g (X ζ_r) *ᵥ (genR.R *ᵥ ζ_r)) := by
  rfl

@[simp]
lemma solvesControllabilityPDE_iff [NontriviallyNormedField 𝕜] [Fintype m] [Fintype ρ]
    (sys : InputAffineSystem 𝕜 n m p) (genR : LeftGenerator 𝕜 ρ m)
    (X : (ρ → 𝕜) → (n → 𝕜)) (U : Set (ρ → 𝕜)) :
    SolvesControllabilityPDE sys genR X U ↔
      X 0 = 0 ∧
        ∀ ζ_r ∈ U, DifferentiableAt 𝕜 X ζ_r ∧
          fderiv 𝕜 X ζ_r (genR.Λ *ᵥ ζ_r) =
            sys.f (X ζ_r) + sys.g (X ζ_r) *ᵥ (genR.R *ᵥ ζ_r) := by
  rw [solvesControllabilityPDE_def]

/-- The tangential generalized observability PDE on a set
$V \subseteq \mathbb{k}^n$:
$\frac{\partial Y}{\partial x}(x) f(x) = M Y(x) - L h(x)$ for $x \in V$, with boundary condition
$Y(0) = 0$. -/
def SolvesObservabilityPDE [NontriviallyNormedField 𝕜] [Fintype p] [Fintype ν]
    (sys : InputAffineSystem 𝕜 n m p) (genL : RightGenerator 𝕜 ν p)
    (Y : (n → 𝕜) → (ν → 𝕜)) (V : Set (n → 𝕜)) : Prop :=
  Y 0 = 0 ∧
    ∀ x ∈ V, DifferentiableAt 𝕜 Y x ∧
      fderiv 𝕜 Y x (sys.f x) = genL.M *ᵥ Y x - genL.L *ᵥ sys.h x

lemma solvesObservabilityPDE_def [NontriviallyNormedField 𝕜] [Fintype p] [Fintype ν]
    (sys : InputAffineSystem 𝕜 n m p) (genL : RightGenerator 𝕜 ν p)
    (Y : (n → 𝕜) → (ν → 𝕜)) (V : Set (n → 𝕜)) :
    SolvesObservabilityPDE sys genL Y V =
      (Y 0 = 0 ∧
        ∀ x ∈ V, DifferentiableAt 𝕜 Y x ∧
          fderiv 𝕜 Y x (sys.f x) = genL.M *ᵥ Y x - genL.L *ᵥ sys.h x) := by
  rfl

@[simp]
lemma solvesObservabilityPDE_iff [NontriviallyNormedField 𝕜] [Fintype p] [Fintype ν]
    (sys : InputAffineSystem 𝕜 n m p) (genL : RightGenerator 𝕜 ν p)
    (Y : (n → 𝕜) → (ν → 𝕜)) (V : Set (n → 𝕜)) :
    SolvesObservabilityPDE sys genL Y V ↔
      Y 0 = 0 ∧
        ∀ x ∈ V, DifferentiableAt 𝕜 Y x ∧
          fderiv 𝕜 Y x (sys.f x) = genL.M *ᵥ Y x - genL.L *ᵥ sys.h x := by
  rw [solvesObservabilityPDE_def]

/-- The Loewner function $\mathcal{L}(\zeta_r) = -Y(X(\zeta_r))$. -/
def loewnerFun [Neg 𝕜] (X : (ρ → 𝕜) → (n → 𝕜)) (Y : (n → 𝕜) → (ν → 𝕜)) (ζ_r : ρ → 𝕜) : ν → 𝕜 :=
  -Y (X ζ_r)

lemma loewnerFun_def [Neg 𝕜] (X : (ρ → 𝕜) → (n → 𝕜)) (Y : (n → 𝕜) → (ν → 𝕜)) (ζ_r : ρ → 𝕜) :
    loewnerFun X Y ζ_r = -Y (X ζ_r) := by
  rfl

@[simp]
lemma loewnerFun_apply [Neg 𝕜] (X : (ρ → 𝕜) → (n → 𝕜)) (Y : (n → 𝕜) → (ν → 𝕜)) (ζ_r : ρ → 𝕜) :
    loewnerFun X Y ζ_r = -Y (X ζ_r) := by
  rw [loewnerFun_def]

lemma loewnerFun_zero [AddGroup 𝕜] {X : (ρ → 𝕜) → (n → 𝕜)} {Y : (n → 𝕜) → (ν → 𝕜)}
    (hX : X 0 = 0) (hY : Y 0 = 0) :
    loewnerFun X Y 0 = 0 := by
  simp [hX, hY]

/-- The nonlinear data function
$\mathcal{V}(\zeta_r) = \frac{\partial Y}{\partial x}(X(\zeta_r)) g(X(\zeta_r))$ represented as a
matrix in $\mathbb{k}^{\nu \times m}$ whose action on $u \in \mathbb{k}^m$ is
$\frac{\partial Y}{\partial x}(X(\zeta_r)) (g(X(\zeta_r)) u)$. -/
noncomputable def loewnerV [NontriviallyNormedField 𝕜]
    (sys : InputAffineSystem 𝕜 n m p)
    (X : (ρ → 𝕜) → (n → 𝕜)) (Y : (n → 𝕜) → (ν → 𝕜)) (ζ_r : ρ → 𝕜) : Matrix ν m 𝕜 :=
  Matrix.of fun i j ↦ fderiv 𝕜 Y (X ζ_r) (fun k ↦ sys.g (X ζ_r) k j) i

@[simp]
lemma loewnerV_mulVec [NontriviallyNormedField 𝕜] [Fintype m]
    (sys : InputAffineSystem 𝕜 n m p)
    (X : (ρ → 𝕜) → (n → 𝕜)) (Y : (n → 𝕜) → (ν → 𝕜)) (ζ_r : ρ → 𝕜) (u : m → 𝕜) :
    loewnerV sys X Y ζ_r *ᵥ u = fderiv 𝕜 Y (X ζ_r) (sys.g (X ζ_r) *ᵥ u) := by
  unfold loewnerV
  have hvec : sys.g (X ζ_r) *ᵥ u = ∑ j : m, u j • fun k ↦ sys.g (X ζ_r) k j := by
    ext k
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [hvec, map_sum]
  ext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

/-- The nonlinear output data function $\mathcal{W}(\zeta_r) = h(X(\zeta_r))$. -/
def loewnerW (sys : InputAffineSystem 𝕜 n m p) (X : (ρ → 𝕜) → (n → 𝕜)) (ζ_r : ρ → 𝕜) :
    p → 𝕜 :=
  sys.h (X ζ_r)

lemma loewnerW_def (sys : InputAffineSystem 𝕜 n m p) (X : (ρ → 𝕜) → (n → 𝕜)) (ζ_r : ρ → 𝕜) :
    loewnerW sys X ζ_r = sys.h (X ζ_r) := by
  rfl

@[simp]
lemma loewnerW_apply (sys : InputAffineSystem 𝕜 n m p) (X : (ρ → 𝕜) → (n → 𝕜)) (ζ_r : ρ → 𝕜) :
    loewnerW sys X ζ_r = sys.h (X ζ_r) := by
  rw [loewnerW_def]

/-- The left-Loewner function PDE on a set
$U \subseteq \mathbb{k}^\rho$:
$\frac{\partial \mathcal{L}^l}{\partial \zeta_r}(\zeta_r)(\Lambda \zeta_r) =
M \mathcal{L}^l(\zeta_r) - \mathcal{V}(\zeta_r) R \zeta_r$ for $\zeta_r \in U$, with
$\mathcal{L}^l(0) = 0$. -/
def SolvesLeftLoewnerPDE [NontriviallyNormedField 𝕜] [Fintype m] [Fintype ρ] [Fintype ν]
    (genR : LeftGenerator 𝕜 ρ m) (genL : RightGenerator 𝕜 ν p)
    (V_fun : (ρ → 𝕜) → Matrix ν m 𝕜) (L_left : (ρ → 𝕜) → (ν → 𝕜)) (U : Set (ρ → 𝕜)) : Prop :=
  L_left 0 = 0 ∧
    ∀ ζ_r ∈ U, DifferentiableAt 𝕜 L_left ζ_r ∧
      fderiv 𝕜 L_left ζ_r (genR.Λ *ᵥ ζ_r) =
        genL.M *ᵥ L_left ζ_r - V_fun ζ_r *ᵥ (genR.R *ᵥ ζ_r)

lemma solvesLeftLoewnerPDE_def [NontriviallyNormedField 𝕜] [Fintype m] [Fintype ρ] [Fintype ν]
    (genR : LeftGenerator 𝕜 ρ m) (genL : RightGenerator 𝕜 ν p)
    (V_fun : (ρ → 𝕜) → Matrix ν m 𝕜) (L_left : (ρ → 𝕜) → (ν → 𝕜)) (U : Set (ρ → 𝕜)) :
    SolvesLeftLoewnerPDE genR genL V_fun L_left U =
      (L_left 0 = 0 ∧
        ∀ ζ_r ∈ U, DifferentiableAt 𝕜 L_left ζ_r ∧
          fderiv 𝕜 L_left ζ_r (genR.Λ *ᵥ ζ_r) =
            genL.M *ᵥ L_left ζ_r - V_fun ζ_r *ᵥ (genR.R *ᵥ ζ_r)) := by
  rfl

@[simp]
lemma solvesLeftLoewnerPDE_iff [NontriviallyNormedField 𝕜] [Fintype m] [Fintype ρ] [Fintype ν]
    (genR : LeftGenerator 𝕜 ρ m) (genL : RightGenerator 𝕜 ν p)
    (V_fun : (ρ → 𝕜) → Matrix ν m 𝕜) (L_left : (ρ → 𝕜) → (ν → 𝕜)) (U : Set (ρ → 𝕜)) :
    SolvesLeftLoewnerPDE genR genL V_fun L_left U ↔
      L_left 0 = 0 ∧
        ∀ ζ_r ∈ U, DifferentiableAt 𝕜 L_left ζ_r ∧
          fderiv 𝕜 L_left ζ_r (genR.Λ *ᵥ ζ_r) =
            genL.M *ᵥ L_left ζ_r - V_fun ζ_r *ᵥ (genR.R *ᵥ ζ_r) := by
  rw [solvesLeftLoewnerPDE_def]

/-- The right-Loewner function $\mathcal{L}^r(\zeta_r) = \mathcal{L}(\zeta_r) -
\mathcal{L}^l(\zeta_r)$. -/
def rightLoewnerFun [Sub 𝕜] (L_fun L_left : (ρ → 𝕜) → (ν → 𝕜)) (ζ_r : ρ → 𝕜) : ν → 𝕜 :=
  L_fun ζ_r - L_left ζ_r

lemma rightLoewnerFun_def [Sub 𝕜] (L_fun L_left : (ρ → 𝕜) → (ν → 𝕜)) (ζ_r : ρ → 𝕜) :
    rightLoewnerFun L_fun L_left ζ_r = L_fun ζ_r - L_left ζ_r := by
  rfl

@[simp]
lemma rightLoewnerFun_apply [Sub 𝕜] (L_fun L_left : (ρ → 𝕜) → (ν → 𝕜)) (ζ_r : ρ → 𝕜) :
    rightLoewnerFun L_fun L_left ζ_r = L_fun ζ_r - L_left ζ_r := by
  rw [rightLoewnerFun_def]

/-- The shifted Loewner function $\mathcal{L}_s(\zeta_r) = M \mathcal{L}(\zeta_r) +
L \mathcal{W}(\zeta_r)$. -/
def shiftedLoewnerFun [CommRing 𝕜] [Fintype ν] [Fintype p] (genL : RightGenerator 𝕜 ν p)
    (L_fun : (ρ → 𝕜) → (ν → 𝕜)) (W_fun : (ρ → 𝕜) → (p → 𝕜)) (ζ_r : ρ → 𝕜) : ν → 𝕜 :=
  genL.M *ᵥ L_fun ζ_r + genL.L *ᵥ W_fun ζ_r

lemma shiftedLoewnerFun_def [CommRing 𝕜] [Fintype ν] [Fintype p] (genL : RightGenerator 𝕜 ν p)
    (L_fun : (ρ → 𝕜) → (ν → 𝕜)) (W_fun : (ρ → 𝕜) → (p → 𝕜)) (ζ_r : ρ → 𝕜) :
    shiftedLoewnerFun genL L_fun W_fun ζ_r = genL.M *ᵥ L_fun ζ_r + genL.L *ᵥ W_fun ζ_r := by
  rfl

@[simp]
lemma shiftedLoewnerFun_apply [CommRing 𝕜] [Fintype ν] [Fintype p] (genL : RightGenerator 𝕜 ν p)
    (L_fun : (ρ → 𝕜) → (ν → 𝕜)) (W_fun : (ρ → 𝕜) → (p → 𝕜)) (ζ_r : ρ → 𝕜) :
    shiftedLoewnerFun genL L_fun W_fun ζ_r = genL.M *ᵥ L_fun ζ_r + genL.L *ᵥ W_fun ζ_r := by
  rw [shiftedLoewnerFun_def]

/-- Fundamental identity relating the directional derivative of $\mathcal{L}(\zeta_r) =
-Y(X(\zeta_r))$ along $\Lambda \zeta_r$ to the shifted Loewner function $\mathcal{L}_s$ and
$\mathcal{V}$: when $X$ solves `\label{eq:tang_gen_controllabillity}` and $Y$ solves
`\label{eq:tang_gen_observability}`,
$\frac{\partial \mathcal{L}}{\partial \zeta_r}(\zeta_r)(\Lambda \zeta_r) =
\mathcal{L}_s(\zeta_r) - \mathcal{V}(\zeta_r) R \zeta_r$. -/
theorem fderiv_loewnerFun_apply_generator [NontriviallyNormedField 𝕜]
    [Finite n] [Fintype m] [Fintype p] [Fintype ρ] [Fintype ν]
    {sys : InputAffineSystem 𝕜 n m p} {genR : LeftGenerator 𝕜 ρ m} {genL : RightGenerator 𝕜 ν p}
    {X : (ρ → 𝕜) → (n → 𝕜)} {Y : (n → 𝕜) → (ν → 𝕜)} {U : Set (ρ → 𝕜)} {V : Set (n → 𝕜)}
    (hX : SolvesControllabilityPDE sys genR X U)
    (hY : SolvesObservabilityPDE sys genL Y V)
    {ζ_r : ρ → 𝕜} (hζ : ζ_r ∈ U) (hXζ : X ζ_r ∈ V) :
    fderiv 𝕜 (loewnerFun X Y) ζ_r (genR.Λ *ᵥ ζ_r) =
      shiftedLoewnerFun genL (loewnerFun X Y) (loewnerW sys X) ζ_r -
        loewnerV sys X Y ζ_r *ᵥ (genR.R *ᵥ ζ_r) := by
  have := Fintype.ofFinite n
  have hX_diff : DifferentiableAt 𝕜 X ζ_r := (hX.2 ζ_r hζ).1
  have hY_diff : DifferentiableAt 𝕜 Y (X ζ_r) := (hY.2 (X ζ_r) hXζ).1
  have hcomp : HasFDerivAt (fun z ↦ Y (X z)) ((fderiv 𝕜 Y (X ζ_r)).comp (fderiv 𝕜 X ζ_r)) ζ_r :=
    hY_diff.hasFDerivAt.comp ζ_r hX_diff.hasFDerivAt
  have hneg : HasFDerivAt (loewnerFun X Y) (-((fderiv 𝕜 Y (X ζ_r)).comp (fderiv 𝕜 X ζ_r))) ζ_r :=
    hcomp.neg
  rw [hneg.fderiv, neg_apply, ContinuousLinearMap.comp_apply,
    (hX.2 ζ_r hζ).2, map_add, (hY.2 (X ζ_r) hXζ).2, loewnerV_mulVec, shiftedLoewnerFun_apply,
    loewnerFun_apply, loewnerW_apply, Matrix.mulVec_neg]
  abel

/-- Corollary of `fderiv_loewnerFun_apply_generator`: the right-Loewner function
$\mathcal{L}^r = \mathcal{L} - \mathcal{L}^l$ satisfies the right-Loewner PDE
$\frac{\partial \mathcal{L}^r}{\partial \zeta_r}(\zeta_r)(\Lambda \zeta_r) =
M \mathcal{L}^r(\zeta_r) + L \mathcal{W}(\zeta_r)$. -/
theorem fderiv_rightLoewnerFun_apply_generator [NontriviallyNormedField 𝕜]
    [Finite n] [Fintype m] [Fintype p] [Fintype ρ] [Fintype ν]
    {sys : InputAffineSystem 𝕜 n m p} {genR : LeftGenerator 𝕜 ρ m} {genL : RightGenerator 𝕜 ν p}
    {X : (ρ → 𝕜) → (n → 𝕜)} {Y : (n → 𝕜) → (ν → 𝕜)} {L_left : (ρ → 𝕜) → (ν → 𝕜)}
    {U : Set (ρ → 𝕜)} {V : Set (n → 𝕜)}
    (hX : SolvesControllabilityPDE sys genR X U)
    (hY : SolvesObservabilityPDE sys genL Y V)
    (hLl : SolvesLeftLoewnerPDE genR genL (loewnerV sys X Y) L_left U)
    {ζ_r : ρ → 𝕜} (hζ : ζ_r ∈ U) (hXζ : X ζ_r ∈ V) :
    fderiv 𝕜 (rightLoewnerFun (loewnerFun X Y) L_left) ζ_r (genR.Λ *ᵥ ζ_r) =
      genL.M *ᵥ rightLoewnerFun (loewnerFun X Y) L_left ζ_r +
        genL.L *ᵥ loewnerW sys X ζ_r := by
  have := Fintype.ofFinite n
  have hX_diff : DifferentiableAt 𝕜 X ζ_r := (hX.2 ζ_r hζ).1
  have hY_diff : DifferentiableAt 𝕜 Y (X ζ_r) := (hY.2 (X ζ_r) hXζ).1
  have hL_diff : DifferentiableAt 𝕜 (loewnerFun X Y) ζ_r :=
    (hY_diff.comp ζ_r hX_diff).neg
  have hLl_diff : DifferentiableAt 𝕜 L_left ζ_r := (hLl.2 ζ_r hζ).1
  have hsub :
      fderiv 𝕜 (rightLoewnerFun (loewnerFun X Y) L_left) ζ_r =
        fderiv 𝕜 (loewnerFun X Y) ζ_r - fderiv 𝕜 L_left ζ_r :=
    fderiv_sub hL_diff hLl_diff
  rw [hsub, sub_apply,
    fderiv_loewnerFun_apply_generator hX hY hζ hXζ, (hLl.2 ζ_r hζ).2,
    shiftedLoewnerFun_apply, rightLoewnerFun_apply, Matrix.mulVec_sub]
  abel

/-- Definition 1: two systems with left- and right-Loewner
functions $(\mathcal{L}^l, \mathcal{L}^r)$ and
$(\overline{\mathcal{L}}^l, \overline{\mathcal{L}}^r)$ at $(\Lambda, R, M, L)$ are Loewner
equivalent if $\mathcal{L}^l = \overline{\mathcal{L}}^l$ and
$\mathcal{L}^r = \overline{\mathcal{L}}^r$ in a neighborhood of the origin. -/
def AreLoewnerEquivalentAt [Zero 𝕜] [TopologicalSpace 𝕜]
    (L_left L_right L_left_bar L_right_bar : (ρ → 𝕜) → (ν → 𝕜)) : Prop :=
  L_left =ᶠ[𝓝 0] L_left_bar ∧ L_right =ᶠ[𝓝 0] L_right_bar

lemma areLoewnerEquivalentAt_def [Zero 𝕜] [TopologicalSpace 𝕜]
    (L_left L_right L_left_bar L_right_bar : (ρ → 𝕜) → (ν → 𝕜)) :
    AreLoewnerEquivalentAt L_left L_right L_left_bar L_right_bar =
      (L_left =ᶠ[𝓝 0] L_left_bar ∧ L_right =ᶠ[𝓝 0] L_right_bar) := by
  rfl

@[simp]
lemma areLoewnerEquivalentAt_iff [Zero 𝕜] [TopologicalSpace 𝕜]
    (L_left L_right L_left_bar L_right_bar : (ρ → 𝕜) → (ν → 𝕜)) :
    AreLoewnerEquivalentAt L_left L_right L_left_bar L_right_bar ↔
      L_left =ᶠ[𝓝 0] L_left_bar ∧ L_right =ᶠ[𝓝 0] L_right_bar := by
  rw [areLoewnerEquivalentAt_def]

lemma AreLoewnerEquivalentAt.refl [Zero 𝕜] [TopologicalSpace 𝕜]
    (L_left L_right : (ρ → 𝕜) → (ν → 𝕜)) :
    AreLoewnerEquivalentAt L_left L_right L_left L_right :=
  ⟨EventuallyEq.rfl, EventuallyEq.rfl⟩

@[symm]
lemma AreLoewnerEquivalentAt.symm [Zero 𝕜] [TopologicalSpace 𝕜]
    {L_left L_right L_left_bar L_right_bar : (ρ → 𝕜) → (ν → 𝕜)}
    (h : AreLoewnerEquivalentAt L_left L_right L_left_bar L_right_bar) :
    AreLoewnerEquivalentAt L_left_bar L_right_bar L_left L_right :=
  ⟨h.1.symm, h.2.symm⟩

@[trans]
lemma AreLoewnerEquivalentAt.trans [Zero 𝕜] [TopologicalSpace 𝕜]
    {L_left₁ L_right₁ L_left₂ L_right₂ L_left₃ L_right₃ : (ρ → 𝕜) → (ν → 𝕜)}
    (h₁₂ : AreLoewnerEquivalentAt L_left₁ L_right₁ L_left₂ L_right₂)
    (h₂₃ : AreLoewnerEquivalentAt L_left₂ L_right₂ L_left₃ L_right₃) :
    AreLoewnerEquivalentAt L_left₁ L_right₁ L_left₃ L_right₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.trans h₂₃.2⟩

/-- When $\rho = \nu$ and the Jacobian $J(x_r) = \frac{\partial \mathcal{L}}{\partial \zeta_r}(x_r)$
is nonsingular (provided via its explicit inverse continuous linear map family `J_inv`), the
reduced-order system
$\frac{\partial \mathcal{L}}{\partial \zeta_r}(x_r)\dot{x}_r = \mathcal{L}_s(x_r) -
\mathcal{V}(x_r) u$, $y_r = \mathcal{W}(x_r)$ is an `InputAffineSystem` on state space
$\mathbb{k}^\rho$. -/
def loewnerReducedSystem [NontriviallyNormedField 𝕜]
    (J_inv : (ρ → 𝕜) → ((ρ → 𝕜) →L[𝕜] (ρ → 𝕜)))
    (L_s : (ρ → 𝕜) → (ρ → 𝕜)) (V_fun : (ρ → 𝕜) → Matrix ρ m 𝕜)
    (W_fun : (ρ → 𝕜) → (p → 𝕜)) : InputAffineSystem 𝕜 ρ m p where
  f x_r := J_inv x_r (L_s x_r)
  g x_r := Matrix.of fun i j ↦ -J_inv x_r (fun k ↦ V_fun x_r k j) i
  h x_r := W_fun x_r

lemma loewnerReducedSystem_f_def [NontriviallyNormedField 𝕜]
    (J_inv : (ρ → 𝕜) → ((ρ → 𝕜) →L[𝕜] (ρ → 𝕜)))
    (L_s : (ρ → 𝕜) → (ρ → 𝕜)) (V_fun : (ρ → 𝕜) → Matrix ρ m 𝕜)
    (W_fun : (ρ → 𝕜) → (p → 𝕜)) (x_r : ρ → 𝕜) :
    (loewnerReducedSystem J_inv L_s V_fun W_fun).f x_r = J_inv x_r (L_s x_r) := by
  rfl

@[simp]
lemma loewnerReducedSystem_f [NontriviallyNormedField 𝕜]
    (J_inv : (ρ → 𝕜) → ((ρ → 𝕜) →L[𝕜] (ρ → 𝕜)))
    (L_s : (ρ → 𝕜) → (ρ → 𝕜)) (V_fun : (ρ → 𝕜) → Matrix ρ m 𝕜)
    (W_fun : (ρ → 𝕜) → (p → 𝕜)) (x_r : ρ → 𝕜) :
    (loewnerReducedSystem J_inv L_s V_fun W_fun).f x_r = J_inv x_r (L_s x_r) := by
  rw [loewnerReducedSystem_f_def]

@[simp]
lemma loewnerReducedSystem_g_mulVec [NontriviallyNormedField 𝕜] [Fintype m]
    (J_inv : (ρ → 𝕜) → ((ρ → 𝕜) →L[𝕜] (ρ → 𝕜)))
    (L_s : (ρ → 𝕜) → (ρ → 𝕜)) (V_fun : (ρ → 𝕜) → Matrix ρ m 𝕜)
    (W_fun : (ρ → 𝕜) → (p → 𝕜)) (x_r : ρ → 𝕜) (u : m → 𝕜) :
    (loewnerReducedSystem J_inv L_s V_fun W_fun).g x_r *ᵥ u = -J_inv x_r (V_fun x_r *ᵥ u) := by
  unfold loewnerReducedSystem
  have hvec : V_fun x_r *ᵥ u = ∑ j : m, u j • fun k ↦ V_fun x_r k j := by
    ext k
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [hvec, map_sum]
  ext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

lemma loewnerReducedSystem_h_def [NontriviallyNormedField 𝕜]
    (J_inv : (ρ → 𝕜) → ((ρ → 𝕜) →L[𝕜] (ρ → 𝕜)))
    (L_s : (ρ → 𝕜) → (ρ → 𝕜)) (V_fun : (ρ → 𝕜) → Matrix ρ m 𝕜)
    (W_fun : (ρ → 𝕜) → (p → 𝕜)) (x_r : ρ → 𝕜) :
    (loewnerReducedSystem J_inv L_s V_fun W_fun).h x_r = W_fun x_r := by
  rfl

@[simp]
lemma loewnerReducedSystem_h [NontriviallyNormedField 𝕜]
    (J_inv : (ρ → 𝕜) → ((ρ → 𝕜) →L[𝕜] (ρ → 𝕜)))
    (L_s : (ρ → 𝕜) → (ρ → 𝕜)) (V_fun : (ρ → 𝕜) → Matrix ρ m 𝕜)
    (W_fun : (ρ → 𝕜) → (p → 𝕜)) (x_r : ρ → 𝕜) :
    (loewnerReducedSystem J_inv L_s V_fun W_fun).h x_r = W_fun x_r := by
  rw [loewnerReducedSystem_h_def]

/-- Theorem 1 (`\label{theorem:loewner_eq_model}`, from Simard et al. 2021): for an interconnected
system with $\rho = \nu$ and associated Loewner functions $\mathcal{L}, \mathcal{L}_s, \mathcal{V},
\mathcal{W}, \mathcal{L}^l, \mathcal{L}^r$ (with $\mathcal{L}^l$ solving Eq. (8)
`\label{eq:left_loewner_function}`), if $\frac{\partial \mathcal{L}}{\partial \zeta_r}$ is
nonsingular on $U$ (so `J_inv` is a two-sided inverse to `fderiv 𝕜 L_fun` on $U$), then the
identity controllability map $X_r(\zeta_r) = \zeta_r$ and observability map
$Y_r(x_r) = -\mathcal{L}(x_r)$ solve the controllability and observability PDEs for the reduced
model `\label{eq:loewner_eq_model}`, $\mathcal{L}^l$ solves the left-Loewner PDE for the reduced
model on $U$, and the resulting Loewner functions of the reduced model are identical to
$(\mathcal{L}^l, \mathcal{L}^r)$ (hence Loewner equivalent at $(\Lambda, R, M, L)$). -/
theorem reduced_model_loewnerEquivalent [NontriviallyNormedField 𝕜]
    [Finite n] [Fintype m] [Fintype p] [Fintype ρ]
    {sys : InputAffineSystem 𝕜 n m p} {genR : LeftGenerator 𝕜 ρ m} {genL : RightGenerator 𝕜 ρ p}
    {X : (ρ → 𝕜) → (n → 𝕜)} {Y : (n → 𝕜) → (ρ → 𝕜)} {L_left : (ρ → 𝕜) → (ρ → 𝕜)}
    {J_inv : (ρ → 𝕜) → ((ρ → 𝕜) →L[𝕜] (ρ → 𝕜))}
    {U : Set (ρ → 𝕜)} {V : Set (n → 𝕜)}
    (hX : SolvesControllabilityPDE sys genR X U)
    (hY : SolvesObservabilityPDE sys genL Y V)
    (hXU : ∀ ζ_r ∈ U, X ζ_r ∈ V)
    (hLl : SolvesLeftLoewnerPDE genR genL (loewnerV sys X Y) L_left U)
    (hJ_left : ∀ ζ_r ∈ U, (J_inv ζ_r).comp (fderiv 𝕜 (loewnerFun X Y) ζ_r) = .id 𝕜 (ρ → 𝕜))
    (hJ_right : ∀ ζ_r ∈ U, (fderiv 𝕜 (loewnerFun X Y) ζ_r).comp (J_inv ζ_r) = .id 𝕜 (ρ → 𝕜)) :
    let red := loewnerReducedSystem J_inv
      (shiftedLoewnerFun genL (loewnerFun X Y) (loewnerW sys X))
      (loewnerV sys X Y) (loewnerW sys X)
    let X_r : (ρ → 𝕜) → (ρ → 𝕜) := id
    let Y_r : (ρ → 𝕜) → (ρ → 𝕜) := fun x_r ↦ -loewnerFun X Y x_r
    SolvesControllabilityPDE red genR X_r U ∧
      SolvesObservabilityPDE red genL Y_r U ∧
      (∀ ζ_r ∈ U, loewnerFun X_r Y_r ζ_r = loewnerFun X Y ζ_r) ∧
      (∀ ζ_r ∈ U, loewnerV red X_r Y_r ζ_r = loewnerV sys X Y ζ_r) ∧
      (∀ ζ_r ∈ U, loewnerW red X_r ζ_r = loewnerW sys X ζ_r) ∧
      SolvesLeftLoewnerPDE genR genL (loewnerV red X_r Y_r) L_left U ∧
      AreLoewnerEquivalentAt L_left (rightLoewnerFun (loewnerFun X_r Y_r) L_left)
        L_left (rightLoewnerFun (loewnerFun X Y) L_left) := by
  classical
  have := Fintype.ofFinite n
  intro red X_r Y_r
  have hL_diff : ∀ ζ_r ∈ U, DifferentiableAt 𝕜 (loewnerFun X Y) ζ_r := fun ζ_r hζ ↦
    ((hY.2 (X ζ_r) (hXU ζ_r hζ)).1.comp ζ_r (hX.2 ζ_r hζ).1).neg
  have hYr_diff : ∀ x_r ∈ U, DifferentiableAt 𝕜 Y_r x_r := fun x_r hx ↦
    (hL_diff x_r hx).neg
  have hV_eq : ∀ ζ_r ∈ U, loewnerV red X_r Y_r ζ_r = loewnerV sys X Y ζ_r := by
    intro ζ_r hζ
    ext i j
    have hv :
        loewnerV red X_r Y_r ζ_r *ᵥ Pi.single j 1 =
          loewnerV sys X Y ζ_r *ᵥ Pi.single j 1 := by
      rw [loewnerV_mulVec]
      change fderiv 𝕜 Y_r ζ_r (red.g ζ_r *ᵥ Pi.single j 1) = _
      have hf : fderiv 𝕜 Y_r ζ_r = -fderiv 𝕜 (loewnerFun X Y) ζ_r := by
        change fderiv 𝕜 (fun z ↦ -loewnerFun X Y z) ζ_r = _
        exact fderiv_fun_neg
      rw [hf, loewnerReducedSystem_g_mulVec, neg_apply, map_neg, neg_neg]
      have h_id := ContinuousLinearMap.ext_iff.mp (hJ_right ζ_r hζ)
        (loewnerV sys X Y ζ_r *ᵥ Pi.single j 1)
      simpa [ContinuousLinearMap.comp_apply] using h_id
    simpa [Matrix.mulVec_single, mul_one] using congrFun hv i
  refine ⟨?_, ?_, ?_, hV_eq, ?_, ?_, ?_⟩
  · refine ⟨rfl, fun ζ_r hζ ↦ ⟨differentiableAt_id, ?_⟩⟩
    change fderiv 𝕜 id ζ_r (genR.Λ *ᵥ ζ_r) =
      red.f ζ_r + red.g ζ_r *ᵥ (genR.R *ᵥ ζ_r)
    rw [fderiv_id, ContinuousLinearMap.id_apply, loewnerReducedSystem_f,
      loewnerReducedSystem_g_mulVec, ← sub_eq_add_neg, ← map_sub,
      ← fderiv_loewnerFun_apply_generator hX hY hζ (hXU ζ_r hζ)]
    have h_id := ContinuousLinearMap.ext_iff.mp (hJ_left ζ_r hζ) (genR.Λ *ᵥ ζ_r)
    simpa [ContinuousLinearMap.comp_apply] using h_id.symm
  · refine ⟨by simp [Y_r, hX.1, hY.1], fun x_r hx ↦ ⟨hYr_diff x_r hx, ?_⟩⟩
    have hf : fderiv 𝕜 Y_r x_r = -fderiv 𝕜 (loewnerFun X Y) x_r := by
      change fderiv 𝕜 (fun z ↦ -loewnerFun X Y z) x_r = _
      exact fderiv_fun_neg
    rw [hf, neg_apply, loewnerReducedSystem_f]
    have h_id := ContinuousLinearMap.ext_iff.mp (hJ_right x_r hx)
      (shiftedLoewnerFun genL (loewnerFun X Y) (loewnerW sys X) x_r)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h_id
    rw [h_id, shiftedLoewnerFun_apply, loewnerReducedSystem_h]
    simp only [Y_r, Matrix.mulVec_neg]
    abel
  · intro ζ_r _
    simp [loewnerFun, X_r, Y_r]
  · intro ζ_r _
    rfl
  · refine ⟨hLl.1, fun ζ_r hζ ↦ ⟨(hLl.2 ζ_r hζ).1, ?_⟩⟩
    rw [hV_eq ζ_r hζ]
    exact (hLl.2 ζ_r hζ).2
  · refine ⟨EventuallyEq.rfl, Filter.Eventually.of_forall fun ζ_r ↦ ?_⟩
    simp [rightLoewnerFun, loewnerFun, X_r, Y_r]

end NonlinearLoewner

end Papers.arxiv_2311_06125
