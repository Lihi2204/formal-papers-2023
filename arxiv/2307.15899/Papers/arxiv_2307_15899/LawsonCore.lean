module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Crouseilles, Xue Hong, "Exponential
   DG methods for Vlasov equations", arXiv:2307.15899, https://arxiv.org/abs/2307.15899.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Lawson Exponential Runge–Kutta Integrators and Linear Invariant Conservation

Reusable foundation for the exponential Lawson time integrators and discrete Poisson conservation
theorems across the 1dx-1dv Vlasov–Ampère, 1dx-2dv Vlasov–Maxwell, and 2dx-2dv Vlasov–Maxwell
systems:

1. Matrix exponential ODE uniqueness `eq_exp_smul_of_hasDerivAt` over both `ℝ` and `ℂ` (via the
   canonical operator-norm `Matrix.Norms.Operator` topology).
2. First-order Lawson Euler (`lawsonEulerStep`, `lawsonEulerIter`) and general explicit $s$-stage
   Lawson Runge–Kutta methods (`lawsonRKStages`, `lawsonRKStep`, `lawsonRKIter`) parameterized
   by canonical `ButcherTableau` from `PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta`.
3. Master linear invariant conservation theorem: if a linear map $\Phi$ satisfies $\Phi(L u) = 0$
   and $\Phi(N(u)) = 0$ for all $u$, then $\Phi(\exp(\tau L) u) = \Phi(u)$ for all
   $\tau \in \mathbb{R}$, and every explicit Lawson Runge–Kutta scheme (including Lawson Euler)
   preserves $\Phi(U^n) = \Phi(U^0)$ for all $n \in \mathbb{N}$.
4. Concrete conservative periodic centered finite-difference operators in velocity (`centralDiff2`
   and fourth-order `centralDiff4`) with zero-sum conservation $\sum_j (\mathcal{D} f)_j = 0$.

## Main declarations

- `hasDerivAt_exp_real_smul_left`, `hasDerivAt_exp_real_smul_right`, `eq_exp_smul_of_hasDerivAt`
- `linear_invariant_exp_smul`
- `lawsonEulerStep`, `lawsonEulerIter`, `lawsonRKStages`, `lawsonRKStep`, `lawsonRKIter`
- `forwardEulerTableau`, `lawsonEulerStep_eq_lawsonRKStep`
- `lawsonRKStep_preserves_invariant`, `lawsonRKIter_preserves_invariant`,
  `lawsonEulerIter_preserves_invariant`
- `centralDiff2`, `sum_centralDiff2`, `centralDiff4`, `sum_centralDiff4`

## Source correspondence

`exponentialDG.tex` (`arXiv:2307.15899`):
- Section 3.1, equation `\eqref{eq:Lawson}` (L597–609) and Proposition 3
  (L659–712).
- Section 3.2, equation `\eqref{expo_DG_1}` (L846–853) and Proposition 5
  (L1098–1135).
- Section 4.2, equation `\eqref{lawson_fourier2D}` (L1580–1595) and Proposition 8 (L1588–1723).
- Section 5.1, fourth-order centered finite difference operator CD4 (L419, L1749–1758).
-/

namespace Papers.arxiv_2307_15899

open Matrix

public section

noncomputable section

/-! ### 1. Matrix Exponential Derivatives and ODE Uniqueness over `ℝ` and `ℂ` -/

section MatrixExpODE

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- Right derivative of $t \mapsto \exp(t L)$ for $L \in \mathbb{M}_{\iota,\iota}(\mathbb{k})$
with $\mathbb{k} \in \{\mathbb{R}, \mathbb{C}\}$. -/
theorem hasDerivAt_exp_real_smul_right (L : Matrix ι ι 𝕜) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • L)) (NormedSpace.exp (t • L) * L) t := by
  open scoped Matrix.Norms.Operator in
  exact hasDerivAt_exp_smul_const (𝕂 := ℝ) L t

/-- Left derivative of $t \mapsto \exp(t L)$ for $L \in \mathbb{M}_{\iota,\iota}(\mathbb{k})$. -/
theorem hasDerivAt_exp_real_smul_left (L : Matrix ι ι 𝕜) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • L)) (L * NormedSpace.exp (t • L)) t := by
  open scoped Matrix.Norms.Operator in
  exact hasDerivAt_exp_smul_const' (𝕂 := ℝ) L t

/-- Matrix exponential ODE uniqueness: if $E : \mathbb{R} \to \mathbb{M}_{\iota,\iota}(\mathbb{k})$
satisfies $E(0) = I$ and $E'(t) = L E(t)$ for all $t \in \mathbb{R}$, then $E(t) = \exp(t L)$. -/
theorem eq_exp_smul_of_hasDerivAt (L : Matrix ι ι 𝕜) (E : ℝ → Matrix ι ι 𝕜)
    (h0 : E 0 = 1) (hderiv : ∀ t : ℝ, HasDerivAt E (L * E t) t) (t : ℝ) :
    E t = NormedSpace.exp (t • L) := by
  open scoped Matrix.Norms.Operator in
  let G : ℝ → Matrix ι ι 𝕜 := fun u ↦ NormedSpace.exp ((-u) • L) * E u
  have hGderiv : ∀ u : ℝ, HasDerivAt G 0 u := by
    intro u
    have h1 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • L))
        (NormedSpace.exp ((-u) • L) * (-L)) u := by
      have hneg : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • (-L)))
          (NormedSpace.exp (u • (-L)) * (-L)) u :=
        hasDerivAt_exp_real_smul_right (-L) u
      simpa [smul_neg, neg_smul] using hneg
    have hmul : HasDerivAt G
        (NormedSpace.exp ((-u) • L) * (-L) * E u + NormedSpace.exp ((-u) • L) * (L * E u)) u :=
      h1.mul (hderiv u)
    have hzero : NormedSpace.exp ((-u) • L) * (-L) * E u +
        NormedSpace.exp ((-u) • L) * (L * E u) = 0 := by
      simp [Matrix.mul_assoc]
    rwa [hzero] at hmul
  have hconst : G t = G 0 :=
    is_const_of_deriv_eq_zero (fun u ↦ (hGderiv u).differentiableAt)
      (fun u ↦ (hGderiv u).deriv) t 0
  have hG0 : G 0 = 1 := by
    simp [G, h0, NormedSpace.exp_zero]
  have hGt : NormedSpace.exp ((-t) • L) * E t = 1 := hconst.trans hG0
  calc E t = (NormedSpace.exp (t • L) * NormedSpace.exp (-(t • L))) * E t := by
        rw [Matrix.exp_mul_exp_neg, one_mul]
    _ = NormedSpace.exp (t • L) * (NormedSpace.exp ((-t) • L) * E t) := by
        rw [Matrix.mul_assoc, neg_smul]
    _ = NormedSpace.exp (t • L) := by rw [hGt, mul_one]

/-- Entrywise derivative of a matrix-valued curve implies `HasDerivAt` for the matrix curve. -/
theorem hasDerivAt_matrix_of_entries {κ : Type*} [Finite κ] (E E' : ℝ → Matrix κ κ 𝕜) (t : ℝ)
    (h : ∀ i j : κ, HasDerivAt (fun s : ℝ ↦ E s i j) (E' t i j) t) :
    HasDerivAt E (E' t) t := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  open scoped Matrix.Norms.Operator in
  have hdecomp : ∀ M : Matrix κ κ 𝕜,
      M = ∑ i : κ, ∑ j : κ, M i j • Matrix.single i j (1 : 𝕜) := by
    intro M
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ ↦ by simp [ha]
    · simp
  have heq : E = fun s : ℝ ↦
      ∑ i : κ, ∑ j : κ, E s i j • Matrix.single i j (1 : 𝕜) :=
    funext fun s ↦ hdecomp (E s)
  rw [heq, hdecomp (E' t)]
  refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
  exact (h i j).smul_const (Matrix.single i j (1 : 𝕜))

/-- Master linear-invariant preservation by matrix exponentials: if a `𝕜`-linear map $\Phi$
annihilates $L$ ($\Phi(L u) = 0$ for all $u$), then $\Phi(\exp(t L) u) = \Phi(u)$ for all
$t \in \mathbb{R}$ and all $u$. -/
theorem linear_invariant_exp_smul {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (L : Matrix ι ι 𝕜) (Φ : (ι → 𝕜) →ₗ[𝕜] W)
    (hΦL : ∀ u : ι → 𝕜, Φ (L *ᵥ u) = 0) (t : ℝ) (u : ι → 𝕜) :
    Φ (NormedSpace.exp (t • L) *ᵥ u) = Φ u := by
  open scoped Matrix.Norms.Operator in
  let _ : NormedSpace ℝ W := NormedSpace.restrictScalars ℝ 𝕜 W
  let ψ : Matrix ι ι 𝕜 →ₗ[ℝ] W :=
    { toFun := fun M ↦ Φ (M *ᵥ u)
      map_add' := fun A B ↦ by rw [Matrix.add_mulVec, map_add]
      map_smul' := fun r A ↦ by
        have h1 : (r • A) *ᵥ u = (r : 𝕜) • (A *ᵥ u) := by
          ext i
          simp only [Matrix.smul_mulVec, Pi.smul_apply, RCLike.real_smul_eq_coe_mul,
            smul_eq_mul]
        rw [h1, map_smul]
        rfl }
  have hcont : Continuous ψ := LinearMap.continuous_of_finiteDimensional ψ
  let ψc : Matrix ι ι 𝕜 →L[ℝ] W := ⟨ψ, hcont⟩
  have hderiv : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ Φ (NormedSpace.exp (r • L) *ᵥ u)) 0 s := by
    intro s
    have hd := ψc.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_real_smul_left L s)
    have hval : ψc (L * NormedSpace.exp (s • L)) = 0 := by
      change Φ ((L * NormedSpace.exp (s • L)) *ᵥ u) = 0
      rw [← mulVec_mulVec]
      exact hΦL _
    have hd' : HasDerivAt (fun r : ℝ ↦ Φ (NormedSpace.exp (r • L) *ᵥ u))
        (ψc (L * NormedSpace.exp (s • L))) s := by
      convert hd using 1
      funext r
      rfl
    rwa [hval] at hd'
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0
  simpa [NormedSpace.exp_zero, one_mulVec] using hconst

end MatrixExpODE

/-! ### 2. Lawson Euler and Explicit Lawson Runge–Kutta Integrators -/

section LawsonIntegrators

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- One step of the first-order Lawson Euler scheme:
$U^{n+1} = \exp(\Delta t L) U^n + \Delta t \exp(\Delta t L) N(U^n)$. -/
def lawsonEulerStep (L : Matrix ι ι 𝕜) (N : (ι → 𝕜) → (ι → 𝕜))
    (dt : ℝ) (U : ι → 𝕜) : ι → 𝕜 :=
  NormedSpace.exp (dt • L) *ᵥ U + dt • (NormedSpace.exp (dt • L) *ᵥ N U)

/-- Definitional unfolding of `lawsonEulerStep`. -/
lemma lawsonEulerStep_def (L : Matrix ι ι 𝕜) (N : (ι → 𝕜) → (ι → 𝕜))
    (dt : ℝ) (U : ι → 𝕜) :
    lawsonEulerStep L N dt U =
      NormedSpace.exp (dt • L) *ᵥ U + dt • (NormedSpace.exp (dt • L) *ᵥ N U) := by
  rfl

/-- Iterated first-order Lawson Euler trajectory $U^n$. -/
def lawsonEulerIter (L : Matrix ι ι 𝕜) (N : (ι → 𝕜) → (ι → 𝕜))
    (dt : ℝ) (U₀ : ι → 𝕜) : ℕ → (ι → 𝕜)
  | 0 => U₀
  | n + 1 => lawsonEulerStep L N dt (lawsonEulerIter L N dt U₀ n)

/-- Initial value of `lawsonEulerIter`. -/
@[simp]
lemma lawsonEulerIter_zero (L : Matrix ι ι 𝕜) (N : (ι → 𝕜) → (ι → 𝕜))
    (dt : ℝ) (U₀ : ι → 𝕜) :
    lawsonEulerIter L N dt U₀ 0 = U₀ := by
  rfl

/-- Step recurrence for `lawsonEulerIter`. -/
@[simp]
lemma lawsonEulerIter_succ (L : Matrix ι ι 𝕜) (N : (ι → 𝕜) → (ι → 𝕜))
    (dt : ℝ) (U₀ : ι → 𝕜) (n : ℕ) :
    lawsonEulerIter L N dt U₀ (n + 1) =
      lawsonEulerStep L N dt (lawsonEulerIter L N dt U₀ n) := by
  rfl

/-- Explicit $s$-stage Lawson Runge–Kutta internal stages computed recursively for an explicit
`ButcherTableau`:
$U^{(i)} = \exp(c_i \Delta t L) U + \Delta t \sum_{j < i} a_{ij}
\exp((c_i - c_j)\Delta t L) N(U^{(j)})$. -/
def lawsonRKStage {s : ℕ} (T : ButcherTableau s) (L : Matrix ι ι 𝕜)
    (N : (ι → 𝕜) → (ι → 𝕜)) (dt : ℝ) (U : ι → 𝕜) : (i : ℕ) → (i < s) → (ι → 𝕜)
  | i, hi =>
    NormedSpace.exp ((T.nodes ⟨i, hi⟩ * dt) • L) *ᵥ U +
      dt • ∑ j : Fin i,
        T.matrix ⟨i, hi⟩ ⟨j.1, Nat.lt_trans j.2 hi⟩ •
          (NormedSpace.exp (((T.nodes ⟨i, hi⟩ - T.nodes ⟨j.1, Nat.lt_trans j.2 hi⟩) * dt) • L) *ᵥ
            N (lawsonRKStage T L N dt U j.1 (Nat.lt_trans j.2 hi)))

/-- Vector of all $s$ internal stages of an explicit Lawson Runge–Kutta step. -/
def lawsonRKStages {s : ℕ} (T : ButcherTableau s) (L : Matrix ι ι 𝕜)
    (N : (ι → 𝕜) → (ι → 𝕜)) (dt : ℝ) (U : ι → 𝕜) (i : Fin s) : ι → 𝕜 :=
  lawsonRKStage T L N dt U i.1 i.2

/-- One step of a general $s$-stage explicit Lawson Runge–Kutta method associated to
`ButcherTableau`:
$U^{n+1} = \exp(\Delta t L) U^n + \Delta t \sum_{i=1}^s b_i
\exp((1 - c_i)\Delta t L) N(U^{(i)})$. -/
def lawsonRKStep {s : ℕ} (T : ButcherTableau s) (L : Matrix ι ι 𝕜)
    (N : (ι → 𝕜) → (ι → 𝕜)) (dt : ℝ) (U : ι → 𝕜) : ι → 𝕜 :=
  NormedSpace.exp (dt • L) *ᵥ U +
    dt • ∑ i : Fin s,
      T.weights i •
        (NormedSpace.exp (((1 - T.nodes i) * dt) • L) *ᵥ
          N (lawsonRKStages T L N dt U i))

/-- Definitional unfolding of `lawsonRKStep`. -/
lemma lawsonRKStep_def {s : ℕ} (T : ButcherTableau s) (L : Matrix ι ι 𝕜)
    (N : (ι → 𝕜) → (ι → 𝕜)) (dt : ℝ) (U : ι → 𝕜) :
    lawsonRKStep T L N dt U =
      NormedSpace.exp (dt • L) *ᵥ U +
        dt • ∑ i : Fin s,
          T.weights i •
            (NormedSpace.exp (((1 - T.nodes i) * dt) • L) *ᵥ
              N (lawsonRKStages T L N dt U i)) := by
  rfl

/-- Iterated explicit Lawson Runge–Kutta trajectory $U^n$. -/
def lawsonRKIter {s : ℕ} (T : ButcherTableau s) (L : Matrix ι ι 𝕜)
    (N : (ι → 𝕜) → (ι → 𝕜)) (dt : ℝ) (U₀ : ι → 𝕜) : ℕ → (ι → 𝕜)
  | 0 => U₀
  | n + 1 => lawsonRKStep T L N dt (lawsonRKIter T L N dt U₀ n)

/-- Initial value of `lawsonRKIter`. -/
@[simp]
lemma lawsonRKIter_zero {s : ℕ} (T : ButcherTableau s) (L : Matrix ι ι 𝕜)
    (N : (ι → 𝕜) → (ι → 𝕜)) (dt : ℝ) (U₀ : ι → 𝕜) :
    lawsonRKIter T L N dt U₀ 0 = U₀ := by
  rfl

/-- Step recurrence for `lawsonRKIter`. -/
@[simp]
lemma lawsonRKIter_succ {s : ℕ} (T : ButcherTableau s) (L : Matrix ι ι 𝕜)
    (N : (ι → 𝕜) → (ι → 𝕜)) (dt : ℝ) (U₀ : ι → 𝕜) (n : ℕ) :
    lawsonRKIter T L N dt U₀ (n + 1) =
      lawsonRKStep T L N dt (lawsonRKIter T L N dt U₀ n) := by
  rfl

/-- The 1-stage forward Euler Butcher tableau ($A = 0, b = (1), c = (0)$). -/
def forwardEulerTableau : ButcherTableau 1 where
  matrix := 0
  weights := fun _ ↦ 1
  nodes := fun _ ↦ 0

/-- Forward Euler is an explicit Butcher tableau. -/
theorem forwardEulerTableau_isExplicit : forwardEulerTableau.IsExplicit := by
  intro i j _
  rfl

/-- First-order Lawson Euler is a special case of `lawsonRKStep` for `forwardEulerTableau`. -/
theorem lawsonEulerStep_eq_lawsonRKStep (L : Matrix ι ι 𝕜) (N : (ι → 𝕜) → (ι → 𝕜))
    (dt : ℝ) (U : ι → 𝕜) :
    lawsonEulerStep L N dt U = lawsonRKStep forwardEulerTableau L N dt U := by
  rw [lawsonEulerStep_def, lawsonRKStep_def, Fin.sum_univ_one]
  have hstage : lawsonRKStages forwardEulerTableau L N dt U 0 = U := by
    unfold lawsonRKStages lawsonRKStage
    have h0 : forwardEulerTableau.nodes 0 = 0 := rfl
    rw [h0, zero_mul, zero_smul, NormedSpace.exp_zero, one_mulVec]
    simp
  have hw : forwardEulerTableau.weights 0 = 1 := rfl
  have hn : forwardEulerTableau.nodes 0 = 0 := rfl
  rw [hstage, hw, hn]
  simp

/-- Master one-step conservation theorem: any `𝕜`-linear invariant $\Phi$ satisfying $\Phi(Lu) = 0$
and $\Phi(N(u)) = 0$ is preserved by every explicit Lawson Runge–Kutta step. -/
theorem lawsonRKStep_preserves_invariant {s : ℕ} {W : Type*}
    [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (T : ButcherTableau s) (L : Matrix ι ι 𝕜) (N : (ι → 𝕜) → (ι → 𝕜))
    (Φ : (ι → 𝕜) →ₗ[𝕜] W)
    (hΦL : ∀ u : ι → 𝕜, Φ (L *ᵥ u) = 0)
    (hΦN : ∀ u : ι → 𝕜, Φ (N u) = 0)
    (dt : ℝ) (U : ι → 𝕜) :
    Φ (lawsonRKStep T L N dt U) = Φ U := by
  rw [lawsonRKStep_def, map_add, linear_invariant_exp_smul L Φ hΦL dt U]
  have hsmul : ∀ (r : ℝ) (v : ι → 𝕜), Φ (r • v) = (r : 𝕜) • Φ v := by
    intro r v
    have h1 : r • v = (r : 𝕜) • v := by
      ext i
      simp only [Pi.smul_apply, RCLike.real_smul_eq_coe_mul, smul_eq_mul]
    rw [h1, map_smul]
  rw [hsmul, map_sum]
  have hzero : ∀ i : Fin s,
      Φ (T.weights i •
        (NormedSpace.exp (((1 - T.nodes i) * dt) • L) *ᵥ
          N (lawsonRKStages T L N dt U i))) = 0 := by
    intro i
    rw [hsmul, linear_invariant_exp_smul L Φ hΦL, hΦN, smul_zero]
  simp [hzero]

/-- Master multi-step conservation theorem: every explicit Lawson Runge–Kutta trajectory preserves
any linear invariant $\Phi$ annihilating $L$ and $N$. -/
theorem lawsonRKIter_preserves_invariant {s : ℕ} {W : Type*}
    [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (T : ButcherTableau s) (L : Matrix ι ι 𝕜) (N : (ι → 𝕜) → (ι → 𝕜))
    (Φ : (ι → 𝕜) →ₗ[𝕜] W)
    (hΦL : ∀ u : ι → 𝕜, Φ (L *ᵥ u) = 0)
    (hΦN : ∀ u : ι → 𝕜, Φ (N u) = 0)
    (dt : ℝ) (U₀ : ι → 𝕜) (n : ℕ) :
    Φ (lawsonRKIter T L N dt U₀ n) = Φ U₀ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [lawsonRKIter_succ, lawsonRKStep_preserves_invariant T L N Φ hΦL hΦN, ih]

/-- Multi-step conservation theorem specialized to the first-order Lawson Euler scheme. -/
theorem lawsonEulerIter_preserves_invariant {W : Type*}
    [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (L : Matrix ι ι 𝕜) (N : (ι → 𝕜) → (ι → 𝕜))
    (Φ : (ι → 𝕜) →ₗ[𝕜] W)
    (hΦL : ∀ u : ι → 𝕜, Φ (L *ᵥ u) = 0)
    (hΦN : ∀ u : ι → 𝕜, Φ (N u) = 0)
    (dt : ℝ) (U₀ : ι → 𝕜) (n : ℕ) :
    Φ (lawsonEulerIter L N dt U₀ n) = Φ U₀ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [lawsonEulerIter_succ, lawsonEulerStep_eq_lawsonRKStep,
      lawsonRKStep_preserves_invariant forwardEulerTableau L N Φ hΦL hΦN, ih]

end LawsonIntegrators

/-! ### 3. Conservative Periodic Centered Finite-Difference Operators in Velocity -/

section VelocityFiniteDifferences

variable {E : Type*} [AddCommGroup E]

private lemma sum_shift_eq {Nv : ℕ} [NeZero Nv] (f : Fin Nv → E) (k : Fin Nv) :
    ∑ j : Fin Nv, f (j + k) = ∑ j : Fin Nv, f j :=
  Fintype.sum_equiv (Equiv.addRight k) _ _ (fun _ ↦ rfl)

variable [Module ℝ E]

/-- Second-order periodic centered finite difference operator
$(\mathcal{D}_2 f)_j = \frac{f_{j+1} - f_{j-1}}{2 \Delta v}$ on `Fin Nv`. -/
def centralDiff2 {Nv : ℕ} [NeZero Nv] (dv : ℝ) (f : Fin Nv → E) (j : Fin Nv) : E :=
  (2 * dv)⁻¹ • (f (j + 1) - f (j - 1))

/-- Fourth-order periodic centered finite difference operator CD4
$(\mathcal{D}_4 f)_j = \frac{-f_{j+2} + 8 f_{j+1} - 8 f_{j-1} + f_{j-2}}{12 \Delta v}$
on `Fin Nv`. -/
def centralDiff4 {Nv : ℕ} [NeZero Nv] (dv : ℝ) (f : Fin Nv → E) (j : Fin Nv) : E :=
  (12 * dv)⁻¹ • (-(f (j + 2)) + (8 : ℝ) • f (j + 1) - (8 : ℝ) • f (j - 1) + f (j - 2))

/-- Conservation property of second-order centered finite differences:
$\sum_j (\mathcal{D}_2 f)_j = 0$. -/
theorem sum_centralDiff2 {Nv : ℕ} [NeZero Nv] (dv : ℝ) (f : Fin Nv → E) :
    ∑ j : Fin Nv, centralDiff2 dv f j = 0 := by
  unfold centralDiff2
  rw [← Finset.smul_sum, Finset.sum_sub_distrib]
  have h1 : ∑ j : Fin Nv, f (j + 1) = ∑ j : Fin Nv, f j := sum_shift_eq f 1
  have h2 : ∑ j : Fin Nv, f (j - 1) = ∑ j : Fin Nv, f j := by
    simpa [sub_eq_add_neg] using sum_shift_eq f (-1)
  rw [h1, h2, sub_self, smul_zero]

/-- Conservation property of fourth-order centered finite differences CD4:
$\sum_j (\mathcal{D}_4 f)_j = 0$. -/
theorem sum_centralDiff4 {Nv : ℕ} [NeZero Nv] (dv : ℝ) (f : Fin Nv → E) :
    ∑ j : Fin Nv, centralDiff4 dv f j = 0 := by
  unfold centralDiff4
  rw [← Finset.smul_sum]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.smul_sum]
  have h1 : ∑ j : Fin Nv, f (j + 1) = ∑ j : Fin Nv, f j := sum_shift_eq f 1
  have h2 : ∑ j : Fin Nv, f (j - 1) = ∑ j : Fin Nv, f j := by
    simpa [sub_eq_add_neg] using sum_shift_eq f (-1)
  have h3 : ∑ j : Fin Nv, f (j + 2) = ∑ j : Fin Nv, f j := sum_shift_eq f 2
  have h4 : ∑ j : Fin Nv, f (j - 2) = ∑ j : Fin Nv, f j := by
    simpa [sub_eq_add_neg] using sum_shift_eq f (-2)
  rw [h1, h2, h3, h4]
  simp

end VelocityFiniteDifferences

end

end

end Papers.arxiv_2307_15899
