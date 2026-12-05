module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W J P van Tonder, J Links, "Supersymmetry
   and integrability for a class of XY central spin models", arXiv:2303.17837 (v1),
   https://arxiv.org/abs/2303.17837. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic

/-!
# Definitions for Supersymmetric and Integrable $XY$ Central Spin Models

This module formalizes the core algebraic structures, operators, model parameters, and Bethe
Ansatz quantities from W. J. P. van Tonder and J. Links, *"Supersymmetry and integrability for a
class of $XY$ central spin models"*, `arXiv:2303.17837v1`:

1. **Spin axes, Levi-Civita symbol, and canonical commutation relations** (Section 2, Eq. (1)):
   `SpinAxis`, `leviCivita`, `CentralSpinSystem`, and the spin-$1/2$ bath predicate
   `CentralSpinSystem.IsSpinHalfBath`.
2. **Central spin $XY$ Hamiltonian, model parameters, and supercharges** (Section 2, Eqs. (2)–(4)):
   `CouplingParams`, `hamiltonian`, `ModelParams`, `fPlus`, `fMinus`, `centralPlus`,
   `centralMinus`, `superchargePlus`, `superchargeMinus`, and the operator `operatorQ`.
3. **Generalized Gaudin conserved operators** (Section 3, Eqs. (5)–(7)) and **modified conserved
   operators** (Section 4, Eq. (8)): `gaudinPlus`, `gaudinMinus`, `conservedQ`,
   `conservedQExplicit`, and `modifiedConservedQ`.
4. **Bethe Ansatz polynomials, rational function $S(u)$, and energy formulas** (Section 4,
   Eqs. (9)–(13)): `QuadraticEigenvalueRelation`, `alphaPlus`, `alphaMinus`, `alphaParam`,
   `paramEigenvalue`, `bethePolyQ`, `bethePolyP`, `betheRatS`, `bethePolyQS`, `betheLinearF`,
   `BetheAnsatzEquation`, `SummedBetheEquation`, `eigenvalueQ`, `eigenvalueQParam`, and
   `energySqFormula`.
-/

public section

namespace Papers.arxiv_2303_17837

open Complex Polynomial BigOperators Finset
open scoped Polynomial

/-! ## Section 2: Spin Axes, Levi-Civita Symbol, and Spin Operator Systems -/

/-- The three spatial spin axes $\{x, y, z\}$ indexing spin components $S_j^\alpha$. -/
inductive SpinAxis : Type
  | x : SpinAxis
  | y : SpinAxis
  | z : SpinAxis
  deriving DecidableEq, Repr, Inhabited

/-- `Fintype` instance for `SpinAxis` enumerating $\{x, y, z\}$. -/
instance instFintypeSpinAxis : Fintype SpinAxis where
  elems := {.x, .y, .z}
  complete a := by cases a <;> decide

/-- Expanding a sum over `SpinAxis` into its $x$, $y$, and $z$ terms. -/
@[simp]
theorem sum_spinAxis {M : Type*} [AddCommMonoid M] (f : SpinAxis → M) :
    ∑ a : SpinAxis, f a = f .x + f .y + f .z := by
  change (({.x, .y, .z} : Finset SpinAxis).sum f) = f .x + f .y + f .z
  simp [add_assoc]

/-- The three-dimensional Levi-Civita symbol $\varepsilon^{\alpha\beta\gamma} \in \mathbb{R}$ on
$\{x, y, z\}$. -/
def leviCivita : SpinAxis → SpinAxis → SpinAxis → ℝ
  | .x, .y, .z => 1
  | .y, .z, .x => 1
  | .z, .x, .y => 1
  | .x, .z, .y => -1
  | .z, .y, .x => -1
  | .y, .x, .z => -1
  | _, _, _ => 0

@[simp] theorem leviCivita_x_y_z : leviCivita .x .y .z = 1 := by rfl
@[simp] theorem leviCivita_y_z_x : leviCivita .y .z .x = 1 := by rfl
@[simp] theorem leviCivita_z_x_y : leviCivita .z .x .y = 1 := by rfl
@[simp] theorem leviCivita_x_z_y : leviCivita .x .z .y = -1 := by rfl
@[simp] theorem leviCivita_z_y_x : leviCivita .z .y .x = -1 := by rfl
@[simp] theorem leviCivita_y_x_z : leviCivita .y .x .z = -1 := by rfl

@[simp]
theorem leviCivita_self_left (a b : SpinAxis) : leviCivita a a b = 0 := by
  cases a <;> cases b <;> rfl

@[simp]
theorem leviCivita_self_right (a b : SpinAxis) : leviCivita a b b = 0 := by
  cases a <;> cases b <;> rfl

@[simp]
theorem leviCivita_self_outer (a b : SpinAxis) : leviCivita a b a = 0 := by
  cases a <;> cases b <;> rfl

theorem leviCivita_swap_first_two (a b c : SpinAxis) :
    leviCivita b a c = -leviCivita a b c := by
  cases a <;> cases b <;> cases c <;> norm_num [leviCivita]

/-- A system of $L + 1$ quantum spin operators $\{S_j^x, S_j^y, S_j^z : j = 0, \dots, L\}$ in an
associative $\mathbb{C}$-algebra $A$, where index $0$ is the spin-$1/2$ central spin (`S0`) and
indices $j \in \mathrm{Fin}\,L$ are the $L$ bath spins (`S`), satisfying the canonical commutation
relations (Eq. (1)):
$$[S_j^\alpha, S_k^\beta] = i \delta_{jk} \sum_{\gamma} \varepsilon^{\alpha\beta\gamma} S_j^\gamma$$
together with the spin-$1/2$ algebra relations for the central spin $S_0^\alpha$. -/
structure CentralSpinSystem (L : ℕ) (A : Type*) [Ring A] [Algebra ℂ A] where
  /-- The central spin operators $S_0^\alpha$ for $\alpha \in \{x, y, z\}$. -/
  S0 : SpinAxis → A
  /-- The bath spin operators $S_j^\alpha$ for $j \in \{1, \dots, L\}$ and
  $\alpha \in \{x, y, z\}$. -/
  S : Fin L → SpinAxis → A
  /-- Canonical commutation relations for the central spin (Eq. (1) for $j = k = 0$). -/
  comm_S0 (a b : SpinAxis) :
    S0 a * S0 b - S0 b * S0 a =
      Complex.I • ∑ c : SpinAxis, (leviCivita a b c : ℂ) • S0 c
  /-- The central spin operators commute with all bath spin operators
  (Eq. (1) for $j = 0 \ne k$). -/
  comm_S0_S (a b : SpinAxis) (j : Fin L) :
    S0 a * S j b - S j b * S0 a = 0
  /-- Canonical commutation relations for the bath spins
  (Eq. (1) for $j, k \in \{1, \dots, L\}$). -/
  comm_S (j k : Fin L) (a b : SpinAxis) :
    S j a * S k b - S k b * S j a =
      if j = k then
        Complex.I • ∑ c : SpinAxis, (leviCivita a b c : ℂ) • S j c
      else 0
  /-- The central spin is fixed to be spin-$1/2$: $(S_0^\alpha)^2 = \frac{1}{4} I$. -/
  S0_sq (a : SpinAxis) : S0 a * S0 a = ((1 / 4 : ℝ) : ℂ) • (1 : A)
  /-- Spin-$1/2$ anticommutation relation $\{S_0^\alpha, S_0^\beta\} = 0$ for $\alpha \ne \beta$. -/
  S0_anticomm {a b : SpinAxis} (hab : a ≠ b) : S0 a * S0 b + S0 b * S0 a = 0

namespace CentralSpinSystem

variable {L : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] (sys : CentralSpinSystem L A)

/-- Unified indexing of all $L + 1$ spin operators $S_j^\alpha$ for $j \in \mathrm{Fin}(L + 1)$,
mapping $0$ to the central spin $S_0^\alpha$ and $j + 1$ to the bath spin $S_j^\alpha$. -/
def spinAt (j : Fin (L + 1)) (a : SpinAxis) : A :=
  Fin.cases (sys.S0 a) (fun k => sys.S k a) j

theorem spinAt_def (j : Fin (L + 1)) (a : SpinAxis) :
    sys.spinAt j a = Fin.cases (sys.S0 a) (fun k => sys.S k a) j := by rfl

@[simp]
theorem spinAt_zero (a : SpinAxis) : sys.spinAt 0 a = sys.S0 a := by rfl

@[simp]
theorem spinAt_succ (j : Fin L) (a : SpinAxis) : sys.spinAt j.succ a = sys.S j a := by rfl

/-- Predicate stating that all $L$ bath particles are spin-$1/2$ (Section 4, Eq. (8)):
for every bath site $j$ and spin axes $\alpha, \beta$, $(S_j^\alpha)^2 = \frac{1}{4} I$ and
$S_j^\alpha S_j^\beta + S_j^\beta S_j^\alpha = 0$ for $\alpha \ne \beta$. -/
structure IsSpinHalfBath : Prop where
  /-- Each bath spin component squares to $\frac{1}{4} I$. -/
  S_sq (j : Fin L) (a : SpinAxis) : sys.S j a * sys.S j a = ((1 / 4 : ℝ) : ℂ) • (1 : A)
  /-- Distinct components of the same bath spin anticommute. -/
  S_anticomm (j : Fin L) {a b : SpinAxis} (hab : a ≠ b) :
    sys.S j a * sys.S j b + sys.S j b * sys.S j a = 0

end CentralSpinSystem

/-! ## Section 2: Hamiltonian, Model Parameters, and Supercharges -/

/-- Coupling parameters $\{B^x, B^y, B^z, X_j, Y_j\}$ for the $XY$ central spin Hamiltonian
(Eq. (2)). -/
structure CouplingParams (L : ℕ) where
  /-- Magnetic field component $B^x$ on the central spin. -/
  Bx : ℝ
  /-- Magnetic field component $B^y$ on the central spin. -/
  By : ℝ
  /-- Magnetic field component $B^z$ on the central spin. -/
  Bz : ℝ
  /-- $X$-interaction coupling $X_j$ between the central spin and bath spin $j$. -/
  X : Fin L → ℝ
  /-- $Y$-interaction coupling $Y_j$ between the central spin and bath spin $j$. -/
  Y : Fin L → ℝ

/-- The central spin Hamiltonian $H$ with $XY$ interactions (Eq. (2)):
$$H = B^x S_0^x + B^y S_0^y + B^z S_0^z + \sum_{j=1}^L (X_j S_0^x S_j^x + Y_j S_0^y S_j^y).$$ -/
def hamiltonian {L : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (sys : CentralSpinSystem L A) (c : CouplingParams L) : A :=
  (c.Bx : ℂ) • sys.S0 .x + (c.By : ℂ) • sys.S0 .y + (c.Bz : ℂ) • sys.S0 .z +
    ∑ j : Fin L, ((c.X j : ℂ) • (sys.S0 .x * sys.S j .x) +
      (c.Y j : ℂ) • (sys.S0 .y * sys.S j .y))

theorem hamiltonian_def {L : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (sys : CentralSpinSystem L A) (c : CouplingParams L) :
    hamiltonian sys c =
      (c.Bx : ℂ) • sys.S0 .x + (c.By : ℂ) • sys.S0 .y + (c.Bz : ℂ) • sys.S0 .z +
        ∑ j : Fin L, ((c.X j : ℂ) • (sys.S0 .x * sys.S j .x) +
          (c.Y j : ℂ) • (sys.S0 .y * sys.S j .y)) := by rfl

/-- Parameters $(\gamma, \lambda, \mu, \beta, \epsilon_1, \dots, \epsilon_L)$ parameterizing the
supersymmetric and integrable $XY$ central spin model (Section 2). -/
structure ModelParams (L : ℕ) where
  /-- Parameter $\gamma = B^x / 2$. -/
  γ : ℝ
  /-- Parameter $\lambda = B^y / 2$. -/
  «λ» : ℝ
  /-- Parameter $\mu = B^z / 2$. -/
  μ : ℝ
  /-- Anisotropy parameter $\beta$. -/
  β : ℝ
  /-- Site parameters $\epsilon_j$ for $j \in \{1, \dots, L\}$. -/
  ε : Fin L → ℝ

namespace ModelParams

variable {L : ℕ} (p : ModelParams L)

/-- The parameter $f_j^+ = \sqrt{\epsilon_j + \beta}$ (Section 2). -/
noncomputable def fPlus (j : Fin L) : ℝ :=
  Real.sqrt (p.ε j + p.β)

/-- The parameter $f_j^- = \sqrt{\epsilon_j - \beta}$ (Section 2). -/
noncomputable def fMinus (j : Fin L) : ℝ :=
  Real.sqrt (p.ε j - p.β)

theorem fPlus_def (j : Fin L) : p.fPlus j = Real.sqrt (p.ε j + p.β) := by rfl

theorem fMinus_def (j : Fin L) : p.fMinus j = Real.sqrt (p.ε j - p.β) := by rfl

/-- Standing positivity and distinctness conditions on $\{\beta\} \cup \{\epsilon_j\}$:
$\epsilon_j - \beta > 0$, $\epsilon_j + \beta > 0$, and the $\{\epsilon_j\}$ are pairwise
distinct. -/
structure WellFormed : Prop where
  /-- Positivity $\epsilon_j - \beta > 0$ for all $j$. -/
  sub_pos (j : Fin L) : 0 < p.ε j - p.β
  /-- Positivity $\epsilon_j + \beta > 0$ for all $j$. -/
  add_pos (j : Fin L) : 0 < p.ε j + p.β
  /-- Distinctness of the parameters $\epsilon_j$. -/
  ε_injective : Function.Injective p.ε

@[simp]
theorem fPlus_sq {hp : p.WellFormed} (j : Fin L) :
    p.fPlus j ^ 2 = p.ε j + p.β :=
  Real.sq_sqrt (le_of_lt (hp.add_pos j))

@[simp]
theorem fMinus_sq {hp : p.WellFormed} (j : Fin L) :
    p.fMinus j ^ 2 = p.ε j - p.β :=
  Real.sq_sqrt (le_of_lt (hp.sub_pos j))

theorem fPlus_mul_self {hp : p.WellFormed} (j : Fin L) :
    p.fPlus j * p.fPlus j = p.ε j + p.β :=
  Real.mul_self_sqrt (le_of_lt (hp.add_pos j))

theorem fMinus_mul_self {hp : p.WellFormed} (j : Fin L) :
    p.fMinus j * p.fMinus j = p.ε j - p.β :=
  Real.mul_self_sqrt (le_of_lt (hp.sub_pos j))

theorem fPlus_pos {hp : p.WellFormed} (j : Fin L) : 0 < p.fPlus j :=
  Real.sqrt_pos.mpr (hp.add_pos j)

theorem fMinus_pos {hp : p.WellFormed} (j : Fin L) : 0 < p.fMinus j :=
  Real.sqrt_pos.mpr (hp.sub_pos j)

theorem fPlus_ne_zero {hp : p.WellFormed} (j : Fin L) : p.fPlus j ≠ 0 :=
  ne_of_gt (p.fPlus_pos (hp := hp) j)

theorem fMinus_ne_zero {hp : p.WellFormed} (j : Fin L) : p.fMinus j ≠ 0 :=
  ne_of_gt (p.fMinus_pos (hp := hp) j)

theorem fPlus_mul_fMinus_sq {hp : p.WellFormed} (j : Fin L) :
    (p.fPlus j * p.fMinus j) ^ 2 = p.ε j ^ 2 - p.β ^ 2 := by
  rw [mul_pow, p.fPlus_sq (hp := hp), p.fMinus_sq (hp := hp)]
  ring

/-- The coupling parameters $B^x = 2\gamma$, $B^y = 2\lambda$, $B^z = 2\mu$, $X_j = 2 f_j^-$,
$Y_j = 2 f_j^+$ matching the supercharge identity $\mathcal{A}^+ + \mathcal{A}^- = H - 2\mu S_0^z$
in Section 2. -/
noncomputable def toCouplingParams : CouplingParams L where
  Bx := 2 * p.γ
  By := 2 * p.«λ»
  Bz := 2 * p.μ
  X j := 2 * p.fMinus j
  Y j := 2 * p.fPlus j

@[simp] theorem toCouplingParams_Bx : p.toCouplingParams.Bx = 2 * p.γ := by rfl
@[simp] theorem toCouplingParams_By : p.toCouplingParams.By = 2 * p.«λ» := by rfl
@[simp] theorem toCouplingParams_Bz : p.toCouplingParams.Bz = 2 * p.μ := by rfl
@[simp] theorem toCouplingParams_X (j : Fin L) : p.toCouplingParams.X j = 2 * p.fMinus j := by rfl
@[simp] theorem toCouplingParams_Y (j : Fin L) : p.toCouplingParams.Y j = 2 * p.fPlus j := by rfl

end ModelParams

/-- The central spin raising operator $S_0^+ = S_0^x + i S_0^y$ (Section 2). -/
def centralPlus {L : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (sys : CentralSpinSystem L A) : A :=
  sys.S0 .x + Complex.I • sys.S0 .y

/-- The central spin lowering operator $S_0^- = S_0^x - i S_0^y$ (Section 2). -/
def centralMinus {L : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (sys : CentralSpinSystem L A) : A :=
  sys.S0 .x - Complex.I • sys.S0 .y

theorem centralPlus_def {L : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (sys : CentralSpinSystem L A) :
    centralPlus sys = sys.S0 .x + Complex.I • sys.S0 .y := by rfl

theorem centralMinus_def {L : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (sys : CentralSpinSystem L A) :
    centralMinus sys = sys.S0 .x - Complex.I • sys.S0 .y := by rfl

/-- The bath factor $B_+ = (\gamma + i\lambda) I + \sum_{j=1}^L (f_j^- S_j^x + i f_j^+ S_j^y)$ of
the supercharge $\mathcal{A}^+ = S_0^- B_+$ (Eq. (3)). -/
noncomputable def bathFactorPlus {L : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (sys : CentralSpinSystem L A) (p : ModelParams L) : A :=
  ((p.γ : ℂ) + Complex.I * (p.«λ» : ℂ)) • (1 : A) +
    ∑ j : Fin L, ((p.fMinus j : ℂ) • sys.S j .x + (Complex.I * (p.fPlus j : ℂ)) • sys.S j .y)

theorem bathFactorPlus_def {L : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (sys : CentralSpinSystem L A) (p : ModelParams L) :
    bathFactorPlus sys p =
      ((p.γ : ℂ) + Complex.I * (p.«λ» : ℂ)) • (1 : A) +
        ∑ j : Fin L,
          ((p.fMinus j : ℂ) • sys.S j .x + (Complex.I * (p.fPlus j : ℂ)) • sys.S j .y) := by rfl

/-- The bath factor $B_- = (\gamma - i\lambda) I + \sum_{j=1}^L (f_j^- S_j^x - i f_j^+ S_j^y)$ of
the supercharge $\mathcal{A}^- = S_0^+ B_-$ (Eq. (3)). -/
noncomputable def bathFactorMinus {L : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (sys : CentralSpinSystem L A) (p : ModelParams L) : A :=
  ((p.γ : ℂ) - Complex.I * (p.«λ» : ℂ)) • (1 : A) +
    ∑ j : Fin L, ((p.fMinus j : ℂ) • sys.S j .x - (Complex.I * (p.fPlus j : ℂ)) • sys.S j .y)

theorem bathFactorMinus_def {L : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (sys : CentralSpinSystem L A) (p : ModelParams L) :
    bathFactorMinus sys p =
      ((p.γ : ℂ) - Complex.I * (p.«λ» : ℂ)) • (1 : A) +
        ∑ j : Fin L,
          ((p.fMinus j : ℂ) • sys.S j .x - (Complex.I * (p.fPlus j : ℂ)) • sys.S j .y) := by rfl

/-- The supercharge $\mathcal{A}^+$ (Eq. (3)):
$$\mathcal{A}^+ = S_0^-\left((\gamma + i\lambda) I + \sum_j (f_j^- S_j^x + i f_j^+ S_j^y)\right).$$
-/
noncomputable def superchargePlus {L : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (sys : CentralSpinSystem L A) (p : ModelParams L) : A :=
  centralMinus sys * bathFactorPlus sys p

/-- The conjugate supercharge $\mathcal{A}^-$ (Eq. (3)):
$$\mathcal{A}^- = S_0^+\left((\gamma - i\lambda) I + \sum_j (f_j^- S_j^x - i f_j^+ S_j^y)\right).$$
-/
noncomputable def superchargeMinus {L : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (sys : CentralSpinSystem L A) (p : ModelParams L) : A :=
  centralPlus sys * bathFactorMinus sys p

theorem superchargePlus_def {L : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (sys : CentralSpinSystem L A) (p : ModelParams L) :
    superchargePlus sys p = centralMinus sys * bathFactorPlus sys p := by rfl

theorem superchargeMinus_def {L : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (sys : CentralSpinSystem L A) (p : ModelParams L) :
    superchargeMinus sys p = centralPlus sys * bathFactorMinus sys p := by rfl

/-- The supersymmetric operator $Q$ appearing in $H^2 = (\gamma^2 + \lambda^2 + \mu^2) I + Q$
(Section 2, Eq. (4)):
$$Q = -2 S_0^z \sum_{j=1}^L f_j^+ f_j^- S_j^z
+ 2 \sum_{j=1}^L (\gamma f_j^- S_j^x + \lambda f_j^+ S_j^y)
+ \sum_{j,k=1}^L (f_j^- f_k^- S_j^x S_k^x + f_j^+ f_k^+ S_j^y S_k^y).$$ -/
noncomputable def operatorQ {L : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (sys : CentralSpinSystem L A) (p : ModelParams L) : A :=
  -((2 : ℂ) • (sys.S0 .z * ∑ j : Fin L, ((p.fPlus j * p.fMinus j : ℝ) : ℂ) • sys.S j .z)) +
    (2 : ℂ) • ∑ j : Fin L, (((p.γ * p.fMinus j : ℝ) : ℂ) • sys.S j .x +
      ((p.«λ» * p.fPlus j : ℝ) : ℂ) • sys.S j .y) +
    ∑ j : Fin L, ∑ k : Fin L,
      (((p.fMinus j * p.fMinus k : ℝ) : ℂ) • (sys.S j .x * sys.S k .x) +
        ((p.fPlus j * p.fPlus k : ℝ) : ℂ) • (sys.S j .y * sys.S k .y))

theorem operatorQ_def {L : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (sys : CentralSpinSystem L A) (p : ModelParams L) :
    operatorQ sys p =
      -((2 : ℂ) • (sys.S0 .z * ∑ j : Fin L, ((p.fPlus j * p.fMinus j : ℝ) : ℂ) • sys.S j .z)) +
        (2 : ℂ) • ∑ j : Fin L, (((p.γ * p.fMinus j : ℝ) : ℂ) • sys.S j .x +
          ((p.«λ» * p.fPlus j : ℝ) : ℂ) • sys.S j .y) +
        ∑ j : Fin L, ∑ k : Fin L,
          (((p.fMinus j * p.fMinus k : ℝ) : ℂ) • (sys.S j .x * sys.S k .x) +
            ((p.fPlus j * p.fPlus k : ℝ) : ℂ) • (sys.S j .y * sys.S k .y)) := by rfl

/-! ## Section 3: Generalized Gaudin and Conserved Operators -/

/-- The bath part of the generalized Gaudin operator $Q_j^\pm$ excluding $\pm S_j^z$ (Section 3,
Eq. (5)). -/
noncomputable def gaudinBathCore {L : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (sys : CentralSpinSystem L A) (p : ModelParams L) (j : Fin L) : A :=
  ((2 * p.γ / p.fPlus j : ℝ) : ℂ) • sys.S j .x +
    ((2 * p.«λ» / p.fMinus j : ℝ) : ℂ) • sys.S j .y +
    ((p.fMinus j / p.fPlus j : ℝ) : ℂ) • (sys.S j .x * sys.S j .x) +
    ((p.fPlus j / p.fMinus j : ℝ) : ℂ) • (sys.S j .y * sys.S j .y) +
    (2 : ℂ) • ∑ k ∈ univ.erase j,
      ((1 / (p.ε j - p.ε k) : ℝ) : ℂ) •
        (((p.fPlus j * p.fMinus k : ℝ) : ℂ) • (sys.S j .x * sys.S k .x) +
          ((p.fMinus j * p.fPlus k : ℝ) : ℂ) • (sys.S j .y * sys.S k .y)) +
    (2 : ℂ) • ∑ k ∈ univ.erase j,
      ((p.fPlus k * p.fMinus k / (p.ε j - p.ε k) : ℝ) : ℂ) •
        (sys.S j .z * sys.S k .z - ((1 / 4 : ℝ) : ℂ) • (1 : A))

theorem gaudinBathCore_def {L : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (sys : CentralSpinSystem L A) (p : ModelParams L) (j : Fin L) :
    gaudinBathCore sys p j =
      ((2 * p.γ / p.fPlus j : ℝ) : ℂ) • sys.S j .x +
        ((2 * p.«λ» / p.fMinus j : ℝ) : ℂ) • sys.S j .y +
        ((p.fMinus j / p.fPlus j : ℝ) : ℂ) • (sys.S j .x * sys.S j .x) +
        ((p.fPlus j / p.fMinus j : ℝ) : ℂ) • (sys.S j .y * sys.S j .y) +
        (2 : ℂ) • ∑ k ∈ univ.erase j,
          ((1 / (p.ε j - p.ε k) : ℝ) : ℂ) •
            (((p.fPlus j * p.fMinus k : ℝ) : ℂ) • (sys.S j .x * sys.S k .x) +
              ((p.fMinus j * p.fPlus k : ℝ) : ℂ) • (sys.S j .y * sys.S k .y)) +
        (2 : ℂ) • ∑ k ∈ univ.erase j,
          ((p.fPlus k * p.fMinus k / (p.ε j - p.ε k) : ℝ) : ℂ) •
            (sys.S j .z * sys.S k .z - ((1 / 4 : ℝ) : ℂ) • (1 : A)) := by rfl

/-- The generalized Gaudin operator $Q_j^+$ (Section 3, Eq. (5)):
$$Q_j^+ = S_j^z + \frac{2\gamma}{f_j^+} S_j^x + \frac{2\lambda}{f_j^-} S_j^y
+ \frac{f_j^-}{f_j^+}(S_j^x)^2 + \frac{f_j^+}{f_j^-}(S_j^y)^2
+ 2\sum_{k\ne j} \frac{f_j^+ f_k^- S_j^x S_k^x + f_j^- f_k^+ S_j^y S_k^y}{\epsilon_j - \epsilon_k}
+ 2\sum_{k\ne j} \frac{f_k^+ f_k^-}{\epsilon_j - \epsilon_k}
  \left(S_j^z S_k^z - \frac{1}{4}I\right).$$ -/
noncomputable def gaudinPlus {L : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (sys : CentralSpinSystem L A) (p : ModelParams L) (j : Fin L) : A :=
  sys.S j .z + gaudinBathCore sys p j

/-- The generalized Gaudin operator $Q_j^-$ (Section 3, Eq. (5)). -/
noncomputable def gaudinMinus {L : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (sys : CentralSpinSystem L A) (p : ModelParams L) (j : Fin L) : A :=
  -sys.S j .z + gaudinBathCore sys p j

theorem gaudinPlus_def {L : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (sys : CentralSpinSystem L A) (p : ModelParams L) (j : Fin L) :
    gaudinPlus sys p j = sys.S j .z + gaudinBathCore sys p j := by rfl

theorem gaudinMinus_def {L : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (sys : CentralSpinSystem L A) (p : ModelParams L) (j : Fin L) :
    gaudinMinus sys p j = -sys.S j .z + gaudinBathCore sys p j := by rfl

/-- The conserved operator $Q_j$ defined via central-spin chiral projections (Section 3, Eq. (6)):
$$Q_j = \frac{1}{2}(I - 2 S_0^z) Q_j^+ + \frac{1}{2}(I + 2 S_0^z) Q_j^-.$$ -/
noncomputable def conservedQ {L : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (sys : CentralSpinSystem L A) (p : ModelParams L) (j : Fin L) : A :=
  ((1 / 2 : ℝ) : ℂ) • ((1 : A) - (2 : ℂ) • sys.S0 .z) * gaudinPlus sys p j +
    ((1 / 2 : ℝ) : ℂ) • ((1 : A) + (2 : ℂ) • sys.S0 .z) * gaudinMinus sys p j

/-- The explicit expanded form of the conserved operator $Q_j$ (Section 3, Eq. (7)). -/
noncomputable def conservedQExplicit {L : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (sys : CentralSpinSystem L A) (p : ModelParams L) (j : Fin L) : A :=
  -((2 : ℂ) • (sys.S0 .z * sys.S j .z)) + gaudinBathCore sys p j

theorem conservedQ_def {L : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (sys : CentralSpinSystem L A) (p : ModelParams L) (j : Fin L) :
    conservedQ sys p j =
      ((1 / 2 : ℝ) : ℂ) • ((1 : A) - (2 : ℂ) • sys.S0 .z) * gaudinPlus sys p j +
        ((1 / 2 : ℝ) : ℂ) • ((1 : A) + (2 : ℂ) • sys.S0 .z) * gaudinMinus sys p j := by rfl

theorem conservedQExplicit_def {L : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (sys : CentralSpinSystem L A) (p : ModelParams L) (j : Fin L) :
    conservedQExplicit sys p j =
      -((2 : ℂ) • (sys.S0 .z * sys.S j .z)) + gaudinBathCore sys p j := by rfl

/-- The modified conserved operator $\tilde{Q}_j$ for a spin-$1/2$ bath (Section 4, Eq. (8)):
$$\tilde{Q}_j = Q_j - \frac{1}{4}\left(\frac{f_j^-}{f_j^+} + \frac{f_j^+}{f_j^-}\right) I.$$ -/
noncomputable def modifiedConservedQ {L : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (sys : CentralSpinSystem L A) (p : ModelParams L) (j : Fin L) : A :=
  conservedQ sys p j -
    (((1 / 4 : ℝ) * (p.fMinus j / p.fPlus j + p.fPlus j / p.fMinus j) : ℝ) : ℂ) • (1 : A)

theorem modifiedConservedQ_def {L : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (sys : CentralSpinSystem L A) (p : ModelParams L) (j : Fin L) :
    modifiedConservedQ sys p j =
      conservedQ sys p j -
        (((1 / 4 : ℝ) * (p.fMinus j / p.fPlus j + p.fPlus j / p.fMinus j) : ℝ) : ℂ) • (1 : A) := by
  rfl

/-! ## Section 4: Bethe Ansatz Definitions -/

/-- The right-hand side of the quadratic relation for the eigenvalues $\{\tilde{q}_j\} \subset
\mathbb{C}$ of the modified conserved operators $\tilde{Q}_j$ (Section 4, Eq. (9)):
$$\frac{1}{4} + \frac{\gamma^2}{(f_j^+)^2} + \frac{\lambda^2}{(f_j^-)^2}
- \sum_{k\ne j} f_k^+ f_k^- \frac{\tilde{q}_j - \tilde{q}_k}{\epsilon_j - \epsilon_k}
+ \frac{1}{4} \sum_{k\ne j}
  \left(\frac{f_j^+ f_k^- - f_j^- f_k^+}{\epsilon_j - \epsilon_k}\right)^2.$$ -/
noncomputable def quadraticRelationRHS {L : ℕ} (p : ModelParams L)
    (q : Fin L → ℂ) (j : Fin L) : ℂ :=
  (1 / 4 : ℂ) + (p.γ : ℂ) ^ 2 / (p.fPlus j : ℂ) ^ 2 + (p.«λ» : ℂ) ^ 2 / (p.fMinus j : ℂ) ^ 2 -
    ∑ k ∈ univ.erase j,
      (p.fPlus k : ℂ) * (p.fMinus k : ℂ) * ((q j - q k) / ((p.ε j : ℂ) - (p.ε k : ℂ))) +
    (1 / 4 : ℂ) * ∑ k ∈ univ.erase j,
      (((p.fPlus j : ℂ) * (p.fMinus k : ℂ) - (p.fMinus j : ℂ) * (p.fPlus k : ℂ)) /
        ((p.ε j : ℂ) - (p.ε k : ℂ))) ^ 2

theorem quadraticRelationRHS_def {L : ℕ} (p : ModelParams L)
    (q : Fin L → ℂ) (j : Fin L) :
    quadraticRelationRHS p q j =
      (1 / 4 : ℂ) + (p.γ : ℂ) ^ 2 / (p.fPlus j : ℂ) ^ 2 +
          (p.«λ» : ℂ) ^ 2 / (p.fMinus j : ℂ) ^ 2 -
        ∑ k ∈ univ.erase j,
          (p.fPlus k : ℂ) * (p.fMinus k : ℂ) * ((q j - q k) / ((p.ε j : ℂ) - (p.ε k : ℂ))) +
        (1 / 4 : ℂ) * ∑ k ∈ univ.erase j,
          (((p.fPlus j : ℂ) * (p.fMinus k : ℂ) - (p.fMinus j : ℂ) * (p.fPlus k : ℂ)) /
            ((p.ε j : ℂ) - (p.ε k : ℂ))) ^ 2 := by rfl

/-- The system of quadratic eigenvalue relations $\tilde{q}_j^2 = \mathrm{RHS}_j$ in $\mathbb{C}$
(Section 4, Eq. (9)). -/
def QuadraticEigenvalueRelation {L : ℕ} (p : ModelParams L) (q : Fin L → ℂ) : Prop :=
  ∀ j : Fin L, q j ^ 2 = quadraticRelationRHS p q j

theorem quadraticEigenvalueRelation_def {L : ℕ} (p : ModelParams L) (q : Fin L → ℂ) :
    QuadraticEigenvalueRelation p q = (∀ j : Fin L, q j ^ 2 = quadraticRelationRHS p q j) := by rfl

@[simp]
theorem quadraticEigenvalueRelation_iff {L : ℕ} (p : ModelParams L) (q : Fin L → ℂ) :
    QuadraticEigenvalueRelation p q ↔ ∀ j : Fin L, q j ^ 2 = quadraticRelationRHS p q j := Iff.rfl

/-- The bright-state parameter $\alpha_+ = \frac{1}{2}(L + 1 + 1) = \frac{L + 2}{2}$
(Section 4). -/
noncomputable def alphaPlus (L : ℕ) : ℝ :=
  ((L : ℝ) + 1 + 1) / 2

/-- The dark-state parameter $\alpha_- = \frac{1}{2}(L + 1 - 1) = \frac{L}{2}$ (Section 4). -/
noncomputable def alphaMinus (L : ℕ) : ℝ :=
  ((L : ℝ) + 1 - 1) / 2

theorem alphaPlus_def (L : ℕ) : alphaPlus L = ((L : ℝ) + 1 + 1) / 2 := by rfl

theorem alphaMinus_def (L : ℕ) : alphaMinus L = ((L : ℝ) + 1 - 1) / 2 := by rfl

/-- Choice of $\alpha_\pm = \frac{1}{2}(L + 1 \pm 1)$ indexed by a Boolean sign (`true` for
$\alpha_+$, `false` for $\alpha_-$). -/
noncomputable def alphaParam (L : ℕ) (plus : Bool) : ℝ :=
  if plus then alphaPlus L else alphaMinus L

theorem alphaParam_def (L : ℕ) (plus : Bool) :
    alphaParam L plus = if plus then alphaPlus L else alphaMinus L := by rfl

@[simp] theorem alphaParam_true (L : ℕ) : alphaParam L true = alphaPlus L := by rfl
@[simp] theorem alphaParam_false (L : ℕ) : alphaParam L false = alphaMinus L := by rfl

/-- The Bethe root parametrization of the eigenvalues $\tilde{q}_j$ in terms of complex roots
$\{v_m\} \subset \mathbb{C}$ (Section 4, Eq. (10)):
$$\tilde{q}_j = \frac{\alpha_\pm \epsilon_j}{f_j^+ f_j^-}
- \sum_{m=1}^L \frac{f_j^+ f_j^-}{\epsilon_j - v_m}
+ \frac{1}{2} \sum_{k\ne j} \frac{f_j^+ f_j^- - f_k^+ f_k^-}{\epsilon_j - \epsilon_k}.$$ -/
noncomputable def paramEigenvalue {L : ℕ} (p : ModelParams L) (α : ℂ)
    (v : Fin L → ℂ) (j : Fin L) : ℂ :=
  α * (p.ε j : ℂ) / ((p.fPlus j : ℂ) * (p.fMinus j : ℂ)) -
    ∑ m : Fin L, (p.fPlus j : ℂ) * (p.fMinus j : ℂ) / ((p.ε j : ℂ) - v m) +
    (1 / 2 : ℂ) * ∑ k ∈ univ.erase j,
      ((p.fPlus j : ℂ) * (p.fMinus j : ℂ) - (p.fPlus k : ℂ) * (p.fMinus k : ℂ)) /
        ((p.ε j : ℂ) - (p.ε k : ℂ))

theorem paramEigenvalue_def {L : ℕ} (p : ModelParams L) (α : ℂ)
    (v : Fin L → ℂ) (j : Fin L) :
    paramEigenvalue p α v j =
      α * (p.ε j : ℂ) / ((p.fPlus j : ℂ) * (p.fMinus j : ℂ)) -
        ∑ m : Fin L, (p.fPlus j : ℂ) * (p.fMinus j : ℂ) / ((p.ε j : ℂ) - v m) +
        (1 / 2 : ℂ) * ∑ k ∈ univ.erase j,
          ((p.fPlus j : ℂ) * (p.fMinus j : ℂ) - (p.fPlus k : ℂ) * (p.fMinus k : ℂ)) /
            ((p.ε j : ℂ) - (p.ε k : ℂ)) := by rfl

/-- The Bethe root polynomial $Q(u) = \prod_{j=1}^L (u - v_j) \in \mathbb{C}[X]$ (Section 4). -/
noncomputable def bethePolyQ {L : ℕ} (v : Fin L → ℂ) : ℂ[X] :=
  ∏ j : Fin L, (X - C (v j))

/-- The site parameter polynomial $P(u) = \prod_{j=1}^L (u - \epsilon_j) \in \mathbb{C}[X]$
(Section 4). -/
noncomputable def bethePolyP {L : ℕ} (ε : Fin L → ℝ) : ℂ[X] :=
  ∏ j : Fin L, (X - C (ε j : ℂ))

theorem bethePolyQ_def {L : ℕ} (v : Fin L → ℂ) :
    bethePolyQ v = ∏ j : Fin L, (X - C (v j)) := by rfl

theorem bethePolyP_def {L : ℕ} (ε : Fin L → ℝ) :
    bethePolyP ε = ∏ j : Fin L, (X - C (ε j : ℂ)) := by rfl

@[simp]
theorem eval_bethePolyQ {L : ℕ} (v : Fin L → ℂ) (u : ℂ) :
    (bethePolyQ v).eval u = ∏ j : Fin L, (u - v j) := by
  simp [bethePolyQ, eval_prod]

@[simp]
theorem eval_bethePolyP {L : ℕ} (ε : Fin L → ℝ) (u : ℂ) :
    (bethePolyP ε).eval u = ∏ j : Fin L, (u - (ε j : ℂ)) := by
  simp [bethePolyP, eval_prod]

/-- The rational function $S(u)$ on $\mathbb{C}$ obtained by inserting the parametrization (10)
into the quadratic relations (9) (Section 4):
$$S(u) = \alpha_\pm^2 \beta^2 - \gamma^2(u - \beta) - \lambda^2(u + \beta)
+ (u^2 - \beta^2)\left((2L - 2\alpha_\pm)\sum_{m=1}^L \frac{v_m}{u - v_m}
+ \sum_{j,m=1}^L \frac{v_m^2 - \beta^2}{(u - v_m)(\epsilon_j - v_m)}\right)
+ 2(u^2 - \beta^2)\sum_{m=1}^L \sum_{n\ne m} \frac{v_m v_n - \beta^2}{(u - v_m)(v_m - v_n)}.$$ -/
noncomputable def betheRatS {L : ℕ} (p : ModelParams L) (α : ℂ)
    (v : Fin L → ℂ) (u : ℂ) : ℂ :=
  α ^ 2 * (p.β : ℂ) ^ 2 - (p.γ : ℂ) ^ 2 * (u - (p.β : ℂ)) -
      (p.«λ» : ℂ) ^ 2 * (u + (p.β : ℂ)) +
    (u ^ 2 - (p.β : ℂ) ^ 2) *
      ((2 * (L : ℂ) - 2 * α) * ∑ m : Fin L, v m / (u - v m) +
        ∑ j : Fin L, ∑ m : Fin L,
          (v m ^ 2 - (p.β : ℂ) ^ 2) / ((u - v m) * ((p.ε j : ℂ) - v m))) +
    2 * (u ^ 2 - (p.β : ℂ) ^ 2) *
      ∑ m : Fin L, ∑ n ∈ univ.erase m,
        (v m * v n - (p.β : ℂ) ^ 2) / ((u - v m) * (v m - v n))

theorem betheRatS_def {L : ℕ} (p : ModelParams L) (α : ℂ)
    (v : Fin L → ℂ) (u : ℂ) :
    betheRatS p α v u =
      α ^ 2 * (p.β : ℂ) ^ 2 - (p.γ : ℂ) ^ 2 * (u - (p.β : ℂ)) -
          (p.«λ» : ℂ) ^ 2 * (u + (p.β : ℂ)) +
        (u ^ 2 - (p.β : ℂ) ^ 2) *
          ((2 * (L : ℂ) - 2 * α) * ∑ m : Fin L, v m / (u - v m) +
            ∑ j : Fin L, ∑ m : Fin L,
              (v m ^ 2 - (p.β : ℂ) ^ 2) / ((u - v m) * ((p.ε j : ℂ) - v m))) +
        2 * (u ^ 2 - (p.β : ℂ) ^ 2) *
          ∑ m : Fin L, ∑ n ∈ univ.erase m,
            (v m * v n - (p.β : ℂ) ^ 2) / ((u - v m) * (v m - v n)) := by rfl

/-- The residue coefficient $c_m$ of $\frac{u^2 - \beta^2}{u - v_m}$ in $S(u)$ (Section 4):
$$c_m = (2L - 2\alpha_\pm) v_m + \sum_{j=1}^L \frac{v_m^2 - \beta^2}{\epsilon_j - v_m}
+ 2 \sum_{n\ne m} \frac{v_m v_n - \beta^2}{v_m - v_n}.$$ -/
noncomputable def betheResidueCoeff {L : ℕ} (p : ModelParams L) (α : ℂ)
    (v : Fin L → ℂ) (m : Fin L) : ℂ :=
  (2 * (L : ℂ) - 2 * α) * v m +
    ∑ j : Fin L, (v m ^ 2 - (p.β : ℂ) ^ 2) / ((p.ε j : ℂ) - v m) +
    2 * ∑ n ∈ univ.erase m, (v m * v n - (p.β : ℂ) ^ 2) / (v m - v n)

theorem betheResidueCoeff_def {L : ℕ} (p : ModelParams L) (α : ℂ)
    (v : Fin L → ℂ) (m : Fin L) :
    betheResidueCoeff p α v m =
      (2 * (L : ℂ) - 2 * α) * v m +
        ∑ j : Fin L, (v m ^ 2 - (p.β : ℂ) ^ 2) / ((p.ε j : ℂ) - v m) +
        2 * ∑ n ∈ univ.erase m, (v m * v n - (p.β : ℂ) ^ 2) / (v m - v n) := by rfl

/-- The polynomial $Q(u)S(u) \in \mathbb{C}[X]$ of degree at most $L + 1$ obtained by clearing the
denominators $u - v_m$ in $S(u)$ against $Q(u) = \prod_{k=1}^L (u - v_k)$ (Section 4). -/
noncomputable def bethePolyQS {L : ℕ} (p : ModelParams L) (α : ℂ)
    (v : Fin L → ℂ) : ℂ[X] :=
  (C (α ^ 2 * (p.β : ℂ) ^ 2) - C ((p.γ : ℂ) ^ 2) * (X - C (p.β : ℂ)) -
      C ((p.«λ» : ℂ) ^ 2) * (X + C (p.β : ℂ))) * bethePolyQ v +
    (X ^ 2 - C ((p.β : ℂ) ^ 2)) *
      ∑ m : Fin L, C (betheResidueCoeff p α v m) * ∏ k ∈ univ.erase m, (X - C (v k))

theorem bethePolyQS_def {L : ℕ} (p : ModelParams L) (α : ℂ)
    (v : Fin L → ℂ) :
    bethePolyQS p α v =
      (C (α ^ 2 * (p.β : ℂ) ^ 2) - C ((p.γ : ℂ) ^ 2) * (X - C (p.β : ℂ)) -
          C ((p.«λ» : ℂ) ^ 2) * (X + C (p.β : ℂ))) * bethePolyQ v +
        (X ^ 2 - C ((p.β : ℂ) ^ 2)) *
          ∑ m : Fin L, C (betheResidueCoeff p α v m) * ∏ k ∈ univ.erase m, (X - C (v k)) := by rfl

/-- The linear polynomial $f(u) \in \mathbb{C}[X]$ appearing in $S(u) = f(u)\frac{P(u)}{Q(u)}$
(Section 4):
$$f(u) = \frac{1}{2}\left((\alpha_\pm^2 \beta - 2\lambda^2)\frac{Q(\beta)}{P(\beta)}(u + \beta)
- (\alpha_\pm^2 \beta + 2\gamma^2)\frac{Q(-\beta)}{P(-\beta)}(u - \beta)\right).$$ -/
noncomputable def betheLinearF {L : ℕ} (p : ModelParams L) (α : ℂ)
    (v : Fin L → ℂ) : ℂ[X] :=
  C (1 / 2 : ℂ) *
    (C ((α ^ 2 * (p.β : ℂ) - 2 * (p.«λ» : ℂ) ^ 2) *
        ((bethePolyQ v).eval (p.β : ℂ) / (bethePolyP p.ε).eval (p.β : ℂ))) *
        (X + C (p.β : ℂ)) -
      C ((α ^ 2 * (p.β : ℂ) + 2 * (p.γ : ℂ) ^ 2) *
          ((bethePolyQ v).eval (-(p.β : ℂ)) / (bethePolyP p.ε).eval (-(p.β : ℂ)))) *
        (X - C (p.β : ℂ)))

theorem betheLinearF_def {L : ℕ} (p : ModelParams L) (α : ℂ)
    (v : Fin L → ℂ) :
    betheLinearF p α v =
      C (1 / 2 : ℂ) *
        (C ((α ^ 2 * (p.β : ℂ) - 2 * (p.«λ» : ℂ) ^ 2) *
            ((bethePolyQ v).eval (p.β : ℂ) / (bethePolyP p.ε).eval (p.β : ℂ))) *
            (X + C (p.β : ℂ)) -
          C ((α ^ 2 * (p.β : ℂ) + 2 * (p.γ : ℂ) ^ 2) *
              ((bethePolyQ v).eval (-(p.β : ℂ)) / (bethePolyP p.ε).eval (-(p.β : ℂ)))) *
            (X - C (p.β : ℂ))) := by rfl

/-- Left-hand side of the $l$-th Bethe Ansatz equation (Section 4, Eq. (11)):
$$\frac{1}{2}\prod_{n\ne l}\frac{1}{v_l - v_n}\prod_{m=1}^L (v_l - \epsilon_m)
\left(\frac{\alpha_\pm^2 \beta - 2\lambda^2}{v_l - \beta}\frac{Q(\beta)}{P(\beta)}
- \frac{\alpha_\pm^2 \beta + 2\gamma^2}{v_l + \beta}\frac{Q(-\beta)}{P(-\beta)}\right).$$ -/
noncomputable def betheEquationLHS {L : ℕ} (p : ModelParams L) (α : ℂ)
    (v : Fin L → ℂ) (l : Fin L) : ℂ :=
  (1 / 2 : ℂ) * (∏ n ∈ univ.erase l, (1 / (v l - v n))) * (∏ m : Fin L, (v l - (p.ε m : ℂ))) *
    (((α ^ 2 * (p.β : ℂ) - 2 * (p.«λ» : ℂ) ^ 2) / (v l - (p.β : ℂ))) *
        ((bethePolyQ v).eval (p.β : ℂ) / (bethePolyP p.ε).eval (p.β : ℂ)) -
      ((α ^ 2 * (p.β : ℂ) + 2 * (p.γ : ℂ) ^ 2) / (v l + (p.β : ℂ))) *
        ((bethePolyQ v).eval (-(p.β : ℂ)) / (bethePolyP p.ε).eval (-(p.β : ℂ))))

theorem betheEquationLHS_def {L : ℕ} (p : ModelParams L) (α : ℂ)
    (v : Fin L → ℂ) (l : Fin L) :
    betheEquationLHS p α v l =
      (1 / 2 : ℂ) * (∏ n ∈ univ.erase l, (1 / (v l - v n))) *
          (∏ m : Fin L, (v l - (p.ε m : ℂ))) *
        (((α ^ 2 * (p.β : ℂ) - 2 * (p.«λ» : ℂ) ^ 2) / (v l - (p.β : ℂ))) *
            ((bethePolyQ v).eval (p.β : ℂ) / (bethePolyP p.ε).eval (p.β : ℂ)) -
          ((α ^ 2 * (p.β : ℂ) + 2 * (p.γ : ℂ) ^ 2) / (v l + (p.β : ℂ))) *
            ((bethePolyQ v).eval (-(p.β : ℂ)) / (bethePolyP p.ε).eval (-(p.β : ℂ)))) := by rfl

/-- Right-hand side of the $l$-th Bethe Ansatz equation (Section 4, Eq. (11)):
$$(L - 2\alpha_\pm) v_l - \sum_{j=1}^L \epsilon_j
+ \sum_{j=1}^L \frac{\epsilon_j^2 - \beta^2}{\epsilon_j - v_l}
+ 2 \sum_{m\ne l} \frac{v_l v_m - \beta^2}{v_l - v_m}.$$ -/
noncomputable def betheEquationRHS {L : ℕ} (p : ModelParams L) (α : ℂ)
    (v : Fin L → ℂ) (l : Fin L) : ℂ :=
  ((L : ℂ) - 2 * α) * v l - ∑ j : Fin L, (p.ε j : ℂ) +
    ∑ j : Fin L, ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) / ((p.ε j : ℂ) - v l) +
    2 * ∑ m ∈ univ.erase l, (v l * v m - (p.β : ℂ) ^ 2) / (v l - v m)

theorem betheEquationRHS_def {L : ℕ} (p : ModelParams L) (α : ℂ)
    (v : Fin L → ℂ) (l : Fin L) :
    betheEquationRHS p α v l =
      ((L : ℂ) - 2 * α) * v l - ∑ j : Fin L, (p.ε j : ℂ) +
        ∑ j : Fin L, ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) / ((p.ε j : ℂ) - v l) +
        2 * ∑ m ∈ univ.erase l, (v l * v m - (p.β : ℂ) ^ 2) / (v l - v m) := by rfl

/-- The Bethe Ansatz equations for the complex roots $\{v_1, \dots, v_L\} \subset \mathbb{C}$
(Section 4, Eq. (11)). -/
def BetheAnsatzEquation {L : ℕ} (p : ModelParams L) (α : ℂ) (v : Fin L → ℂ) : Prop :=
  ∀ l : Fin L, betheEquationLHS p α v l = betheEquationRHS p α v l

theorem betheAnsatzEquation_def {L : ℕ} (p : ModelParams L) (α : ℂ) (v : Fin L → ℂ) :
    BetheAnsatzEquation p α v =
      (∀ l : Fin L, betheEquationLHS p α v l = betheEquationRHS p α v l) := by rfl

@[simp]
theorem betheAnsatzEquation_iff {L : ℕ} (p : ModelParams L) (α : ℂ) (v : Fin L → ℂ) :
    BetheAnsatzEquation p α v ↔
      ∀ l : Fin L, betheEquationLHS p α v l = betheEquationRHS p α v l := Iff.rfl

/-- The summed Bethe Ansatz identity (Section 4, Eq. (12)):
$$\frac{1}{2}\left((2\lambda^2 - \alpha_\pm^2 \beta)\left(1 - \frac{Q(\beta)}{P(\beta)}\right)
+ (2\gamma^2 + \alpha_\pm^2 \beta)\left(1 - \frac{Q(-\beta)}{P(-\beta)}\right)\right)
= \sum_{l=1}^L (L - 2\alpha_\pm) v_l - L \sum_{j=1}^L \epsilon_j
+ \sum_{l=1}^L \sum_{j=1}^L \frac{\epsilon_j^2 - \beta^2}{\epsilon_j - v_l}.$$ -/
def SummedBetheEquation {L : ℕ} (p : ModelParams L) (α : ℂ) (v : Fin L → ℂ) : Prop :=
  (1 / 2 : ℂ) *
      ((2 * (p.«λ» : ℂ) ^ 2 - α ^ 2 * (p.β : ℂ)) *
          (1 - (bethePolyQ v).eval (p.β : ℂ) / (bethePolyP p.ε).eval (p.β : ℂ)) +
        (2 * (p.γ : ℂ) ^ 2 + α ^ 2 * (p.β : ℂ)) *
          (1 - (bethePolyQ v).eval (-(p.β : ℂ)) / (bethePolyP p.ε).eval (-(p.β : ℂ)))) =
    ∑ l : Fin L, ((L : ℂ) - 2 * α) * v l - (L : ℂ) * ∑ j : Fin L, (p.ε j : ℂ) +
      ∑ l : Fin L, ∑ j : Fin L, ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) / ((p.ε j : ℂ) - v l)

theorem summedBetheEquation_def {L : ℕ} (p : ModelParams L) (α : ℂ) (v : Fin L → ℂ) :
    SummedBetheEquation p α v =
      ((1 / 2 : ℂ) *
        ((2 * (p.«λ» : ℂ) ^ 2 - α ^ 2 * (p.β : ℂ)) *
            (1 - (bethePolyQ v).eval (p.β : ℂ) / (bethePolyP p.ε).eval (p.β : ℂ)) +
          (2 * (p.γ : ℂ) ^ 2 + α ^ 2 * (p.β : ℂ)) *
            (1 - (bethePolyQ v).eval (-(p.β : ℂ)) / (bethePolyP p.ε).eval (-(p.β : ℂ)))) =
      ∑ l : Fin L, ((L : ℂ) - 2 * α) * v l - (L : ℂ) * ∑ j : Fin L, (p.ε j : ℂ) +
        ∑ l : Fin L, ∑ j : Fin L, ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) / ((p.ε j : ℂ) - v l)) := by
  rfl

/-- The eigenvalue $\mathcal{Q}$ of the operator $Q$ expressed in terms of the modified eigenvalues
$\tilde{q}_j \in \mathbb{C}$ (Section 4):
$$\mathcal{Q} = \sum_{j=1}^L f_j^+ f_j^- \left(\tilde{q}_j + \frac{f_j^-}{4 f_j^+}
+ \frac{f_j^+}{4 f_j^-}\right).$$ -/
noncomputable def eigenvalueQ {L : ℕ} (p : ModelParams L) (q : Fin L → ℂ) : ℂ :=
  ∑ j : Fin L, (p.fPlus j : ℂ) * (p.fMinus j : ℂ) *
    (q j + (p.fMinus j : ℂ) / (4 * (p.fPlus j : ℂ)) +
      (p.fPlus j : ℂ) / (4 * (p.fMinus j : ℂ)))

theorem eigenvalueQ_def {L : ℕ} (p : ModelParams L) (q : Fin L → ℂ) :
    eigenvalueQ p q =
      ∑ j : Fin L, (p.fPlus j : ℂ) * (p.fMinus j : ℂ) *
        (q j + (p.fMinus j : ℂ) / (4 * (p.fPlus j : ℂ)) +
          (p.fPlus j : ℂ) / (4 * (p.fMinus j : ℂ))) := by rfl

/-- The parameterized form of the eigenvalue $\mathcal{Q}$ of $Q$ in terms of the complex Bethe
roots $\{v_m\}$ (Section 4):
$$\mathcal{Q} = \frac{1}{2}(2\alpha_\pm + L)\sum_{j=1}^L \epsilon_j
- \sum_{j=1}^L \sum_{m=1}^L \frac{\epsilon_j^2 - \beta^2}{\epsilon_j - v_m}.$$ -/
noncomputable def eigenvalueQParam {L : ℕ} (p : ModelParams L) (α : ℂ)
    (v : Fin L → ℂ) : ℂ :=
  (1 / 2 : ℂ) * (2 * α + (L : ℂ)) * (∑ j : Fin L, (p.ε j : ℂ)) -
    ∑ j : Fin L, ∑ m : Fin L, ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) / ((p.ε j : ℂ) - v m)

theorem eigenvalueQParam_def {L : ℕ} (p : ModelParams L) (α : ℂ)
    (v : Fin L → ℂ) :
    eigenvalueQParam p α v =
      (1 / 2 : ℂ) * (2 * α + (L : ℂ)) * (∑ j : Fin L, (p.ε j : ℂ)) -
        ∑ j : Fin L, ∑ m : Fin L, ((p.ε j : ℂ) ^ 2 - (p.β : ℂ) ^ 2) / ((p.ε j : ℂ) - v m) := by rfl

/-- The Bethe Ansatz formula for the squared energy $E^2$ of the Hamiltonian $H$ (Section 4,
Eq. (13)):
$$E^2 = \mu^2 + \sum_{l=1}^L (L - 2\alpha_\pm) v_l
+ \frac{1}{2}(2\alpha_\pm - L)\sum_{j=1}^L \epsilon_j
+ \frac{1}{2}\left((2\lambda^2 - \alpha_\pm^2 \beta)\frac{Q(\beta)}{P(\beta)}
+ (2\gamma^2 + \alpha_\pm^2 \beta)\frac{Q(-\beta)}{P(-\beta)}\right).$$ -/
noncomputable def energySqFormula {L : ℕ} (p : ModelParams L) (α : ℂ)
    (v : Fin L → ℂ) : ℂ :=
  (p.μ : ℂ) ^ 2 + ∑ l : Fin L, ((L : ℂ) - 2 * α) * v l +
    (1 / 2 : ℂ) * (2 * α - (L : ℂ)) * (∑ j : Fin L, (p.ε j : ℂ)) +
    (1 / 2 : ℂ) *
      ((2 * (p.«λ» : ℂ) ^ 2 - α ^ 2 * (p.β : ℂ)) *
          ((bethePolyQ v).eval (p.β : ℂ) / (bethePolyP p.ε).eval (p.β : ℂ)) +
        (2 * (p.γ : ℂ) ^ 2 + α ^ 2 * (p.β : ℂ)) *
          ((bethePolyQ v).eval (-(p.β : ℂ)) / (bethePolyP p.ε).eval (-(p.β : ℂ))))

theorem energySqFormula_def {L : ℕ} (p : ModelParams L) (α : ℂ)
    (v : Fin L → ℂ) :
    energySqFormula p α v =
      (p.μ : ℂ) ^ 2 + ∑ l : Fin L, ((L : ℂ) - 2 * α) * v l +
        (1 / 2 : ℂ) * (2 * α - (L : ℂ)) * (∑ j : Fin L, (p.ε j : ℂ)) +
        (1 / 2 : ℂ) *
          ((2 * (p.«λ» : ℂ) ^ 2 - α ^ 2 * (p.β : ℂ)) *
              ((bethePolyQ v).eval (p.β : ℂ) / (bethePolyP p.ε).eval (p.β : ℂ)) +
            (2 * (p.γ : ℂ) ^ 2 + α ^ 2 * (p.β : ℂ)) *
              ((bethePolyQ v).eval (-(p.β : ℂ)) / (bethePolyP p.ε).eval (-(p.β : ℂ)))) := by rfl

end Papers.arxiv_2303_17837
