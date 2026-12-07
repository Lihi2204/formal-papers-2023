module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nobutaka Nakazono, "A higher-order
   generalization of an $A_4^{(1)}$-surface type $q$-Painlev\'e equation with
   $\widetilde{W}\left((A_{2N}\rtimes A_1)^{(1)}\times A_1^{(1)}\right)$ symmetry",
   arXiv:2312.16431 (v3), https://arxiv.org/abs/2312.16431. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.RatFunc.Birational
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic

import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Definitions for $q\mathrm{P}^{(2N)}(A_4^{(1)})$ and Its Extended Symmetry

Core mathematical definitions, lattice difference equations, staircase reduction parameters,
multivariate rational function coordinates, 3D cube equations, and $(n, L)$-pair structures for
Nobutaka Nakazono, *"A higher-order generalization of an $A_4^{(1)}$-surface type
$q$-Painlev\'e equation with $\widetilde{W}\left((A_{2N}\rtimes A_1)^{(1)}\times A_1^{(1)}\right)$
symmetry"*, `arXiv:2312.16431v3`.

## Main declarations

- `altCSq`, `qPA4Step`, `qPA4Evolution`: the $2N$-th order $q$-Painlev\'e system
  $q\mathrm{P}^{(2N)}(A_4^{(1)})$ and its discrete-time evolution.
- `gammaSeq`, `deltaSeq`, `seqRatio`: alternating parameter sequences and 1D difference ratios.
- `pde2DA`, `pde2DA'`, `pde2DB`, `pde2DC`, `Lattice2DPDE`, `sigma2DAlpha`, `sigma2DBeta`,
  `sigma2DU`, `w2DAlpha`, `w2DBeta`, `w2DU`: the 2D partial difference system and its
  automorphisms $\{\sigma, w, \mu\}$.
- `IsStaircasePeriodic2D`, `ode1DA`, `ode1DA'`, `ode1DBe`, `ode1DBo`, `ode1DCe`, `ode1DCo`,
  `Lattice1DODE`, `ParamPeriodic1D`, `StaircaseParams`: $(2N + 1, 1)$-periodic staircase
  reduction and 1D ordinary difference system.
- `SymVar`, `RatFuncN`, `varA`, `varB`, `varC`, `varT`, `varQ`, `varEps`, `varA0`, `varAFin`,
  `varAExt`, `varF`, `varLambda`: rational function field $K(a_1, \dots, a_{2N}, b, c, t)$ and
  periodic root/parameter coordinates.
- `CubeFaceEqs`, `evenCube`, `oddCube`, `evenCubeTetrahedron`, `oddCubeTetrahedron`: alternating
  3D consistency cubes and tetrahedron identities.
- `altLambda`, `NLSystemEqs`, `NLPairCond`, `NZeroPairCond`, `OneLPairCond`, `LaxState`:
  generalized $(n, L)$-, $(n, 0)$-, and $(1, L)$-pair systems and Lax states.

## Source correspondence

- Section 1 (`\eqref{eqn:intro_dP_odd}`): `altCSq`, `qPA4Step`, `qPA4Evolution`.
- Section 2.1 (`\eqref{eqns:PDEs_UV}`, `\eqref{eqns:def_sigma_w_mu}`): `gammaSeq`, `deltaSeq`,
  `pde2DA`, `pde2DA'`, `pde2DB`, `pde2DC`, `Lattice2DPDE`, `sigma2DAlpha`, `sigma2DBeta`,
  `sigma2DU`, `w2DAlpha`, `w2DBeta`, `w2DU`.
- Section 2.2 (`\eqref{eqn:(2N+1,1)_periodic_cond_1}`, `\eqref{eqns:ODEs_UV}`,
  `\eqref{eqn:(2N+1,1)_periodic_cond_3}`, `\eqref{eqns:def_abcqfg}`): `IsStaircasePeriodic2D`,
  `ode1DA`, `ode1DA'`, `ode1DBe`, `ode1DBo`, `ode1DCe`, `ode1DCo`, `Lattice1DODE`,
  `ParamPeriodic1D`, `StaircaseParams`.
- Section 3 (`\eqref{eqn:cond_ai_A2NA1}`): `SymVar`, `RatFuncN`, `varA`, `varB`, `varC`, `varT`,
  `varQ`, `varEps`, `varA0`, `varAFin`, `varAExt`, `varF`, `varLambda`.
- Appendix A (`\eqref{eqns:UV_cube_even}`, `\eqref{eqns:UV_cube_odd}`): `CubeFaceEqs`,
  `evenCube`, `oddCube`, `evenCubeTetrahedron`, `oddCubeTetrahedron`.
- Appendix B (`\eqref{eqns:ABS_U}`–`\eqref{eqn:D4_cond}`, `\eqref{eqns:Weyl_phi}`): `altLambda`,
  `NLSystemEqs`, `NLPairCond`, `NZeroPairCond`, `OneLPairCond`, `LaxState`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_16431

section IntroEquation

variable {K : Type*} [Field K]

/-- Alternating squared parameter $c^{2(-1)^{i+1}}$ indexed by $0$-based $i \in \mathbb{N}$:
equals $c^{-2}$ for even $i$ (odd $1$-based index) and $c^2$ for odd $i$ (even $1$-based index).
-/
def altCSq (c : K) (i : ℕ) : K :=
  if Even i then c⁻¹ ^ 2 else c ^ 2

theorem altCSq_def (c : K) (i : ℕ) :
    altCSq c i = if Even i then c⁻¹ ^ 2 else c ^ 2 := rfl

@[simp, grind =]
theorem altCSq_even {c : K} {i : ℕ} (hi : Even i) : altCSq c i = c⁻¹ ^ 2 := by
  simp [altCSq, hi]

@[simp, grind =]
theorem altCSq_odd {c : K} {i : ℕ} (hi : ¬ Even i) : altCSq c i = c ^ 2 := by
  simp [altCSq, hi]

@[simp, grind =]
theorem altCSq_inv (c : K) (i : ℕ) : altCSq c⁻¹ i = (altCSq c i)⁻¹ := by
  by_cases hi : Even i <;> simp [altCSq, hi]

@[simp, grind =]
theorem altCSq_succ (c : K) (i : ℕ) : altCSq c (i + 1) = (altCSq c i)⁻¹ := by
  by_cases hi : Even i <;> simp [altCSq, hi, Nat.even_add_one]

/-- One discrete-time evolution step of the $2N$-th order $q$-Painlev\'e system
$q\mathrm{P}^{(2N)}(A_4^{(1)})$ relating $F = (F_1, \dots, F_{2N})$ and
$\overline{F} = (\overline{F}_1, \dots, \overline{F}_{2N})$. -/
def qPA4Step (N : ℕ) (a : Fin (2 * N) → K) (b c : K) (F Fb : Fin (2 * N) → K) : Prop :=
  ∀ i : Fin (2 * N),
    a i ^ (2 * N + 1) * (Fb i * F i - 1) / (a i ^ (2 * N + 1) - altCSq c i.1 * F i) =
      if h : i.1 + 1 < 2 * N then
        let i1 : Fin (2 * N) := ⟨i.1 + 1, h⟩
        (Fb i1 * F i1 - 1) / (1 - a i1 ^ (2 * N + 1) * altCSq c i.1 * Fb i1)
      else
        ((∏ k : Fin (2 * N), a k ^ (k.1 + 1)) * b * c) /
          ∏ k : Fin N, F ⟨2 * k.1, by omega⟩

theorem qPA4Step_def (N : ℕ) (a : Fin (2 * N) → K) (b c : K) (F Fb : Fin (2 * N) → K) :
    qPA4Step N a b c F Fb ↔
      ∀ i : Fin (2 * N),
        a i ^ (2 * N + 1) * (Fb i * F i - 1) / (a i ^ (2 * N + 1) - altCSq c i.1 * F i) =
          if h : i.1 + 1 < 2 * N then
            let i1 : Fin (2 * N) := ⟨i.1 + 1, h⟩
            (Fb i1 * F i1 - 1) / (1 - a i1 ^ (2 * N + 1) * altCSq c i.1 * Fb i1)
          else
            ((∏ k : Fin (2 * N), a k ^ (k.1 + 1)) * b * c) /
              ∏ k : Fin N, F ⟨2 * k.1, by omega⟩ :=
  Iff.rfl

/-- Discrete-time trajectory of $q\mathrm{P}^{(2N)}(A_4^{(1)})$ with shift parameter $p$,
where $\overline{b} = p b$, $\overline{c} = c^{-1}$, and $\overline{F}_i = F_i(p b)$. -/
def qPA4Evolution (N : ℕ) (a : Fin (2 * N) → K) (p : K) (b c : ℤ → K)
    (F : ℤ → Fin (2 * N) → K) : Prop :=
  ∀ n : ℤ, b (n + 1) = p * b n ∧ c (n + 1) = (c n)⁻¹ ∧
    qPA4Step N a (b n) (c n) (F n) (F (n + 1))

theorem qPA4Evolution_def (N : ℕ) (a : Fin (2 * N) → K) (p : K) (b c : ℤ → K)
    (F : ℤ → Fin (2 * N) → K) :
    qPA4Evolution N a p b c F ↔
      ∀ n : ℤ, b (n + 1) = p * b n ∧ c (n + 1) = (c n)⁻¹ ∧
        qPA4Step N a (b n) (c n) (F n) (F (n + 1)) :=
  Iff.rfl

end IntroEquation

section Lattice2DAnd1D

/-- Alternating sequence taking $c$ at even integers and $c^{-1}$ at odd integers. -/
def gammaSeq {K : Type*} [Inv K] (c : K) (l : ℤ) : K :=
  if Even l then c else c⁻¹

theorem gammaSeq_def {K : Type*} [Inv K] (c : K) (l : ℤ) :
    gammaSeq c l = if Even l then c else c⁻¹ := rfl

@[simp, grind =]
theorem gammaSeq_even {K : Type*} [Inv K] {c : K} {l : ℤ} (hl : Even l) :
    gammaSeq c l = c := by
  simp [gammaSeq, hl]

@[simp, grind =]
theorem gammaSeq_odd {K : Type*} [Inv K] {c : K} {l : ℤ} (hl : ¬ Even l) :
    gammaSeq c l = c⁻¹ := by
  simp [gammaSeq, hl]

@[simp, grind =]
theorem gammaSeq_inv {K : Type*} [InvolutiveInv K] (c : K) (l : ℤ) :
    gammaSeq c⁻¹ l = (gammaSeq c l)⁻¹ := by
  by_cases hl : Even l <;> simp [gammaSeq, hl]

@[simp, grind =]
theorem gammaSeq_add_one {K : Type*} [InvolutiveInv K] (c : K) (l : ℤ) :
    gammaSeq c (l + 1) = (gammaSeq c l)⁻¹ := by
  by_cases hl : Even l <;> simp [gammaSeq, hl]

@[simp, grind =]
theorem gammaSeq_sub_one {K : Type*} [InvolutiveInv K] (c : K) (l : ℤ) :
    gammaSeq c (l - 1) = (gammaSeq c l)⁻¹ := by
  by_cases hl : Even l <;> simp [gammaSeq, hl]

theorem gammaSeq_ne_zero {K : Type*} [Field K] {c : K} (hc : c ≠ 0) (l : ℤ) :
    gammaSeq c l ≠ 0 := by
  by_cases hl : Even l <;> simp [gammaSeq, hl, hc]

/-- Alternating sequence taking $\varepsilon / c$ at even integers and $c / \varepsilon$ at odd
integers. -/
def deltaSeq {K : Type*} [Div K] (c ε : K) (l : ℤ) : K :=
  if Even l then ε / c else c / ε

theorem deltaSeq_def {K : Type*} [Div K] (c ε : K) (l : ℤ) :
    deltaSeq c ε l = if Even l then ε / c else c / ε := rfl

@[simp, grind =]
theorem deltaSeq_even {K : Type*} [Div K] {c ε : K} {l : ℤ} (hl : Even l) :
    deltaSeq c ε l = ε / c := by
  simp [deltaSeq, hl]

@[simp, grind =]
theorem deltaSeq_odd {K : Type*} [Div K] {c ε : K} {l : ℤ} (hl : ¬ Even l) :
    deltaSeq c ε l = c / ε := by
  simp [deltaSeq, hl]

@[simp]
theorem gammaSeq_div_eq_deltaSeq {K : Type*} [Field K] (c ε : K) (l : ℤ) :
    gammaSeq (ε / c) l = deltaSeq c ε l := by
  by_cases hl : Even l <;> simp [gammaSeq, deltaSeq, hl]

/-- Difference ratio variable $U(l - 1) / U(l + 1)$ of a 1D sequence $U : \mathbb{Z} \to K$. -/
def seqRatio {K : Type*} [Div K] (U : ℤ → K) (l : ℤ) : K :=
  U (l - 1) / U (l + 1)

theorem seqRatio_def {K : Type*} [Div K] (U : ℤ → K) (l : ℤ) :
    seqRatio U l = U (l - 1) / U (l + 1) := rfl

@[simp, grind =]
theorem seqRatio_apply {K : Type*} [Div K] (U : ℤ → K) (l : ℤ) :
    seqRatio U l = U (l - 1) / U (l + 1) := rfl

section PDEAndODE

variable {K : Type*} [Field K]

/-- First 2D partial difference equation (for $U$) at lattice site $(l, m)$. -/
def pde2DA (α β : ℤ → K) (γ : K) (U : ℤ → ℤ → K) (l m : ℤ) : Prop :=
  U (l + 1) (m + 1) / U l m +
    gammaSeq γ (l + m) ^ 4 * (U l (m + 1) / U (l + 1) m) +
    α l * β m * gammaSeq γ (l + m) = 0

/-- Second 2D partial difference equation (for $V$) at lattice site $(l, m)$. -/
def pde2DA' (α β : ℤ → K) (δ : K) (V : ℤ → ℤ → K) (l m : ℤ) : Prop :=
  V (l + 1) (m + 1) / V l m +
    gammaSeq δ (l + m) ^ 4 * (V l (m + 1) / V (l + 1) m) +
    α l * β m * gammaSeq δ (l + m) = 0

/-- Third 2D partial difference equation coupling $U$ and $V$ at lattice site $(l, m)$. -/
def pde2DB (β : ℤ → K) (γ δ : K) (U V : ℤ → ℤ → K) (l m : ℤ) : Prop :=
  if Even (l + m) then
    U l (m + 1) / V l m = V l (m + 1) / U l m
  else
    U l (m + 1) / V l m =
      (γ ^ 4 / δ ^ 4) *
        (V l (m + 1) / U l m + β m * δ ^ 4 * (γ - δ) / (γ * δ) ^ (l - 2 * m - 1))

/-- Fourth 2D partial difference equation coupling $U$ and $V$ at lattice site $(l, m)$. -/
def pde2DC (α : ℤ → K) (γ δ : K) (U V : ℤ → ℤ → K) (l m : ℤ) : Prop :=
  if Even (l + m) then
    U l m / V (l + 1) m =
      (γ ^ 3 / δ ^ 3) *
        (V l m / U (l + 1) m - δ ^ 3 * (γ - δ) / (α l * (γ * δ) ^ (l - 2 * m)))
  else
    U l m / V (l + 1) m =
      (γ / δ) *
        (U (l + 1) m / V l m + γ * (γ - δ) / (α l * (γ * δ) ^ (l - 2 * m - 1)))⁻¹

/-- Combined 2D partial difference system on $\mathbb{Z}^2$. -/
def Lattice2DPDE (α β : ℤ → K) (γ δ : K) (U V : ℤ → ℤ → K) : Prop :=
  ∀ l m : ℤ,
    pde2DA α β γ U l m ∧
    pde2DA' α β δ V l m ∧
    pde2DB β γ δ U V l m ∧
    pde2DC α γ δ U V l m

theorem lattice2DPDE_def (α β : ℤ → K) (γ δ : K) (U V : ℤ → ℤ → K) :
    Lattice2DPDE α β γ δ U V ↔
      ∀ l m : ℤ,
        pde2DA α β γ U l m ∧
        pde2DA' α β δ V l m ∧
        pde2DB β γ δ U V l m ∧
        pde2DC α γ δ U V l m :=
  Iff.rfl

/-- Action of $\sigma$ on $\alpha_k$: $\sigma(\alpha_k) = (\gamma\delta)^2 \alpha_{k+2}$. -/
def sigma2DAlpha (γ δ : K) (α : ℤ → K) (k : ℤ) : K :=
  (γ * δ) ^ (2 : ℤ) * α (k + 2)

/-- Action of $\sigma$ on $\beta_k$: $\sigma(\beta_k) = (\gamma\delta)^{-2} \beta_k$. -/
def sigma2DBeta (γ δ : K) (β : ℤ → K) (k : ℤ) : K :=
  (γ * δ) ^ (-2 : ℤ) * β k

/-- Action of $\sigma$ on lattice fields $U, V$: $\sigma(U)_{l,m} = U_{l+2, m}$. -/
def sigma2DU (U : ℤ → ℤ → K) (l m : ℤ) : K :=
  U (l + 2) m

/-- Action of $w$ on $\alpha_k$: $w(\alpha_k) = (\gamma\delta)^{2N-4} \alpha_{-k+2N}$. -/
def w2DAlpha (N : ℕ) (γ δ : K) (α : ℤ → K) (k : ℤ) : K :=
  (γ * δ) ^ (2 * (N : ℤ) - 4) * α (-k + 2 * (N : ℤ))

/-- Action of $w$ on $\beta_k$: $w(\beta_k) = (\gamma\delta)^{-2N+4} \beta_{-k-1}$. -/
def w2DBeta (N : ℕ) (γ δ : K) (β : ℤ → K) (k : ℤ) : K :=
  (γ * δ) ^ (-2 * (N : ℤ) + 4) * β (-k - 1)

/-- Action of $w$ on lattice fields $U, V$: $w(U)_{l,m} = U_{-l+2N+1, -m}^{-1}$. -/
def w2DU (N : ℕ) (U : ℤ → ℤ → K) (l m : ℤ) : K :=
  (U (-l + 2 * (N : ℤ) + 1) (-m))⁻¹

@[simp, grind =]
theorem sigma2DAlpha_apply (γ δ : K) (α : ℤ → K) (k : ℤ) :
    sigma2DAlpha γ δ α k = (γ * δ) ^ (2 : ℤ) * α (k + 2) := rfl

@[simp, grind =]
theorem sigma2DBeta_apply (γ δ : K) (β : ℤ → K) (k : ℤ) :
    sigma2DBeta γ δ β k = (γ * δ) ^ (-2 : ℤ) * β k := rfl

omit [Field K] in
@[simp, grind =]
theorem sigma2DU_apply (U : ℤ → ℤ → K) (l m : ℤ) :
    sigma2DU U l m = U (l + 2) m := rfl

@[simp, grind =]
theorem w2DAlpha_apply (N : ℕ) (γ δ : K) (α : ℤ → K) (k : ℤ) :
    w2DAlpha N γ δ α k = (γ * δ) ^ (2 * (N : ℤ) - 4) * α (-k + 2 * (N : ℤ)) := rfl

@[simp, grind =]
theorem w2DBeta_apply (N : ℕ) (γ δ : K) (β : ℤ → K) (k : ℤ) :
    w2DBeta N γ δ β k = (γ * δ) ^ (-2 * (N : ℤ) + 4) * β (-k - 1) := rfl

@[simp, grind =]
theorem w2DU_apply (N : ℕ) (U : ℤ → ℤ → K) (l m : ℤ) :
    w2DU N U l m = (U (-l + 2 * (N : ℤ) + 1) (-m))⁻¹ := rfl

/-- The $(2N + 1, 1)$-periodic staircase condition on two 2D lattice fields
$U, V : \mathbb{Z}^2 \to K$. -/
def IsStaircasePeriodic2D (N : ℕ) (U V : ℤ → ℤ → K) : Prop :=
  ∀ l m : ℤ,
    U (l + (2 * (N : ℤ) + 1)) (m + 1) = U l m ∧
    V (l + (2 * (N : ℤ) + 1)) (m + 1) = V l m

omit [Field K] in
theorem isStaircasePeriodic2D_def (N : ℕ) (U V : ℤ → ℤ → K) :
    IsStaircasePeriodic2D N U V ↔
      ∀ l m : ℤ,
        U (l + (2 * (N : ℤ) + 1)) (m + 1) = U l m ∧
        V (l + (2 * (N : ℤ) + 1)) (m + 1) = V l m :=
  Iff.rfl

/-- First 1D ordinary difference equation (for $U$) at index $l$. -/
def ode1DA (N : ℕ) (α : ℤ → K) (β₀ γ δ : K) (U : ℤ → K) (l : ℤ) : Prop :=
  U l / U (l + 2 * (N : ℤ) + 2) +
    gammaSeq γ l ^ 4 * (U (l + 1) / U (l + 2 * (N : ℤ) + 1)) +
    α l * β₀ * gammaSeq γ l ^ 3 / (γ * δ) ^ (2 * (N : ℤ) - 1) = 0

/-- Second 1D ordinary difference equation (for $V$) at index $l$. -/
def ode1DA' (N : ℕ) (α : ℤ → K) (β₀ γ δ : K) (V : ℤ → K) (l : ℤ) : Prop :=
  V l / V (l + 2 * (N : ℤ) + 2) +
    gammaSeq δ l ^ 4 * (V (l + 1) / V (l + 2 * (N : ℤ) + 1)) +
    α l * β₀ * gammaSeq δ l ^ 3 / (γ * δ) ^ (2 * (N : ℤ) - 1) = 0

/-- Even-site 1D coupling equation from the third 2D equation at index $l$. -/
def ode1DBe (N : ℕ) (U V : ℤ → K) (l : ℤ) : Prop :=
  U (2 * l + 1) / V (2 * l + 2 * (N : ℤ) + 2) -
    V (2 * l + 1) / U (2 * l + 2 * (N : ℤ) + 2) = 0

/-- Odd-site 1D coupling equation from the third 2D equation at index $l$. -/
def ode1DBo (N : ℕ) (β₀ γ δ : K) (U V : ℤ → K) (l : ℤ) : Prop :=
  U (2 * l) / V (2 * l + 2 * (N : ℤ) + 1) -
    γ ^ 4 * V (2 * l) / (δ ^ 4 * U (2 * l + 2 * (N : ℤ) + 1)) -
    β₀ * γ ^ 4 * (γ - δ) / (γ * δ) ^ (2 * (l + (N : ℤ))) = 0

/-- Even-site 1D coupling equation from the fourth 2D equation at index $l$. -/
def ode1DCe (α : ℤ → K) (γ δ : K) (U V : ℤ → K) (l : ℤ) : Prop :=
  U (2 * l) / V (2 * l + 1) -
    γ ^ 3 * V (2 * l) / (δ ^ 3 * U (2 * l + 1)) +
    γ ^ 3 * (γ - δ) / ((γ * δ) ^ (2 * l) * α (2 * l)) = 0

/-- Odd-site 1D coupling equation from the fourth 2D equation at index $l$. -/
def ode1DCo (α : ℤ → K) (γ δ : K) (U V : ℤ → K) (l : ℤ) : Prop :=
  U (2 * l + 2) / V (2 * l + 1) -
    γ * V (2 * l + 2) / (δ * U (2 * l + 1)) +
    γ * (γ - δ) / ((γ * δ) ^ (2 * l) * α (2 * l + 1)) = 0

/-- Definitional expansion of `ode1DA`. -/
theorem ode1DA_def (N : ℕ) (α : ℤ → K) (β₀ γ δ : K) (U : ℤ → K) (l : ℤ) :
    ode1DA N α β₀ γ δ U l ↔
      U l / U (l + 2 * (N : ℤ) + 2) +
        gammaSeq γ l ^ 4 * (U (l + 1) / U (l + 2 * (N : ℤ) + 1)) +
        α l * β₀ * gammaSeq γ l ^ 3 / (γ * δ) ^ (2 * (N : ℤ) - 1) = 0 := Iff.rfl

/-- Definitional expansion of `ode1DA'`. -/
theorem ode1DA'_def (N : ℕ) (α : ℤ → K) (β₀ γ δ : K) (V : ℤ → K) (l : ℤ) :
    ode1DA' N α β₀ γ δ V l ↔
      V l / V (l + 2 * (N : ℤ) + 2) +
        gammaSeq δ l ^ 4 * (V (l + 1) / V (l + 2 * (N : ℤ) + 1)) +
        α l * β₀ * gammaSeq δ l ^ 3 / (γ * δ) ^ (2 * (N : ℤ) - 1) = 0 := Iff.rfl

/-- Definitional expansion of `ode1DBe`. -/
theorem ode1DBe_def (N : ℕ) (U V : ℤ → K) (l : ℤ) :
    ode1DBe N U V l ↔
      U (2 * l + 1) / V (2 * l + 2 * (N : ℤ) + 2) -
        V (2 * l + 1) / U (2 * l + 2 * (N : ℤ) + 2) = 0 := Iff.rfl

/-- Definitional expansion of `ode1DBo`. -/
theorem ode1DBo_def (N : ℕ) (β₀ γ δ : K) (U V : ℤ → K) (l : ℤ) :
    ode1DBo N β₀ γ δ U V l ↔
      U (2 * l) / V (2 * l + 2 * (N : ℤ) + 1) -
        γ ^ 4 * V (2 * l) / (δ ^ 4 * U (2 * l + 2 * (N : ℤ) + 1)) -
        β₀ * γ ^ 4 * (γ - δ) / (γ * δ) ^ (2 * (l + (N : ℤ))) = 0 := Iff.rfl

/-- Definitional expansion of `ode1DCe`. -/
theorem ode1DCe_def (α : ℤ → K) (γ δ : K) (U V : ℤ → K) (l : ℤ) :
    ode1DCe α γ δ U V l ↔
      U (2 * l) / V (2 * l + 1) -
        γ ^ 3 * V (2 * l) / (δ ^ 3 * U (2 * l + 1)) +
        γ ^ 3 * (γ - δ) / ((γ * δ) ^ (2 * l) * α (2 * l)) = 0 := Iff.rfl

/-- Definitional expansion of `ode1DCo`. -/
theorem ode1DCo_def (α : ℤ → K) (γ δ : K) (U V : ℤ → K) (l : ℤ) :
    ode1DCo α γ δ U V l ↔
      U (2 * l + 2) / V (2 * l + 1) -
        γ * V (2 * l + 2) / (δ * U (2 * l + 1)) +
        γ * (γ - δ) / ((γ * δ) ^ (2 * l) * α (2 * l + 1)) = 0 := Iff.rfl

/-- Combined 1D ordinary difference system on $\mathbb{Z}$. -/
def Lattice1DODE (N : ℕ) (α : ℤ → K) (β₀ γ δ : K) (U V : ℤ → K) : Prop :=
  ∀ l : ℤ,
    ode1DA N α β₀ γ δ U l ∧
    ode1DA' N α β₀ γ δ V l ∧
    ode1DBe N U V l ∧
    ode1DBo N β₀ γ δ U V l ∧
    ode1DCe α γ δ U V l ∧
    ode1DCo α γ δ U V l

theorem lattice1DODE_def (N : ℕ) (α : ℤ → K) (β₀ γ δ : K) (U V : ℤ → K) :
    Lattice1DODE N α β₀ γ δ U V ↔
      ∀ l : ℤ,
        ode1DA N α β₀ γ δ U l ∧
        ode1DA' N α β₀ γ δ V l ∧
        ode1DBe N U V l ∧
        ode1DBo N β₀ γ δ U V l ∧
        ode1DCe α γ δ U V l ∧
        ode1DCo α γ δ U V l :=
  Iff.rfl

/-- Quasi-periodicity condition on the 1D lattice parameter sequences $\alpha$ and $\beta$. -/
def ParamPeriodic1D (N : ℕ) (ε : K) (α β : ℤ → K) : Prop :=
  (∀ l : ℤ, α (l + (2 * (N : ℤ) + 1)) = ε ^ (-2 * (N : ℤ) + 1) * α l) ∧
  (∀ m : ℤ, β (m + 1) = ε ^ (2 * (N : ℤ) - 1) * β m)

theorem paramPeriodic1D_def (N : ℕ) (ε : K) (α β : ℤ → K) :
    ParamPeriodic1D N ε α β ↔
      (∀ l : ℤ, α (l + (2 * (N : ℤ) + 1)) = ε ^ (-2 * (N : ℤ) + 1) * α l) ∧
      (∀ m : ℤ, β (m + 1) = ε ^ (2 * (N : ℤ) - 1) * β m) :=
  Iff.rfl

end PDEAndODE

/-- Reduction parameters linking the 1D lattice parameters $(\alpha, \beta_0, \gamma, \delta)$ to
the affine Weyl root/translation parameters $(a_0, \dots, a_{2N}, b, c, q, t)$. -/
@[ext]
structure StaircaseParams (K : Type*) [Field K] (N : ℕ) where
  /-- Lattice parameter sequence $\alpha_l$. -/
  α : ℤ → K
  /-- Base lattice parameter $\beta_0$. -/
  β₀ : K
  /-- Lattice parameter $\gamma$. -/
  γ : K
  /-- Lattice parameter $\delta$. -/
  δ : K
  /-- Affine Weyl root parameters $(a_0, \dots, a_{2N})$. -/
  a : Fin (2 * N + 1) → K
  /-- Independent variable / parameter $b$. -/
  b : K
  /-- Parameter $c = \gamma$. -/
  c : K
  /-- Shift parameter $q = t^{2N-1}$. -/
  q : K
  /-- Fractional shift root parameter $t = q^{1/(2N-1)}$. -/
  t : K
  /-- Quasi-periodicity of $\alpha$ with period $2N + 1$. -/
  alpha_periodic : ∀ l : ℤ, α (l + (2 * (N : ℤ) + 1)) = (γ * δ) ^ (-2 * (N : ℤ) + 1) * α l
  /-- Identification $c = \gamma$. -/
  c_eq : c = γ
  /-- Relation $q = t^{2N-1}$. -/
  q_eq : q = t ^ (2 * (N : ℤ) - 1)
  /-- Relation $\gamma \delta = t^{-(2N+1)}$. -/
  eps_eq : γ * δ = t ^ (-(2 * (N : ℤ) + 1))
  /-- Power relations $a_{i+1}^{2N+1} = \alpha_{i+1} / \alpha_i$ for $0 \le i < 2N$. -/
  a_succ_pow : ∀ i : Fin (2 * N), a i.succ ^ (2 * N + 1) = α (i.1 + 1) / α i.1
  /-- Product constraint $\prod_{i=0}^{2N} a_i = q$. -/
  prod_a : ∏ i : Fin (2 * N + 1), a i = q
  /-- Formula expressing $b$ in terms of $\alpha_0$, $\beta_0$, and $a_1, \dots, a_{2N}$. -/
  b_eq : b = α 0 * β₀ * ∏ k : Fin (2 * N), a k.succ ^ (2 * N - k.1)

/-- Nonvanishing predicate on `StaircaseParams` ensuring all parameters are invertible. -/
def StaircaseParams.Nonzero {K : Type*} [Field K] {N : ℕ} (P : StaircaseParams K N) : Prop :=
  (∀ l : ℤ, P.α l ≠ 0) ∧ P.γ ≠ 0 ∧ P.δ ≠ 0 ∧ P.t ≠ 0 ∧ ∀ i : Fin (2 * N + 1), P.a i ≠ 0

theorem StaircaseParams.nonzero_def {K : Type*} [Field K] {N : ℕ} (P : StaircaseParams K N) :
    P.Nonzero ↔
      (∀ l : ℤ, P.α l ≠ 0) ∧ P.γ ≠ 0 ∧ P.δ ≠ 0 ∧ P.t ≠ 0 ∧ ∀ i : Fin (2 * N + 1), P.a i ≠ 0 :=
  Iff.rfl

end Lattice2DAnd1D

section RatFuncCoordinates

/-- Coordinate indeterminates $(a_1, \dots, a_{2N}, b, c, t, f_1, \dots, f_{2N})$ of the
ambient multivariate rational function field for the $(2N + 1, 1)$ reduction. -/
inductive SymVar (N : ℕ) : Type
  | a : Fin (2 * N) → SymVar N
  | b : SymVar N
  | c : SymVar N
  | t : SymVar N
  | f : Fin (2 * N) → SymVar N
  deriving DecidableEq

/-- Ambient rational function field $K(a_1, \dots, a_{2N}, b, c, t, f_1, \dots, f_{2N})$. -/
abbrev RatFuncN (K : Type*) [Field K] (N : ℕ) : Type _ :=
  FractionRing (MvPolynomial (SymVar N) K)

variable (K : Type*) [Field K] (N : ℕ)

/-- Parameter coordinate $a_{i+1}$ ($0 \le i < 2N$) in `RatFuncN K N`. -/
noncomputable def varA (i : Fin (2 * N)) : RatFuncN K N :=
  RatFunc.mvX K (SymVar.a i)

/-- Parameter coordinate $b$ in `RatFuncN K N`. -/
noncomputable def varB : RatFuncN K N :=
  RatFunc.mvX K SymVar.b

/-- Parameter coordinate $c$ in `RatFuncN K N`. -/
noncomputable def varC : RatFuncN K N :=
  RatFunc.mvX K SymVar.c

/-- Root-shift parameter coordinate $t = q^{1/(2N-1)}$ in `RatFuncN K N`. -/
noncomputable def varT : RatFuncN K N :=
  RatFunc.mvX K SymVar.t

/-- Shift parameter $q = t^{2N-1}$ in `RatFuncN K N`. -/
noncomputable def varQ : RatFuncN K N :=
  varT K N ^ (2 * (N : ℤ) - 1)

/-- Lattice parameter $\varepsilon = t^{-(2N+1)}$ in `RatFuncN K N`. -/
noncomputable def varEps : RatFuncN K N :=
  varT K N ^ (-(2 * (N : ℤ) + 1))

/-- Dependent ratio variable $f_{i+1}$ ($0 \le i < 2N$) in `RatFuncN K N`. -/
noncomputable def varF (i : Fin (2 * N)) : RatFuncN K N :=
  RatFunc.mvX K (SymVar.f i)

/-- Affine root parameter $a_0 = q / \prod_{i=1}^{2N} a_i$ in `RatFuncN K N`. -/
noncomputable def varA0 : RatFuncN K N :=
  varQ K N / ∏ i : Fin (2 * N), varA K N i

/-- Tuple $(a_0, a_1, \dots, a_{2N})$ in `RatFuncN K N`. -/
noncomputable def varAFin : Fin (2 * N + 1) → RatFuncN K N :=
  Fin.cases (varA0 K N) (varA K N)

/-- Periodic extension of $(a_0, \dots, a_{2N})$ to $\mathbb{Z}$ with period $2N + 1$. -/
noncomputable def varAExt (k : ℤ) : RatFuncN K N :=
  varAFin K N ⟨(k % (2 * (N : ℤ) + 1)).toNat, by
    have hm : 0 < (2 * (N : ℤ) + 1) := by omega
    have hnonneg : 0 ≤ k % (2 * (N : ℤ) + 1) := Int.emod_nonneg k (ne_of_gt hm)
    have hlt : k % (2 * (N : ℤ) + 1) < 2 * (N : ℤ) + 1 := Int.emod_lt_of_pos k hm
    omega⟩

/-- Alternating parameter $\lambda(l)$ equal to $c$ when $l$ is even and $c^{-1}$ when $l$ is odd.
-/
noncomputable def varLambda (l : ℤ) : RatFuncN K N :=
  gammaSeq (varC K N) l

variable {K N}

@[simp]
theorem varA_ne_zero (i : Fin (2 * N)) : varA K N i ≠ 0 :=
  RatFunc.mvX_ne_zero (SymVar.a i)

@[simp]
theorem varB_ne_zero : varB K N ≠ 0 :=
  RatFunc.mvX_ne_zero SymVar.b

@[simp]
theorem varC_ne_zero : varC K N ≠ 0 :=
  RatFunc.mvX_ne_zero SymVar.c

@[simp]
theorem varT_ne_zero : varT K N ≠ 0 :=
  RatFunc.mvX_ne_zero SymVar.t

@[simp]
theorem varQ_ne_zero : varQ K N ≠ 0 :=
  zpow_ne_zero _ (varT_ne_zero)

@[simp]
theorem varEps_ne_zero : varEps K N ≠ 0 :=
  zpow_ne_zero _ (varT_ne_zero)

@[simp]
theorem varF_ne_zero (i : Fin (2 * N)) : varF K N i ≠ 0 :=
  RatFunc.mvX_ne_zero (SymVar.f i)

@[simp]
theorem varA0_ne_zero : varA0 K N ≠ 0 :=
  div_ne_zero varQ_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ varA_ne_zero i)

@[simp, grind =]
theorem varAFin_zero : varAFin K N 0 = varA0 K N := rfl

@[simp, grind =]
theorem varAFin_succ (i : Fin (2 * N)) : varAFin K N i.succ = varA K N i := rfl

@[simp]
theorem varAFin_ne_zero (i : Fin (2 * N + 1)) : varAFin K N i ≠ 0 := by
  refine Fin.cases varA0_ne_zero (fun j ↦ varA_ne_zero j) i

@[simp]
theorem varAExt_ne_zero (k : ℤ) : varAExt K N k ≠ 0 :=
  varAFin_ne_zero _

@[simp]
theorem varLambda_ne_zero (l : ℤ) : varLambda K N l ≠ 0 :=
  gammaSeq_ne_zero varC_ne_zero l

@[simp]
theorem prod_varAFin : (∏ i : Fin (2 * N + 1), varAFin K N i) = varQ K N := by
  rw [Fin.prod_univ_succ, varAFin_zero, varA0]
  simp only [varAFin_succ]
  exact div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ varA_ne_zero i)

theorem varAExt_add_period (k : ℤ) :
    varAExt K N (k + (2 * (N : ℤ) + 1)) = varAExt K N k := by
  simp [varAExt]

theorem varAExt_sub_period (k : ℤ) :
    varAExt K N (k - (2 * (N : ℤ) + 1)) = varAExt K N k := by
  simp [varAExt]

theorem varAExt_natCast {m : ℕ} (hm : m < 2 * N + 1) :
    varAExt K N (m : ℤ) = varAFin K N ⟨m, hm⟩ := by
  have hm' : (m : ℤ) % (2 * (N : ℤ) + 1) = m :=
    Int.emod_eq_of_lt (Int.natCast_nonneg m) (by omega)
  simp [varAExt, hm']

end RatFuncCoordinates

section AppendixCubes

variable {K : Type*} [Field K]

/-- Six face equations $(\mathcal{A}, \mathcal{A}', \mathcal{B}, \mathcal{B}', \mathcal{C},
\mathcal{C}')$ on an 8-vertex cube $(U, \overline{U}, \widetilde{U}, \widetilde{\overline{U}},
V, \overline{V}, \widetilde{V}, \widetilde{\overline{V}})$. -/
@[ext]
structure CubeFaceEqs (K : Type*) where
  /-- Bottom face equation $\mathcal{A}$. -/
  faceA : Prop
  /-- Top face equation $\mathcal{A}'$. -/
  faceAA : Prop
  /-- Left face equation $\mathcal{B}$. -/
  faceB : Prop
  /-- Right face equation $\mathcal{B}'$. -/
  faceBB : Prop
  /-- Front face equation $\mathcal{C}$. -/
  faceC : Prop
  /-- Back face equation $\mathcal{C}'$. -/
  faceCC : Prop

/-- Even-parity cube $C^{(e)}_{l,m}$ for $(l + m)$ even. -/
def evenCube (α β : ℤ → K) (γ δ : K) (U V : ℤ → ℤ → K) (l m : ℤ) : CubeFaceEqs K where
  faceA :=
    U (l + 1) (m + 1) / U l m + γ ^ 4 * U l (m + 1) / U (l + 1) m + α l * β m * γ = 0
  faceAA :=
    V (l + 1) (m + 1) / V l m + δ ^ 4 * V l (m + 1) / V (l + 1) m + α l * β m * δ = 0
  faceB :=
    U l (m + 1) / V l m = V l (m + 1) / U l m
  faceBB :=
    U (l + 1) (m + 1) / V (l + 1) m =
      (γ ^ 4 / δ ^ 4) *
        (V (l + 1) (m + 1) / U (l + 1) m + β m * δ ^ 4 * (γ - δ) / (γ * δ) ^ (l - 2 * m))
  faceC :=
    U l m / V (l + 1) m =
      (γ ^ 3 / δ ^ 3) *
        (V l m / U (l + 1) m - δ ^ 3 * (γ - δ) / (α l * (γ * δ) ^ (l - 2 * m)))
  faceCC :=
    U l (m + 1) / V (l + 1) (m + 1) =
      (γ / δ) *
        (U (l + 1) (m + 1) / V l (m + 1) +
          γ * (γ - δ) / (α l * (γ * δ) ^ (l - 2 * m - 3)))⁻¹

/-- Odd-parity cube $C^{(o)}_{l,m}$ for $(l + m)$ odd. -/
def oddCube (α β : ℤ → K) (γ δ : K) (U V : ℤ → ℤ → K) (l m : ℤ) : CubeFaceEqs K where
  faceA :=
    U (l + 1) (m + 1) / U l m + U l (m + 1) / (γ ^ 4 * U (l + 1) m) + α l * β m / γ = 0
  faceAA :=
    V (l + 1) (m + 1) / V l m + V l (m + 1) / (δ ^ 4 * V (l + 1) m) + α l * β m / δ = 0
  faceB :=
    U l (m + 1) / V l m =
      (γ ^ 4 / δ ^ 4) *
        (V l (m + 1) / U l m + β m * δ ^ 4 * (γ - δ) / (γ * δ) ^ (l - 2 * m - 1))
  faceBB :=
    U (l + 1) (m + 1) / V (l + 1) m = V (l + 1) (m + 1) / U (l + 1) m
  faceC :=
    U l m / V (l + 1) m =
      (γ / δ) *
        (U (l + 1) m / V l m + γ * (γ - δ) / (α l * (γ * δ) ^ (l - 2 * m - 1)))⁻¹
  faceCC :=
    U l (m + 1) / V (l + 1) (m + 1) =
      (γ ^ 3 / δ ^ 3) *
        (V l (m + 1) / U (l + 1) (m + 1) -
          δ ^ 3 * (γ - δ) / (α l * (γ * δ) ^ (l - 2 * m - 2)))

/-- Tetrahedron identities for the even cube $C^{(e)}_{l,m}$. -/
def evenCubeTetrahedron (α β : ℤ → K) (γ δ : K) (U V : ℤ → ℤ → K) (l m : ℤ) : Prop :=
  U (l + 1) m * U l (m + 1) -
      (α l * (γ * δ) ^ (l - 2 * m - 3) / (δ * (γ - δ))) *
        (U (l + 1) m * V (l + 1) (m + 1) + γ ^ 3 * δ * U l (m + 1) * V l m +
          α l * β m * δ * U (l + 1) m * V l m) = 0 ∧
  V (l + 1) m * V l (m + 1) +
      (α l * (γ * δ) ^ (l - 2 * m - 3) / (γ * (γ - δ))) *
        (U (l + 1) (m + 1) * V (l + 1) m + γ * δ ^ 3 * U l m * V l (m + 1) +
          α l * β m * γ * U l m * V (l + 1) m) = 0

/-- Tetrahedron identities for the odd cube $C^{(o)}_{l,m}$. -/
def oddCubeTetrahedron (α β : ℤ → K) (γ δ : K) (U V : ℤ → ℤ → K) (l m : ℤ) : Prop :=
  V l m * V (l + 1) (m + 1) +
      (α l * (γ * δ) ^ (l - 2 * m - 2) / (γ ^ 3 * (γ - δ))) *
        (U l (m + 1) * V l m + γ ^ 3 * δ * U (l + 1) m * V (l + 1) (m + 1) +
          α l * β m * γ ^ 3 * U (l + 1) m * V l m) = 0 ∧
  U l m * U (l + 1) (m + 1) -
      (α l * (γ * δ) ^ (l - 2 * m - 2) / (δ ^ 3 * (γ - δ))) *
        (U l m * V l (m + 1) + γ * δ ^ 3 * U (l + 1) (m + 1) * V (l + 1) m +
          α l * β m * δ ^ 3 * U l m * V (l + 1) m) = 0

end AppendixCubes

section AppendixPairs

variable {K : Type*} [Field K]

/-- Alternating parameter $\lambda(l)$ equal to $\lambda_0$ when $l$ is even and $\lambda_0^{-1}$
when $l$ is odd. -/
def altLambda (lam₀ : K) (l : ℤ) : K :=
  if Even l then lam₀ else lam₀⁻¹

theorem altLambda_def (lam₀ : K) (l : ℤ) :
    altLambda lam₀ l = if Even l then lam₀ else lam₀⁻¹ := rfl

@[simp, grind =]
theorem altLambda_zero (lam₀ : K) : altLambda lam₀ 0 = lam₀ := by
  simp [altLambda]

@[simp, grind =]
theorem altLambda_one (l : ℤ) : altLambda (1 : K) l = 1 := by
  simp [altLambda]

@[simp, grind =]
theorem altLambda_neg (lam₀ : K) (l : ℤ) : altLambda lam₀ (-l) = altLambda lam₀ l := by
  simp [altLambda]

@[simp, grind =]
theorem altLambda_add_one (lam₀ : K) (l : ℤ) :
    altLambda lam₀ (l + 1) = (altLambda lam₀ l)⁻¹ := by
  by_cases h : Even l <;> simp [altLambda, h]

@[simp, grind =]
theorem altLambda_sub_one (lam₀ : K) (l : ℤ) :
    altLambda lam₀ (l - 1) = (altLambda lam₀ l)⁻¹ := by
  by_cases h : Even l <;> simp [altLambda, h]

@[simp, grind =]
theorem altLambda_add_two (lam₀ : K) (l : ℤ) :
    altLambda lam₀ (l + 2) = altLambda lam₀ l := by
  have h : Even (l + 2) ↔ Even l := by simp
  simp [altLambda, h]

theorem altLambda_ne_zero {lam₀ : K} (hlam : lam₀ ≠ 0) (l : ℤ) : altLambda lam₀ l ≠ 0 := by
  by_cases h : Even l <;> simp [altLambda, h, hlam]

/-- Coupled lattice P$\Delta$E system of type $(n, L)$ consisting of lattice modified KdV
equations on pairs $i < j \in \{1, \dots, n\}$ and Boll $D_4$ ($H^6$) equations on pairs
$(0, k)$ for $k \in \{1, \dots, n\}$. -/
def NLSystemEqs (n : ℕ) (U : (Fin n → ℤ) → ℤ → K) (α : Fin n → ℤ → K)
    (κ : ℤ → K) (lam₀ : K) : Prop :=
  (∀ (l : Fin n → ℤ) (l₀ : ℤ) (i j : Fin n), i < j →
    altLambda lam₀ (l₀ + ∑ m, l m) ^ 2 *
        (U (Function.update (Function.update l i (l i + 1)) j (l j + 1)) l₀ / U l l₀) =
      (α i (l i) * U (Function.update l i (l i + 1)) l₀ -
        α j (l j) * U (Function.update l j (l j + 1)) l₀) /
      (α j (l j) * U (Function.update l i (l i + 1)) l₀ -
        α i (l i) * U (Function.update l j (l j + 1)) l₀)) ∧
  (∀ (l : Fin n → ℤ) (l₀ : ℤ) (k : Fin n),
    U (Function.update l k (l k + 1)) (l₀ + 1) / U l l₀ +
      altLambda lam₀ (l₀ + ∑ m, l m) ^ 4 *
        (U l (l₀ + 1) / U (Function.update l k (l k + 1)) l₀) +
      α k (l k) * κ l₀ * altLambda lam₀ (l₀ + ∑ m, l m) = 0)

/-- An $(n, L)$-pair ($L \ge 1$): solution of `NLSystemEqs` with shift periodicity
$U(l_1 + 1, \dots, l_n + 1, l_0 + L) = U(l_1, \dots, l_n, l_0)$. -/
def NLPairCond (n L : ℕ) (U : (Fin n → ℤ) → ℤ → K) (α : Fin n → ℤ → K)
    (κ : ℤ → K) (lam₀ : K) : Prop :=
  NLSystemEqs n U α κ lam₀ ∧
  ∀ (l : Fin n → ℤ) (l₀ : ℤ), U (fun i ↦ l i + 1) (l₀ + L) = U l l₀

/-- An $(n, 0)$-pair with gauge function $G$: solution of `NLSystemEqs` such that
$U = G \cdot \omega$ for a shift-periodic function $\omega$. -/
def NZeroPairCond (n : ℕ) (U : (Fin n → ℤ) → ℤ → K) (α : Fin n → ℤ → K)
    (κ : ℤ → K) (lam₀ : K) (G : (Fin n → ℤ) → ℤ → K) : Prop :=
  NLSystemEqs n U α κ lam₀ ∧
  ∃ ω : (Fin n → ℤ) → ℤ → K,
    (∀ (l : Fin n → ℤ) (l₀ : ℤ), U l l₀ = G l l₀ * ω l l₀) ∧
    (∀ (l : Fin n → ℤ) (l₀ : ℤ), ω (fun i ↦ l i + 1) l₀ = ω l l₀)

/-- A $(1, L)$-pair: solution $U(l_1, l_0)$ of the Boll $D_4$ ($H^6$) equation satisfying
$U(l_1 + 1, l_0 + L) = U(l_1, l_0)$. -/
def OneLPairCond (L : ℕ) (U : ℤ → ℤ → K) (α₁ κ : ℤ → K) (lam₀ : K) : Prop :=
  (∀ l₁ l₀ : ℤ,
    U (l₁ + 1) (l₀ + 1) / U l₁ l₀ +
      altLambda lam₀ (l₀ + l₁) ^ 4 * (U l₁ (l₀ + 1) / U (l₁ + 1) l₀) +
      α₁ l₁ * κ l₀ * altLambda lam₀ (l₀ + l₁) = 0) ∧
  (∀ l₁ l₀ : ℤ, U (l₁ + 1) (l₀ + L) = U l₁ l₀)

/-- Lax state for the $(n, L)$-pair linear problem consisting of parameters
$(\alpha^{(1)}, \dots, \alpha^{(n)}, \kappa, \lambda_0)$, spectral parameter $\mu$, and field
$U(l_1, \dots, l_n, l_0)$. -/
@[ext]
structure LaxState (K : Type*) (n : ℕ) where
  /-- Directional parameter sequences $\alpha^{(1)}, \dots, \alpha^{(n)}$. -/
  α : Fin n → ℤ → K
  /-- Base lattice parameter sequence $\kappa$. -/
  κ : ℤ → K
  /-- Alternating parameter base $\lambda_0$. -/
  lam₀ : K
  /-- Spectral parameter $\mu$. -/
  μ : K
  /-- Lattice field $U(l_1, \dots, l_n, l_0)$. -/
  U : (Fin n → ℤ) → ℤ → K

end AppendixPairs

end Papers.arxiv_2312_16431
