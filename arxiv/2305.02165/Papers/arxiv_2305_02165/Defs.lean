module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haihao Lu, Jinwen Yang, "On a Unified and
   Simplified Proof for the Ergodic Convergence Rates of PPM, PDHG and ADMM", arXiv:2305.02165,
   https://arxiv.org/abs/2305.02165v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.PrimalDual.MetricSeminorm
public import PaperLib.Optimization.PrimalDual.SaddleSubdiff

/-!
# Problem Formulations and Splitting Iteration Definitions (`arXiv:2305.02165`)

Defines the generic degenerate-metric proximal inclusion, the Proximal Point Method (PPM),
the Primal--Dual Hybrid Gradient method (PDHG), the Alternating Direction Method of Multipliers
(ADMM), linearized update schemes (including gradient descent and linearized PDHG), the
gap-approximation assumption, and inexact proximal iterations on real inner product spaces.

## Main declarations

- `Papers.arxiv_2305_02165.IsGenericProxIter`: generic degenerate-metric inclusion
  `P (z k - z (k + 1)) ∈ F (z (k + 1))`.
- `Papers.arxiv_2305_02165.IsPpmIter`, `Papers.arxiv_2305_02165.isPpmIter_iff_argmax`:
  Proximal Point Method (Algorithm 1) for convex--concave minimax problems.
- `Papers.arxiv_2305_02165.pdhgLag`, `Papers.arxiv_2305_02165.pdhgLagReal`,
  `Papers.arxiv_2305_02165.IsPdhgIter`, `Papers.arxiv_2305_02165.IsPdhgIterReal`:
  Primal--Dual Hybrid Gradient Lagrangian and iteration (Algorithm 2).
- `Papers.arxiv_2305_02165.admmLag`, `Papers.arxiv_2305_02165.admmLagReal`,
  `Papers.arxiv_2305_02165.admmSaddleSubdiff`,
  `Papers.arxiv_2305_02165.IsAdmmIter`, `Papers.arxiv_2305_02165.IsAdmmIterReal`:
  three-block ADMM Lagrangian, saddle subdifferential, and iteration (Algorithm 3).
- `Papers.arxiv_2305_02165.IsLinearizedUpdate`,
  `Papers.arxiv_2305_02165.IsLinearizedSetUpdate`,
  `Papers.arxiv_2305_02165.SatisfiesGapApprox`,
  `Papers.arxiv_2305_02165.IsGradientDescentIter`,
  `Papers.arxiv_2305_02165.IsLinearizedPdhgIter`:
  linearized update schemes (Algorithm 4) and gap-approximation assumption (Assumption 1).
- `Papers.arxiv_2305_02165.IsInexactProxIter`: inexact degenerate-metric proximal inclusion.

## Source correspondence

Compiled source: `average_rate.tex` (`arXiv:2305.02165`).

- `\label{eq:minimax-ppm}`, `\label{alg:ppm}`: `IsPpmIter`, `isPpmIter_iff_argmax`.
- `\label{eq:minimax-pdhg}`, `\label{alg:pdhg}`: `pdhgLag`, `pdhgLagReal`, `IsPdhgIter`,
  `IsPdhgIterReal`.
- `\label{eq:problem-admm}`, `\label{alg:admm}`: `admmLag`,
  `admmLagReal`, `admmSaddleSubdiff`, `IsAdmmIter`, `IsAdmmIterReal`.
- `\label{eq:generic}`: `IsGenericProxIter`.
- `\label{eq:update-linear}`, `\label{ass:gap}`: `IsLinearizedUpdate`,
  `IsLinearizedSetUpdate`, `SatisfiesGapApprox`, `IsGradientDescentIter`, `IsLinearizedPdhgIter`.
- `\label{eq:inexact}`: `IsInexactProxIter`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology PaperLib
open scoped InnerProductSpace

namespace Matrix
export PaperLib.Optimization
  (rectToEuclideanCLM norm_rectToEuclideanCLM inner_rectToEuclideanCLM_eq_transpose)
end Matrix

namespace Papers.arxiv_2305_02165

/-! ### Generic Proximal Inclusion and PPM -/

section GenericAndPpm

/-- Generic degenerate-metric proximal inclusion `P (z k - z (k + 1)) ∈ F (z (k + 1))` for all
`k : ℕ`. -/
def IsGenericProxIter {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : H →L[ℝ] H) (F : H → Set H) (z : ℕ → H) : Prop :=
  ∀ k : ℕ, P (z k - z (k + 1)) ∈ F (z (k + 1))

/-- Definitional unfolding of `IsGenericProxIter`. -/
theorem isGenericProxIter_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : H →L[ℝ] H) (F : H → Set H) (z : ℕ → H) :
    IsGenericProxIter P F z = ∀ k : ℕ, P (z k - z (k + 1)) ∈ F (z (k + 1)) :=
  rfl

/-- Equivalence characterization of `IsGenericProxIter`. -/
@[simp]
theorem isGenericProxIter_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P : H →L[ℝ] H} {F : H → Set H} {z : ℕ → H} :
    IsGenericProxIter P F z ↔ ∀ k : ℕ, P (z k - z (k + 1)) ∈ F (z (k + 1)) :=
  Iff.rfl

/-- Proximal Point Method (PPM) iteration with step size `η` for a minimax objective
`L : X → Λ → ℝ`: at each step `k`, `x_{k+1}` minimizes
`x ↦ L x λ_{k+1} + (1 / (2 η)) ‖x - x_k‖^2` and `λ_{k+1}` maximizes
`λ ↦ L x_{k+1} λ - (1 / (2 η)) ‖λ - λ_k‖^2` (written equivalently as minimizing `-L + quad`). -/
def IsPpmIter {X Λ : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Λ]
    (L : X → Λ → ℝ) (η : ℝ) (z : ℕ → WithLp 2 (X × Λ)) : Prop :=
  ∀ k : ℕ,
    IsMinOn (fun x ↦ L x (z (k + 1)).ofLp.2 + (1 / (2 * η)) * ‖x - (z k).ofLp.1‖ ^ 2)
      Set.univ (z (k + 1)).ofLp.1 ∧
    IsMinOn (fun lam ↦ -L (z (k + 1)).ofLp.1 lam + (1 / (2 * η)) * ‖lam - (z k).ofLp.2‖ ^ 2)
      Set.univ (z (k + 1)).ofLp.2

/-- Definitional unfolding of `IsPpmIter`. -/
theorem isPpmIter_def {X Λ : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Λ]
    (L : X → Λ → ℝ) (η : ℝ) (z : ℕ → WithLp 2 (X × Λ)) :
    IsPpmIter L η z =
      (∀ k : ℕ,
        IsMinOn (fun x ↦ L x (z (k + 1)).ofLp.2 + (1 / (2 * η)) * ‖x - (z k).ofLp.1‖ ^ 2)
          Set.univ (z (k + 1)).ofLp.1 ∧
        IsMinOn (fun lam ↦ -L (z (k + 1)).ofLp.1 lam + (1 / (2 * η)) * ‖lam - (z k).ofLp.2‖ ^ 2)
          Set.univ (z (k + 1)).ofLp.2) :=
  rfl

/-- Equivalence characterization of `IsPpmIter`. -/
@[simp]
theorem isPpmIter_iff {X Λ : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Λ]
    {L : X → Λ → ℝ} {η : ℝ} {z : ℕ → WithLp 2 (X × Λ)} :
    IsPpmIter L η z ↔
      ∀ k : ℕ,
        IsMinOn (fun x ↦ L x (z (k + 1)).ofLp.2 + (1 / (2 * η)) * ‖x - (z k).ofLp.1‖ ^ 2)
          Set.univ (z (k + 1)).ofLp.1 ∧
        IsMinOn (fun lam ↦ -L (z (k + 1)).ofLp.1 lam + (1 / (2 * η)) * ‖lam - (z k).ofLp.2‖ ^ 2)
          Set.univ (z (k + 1)).ofLp.2 :=
  Iff.rfl

/-- Dual maximization form of `IsPpmIter`: minimizing `-L x_{k+1} λ + (1 / (2 η)) ‖λ - λ_k‖^2`
is equivalent to maximizing `L x_{k+1} λ - (1 / (2 η)) ‖λ - λ_k‖^2`. -/
theorem isPpmIter_iff_argmax {X Λ : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Λ]
    {L : X → Λ → ℝ} {η : ℝ} {z : ℕ → WithLp 2 (X × Λ)} :
    IsPpmIter L η z ↔
      ∀ k : ℕ,
        IsMinOn (fun x ↦ L x (z (k + 1)).ofLp.2 + (1 / (2 * η)) * ‖x - (z k).ofLp.1‖ ^ 2)
          Set.univ (z (k + 1)).ofLp.1 ∧
        IsMaxOn (fun lam ↦ L (z (k + 1)).ofLp.1 lam - (1 / (2 * η)) * ‖lam - (z k).ofLp.2‖ ^ 2)
          Set.univ (z (k + 1)).ofLp.2 := by
  simp only [isPpmIter_iff, isMinOn_univ_iff, isMaxOn_univ_iff]
  refine forall_congr' fun k ↦ and_congr_right fun _ ↦ forall_congr' fun lam ↦ ?_
  constructor <;> intro h <;> linarith

end GenericAndPpm

/-! ### Primal--Dual Hybrid Gradient (PDHG) -/

section Pdhg

variable {X Λ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ]

/-- Extended-real PDHG saddle Lagrangian `L(x, λ) = f(x) - ⟪λ, A x⟫_ℝ - g*(λ)`. -/
noncomputable def pdhgLag (f : X → EReal) (A : X →L[ℝ] Λ) (gConj : Λ → EReal)
    (x : X) (lam : Λ) : EReal :=
  Optimization.erealSaddleLag f (fun x' lam' ↦ -⟪lam', A x'⟫_ℝ) gConj x lam

/-- Definitional unfolding of `pdhgLag`. -/
theorem pdhgLag_def (f : X → EReal) (A : X →L[ℝ] Λ) (gConj : Λ → EReal)
    (x : X) (lam : Λ) :
    pdhgLag f A gConj x lam =
      Optimization.erealSaddleLag f (fun x' lam' ↦ -⟪lam', A x'⟫_ℝ) gConj x lam :=
  rfl

/-- Real-valued PDHG saddle Lagrangian `L(x, λ) = f(x) - ⟪λ, A x⟫_ℝ - g*(λ)`. -/
noncomputable def pdhgLagReal (f : X → ℝ) (A : X →L[ℝ] Λ) (gConj : Λ → ℝ)
    (x : X) (lam : Λ) : ℝ :=
  f x - ⟪lam, A x⟫_ℝ - gConj lam

/-- Definitional unfolding of `pdhgLagReal`. -/
theorem pdhgLagReal_def (f : X → ℝ) (A : X →L[ℝ] Λ) (gConj : Λ → ℝ)
    (x : X) (lam : Λ) :
    pdhgLagReal f A gConj x lam = f x - ⟪lam, A x⟫_ℝ - gConj lam :=
  rfl

/-- Coercion compatibility between `pdhgLag` and `pdhgLagReal`. -/
@[simp]
theorem pdhgLag_coe_eq_pdhgLagReal (f : X → ℝ) (A : X →L[ℝ] Λ) (gConj : Λ → ℝ)
    (x : X) (lam : Λ) :
    pdhgLag (fun x' ↦ (f x' : EReal)) A (fun lam' ↦ (gConj lam' : EReal)) x lam =
      ((pdhgLagReal f A gConj x lam : ℝ) : EReal) := by
  rw [pdhgLag_def, Optimization.erealSaddleLag_coe, pdhgLagReal_def]
  ring_nf

/-- Extended-real Primal--Dual Hybrid Gradient (PDHG) iteration with step size `η`. -/
def IsPdhgIter (f : X → EReal) (gConj : Λ → EReal) (A : X →L[ℝ] Λ) (A_adj : Λ →L[ℝ] X)
    (η : ℝ) (z : ℕ → WithLp 2 (X × Λ)) : Prop :=
  ∀ k : ℕ,
    IsMinOn (fun x ↦ f x +
      ((-⟪A_adj (z k).ofLp.2, x - (z k).ofLp.1⟫_ℝ +
        (1 / (2 * η)) * ‖x - (z k).ofLp.1‖ ^ 2 : ℝ) : EReal))
      Set.univ (z (k + 1)).ofLp.1 ∧
    IsMinOn (fun lam ↦ gConj lam +
      ((⟪A ((2 : ℝ) • (z (k + 1)).ofLp.1 - (z k).ofLp.1), lam - (z k).ofLp.2⟫_ℝ +
        (1 / (2 * η)) * ‖lam - (z k).ofLp.2‖ ^ 2 : ℝ) : EReal))
      Set.univ (z (k + 1)).ofLp.2

/-- Definitional unfolding of `IsPdhgIter`. -/
theorem isPdhgIter_def (f : X → EReal) (gConj : Λ → EReal) (A : X →L[ℝ] Λ) (A_adj : Λ →L[ℝ] X)
    (η : ℝ) (z : ℕ → WithLp 2 (X × Λ)) :
    IsPdhgIter f gConj A A_adj η z =
      (∀ k : ℕ,
        IsMinOn (fun x ↦ f x +
          ((-⟪A_adj (z k).ofLp.2, x - (z k).ofLp.1⟫_ℝ +
            (1 / (2 * η)) * ‖x - (z k).ofLp.1‖ ^ 2 : ℝ) : EReal))
          Set.univ (z (k + 1)).ofLp.1 ∧
        IsMinOn (fun lam ↦ gConj lam +
          ((⟪A ((2 : ℝ) • (z (k + 1)).ofLp.1 - (z k).ofLp.1), lam - (z k).ofLp.2⟫_ℝ +
            (1 / (2 * η)) * ‖lam - (z k).ofLp.2‖ ^ 2 : ℝ) : EReal))
          Set.univ (z (k + 1)).ofLp.2) :=
  rfl

/-- Equivalence characterization of `IsPdhgIter`. -/
@[simp]
theorem isPdhgIter_iff {f : X → EReal} {gConj : Λ → EReal} {A : X →L[ℝ] Λ} {A_adj : Λ →L[ℝ] X}
    {η : ℝ} {z : ℕ → WithLp 2 (X × Λ)} :
    IsPdhgIter f gConj A A_adj η z ↔
      ∀ k : ℕ,
        IsMinOn (fun x ↦ f x +
          ((-⟪A_adj (z k).ofLp.2, x - (z k).ofLp.1⟫_ℝ +
            (1 / (2 * η)) * ‖x - (z k).ofLp.1‖ ^ 2 : ℝ) : EReal))
          Set.univ (z (k + 1)).ofLp.1 ∧
        IsMinOn (fun lam ↦ gConj lam +
          ((⟪A ((2 : ℝ) • (z (k + 1)).ofLp.1 - (z k).ofLp.1), lam - (z k).ofLp.2⟫_ℝ +
            (1 / (2 * η)) * ‖lam - (z k).ofLp.2‖ ^ 2 : ℝ) : EReal))
          Set.univ (z (k + 1)).ofLp.2 :=
  Iff.rfl

/-- Real-valued Primal--Dual Hybrid Gradient (PDHG) iteration with step size `η`. -/
def IsPdhgIterReal (f : X → ℝ) (gConj : Λ → ℝ) (A : X →L[ℝ] Λ) (A_adj : Λ →L[ℝ] X)
    (η : ℝ) (z : ℕ → WithLp 2 (X × Λ)) : Prop :=
  ∀ k : ℕ,
    IsMinOn (fun x ↦ f x - ⟪A_adj (z k).ofLp.2, x - (z k).ofLp.1⟫_ℝ +
      (1 / (2 * η)) * ‖x - (z k).ofLp.1‖ ^ 2)
      Set.univ (z (k + 1)).ofLp.1 ∧
    IsMinOn (fun lam ↦ gConj lam +
      ⟪A ((2 : ℝ) • (z (k + 1)).ofLp.1 - (z k).ofLp.1), lam - (z k).ofLp.2⟫_ℝ +
      (1 / (2 * η)) * ‖lam - (z k).ofLp.2‖ ^ 2)
      Set.univ (z (k + 1)).ofLp.2

/-- Definitional unfolding of `IsPdhgIterReal`. -/
theorem isPdhgIterReal_def (f : X → ℝ) (gConj : Λ → ℝ) (A : X →L[ℝ] Λ) (A_adj : Λ →L[ℝ] X)
    (η : ℝ) (z : ℕ → WithLp 2 (X × Λ)) :
    IsPdhgIterReal f gConj A A_adj η z =
      (∀ k : ℕ,
        IsMinOn (fun x ↦ f x - ⟪A_adj (z k).ofLp.2, x - (z k).ofLp.1⟫_ℝ +
          (1 / (2 * η)) * ‖x - (z k).ofLp.1‖ ^ 2)
          Set.univ (z (k + 1)).ofLp.1 ∧
        IsMinOn (fun lam ↦ gConj lam +
          ⟪A ((2 : ℝ) • (z (k + 1)).ofLp.1 - (z k).ofLp.1), lam - (z k).ofLp.2⟫_ℝ +
          (1 / (2 * η)) * ‖lam - (z k).ofLp.2‖ ^ 2)
          Set.univ (z (k + 1)).ofLp.2) :=
  rfl

/-- Equivalence characterization of `IsPdhgIterReal`. -/
@[simp]
theorem isPdhgIterReal_iff {f : X → ℝ} {gConj : Λ → ℝ} {A : X →L[ℝ] Λ} {A_adj : Λ →L[ℝ] X}
    {η : ℝ} {z : ℕ → WithLp 2 (X × Λ)} :
    IsPdhgIterReal f gConj A A_adj η z ↔
      ∀ k : ℕ,
        IsMinOn (fun x ↦ f x - ⟪A_adj (z k).ofLp.2, x - (z k).ofLp.1⟫_ℝ +
          (1 / (2 * η)) * ‖x - (z k).ofLp.1‖ ^ 2)
          Set.univ (z (k + 1)).ofLp.1 ∧
        IsMinOn (fun lam ↦ gConj lam +
          ⟪A ((2 : ℝ) • (z (k + 1)).ofLp.1 - (z k).ofLp.1), lam - (z k).ofLp.2⟫_ℝ +
          (1 / (2 * η)) * ‖lam - (z k).ofLp.2‖ ^ 2)
          Set.univ (z (k + 1)).ofLp.2 :=
  Iff.rfl

/-- Equivalence between `IsPdhgIterReal` and `IsPdhgIter` on coerced real functions. -/
theorem isPdhgIterReal_iff_isPdhgIter_coe (f : X → ℝ) (gConj : Λ → ℝ) (A : X →L[ℝ] Λ)
    (A_adj : Λ →L[ℝ] X) (η : ℝ) (z : ℕ → WithLp 2 (X × Λ)) :
    IsPdhgIterReal f gConj A A_adj η z ↔
      IsPdhgIter (fun x ↦ (f x : EReal)) (fun lam ↦ (gConj lam : EReal)) A A_adj η z := by
  simp only [isPdhgIterReal_iff, isPdhgIter_iff, isMinOn_univ_iff, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  refine forall_congr' fun k ↦ and_congr ?_ ?_
  · refine forall_congr' fun x ↦ ?_
    ring_nf
  · refine forall_congr' fun lam ↦ ?_
    ring_nf

end Pdhg

/-! ### Alternating Direction Method of Multipliers (ADMM) -/

section Admm

variable {X Y Λ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ]

/-- Extended-real three-block ADMM Lagrangian
`L(y, x, λ) = f(x) + g(y) - ⟪λ, A x + B y - b⟫_ℝ`. -/
noncomputable def admmLag (f : X → EReal) (g : Y → EReal) (A : X →L[ℝ] Λ) (B : Y →L[ℝ] Λ)
    (b : Λ) (y : Y) (x : X) (lam : Λ) : EReal :=
  f x + g y - (⟪lam, A x + B y - b⟫_ℝ : EReal)

/-- Definitional unfolding of `admmLag`. -/
theorem admmLag_def (f : X → EReal) (g : Y → EReal) (A : X →L[ℝ] Λ) (B : Y →L[ℝ] Λ)
    (b : Λ) (y : Y) (x : X) (lam : Λ) :
    admmLag f g A B b y x lam = f x + g y - (⟪lam, A x + B y - b⟫_ℝ : EReal) :=
  rfl

/-- Real-valued three-block ADMM Lagrangian
`L(y, x, λ) = f(x) + g(y) - ⟪λ, A x + B y - b⟫_ℝ`. -/
noncomputable def admmLagReal (f : X → ℝ) (g : Y → ℝ) (A : X →L[ℝ] Λ) (B : Y →L[ℝ] Λ)
    (b : Λ) (y : Y) (x : X) (lam : Λ) : ℝ :=
  f x + g y - ⟪lam, A x + B y - b⟫_ℝ

/-- Definitional unfolding of `admmLagReal`. -/
theorem admmLagReal_def (f : X → ℝ) (g : Y → ℝ) (A : X →L[ℝ] Λ) (B : Y →L[ℝ] Λ)
    (b : Λ) (y : Y) (x : X) (lam : Λ) :
    admmLagReal f g A B b y x lam = f x + g y - ⟪lam, A x + B y - b⟫_ℝ :=
  rfl

/-- Coercion compatibility between `admmLag` and `admmLagReal`. -/
@[simp]
theorem admmLag_coe_eq_admmLagReal (f : X → ℝ) (g : Y → ℝ) (A : X →L[ℝ] Λ) (B : Y →L[ℝ] Λ)
    (b : Λ) (y : Y) (x : X) (lam : Λ) :
    admmLag (fun x' ↦ (f x' : EReal)) (fun y' ↦ (g y' : EReal)) A B b y x lam =
      ((admmLagReal f g A B b y x lam : ℝ) : EReal) := by
  rw [admmLag_def, admmLagReal_def, ← EReal.coe_add, ← EReal.coe_sub]

/-- Structured saddle subdifferential `ℱ_ADMM(y, x, λ) = (∂g(y) - B* λ) × (∂f(x) - A* λ) ×
{A x + B y - b}` on `WithLp 2 (Y × WithLp 2 (X × Λ))`. -/
def admmSaddleSubdiff (f : X → EReal) (g : Y → EReal) (A : X →L[ℝ] Λ) (A_adj : Λ →L[ℝ] X)
    (B : Y →L[ℝ] Λ) (B_adj : Λ →L[ℝ] Y) (b : Λ)
    (z : WithLp 2 (Y × WithLp 2 (X × Λ))) : Set (WithLp 2 (Y × WithLp 2 (X × Λ))) :=
  {w | g z.ofLp.1 ≠ ⊥ ∧ g z.ofLp.1 ≠ ⊤ ∧ f z.ofLp.2.ofLp.1 ≠ ⊥ ∧ f z.ofLp.2.ofLp.1 ≠ ⊤ ∧
    w.ofLp.1 + B_adj z.ofLp.2.ofLp.2 ∈ TauCeti.subdifferential (innerₗ Y) g z.ofLp.1 ∧
    w.ofLp.2.ofLp.1 + A_adj z.ofLp.2.ofLp.2 ∈
      TauCeti.subdifferential (innerₗ X) f z.ofLp.2.ofLp.1 ∧
    w.ofLp.2.ofLp.2 = A z.ofLp.2.ofLp.1 + B z.ofLp.1 - b}

/-- Definitional unfolding of `admmSaddleSubdiff`. -/
theorem admmSaddleSubdiff_def (f : X → EReal) (g : Y → EReal) (A : X →L[ℝ] Λ) (A_adj : Λ →L[ℝ] X)
    (B : Y →L[ℝ] Λ) (B_adj : Λ →L[ℝ] Y) (b : Λ)
    (z : WithLp 2 (Y × WithLp 2 (X × Λ))) :
    admmSaddleSubdiff f g A A_adj B B_adj b z =
      {w | g z.ofLp.1 ≠ ⊥ ∧ g z.ofLp.1 ≠ ⊤ ∧ f z.ofLp.2.ofLp.1 ≠ ⊥ ∧ f z.ofLp.2.ofLp.1 ≠ ⊤ ∧
        w.ofLp.1 + B_adj z.ofLp.2.ofLp.2 ∈ TauCeti.subdifferential (innerₗ Y) g z.ofLp.1 ∧
        w.ofLp.2.ofLp.1 + A_adj z.ofLp.2.ofLp.2 ∈
          TauCeti.subdifferential (innerₗ X) f z.ofLp.2.ofLp.1 ∧
        w.ofLp.2.ofLp.2 = A z.ofLp.2.ofLp.1 + B z.ofLp.1 - b} :=
  rfl

/-- Membership characterization of `admmSaddleSubdiff`. -/
@[simp]
theorem mem_admmSaddleSubdiff_iff {f : X → EReal} {g : Y → EReal} {A : X →L[ℝ] Λ}
    {A_adj : Λ →L[ℝ] X} {B : Y →L[ℝ] Λ} {B_adj : Λ →L[ℝ] Y} {b : Λ}
    {z w : WithLp 2 (Y × WithLp 2 (X × Λ))} :
    w ∈ admmSaddleSubdiff f g A A_adj B B_adj b z ↔
      g z.ofLp.1 ≠ ⊥ ∧ g z.ofLp.1 ≠ ⊤ ∧ f z.ofLp.2.ofLp.1 ≠ ⊥ ∧ f z.ofLp.2.ofLp.1 ≠ ⊤ ∧
      w.ofLp.1 + B_adj z.ofLp.2.ofLp.2 ∈ TauCeti.subdifferential (innerₗ Y) g z.ofLp.1 ∧
      w.ofLp.2.ofLp.1 + A_adj z.ofLp.2.ofLp.2 ∈
        TauCeti.subdifferential (innerₗ X) f z.ofLp.2.ofLp.1 ∧
      w.ofLp.2.ofLp.2 = A z.ofLp.2.ofLp.1 + B z.ofLp.1 - b :=
  Iff.rfl

/-- Extended-real Alternating Direction Method of Multipliers (ADMM) iteration with penalty
parameter `η`, ordered as `z_k = (y_k, x_k, λ_k)`. -/
def IsAdmmIter (f : X → EReal) (g : Y → EReal) (A : X →L[ℝ] Λ) (A_adj : Λ →L[ℝ] X)
    (B : Y →L[ℝ] Λ) (B_adj : Λ →L[ℝ] Y) (b : Λ) (η : ℝ)
    (z : ℕ → WithLp 2 (Y × WithLp 2 (X × Λ))) : Prop :=
  ∀ k : ℕ,
    IsMinOn (fun y ↦ g y +
      ((-⟪B_adj (z k).ofLp.2.ofLp.2, y⟫_ℝ +
        (η / 2) * ‖A (z k).ofLp.2.ofLp.1 + B y - b‖ ^ 2 : ℝ) : EReal))
      Set.univ (z (k + 1)).ofLp.1 ∧
    (z (k + 1)).ofLp.2.ofLp.2 =
      (z k).ofLp.2.ofLp.2 - η • (A (z k).ofLp.2.ofLp.1 + B (z (k + 1)).ofLp.1 - b) ∧
    IsMinOn (fun x ↦ f x +
      ((-⟪A_adj (z (k + 1)).ofLp.2.ofLp.2, x⟫_ℝ +
        (η / 2) * ‖A x + B (z (k + 1)).ofLp.1 - b‖ ^ 2 : ℝ) : EReal))
      Set.univ (z (k + 1)).ofLp.2.ofLp.1

/-- Definitional unfolding of `IsAdmmIter`. -/
theorem isAdmmIter_def (f : X → EReal) (g : Y → EReal) (A : X →L[ℝ] Λ) (A_adj : Λ →L[ℝ] X)
    (B : Y →L[ℝ] Λ) (B_adj : Λ →L[ℝ] Y) (b : Λ) (η : ℝ)
    (z : ℕ → WithLp 2 (Y × WithLp 2 (X × Λ))) :
    IsAdmmIter f g A A_adj B B_adj b η z =
      (∀ k : ℕ,
        IsMinOn (fun y ↦ g y +
          ((-⟪B_adj (z k).ofLp.2.ofLp.2, y⟫_ℝ +
            (η / 2) * ‖A (z k).ofLp.2.ofLp.1 + B y - b‖ ^ 2 : ℝ) : EReal))
          Set.univ (z (k + 1)).ofLp.1 ∧
        (z (k + 1)).ofLp.2.ofLp.2 =
          (z k).ofLp.2.ofLp.2 - η • (A (z k).ofLp.2.ofLp.1 + B (z (k + 1)).ofLp.1 - b) ∧
        IsMinOn (fun x ↦ f x +
          ((-⟪A_adj (z (k + 1)).ofLp.2.ofLp.2, x⟫_ℝ +
            (η / 2) * ‖A x + B (z (k + 1)).ofLp.1 - b‖ ^ 2 : ℝ) : EReal))
          Set.univ (z (k + 1)).ofLp.2.ofLp.1) :=
  rfl

/-- Equivalence characterization of `IsAdmmIter`. -/
@[simp]
theorem isAdmmIter_iff {f : X → EReal} {g : Y → EReal} {A : X →L[ℝ] Λ} {A_adj : Λ →L[ℝ] X}
    {B : Y →L[ℝ] Λ} {B_adj : Λ →L[ℝ] Y} {b : Λ} {η : ℝ}
    {z : ℕ → WithLp 2 (Y × WithLp 2 (X × Λ))} :
    IsAdmmIter f g A A_adj B B_adj b η z ↔
      ∀ k : ℕ,
        IsMinOn (fun y ↦ g y +
          ((-⟪B_adj (z k).ofLp.2.ofLp.2, y⟫_ℝ +
            (η / 2) * ‖A (z k).ofLp.2.ofLp.1 + B y - b‖ ^ 2 : ℝ) : EReal))
          Set.univ (z (k + 1)).ofLp.1 ∧
        (z (k + 1)).ofLp.2.ofLp.2 =
          (z k).ofLp.2.ofLp.2 - η • (A (z k).ofLp.2.ofLp.1 + B (z (k + 1)).ofLp.1 - b) ∧
        IsMinOn (fun x ↦ f x +
          ((-⟪A_adj (z (k + 1)).ofLp.2.ofLp.2, x⟫_ℝ +
            (η / 2) * ‖A x + B (z (k + 1)).ofLp.1 - b‖ ^ 2 : ℝ) : EReal))
          Set.univ (z (k + 1)).ofLp.2.ofLp.1 :=
  Iff.rfl

/-- Real-valued Alternating Direction Method of Multipliers (ADMM) iteration with penalty
parameter `η`. -/
def IsAdmmIterReal (f : X → ℝ) (g : Y → ℝ) (A : X →L[ℝ] Λ) (A_adj : Λ →L[ℝ] X)
    (B : Y →L[ℝ] Λ) (B_adj : Λ →L[ℝ] Y) (b : Λ) (η : ℝ)
    (z : ℕ → WithLp 2 (Y × WithLp 2 (X × Λ))) : Prop :=
  ∀ k : ℕ,
    IsMinOn (fun y ↦ g y - ⟪B_adj (z k).ofLp.2.ofLp.2, y⟫_ℝ +
      (η / 2) * ‖A (z k).ofLp.2.ofLp.1 + B y - b‖ ^ 2)
      Set.univ (z (k + 1)).ofLp.1 ∧
    (z (k + 1)).ofLp.2.ofLp.2 =
      (z k).ofLp.2.ofLp.2 - η • (A (z k).ofLp.2.ofLp.1 + B (z (k + 1)).ofLp.1 - b) ∧
    IsMinOn (fun x ↦ f x - ⟪A_adj (z (k + 1)).ofLp.2.ofLp.2, x⟫_ℝ +
      (η / 2) * ‖A x + B (z (k + 1)).ofLp.1 - b‖ ^ 2)
      Set.univ (z (k + 1)).ofLp.2.ofLp.1

/-- Definitional unfolding of `IsAdmmIterReal`. -/
theorem isAdmmIterReal_def (f : X → ℝ) (g : Y → ℝ) (A : X →L[ℝ] Λ) (A_adj : Λ →L[ℝ] X)
    (B : Y →L[ℝ] Λ) (B_adj : Λ →L[ℝ] Y) (b : Λ) (η : ℝ)
    (z : ℕ → WithLp 2 (Y × WithLp 2 (X × Λ))) :
    IsAdmmIterReal f g A A_adj B B_adj b η z =
      (∀ k : ℕ,
        IsMinOn (fun y ↦ g y - ⟪B_adj (z k).ofLp.2.ofLp.2, y⟫_ℝ +
          (η / 2) * ‖A (z k).ofLp.2.ofLp.1 + B y - b‖ ^ 2)
          Set.univ (z (k + 1)).ofLp.1 ∧
        (z (k + 1)).ofLp.2.ofLp.2 =
          (z k).ofLp.2.ofLp.2 - η • (A (z k).ofLp.2.ofLp.1 + B (z (k + 1)).ofLp.1 - b) ∧
        IsMinOn (fun x ↦ f x - ⟪A_adj (z (k + 1)).ofLp.2.ofLp.2, x⟫_ℝ +
          (η / 2) * ‖A x + B (z (k + 1)).ofLp.1 - b‖ ^ 2)
          Set.univ (z (k + 1)).ofLp.2.ofLp.1) :=
  rfl

/-- Equivalence characterization of `IsAdmmIterReal`. -/
@[simp]
theorem isAdmmIterReal_iff {f : X → ℝ} {g : Y → ℝ} {A : X →L[ℝ] Λ} {A_adj : Λ →L[ℝ] X}
    {B : Y →L[ℝ] Λ} {B_adj : Λ →L[ℝ] Y} {b : Λ} {η : ℝ}
    {z : ℕ → WithLp 2 (Y × WithLp 2 (X × Λ))} :
    IsAdmmIterReal f g A A_adj B B_adj b η z ↔
      ∀ k : ℕ,
        IsMinOn (fun y ↦ g y - ⟪B_adj (z k).ofLp.2.ofLp.2, y⟫_ℝ +
          (η / 2) * ‖A (z k).ofLp.2.ofLp.1 + B y - b‖ ^ 2)
          Set.univ (z (k + 1)).ofLp.1 ∧
        (z (k + 1)).ofLp.2.ofLp.2 =
          (z k).ofLp.2.ofLp.2 - η • (A (z k).ofLp.2.ofLp.1 + B (z (k + 1)).ofLp.1 - b) ∧
        IsMinOn (fun x ↦ f x - ⟪A_adj (z (k + 1)).ofLp.2.ofLp.2, x⟫_ℝ +
          (η / 2) * ‖A x + B (z (k + 1)).ofLp.1 - b‖ ^ 2)
          Set.univ (z (k + 1)).ofLp.2.ofLp.1 :=
  Iff.rfl

/-- Equivalence between `IsAdmmIterReal` and `IsAdmmIter` on coerced real functions. -/
theorem isAdmmIterReal_iff_isAdmmIter_coe (f : X → ℝ) (g : Y → ℝ) (A : X →L[ℝ] Λ)
    (A_adj : Λ →L[ℝ] X) (B : Y →L[ℝ] Λ) (B_adj : Λ →L[ℝ] Y) (b : Λ) (η : ℝ)
    (z : ℕ → WithLp 2 (Y × WithLp 2 (X × Λ))) :
    IsAdmmIterReal f g A A_adj B B_adj b η z ↔
      IsAdmmIter (fun x ↦ (f x : EReal)) (fun y ↦ (g y : EReal)) A A_adj B B_adj b η z := by
  simp only [isAdmmIterReal_iff, isAdmmIter_iff, isMinOn_univ_iff, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  refine forall_congr' fun k ↦ and_congr ?_ (and_congr_right fun _ ↦ ?_)
  · refine forall_congr' fun y ↦ ?_
    ring_nf
  · refine forall_congr' fun x ↦ ?_
    ring_nf

end Admm

/-! ### Linearized and Inexact Update Schemes -/

section LinearizedAndInexact

/-- Single-valued linearized update rule `P (z k - z (k + 1)) = F (k + 1)` for all `k : ℕ`. -/
def IsLinearizedUpdate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : H →L[ℝ] H) (F : ℕ → H) (z : ℕ → H) : Prop :=
  ∀ k : ℕ, P (z k - z (k + 1)) = F (k + 1)

/-- Definitional unfolding of `IsLinearizedUpdate`. -/
theorem isLinearizedUpdate_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : H →L[ℝ] H) (F : ℕ → H) (z : ℕ → H) :
    IsLinearizedUpdate P F z = ∀ k : ℕ, P (z k - z (k + 1)) = F (k + 1) :=
  rfl

/-- Equivalence characterization of `IsLinearizedUpdate`. -/
@[simp]
theorem isLinearizedUpdate_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P : H →L[ℝ] H} {F : ℕ → H} {z : ℕ → H} :
    IsLinearizedUpdate P F z ↔ ∀ k : ℕ, P (z k - z (k + 1)) = F (k + 1) :=
  Iff.rfl

/-- Set-valued linearized update rule `P (z k - z (k + 1)) ∈ F (k + 1)` for all `k : ℕ`. -/
def IsLinearizedSetUpdate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : H →L[ℝ] H) (F : ℕ → Set H) (z : ℕ → H) : Prop :=
  ∀ k : ℕ, P (z k - z (k + 1)) ∈ F (k + 1)

/-- Definitional unfolding of `IsLinearizedSetUpdate`. -/
theorem isLinearizedSetUpdate_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : H →L[ℝ] H) (F : ℕ → Set H) (z : ℕ → H) :
    IsLinearizedSetUpdate P F z = ∀ k : ℕ, P (z k - z (k + 1)) ∈ F (k + 1) :=
  rfl

/-- Equivalence characterization of `IsLinearizedSetUpdate`. -/
@[simp]
theorem isLinearizedSetUpdate_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P : H →L[ℝ] H} {F : ℕ → Set H} {z : ℕ → H} :
    IsLinearizedSetUpdate P F z ↔ ∀ k : ℕ, P (z k - z (k + 1)) ∈ F (k + 1) :=
  Iff.rfl

/-- Any single-valued linearized update is a singleton set-valued linearized update. -/
theorem IsLinearizedUpdate.toSet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P : H →L[ℝ] H} {F : ℕ → H} {z : ℕ → H} (h : IsLinearizedUpdate P F z) :
    IsLinearizedSetUpdate P (fun k ↦ {F k}) z :=
  fun k ↦ Set.mem_singleton_iff.2 (h k)

/-- Gap-approximation condition (Assumption 1): there exists `E ⪰ 0` with `P ⪰ E` such that
`L x_{k+1} λ - L x λ_{k+1} ≤ ⟪F_{k+1}, z_{k+1} - z⟫_ℝ + (1 / 2) ‖z_k - z_{k+1}‖_E^2` for all
`k : ℕ` and `z = (x, λ)`. -/
def SatisfiesGapApprox {X Λ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ]
    (L : X → Λ → ℝ) (P E : WithLp 2 (X × Λ) →L[ℝ] WithLp 2 (X × Λ))
    (F : ℕ → WithLp 2 (X × Λ)) (z : ℕ → WithLp 2 (X × Λ)) : Prop :=
  Optimization.IsSelfAdjointPSD E ∧
  Optimization.IsSelfAdjointPSD (P - E) ∧
  ∀ k : ℕ, ∀ w : WithLp 2 (X × Λ),
    L (z (k + 1)).ofLp.1 w.ofLp.2 - L w.ofLp.1 (z (k + 1)).ofLp.2 ≤
      ⟪F (k + 1), z (k + 1) - w⟫_ℝ + (1 / 2 : ℝ) * Optimization.psdNormSq E (z k - z (k + 1))

/-- Definitional unfolding of `SatisfiesGapApprox`. -/
theorem satisfiesGapApprox_def {X Λ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ]
    (L : X → Λ → ℝ) (P E : WithLp 2 (X × Λ) →L[ℝ] WithLp 2 (X × Λ))
    (F : ℕ → WithLp 2 (X × Λ)) (z : ℕ → WithLp 2 (X × Λ)) :
    SatisfiesGapApprox L P E F z =
      (Optimization.IsSelfAdjointPSD E ∧
      Optimization.IsSelfAdjointPSD (P - E) ∧
      ∀ k : ℕ, ∀ w : WithLp 2 (X × Λ),
        L (z (k + 1)).ofLp.1 w.ofLp.2 - L w.ofLp.1 (z (k + 1)).ofLp.2 ≤
          ⟪F (k + 1), z (k + 1) - w⟫_ℝ +
            (1 / 2 : ℝ) * Optimization.psdNormSq E (z k - z (k + 1))) :=
  rfl

/-- Equivalence characterization of `SatisfiesGapApprox`. -/
@[simp]
theorem satisfiesGapApprox_iff {X Λ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ]
    {L : X → Λ → ℝ} {P E : WithLp 2 (X × Λ) →L[ℝ] WithLp 2 (X × Λ)}
    {F : ℕ → WithLp 2 (X × Λ)} {z : ℕ → WithLp 2 (X × Λ)} :
    SatisfiesGapApprox L P E F z ↔
      Optimization.IsSelfAdjointPSD E ∧
      Optimization.IsSelfAdjointPSD (P - E) ∧
      ∀ k : ℕ, ∀ w : WithLp 2 (X × Λ),
        L (z (k + 1)).ofLp.1 w.ofLp.2 - L w.ofLp.1 (z (k + 1)).ofLp.2 ≤
          ⟪F (k + 1), z (k + 1) - w⟫_ℝ +
            (1 / 2 : ℝ) * Optimization.psdNormSq E (z k - z (k + 1)) :=
  Iff.rfl

/-- Gradient descent iteration `x_{k+1} = x_k - η • grad_f x_k`. -/
def IsGradientDescentIter {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (grad_f : X → X) (η : ℝ) (x : ℕ → X) : Prop :=
  ∀ k : ℕ, x (k + 1) = x k - η • grad_f (x k)

/-- Definitional unfolding of `IsGradientDescentIter`. -/
theorem isGradientDescentIter_def {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (grad_f : X → X) (η : ℝ) (x : ℕ → X) :
    IsGradientDescentIter grad_f η x = ∀ k : ℕ, x (k + 1) = x k - η • grad_f (x k) :=
  rfl

/-- Equivalence characterization of `IsGradientDescentIter`. -/
@[simp]
theorem isGradientDescentIter_iff {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {grad_f : X → X} {η : ℝ} {x : ℕ → X} :
    IsGradientDescentIter grad_f η x ↔ ∀ k : ℕ, x (k + 1) = x k - η • grad_f (x k) :=
  Iff.rfl

/-- Linearized PDHG iteration (Algorithm 4) with step size `η`. -/
def IsLinearizedPdhgIter {X Λ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ]
    (grad_f : X → X) (grad_gConj : Λ → Λ) (A : X →L[ℝ] Λ) (A_adj : Λ →L[ℝ] X)
    (η : ℝ) (z : ℕ → WithLp 2 (X × Λ)) : Prop :=
  ∀ k : ℕ,
    (z (k + 1)).ofLp.1 = (z k).ofLp.1 - η • (grad_f (z k).ofLp.1 - A_adj (z k).ofLp.2) ∧
    (z (k + 1)).ofLp.2 =
      (z k).ofLp.2 - η • (grad_gConj (z k).ofLp.2 +
        A ((2 : ℝ) • (z (k + 1)).ofLp.1 - (z k).ofLp.1))

/-- Definitional unfolding of `IsLinearizedPdhgIter`. -/
theorem isLinearizedPdhgIter_def {X Λ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ]
    (grad_f : X → X) (grad_gConj : Λ → Λ) (A : X →L[ℝ] Λ) (A_adj : Λ →L[ℝ] X)
    (η : ℝ) (z : ℕ → WithLp 2 (X × Λ)) :
    IsLinearizedPdhgIter grad_f grad_gConj A A_adj η z =
      (∀ k : ℕ,
        (z (k + 1)).ofLp.1 = (z k).ofLp.1 - η • (grad_f (z k).ofLp.1 - A_adj (z k).ofLp.2) ∧
        (z (k + 1)).ofLp.2 =
          (z k).ofLp.2 - η • (grad_gConj (z k).ofLp.2 +
            A ((2 : ℝ) • (z (k + 1)).ofLp.1 - (z k).ofLp.1))) :=
  rfl

/-- Equivalence characterization of `IsLinearizedPdhgIter`. -/
@[simp]
theorem isLinearizedPdhgIter_iff {X Λ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ]
    {grad_f : X → X} {grad_gConj : Λ → Λ} {A : X →L[ℝ] Λ} {A_adj : Λ →L[ℝ] X}
    {η : ℝ} {z : ℕ → WithLp 2 (X × Λ)} :
    IsLinearizedPdhgIter grad_f grad_gConj A A_adj η z ↔
      ∀ k : ℕ,
        (z (k + 1)).ofLp.1 = (z k).ofLp.1 - η • (grad_f (z k).ofLp.1 - A_adj (z k).ofLp.2) ∧
        (z (k + 1)).ofLp.2 =
          (z k).ofLp.2 - η • (grad_gConj (z k).ofLp.2 +
            A ((2 : ℝ) • (z (k + 1)).ofLp.1 - (z k).ofLp.1)) :=
  Iff.rfl

/-- Inexact degenerate-metric proximal inclusion `P (z k - z (k + 1)) + eps (k + 1) ∈ F (z (k + 1))`
for all `k : ℕ`. -/
def IsInexactProxIter {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : H →L[ℝ] H) (F : H → Set H) (eps : ℕ → H) (z : ℕ → H) : Prop :=
  ∀ k : ℕ, P (z k - z (k + 1)) + eps (k + 1) ∈ F (z (k + 1))

/-- Definitional unfolding of `IsInexactProxIter`. -/
theorem isInexactProxIter_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : H →L[ℝ] H) (F : H → Set H) (eps : ℕ → H) (z : ℕ → H) :
    IsInexactProxIter P F eps z =
      ∀ k : ℕ, P (z k - z (k + 1)) + eps (k + 1) ∈ F (z (k + 1)) :=
  rfl

/-- Equivalence characterization of `IsInexactProxIter`. -/
@[simp]
theorem isInexactProxIter_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P : H →L[ℝ] H} {F : H → Set H} {eps : ℕ → H} {z : ℕ → H} :
    IsInexactProxIter P F eps z ↔
      ∀ k : ℕ, P (z k - z (k + 1)) + eps (k + 1) ∈ F (z (k + 1)) :=
  Iff.rfl

end LinearizedAndInexact

end Papers.arxiv_2305_02165
