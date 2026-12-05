module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chami Kariyapperuma, Kushani De Silva,
   "Bilingualism beyond a transitional state and its societal stability", arXiv:2306.09041
   (v1), https://arxiv.org/abs/2306.09041v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for the Bilingual Language-Competition Model (`arXiv:2306.09041v1`)

Core definitions and `@[simp]` / `_def` API for C. Kariyapperuma and K. De Silva,
*Bilingualism beyond a transitional state and its societal stability* (`arXiv:2306.09041v1`),
Sections 3–4, using Mathlib's `Convexity.StdSimplex ℝ (Fin 3)` and
`TauCeti.stdSimplexBoundary (Fin 3)` as canonical simplex carriers.
-/

public section

namespace Papers.arxiv_2306_09041

/-- Degree of vocabulary mutuality between two bilingual speakers with competency levels `c₁, c₂`
in a language, defined as $\min(c_1, c_2)$ (Eqs. (8)–(9)). -/
@[expose] def mutuality (c₁ c₂ : ℝ) : ℝ := min c₁ c₂

theorem mutuality_def (c₁ c₂ : ℝ) : mutuality c₁ c₂ = min c₁ c₂ := rfl

@[simp, grind =]
theorem mutuality_apply (c₁ c₂ : ℝ) : mutuality c₁ c₂ = min c₁ c₂ := rfl

/-- Social status $s_B = s_{M_1} x_{M_1} + s_{M_2} x_{M_2}$ of a bilingual determined by the
monolingual statuses `sM1, sM2` and degrees of vocabulary mutuality `xM1, xM2` (Eq. (10)). -/
@[expose] def bilingualStatus (sM1 sM2 xM1 xM2 : ℝ) : ℝ := sM1 * xM1 + sM2 * xM2

theorem bilingualStatus_def (sM1 sM2 xM1 xM2 : ℝ) :
    bilingualStatus sM1 sM2 xM1 xM2 = sM1 * xM1 + sM2 * xM2 := rfl

@[simp, grind =]
theorem bilingualStatus_apply (sM1 sM2 xM1 xM2 : ℝ) :
    bilingualStatus sM1 sM2 xM1 xM2 = sM1 * xM1 + sM2 * xM2 := rfl

/-- Parameter tuple for the bilingual language-competition ODE system:
scaling rate $\lambda > 0$, social statuses $s_{M_1}, s_{M_2} \in (0, 1)$ and $s_B \in (0, 1]$,
ease of attraction $\alpha \ge 1$, and ease of survival $\beta \ge 1$. -/
@[ext]
structure ModelParams where
  /-- Overall transition rate scaling factor $\lambda > 0$. -/
  rate : ℝ
  /-- Social status $s_{M_1} \in (0, 1)$ of monolingual language $M_1$. -/
  sM1 : ℝ
  /-- Social status $s_{M_2} \in (0, 1)$ of monolingual language $M_2$. -/
  sM2 : ℝ
  /-- Social status $s_B \in (0, 1]$ of the bilingual group $B$. -/
  sB : ℝ
  /-- Ease of attraction parameter $\alpha \ge 1$. -/
  alpha : ℝ
  /-- Ease of survival parameter $\beta \ge 1$. -/
  beta : ℝ
  /-- Positivity of the scaling factor $\lambda$. -/
  rate_pos : 0 < rate
  /-- Positivity of $s_{M_1}$. -/
  sM1_pos : 0 < sM1
  /-- Upper bound $s_{M_1} < 1$. -/
  sM1_lt_one : sM1 < 1
  /-- Positivity of $s_{M_2}$. -/
  sM2_pos : 0 < sM2
  /-- Upper bound $s_{M_2} < 1$. -/
  sM2_lt_one : sM2 < 1
  /-- Positivity of $s_B$. -/
  sB_pos : 0 < sB
  /-- Upper bound $s_B \le 1$. -/
  sB_le_one : sB ≤ 1
  /-- Lower bound $\alpha \ge 1$. -/
  one_le_alpha : 1 ≤ alpha
  /-- Lower bound $\beta \ge 1$. -/
  one_le_beta : 1 ≤ beta

/-- Non-degenerate baseline parameter tuple ($s_{M_1} = 0.3$, $s_{M_2} = 0.7$,
$\lambda = 400$, Table 5) for any chosen $s_B \in (0, 1]$, $\alpha \ge 1$, $\beta \ge 1$. -/
@[expose] noncomputable def simulationParams (sB alpha beta : ℝ) (hsB_pos : 0 < sB)
    (hsB_le : sB ≤ 1) (hα : 1 ≤ alpha) (hβ : 1 ≤ beta) : ModelParams where
  rate := 400
  sM1 := 3 / 10
  sM2 := 7 / 10
  sB := sB
  alpha := alpha
  beta := beta
  rate_pos := by norm_num
  sM1_pos := by norm_num
  sM1_lt_one := by norm_num
  sM2_pos := by norm_num
  sM2_lt_one := by norm_num
  sB_pos := hsB_pos
  sB_le_one := hsB_le
  one_le_alpha := hα
  one_le_beta := hβ

@[simp, grind =]
theorem simulationParams_rate (sB alpha beta : ℝ) (hsB_pos : 0 < sB) (hsB_le : sB ≤ 1)
    (hα : 1 ≤ alpha) (hβ : 1 ≤ beta) :
    (simulationParams sB alpha beta hsB_pos hsB_le hα hβ).rate = 400 := rfl

@[simp, grind =]
theorem simulationParams_sM1 (sB alpha beta : ℝ) (hsB_pos : 0 < sB) (hsB_le : sB ≤ 1)
    (hα : 1 ≤ alpha) (hβ : 1 ≤ beta) :
    (simulationParams sB alpha beta hsB_pos hsB_le hα hβ).sM1 = 3 / 10 := rfl

@[simp, grind =]
theorem simulationParams_sM2 (sB alpha beta : ℝ) (hsB_pos : 0 < sB) (hsB_le : sB ≤ 1)
    (hα : 1 ≤ alpha) (hβ : 1 ≤ beta) :
    (simulationParams sB alpha beta hsB_pos hsB_le hα hβ).sM2 = 7 / 10 := rfl

@[simp, grind =]
theorem simulationParams_sB (sB alpha beta : ℝ) (hsB_pos : 0 < sB) (hsB_le : sB ≤ 1)
    (hα : 1 ≤ alpha) (hβ : 1 ≤ beta) :
    (simulationParams sB alpha beta hsB_pos hsB_le hα hβ).sB = sB := rfl

@[simp, grind =]
theorem simulationParams_alpha (sB alpha beta : ℝ) (hsB_pos : 0 < sB) (hsB_le : sB ≤ 1)
    (hα : 1 ≤ alpha) (hβ : 1 ≤ beta) :
    (simulationParams sB alpha beta hsB_pos hsB_le hα hβ).alpha = alpha := rfl

@[simp, grind =]
theorem simulationParams_beta (sB alpha beta : ℝ) (hsB_pos : 0 < sB) (hsB_le : sB ≤ 1)
    (hα : 1 ≤ alpha) (hβ : 1 ≤ beta) :
    (simulationParams sB alpha beta hsB_pos hsB_le hα hβ).beta = beta := rfl

/-- Transition probability rate $P_{i,j} = \lambda s_j j^\alpha i^\beta$ from group with
population fraction `src` to group with population fraction `dst` and status `sDst` (Eq. (12)). -/
@[expose] noncomputable def transitionProb (p : ModelParams) (sDst dst src : ℝ) : ℝ :=
  p.rate * sDst * dst ^ p.alpha * src ^ p.beta

theorem transitionProb_def (p : ModelParams) (sDst dst src : ℝ) :
    transitionProb p sDst dst src = p.rate * sDst * dst ^ p.alpha * src ^ p.beta := rfl

@[simp, grind =]
theorem transitionProb_apply (p : ModelParams) (sDst dst src : ℝ) :
    transitionProb p sDst dst src = p.rate * sDst * dst ^ p.alpha * src ^ p.beta := rfl

/-- The net inflow into $M_1$: $\dot m_1 = b P_{B,M_1} - m_1 P_{M_1,B}$ (Eq. (11)). -/
@[expose] noncomputable def rhsM1 (p : ModelParams) (m₁ b : ℝ) : ℝ :=
  b * transitionProb p p.sM1 m₁ b - m₁ * transitionProb p p.sB b m₁

theorem rhsM1_def (p : ModelParams) (m₁ b : ℝ) :
    rhsM1 p m₁ b = b * transitionProb p p.sM1 m₁ b - m₁ * transitionProb p p.sB b m₁ := rfl

/-- The net inflow into $M_2$: $\dot m_2 = b P_{B,M_2} - m_2 P_{M_2,B}$ (Eq. (11)). -/
@[expose] noncomputable def rhsM2 (p : ModelParams) (m₂ b : ℝ) : ℝ :=
  b * transitionProb p p.sM2 m₂ b - m₂ * transitionProb p p.sB b m₂

theorem rhsM2_def (p : ModelParams) (m₂ b : ℝ) :
    rhsM2 p m₂ b = b * transitionProb p p.sM2 m₂ b - m₂ * transitionProb p p.sB b m₂ := rfl

/-- The net inflow into the bilingual group $B$:
$\dot b = m_1 P_{M_1,B} + m_2 P_{M_2,B} - b P_{B,M_1} - b P_{B,M_2}$ (Eq. (11)). -/
@[expose] noncomputable def rhsB (p : ModelParams) (m₁ m₂ b : ℝ) : ℝ :=
  m₁ * transitionProb p p.sB b m₁ + m₂ * transitionProb p p.sB b m₂ -
    b * transitionProb p p.sM1 m₁ b - b * transitionProb p p.sM2 m₂ b

theorem rhsB_def (p : ModelParams) (m₁ m₂ b : ℝ) :
    rhsB p m₁ m₂ b = m₁ * transitionProb p p.sB b m₁ + m₂ * transitionProb p p.sB b m₂ -
      b * transitionProb p p.sM1 m₁ b - b * transitionProb p p.sM2 m₂ b := rfl

/-- The 3D autonomous vector field of the language-competition ODE on `Fin 3 → ℝ`, with
coordinates `(0 ↦ m₁, 1 ↦ m₂, 2 ↦ b)`. -/
@[expose] noncomputable def vecField (p : ModelParams) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![rhsM1 p (x 0) (x 2), rhsM2 p (x 1) (x 2), rhsB p (x 0) (x 1) (x 2)]

theorem vecField_def (p : ModelParams) (x : Fin 3 → ℝ) :
    vecField p x = ![rhsM1 p (x 0) (x 2), rhsM2 p (x 1) (x 2), rhsB p (x 0) (x 1) (x 2)] := rfl

@[simp, grind =]
theorem vecField_zero (p : ModelParams) (x : Fin 3 → ℝ) :
    vecField p x 0 = rhsM1 p (x 0) (x 2) := rfl

@[simp, grind =]
theorem vecField_one (p : ModelParams) (x : Fin 3 → ℝ) :
    vecField p x 1 = rhsM2 p (x 1) (x 2) := rfl

@[simp, grind =]
theorem vecField_two (p : ModelParams) (x : Fin 3 → ℝ) :
    vecField p x 2 = rhsB p (x 0) (x 1) (x 2) := rfl

/-- The reduced 2D autonomous vector field on `Fin 2 → ℝ` obtained by eliminating
$b = 1 - m_1 - m_2$. -/
@[expose] noncomputable def reducedVecField (p : ModelParams) (y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![rhsM1 p (y 0) (1 - y 0 - y 1), rhsM2 p (y 1) (1 - y 0 - y 1)]

theorem reducedVecField_def (p : ModelParams) (y : Fin 2 → ℝ) :
    reducedVecField p y =
      ![rhsM1 p (y 0) (1 - y 0 - y 1), rhsM2 p (y 1) (1 - y 0 - y 1)] := rfl

@[simp, grind =]
theorem reducedVecField_zero (p : ModelParams) (y : Fin 2 → ℝ) :
    reducedVecField p y 0 = rhsM1 p (y 0) (1 - y 0 - y 1) := rfl

@[simp, grind =]
theorem reducedVecField_one (p : ModelParams) (y : Fin 2 → ℝ) :
    reducedVecField p y 1 = rhsM2 p (y 1) (1 - y 0 - y 1) := rfl

/-- The closed probability simplex $\Delta_2 = \{(m_1, m_2, b) \mid m_1, m_2, b \ge 0,\;
m_1 + m_2 + b = 1\}$ in `Fin 3 → ℝ`, realized via Mathlib's `Convexity.StdSimplex ℝ (Fin 3)`. -/
@[expose] def simplex : Set (Fin 3 → ℝ) :=
  Set.range fun t : Convexity.StdSimplex ℝ (Fin 3) ↦ ⇑t.weights

/-- The open interior of the probability simplex $\Delta_2^\circ = \{(m_1, m_2, b) \mid
m_1, m_2, b > 0,\; m_1 + m_2 + b =
  1\}$, realized as `simplex \ TauCeti.stdSimplexBoundary (Fin 3)`. -/
@[expose] def openSimplex : Set (Fin 3 → ℝ) :=
  simplex \ TauCeti.stdSimplexBoundary (Fin 3)

theorem simplex_def :
    simplex = Set.range fun t : Convexity.StdSimplex ℝ (Fin 3) ↦ ⇑t.weights := rfl

theorem openSimplex_def :
    openSimplex = simplex \ TauCeti.stdSimplexBoundary (Fin 3) := rfl

@[simp, grind =]
theorem mem_simplex_iff {x : Fin 3 → ℝ} :
    x ∈ simplex ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 + x 1 + x 2 = 1 := by
  rw [simplex_def, Convexity.StdSimplex.mem_range_toFun_comp_weights_iff,
    Fin.forall_fin_succ, Fin.forall_fin_two, Fin.sum_univ_three,
    and_assoc, and_assoc, add_assoc]
  rfl

@[simp, grind =]
theorem mem_openSimplex_iff {x : Fin 3 → ℝ} :
    x ∈ openSimplex ↔ 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2 ∧ x 0 + x 1 + x 2 = 1 := by
  rw [openSimplex_def, Set.mem_sdiff, TauCeti.mem_stdSimplexBoundary, ← simplex_def,
    mem_simplex_iff, not_and, not_exists, Fin.forall_fin_succ, Fin.forall_fin_two]
  constructor
  · rintro ⟨⟨h0, h1, h2, hsum⟩, hne⟩
    obtain ⟨hn0, hn1, hn2⟩ := hne ⟨h0, h1, h2, hsum⟩
    exact ⟨lt_of_le_of_ne h0 (Ne.symm hn0), lt_of_le_of_ne h1 (Ne.symm hn1),
      lt_of_le_of_ne h2 (Ne.symm hn2), hsum⟩
  · rintro ⟨h0, h1, h2, hsum⟩
    exact ⟨⟨h0.le, h1.le, h2.le, hsum⟩, fun _ ↦ ⟨h0.ne', h1.ne', h2.ne'⟩⟩

end Papers.arxiv_2306_09041
