module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dionysis Kalogerias, Spyridon Pougkakiotis,
   "Strong Duality Relations in Nonconvex Risk-Constrained Learning", arXiv:2312.01110 (v1),
   https://arxiv.org/abs/2312.01110. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01110.FunctionalStrongDuality
public import Papers.arxiv_2312_01110.CanonicalRiskMeasures
public import Papers.arxiv_2312_01110.RiskMeasuresAndProgram

import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Strong Duality for Extended Risk-Constrained Programs

This module formalizes the extended risk-constrained functional program (`article.tex:242–251`)
of Dionysis Kalogerias and Spyridon Pougkakiotis, *"Strong Duality Relations in Nonconvex
Risk-Constrained Learning"* (`arXiv:2312.01110v1`, `article.tex`),
maximizing $g^o(\boldsymbol{x}) - \rho_0(-f_0(\boldsymbol{p}(\boldsymbol{H}), \boldsymbol{H}))$
subject to $\boldsymbol{r}(\boldsymbol{x}) \le -\boldsymbol{\rho}(-\boldsymbol{f}(\boldsymbol{p}(
\boldsymbol{H}), \boldsymbol{H}))$, $\boldsymbol{g}(\boldsymbol{x}) \ge \mathbf{0}$, and
$(\boldsymbol{x}, \boldsymbol{p}) \in \mathcal{X} \times \Pi$ for component-wise convex
$\boldsymbol{r}$.

## Main declarations

- `Papers.arxiv_2312_01110.ExtendedRCP`, `ExtendedRCP.ExtendedAssumption1`
- `Papers.arxiv_2312_01110.ExtendedRCP.toEpigraphRCP`, `toEpigraphRCP_primalOptVal_eq`,
  `toEpigraphRCP_strong_duality_repaired`
- `Papers.arxiv_2312_01110.ExtendedRCP.strong_duality_repaired`,
  `strong_duality_of_singleton_envelopes`, `strong_duality_expectation`

## Source correspondence

- `article.tex:242–251`: extended problem formulation, epigraph reduction, and strong duality.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2312_01110

/-- Extended risk-constrained program with objective risk term
$-\rho_0(-f_0(\boldsymbol{p}(\boldsymbol{H}), \boldsymbol{H}))$ and component-wise convex
constraint map $\boldsymbol{r}$. -/
structure ExtendedRCP (nH np N ng : ℕ) extends RiskConstrainedProgram nH np N ng where
  /-- Objective risk measure $\rho_0 : \mathcal{L}_1(\mathrm{P}, \mathbb{R}) \to \mathbb{R}$. -/
  ρ0 : ConvexLscPosHomRisk P
  /-- Objective policy quality function $f_0 : \mathbf{R} \times \mathcal{H} \to \mathbb{R}$. -/
  f0 : (Fin np → ℝ) → (Fin nH → ℝ) → ℝ
  /-- Component-wise convex constraint map $\boldsymbol{r} : \mathbb{R}^N \to \mathbb{R}^N$. -/
  r : (Fin N → ℝ) → (Fin N → ℝ)

namespace ExtendedRCP

variable {nH np N ng : ℕ} (extProb : ExtendedRCP nH np N ng)

/-- Risk-adjusted objective term $-\rho_0(-f_0(\boldsymbol{p}(\boldsymbol{H}),
\boldsymbol{H}))$. -/
noncomputable def negRisk0NegF0 (p : (Fin nH → ℝ) → (Fin np → ℝ)) : ℝ :=
  -extProb.ρ0.eval (fun h ↦ -extProb.f0 (p h) h)
theorem negRisk0NegF0_def (p : (Fin nH → ℝ) → (Fin np → ℝ)) :
    extProb.negRisk0NegF0 p = -extProb.ρ0.eval (fun h ↦ -extProb.f0 (p h) h) := by rfl
@[simp] theorem negRisk0NegF0_apply (p : (Fin nH → ℝ) → (Fin np → ℝ)) :
    extProb.negRisk0NegF0 p = -extProb.ρ0.eval (fun h ↦ -extProb.f0 (p h) h) := by rfl

/-- Primal objective $g^o(\boldsymbol{x}) - \rho_0(-f_0(\boldsymbol{p}(\boldsymbol{H}),
\boldsymbol{H}))$. -/
noncomputable def extObjective (x : Fin N → ℝ) (p : (Fin nH → ℝ) → (Fin np → ℝ)) : ℝ :=
  extProb.g0 x - extProb.ρ0.eval (fun h ↦ -extProb.f0 (p h) h)
theorem extObjective_def (x : Fin N → ℝ) (p : (Fin nH → ℝ) → (Fin np → ℝ)) :
    extProb.extObjective x p = extProb.g0 x - extProb.ρ0.eval (fun h ↦ -extProb.f0 (p h) h) := by
  rfl
@[simp] theorem extObjective_apply (x : Fin N → ℝ) (p : (Fin nH → ℝ) → (Fin np → ℝ)) :
    extProb.extObjective x p = extProb.g0 x - extProb.ρ0.eval (fun h ↦ -extProb.f0 (p h) h) := by
  rfl
/-- Rewrite `extObjective` as `g0 x + negRisk0NegF0 p`. -/
theorem extObjective_eq_add_negRisk0NegF0 (x : Fin N → ℝ) (p : (Fin nH → ℝ) → (Fin np → ℝ)) :
    extProb.extObjective x p = extProb.g0 x + extProb.negRisk0NegF0 p := by
  rw [extObjective_apply, negRisk0NegF0_apply, sub_eq_add_neg]

/-- Primal feasibility of $(\boldsymbol{x}, \boldsymbol{p})$ for the extended program. -/
def IsExtPrimalFeasible (x : Fin N → ℝ) (p : (Fin nH → ℝ) → (Fin np → ℝ)) : Prop :=
  x ∈ extProb.serviceSet ∧ p ∈ extProb.policySet ∧
    (∀ i : Fin N, extProb.r x i ≤ extProb.negRiskNegF p i) ∧ (∀ j : Fin ng, 0 ≤ extProb.g x j)
theorem isExtPrimalFeasible_def (x : Fin N → ℝ) (p : (Fin nH → ℝ) → (Fin np → ℝ)) :
    extProb.IsExtPrimalFeasible x p = (x ∈ extProb.serviceSet ∧ p ∈ extProb.policySet ∧
      (∀ i : Fin N, extProb.r x i ≤ extProb.negRiskNegF p i) ∧
      (∀ j : Fin ng, 0 ≤ extProb.g x j)) := by rfl
@[simp] theorem isExtPrimalFeasible_iff {x : Fin N → ℝ} {p : (Fin nH → ℝ) → (Fin np → ℝ)} :
    extProb.IsExtPrimalFeasible x p ↔ x ∈ extProb.serviceSet ∧ p ∈ extProb.policySet ∧
      (∀ i : Fin N, extProb.r x i ≤ extProb.negRiskNegF p i) ∧
      (∀ j : Fin ng, 0 ≤ extProb.g x j) := by exact Iff.rfl

/-- Set of achievable primal objective values of the extended program. -/
def extPrimalObjSet : Set ℝ :=
  { v : ℝ | ∃ x p, extProb.IsExtPrimalFeasible x p ∧ v = extProb.extObjective x p }
@[simp] theorem mem_extPrimalObjSet_iff {v : ℝ} : v ∈ extProb.extPrimalObjSet ↔
    ∃ x p, extProb.IsExtPrimalFeasible x p ∧ v = extProb.extObjective x p := by exact Iff.rfl

/-- Optimal primal value $\mathsf{P}^*$ of the extended program. -/
noncomputable def extPrimalOptVal : ℝ := sSup extProb.extPrimalObjSet
theorem extPrimalOptVal_def : extProb.extPrimalOptVal = sSup extProb.extPrimalObjSet := by rfl

/-- Lagrangian of the extended program for $\boldsymbol{\lambda}, \boldsymbol{\mu} \ge
\mathbf{0}$. -/
noncomputable def extLagrangian (x : Fin N → ℝ) (p : (Fin nH → ℝ) → (Fin np → ℝ))
    (lam : Fin N → ℝ) (mu : Fin ng → ℝ) : ℝ :=
  extProb.extObjective x p + (∑ i : Fin N, lam i * (extProb.negRiskNegF p i - extProb.r x i)) +
    ∑ j : Fin ng, mu j * extProb.g x j
theorem extLagrangian_def (x : Fin N → ℝ) (p : (Fin nH → ℝ) → (Fin np → ℝ))
    (lam : Fin N → ℝ) (mu : Fin ng → ℝ) :
    extProb.extLagrangian x p lam mu = extProb.extObjective x p +
      (∑ i : Fin N, lam i * (extProb.negRiskNegF p i - extProb.r x i)) +
      ∑ j : Fin ng, mu j * extProb.g x j := by rfl

/-- Set of Lagrangian values over $(\boldsymbol{x}, \boldsymbol{p}) \in \mathcal{X} \times
\Pi$. -/
def extLagrangianSet (lam : Fin N → ℝ) (mu : Fin ng → ℝ) : Set ℝ :=
  { v : ℝ | ∃ x ∈ extProb.serviceSet, ∃ p ∈ extProb.policySet,
      v = extProb.extLagrangian x p lam mu }
@[simp] theorem mem_extLagrangianSet_iff {lam : Fin N → ℝ} {mu : Fin ng → ℝ} {v : ℝ} :
    v ∈ extProb.extLagrangianSet lam mu ↔ ∃ x ∈ extProb.serviceSet, ∃ p ∈ extProb.policySet,
      v = extProb.extLagrangian x p lam mu := by exact Iff.rfl

/-- Lagrangian dual function $\mathsf{D}(\boldsymbol{\lambda}, \boldsymbol{\mu})$. -/
noncomputable def extDualFun (lam : Fin N → ℝ) (mu : Fin ng → ℝ) : ℝ :=
  sSup (extProb.extLagrangianSet lam mu)
theorem extDualFun_def (lam : Fin N → ℝ) (mu : Fin ng → ℝ) :
    extProb.extDualFun lam mu = sSup (extProb.extLagrangianSet lam mu) := by rfl

/-- Set of dual objective values over $(\boldsymbol{\lambda}, \boldsymbol{\mu}) \ge \mathbf{0}$
with upper-bounded Lagrangian on $\mathcal{X} \times \Pi$. -/
def extDualObjSet : Set ℝ :=
  { d : ℝ | ∃ (lam : Fin N → ℝ) (mu : Fin ng → ℝ), (∀ i, 0 ≤ lam i) ∧ (∀ j, 0 ≤ mu j) ∧
      BddAbove (extProb.extLagrangianSet lam mu) ∧ d = extProb.extDualFun lam mu }
@[simp] theorem mem_extDualObjSet_iff {d : ℝ} : d ∈ extProb.extDualObjSet ↔
    ∃ (lam : Fin N → ℝ) (mu : Fin ng → ℝ), (∀ i, 0 ≤ lam i) ∧ (∀ j, 0 ≤ mu j) ∧
      BddAbove (extProb.extLagrangianSet lam mu) ∧ d = extProb.extDualFun lam mu := by
  exact Iff.rfl

/-- Optimal dual value $\mathsf{D}^* = \inf_{\boldsymbol{\lambda}, \boldsymbol{\mu} \ge
\mathbf{0}} \mathsf{D}(\boldsymbol{\lambda}, \boldsymbol{\mu})$. -/
noncomputable def extDualOptVal : ℝ := sInf extProb.extDualObjSet
theorem extDualOptVal_def : extProb.extDualOptVal = sInf extProb.extDualObjSet := by rfl

/-- For any primal-feasible pair and nonnegative multipliers, `extObjective ≤ extLagrangian`. -/
theorem extObjective_le_extLagrangian_of_feasible
    {x : Fin N → ℝ} {p : (Fin nH → ℝ) → (Fin np → ℝ)}
    (hfeas : extProb.IsExtPrimalFeasible x p) {lam : Fin N → ℝ} {mu : Fin ng → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hmu : ∀ j, 0 ≤ mu j) :
    extProb.extObjective x p ≤ extProb.extLagrangian x p lam mu := by
  rcases hfeas with ⟨_, _, hxr, hxg⟩; rw [extLagrangian_def]
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
      mul_nonneg (hlam i) (sub_nonneg.mpr (hxr i)),
    Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ mul_nonneg (hmu j) (hxg j)]

/-- Weak duality: $\mathsf{P}^* \le \mathsf{D}(\boldsymbol{\lambda}, \boldsymbol{\mu})$ for
dual-feasible multipliers. -/
theorem extPrimalOptVal_le_extDualFun {x₀ : Fin N → ℝ} {p₀ : (Fin nH → ℝ) → (Fin np → ℝ)}
    (hfeas₀ : extProb.IsExtPrimalFeasible x₀ p₀) {lam : Fin N → ℝ} {mu : Fin ng → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hmu : ∀ j, 0 ≤ mu j)
    (hbdd : BddAbove (extProb.extLagrangianSet lam mu)) :
    extProb.extPrimalOptVal ≤ extProb.extDualFun lam mu := by
  refine csSup_le ⟨extProb.extObjective x₀ p₀, x₀, p₀, hfeas₀, rfl⟩ ?_
  rintro _ ⟨x, p, hfeas, rfl⟩
  exact (extProb.extObjective_le_extLagrangian_of_feasible hfeas hlam hmu).trans
    (le_csSup hbdd ⟨x, hfeas.1, p, hfeas.2.1, rfl⟩)

/-- Weak duality ($\mathsf{P}^* \le \mathsf{D}^*$) under primal and dual feasibility. -/
theorem extPrimalOptVal_le_extDualOptVal {x₀ : Fin N → ℝ} {p₀ : (Fin nH → ℝ) → (Fin np → ℝ)}
    (hfeas₀ : extProb.IsExtPrimalFeasible x₀ p₀) (hdual : extProb.extDualObjSet.Nonempty) :
    extProb.extPrimalOptVal ≤ extProb.extDualOptVal :=
  le_csInf hdual fun _ ⟨_, _, hlam, hmu, hbdd, hEq⟩ ↦
    hEq ▸ extProb.extPrimalOptVal_le_extDualFun hfeas₀ hlam hmu hbdd

/-- Standing concavity, convexity, decomposability, nonatomicity, integrability, Slater strict
feasibility, and primal finiteness assumptions for an extended risk-constrained program. -/
structure ExtendedAssumption1 : Prop where
  /-- $\mathrm{P}$ is a Borel probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure extProb.P
  /-- $g^o$ is concave on $\mathcal{X}$. -/
  concave_g0 : ConcaveOn ℝ extProb.serviceSet extProb.g0
  /-- Each constraint utility $g_j$ is concave on $\mathcal{X}$. -/
  concave_g : ∀ j : Fin ng, ConcaveOn ℝ extProb.serviceSet (fun x ↦ extProb.g x j)
  /-- Each constraint map $r_i$ is convex on $\mathcal{X}$. -/
  convex_r : ∀ i : Fin N, ConvexOn ℝ extProb.serviceSet (fun x ↦ extProb.r x i)
  /-- $\mathcal{X}$ is convex. -/
  convex_serviceSet : Convex ℝ extProb.serviceSet
  /-- $\Pi$ is decomposable. -/
  decomposable_policySet : IsDecomposablePolicySet extProb.policySet
  /-- $\mathrm{P}$ is nonatomic. -/
  isAtomless_P : IsAtomless extProb.P
  /-- Integrability of $\boldsymbol{f}(\boldsymbol{p}(\cdot), \cdot)$ on $\Pi$. -/
  integrable_f : ∀ ⦃p⦄, p ∈ extProb.policySet →
    Integrable (fun h ↦ extProb.f (p h) h) extProb.P
  /-- Objective quality function $f_0(\boldsymbol{p}(\cdot), \cdot)$ is integrable on $\Pi$. -/
  integrable_f0 : ∀ ⦃p⦄, p ∈ extProb.policySet →
    Integrable (fun h ↦ extProb.f0 (p h) h) extProb.P
  /-- Slater strict feasibility for the extended problem. -/
  slater : ∃ x ∈ extProb.serviceSet, ∃ p ∈ extProb.policySet,
    (∀ i : Fin N, extProb.r x i < extProb.negRiskNegF p i) ∧ (∀ j : Fin ng, 0 < extProb.g x j)
  /-- Upper boundedness of the extended primal objective on the feasible set. -/
  bddAbove_extPrimalObjSet : BddAbove extProb.extPrimalObjSet

/-- Set of $g^o(\boldsymbol{x})$ for $\boldsymbol{x} \in \mathcal{X}$ with
$\boldsymbol{r}(\boldsymbol{x}) \le \boldsymbol{y}$ and $\boldsymbol{g}(\boldsymbol{x}) \ge 0$. -/
def epiObjSet (y : Fin N → ℝ) : Set ℝ :=
  { v : ℝ | ∃ x ∈ extProb.serviceSet, (∀ i : Fin N, extProb.r x i ≤ y i) ∧
      (∀ j : Fin ng, 0 ≤ extProb.g x j) ∧ v = extProb.g0 x }
@[simp] theorem mem_epiObjSet_iff {y : Fin N → ℝ} {v : ℝ} :
    v ∈ extProb.epiObjSet y ↔ ∃ x ∈ extProb.serviceSet,
      (∀ i : Fin N, extProb.r x i ≤ y i) ∧ (∀ j : Fin ng, 0 ≤ extProb.g x j) ∧
      v = extProb.g0 x := by exact Iff.rfl

/-- Epigraph value function
$\tilde{g}^o(\boldsymbol{y}) = \sup \mathrm{epiObjSet}(\boldsymbol{y})$. -/
noncomputable def epiValue (y : Fin N → ℝ) : ℝ := sSup (extProb.epiObjSet y)
theorem epiValue_def (y : Fin N → ℝ) :
    extProb.epiValue y = sSup (extProb.epiObjSet y) := by rfl

/-- Uniform upper boundedness of `epiObjSet y` for every $\boldsymbol{y} \in \mathbb{R}^N$ via
Slater $\theta$-scaling. -/
theorem bddAbove_epiObjSet (hassu : extProb.ExtendedAssumption1) (y : Fin N → ℝ) :
    BddAbove (extProb.epiObjSet y) := by
  obtain ⟨xS, hxS, pS, hpS, hSr, hSg⟩ := hassu.slater
  obtain ⟨U, hU⟩ := hassu.bddAbove_extPrimalObjSet
  let d : Fin N → ℝ := fun i ↦ extProb.negRiskNegF pS i - extProb.r xS i
  have hd_pos : ∀ i : Fin N, 0 < d i := fun i ↦ sub_pos.mpr (hSr i)
  let S : ℝ := ∑ i : Fin N, max (y i - extProb.r xS i) 0 / d i
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ div_nonneg (le_max_right _ _) (hd_pos i).le
  let θ : ℝ := 1 / (1 + S)
  have hθ_pos : 0 < θ := div_pos zero_lt_one (by linarith)
  have hθ_le : θ ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  refine ⟨((U + extProb.ρ0.eval (fun h ↦ -extProb.f0 (pS h) h)) -
    (1 - θ) * extProb.g0 xS) / θ, ?_⟩
  rintro _ ⟨x, hxX, hrx, hgx, rfl⟩
  let xθ : Fin N → ℝ := (1 - θ) • xS + θ • x
  have hfeasθ : extProb.IsExtPrimalFeasible xθ pS := by
    refine (extProb.isExtPrimalFeasible_iff).mpr
      ⟨hassu.convex_serviceSet hxS hxX (sub_nonneg.mpr hθ_le) hθ_pos.le (by ring), hpS,
       fun i ↦ ?_, fun j ↦ ?_⟩
    · have hconv : extProb.r xθ i ≤ (1 - θ) * extProb.r xS i + θ * extProb.r x i :=
        (hassu.convex_r i).2 hxS hxX (sub_nonneg.mpr hθ_le) hθ_pos.le (by ring)
      have hle := Finset.single_le_sum (f := fun k ↦ max (y k - extProb.r xS k) 0 / d k)
        (fun k _ ↦ div_nonneg (le_max_right _ _) (hd_pos k).le) (Finset.mem_univ i)
      have h1 : y i - extProb.r xS i ≤ (1 + S) * d i := (le_max_left _ _).trans
        ((div_le_iff₀ (hd_pos i)).mp (hle.trans (le_add_of_nonneg_left zero_le_one)))
      have hscaled : θ * (y i - extProb.r xS i) ≤ d i :=
        (mul_le_mul_of_nonneg_left h1 hθ_pos.le).trans_eq <| by
          dsimp only [θ]; rw [one_div, ← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul]
      have hrx_le : (1 - θ) * extProb.r xS i + θ * extProb.r x i ≤
          extProb.r xS i + θ * (y i - extProb.r xS i) := by nlinarith [hrx i, hθ_pos.le]
      linarith [show extProb.r xS i + d i = extProb.negRiskNegF pS i from by dsimp [d]; ring]
    · have hconc : (1 - θ) * extProb.g xS j + θ * extProb.g x j ≤ extProb.g xθ j :=
        (hassu.concave_g j).2 hxS hxX (sub_nonneg.mpr hθ_le) hθ_pos.le (by ring)
      nlinarith [hSg j, hgx j, hθ_pos.le, hθ_le]
  have hU_le := hU ((extProb.mem_extPrimalObjSet_iff).mpr ⟨xθ, pS, hfeasθ, rfl⟩)
  rw [extObjective_apply] at hU_le
  have hconc0 : (1 - θ) * extProb.g0 xS + θ * extProb.g0 x ≤ extProb.g0 xθ :=
    hassu.concave_g0.2 hxS hxX (sub_nonneg.mpr hθ_le) hθ_pos.le (by ring)
  exact (le_div_iff₀' hθ_pos).mpr (by linarith)

/-- Epigraph service feasible set $\widetilde{\mathcal{X}} \subseteq \mathbb{R}^{N + 1}$. -/
def epiServiceSet : Set (Fin (N + 1) → ℝ) :=
  { z : Fin (N + 1) → ℝ | ∃ x ∈ extProb.serviceSet,
      (∀ i : Fin N, extProb.r x i ≤ z i.castSucc) ∧ (∀ j : Fin ng, 0 ≤ extProb.g x j) }
@[simp] theorem mem_epiServiceSet_iff {z : Fin (N + 1) → ℝ} : z ∈ extProb.epiServiceSet ↔
    ∃ x ∈ extProb.serviceSet, (∀ i : Fin N, extProb.r x i ≤ z i.castSucc) ∧
      (∀ j : Fin ng, 0 ≤ extProb.g x j) := by exact Iff.rfl

/-- Convexity of the epigraph service set $\widetilde{\mathcal{X}}$. -/
theorem convex_epiServiceSet (hassu : extProb.ExtendedAssumption1) :
    Convex ℝ extProb.epiServiceSet := by
  rintro z₁ ⟨x₁, hx₁X, hrx₁, hgx₁⟩ z₂ ⟨x₂, hx₂X, hrx₂, hgx₂⟩ a b ha hb hab
  refine ⟨a • x₁ + b • x₂, hassu.convex_serviceSet hx₁X hx₂X ha hb hab, fun i ↦ ?_, fun j ↦ ?_⟩
  · have hconv : extProb.r (a • x₁ + b • x₂) i ≤ a * extProb.r x₁ i + b * extProb.r x₂ i :=
      (hassu.convex_r i).2 hx₁X hx₂X ha hb hab
    have hz_eq : (a • z₁ + b • z₂) i.castSucc = a * z₁ i.castSucc + b * z₂ i.castSucc := rfl
    rw [hz_eq]; nlinarith [hrx₁ i, hrx₂ i, ha, hb]
  · have hconc : a * extProb.g x₁ j + b * extProb.g x₂ j ≤ extProb.g (a • x₁ + b • x₂) j :=
      (hassu.concave_g j).2 hx₁X hx₂X ha hb hab
    nlinarith [hgx₁ j, hgx₂ j, ha, hb]

/-- Concavity of the epigraph objective $\tilde{g}^o(\boldsymbol{y}) + z_0$ on
$\widetilde{\mathcal{X}}$. -/
theorem concaveOn_epiValue (hassu : extProb.ExtendedAssumption1) :
    ConcaveOn ℝ extProb.epiServiceSet
      (fun z ↦ extProb.epiValue (fun i ↦ z i.castSucc) + z (Fin.last N)) := by
  refine ⟨extProb.convex_epiServiceSet hassu, fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_⟩
  let y₁ : Fin N → ℝ := fun i ↦ z₁ i.castSucc; let y₂ : Fin N → ℝ := fun i ↦ z₂ i.castSucc
  let y : Fin N → ℝ := fun i ↦ (a • z₁ + b • z₂) i.castSucc
  rcases hz₁ with ⟨x₁₀, hx₁₀X, hrx₁₀, hgx₁₀⟩; rcases hz₂ with ⟨x₂₀, hx₂₀X, hrx₂₀, hgx₂₀⟩
  have hne₁ : (extProb.epiObjSet y₁).Nonempty := ⟨extProb.g0 x₁₀, x₁₀, hx₁₀X, hrx₁₀, hgx₁₀, rfl⟩
  have hne₂ : (extProb.epiObjSet y₂).Nonempty := ⟨extProb.g0 x₂₀, x₂₀, hx₂₀X, hrx₂₀, hgx₂₀, rfl⟩
  have hbdd := extProb.bddAbove_epiObjSet hassu y
  have hpair : ∀ v₁ ∈ extProb.epiObjSet y₁, ∀ v₂ ∈ extProb.epiObjSet y₂,
      a * v₁ + b * v₂ ≤ extProb.epiValue y := by
    rintro v₁ ⟨x₁, hx₁X, hrx₁, hgx₁, rfl⟩ v₂ ⟨x₂, hx₂X, hrx₂, hgx₂, rfl⟩
    refine (hassu.concave_g0.2 hx₁X hx₂X ha hb hab).trans (le_csSup hbdd ?_)
    refine ⟨a • x₁ + b • x₂, hassu.convex_serviceSet hx₁X hx₂X ha hb hab, fun i ↦ ?_,
      fun j ↦ ?_, rfl⟩
    · have hconv : extProb.r (a • x₁ + b • x₂) i ≤ a * extProb.r x₁ i + b * extProb.r x₂ i :=
        (hassu.convex_r i).2 hx₁X hx₂X ha hb hab
      have hy_eq : y i = a * y₁ i + b * y₂ i := rfl
      rw [hy_eq]; nlinarith [hrx₁ i, hrx₂ i, ha, hb]
    · have hconc : a * extProb.g x₁ j + b * extProb.g x₂ j ≤ extProb.g (a • x₁ + b • x₂) j :=
        (hassu.concave_g j).2 hx₁X hx₂X ha hb hab
      nlinarith [hgx₁ j, hgx₂ j, ha, hb]
  have hmain : a * extProb.epiValue y₁ + b * extProb.epiValue y₂ ≤ extProb.epiValue y := by
    rw [epiValue_def, epiValue_def]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · obtain rfl : b = 1 := by linarith
      obtain ⟨v₁, hv₁⟩ := hne₁
      simpa using csSup_le hne₂ fun v₂ hv₂ ↦ by simpa using hpair v₁ hv₁ v₂ hv₂
    · have hleft : ∀ v₁ ∈ extProb.epiObjSet y₁,
          a * v₁ + b * sSup (extProb.epiObjSet y₂) ≤ extProb.epiValue y := fun v₁ hv₁ ↦ by
        rcases eq_or_lt_of_le hb with rfl | hb_pos
        · obtain ⟨v₂, hv₂⟩ := hne₂; simpa using hpair v₁ hv₁ v₂ hv₂
        · have hdiv : sSup (extProb.epiObjSet y₂) ≤ (extProb.epiValue y - a * v₁) / b :=
            csSup_le hne₂ fun v₂ hv₂ ↦ (le_div_iff₀ hb_pos).mpr (by linarith [hpair v₁ hv₁ v₂ hv₂])
          linarith [(le_div_iff₀ hb_pos).mp hdiv]
      have hdiv_a : sSup (extProb.epiObjSet y₁) ≤
          (extProb.epiValue y - b * sSup (extProb.epiObjSet y₂)) / a :=
        csSup_le hne₁ fun v₁ hv₁ ↦ (le_div_iff₀ ha_pos).mpr (by linarith [hleft v₁ hv₁])
      linarith [(le_div_iff₀ ha_pos).mp hdiv_a]
  change a * (extProb.epiValue y₁ + z₁ (Fin.last N)) +
      b * (extProb.epiValue y₂ + z₂ (Fin.last N)) ≤
    extProb.epiValue y + (a * z₁ (Fin.last N) + b * z₂ (Fin.last N))
  linarith

/-- Epigraph reduction of an extended risk-constrained program to a standard
`RiskConstrainedProgram nH np (N + 1) 0`. -/
noncomputable def toEpigraphRCP : RiskConstrainedProgram nH np (N + 1) 0 where
  P := extProb.P
  g0 := fun z ↦ extProb.epiValue (fun i ↦ z i.castSucc) + z (Fin.last N)
  g := fun _ j ↦ Fin.elim0 j
  f := fun u h ↦ Fin.snoc (extProb.f u h) (extProb.f0 u h)
  ρ := Fin.snoc extProb.ρ extProb.ρ0
  serviceSet := extProb.epiServiceSet
  policySet := extProb.policySet

@[simp] theorem toEpigraphRCP_P : extProb.toEpigraphRCP.P = extProb.P := by rfl
@[simp] theorem toEpigraphRCP_g0_apply (z : Fin (N + 1) → ℝ) :
    extProb.toEpigraphRCP.g0 z =
      extProb.epiValue (fun i ↦ z i.castSucc) + z (Fin.last N) := by rfl
theorem toEpigraphRCP_g_apply (z : Fin (N + 1) → ℝ) :
    extProb.toEpigraphRCP.g z = Fin.elim0 := by rfl
@[simp] theorem toEpigraphRCP_f_apply (u : Fin np → ℝ) (h : Fin nH → ℝ) :
    extProb.toEpigraphRCP.f u h = Fin.snoc (extProb.f u h) (extProb.f0 u h) := by rfl
@[simp] theorem toEpigraphRCP_ρ_eval_castSucc (i : Fin N) (Z : (Fin nH → ℝ) → ℝ) :
    (extProb.toEpigraphRCP.ρ i.castSucc).eval Z = (extProb.ρ i).eval Z := by
  dsimp [toEpigraphRCP]; simp [Fin.snoc_castSucc]
@[simp] theorem toEpigraphRCP_ρ_eval_last (Z : (Fin nH → ℝ) → ℝ) :
    (extProb.toEpigraphRCP.ρ (Fin.last N)).eval Z = extProb.ρ0.eval Z := by
  dsimp [toEpigraphRCP]; simp [Fin.snoc_last]
theorem toEpigraphRCP_ρ_hasL1Precompact_castSucc (i : Fin N) :
    (extProb.toEpigraphRCP.ρ i.castSucc).HasL1PrecompactDualEnvelope ↔
      (extProb.ρ i).HasL1PrecompactDualEnvelope := by
  dsimp [toEpigraphRCP]; simp [Fin.snoc_castSucc]
theorem toEpigraphRCP_ρ_hasL1Precompact_last :
    (extProb.toEpigraphRCP.ρ (Fin.last N)).HasL1PrecompactDualEnvelope ↔
      extProb.ρ0.HasL1PrecompactDualEnvelope := by dsimp [toEpigraphRCP]; simp [Fin.snoc_last]
@[simp] theorem toEpigraphRCP_serviceSet :
    extProb.toEpigraphRCP.serviceSet = extProb.epiServiceSet := by rfl
@[simp] theorem toEpigraphRCP_policySet :
    extProb.toEpigraphRCP.policySet = extProb.policySet := by rfl

/-- Component `i.castSucc` of `negRiskNegF` on `toEpigraphRCP` equals `extProb.negRiskNegF p i`. -/
theorem toEpigraphRCP_negRiskNegF_castSucc (p : (Fin nH → ℝ) → (Fin np → ℝ)) (i : Fin N) :
    extProb.toEpigraphRCP.negRiskNegF p i.castSucc = extProb.negRiskNegF p i := by
  simp [RiskConstrainedProgram.negRiskNegF_apply, Fin.snoc_castSucc]

/-- Last component of `negRiskNegF` on `toEpigraphRCP` equals `extProb.negRisk0NegF0 p`. -/
theorem toEpigraphRCP_negRiskNegF_last (p : (Fin nH → ℝ) → (Fin np → ℝ)) :
    extProb.toEpigraphRCP.negRiskNegF p (Fin.last N) = extProb.negRisk0NegF0 p := by
  simp [RiskConstrainedProgram.negRiskNegF_apply, Fin.snoc_last]

/-- Every primal-feasible pair of `ExtendedRCP` lifts to a primal-feasible pair of
`toEpigraphRCP`. -/
theorem toEpigraphRCP_feasible_of_extFeasible
    {x : Fin N → ℝ} {p : (Fin nH → ℝ) → (Fin np → ℝ)}
    (hfeas : extProb.IsExtPrimalFeasible x p) :
    extProb.toEpigraphRCP.IsPrimalFeasible
      (Fin.snoc (extProb.r x) (extProb.negRisk0NegF0 p)) p := by
  rcases hfeas with ⟨hxX, hpP, hxr, hxg⟩
  refine (extProb.toEpigraphRCP.isPrimalFeasible_iff).mpr ⟨?_, hpP, ?_, fun j ↦ Fin.elim0 j⟩
  · exact ⟨x, hxX, fun i ↦ by simp [Fin.snoc_castSucc], hxg⟩
  · refine Fin.lastCases ?_ fun i ↦ ?_
    · rw [toEpigraphRCP_negRiskNegF_last]; simp [Fin.snoc_last]
    · rw [toEpigraphRCP_negRiskNegF_castSucc]; simpa [Fin.snoc_castSucc] using hxr i

/-- Any feasible point of `toEpigraphRCP` has objective at most `extProb.extPrimalOptVal`. -/
theorem toEpigraphRCP_g0_le_extPrimalOptVal (hassu : extProb.ExtendedAssumption1)
    {z : Fin (N + 1) → ℝ} {p : (Fin nH → ℝ) → (Fin np → ℝ)}
    (hfeas : extProb.toEpigraphRCP.IsPrimalFeasible z p) :
    extProb.toEpigraphRCP.g0 z ≤ extProb.extPrimalOptVal := by
  rcases (extProb.toEpigraphRCP.isPrimalFeasible_iff).mp hfeas with ⟨hzX, hpP, hzr, _⟩
  rcases (extProb.mem_epiServiceSet_iff).mp hzX with ⟨x₀, hx₀X, hrx₀, hgx₀⟩
  have hsup : extProb.epiValue (fun i ↦ z i.castSucc) ≤
      extProb.extPrimalOptVal - extProb.negRisk0NegF0 p := by
    refine csSup_le ⟨extProb.g0 x₀, x₀, hx₀X, hrx₀, hgx₀, rfl⟩ ?_
    rintro _ ⟨x, hxX, hrx, hgx, rfl⟩
    have hfeas_ext : extProb.IsExtPrimalFeasible x p :=
      (extProb.isExtPrimalFeasible_iff).mpr ⟨hxX, hpP, fun i ↦ by
        have hi := hzr i.castSucc
        rw [extProb.toEpigraphRCP_negRiskNegF_castSucc] at hi; exact (hrx i).trans hi, hgx⟩
    have hle := le_csSup hassu.bddAbove_extPrimalObjSet
      ((extProb.mem_extPrimalObjSet_iff).mpr ⟨x, p, hfeas_ext, rfl⟩)
    rw [extProb.extObjective_eq_add_negRisk0NegF0, ← extProb.extPrimalOptVal_def] at hle
    linarith
  have hlast := hzr (Fin.last N); rw [extProb.toEpigraphRCP_negRiskNegF_last] at hlast
  rw [toEpigraphRCP_g0_apply]; linarith

private theorem toEpigraphRCP_primalObjSet_le (hassu : extProb.ExtendedAssumption1) :
    ∀ v ∈ extProb.toEpigraphRCP.primalObjSet, v ≤ extProb.extPrimalOptVal := by
  intro v hv; rw [extProb.toEpigraphRCP.mem_primalObjSet_iff] at hv
  rcases hv with ⟨z, p, hfeas, rfl⟩; exact extProb.toEpigraphRCP_g0_le_extPrimalOptVal hassu hfeas

/-- Under `ExtendedAssumption1`, the optimal primal value of `toEpigraphRCP` equals
`extProb.extPrimalOptVal`. -/
theorem toEpigraphRCP_primalOptVal_eq (hassu : extProb.ExtendedAssumption1) :
    extProb.toEpigraphRCP.primalOptVal = extProb.extPrimalOptVal := by
  obtain ⟨xS, hxS, pS, hpS, hSr, hSg⟩ := hassu.slater
  have hfeasS : extProb.IsExtPrimalFeasible xS pS :=
    (extProb.isExtPrimalFeasible_iff).mpr ⟨hxS, hpS, fun i ↦ (hSr i).le, fun j ↦ (hSg j).le⟩
  have hne_epi : extProb.toEpigraphRCP.primalObjSet.Nonempty :=
    ⟨_, (extProb.toEpigraphRCP.mem_primalObjSet_iff).mpr
      ⟨_, pS, extProb.toEpigraphRCP_feasible_of_extFeasible hfeasS, rfl⟩⟩
  have hbdd_epi : BddAbove extProb.toEpigraphRCP.primalObjSet :=
    ⟨extProb.extPrimalOptVal, extProb.toEpigraphRCP_primalObjSet_le hassu⟩
  rw [extProb.toEpigraphRCP.primalOptVal_def, extProb.extPrimalOptVal_def]
  refine le_antisymm (csSup_le hne_epi (extProb.toEpigraphRCP_primalObjSet_le hassu))
    (csSup_le ⟨_, (extProb.mem_extPrimalObjSet_iff).mpr ⟨xS, pS, hfeasS, rfl⟩⟩ ?_)
  rintro _ ⟨x, p, hfeas, rfl⟩
  let z : Fin (N + 1) → ℝ := Fin.snoc (extProb.r x) (extProb.negRisk0NegF0 p)
  have hg0_le : extProb.g0 x ≤ extProb.epiValue (fun i ↦ z i.castSucc) := le_csSup
    (extProb.bddAbove_epiObjSet hassu _)
    ⟨x, hfeas.1, fun i ↦ by simp [z, Fin.snoc_castSucc], hfeas.2.2.2, rfl⟩
  have hobj_le : extProb.extObjective x p ≤ extProb.toEpigraphRCP.g0 z := by
    rw [extProb.extObjective_eq_add_negRisk0NegF0, toEpigraphRCP_g0_apply]
    linarith [show z (Fin.last N) = extProb.negRisk0NegF0 p from Fin.snoc_last _ _]
  exact hobj_le.trans (le_csSup hbdd_epi ((extProb.toEpigraphRCP.mem_primalObjSet_iff).mpr
    ⟨z, p, extProb.toEpigraphRCP_feasible_of_extFeasible hfeas, rfl⟩))

/-- `ExtendedAssumption1` implies `Assumption1` for `toEpigraphRCP`. -/
theorem toEpigraphRCP_assumption1 (hassu : extProb.ExtendedAssumption1) :
    extProb.toEpigraphRCP.Assumption1 where
  isProbabilityMeasure := hassu.isProbabilityMeasure
  concave_g0 := extProb.concaveOn_epiValue hassu
  concave_g := fun j ↦ Fin.elim0 j
  convex_serviceSet := extProb.convex_epiServiceSet hassu
  decomposable_policySet := hassu.decomposable_policySet
  isAtomless_P := hassu.isAtomless_P
  integrable_f := fun p hp ↦ by
    rw [toEpigraphRCP_P, integrable_pi_iff]
    refine Fin.lastCases ?_ fun i ↦ ?_
    · simpa [toEpigraphRCP_f_apply, Fin.snoc_last] using hassu.integrable_f0 hp
    · simpa [toEpigraphRCP_f_apply, Fin.snoc_castSucc] using
        (integrable_pi_iff.mp (hassu.integrable_f hp)) i
  slater := by
    obtain ⟨xS, hxS, pS, hpS, hSr, hSg⟩ := hassu.slater
    let zS : Fin (N + 1) → ℝ := Fin.snoc (extProb.r xS) (extProb.negRisk0NegF0 pS - 1)
    refine ⟨zS, ?_, pS, hpS, Fin.lastCases ?_ fun i ↦ ?_, fun j ↦ Fin.elim0 j⟩
    · rw [toEpigraphRCP_serviceSet, extProb.mem_epiServiceSet_iff]
      exact ⟨xS, hxS, fun i ↦ by simp [zS, Fin.snoc_castSucc], fun j ↦ (hSg j).le⟩
    · rw [toEpigraphRCP_negRiskNegF_last]; simp [zS, Fin.snoc_last]
    · rw [toEpigraphRCP_negRiskNegF_castSucc]; simpa [zS, Fin.snoc_castSucc] using hSr i
  bddAbove_primalObjSet := ⟨extProb.extPrimalOptVal, extProb.toEpigraphRCP_primalObjSet_le hassu⟩

/-- $L^1(\mathrm{P})$-precompactness of dual risk envelopes for $\rho_1, \dots, \rho_N$ and
$\rho_0$. -/
def ExtendedRiskEnvelopesL1Compact : Prop :=
  extProb.RiskEnvelopesL1Compact ∧ extProb.ρ0.HasL1PrecompactDualEnvelope
theorem extendedRiskEnvelopesL1Compact_def : extProb.ExtendedRiskEnvelopesL1Compact =
    (extProb.RiskEnvelopesL1Compact ∧ extProb.ρ0.HasL1PrecompactDualEnvelope) := by rfl
@[simp] theorem extendedRiskEnvelopesL1Compact_iff : extProb.ExtendedRiskEnvelopesL1Compact ↔
    extProb.RiskEnvelopesL1Compact ∧ extProb.ρ0.HasL1PrecompactDualEnvelope := by exact Iff.rfl

/-- `ExtendedRiskEnvelopesL1Compact` lifts to `RiskEnvelopesL1Compact` on `toEpigraphRCP`. -/
theorem toEpigraphRCP_riskEnvelopesL1Compact (hl1 : extProb.ExtendedRiskEnvelopesL1Compact) :
    extProb.toEpigraphRCP.RiskEnvelopesL1Compact := by
  rw [RiskConstrainedProgram.riskEnvelopesL1Compact_iff]
  rw [extendedRiskEnvelopesL1Compact_iff, RiskConstrainedProgram.riskEnvelopesL1Compact_iff] at hl1
  exact Fin.lastCases ((extProb.toEpigraphRCP_ρ_hasL1Precompact_last).mpr hl1.2)
    fun i ↦ (extProb.toEpigraphRCP_ρ_hasL1Precompact_castSucc i).mpr (hl1.1 i)

/-- Strong duality for `toEpigraphRCP` under `ExtendedAssumption1` and
`ExtendedRiskEnvelopesL1Compact`. -/
theorem toEpigraphRCP_strong_duality_repaired (hassu : extProb.ExtendedAssumption1)
    (hl1 : extProb.ExtendedRiskEnvelopesL1Compact) :
    ∃ (lam : Fin (N + 1) → ℝ) (mu : Fin 0 → ℝ),
      (∀ i, 0 ≤ lam i) ∧ (∀ j, 0 ≤ mu j) ∧
      (∀ z ∈ extProb.toEpigraphRCP.serviceSet, ∀ p ∈ extProb.toEpigraphRCP.policySet,
        extProb.toEpigraphRCP.lagrangian z p lam mu ≤ extProb.toEpigraphRCP.primalOptVal) ∧
      extProb.toEpigraphRCP.dualFun lam mu = extProb.toEpigraphRCP.primalOptVal ∧
      extProb.toEpigraphRCP.primalOptVal = extProb.toEpigraphRCP.dualOptVal :=
  extProb.toEpigraphRCP.thm_main_repaired (extProb.toEpigraphRCP_assumption1 hassu)
    (extProb.toEpigraphRCP_riskEnvelopesL1Compact hl1)

/-- Perturbed utility-constraint hypograph set $\mathcal{C}_{\mathrm{ext}} \subseteq
\mathbb{R} \times \mathbb{R}^{N_{\boldsymbol{g}}} \times \mathbb{R}^N$. -/
def extUtilityConstraintSet : Set (ℝ × (Fin ng → ℝ) × (Fin N → ℝ)) :=
  { w | ∃ x ∈ extProb.serviceSet, ∃ p ∈ extProb.policySet, w.1 ≤ extProb.extObjective x p ∧
      (∀ j, w.2.1 j ≤ extProb.g x j) ∧
      (∀ i, w.2.2 i ≤ extProb.negRiskNegF p i - extProb.r x i) }
@[simp] theorem mem_extUtilityConstraintSet_iff {w : ℝ × (Fin ng → ℝ) × (Fin N → ℝ)} :
    w ∈ extProb.extUtilityConstraintSet ↔ ∃ x ∈ extProb.serviceSet, ∃ p ∈ extProb.policySet,
      w.1 ≤ extProb.extObjective x p ∧ (∀ j, w.2.1 j ≤ extProb.g x j) ∧
      (∀ i, w.2.2 i ≤ extProb.negRiskNegF p i - extProb.r x i) := by exact Iff.rfl

/-- Downward closure of `extUtilityConstraintSet`. -/
theorem mem_extUtilityConstraintSet_of_le {w w' : ℝ × (Fin ng → ℝ) × (Fin N → ℝ)}
    (hw : w ∈ extProb.extUtilityConstraintSet) (h1 : w'.1 ≤ w.1)
    (h21 : ∀ j, w'.2.1 j ≤ w.2.1 j) (h22 : ∀ i, w'.2.2 i ≤ w.2.2 i) :
    w' ∈ extProb.extUtilityConstraintSet := by
  rcases hw with ⟨x, hxX, p, hpP, hw1, hw21, hw22⟩
  exact ⟨x, hxX, p, hpP, h1.trans hw1, fun j ↦ (h21 j).trans (hw21 j),
    fun i ↦ (h22 i).trans (hw22 i)⟩

private theorem extUtilityConstraintSet_le_extPrimalOptVal
    (hassu : extProb.ExtendedAssumption1) :
    ∀ w ∈ extProb.extUtilityConstraintSet,
      (∀ j, 0 ≤ w.2.1 j) → (∀ i, 0 ≤ w.2.2 i) → w.1 ≤ extProb.extPrimalOptVal := by
  intro w hw hw21 hw22
  rcases (extProb.mem_extUtilityConstraintSet_iff).mp hw with ⟨x, hxX, p, hpP, hw1, hwg, hwr⟩
  have hfeas : extProb.IsExtPrimalFeasible x p := (extProb.isExtPrimalFeasible_iff).mpr
    ⟨hxX, hpP, fun i ↦ by linarith [hw22 i, hwr i], fun j ↦ (hw21 j).trans (hwg j)⟩
  rw [extProb.extPrimalOptVal_def]
  exact hw1.trans (le_csSup hassu.bddAbove_extPrimalObjSet
    ((extProb.mem_extPrimalObjSet_iff).mpr ⟨x, p, hfeas, rfl⟩))

/-- Under `ExtendedAssumption1`, $(\mathsf{P}^*, \mathbf{0}, \mathbf{0}) \notin
\mathrm{int}(\mathrm{cl}(\mathcal{C}_{\mathrm{ext}}))$. -/
theorem extPrimalOptTuple_not_mem_interior_closure (hassu : extProb.ExtendedAssumption1) :
    (extProb.extPrimalOptVal, (0 : Fin ng → ℝ), (0 : Fin N → ℝ)) ∉
      interior (closure extProb.extUtilityConstraintSet) :=
  not_mem_interior_closure_of_le_opt (extProb.extUtilityConstraintSet_le_extPrimalOptVal hassu)

/-- Strong duality for `ExtendedRCP` under `ExtendedAssumption1` whenever
$\mathrm{cl}(\mathcal{C}_{\mathrm{ext}})$ is convex. -/
theorem strong_duality_of_convex_closure (hassu : extProb.ExtendedAssumption1)
    (hconv : Convex ℝ (closure extProb.extUtilityConstraintSet)) :
    ∃ (lam : Fin N → ℝ) (mu : Fin ng → ℝ),
      (∀ i, 0 ≤ lam i) ∧ (∀ j, 0 ≤ mu j) ∧
      (∀ x ∈ extProb.serviceSet, ∀ p ∈ extProb.policySet,
        extProb.extLagrangian x p lam mu ≤ extProb.extPrimalOptVal) ∧
      extProb.extDualFun lam mu = extProb.extPrimalOptVal ∧
      extProb.extPrimalOptVal = extProb.extDualOptVal := by
  obtain ⟨xS, hxS, pS, hpS, hSr, hSg⟩ := hassu.slater
  have hwS_mem : (extProb.extObjective xS pS, extProb.g xS,
      fun i ↦ extProb.negRiskNegF pS i - extProb.r xS i) ∈ extProb.extUtilityConstraintSet :=
    (extProb.mem_extUtilityConstraintSet_iff).mpr
      ⟨xS, hxS, pS, hpS, le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  obtain ⟨lam, mu, hlam_nn, hmu_nn, hsep⟩ := exists_nonneg_multipliers_of_convex_closure
    (fun _ _ hw h1 h21 h22 ↦ extProb.mem_extUtilityConstraintSet_of_le hw h1 h21 h22)
    (extProb.extUtilityConstraintSet_le_extPrimalOptVal hassu)
    hwS_mem hSg (fun i ↦ sub_pos.mpr (hSr i)) hconv
  have hlag_le : ∀ x ∈ extProb.serviceSet, ∀ p ∈ extProb.policySet,
      extProb.extLagrangian x p lam mu ≤ extProb.extPrimalOptVal := fun x hxX p hpP ↦ by
    have hw_mem : (extProb.extObjective x p, extProb.g x,
        fun i ↦ extProb.negRiskNegF p i - extProb.r x i) ∈ extProb.extUtilityConstraintSet :=
      (extProb.mem_extUtilityConstraintSet_iff).mpr
        ⟨x, hxX, p, hpP, le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    simpa [extProb.extLagrangian_def] using hsep _ hw_mem
  have hlag_bdd : ∀ v ∈ extProb.extLagrangianSet lam mu, v ≤ extProb.extPrimalOptVal :=
    fun _ ⟨x, hxX, p, hpP, hEq⟩ ↦ hEq ▸ hlag_le x hxX p hpP
  have hbdd_lag : BddAbove (extProb.extLagrangianSet lam mu) := ⟨_, hlag_bdd⟩
  have hfeasS : extProb.IsExtPrimalFeasible xS pS :=
    (extProb.isExtPrimalFeasible_iff).mpr ⟨hxS, hpS, fun i ↦ (hSr i).le, fun j ↦ (hSg j).le⟩
  have hdual_le : extProb.extDualFun lam mu ≤ extProb.extPrimalOptVal := by
    rw [extProb.extDualFun_def]
    exact csSup_le ⟨_, (extProb.mem_extLagrangianSet_iff).mpr ⟨xS, hxS, pS, hpS, rfl⟩⟩ hlag_bdd
  have hdual_eq : extProb.extDualFun lam mu = extProb.extPrimalOptVal := le_antisymm hdual_le
    (extProb.extPrimalOptVal_le_extDualFun hfeasS hlam_nn hmu_nn hbdd_lag)
  have hdualObj_mem : extProb.extDualFun lam mu ∈ extProb.extDualObjSet :=
    (extProb.mem_extDualObjSet_iff).mpr ⟨lam, mu, hlam_nn, hmu_nn, hbdd_lag, rfl⟩
  have hopt_le_dual : extProb.extDualOptVal ≤ extProb.extDualFun lam mu := by
    rw [extProb.extDualOptVal_def]
    exact csInf_le ⟨extProb.extPrimalOptVal, fun _ ⟨_, _, h1, h2, h3, h4⟩ ↦
      h4 ▸ extProb.extPrimalOptVal_le_extDualFun hfeasS h1 h2 h3⟩ hdualObj_mem
  exact ⟨lam, mu, hlam_nn, hmu_nn, hlag_le, hdual_eq,
    le_antisymm (extProb.extPrimalOptVal_le_extDualOptVal hfeasS ⟨_, hdualObj_mem⟩)
      (hopt_le_dual.trans_eq hdual_eq)⟩

/-- Under `ExtendedAssumption1` and `ExtendedRiskEnvelopesL1Compact`,
$\mathrm{cl}(\mathcal{C}_{\mathrm{ext}})$ is convex for any component-wise convex
$\boldsymbol{r}$. -/
theorem convex_closure_extUtilityConstraintSet (hassu : extProb.ExtendedAssumption1)
    (hl1 : extProb.ExtendedRiskEnvelopesL1Compact) :
    Convex ℝ (closure extProb.extUtilityConstraintSet) := by
  have hprob : IsProbabilityMeasure extProb.toEpigraphRCP.P := hassu.isProbabilityMeasure
  have hatom : IsAtomless extProb.toEpigraphRCP.P := hassu.isAtomless_P
  have hassu_epi := extProb.toEpigraphRCP_assumption1 hassu
  have hl1_epi := extProb.toEpigraphRCP_riskEnvelopesL1Compact hl1
  refine Convex.closure_of_forall_segment_subset_closure ?_
  intro u hu v hv α β hα0 hβ0 hαβ
  have hα1 : α ≤ 1 := by linarith
  obtain rfl : β = 1 - α := by linarith
  obtain ⟨x, hxX, p, hpP, hu0, hu1, hu2⟩ := (extProb.mem_extUtilityConstraintSet_iff).mp hu
  obtain ⟨x', hx'X, p', hp'P, hv0, hv1, hv2⟩ := (extProb.mem_extUtilityConstraintSet_iff).mp hv
  rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨pHat, hpHat, hpHat_risk⟩ :=
    extProb.toEpigraphRCP.exists_policy_approx_risk_concave_of_decomposable
      hassu_epi.decomposable_policySet hassu_epi.integrable_f hl1_epi hpP hp'P hα0 hα1
      (half_pos hε)
  rw [toEpigraphRCP_policySet] at hpHat
  have hpHat0 : α * extProb.negRisk0NegF0 p + (1 - α) * extProb.negRisk0NegF0 p' - ε / 2 <
      extProb.negRisk0NegF0 pHat := by
    simpa only [toEpigraphRCP_negRiskNegF_last] using hpHat_risk (Fin.last N)
  have hpHati : ∀ i : Fin N,
      α * extProb.negRiskNegF p i + (1 - α) * extProb.negRiskNegF p' i - ε / 2 <
        extProb.negRiskNegF pHat i := fun i ↦ by
    simpa only [toEpigraphRCP_negRiskNegF_castSucc] using hpHat_risk i.castSucc
  let xHat : Fin N → ℝ := α • x + (1 - α) • x'
  let w : ℝ × (Fin ng → ℝ) × (Fin N → ℝ) :=
    (α * u.1 + (1 - α) * v.1 - ε / 2, fun j ↦ α * u.2.1 j + (1 - α) * v.2.1 j,
     fun i ↦ α * u.2.2 i + (1 - α) * v.2.2 i - ε / 2)
  have hw_mem : w ∈ extProb.extUtilityConstraintSet := by
    rw [extProb.mem_extUtilityConstraintSet_iff]
    refine ⟨xHat, hassu.convex_serviceSet hxX hx'X hα0 (sub_nonneg.mpr hα1) (by ring),
      pHat, hpHat, ?_, fun j ↦ ?_, fun i ↦ ?_⟩
    · have hconc : α * extProb.g0 x + (1 - α) * extProb.g0 x' ≤ extProb.g0 xHat :=
        hassu.concave_g0.2 hxX hx'X hα0 (sub_nonneg.mpr hα1) (by ring)
      rw [extProb.extObjective_eq_add_negRisk0NegF0] at hu0 hv0 ⊢
      dsimp only [w]; nlinarith [hu0, hv0, hconc, hpHat0, hα0, hα1]
    · have hconc : α * extProb.g x j + (1 - α) * extProb.g x' j ≤ extProb.g xHat j :=
        (hassu.concave_g j).2 hxX hx'X hα0 (sub_nonneg.mpr hα1) (by ring)
      dsimp only [w]; nlinarith [hu1 j, hv1 j, hconc, hα0, hα1]
    · have hconv : extProb.r xHat i ≤ α * extProb.r x i + (1 - α) * extProb.r x' i :=
        (hassu.convex_r i).2 hxX hx'X hα0 (sub_nonneg.mpr hα1) (by ring)
      dsimp only [w]; nlinarith [hu2 i, hv2 i, hconv, hpHati i, hα0, hα1]
  refine ⟨w, hw_mem, ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hε, dist_pi_lt_iff hε]
  refine ⟨?_, ⟨fun _ ↦ by simpa [w] using hε, fun i ↦ ?_⟩⟩ <;>
    simpa [w, Real.dist_eq, abs_of_pos hε] using half_lt_self hε

/-- Strong duality for `ExtendedRCP` under `ExtendedAssumption1` and
`ExtendedRiskEnvelopesL1Compact` for any component-wise convex $\boldsymbol{r}$ and $\rho_0$. -/
theorem strong_duality_repaired (hassu : extProb.ExtendedAssumption1)
    (hl1 : extProb.ExtendedRiskEnvelopesL1Compact) :
    ∃ (lam : Fin N → ℝ) (mu : Fin ng → ℝ),
      (∀ i, 0 ≤ lam i) ∧ (∀ j, 0 ≤ mu j) ∧
      (∀ x ∈ extProb.serviceSet, ∀ p ∈ extProb.policySet,
        extProb.extLagrangian x p lam mu ≤ extProb.extPrimalOptVal) ∧
      extProb.extDualFun lam mu = extProb.extPrimalOptVal ∧
      extProb.extPrimalOptVal = extProb.extDualOptVal :=
  extProb.strong_duality_of_convex_closure hassu
    (extProb.convex_closure_extUtilityConstraintSet hassu hl1)

/-- Unconditional strong duality for `ExtendedRCP` when $\rho_1, \dots, \rho_N$ and $\rho_0$
admit singleton dual risk envelopes. -/
theorem strong_duality_of_singleton_envelopes (hassu : extProb.ExtendedAssumption1)
    (hsing : ∀ i : Fin N, (extProb.ρ i).HasSingletonDualEnvelope)
    (hsing0 : extProb.ρ0.HasSingletonDualEnvelope) :
    ∃ (lam : Fin N → ℝ) (mu : Fin ng → ℝ),
      (∀ i, 0 ≤ lam i) ∧ (∀ j, 0 ≤ mu j) ∧
      (∀ x ∈ extProb.serviceSet, ∀ p ∈ extProb.policySet,
        extProb.extLagrangian x p lam mu ≤ extProb.extPrimalOptVal) ∧
      extProb.extDualFun lam mu = extProb.extPrimalOptVal ∧
      extProb.extPrimalOptVal = extProb.extDualOptVal :=
  extProb.strong_duality_repaired hassu
    ((extProb.extendedRiskEnvelopesL1Compact_iff).mpr
      ⟨(extProb.toRiskConstrainedProgram.riskEnvelopesL1Compact_iff).mpr
          fun i ↦ (hsing i).hasL1PrecompactDualEnvelope,
       hsing0.hasL1PrecompactDualEnvelope⟩)

/-- Unconditional strong duality for `ExtendedRCP` in the risk-neutral expectation setting
($\rho_i = \mathbb{E}_{\mathrm{P}}$ and $\rho_0 = \mathbb{E}_{\mathrm{P}}$). -/
theorem strong_duality_expectation (hassu : extProb.ExtendedAssumption1)
    (hexp : ∀ i : Fin N, extProb.ρ i = expectationRisk extProb.P)
    (hexp0 : extProb.ρ0 = expectationRisk extProb.P) :
    ∃ (lam : Fin N → ℝ) (mu : Fin ng → ℝ),
      (∀ i, 0 ≤ lam i) ∧ (∀ j, 0 ≤ mu j) ∧
      (∀ x ∈ extProb.serviceSet, ∀ p ∈ extProb.policySet,
        extProb.extLagrangian x p lam mu ≤ extProb.extPrimalOptVal) ∧
      extProb.extDualFun lam mu = extProb.extPrimalOptVal ∧
      extProb.extPrimalOptVal = extProb.extDualOptVal :=
  extProb.strong_duality_of_singleton_envelopes hassu
    (fun i ↦ (hexp i).symm ▸ hasSingletonDualEnvelope_expectationRisk extProb.P)
    (hexp0.symm ▸ hasSingletonDualEnvelope_expectationRisk extProb.P)

end ExtendedRCP

end Papers.arxiv_2312_01110
