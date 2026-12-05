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

public import PaperLib.MeasureTheory.Measure.Atomless
public import Papers.arxiv_2312_01110.DualRiskRepresentation

import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Risk-Constrained Functional Programming Setup (`(RCP)`)

This module formalizes decomposable policy sets, problem `(RCP)` (`\eqref{eq:Base}`), weak duality,
and Assumption 1 from Section II (`\label{II}`, `article.tex:186–234`)
of Kalogerias and Pougkakiotis, *"Strong Duality Relations in Nonconvex Risk-Constrained Learning"*
(`arXiv:2312.01110v1`, `article.tex`):

1. **Decomposable policy spaces (`switchPolicy`, `IsDecomposablePolicySet`,
   `article.tex:224, 283`)**: closure under Borel piecewise switching
   $\mathbf{1}_E \boldsymbol{p}_1 + \mathbf{1}_{E^c} \boldsymbol{p}_2$.
2. **Risk-constrained nonconvex functional program (`RiskConstrainedProgram`, `\eqref{eq:Base}`,
   `article.tex:192–215`)**: built directly on real-valued convex, $L^1(\mathrm{P})$-lower-
   semicontinuous, positively homogeneous risk functionals
   `ρ : Fin N → ConvexLscPosHomRisk P`, together with the constructor
   `RiskConstrainedProgram.ofRandomElement` bridging an ambient probability space
   $(\Omega, \mathscr{F}, \mu)$ and random element $\boldsymbol{H} : \Omega \to \mathcal{H}$ with
   induced measure $\mathrm{P} = \mu.\mathrm{map}\,\boldsymbol{H}$ (`article.tex:187–189`).
3. **Weak duality and Assumption 1 (`\label{assu:Assumption}`, `article.tex:219–230`)**:
   Lagrangian duality (`lagrangian`, `dualFun`, `dualOptVal`), weak duality
   (`primalOptVal_le_dualOptVal`), `Assumption1`, and the perturbed utility-constraint hypograph
   set $\mathcal{C}$ (`utilityConstraintSet`).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2312_01110

section DecomposablePolicies

/-- Piecewise switched policy $\mathbf{1}_E(\boldsymbol{h}) \boldsymbol{p}_1(\boldsymbol{h}) +
\mathbf{1}_{E^c}(\boldsymbol{h}) \boldsymbol{p}_2(\boldsymbol{h})$ on an event $E$. -/
noncomputable def switchPolicy {α β : Type*} (E : Set α) (p₁ p₂ : α → β) : α → β := by
  classical
  exact E.piecewise p₁ p₂

@[simp]
theorem switchPolicy_of_mem {α β : Type*} {E : Set α} (p₁ p₂ : α → β) {h : α} (hh : h ∈ E) :
    switchPolicy E p₁ p₂ h = p₁ h := by
  classical
  change E.piecewise p₁ p₂ h = p₁ h
  exact Set.piecewise_eq_of_mem _ _ _ hh

@[simp]
theorem switchPolicy_of_notMem {α β : Type*} {E : Set α} (p₁ p₂ : α → β) {h : α} (hh : h ∉ E) :
    switchPolicy E p₁ p₂ h = p₂ h := by
  classical
  change E.piecewise p₁ p₂ h = p₂ h
  exact Set.piecewise_eq_of_notMem _ _ _ hh

theorem Measurable.switchPolicy {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {E : Set α} (hE : MeasurableSet E) {p₁ p₂ : α → β}
    (hp₁ : Measurable p₁) (hp₂ : Measurable p₂) :
    Measurable (switchPolicy E p₁ p₂) := by
  classical
  change Measurable (E.piecewise p₁ p₂)
  exact Measurable.piecewise hE hp₁ hp₂

/-- Decomposability of a policy space $\Pi \subseteq (\mathcal{H} \to \mathbf{R})$
(`article.tex:224, 283`): for any two policies $\boldsymbol{p}_1, \boldsymbol{p}_2 \in \Pi$ and any
Borel measurable event $E \subseteq \mathcal{H}$, the piecewise policy
$\boldsymbol{h} \mapsto \mathbf{1}_E(\boldsymbol{h}) \boldsymbol{p}_1(\boldsymbol{h}) +
\mathbf{1}_{E^c}(\boldsymbol{h}) \boldsymbol{p}_2(\boldsymbol{h})$ belongs to $\Pi$. -/
def IsDecomposablePolicySet {nH np : ℕ} (policySet : Set ((Fin nH → ℝ) → (Fin np → ℝ))) : Prop :=
  ∀ ⦃p₁⦄, p₁ ∈ policySet → ∀ ⦃p₂⦄, p₂ ∈ policySet → ∀ ⦃E : Set (Fin nH → ℝ)⦄,
    MeasurableSet E → switchPolicy E p₁ p₂ ∈ policySet

theorem isDecomposablePolicySet_def {nH np : ℕ}
    (policySet : Set ((Fin nH → ℝ) → (Fin np → ℝ))) :
    IsDecomposablePolicySet policySet =
      (∀ ⦃p₁⦄, p₁ ∈ policySet → ∀ ⦃p₂⦄, p₂ ∈ policySet → ∀ ⦃E : Set (Fin nH → ℝ)⦄,
        MeasurableSet E → switchPolicy E p₁ p₂ ∈ policySet) := by rfl

@[simp]
theorem isDecomposablePolicySet_iff {nH np : ℕ}
    {policySet : Set ((Fin nH → ℝ) → (Fin np → ℝ))} :
    IsDecomposablePolicySet policySet ↔
      ∀ ⦃p₁⦄, p₁ ∈ policySet → ∀ ⦃p₂⦄, p₂ ∈ policySet → ∀ ⦃E : Set (Fin nH → ℝ)⦄,
        MeasurableSet E → switchPolicy E p₁ p₂ ∈ policySet :=
  Iff.rfl

/-- The full space of Borel measurable policies $\{ \boldsymbol{p} : \mathcal{H} \to \mathbf{R}
\mid \text{Measurable }\boldsymbol{p} \}$ is decomposable. -/
theorem isDecomposablePolicySet_measurable (nH np : ℕ) :
    IsDecomposablePolicySet { p : (Fin nH → ℝ) → (Fin np → ℝ) | Measurable p } := by
  intro p₁ hp₁ p₂ hp₂ E hE
  exact Measurable.switchPolicy hE hp₁ hp₂

end DecomposablePolicies

section RiskConstrainedFunctionalProgram

/-- **Risk-Constrained Nonconvex Functional Program `(RCP)` (`\eqref{eq:Base}`,
`article.tex:192–215`)**:
$$\begin{array}{rl}
\underset{\boldsymbol{x}, \boldsymbol{p}(\cdot)}{\mathrm{maximize}} & g^o(\boldsymbol{x}) \\
\mathrm{subject\,to} & \boldsymbol{x} \le -\boldsymbol{\rho}(-\boldsymbol{f}(\boldsymbol{p}(
  \boldsymbol{H}), \boldsymbol{H})) \\
& \boldsymbol{g}(\boldsymbol{x}) \ge \mathbf{0} \\
& (\boldsymbol{x}, \boldsymbol{p}) \in \mathcal{X} \times \Pi
\end{array}$$
where $\rho_i : \mathcal{L}_1(\mathrm{P}, \mathbb{R}) \to \mathbb{R}$ are finite-valued convex,
lower-semicontinuous, positively homogeneous risk measures acting component-wise via
$\rho_i(\boldsymbol{Z}) = \rho_i(Z_i)$ (`article.tex:206–214`). -/
structure RiskConstrainedProgram (nH np N ng : ℕ) where
  /-- Induced Borel probability measure $\mathrm{P} \equiv \mathrm{P}_{\boldsymbol{H}}$ on
  $\mathcal{H} = \mathbb{R}^{N_{\boldsymbol{H}}}$ (`article.tex:189`). -/
  P : Measure (Fin nH → ℝ)
  /-- Concave scalar objective utility $g^o : \mathbb{R}^N \to \mathbb{R}$ (`article.tex:200`). -/
  g0 : (Fin N → ℝ) → ℝ
  /-- Concave vector constraint utility $\boldsymbol{g} : \mathbb{R}^N \to
  \mathbb{R}^{N_{\boldsymbol{g}}}$ (`article.tex:201`). -/
  g : (Fin N → ℝ) → (Fin ng → ℝ)
  /-- Nonconvex policy quality function $\boldsymbol{f} : \mathbf{R} \times \mathcal{H} \to
  \mathbf{C}$ (`article.tex:203`). -/
  f : (Fin np → ℝ) → (Fin nH → ℝ) → (Fin N → ℝ)
  /-- Component-wise real-valued convex, lower-semicontinuous, positively homogeneous risk
  measures $\rho_i : \mathcal{L}_1(\mathrm{P}, \mathbb{R}) \to \mathbb{R}$
  (`article.tex:206–214`). -/
  ρ : Fin N → ConvexLscPosHomRisk P
  /-- Finite-dimensional service feasible set $\mathcal{X} \subseteq \mathbb{R}^N$
  (`article.tex:215`). -/
  serviceSet : Set (Fin N → ℝ)
  /-- Infinite-dimensional policy feasible set $\Pi \subseteq (\mathcal{H} \to \mathbf{R})$
  (`article.tex:215`). -/
  policySet : Set ((Fin nH → ℝ) → (Fin np → ℝ))

namespace RiskConstrainedProgram

/-- Construct `(RCP)` directly from an ambient probability space $(\Omega, \mathscr{F}, \mu)$ and
random element $\boldsymbol{H} : \Omega \to \mathcal{H}$ with induced law
$\mathrm{P}_{\boldsymbol{H}} = \mu.\mathrm{map}\,\boldsymbol{H}$ (`article.tex:187–189`). -/
noncomputable def ofRandomElement {Ω : Type*} [MeasurableSpace Ω]
    {nH np N ng : ℕ} (μ : Measure Ω) (H : Ω → (Fin nH → ℝ))
    (g0 : (Fin N → ℝ) → ℝ) (g : (Fin N → ℝ) → (Fin ng → ℝ))
    (f : (Fin np → ℝ) → (Fin nH → ℝ) → (Fin N → ℝ))
    (ρ : Fin N → ConvexLscPosHomRisk (μ.map H))
    (serviceSet : Set (Fin N → ℝ))
    (policySet : Set ((Fin nH → ℝ) → (Fin np → ℝ))) :
    RiskConstrainedProgram nH np N ng where
  P := μ.map H
  g0 := g0
  g := g
  f := f
  ρ := ρ
  serviceSet := serviceSet
  policySet := policySet

theorem ofRandomElement_P {Ω : Type*} [MeasurableSpace Ω] {nH np N ng : ℕ}
    (μ : Measure Ω) (H : Ω → (Fin nH → ℝ)) (g0 : (Fin N → ℝ) → ℝ)
    (g : (Fin N → ℝ) → (Fin ng → ℝ)) (f : (Fin np → ℝ) → (Fin nH → ℝ) → (Fin N → ℝ))
    (ρ : Fin N → ConvexLscPosHomRisk (μ.map H)) (serviceSet : Set (Fin N → ℝ))
    (policySet : Set ((Fin nH → ℝ) → (Fin np → ℝ))) :
    (ofRandomElement μ H g0 g f ρ serviceSet policySet).P = μ.map H := by rfl

theorem integrable_f_comp_iff {Ω : Type*} [MeasurableSpace Ω] {nH np N : ℕ}
    {μ : Measure Ω} {H : Ω → (Fin nH → ℝ)} (hH : Measurable H)
    {f : (Fin np → ℝ) → (Fin nH → ℝ) → (Fin N → ℝ)} {p : (Fin nH → ℝ) → (Fin np → ℝ)}
    (hf : AEStronglyMeasurable (fun h ↦ f (p h) h) (μ.map H)) :
    Integrable (fun ω ↦ f (p (H ω)) (H ω)) μ ↔ Integrable (fun h ↦ f (p h) h) (μ.map H) :=
  (integrable_map_measure hf hH.aemeasurable).symm

variable {nH np N ng : ℕ} (prob : RiskConstrainedProgram nH np N ng)

/-- Component-wise vector risk measure $\boldsymbol{\rho}(\boldsymbol{Z})_i = \rho_i(Z_i)$
(`article.tex:212–214`). -/
noncomputable def vectorRisk (Z : (Fin nH → ℝ) → (Fin N → ℝ)) (i : Fin N) : ℝ :=
  (prob.ρ i).eval (fun h ↦ Z h i)

theorem vectorRisk_def (Z : (Fin nH → ℝ) → (Fin N → ℝ)) (i : Fin N) :
    prob.vectorRisk Z i = (prob.ρ i).eval (fun h ↦ Z h i) := by rfl

@[simp]
theorem vectorRisk_apply (Z : (Fin nH → ℝ) → (Fin N → ℝ)) (i : Fin N) :
    prob.vectorRisk Z i = (prob.ρ i).eval (fun h ↦ Z h i) := by rfl

/-- Risk-adjusted service term $-\rho_i(-f_i(\boldsymbol{p}(\boldsymbol{H}), \boldsymbol{H}))$
appearing on the right-hand side of the first constraint in `\eqref{eq:Base}`. -/
noncomputable def negRiskNegF (p : (Fin nH → ℝ) → (Fin np → ℝ)) (i : Fin N) : ℝ :=
  -(prob.ρ i).eval (fun h ↦ -prob.f (p h) h i)

theorem negRiskNegF_def (p : (Fin nH → ℝ) → (Fin np → ℝ)) (i : Fin N) :
    prob.negRiskNegF p i = -(prob.ρ i).eval (fun h ↦ -prob.f (p h) h i) := by rfl

@[simp]
theorem negRiskNegF_apply (p : (Fin nH → ℝ) → (Fin np → ℝ)) (i : Fin N) :
    prob.negRiskNegF p i = -(prob.ρ i).eval (fun h ↦ -prob.f (p h) h i) := by rfl

/-- Primal feasibility of a pair $(\boldsymbol{x}, \boldsymbol{p})$ for `\eqref{eq:Base}`. -/
def IsPrimalFeasible (x : Fin N → ℝ) (p : (Fin nH → ℝ) → (Fin np → ℝ)) : Prop :=
  x ∈ prob.serviceSet ∧ p ∈ prob.policySet ∧ (∀ i : Fin N, x i ≤ prob.negRiskNegF p i) ∧
    (∀ j : Fin ng, 0 ≤ prob.g x j)

theorem isPrimalFeasible_def (x : Fin N → ℝ) (p : (Fin nH → ℝ) → (Fin np → ℝ)) :
    prob.IsPrimalFeasible x p =
      (x ∈ prob.serviceSet ∧ p ∈ prob.policySet ∧ (∀ i : Fin N, x i ≤ prob.negRiskNegF p i) ∧
        (∀ j : Fin ng, 0 ≤ prob.g x j)) := by rfl

@[simp]
theorem isPrimalFeasible_iff {x : Fin N → ℝ} {p : (Fin nH → ℝ) → (Fin np → ℝ)} :
    prob.IsPrimalFeasible x p ↔
      x ∈ prob.serviceSet ∧ p ∈ prob.policySet ∧ (∀ i : Fin N, x i ≤ prob.negRiskNegF p i) ∧
        (∀ j : Fin ng, 0 ≤ prob.g x j) :=
  Iff.rfl

/-- Set of achievable primal objective values $\{ g^o(\boldsymbol{x}) \mid (\boldsymbol{x},
\boldsymbol{p})\text{ feasible for (RCP)} \}$. -/
def primalObjSet : Set ℝ :=
  { v : ℝ | ∃ x p, prob.IsPrimalFeasible x p ∧ v = prob.g0 x }

@[simp]
theorem mem_primalObjSet_iff {v : ℝ} :
    v ∈ prob.primalObjSet ↔ ∃ x p, prob.IsPrimalFeasible x p ∧ v = prob.g0 x :=
  Iff.rfl

/-- Optimal primal value $\mathsf{P}^*$ of `\eqref{eq:Base}` (`article.tex:237`). -/
noncomputable def primalOptVal : ℝ :=
  sSup prob.primalObjSet

theorem primalOptVal_def : prob.primalOptVal = sSup prob.primalObjSet := by rfl

/-- Lagrangian function of `\eqref{eq:Base}` for dual variables $\boldsymbol{\lambda} \in
\mathbb{R}^N_+$ (for $\boldsymbol{x} \le -\boldsymbol{\rho}(-\boldsymbol{f}(\boldsymbol{p}(
\boldsymbol{H}), \boldsymbol{H}))$) and $\boldsymbol{\mu} \in \mathbb{R}^{N_{\boldsymbol{g}}}_+$
(for $\boldsymbol{g}(\boldsymbol{x}) \ge \mathbf{0}$). -/
noncomputable def lagrangian (x : Fin N → ℝ) (p : (Fin nH → ℝ) → (Fin np → ℝ))
    (lam : Fin N → ℝ) (mu : Fin ng → ℝ) : ℝ :=
  prob.g0 x + (∑ i : Fin N, lam i * (prob.negRiskNegF p i - x i)) +
    ∑ j : Fin ng, mu j * prob.g x j

theorem lagrangian_def (x : Fin N → ℝ) (p : (Fin nH → ℝ) → (Fin np → ℝ))
    (lam : Fin N → ℝ) (mu : Fin ng → ℝ) :
    prob.lagrangian x p lam mu =
      prob.g0 x + (∑ i : Fin N, lam i * (prob.negRiskNegF p i - x i)) +
        ∑ j : Fin ng, mu j * prob.g x j := by rfl

/-- Set of Lagrangian values over $(\boldsymbol{x}, \boldsymbol{p}) \in \mathcal{X} \times \Pi$. -/
def lagrangianSet (lam : Fin N → ℝ) (mu : Fin ng → ℝ) : Set ℝ :=
  { v : ℝ | ∃ x ∈ prob.serviceSet, ∃ p ∈ prob.policySet, v = prob.lagrangian x p lam mu }

@[simp]
theorem mem_lagrangianSet_iff {lam : Fin N → ℝ} {mu : Fin ng → ℝ} {v : ℝ} :
    v ∈ prob.lagrangianSet lam mu ↔
      ∃ x ∈ prob.serviceSet, ∃ p ∈ prob.policySet, v = prob.lagrangian x p lam mu :=
  Iff.rfl

/-- Lagrangian dual function $\mathsf{D}(\boldsymbol{\lambda}, \boldsymbol{\mu}) =
\sup_{(\boldsymbol{x}, \boldsymbol{p}) \in \mathcal{X} \times \Pi}
\mathsf{L}(\boldsymbol{x}, \boldsymbol{p}, \boldsymbol{\lambda}, \boldsymbol{\mu})$. -/
noncomputable def dualFun (lam : Fin N → ℝ) (mu : Fin ng → ℝ) : ℝ :=
  sSup (prob.lagrangianSet lam mu)

theorem dualFun_def (lam : Fin N → ℝ) (mu : Fin ng → ℝ) :
    prob.dualFun lam mu = sSup (prob.lagrangianSet lam mu) := by rfl

/-- Set of dual objective values over nonnegative dual variables $\boldsymbol{\lambda} \ge
\mathbf{0}$ and $\boldsymbol{\mu} \ge \mathbf{0}$ where the Lagrangian is bounded above on
$\mathcal{X} \times \Pi$. -/
def dualObjSet : Set ℝ :=
  { d : ℝ | ∃ (lam : Fin N → ℝ) (mu : Fin ng → ℝ),
      (∀ i, 0 ≤ lam i) ∧ (∀ j, 0 ≤ mu j) ∧
      BddAbove (prob.lagrangianSet lam mu) ∧ d = prob.dualFun lam mu }

@[simp]
theorem mem_dualObjSet_iff {d : ℝ} :
    d ∈ prob.dualObjSet ↔
      ∃ (lam : Fin N → ℝ) (mu : Fin ng → ℝ),
        (∀ i, 0 ≤ lam i) ∧ (∀ j, 0 ≤ mu j) ∧
        BddAbove (prob.lagrangianSet lam mu) ∧ d = prob.dualFun lam mu :=
  Iff.rfl

/-- Optimal dual value $\mathsf{D}^* = \inf_{\boldsymbol{\lambda} \ge \mathbf{0},
\boldsymbol{\mu} \ge \mathbf{0}} \mathsf{D}(\boldsymbol{\lambda}, \boldsymbol{\mu})$
(`article.tex:237`). -/
noncomputable def dualOptVal : ℝ :=
  sInf prob.dualObjSet

theorem dualOptVal_def : prob.dualOptVal = sInf prob.dualObjSet := by rfl

/-- For any primal-feasible pair $(\boldsymbol{x}, \boldsymbol{p})$ and nonnegative multipliers
$(\boldsymbol{\lambda}, \boldsymbol{\mu}) \ge \mathbf{0}$,
$g^o(\boldsymbol{x}) \le \mathsf{L}(\boldsymbol{x}, \boldsymbol{p}, \boldsymbol{\lambda},
\boldsymbol{\mu})$. -/
theorem g0_le_lagrangian_of_feasible {x : Fin N → ℝ} {p : (Fin nH → ℝ) → (Fin np → ℝ)}
    (hfeas : prob.IsPrimalFeasible x p) {lam : Fin N → ℝ} {mu : Fin ng → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hmu : ∀ j, 0 ≤ mu j) :
    prob.g0 x ≤ prob.lagrangian x p lam mu := by
  rcases hfeas with ⟨_, _, hxr, hxg⟩
  rw [lagrangian_def]
  have h1 : 0 ≤ ∑ i : Fin N, lam i * (prob.negRiskNegF p i - x i) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam i) (sub_nonneg.mpr (hxr i))
  have h2 : 0 ≤ ∑ j : Fin ng, mu j * prob.g x j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hmu j) (hxg j)
  linarith

/-- **Weak Duality for `(RCP)`**: for any feasible pair $(\boldsymbol{x}_0, \boldsymbol{p}_0)$ and
nonnegative multipliers $(\boldsymbol{\lambda}, \boldsymbol{\mu}) \ge \mathbf{0}$ with bounded
Lagrangian on $\mathcal{X} \times \Pi$, $\mathsf{P}^* \le \mathsf{D}(\boldsymbol{\lambda},
\boldsymbol{\mu})$. -/
theorem primalOptVal_le_dualFun {x₀ : Fin N → ℝ} {p₀ : (Fin nH → ℝ) → (Fin np → ℝ)}
    (hfeas₀ : prob.IsPrimalFeasible x₀ p₀) {lam : Fin N → ℝ} {mu : Fin ng → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hmu : ∀ j, 0 ≤ mu j)
    (hbdd : BddAbove (prob.lagrangianSet lam mu)) :
    prob.primalOptVal ≤ prob.dualFun lam mu := by
  refine csSup_le ⟨prob.g0 x₀, x₀, p₀, hfeas₀, rfl⟩ ?_
  rintro _ ⟨x, p, hfeas, rfl⟩
  exact (prob.g0_le_lagrangian_of_feasible hfeas hlam hmu).trans
    (le_csSup hbdd ⟨x, hfeas.1, p, hfeas.2.1, rfl⟩)

/-- **Weak Duality ($\mathsf{P}^* \le \mathsf{D}^*$)**: if `(RCP)` is primal-feasible and
dual-feasible, then $\mathsf{P}^* \le \mathsf{D}^*$. -/
theorem primalOptVal_le_dualOptVal {x₀ : Fin N → ℝ} {p₀ : (Fin nH → ℝ) → (Fin np → ℝ)}
    (hfeas₀ : prob.IsPrimalFeasible x₀ p₀) (hdual : prob.dualObjSet.Nonempty) :
    prob.primalOptVal ≤ prob.dualOptVal := by
  refine le_csInf hdual ?_
  rintro _ ⟨lam, mu, hlam, hmu, hbdd, rfl⟩
  exact prob.primalOptVal_le_dualFun hfeas₀ hlam hmu hbdd

/-- **Assumption 1 (`\label{assu:Assumption}`, `article.tex:219–230`)**:
1. The utilities $g^o$ and $\boldsymbol{g}$ are concave on $\mathcal{X}$.
2. The service feasible set $\mathcal{X}$ is convex.
3. The policy feasible set $\Pi$ is decomposable.
4. The Borel probability measure $\mathrm{P}$ is nonatomic (`IsAtomless P`).
5. Problem `(RCP)` satisfies Slater's CQ (strict feasibility), with integrable quality functions
   $\boldsymbol{f}(\boldsymbol{p}(\cdot), \cdot) \in \mathcal{L}_1(\mathrm{P}, \mathbf{C})$ on
   $\Pi$ (`article.tex:205`) and finite primal optimum (`BddAbove prob.primalObjSet`). -/
structure Assumption1 : Prop where
  /-- $\mathrm{P}$ is a Borel probability measure (`article.tex:189`). -/
  isProbabilityMeasure : IsProbabilityMeasure prob.P
  /-- Condition 1a: $g^o$ is concave on $\mathcal{X}$ (`article.tex:222`). -/
  concave_g0 : ConcaveOn ℝ prob.serviceSet prob.g0
  /-- Condition 1b: each component $g_j$ of $\boldsymbol{g}$ is concave on $\mathcal{X}$
  (`article.tex:222`). -/
  concave_g : ∀ j : Fin ng, ConcaveOn ℝ prob.serviceSet (fun x ↦ prob.g x j)
  /-- Condition 2: $\mathcal{X}$ is convex (`article.tex:223`). -/
  convex_serviceSet : Convex ℝ prob.serviceSet
  /-- Condition 3: $\Pi$ is decomposable (`article.tex:224`). -/
  decomposable_policySet : IsDecomposablePolicySet prob.policySet
  /-- Condition 4: $\mathrm{P}$ is nonatomic (`article.tex:225–226`). -/
  isAtomless_P : IsAtomless prob.P
  /-- Standing integrability condition $\boldsymbol{f}(\boldsymbol{p}(\cdot), \cdot) \in
  \mathcal{L}_1(\mathrm{P}, \mathbf{C})$ on $\Pi$ (`article.tex:205`). -/
  integrable_f : ∀ ⦃p⦄, p ∈ prob.policySet → Integrable (fun h ↦ prob.f (p h) h) prob.P
  /-- Condition 5: Slater's constraint qualification (strict feasibility, `article.tex:227–228`). -/
  slater : ∃ x ∈ prob.serviceSet, ∃ p ∈ prob.policySet,
    (∀ i : Fin N, x i < prob.negRiskNegF p i) ∧ (∀ j : Fin ng, 0 < prob.g x j)
  /-- Finiteness (upper boundedness) of the primal objective on the feasible set. -/
  bddAbove_primalObjSet : BddAbove prob.primalObjSet

/-- Perturbed utility-constraint hypograph set $\mathcal{C} \subseteq \mathbb{R} \times
\mathbb{R}^{N_{\boldsymbol{g}}} \times \mathbb{R}^N$:
$$\mathcal{C} = \big\{ (z_0, \boldsymbol{z}_1, \boldsymbol{z}_2) \;\big|\; \exists \boldsymbol{x}
\in \mathcal{X},\; \boldsymbol{p} \in \Pi :\; z_0 \le g^o(\boldsymbol{x}),\;
\boldsymbol{z}_1 \le \boldsymbol{g}(\boldsymbol{x}),\;
\boldsymbol{z}_2 \le -\boldsymbol{\rho}(-\boldsymbol{f}(\boldsymbol{p}(\boldsymbol{H}),
\boldsymbol{H})) - \boldsymbol{x} \big\}.$$ -/
def utilityConstraintSet : Set (ℝ × (Fin ng → ℝ) × (Fin N → ℝ)) :=
  { w | ∃ x ∈ prob.serviceSet, ∃ p ∈ prob.policySet,
      w.1 ≤ prob.g0 x ∧
      (∀ j, w.2.1 j ≤ prob.g x j) ∧
      (∀ i, w.2.2 i ≤ prob.negRiskNegF p i - x i) }

@[simp]
theorem mem_utilityConstraintSet_iff {w : ℝ × (Fin ng → ℝ) × (Fin N → ℝ)} :
    w ∈ prob.utilityConstraintSet ↔
      ∃ x ∈ prob.serviceSet, ∃ p ∈ prob.policySet,
        w.1 ≤ prob.g0 x ∧
        (∀ j, w.2.1 j ≤ prob.g x j) ∧
        (∀ i, w.2.2 i ≤ prob.negRiskNegF p i - x i) :=
  Iff.rfl

theorem mem_utilityConstraintSet_of_le {w w' : ℝ × (Fin ng → ℝ) × (Fin N → ℝ)}
    (hw : w ∈ prob.utilityConstraintSet) (h1 : w'.1 ≤ w.1)
    (h21 : ∀ j, w'.2.1 j ≤ w.2.1 j) (h22 : ∀ i, w'.2.2 i ≤ w.2.2 i) :
    w' ∈ prob.utilityConstraintSet := by
  rcases hw with ⟨x, hxX, p, hpP, hw1, hw21, hw22⟩
  exact ⟨x, hxX, p, hpP, h1.trans hw1, fun j ↦ (h21 j).trans (hw21 j),
    fun i ↦ (h22 i).trans (hw22 i)⟩

end RiskConstrainedProgram

end RiskConstrainedFunctionalProgram

end Papers.arxiv_2312_01110
