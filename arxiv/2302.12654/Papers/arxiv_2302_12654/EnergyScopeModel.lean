module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Dubois, Jonathan Dumas, Paolo
   Thiran, Gauthier Limpens, Damien Ernst, "Multi-objective near-optimal necessary conditions
   for multi-sectoral planning", arXiv:2302.12654, https://arxiv.org/abs/2302.12654. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12654.MultiObjective
public import PaperLib.Optimization.LinearProgramming.UnrestrictedDual

import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# EnergyScope TD Multi-Sectoral Planning Formulation and Resource-Group Thresholds

Formalization under standard Lean axioms of the EnergyScope TD linear programming formulation for
multi-sectoral energy transition planning, bi-objective cost vs. invested-energy near-optimal
spaces, relative epsilon-constraint scalarization, Belgian resource and end-use demand parameter
tables, superadditivity of resource-group thresholds, and concrete multi-sector linear programming
benchmarks (both on aggregated resource flows and on combined technology-capacity plus typical-day
hourly resource-flow decision vectors `EstDecisionVar`) demonstrating group necessity without
individual resource necessity, following Dubois, Dumas, Thiran, Limpens, and Ernst
(`arXiv:2302.12654`).

## Main declarations

- `Papers.arxiv_2302_12654.lpFeasibleSpace`,
  `Papers.arxiv_2302_12654.typicalDayWeight`,
  `Papers.arxiv_2302_12654.gwpTot`, `Papers.arxiv_2302_12654.gwpBudgetBelgium2035`,
  `Papers.arxiv_2302_12654.systemCost`, `Papers.arxiv_2302_12654.investedEnergy`,
  `Papers.arxiv_2302_12654.EstDecisionVar`, `Papers.arxiv_2302_12654.EnergyScopeTechRates`,
  `Papers.arxiv_2302_12654.EnergyScopeResRates`,
  `Papers.arxiv_2302_12654.estCostVec`, `Papers.arxiv_2302_12654.estEnergyVec`,
  `Papers.arxiv_2302_12654.estGwpVec`, `Papers.arxiv_2302_12654.eroi`:
  unrestricted-inequality LP feasible polyhedra $A\mathbf{x} \ge \mathbf{b}$, typical-day temporal
  aggregation, greenhouse-gas budget interpolation, linear decision-vector embedding of EnergyScope
  TD objectives and resource sums, constant-FEC equivalence between minimizing $E_{\mathrm{in}}$
  and maximizing $\mathrm{EROI}$, and variable-FEC non-equivalence under distinct technology
  conversion factors.
- `Papers.arxiv_2302_12654.biObj`, `Papers.arxiv_2302_12654.relEpsConstraintFeasible`,
  `Papers.arxiv_2302_12654.relEpsConstraintFeasible_eq_epsilonConstraintSet`,
  `Papers.arxiv_2302_12654.biObjNearOptimalRows`, `Papers.arxiv_2302_12654.biObjNearOptimalRhs`,
  `Papers.arxiv_2302_12654.estResourceGroupVec`,
  `Papers.arxiv_2302_12654.BelgianResource`, `Papers.arxiv_2302_12654.EndUseDemandType`:
  bi-objective $(C_{\mathrm{tot}}, E_{\mathrm{in}})$ formulation, relative $\epsilon$-constraint
  scalarization bridged to `Multiobjective.epsilonConstraintSet` and active relative-deviation
  range characterization, row-stacked LP fiber representation of near-optimal spaces, 22-resource
  endogenous/exogenous partition, and 2035 Belgian resource and end-use demand tables.
- `Papers.arxiv_2302_12654.multiOptimalThreshold_add_le`,
  `Papers.arxiv_2302_12654.alg2Threshold_add_le`,
  `Papers.arxiv_2302_12654.sum_singleton_le_alg2Threshold_indicatorVec`,
  `Papers.arxiv_2302_12654.estdDemo_exogenous_group_necessary_individual_optional`:
  superadditivity of exact and finite-sample near-optimal thresholds across disjoint resource
  groups, and a concrete combined `EstDecisionVar` multi-sector linear programming instance (with
  two capacity-bounded conversion technologies `estdDemoTechRates`, non-uniform typical-day
  clustering `estdDemoThtd`, and the $35\;\mathrm{MtCO}_2\text{-eq/y}$ budget) on which imported
  resources as a group have strictly positive threshold ($195\;\mathrm{TWh/y}$) while every
  individual resource has threshold $0$.

## Source correspondence

Anchored to `main.tex`:
- Section 3.2–3.4 (lines 905–1110): `lpFeasibleSpace`, `typicalDayWeight`,
  `sum_typicalDay_eq_weighted_sum`, `gwpTot`, `gwpBudgetBelgium2035`,
  `belgianGwp2035_linear_interpolation`, `resOpCost`, `systemCost`, `resOpEnergy`,
  `investedEnergy`, `EstDecisionVar`, `EnergyScopeTechRates`, `EnergyScopeResRates`,
  `estCostVec`, `estEnergyVec`, `estGwpVec`, `eroi`,
  `isMinOn_eIn_iff_isMaxOn_eroi_of_const_fec`, `exists_estd_conversion_not_equiv_eroi`.
- Section 3.5–3.7 and Appendix B (lines 1113–1250, 1730–1762): `biObj`,
  `relEpsConstraintFeasible`, `relEpsConstraintFeasible_eq_epsilonConstraintSet`,
  `isEfficient_of_obj_unique_isMinOn_relEpsConstraint`,
  `isEfficient_of_unique_isMinOn_relEpsConstraint`,
  `mem_relEpsConstraintFeasible_iff_rel_dev_le`, `biObjNearOptimalRows`, `biObjNearOptimalRhs`,
  `pointEpsOptimalSpace_lpFeasibleSpace_eq`, `estResourceGroupVec`, `BelgianResource`,
  `endogenousResources`, `exogenousResources`, `belgianResourceOpCost`, `belgianResourceOpEnergy`,
  `EndUseDemandType`, `belgianEud2035`.
- Section 4.1–4.3 (lines 1253–1600): `multiOptimalThreshold_add_le`, `alg2Threshold_add_le`,
  `sum_singleton_le_multiOptimalThreshold_indicatorVec`,
  `sum_singleton_le_alg2Threshold_indicatorVec`,
  `estdDemo_exogenous_group_necessary_individual_optional`.

## Formalization Notes

- Section 3.5, lines 1119 and 1134 (`arXiv:2302.12654`): inline prose at line 1119 writes
  $C_{\mathrm{tot}} \le \epsilon(1 + C^\star_{\mathrm{tot}})$ whereas displayed equation
  `\ref{equ:results-method-epsilon-constraint}` at line 1124 states the intended relative bound
  $C_{\mathrm{tot}} \le (1 + \epsilon) C^\star_{\mathrm{tot}}$; and line 1134 writes
  $\epsilon \in ]0, C^e_{\mathrm{tot}} / C^\star_{\mathrm{tot}}[$ whereas the active relative
  cost-deviation interval before the unconstrained $E_{\mathrm{in}}$ optimum becomes feasible is
  $]0, C^e_{\mathrm{tot}} / C^\star_{\mathrm{tot}} - 1[$ (consistent with $C_{\mathrm{tot}} /
  C^\star_{\mathrm{tot}} - 1$ in lines 1426 and 1457 and the $0.25\%$–$7.5\%$ grid in line 1453).
  Both the displayed constraint `relEpsConstraintFeasible` and the exact active/redundant threshold
  `mem_relEpsConstraintFeasible_iff_rel_dev_le` (with counterexample witness
  `relEpsConstraint_redundant_in_unshifted_interval_table3`) are formalized here.
-/

@[expose] public section

open PaperLib.Optimization
open scoped Matrix

namespace Papers.arxiv_2302_12654

/-! ### 1. EnergyScope TD LP feasible space, typical-day horizon, GWP, cost, energy, and EROI -/

section EnergyScopeFormulation

/-- Unrestricted-variable inequality LP feasible polyhedron
$\mathcal{X} = \{\mathbf{x} \in \mathbb{R}^n \mid A\mathbf{x} \ge \mathbf{b}\}$, bridged directly
to `LinearProgramming.IsUnrestrictedIneqPrimalFeasible A b`. -/
def lpFeasibleSpace {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) : Set (n → ℝ) :=
  {x : n → ℝ | LinearProgramming.IsUnrestrictedIneqPrimalFeasible A b x}

theorem lpFeasibleSpace_def {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) :
    lpFeasibleSpace A b =
      {x : n → ℝ | LinearProgramming.IsUnrestrictedIneqPrimalFeasible A b x} :=
  rfl

@[simp, grind =]
theorem mem_lpFeasibleSpace_iff {m n : Type*} [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
    {x : n → ℝ} :
    x ∈ lpFeasibleSpace A b ↔ ∀ i, b i ≤ (A *ᵥ x) i := by
  rw [lpFeasibleSpace_def, Set.mem_ofPred, LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff]

/-- Bridge between primal LP optimality `LinearProgramming.IsUnrestrictedIneqPrimalOptimal A b c x`
and membership in `Optimization.argminOn (lpFeasibleSpace A b) (dotProduct c)`. -/
theorem isUnrestrictedIneqPrimalOptimal_iff_mem_argminOn {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c x : n → ℝ} :
    LinearProgramming.IsUnrestrictedIneqPrimalOptimal A b c x ↔
      x ∈ Optimization.argminOn (lpFeasibleSpace A b) (dotProduct c) := by
  rw [LinearProgramming.isUnrestrictedIneqPrimalOptimal_iff, Optimization.mem_argminOn_iff]
  rfl

/-- Row-stacked intersection identity for LP feasible spaces: appending rows via `Matrix.fromRows`
intersects the corresponding LP feasible polyhedra. -/
theorem lpFeasibleSpace_fromRows {m₁ m₂ n : Type*} [Fintype n]
    (A₁ : Matrix m₁ n ℝ) (A₂ : Matrix m₂ n ℝ) (b₁ : m₁ → ℝ) (b₂ : m₂ → ℝ) :
    lpFeasibleSpace (Matrix.fromRows A₁ A₂) (Sum.elim b₁ b₂) =
      lpFeasibleSpace A₁ b₁ ∩ lpFeasibleSpace A₂ b₂ := by
  ext x
  rw [lpFeasibleSpace_def, lpFeasibleSpace_def, lpFeasibleSpace_def, Set.mem_inter_iff]
  exact LinearProgramming.isUnrestrictedIneqPrimalFeasible_fromRows_iff

/-- Every LP feasible polyhedron `lpFeasibleSpace A b` is convex in `n → ℝ`. -/
theorem convex_lpFeasibleSpace {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) :
    Convex ℝ (lpFeasibleSpace A b) := by
  intro x hx y hy u v hu hv huv
  rw [mem_lpFeasibleSpace_iff] at hx hy ⊢
  intro i
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have hbi : b i = u * b i + v * b i := by
    calc
      b i = (u + v) * b i := by rw [huv, one_mul]
      _ = u * b i + v * b i := add_mul u v (b i)
  rw [hbi]
  exact add_le_add (mul_le_mul_of_nonneg_left (hx i) hu) (mul_le_mul_of_nonneg_left (hy i) hv)

/-- Every LP feasible polyhedron `lpFeasibleSpace A b` is closed in `n → ℝ`. -/
theorem isClosed_lpFeasibleSpace {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) :
    IsClosed (lpFeasibleSpace A b) := by
  classical
  have heq : lpFeasibleSpace A b = ⋂ i : m, {x : n → ℝ | b i ≤ ∑ j : n, A i j * x j} := by
    ext x; simp [Matrix.mulVec, dotProduct]
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_le continuous_const ?_
  refine Finset.induction_on Finset.univ ?_ ?_
  · simpa using (continuous_const : Continuous fun _ : n → ℝ ↦ (0 : ℝ))
  · intro j s hj ih
    simp_rw [Finset.sum_insert hj]
    exact Continuous.add (Continuous.mul continuous_const (continuous_apply j)) ih

/-- Default annual hourly horizon (`8760` hours per year). -/
def defaultHoursPerYear : ℕ := 8760
/-- Default hourly resolution within each typical day (`24` hours per day). -/
def defaultHoursPerDay : ℕ := 24
/-- Default number of clustered typical days (`12` typical days). -/
def defaultTypicalDays : ℕ := 12

/-- Multiplicity weight $|\{t \in T \mid \mathrm{THTD}(t) = (h, td)\}|$ counting how many hours of
the full horizon `T` map to the typical-day hour pair `p : H × TD`. -/
def typicalDayWeight {T H TD : Type*} [Fintype T] [DecidableEq H] [DecidableEq TD]
    (thtd : T → H × TD) (p : H × TD) : ℕ :=
  (Finset.univ.filter (fun t : T ↦ thtd t = p)).card

theorem typicalDayWeight_def {T H TD : Type*} [Fintype T] [DecidableEq H] [DecidableEq TD]
    (thtd : T → H × TD) (p : H × TD) :
    typicalDayWeight thtd p = (Finset.univ.filter (fun t : T ↦ thtd t = p)).card := rfl

/-- Partition identity: the sum of typical-day multiplicity weights over all `(h, td) : H × TD`
equals the cardinality of the full time horizon `T`. -/
theorem sum_typicalDayWeight_eq_card {T H TD : Type*} [Fintype T] [Fintype H] [Fintype TD]
    [DecidableEq H] [DecidableEq TD] (thtd : T → H × TD) :
    (∑ p : H × TD, typicalDayWeight thtd p) = Fintype.card T := by
  classical
  simp only [typicalDayWeight_def]
  rw [← Finset.card_biUnion]
  · congr 1; ext t; simp
  · intro p _ q _ hpq
    exact Finset.disjoint_filter.mpr fun t _ htp htq ↦ hpq (htp.symm.trans htq)

/-- Temporal clustering identity: summing any typical-day quantity `g (thtd t)` over all hours
`t : T` equals summing `(typicalDayWeight thtd p : ℝ) * g p` over `(h, td) : H × TD`. -/
theorem sum_typicalDay_eq_weighted_sum {T H TD : Type*} [Fintype T] [Fintype H] [Fintype TD]
    [DecidableEq H] [DecidableEq TD] (thtd : T → H × TD) (g : H × TD → ℝ) :
    (∑ t : T, g (thtd t)) = ∑ p : H × TD, (typicalDayWeight thtd p : ℝ) * g p := by
  classical
  have hpart : (Finset.univ : Finset T) =
      (Finset.univ : Finset (H × TD)).biUnion
        (fun p ↦ Finset.univ.filter (fun t : T ↦ thtd t = p)) := by ext t; simp
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hcongr : ∑ t ∈ Finset.univ.filter (fun t : T ↦ thtd t = p), g (thtd t) =
        ∑ _t ∈ Finset.univ.filter (fun t : T ↦ thtd t = p), g p :=
      Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, typicalDayWeight_def]
  · intro p _ q _ hpq
    exact Finset.disjoint_filter.mpr fun t _ htp htq ↦ hpq (htp.symm.trans htq)

/-- Total annual life-cycle greenhouse gas emissions
$GWP_{\mathrm{tot}} = \sum_{j \in \mathrm{TECH}} \frac{GWP_{\mathrm{constr}}(j)}
{\mathrm{lifetime}(j)} + \sum_{i \in \mathrm{RES}} GWP_{\mathrm{op}}(i)$. -/
noncomputable def gwpTot {Tech Res : Type*} [Fintype Tech] [Fintype Res]
    (gwpConstr lifetime : Tech → ℝ) (gwpOp : Res → ℝ) : ℝ :=
  (∑ j : Tech, gwpConstr j / lifetime j) + ∑ i : Res, gwpOp i

theorem gwpTot_def {Tech Res : Type*} [Fintype Tech] [Fintype Res]
    (gwpConstr lifetime : Tech → ℝ) (gwpOp : Res → ℝ) :
    gwpTot gwpConstr lifetime gwpOp =
      (∑ j : Tech, gwpConstr j / lifetime j) + ∑ i : Res, gwpOp i := rfl

/-- Nonnegativity of `gwpTot` under nonnegative construction/operational emissions and strictly
positive technology lifetimes (`∀ j, 0 < lifetime j`). -/
theorem gwpTot_nonneg {Tech Res : Type*} [Fintype Tech] [Fintype Res]
    {gwpConstr lifetime : Tech → ℝ} {gwpOp : Res → ℝ}
    (hConstr : ∀ j, 0 ≤ gwpConstr j) (hLife : ∀ j, 0 < lifetime j)
    (hOp : ∀ i, 0 ≤ gwpOp i) :
    0 ≤ gwpTot gwpConstr lifetime gwpOp := by
  rw [gwpTot_def]
  exact add_nonneg
    (Finset.sum_nonneg fun j _ ↦ div_nonneg (hConstr j) (hLife j).le)
    (Finset.sum_nonneg fun i _ ↦ hOp i)

/-- Belgian 2035 annual greenhouse-gas emission budget ($35\;\mathrm{MtCO}_2\text{-eq/y}$). -/
def gwpBudgetBelgium2035 : ℝ := 35

theorem gwpBudgetBelgium2035_def : gwpBudgetBelgium2035 = 35 := rfl

/-- Exact arithmetic verification of the Belgian European Green Deal emission trajectory: a $55\%$
reduction from $1990$ territorial emissions ($105\;\mathrm{MtCO}_2\text{-eq/y}$) gives $47.25
\approx 47$ in $2030$, and linear interpolation between $(2030, 47)$ and $(2050, 0)$ at $2035$
yields $35.25$, within $1/4$ of `gwpBudgetBelgium2035 = 35`. -/
theorem belgianGwp2035_linear_interpolation :
    (105 : ℝ) * (1 - 55 / 100) = 189 / 4 ∧
      ((2050 - 2035 : ℝ) / (2050 - 2030)) * 47 = 141 / 4 ∧
      |((2050 - 2035 : ℝ) / (2050 - 2030)) * 47 - gwpBudgetBelgium2035| = 1 / 4 := by
  rw [gwpBudgetBelgium2035_def]; norm_num

/-- Annual operating cost $C_{\mathrm{op}}(i) = \sum_{t \in T} c_{\mathrm{op}}(i)\,
\mathbf{F_t}(i, \mathrm{THTD}(t))$ of resource `i : Res` over the horizon `T`. -/
def resOpCost {Res T H TD : Type*} [Fintype T]
    (thtd : T → H × TD) (cOpUnit : Res → ℝ) (fuelUse : Res → H → TD → ℝ) (i : Res) : ℝ :=
  ∑ t : T, cOpUnit i * fuelUse i (thtd t).1 (thtd t).2

theorem resOpCost_def {Res T H TD : Type*} [Fintype T]
    (thtd : T → H × TD) (cOpUnit : Res → ℝ) (fuelUse : Res → H → TD → ℝ) (i : Res) :
    resOpCost thtd cOpUnit fuelUse i = ∑ t : T, cOpUnit i * fuelUse i (thtd t).1 (thtd t).2 := rfl

/-- Typical-day weighted form of `resOpCost`. -/
theorem resOpCost_eq_weighted_sum {Res T H TD : Type*} [Fintype T] [Fintype H] [Fintype TD]
    [DecidableEq H] [DecidableEq TD]
    (thtd : T → H × TD) (cOpUnit : Res → ℝ) (fuelUse : Res → H → TD → ℝ) (i : Res) :
    resOpCost thtd cOpUnit fuelUse i =
      ∑ p : H × TD, (typicalDayWeight thtd p : ℝ) * (cOpUnit i * fuelUse i p.1 p.2) :=
  sum_typicalDay_eq_weighted_sum thtd (fun p ↦ cOpUnit i * fuelUse i p.1 p.2)

/-- Total annual system cost
$C_{\mathrm{tot}} = \sum_{j \in \mathrm{TECH}} (\tau(j) C_{\mathrm{inv}}(j) + C_{\mathrm{maint}}(j))
+ \sum_{i \in \mathrm{RES}} C_{\mathrm{op}}(i)$. -/
def systemCost {Tech Res : Type*} [Fintype Tech] [Fintype Res]
    (tau cInv cMaint : Tech → ℝ) (cOp : Res → ℝ) : ℝ :=
  (∑ j : Tech, (tau j * cInv j + cMaint j)) + ∑ i : Res, cOp i

theorem systemCost_def {Tech Res : Type*} [Fintype Tech] [Fintype Res]
    (tau cInv cMaint : Tech → ℝ) (cOp : Res → ℝ) :
    systemCost tau cInv cMaint cOp =
      (∑ j : Tech, (tau j * cInv j + cMaint j)) + ∑ i : Res, cOp i := rfl

/-- Annual operating energy $E_{\mathrm{op}}(i) = \sum_{t \in T} e_{\mathrm{op}}(i)\,
\mathbf{F_t}(i, \mathrm{THTD}(t))$ invested in producing and transporting resource `i : Res`. -/
def resOpEnergy {Res T H TD : Type*} [Fintype T]
    (thtd : T → H × TD) (eOpUnit : Res → ℝ) (fuelUse : Res → H → TD → ℝ) (i : Res) : ℝ :=
  ∑ t : T, eOpUnit i * fuelUse i (thtd t).1 (thtd t).2

theorem resOpEnergy_def {Res T H TD : Type*} [Fintype T]
    (thtd : T → H × TD) (eOpUnit : Res → ℝ) (fuelUse : Res → H → TD → ℝ) (i : Res) :
    resOpEnergy thtd eOpUnit fuelUse i =
      ∑ t : T, eOpUnit i * fuelUse i (thtd t).1 (thtd t).2 := rfl

/-- Typical-day weighted form of `resOpEnergy`. -/
theorem resOpEnergy_eq_weighted_sum {Res T H TD : Type*} [Fintype T] [Fintype H] [Fintype TD]
    [DecidableEq H] [DecidableEq TD]
    (thtd : T → H × TD) (eOpUnit : Res → ℝ) (fuelUse : Res → H → TD → ℝ) (i : Res) :
    resOpEnergy thtd eOpUnit fuelUse i =
      ∑ p : H × TD, (typicalDayWeight thtd p : ℝ) * (eOpUnit i * fuelUse i p.1 p.2) :=
  sum_typicalDay_eq_weighted_sum thtd (fun p ↦ eOpUnit i * fuelUse i p.1 p.2)

/-- Total annual energy invested in the system
$E_{\mathrm{in}} = \sum_{j \in \mathrm{TECH}} \frac{E_{\mathrm{constr}}(j)}{\mathrm{lifetime}(j)}
+ \sum_{i \in \mathrm{RES}} E_{\mathrm{op}}(i)$. -/
noncomputable def investedEnergy {Tech Res : Type*} [Fintype Tech] [Fintype Res]
    (eConstr lifetime : Tech → ℝ) (eOp : Res → ℝ) : ℝ :=
  (∑ j : Tech, eConstr j / lifetime j) + ∑ i : Res, eOp i

theorem investedEnergy_def {Tech Res : Type*} [Fintype Tech] [Fintype Res]
    (eConstr lifetime : Tech → ℝ) (eOp : Res → ℝ) :
    investedEnergy eConstr lifetime eOp =
      (∑ j : Tech, eConstr j / lifetime j) + ∑ i : Res, eOp i := rfl

/-- Nonnegativity of `investedEnergy` under nonnegative construction/operational energies and
strictly positive lifetimes (`∀ j, 0 < lifetime j`). -/
theorem investedEnergy_nonneg {Tech Res : Type*} [Fintype Tech] [Fintype Res]
    {eConstr lifetime : Tech → ℝ} {eOp : Res → ℝ}
    (hConstr : ∀ j, 0 ≤ eConstr j) (hLife : ∀ j, 0 < lifetime j) (hOp : ∀ i, 0 ≤ eOp i) :
    0 ≤ investedEnergy eConstr lifetime eOp := by
  rw [investedEnergy_def]
  exact add_nonneg (Finset.sum_nonneg fun j _ ↦ div_nonneg (hConstr j) (hLife j).le)
    (Finset.sum_nonneg fun i _ ↦ hOp i)

/-- Combined decision-variable index type `Tech ⊕ (Res × H × TD)` for EnergyScope TD linear
programs, pairing installed technology capacities with typical-day hourly resource flows. -/
abbrev EstDecisionVar (Tech Res H TD : Type*) : Type _ := Tech ⊕ (Res × H × TD)

/-- Per-unit technology rate parameters in EnergyScope TD. -/
@[ext]
structure EnergyScopeTechRates (Tech : Type*) where
  /-- Annualization factor $\tau(j)$ for technology $j$. -/
  tau : Tech → ℝ
  /-- Specific investment cost per unit of installed capacity for technology $j$. -/
  unitInvCost : Tech → ℝ
  /-- Specific annual operating and maintenance cost per unit of capacity for technology $j$. -/
  unitMaintCost : Tech → ℝ
  /-- Specific life-cycle construction GWP per unit of capacity for technology $j$. -/
  unitConstrGwp : Tech → ℝ
  /-- Specific life-cycle construction energy per unit of capacity for technology $j$. -/
  unitConstrEnergy : Tech → ℝ
  /-- Operational lifetime (in years) of technology $j$. -/
  lifetime : Tech → ℝ

/-- Per-unit resource rate parameters in EnergyScope TD. -/
@[ext]
structure EnergyScopeResRates (Res : Type*) where
  /-- Specific operating cost $c_{\mathrm{op}}(i)$ per unit of fuel use for resource $i$. -/
  cOpUnit : Res → ℝ
  /-- Specific operating energy $e_{\mathrm{op}}(i)$ per unit of fuel use for resource $i$. -/
  eOpUnit : Res → ℝ
  /-- Specific operating GWP per unit of fuel use for resource $i$. -/
  gwpOpUnit : Res → ℝ

/-- Linear cost objective vector on `EstDecisionVar Tech Res H TD` representing `C_tot` as an
inner product `dotProduct (estCostVec thtd techRates resRates) x`. -/
def estCostVec {Tech Res T H TD : Type*} [Fintype T] [DecidableEq H] [DecidableEq TD]
    (thtd : T → H × TD) (techRates : EnergyScopeTechRates Tech)
    (resRates : EnergyScopeResRates Res) : EstDecisionVar Tech Res H TD → ℝ :=
  Sum.elim (fun j ↦ techRates.tau j * techRates.unitInvCost j + techRates.unitMaintCost j)
    (fun p ↦ (typicalDayWeight thtd p.2 : ℝ) * resRates.cOpUnit p.1)

theorem estCostVec_def {Tech Res T H TD : Type*} [Fintype T] [DecidableEq H] [DecidableEq TD]
    (thtd : T → H × TD) (techRates : EnergyScopeTechRates Tech)
    (resRates : EnergyScopeResRates Res) :
    estCostVec thtd techRates resRates =
      Sum.elim (fun j ↦ techRates.tau j * techRates.unitInvCost j + techRates.unitMaintCost j)
        (fun p ↦ (typicalDayWeight thtd p.2 : ℝ) * resRates.cOpUnit p.1) := rfl

@[simp, grind =]
theorem estCostVec_inl {Tech Res T H TD : Type*} [Fintype T] [DecidableEq H] [DecidableEq TD]
    (thtd : T → H × TD) (techRates : EnergyScopeTechRates Tech)
    (resRates : EnergyScopeResRates Res) (j : Tech) :
    estCostVec thtd techRates resRates (.inl j) =
      techRates.tau j * techRates.unitInvCost j + techRates.unitMaintCost j := rfl

@[simp, grind =]
theorem estCostVec_inr {Tech Res T H TD : Type*} [Fintype T] [DecidableEq H] [DecidableEq TD]
    (thtd : T → H × TD) (techRates : EnergyScopeTechRates Tech)
    (resRates : EnergyScopeResRates Res) (i : Res) (h : H) (td : TD) :
    estCostVec thtd techRates resRates (.inr (i, h, td)) =
      (typicalDayWeight thtd (h, td) : ℝ) * resRates.cOpUnit i := rfl

/-- Linear invested-energy objective vector on `EstDecisionVar Tech Res H TD` representing `E_in`
as an inner product `dotProduct (estEnergyVec thtd techRates resRates) x`. -/
noncomputable def estEnergyVec {Tech Res T H TD : Type*} [Fintype T] [DecidableEq H]
    [DecidableEq TD] (thtd : T → H × TD) (techRates : EnergyScopeTechRates Tech)
    (resRates : EnergyScopeResRates Res) : EstDecisionVar Tech Res H TD → ℝ :=
  Sum.elim (fun j ↦ techRates.unitConstrEnergy j / techRates.lifetime j)
    (fun p ↦ (typicalDayWeight thtd p.2 : ℝ) * resRates.eOpUnit p.1)

theorem estEnergyVec_def {Tech Res T H TD : Type*} [Fintype T] [DecidableEq H] [DecidableEq TD]
    (thtd : T → H × TD) (techRates : EnergyScopeTechRates Tech)
    (resRates : EnergyScopeResRates Res) :
    estEnergyVec thtd techRates resRates =
      Sum.elim (fun j ↦ techRates.unitConstrEnergy j / techRates.lifetime j)
        (fun p ↦ (typicalDayWeight thtd p.2 : ℝ) * resRates.eOpUnit p.1) := rfl

@[simp, grind =]
theorem estEnergyVec_inl {Tech Res T H TD : Type*} [Fintype T] [DecidableEq H] [DecidableEq TD]
    (thtd : T → H × TD) (techRates : EnergyScopeTechRates Tech)
    (resRates : EnergyScopeResRates Res) (j : Tech) :
    estEnergyVec thtd techRates resRates (.inl j) =
      techRates.unitConstrEnergy j / techRates.lifetime j := rfl

@[simp, grind =]
theorem estEnergyVec_inr {Tech Res T H TD : Type*} [Fintype T] [DecidableEq H] [DecidableEq TD]
    (thtd : T → H × TD) (techRates : EnergyScopeTechRates Tech)
    (resRates : EnergyScopeResRates Res) (i : Res) (h : H) (td : TD) :
    estEnergyVec thtd techRates resRates (.inr (i, h, td)) =
      (typicalDayWeight thtd (h, td) : ℝ) * resRates.eOpUnit i := rfl

/-- Linear greenhouse-gas vector on `EstDecisionVar Tech Res H TD` representing `GWP_tot` as an
inner product `dotProduct (estGwpVec thtd techRates resRates) x`. -/
noncomputable def estGwpVec {Tech Res T H TD : Type*} [Fintype T] [DecidableEq H] [DecidableEq TD]
    (thtd : T → H × TD) (techRates : EnergyScopeTechRates Tech)
    (resRates : EnergyScopeResRates Res) : EstDecisionVar Tech Res H TD → ℝ :=
  Sum.elim (fun j ↦ techRates.unitConstrGwp j / techRates.lifetime j)
    (fun p ↦ (typicalDayWeight thtd p.2 : ℝ) * resRates.gwpOpUnit p.1)

theorem estGwpVec_def {Tech Res T H TD : Type*} [Fintype T] [DecidableEq H] [DecidableEq TD]
    (thtd : T → H × TD) (techRates : EnergyScopeTechRates Tech)
    (resRates : EnergyScopeResRates Res) :
    estGwpVec thtd techRates resRates =
      Sum.elim (fun j ↦ techRates.unitConstrGwp j / techRates.lifetime j)
        (fun p ↦ (typicalDayWeight thtd p.2 : ℝ) * resRates.gwpOpUnit p.1) := rfl

@[simp, grind =]
theorem estGwpVec_inl {Tech Res T H TD : Type*} [Fintype T] [DecidableEq H] [DecidableEq TD]
    (thtd : T → H × TD) (techRates : EnergyScopeTechRates Tech)
    (resRates : EnergyScopeResRates Res) (j : Tech) :
    estGwpVec thtd techRates resRates (.inl j) =
      techRates.unitConstrGwp j / techRates.lifetime j := rfl

@[simp, grind =]
theorem estGwpVec_inr {Tech Res T H TD : Type*} [Fintype T] [DecidableEq H] [DecidableEq TD]
    (thtd : T → H × TD) (techRates : EnergyScopeTechRates Tech)
    (resRates : EnergyScopeResRates Res) (i : Res) (h : H) (td : TD) :
    estGwpVec thtd techRates resRates (.inr (i, h, td)) =
      (typicalDayWeight thtd (h, td) : ℝ) * resRates.gwpOpUnit i := rfl

/-- Exact linear-programming representation of `systemCost`: for any decision vector
`x : EstDecisionVar Tech Res H TD → ℝ`, `dotProduct (estCostVec thtd techRates resRates) x` equals
`systemCost` evaluated on the induced technology capacities `x (.inl j)` and resource flows
`x (.inr (i, h, td))`. -/
theorem dotProduct_estCostVec_eq_systemCost {Tech Res T H TD : Type*}
    [Fintype Tech] [Fintype Res] [Fintype T] [Fintype H] [Fintype TD]
    [DecidableEq H] [DecidableEq TD]
    (thtd : T → H × TD) (techRates : EnergyScopeTechRates Tech)
    (resRates : EnergyScopeResRates Res) (x : EstDecisionVar Tech Res H TD → ℝ) :
    dotProduct (estCostVec thtd techRates resRates) x =
      systemCost techRates.tau
        (fun j ↦ techRates.unitInvCost j * x (.inl j))
        (fun j ↦ techRates.unitMaintCost j * x (.inl j))
        (resOpCost thtd resRates.cOpUnit (fun i h td ↦ x (.inr (i, h, td)))) := by
  simp only [dotProduct, Fintype.sum_sum_type, estCostVec_inl, systemCost_def]
  congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ by ring
  · simp_rw [resOpCost_eq_weighted_sum]; rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦ by
      rw [estCostVec_inr]; ring

/-- Exact linear-programming representation of `investedEnergy`: for any decision vector `x`,
`dotProduct (estEnergyVec thtd techRates resRates) x` equals `investedEnergy` evaluated on the
induced capacities and resource flows. -/
theorem dotProduct_estEnergyVec_eq_investedEnergy {Tech Res T H TD : Type*}
    [Fintype Tech] [Fintype Res] [Fintype T] [Fintype H] [Fintype TD]
    [DecidableEq H] [DecidableEq TD]
    (thtd : T → H × TD) (techRates : EnergyScopeTechRates Tech)
    (resRates : EnergyScopeResRates Res) (x : EstDecisionVar Tech Res H TD → ℝ) :
    dotProduct (estEnergyVec thtd techRates resRates) x =
      investedEnergy
        (fun j ↦ techRates.unitConstrEnergy j * x (.inl j))
        techRates.lifetime
        (resOpEnergy thtd resRates.eOpUnit (fun i h td ↦ x (.inr (i, h, td)))) := by
  simp only [dotProduct, Fintype.sum_sum_type, estEnergyVec_inl, investedEnergy_def]
  congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ by ring
  · simp_rw [resOpEnergy_eq_weighted_sum]; rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦ by
      rw [estEnergyVec_inr]; ring

/-- Exact linear-programming representation of `gwpTot`: for any decision vector `x`,
`dotProduct (estGwpVec thtd techRates resRates) x` equals `gwpTot` evaluated on the induced
capacities and annual resource emissions. -/
theorem dotProduct_estGwpVec_eq_gwpTot {Tech Res T H TD : Type*}
    [Fintype Tech] [Fintype Res] [Fintype T] [Fintype H] [Fintype TD]
    [DecidableEq H] [DecidableEq TD]
    (thtd : T → H × TD) (techRates : EnergyScopeTechRates Tech)
    (resRates : EnergyScopeResRates Res) (x : EstDecisionVar Tech Res H TD → ℝ) :
    dotProduct (estGwpVec thtd techRates resRates) x =
      gwpTot
        (fun j ↦ techRates.unitConstrGwp j * x (.inl j))
        techRates.lifetime
        (resOpCost thtd resRates.gwpOpUnit (fun i h td ↦ x (.inr (i, h, td)))) := by
  simp only [dotProduct, Fintype.sum_sum_type, estGwpVec_inl, gwpTot_def]
  congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ by ring
  · simp_rw [resOpCost_eq_weighted_sum]; rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦ by
      rw [estGwpVec_inr]; ring

/-- System-wide energy return on investment $\mathrm{EROI} = E_{\mathrm{out}} / E_{\mathrm{in}}$. -/
noncomputable def eroi (eOut eIn : ℝ) : ℝ :=
  eOut / eIn

theorem eroi_def (eOut eIn : ℝ) : eroi eOut eIn = eOut / eIn := rfl

@[simp, grind =]
theorem eroi_apply (eOut eIn : ℝ) : eroi eOut eIn = eOut / eIn := rfl

/-- Constant-FEC equivalence: when usable output energy `eOut` (final energy consumption) equals a
strictly positive constant `c > 0` across `X` and `0 < eIn x` holds for all `x ∈ X`, minimizing
`eIn` on `X` is equivalent to maximizing `eroi (eOut x) (eIn x)` on `X`. -/
theorem isMinOn_eIn_iff_isMaxOn_eroi_of_const_fec {α : Type*} {X : Set α}
    {eOut eIn : α → ℝ} {c : ℝ} {xStar : α}
    (hxStar : xStar ∈ X) (hc : 0 < c) (heOut : ∀ x ∈ X, eOut x = c)
    (heIn : ∀ x ∈ X, 0 < eIn x) :
    IsMinOn eIn X xStar ↔ IsMaxOn (fun x ↦ eroi (eOut x) (eIn x)) X xStar := by
  rw [isMinOn_iff, isMaxOn_iff]
  have hxOut : eOut xStar = c := heOut xStar hxStar
  have hxIn : 0 < eIn xStar := heIn xStar hxStar
  constructor
  · intro hmin x hx
    rw [eroi_def, eroi_def, heOut x hx, hxOut]
    exact div_le_div_of_nonneg_left hc.le hxIn (hmin x hx)
  · intro hmax x hx
    have hdiv : c / eIn x ≤ c / eIn xStar := by
      simpa only [eroi_def, heOut x hx, hxOut] using hmax x hx
    exact (div_le_div_iff_of_pos_left hc (heIn x hx) hxIn).mp hdiv

/-- Passenger-mobility conversion factor of a battery-electric car in EnergyScope TD
($5.8\;\mathrm{pass\text{-}km/kWh}$). -/
noncomputable def bevMobilityConversionFactor : ℝ := 29 / 5

/-- Variable-FEC non-equivalence in EnergyScope TD: when two technologies satisfy a fixed positive
end-use demand (`EUD = 194`) with distinct conversion factors (battery-electric mobility at
$5.8\;\mathrm{pass\text{-}km/kWh}$ vs. thermal fuel mobility at $2\;\mathrm{pass\text{-}km/kWh}$),
final energy consumption `FEC = x 0 / 5.8 + x 1 / 2` varies across feasible technology mixes, so
the unique minimizer of `eIn` does not maximize `eroi (fec x) (eIn x)`. -/
theorem exists_estd_conversion_not_equiv_eroi :
    let X : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 = 194}
    let fec : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 / bevMobilityConversionFactor + x 1 / 2
    let eIn : (Fin 2 → ℝ) → ℝ := fun x ↦ (3 / 10) * x 0 + (2 / 5) * x 1
    ∃ xMinEIn xMaxEroi : Fin 2 → ℝ,
      xMinEIn ∈ X ∧ xMaxEroi ∈ X ∧
      (∀ x ∈ X, 0 < fec x ∧ 0 < eIn x) ∧
      IsMinOn eIn X xMinEIn ∧
      ¬ IsMaxOn (fun x ↦ eroi (fec x) (eIn x)) X xMinEIn ∧
      eroi (fec xMinEIn) (eIn xMinEIn) < eroi (fec xMaxEroi) (eIn xMaxEroi) := by
  intro X fec eIn
  let xBev : Fin 2 → ℝ := ![194, 0]
  let xFuel : Fin 2 → ℝ := ![0, 194]
  refine ⟨xBev, xFuel, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [X, xBev]
  · simp [X, xFuel]
  · intro x hx
    rcases hx with ⟨hx0, hx1, hsum⟩
    constructor
    · change 0 < x 0 / (29 / 5) + x 1 / 2
      linarith
    · change 0 < (3 / 10) * x 0 + (2 / 5) * x 1
      linarith
  · rw [isMinOn_iff]
    intro x hx
    rcases hx with ⟨hx0, hx1, hsum⟩
    change (3 / 10) * xBev 0 + (2 / 5) * xBev 1 ≤ (3 / 10) * x 0 + (2 / 5) * x 1
    simp only [xBev, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  · intro hmax
    have hle : eroi (fec xFuel) (eIn xFuel) ≤ eroi (fec xBev) (eIn xBev) :=
      hmax (by simp [X, xFuel])
    norm_num [eroi, fec, eIn, xBev, xFuel, bevMobilityConversionFactor] at hle
  · norm_num [eroi, fec, eIn, xBev, xFuel, bevMobilityConversionFactor]

end EnergyScopeFormulation

/-! ### 2. Bi-objective Pareto front, relative $\epsilon$-constraint method, LP fibers, and data -/

section BiObjectiveAndBelgianData

/-- Bi-objective map `(C_tot, E_in) : α → Fin 2 → ℝ` pairing system cost at index `0` and
invested energy at index `1`. -/
def biObj {α : Type*} (cTot eIn : α → ℝ) : α → Fin 2 → ℝ :=
  fun x ↦ ![cTot x, eIn x]

theorem biObj_def {α : Type*} (cTot eIn : α → ℝ) :
    biObj cTot eIn = fun x ↦ ![cTot x, eIn x] := rfl

@[simp, grind =]
theorem biObj_zero {α : Type*} (cTot eIn : α → ℝ) (x : α) :
    biObj cTot eIn x 0 = cTot x := rfl

@[simp, grind =]
theorem biObj_one {α : Type*} (cTot eIn : α → ℝ) (x : α) :
    biObj cTot eIn x 1 = eIn x := rfl

/-- Nonnegativity of `biObj cTot eIn` on `X` is equivalent to nonnegativity of both `cTot` and
`eIn` on `X`. -/
theorem isNonnegObjectives_biObj_iff {α : Type*} {X : Set α} {cTot eIn : α → ℝ} :
    IsNonnegObjectives X (biObj cTot eIn) ↔
      (∀ x ∈ X, 0 ≤ cTot x) ∧ (∀ x ∈ X, 0 ≤ eIn x) := by
  rw [isNonnegObjectives_iff]
  constructor
  · intro h
    exact ⟨fun x hx ↦ h x hx 0, fun x hx ↦ h x hx 1⟩
  · rintro ⟨hc, he⟩ x hx k
    fin_cases k
    · exact hc x hx
    · exact he x hx

/-- Feasible set $\{x \in \mathcal{X} \mid C_{\mathrm{tot}}(x) \le (1 + \epsilon) C^\star\}$ of the
relative $\epsilon$-constraint scalarization problem minimizing $E_{\mathrm{in}}$ subject to a
relative cost deviation `ε` from optimal cost `cStar`. -/
def relEpsConstraintFeasible {α : Type*} (X : Set α) (cTot : α → ℝ) (cStar ε : ℝ) : Set α :=
  {x ∈ X | cTot x ≤ (1 + ε) * cStar}

theorem relEpsConstraintFeasible_def {α : Type*} (X : Set α) (cTot : α → ℝ) (cStar ε : ℝ) :
    relEpsConstraintFeasible X cTot cStar ε = {x ∈ X | cTot x ≤ (1 + ε) * cStar} := rfl

@[simp, grind =]
theorem mem_relEpsConstraintFeasible_iff {α : Type*} {X : Set α} {cTot : α → ℝ}
    {cStar ε : ℝ} {x : α} :
    x ∈ relEpsConstraintFeasible X cTot cStar ε ↔ x ∈ X ∧ cTot x ≤ (1 + ε) * cStar :=
  Iff.rfl

/-- Bridge identifying `relEpsConstraintFeasible X cTot cStar ε` with the canonical
`Multiobjective.epsilonConstraintSet` scalarization for primary criterion `1` (`eIn`) and cost
bound `(1 + ε) * cStar`. -/
theorem relEpsConstraintFeasible_eq_epsilonConstraintSet {α : Type*}
    (X : Set α) (cTot eIn : α → ℝ) (cStar ε : ℝ) :
    relEpsConstraintFeasible X cTot cStar ε =
      Multiobjective.epsilonConstraintSet X (biObj cTot eIn) 1 ![(1 + ε) * cStar, 0] := by
  rw [Multiobjective.epsilonConstraintSet_fin_two_one]
  rfl

/-- Bridge identifying `relEpsConstraintFeasible` at `cStar = cTot xCost` with the single-objective
cost $\epsilon$-optimal space `epsOptimalSpace X cTot xCost ε`. -/
theorem relEpsConstraintFeasible_eq_epsOptimalSpace {α : Type*}
    (X : Set α) (cTot : α → ℝ) (xCost : α) (ε : ℝ) :
    relEpsConstraintFeasible X cTot (cTot xCost) ε = epsOptimalSpace X cTot xCost ε := by
  rw [relEpsConstraintFeasible_def, epsOptimalSpace_def]

/-- Objective-unique Pareto efficiency for the relative $\epsilon$-constraint method: if `xStar`
belongs to `relEpsConstraintFeasible X cTot cStar ε` and every feasible point `x` in
`relEpsConstraintFeasible X cTot cStar ε` with `eIn x ≤ eIn xStar` attains the same objective pair
`(cTot x, eIn x) = (cTot xStar, eIn xStar)`, then `xStar` belongs to
`Multiobjective.paretoSet X (biObj cTot eIn)`. -/
theorem isEfficient_of_obj_unique_isMinOn_relEpsConstraint {α : Type*}
    {X : Set α} {cTot eIn : α → ℝ} {cStar ε : ℝ} {xStar : α}
    (hxStar : xStar ∈ relEpsConstraintFeasible X cTot cStar ε)
    (huniq : ∀ x ∈ relEpsConstraintFeasible X cTot cStar ε,
      eIn x ≤ eIn xStar → cTot x = cTot xStar ∧ eIn x = eIn xStar) :
    xStar ∈ Multiobjective.paretoSet X (biObj cTot eIn) := by
  rw [relEpsConstraintFeasible_eq_epsilonConstraintSet X cTot eIn cStar ε] at hxStar huniq
  refine mem_paretoSet_of_obj_unique_isMinOn_epsilonConstraintSet hxStar fun x hx hle ↦ ?_
  obtain ⟨hc, he⟩ := huniq x hx hle
  ext k
  fin_cases k
  · exact hc
  · exact he

/-- Unique-minimizer Pareto efficiency for the relative $\epsilon$-constraint method: if `xStar` is
the unique minimizer of `eIn` on `relEpsConstraintFeasible X cTot cStar ε`, then `xStar` belongs
to `Multiobjective.paretoSet X (biObj cTot eIn)`. -/
theorem isEfficient_of_unique_isMinOn_relEpsConstraint {α : Type*}
    {X : Set α} {cTot eIn : α → ℝ} {cStar ε : ℝ} {xStar : α}
    (hxStar : xStar ∈ relEpsConstraintFeasible X cTot cStar ε)
    (hmin : IsMinOn eIn (relEpsConstraintFeasible X cTot cStar ε) xStar)
    (huniq : ∀ x ∈ relEpsConstraintFeasible X cTot cStar ε,
      IsMinOn eIn (relEpsConstraintFeasible X cTot cStar ε) x → x = xStar) :
    xStar ∈ Multiobjective.paretoSet X (biObj cTot eIn) := by
  rw [relEpsConstraintFeasible_eq_epsilonConstraintSet X cTot eIn cStar ε] at hxStar hmin huniq
  exact Multiobjective.isEfficient_of_unique_isMinOn_epsilonConstraintSet hxStar hmin huniq

/-- Active vs. redundant threshold characterization for the relative $\epsilon$-constraint method:
assuming `0 < cStar`, a feasible point `x ∈ X` satisfies `cTot x ≤ (1 + ε) * cStar` if and only if
its relative cost deviation `cTot x / cStar - 1` is at most `ε`. In particular, when
`xCost ∈ Optimization.argminOn X cTot` (`0 < cTot xCost`) and `xEnergy ∈ Optimization.argminOn X
eIn`, the unconstrained `eIn` optimum `xEnergy` becomes feasible precisely for
`ε ≥ cTot xEnergy / cTot xCost - 1`. -/
theorem mem_relEpsConstraintFeasible_iff_rel_dev_le {α : Type*}
    {X : Set α} {cTot : α → ℝ} {cStar ε : ℝ} {x : α}
    (hx : x ∈ X) (hcStar : 0 < cStar) :
    x ∈ relEpsConstraintFeasible X cTot cStar ε ↔ cTot x / cStar - 1 ≤ ε := by
  rw [mem_relEpsConstraintFeasible_iff, and_iff_right hx, sub_le_iff_le_add,
    div_le_iff₀ hcStar]
  constructor <;> intro h <;> linarith

/-- Explicit LP polyhedron matching the Belgian optimum objective values `(52.8, 74.0)` and
`(56.8, 61.0)` ($13 x_0 + 4 x_1 \ge 982.4$, $x_0 \ge 52.8$, $x_1 \ge 61.0$), witnessing both:
1. For `ε = 5 / 100` (`5%`), the inline formula `x 0 ≤ ε * (1 + cStar)` is strictly infeasible
   while `relEpsConstraintFeasible` is nonempty; and
2. For `ε = 1 / 2`, we have `0 < ε < cEin / cStar` (`1 / 2 < 56.8 / 52.8`), yet because
   `ε > cEin / cStar - 1` (`1 / 2 > 4 / 52.8`), the point `![60, 61]` minimizes `eIn` on
   `relEpsConstraintFeasible` without belonging to `Multiobjective.paretoSet`. -/
theorem relEpsConstraint_redundant_in_unshifted_interval_table3 :
    let A : Matrix (Fin 3) (Fin 2) ℝ := ![![1, 0], ![0, 1], ![13, 4]]
    let b : Fin 3 → ℝ := ![528 / 10, 61, 4912 / 5]
    let X : Set (Fin 2 → ℝ) := lpFeasibleSpace A b
    let xCost : Fin 2 → ℝ := ![528 / 10, 74]
    let xEin : Fin 2 → ℝ := ![568 / 10, 61]
    let xDom : Fin 2 → ℝ := ![60, 61]
    xCost ∈ Optimization.argminOn X (· 0) ∧
      xEin ∈ Optimization.argminOn X (· 1) ∧
      xEin ∈ Multiobjective.paretoSet X (biObj (· 0) (· 1)) ∧
      {x ∈ X | x 0 ≤ (5 / 100 : ℝ) * (1 + xCost 0)} = ∅ ∧
      (relEpsConstraintFeasible X (· 0) (xCost 0) (5 / 100)).Nonempty ∧
      (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < xEin 0 / xCost 0 ∧
      xEin 0 / xCost 0 - 1 < (1 / 2 : ℝ) ∧
      xDom ∈ Optimization.argminOn (relEpsConstraintFeasible X (· 0) (xCost 0) (1 / 2)) (· 1) ∧
      xDom ∉ Multiobjective.paretoSet X (biObj (· 0) (· 1)) := by
  intro A b X xCost xEin xDom
  have hxCost : xCost ∈ X := by
    rw [mem_lpFeasibleSpace_iff]
    intro i
    fin_cases i <;> norm_num [A, b, xCost, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hxEin : xEin ∈ X := by
    rw [mem_lpFeasibleSpace_iff]
    intro i
    fin_cases i <;> norm_num [A, b, xEin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hxDom : xDom ∈ X := by
    rw [mem_lpFeasibleSpace_iff]
    intro i
    fin_cases i <;> norm_num [A, b, xDom, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_, ?_, ?_, by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [Optimization.mem_argminOn_iff]
    refine ⟨hxCost, fun y hy ↦ ?_⟩
    have h0 := (mem_lpFeasibleSpace_iff.mp hy) 0
    norm_num [A, b, xCost, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 ⊢
    linarith
  · rw [Optimization.mem_argminOn_iff]
    refine ⟨hxEin, fun y hy ↦ ?_⟩
    have h1 := (mem_lpFeasibleSpace_iff.mp hy) 1
    norm_num [A, b, xEin, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1 ⊢
    linarith
  · rw [mem_paretoSet_paper_iff]
    refine ⟨hxEin, ?_⟩
    rintro ⟨y, hy, hle, k, hlt⟩
    have h0 : y 0 ≤ 568 / 10 := by simpa [xEin] using hle 0
    have h1 : y 1 ≤ 61 := by simpa [xEin] using hle 1
    have hy1 := (mem_lpFeasibleSpace_iff.mp hy) 1
    have hy2 := (mem_lpFeasibleSpace_iff.mp hy) 2
    norm_num [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hy1 hy2
    fin_cases k
    · have hk : y 0 < 568 / 10 := by simpa [xEin] using hlt
      linarith
    · have hk : y 1 < 61 := by simpa [xEin] using hlt
      linarith
  · ext y
    simp only [Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hy hbad
    have hy0 := (mem_lpFeasibleSpace_iff.mp hy) 0
    norm_num [A, b, xCost, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hy0 hbad
    linarith
  · exact ⟨xCost, hxCost, by norm_num [xCost]⟩
  · norm_num [xEin, xCost]
  · norm_num [xEin, xCost]
  · rw [Optimization.mem_argminOn_iff]
    refine ⟨⟨hxDom, by norm_num [xDom, xCost]⟩, fun y hy ↦ ?_⟩
    have hy1 := (mem_lpFeasibleSpace_iff.mp hy.1) 1
    norm_num [A, b, xDom, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hy1 ⊢
    linarith
  · rw [mem_paretoSet_paper_iff]
    rintro ⟨_, hndom⟩
    apply hndom
    refine ⟨xEin, hxEin, ?_, 0, by norm_num [xEin, xDom]⟩
    intro k
    fin_cases k <;> norm_num [xEin, xDom]

/-- Explicit characterization of the bi-objective near-optimal fiber around `xHat`. -/
theorem pointEpsOptimalSpace_biObj {α : Type*} (X : Set α) (cTot eIn : α → ℝ)
    (εCost εEin : ℝ) (xHat : α) :
    pointEpsOptimalSpace X (biObj cTot eIn) ![εCost, εEin] xHat =
      {x ∈ X | cTot x ≤ (1 + εCost) * cTot xHat ∧ eIn x ≤ (1 + εEin) * eIn xHat} := by
  ext x
  rw [mem_pointEpsOptimalSpace_iff, Set.mem_sep_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ k ↦ ?_⟩
  fin_cases k
  · exact h0
  · exact h1

/-- Two-row matrix appending `-cVec` and `-eVec` to encode upper bounds on linear cost and
invested-energy objectives as `≥` inequalities. -/
def biObjNearOptimalRows {n : Type*} (cVec eVec : n → ℝ) : Matrix (Fin 2) n ℝ :=
  Matrix.of ![-cVec, -eVec]

theorem biObjNearOptimalRows_def {n : Type*} (cVec eVec : n → ℝ) :
    biObjNearOptimalRows cVec eVec = Matrix.of ![-cVec, -eVec] := rfl

@[simp, grind =]
theorem biObjNearOptimalRows_zero {n : Type*} (cVec eVec : n → ℝ) (j : n) :
    biObjNearOptimalRows cVec eVec 0 j = -cVec j := rfl

@[simp, grind =]
theorem biObjNearOptimalRows_one {n : Type*} (cVec eVec : n → ℝ) (j : n) :
    biObjNearOptimalRows cVec eVec 1 j = -eVec j := rfl

/-- Two-entry right-hand side vector encoding `-(1 + εCost) * (cVec ⬝ᵥ xHat)` and
`-(1 + εEin) * (eVec ⬝ᵥ xHat)`. -/
def biObjNearOptimalRhs {n : Type*} [Fintype n] (cVec eVec : n → ℝ)
    (εCost εEin : ℝ) (xHat : n → ℝ) : Fin 2 → ℝ :=
  ![-(1 + εCost) * dotProduct cVec xHat, -(1 + εEin) * dotProduct eVec xHat]

theorem biObjNearOptimalRhs_def {n : Type*} [Fintype n] (cVec eVec : n → ℝ)
    (εCost εEin : ℝ) (xHat : n → ℝ) :
    biObjNearOptimalRhs cVec eVec εCost εEin xHat =
      ![-(1 + εCost) * dotProduct cVec xHat, -(1 + εEin) * dotProduct eVec xHat] := rfl

@[simp, grind =]
theorem biObjNearOptimalRhs_zero {n : Type*} [Fintype n] (cVec eVec : n → ℝ)
    (εCost εEin : ℝ) (xHat : n → ℝ) :
    biObjNearOptimalRhs cVec eVec εCost εEin xHat 0 = -(1 + εCost) * dotProduct cVec xHat := rfl

@[simp, grind =]
theorem biObjNearOptimalRhs_one {n : Type*} [Fintype n] (cVec eVec : n → ℝ)
    (εCost εEin : ℝ) (xHat : n → ℝ) :
    biObjNearOptimalRhs cVec eVec εCost εEin xHat 1 = -(1 + εEin) * dotProduct eVec xHat := rfl

/-- Every bi-objective near-optimal fiber of a linear program `lpFeasibleSpace A b` with linear
objectives `dotProduct cVec` and `dotProduct eVec` is itself a linear program obtained by
appending two rows via `Matrix.fromRows`. -/
theorem pointEpsOptimalSpace_lpFeasibleSpace_eq {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (cVec eVec : n → ℝ) (εCost εEin : ℝ) (xHat : n → ℝ) :
    pointEpsOptimalSpace (lpFeasibleSpace A b)
        (biObj (dotProduct cVec) (dotProduct eVec)) ![εCost, εEin] xHat =
      lpFeasibleSpace (Matrix.fromRows A (biObjNearOptimalRows cVec eVec))
        (Sum.elim b (biObjNearOptimalRhs cVec eVec εCost εEin xHat)) := by
  rw [pointEpsOptimalSpace_biObj, lpFeasibleSpace_fromRows]
  ext x
  simp only [Set.mem_inter_iff, mem_lpFeasibleSpace_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [Fin.forall_fin_two]
  simp only [biObjNearOptimalRows_def, biObjNearOptimalRhs_zero, biObjNearOptimalRhs_one,
    Matrix.mulVec, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, neg_dotProduct]
  constructor <;> rintro ⟨h0, h1⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Linear weight vector on `EstDecisionVar Tech Res H TD` summing annual resource usage across a
resource subset `R : Finset Res` over the clustered typical-day horizon `thtd`. -/
def estResourceGroupVec {Tech Res T H TD : Type*} [Fintype T] [DecidableEq Res]
    [DecidableEq H] [DecidableEq TD]
    (thtd : T → H × TD) (R : Finset Res) : EstDecisionVar Tech Res H TD → ℝ :=
  Sum.elim (fun _ ↦ 0) (fun p ↦ if p.1 ∈ R then (typicalDayWeight thtd p.2 : ℝ) else 0)

theorem estResourceGroupVec_def {Tech Res T H TD : Type*} [Fintype T] [DecidableEq Res]
    [DecidableEq H] [DecidableEq TD] (thtd : T → H × TD) (R : Finset Res) :
    (estResourceGroupVec thtd R : EstDecisionVar Tech Res H TD → ℝ) =
      Sum.elim (fun _ : Tech ↦ 0)
        (fun p ↦ if p.1 ∈ R then (typicalDayWeight thtd p.2 : ℝ) else 0) := rfl

@[simp, grind =]
theorem estResourceGroupVec_inl {Tech Res T H TD : Type*} [Fintype T] [DecidableEq Res]
    [DecidableEq H] [DecidableEq TD] (thtd : T → H × TD) (R : Finset Res) (j : Tech) :
    estResourceGroupVec thtd R (.inl j) = 0 := rfl

@[simp, grind =]
theorem estResourceGroupVec_inr {Tech Res T H TD : Type*} [Fintype T] [DecidableEq Res]
    [DecidableEq H] [DecidableEq TD] (thtd : T → H × TD) (R : Finset Res)
    (i : Res) (h : H) (td : TD) :
    estResourceGroupVec thtd R (Sum.inr (i, h, td) : EstDecisionVar Tech Res H TD) =
      if i ∈ R then (typicalDayWeight thtd (h, td) : ℝ) else 0 := rfl

/-- Inner-product identity for `estResourceGroupVec`: `dotProduct (estResourceGroupVec thtd R) x`
equals the resource-group sum $\sum_{i \in \overline{RES}} \sum_{t \in T} \mathbf{F_t}(i,
\mathrm{THTD}(t))$. -/
theorem dotProduct_estResourceGroupVec {Tech Res T H TD : Type*}
    [Fintype Tech] [Fintype Res] [Fintype T] [Fintype H] [Fintype TD]
    [DecidableEq Res] [DecidableEq H] [DecidableEq TD]
    (thtd : T → H × TD) (R : Finset Res) (x : EstDecisionVar Tech Res H TD → ℝ) :
    dotProduct (estResourceGroupVec thtd R) x =
      ∑ i ∈ R, ∑ t : T, x (.inr (i, (thtd t).1, (thtd t).2)) := by
  simp only [dotProduct, Fintype.sum_sum_type, estResourceGroupVec_inl, zero_mul,
    Finset.sum_const_zero, zero_add]
  rw [Fintype.sum_prod_type]
  have hterm : ∀ i : Res,
      (∑ p : H × TD, estResourceGroupVec (Tech := Tech) thtd R (.inr (i, p.1, p.2)) *
        x (.inr (i, p.1, p.2))) =
      if i ∈ R then ∑ t : T, x (.inr (i, (thtd t).1, (thtd t).2)) else 0 := by
    intro i
    simp_rw [estResourceGroupVec_inr]
    by_cases hi : i ∈ R
    · simp only [hi, ↓reduceIte]
      exact (sum_typicalDay_eq_weighted_sum thtd (fun p ↦ x (.inr (i, p.1, p.2)))).symm
    · simp [hi]
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.filter_univ_mem]

/-- The 22 energy and non-energy resources of the Belgian EnergyScope TD model (7 endogenous and
15 exogenous). -/
inductive BelgianResource : Type
  | wood | wetBiomass | waste | wind | solar | hydro | geothermal
  | ammonia | ammoniaRe | elecImport | methanol | methanolRe | h2 | h2Re
  | coal | gas | gasRe | lfo | gasoline | diesel | bioDiesel | bioEthanol
  deriving DecidableEq, Repr

instance instFintypeBelgianResource : Fintype BelgianResource where
  elems := {.wood, .wetBiomass, .waste, .wind, .solar, .hydro, .geothermal,
    .ammonia, .ammoniaRe, .elecImport, .methanol, .methanolRe, .h2, .h2Re,
    .coal, .gas, .gasRe, .lfo, .gasoline, .diesel, .bioDiesel, .bioEthanol}
  complete r := by cases r <;> decide

/-- Boolean classifier distinguishing the 7 endogenous Belgian resources from the 15 exogenous
resources. -/
def isEndogenousBelgianResource : BelgianResource → Bool
  | .wood | .wetBiomass | .waste | .wind | .solar | .hydro | .geothermal => true
  | _ => false

/-- Finite set $RES_{\mathrm{endo}}$ of the 7 endogenous Belgian resources. -/
def endogenousResources : Finset BelgianResource :=
  Finset.univ.filter (fun r ↦ isEndogenousBelgianResource r = true)

/-- Finite set $RES_{\mathrm{exo}}$ of the 15 exogenous (imported) Belgian resources. -/
def exogenousResources : Finset BelgianResource :=
  Finset.univ.filter (fun r ↦ isEndogenousBelgianResource r = false)

/-- Cardinality and exact partition properties of `endogenousResources` and
`exogenousResources` across `BelgianResource`. -/
theorem belgianResources_partition :
    Fintype.card BelgianResource = 22 ∧
      endogenousResources.card = 7 ∧
      exogenousResources.card = 15 ∧
      Disjoint endogenousResources exogenousResources ∧
      endogenousResources ∪ exogenousResources = Finset.univ := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  ext r
  cases r <;> decide

/-- 2035 Belgian resource specific operating cost $c_{\mathrm{op}}$ (`€/MWh_fuel`) for the 20
tabulated resources (`none` for untabulated `geothermal` and `coal`). -/
noncomputable def belgianResourceOpCost : BelgianResource → Option ℝ
  | .hydro | .solar | .wind => some 0
  | .waste => some (231 / 10) | .wetBiomass => some (576 / 100) | .wood => some (328 / 10)
  | .ammonia => some 76 | .ammoniaRe => some (818 / 10) | .diesel => some (797 / 10)
  | .bioDiesel => some 120 | .elecImport => some (843 / 10) | .gas => some (443 / 10)
  | .gasRe => some 118 | .gasoline => some (824 / 10) | .bioEthanol | .methanolRe => some 111
  | .h2 => some (875 / 10) | .h2Re => some 119 | .lfo => some (602 / 10) | .methanol => some 82
  | .geothermal | .coal => none

/-- 2035 Belgian resource specific operating invested energy $e_{\mathrm{op}}$ (`MWh/MWh_fuel`) for
the 20 tabulated resources (`none` for untabulated `geothermal` and `coal`). -/
noncomputable def belgianResourceOpEnergy : BelgianResource → Option ℝ
  | .hydro | .solar | .wind => some 0
  | .waste => some (577 / 10000) | .wetBiomass => some (559 / 10000) | .wood => some (491 / 10000)
  | .ammonia => some (174 / 1000) | .ammoniaRe => some (295 / 1000) | .diesel => some (210 / 1000)
  | .bioDiesel | .bioEthanol => some (101 / 1000) | .elecImport => some (123 / 1000)
  | .gas => some (608 / 10000) | .gasRe => some (147 / 1000) | .gasoline => some (281 / 1000)
  | .h2 => some (83 / 1000) | .h2Re => some (134 / 1000) | .lfo => some (204 / 1000)
  | .methanol => some (798 / 10000) | .methanolRe => some (146 / 1000)
  | .geothermal | .coal => none

/-- Every tabulated 2035 Belgian resource operating cost and operating energy parameter is
nonnegative. -/
theorem belgianResourceData_nonneg (r : BelgianResource) :
    (∀ v, belgianResourceOpCost r = some v → 0 ≤ v) ∧
      (∀ v, belgianResourceOpEnergy r = some v → 0 ≤ v) := by
  cases r <;> simp [belgianResourceOpCost, belgianResourceOpEnergy] <;> norm_num

/-- The 8 end-use demand (EUD) categories of EnergyScope TD across electricity, heat, transport,
and non-energy sectors. -/
inductive EndUseDemandType : Type
  | elecOther | lighting | heatHighT | heatLowTSH | heatLowTHW
  | passengerMobility | freight | nonEnergy
  deriving DecidableEq, Repr

instance instFintypeEndUseDemandType : Fintype EndUseDemandType where
  elems := {.elecOther, .lighting, .heatHighT, .heatLowTSH, .heatLowTHW,
    .passengerMobility, .freight, .nonEnergy}
  complete d := by cases d <;> decide

/-- 2035 Belgian annual end-use demand values (`TWhe`, `TWh`, `Mpass.-km`, `Mt-km`). -/
noncomputable def belgianEud2035 : EndUseDemandType → ℝ
  | .elecOther => 621 / 10 | .lighting => 30 | .heatHighT => 504 / 10 | .heatLowTSH => 118
  | .heatLowTHW => 292 / 10 | .passengerMobility => 194 | .freight => 98 | .nonEnergy => 531 / 10

/-- Every 2035 Belgian end-use demand category has strictly positive annual demand. -/
theorem belgianEud2035_pos (d : EndUseDemandType) : 0 < belgianEud2035 d := by
  cases d <;> norm_num [belgianEud2035]

end BiObjectiveAndBelgianData

/-! ### 3. Resource-group superadditivity and multi-sectoral Belgian LP benchmarks -/

section SuperadditivityAndBenchmark

/-- Indicator vector of the empty finset is `0`. -/
theorem indicatorVec_empty {ι : Type*} : indicatorVec (∅ : Finset ι) = 0 := by
  ext i
  simp [indicatorVec_of_notMem]

/-- Disjoint finset additivity of `indicatorVec`: for disjoint subsets `R₁` and `R₂`,
`indicatorVec (R₁ ∪ R₂) = indicatorVec R₁ + indicatorVec R₂`. -/
theorem indicatorVec_union_of_disjoint {ι : Type*} [DecidableEq ι] {R₁ R₂ : Finset ι}
    (hdisj : Disjoint R₁ R₂) :
    indicatorVec (R₁ ∪ R₂) = indicatorVec R₁ + indicatorVec R₂ := by
  ext i
  rw [Pi.add_apply]
  by_cases hi₁ : i ∈ R₁
  · have hi₂ : i ∉ R₂ := Finset.disjoint_left.mp hdisj hi₁
    have hiu : i ∈ R₁ ∪ R₂ := Finset.mem_union_left R₂ hi₁
    rw [indicatorVec_of_mem hiu, indicatorVec_of_mem hi₁, indicatorVec_of_notMem hi₂, add_zero]
  · by_cases hi₂ : i ∈ R₂
    · have hiu : i ∈ R₁ ∪ R₂ := Finset.mem_union_right R₁ hi₂
      rw [indicatorVec_of_mem hiu, indicatorVec_of_notMem hi₁, indicatorVec_of_mem hi₂, zero_add]
    · have hiu : i ∉ R₁ ∪ R₂ := by simp [hi₁, hi₂]
      rw [indicatorVec_of_notMem hiu, indicatorVec_of_notMem hi₁, indicatorVec_of_notMem hi₂,
        add_zero]

/-- Superadditivity of `singleObjOptimalThreshold` on any nonempty subset `S : Set (ι → ℝ)`. -/
theorem singleObjOptimalThreshold_add_le {ι : Type*} [Fintype ι] {S : Set (ι → ℝ)}
    {d₁ d₂ : ι → ℝ} (hS : S.Nonempty)
    (hbdd₁ : BddBelow (dotProduct d₁ '' S)) (hbdd₂ : BddBelow (dotProduct d₂ '' S)) :
    singleObjOptimalThreshold S d₁ + singleObjOptimalThreshold S d₂ ≤
      singleObjOptimalThreshold S (d₁ + d₂) := by
  refine le_singleObjOptimalThreshold hS fun x hx ↦ ?_
  rw [add_dotProduct]
  exact add_le_add (singleObjOptimalThreshold_le hbdd₁ hx) (singleObjOptimalThreshold_le hbdd₂ hx)

/-- Superadditivity of the exact multi-objective threshold $c^\star$:
$c^\star(\mathbf{d}_1) + c^\star(\mathbf{d}_2) \le c^\star(\mathbf{d}_1 + \mathbf{d}_2)$. -/
theorem multiOptimalThreshold_add_le {ι κ : Type*} [Fintype ι]
    {X : Set (ι → ℝ)} {f : (ι → ℝ) → κ → ℝ} {ε : κ → ℝ} {d₁ d₂ : ι → ℝ}
    (hne : (multiEpsOptimalSpace X f ε).Nonempty)
    (hbdd₁ : BddBelow (dotProduct d₁ '' multiEpsOptimalSpace X f ε))
    (hbdd₂ : BddBelow (dotProduct d₂ '' multiEpsOptimalSpace X f ε)) :
    multiOptimalThreshold X f ε d₁ + multiOptimalThreshold X f ε d₂ ≤
      multiOptimalThreshold X f ε (d₁ + d₂) := by
  rw [multiOptimalThreshold_eq_singleObjOptimalThreshold,
    multiOptimalThreshold_eq_singleObjOptimalThreshold,
    multiOptimalThreshold_eq_singleObjOptimalThreshold]
  exact singleObjOptimalThreshold_add_le hne hbdd₁ hbdd₂

/-- Superadditivity of the finite-sample multi-objective threshold $\tilde{c}$ (`alg2Threshold`):
$\tilde{c}(\mathbf{d}_1) + \tilde{c}(\mathbf{d}_2) \le \tilde{c}(\mathbf{d}_1 + \mathbf{d}_2)$. -/
theorem alg2Threshold_add_le {ι κ : Type*} [Fintype ι]
    {X : Set (ι → ℝ)} {f : (ι → ℝ) → κ → ℝ} {Pm : Finset (ι → ℝ)} (hPm : Pm.Nonempty)
    {ε : κ → ℝ} {d₁ d₂ : ι → ℝ}
    (hf : IsNonnegObjectives X f) (hε : ∀ k, 0 ≤ ε k) (hPmX : (↑Pm : Set (ι → ℝ)) ⊆ X)
    (hbdd₁ : BddBelow (dotProduct d₁ '' approxMultiEpsOptimalSpace X f Pm ε))
    (hbdd₂ : BddBelow (dotProduct d₂ '' approxMultiEpsOptimalSpace X f Pm ε)) :
    alg2Threshold X f Pm hPm ε d₁ + alg2Threshold X f Pm hPm ε d₂ ≤
      alg2Threshold X f Pm hPm ε (d₁ + d₂) := by
  obtain ⟨c₁, hc₁⟩ := hbdd₁
  obtain ⟨c₂, hc₂⟩ := hbdd₂
  have hbdd12 : BddBelow (dotProduct (d₁ + d₂) '' approxMultiEpsOptimalSpace X f Pm ε) := by
    refine ⟨c₁ + c₂, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [add_dotProduct]
    exact add_le_add (hc₁ ⟨x, hx, rfl⟩) (hc₂ ⟨x, hx, rfl⟩)
  rw [alg2Threshold_eq_approxOptimalThreshold hPm hf hε hPmX ⟨c₁, hc₁⟩,
    alg2Threshold_eq_approxOptimalThreshold hPm hf hε hPmX ⟨c₂, hc₂⟩,
    alg2Threshold_eq_approxOptimalThreshold hPm hf hε hPmX hbdd12,
    approxOptimalThreshold_eq_singleObjOptimalThreshold,
    approxOptimalThreshold_eq_singleObjOptimalThreshold,
    approxOptimalThreshold_eq_singleObjOptimalThreshold]
  exact singleObjOptimalThreshold_add_le (approxMultiEpsOptimalSpace_nonempty hPm hPmX hf hε)
    ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩

private lemma bddBelow_indicatorVec_of_nonneg {ι : Type*} [Fintype ι] {S : Set (ι → ℝ)}
    (hS : ∀ x ∈ S, ∀ i, 0 ≤ x i) (R : Finset ι) :
    BddBelow (dotProduct (indicatorVec R) '' S) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [dotProduct_indicatorVec]
  exact Finset.sum_nonneg fun i _ ↦ hS x hx i

/-- Group vs. singleton superadditivity for `multiOptimalThreshold`: on any feasible set `X` with
nonnegative coordinates, the sum of individual resource thresholds over `i ∈ R` is bounded above by
the group threshold `multiOptimalThreshold X f ε (indicatorVec R)`. -/
theorem sum_singleton_le_multiOptimalThreshold_indicatorVec {ι κ : Type*} [Fintype ι]
    {X : Set (ι → ℝ)} {f : (ι → ℝ) → κ → ℝ} {ε : κ → ℝ}
    (hne : (multiEpsOptimalSpace X f ε).Nonempty) (hXnonneg : ∀ x ∈ X, ∀ i, 0 ≤ x i)
    (R : Finset ι) :
    (∑ i ∈ R, multiOptimalThreshold X f ε (indicatorVec ({i} : Finset ι))) ≤
      multiOptimalThreshold X f ε (indicatorVec R) := by
  classical
  have hSnonneg : ∀ x ∈ multiEpsOptimalSpace X f ε, ∀ i, 0 ≤ x i :=
    fun x hx ↦ hXnonneg x (multiEpsOptimalSpace_subset X f ε hx)
  refine Finset.induction_on R ?_ ?_
  · simp only [Finset.sum_empty, indicatorVec_empty,
      multiOptimalThreshold_eq_singleObjOptimalThreshold]
    exact le_singleObjOptimalThreshold hne fun x _ ↦ by simp
  · intro a s ha ih
    have hdisj : Disjoint ({a} : Finset ι) s := Finset.disjoint_singleton_left.mpr ha
    have hunion : insert a s = ({a} : Finset ι) ∪ s := (Finset.singleton_union a s).symm
    rw [Finset.sum_insert ha, hunion, indicatorVec_union_of_disjoint hdisj]
    exact (add_le_add le_rfl ih).trans (multiOptimalThreshold_add_le hne
      (bddBelow_indicatorVec_of_nonneg hSnonneg {a})
      (bddBelow_indicatorVec_of_nonneg hSnonneg s))

/-- Group vs. singleton superadditivity for `alg2Threshold` ($\tilde{c}$): on any feasible set `X`
with nonnegative coordinates, $\sum_{i \in R} \tilde{c}(\{i\}) \le \tilde{c}(R)$. Consequently,
every individual resource in `R` can have threshold $0$ while the group `R` has strictly positive
threshold $\tilde{c}(R) > 0$. -/
theorem sum_singleton_le_alg2Threshold_indicatorVec {ι κ : Type*} [Fintype ι]
    {X : Set (ι → ℝ)} {f : (ι → ℝ) → κ → ℝ} {Pm : Finset (ι → ℝ)} (hPm : Pm.Nonempty)
    {ε : κ → ℝ} (hf : IsNonnegObjectives X f) (hε : ∀ k, 0 ≤ ε k)
    (hPmX : (↑Pm : Set (ι → ℝ)) ⊆ X) (hXnonneg : ∀ x ∈ X, ∀ i, 0 ≤ x i) (R : Finset ι) :
    (∑ i ∈ R, alg2Threshold X f Pm hPm ε (indicatorVec ({i} : Finset ι))) ≤
      alg2Threshold X f Pm hPm ε (indicatorVec R) := by
  classical
  have hSnonneg : ∀ x ∈ approxMultiEpsOptimalSpace X f Pm ε, ∀ i, 0 ≤ x i :=
    fun x hx ↦ hXnonneg x (approxMultiEpsOptimalSpace_subset X f Pm ε hx)
  refine Finset.induction_on R ?_ ?_
  · simp only [Finset.sum_empty, indicatorVec_empty]
    rw [alg2Threshold_eq_approxOptimalThreshold hPm hf hε hPmX ⟨0, by rintro _ ⟨x, _, rfl⟩; simp⟩,
      approxOptimalThreshold_eq_singleObjOptimalThreshold]
    exact le_singleObjOptimalThreshold (approxMultiEpsOptimalSpace_nonempty hPm hPmX hf hε)
      fun x _ ↦ by simp
  · intro a s ha ih
    have hdisj : Disjoint ({a} : Finset ι) s := Finset.disjoint_singleton_left.mpr ha
    have hunion : insert a s = ({a} : Finset ι) ∪ s := (Finset.singleton_union a s).symm
    rw [Finset.sum_insert ha, hunion, indicatorVec_union_of_disjoint hdisj]
    exact (add_le_add le_rfl ih).trans (alg2Threshold_add_le hPm hf hε hPmX
      (bddBelow_indicatorVec_of_nonneg hSnonneg {a})
      (bddBelow_indicatorVec_of_nonneg hSnonneg s))

/-- Concrete two-technology rate specification (offshore and onshore wind/solar conversion) with
strictly positive lifetimes, instantiating `EnergyScopeTechRates`. -/
noncomputable def estdDemoTechRates : EnergyScopeTechRates (Fin 2) where
  tau := ![1 / 20, 1 / 20]
  unitInvCost := ![200, 100]
  unitMaintCost := ![5, 5]
  unitConstrGwp := ![25, 25]
  unitConstrEnergy := ![250, 500]
  lifetime := ![25, 25]

/-- Concrete four-resource rate specification (`0` endogenous renewable resource coupled to
technology capacities, `1` natural gas with $0.2\;\mathrm{MtCO}_2/\mathrm{TWh}$, `2` low-cost
imported fuel, `3` low-invested-energy imported fuel) instantiating `EnergyScopeResRates`. -/
noncomputable def estdDemoResRates : EnergyScopeResRates (Fin 4) where
  cOpUnit := ![1, 3, 2, 4]
  eOpUnit := ![1, 3, 4, 2]
  gwpOpUnit := ![0, 1 / 5, 0, 0]

/-- Strictly positive lifetimes on `estdDemoTechRates`. -/
theorem estdDemoTechRates_lifetime_pos (j : Fin 2) : 0 < estdDemoTechRates.lifetime j := by
  fin_cases j <;> norm_num [estdDemoTechRates]

/-- Non-uniform 4-period typical-day clustering map assigning 3 base-load periods (`0, 1, 2`) to
typical day `(0, 0)` (weight `3`) and 1 peak period (`3`) to typical day `(0, 1)` (weight `1`). -/
def estdDemoThtd : Fin 4 → Fin 1 × Fin 2
  | 0 | 1 | 2 => (0, 0)
  | 3 => (0, 1)

/-- Constraint matrix on `EstDecisionVar (Fin 2) (Fin 4) (Fin 1) (Fin 2)` enforcing coordinate
nonnegativity (`1`), annual total supply `= 380`, capacity-coupled endogenous generation
`u_0 ≤ 100 * cap_0 + 85 * cap_1` (`cap_0, cap_1 ≤ 1`), and life-cycle GWP `≤ 35`. -/
noncomputable def estdDemoMatrix :
    Matrix (EstDecisionVar (Fin 2) (Fin 4) (Fin 1) (Fin 2) ⊕ Fin 6)
      (EstDecisionVar (Fin 2) (Fin 4) (Fin 1) (Fin 2)) ℝ :=
  Matrix.fromRows 1 (Matrix.of
    ![estResourceGroupVec estdDemoThtd Finset.univ,
      -estResourceGroupVec estdDemoThtd Finset.univ,
      Sum.elim ![100, 85] 0 - estResourceGroupVec estdDemoThtd {0},
      Sum.elim ![-1, 0] 0,
      Sum.elim ![0, -1] 0,
      -estGwpVec estdDemoThtd estdDemoTechRates estdDemoResRates])

/-- Right-hand side vector for `estdDemoMatrix` enforcing `gwpBudgetBelgium2035 = 35`. -/
noncomputable def estdDemoRhs :
    EstDecisionVar (Fin 2) (Fin 4) (Fin 1) (Fin 2) ⊕ Fin 6 → ℝ :=
  Sum.elim 0 ![380, -380, 0, -1, -1, -gwpBudgetBelgium2035]

/-- Combined technology-capacity and typical-day resource-flow LP feasible space. -/
noncomputable def estdDemoSpace :
    Set (EstDecisionVar (Fin 2) (Fin 4) (Fin 1) (Fin 2) → ℝ) :=
  lpFeasibleSpace estdDemoMatrix estdDemoRhs

/-- Combined bi-objective `(C_tot, E_in)` map generated by `estCostVec` and `estEnergyVec`. -/
noncomputable def estdDemoObj :
    (EstDecisionVar (Fin 2) (Fin 4) (Fin 1) (Fin 2) → ℝ) → Fin 2 → ℝ :=
  biObj (dotProduct (estCostVec estdDemoThtd estdDemoTechRates estdDemoResRates))
    (dotProduct (estEnergyVec estdDemoThtd estdDemoTechRates estdDemoResRates))

private def estdDemoFlow (z : EstDecisionVar (Fin 2) (Fin 4) (Fin 1) (Fin 2) → ℝ) (i : Fin 4) :
    ℝ :=
  3 * z (.inr (i, 0, 0)) + z (.inr (i, 0, 1))

private lemma estdDemo_linear_eval (z : EstDecisionVar (Fin 2) (Fin 4) (Fin 1) (Fin 2) → ℝ) :
    let u := estdDemoFlow z
    (∀ i : Fin 4, dotProduct (estResourceGroupVec estdDemoThtd {i}) z = u i) ∧
      dotProduct (estResourceGroupVec estdDemoThtd ({1, 2, 3} : Finset (Fin 4))) z =
        u 1 + u 2 + u 3 ∧
      dotProduct (estResourceGroupVec estdDemoThtd Finset.univ) z = u 0 + u 1 + u 2 + u 3 ∧
      dotProduct (estCostVec estdDemoThtd estdDemoTechRates estdDemoResRates) z =
        15 * z (.inl 0) + 10 * z (.inl 1) + u 0 + 3 * u 1 + 2 * u 2 + 4 * u 3 ∧
      dotProduct (estEnergyVec estdDemoThtd estdDemoTechRates estdDemoResRates) z =
        10 * z (.inl 0) + 20 * z (.inl 1) + u 0 + 3 * u 1 + 4 * u 2 + 2 * u 3 ∧
      dotProduct (estGwpVec estdDemoThtd estdDemoTechRates estdDemoResRates) z =
        z (.inl 0) + z (.inl 1) + (1 / 5) * u 1 := by
  have hw0 : typicalDayWeight estdDemoThtd (0, 0) = 3 := by decide
  have hw1 : typicalDayWeight estdDemoThtd (0, 1) = 1 := by decide
  refine ⟨fun i ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases i <;>
      simp [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, hw0, hw1,
        estdDemoFlow]
  · simp [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_four, hw0, hw1, estdDemoFlow]
  · simp [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_four, hw0, hw1, estdDemoFlow]
  · simp [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_four, hw0, hw1, estdDemoTechRates, estdDemoResRates, estdDemoFlow]
    ring
  · simp [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_four, hw0, hw1, estdDemoTechRates, estdDemoResRates, estdDemoFlow]
    ring
  · simp [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_four, hw0, hw1, estdDemoTechRates, estdDemoResRates, estdDemoFlow]
    ring

private lemma mem_estdDemoSpace_iff {z : EstDecisionVar (Fin 2) (Fin 4) (Fin 1) (Fin 2) → ℝ} :
    z ∈ estdDemoSpace ↔
      (∀ v, 0 ≤ z v) ∧
        estdDemoFlow z 0 + estdDemoFlow z 1 + estdDemoFlow z 2 + estdDemoFlow z 3 = 380 ∧
        estdDemoFlow z 0 ≤ 100 * z (.inl 0) + 85 * z (.inl 1) ∧
        z (.inl 0) ≤ 1 ∧ z (.inl 1) ≤ 1 ∧
        z (.inl 0) + z (.inl 1) + (1 / 5) * estdDemoFlow z 1 ≤ 35 := by
  obtain ⟨_, _, hUniv, _, _, hGwp⟩ := estdDemo_linear_eval z
  have h0 := (estdDemo_linear_eval z).1 0
  have hCap : dotProduct (Sum.elim ![100, 85] (0 : Fin 4 × Fin 1 × Fin 2 → ℝ)) z =
      100 * z (.inl 0) + 85 * z (.inl 1) := by
    simp [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
  have hC0 : dotProduct (Sum.elim ![-1, 0] (0 : Fin 4 × Fin 1 × Fin 2 → ℝ)) z = -z (.inl 0) := by
    simp [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
  have hC1 : dotProduct (Sum.elim ![0, -1] (0 : Fin 4 × Fin 1 × Fin 2 → ℝ)) z = -z (.inl 1) := by
    simp [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
  rw [estdDemoSpace, estdDemoMatrix, estdDemoRhs, lpFeasibleSpace_fromRows, Set.mem_inter_iff,
    mem_lpFeasibleSpace_iff, mem_lpFeasibleSpace_iff]
  simp only [Matrix.one_mulVec, Pi.zero_apply, gwpBudgetBelgium2035_def]
  refine and_congr_right fun _ ↦ ?_
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true, Matrix.mulVec, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_succ, neg_dotProduct, sub_dotProduct, hUniv, hCap, h0,
    hC0, hC1, hGwp]
  constructor
  · rintro ⟨r0, r1, r2, r3, r4, r5⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hsum, hgen, hc0, hc1, hg⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Headline multi-sectoral planning theorem on the combined technology-capacity and typical-day
hourly resource-flow LP `estdDemoSpace` (`EstDecisionVar (Fin 2) (Fin 4) (Fin 1) (Fin 2)`):
1. Non-uniform typical-day weights `(3, 1)` under `estdDemoThtd`, nonnegative bi-objectives, and
   life-cycle greenhouse-gas cap `dotProduct estGwpVec z ≤ gwpBudgetBelgium2035` (`= 35`);
2. Distinct LP optima `zCost` and `zEin` (both installing full endogenous capacities `![1, 1]`)
   forming a `2`-point approximate Pareto front `Pm = {zCost, zEin}`, with row-stacked LP fiber
   representation via `biObjNearOptimalRows` and `biObjNearOptimalRhs`;
3. At `50%` tolerance `ε = ![1/2, 1/2]`, the exogenous resource group `rExo = {1, 2, 3}` has
   strictly positive exact and finite-sample thresholds `multiOptimalThreshold = alg2Threshold =
   195` (uniquely characterizing `multiNonImpliedNecessaryConditions`), whereas every individual
   resource `i : Fin 4` has `multiOptimalThreshold = alg2Threshold = 0`. -/
theorem estdDemo_exogenous_group_necessary_individual_optional :
    let cVec := estCostVec estdDemoThtd estdDemoTechRates estdDemoResRates
    let eVec := estEnergyVec estdDemoThtd estdDemoTechRates estdDemoResRates
    let gVec := estGwpVec estdDemoThtd estdDemoTechRates estdDemoResRates
    let zCost : EstDecisionVar (Fin 2) (Fin 4) (Fin 1) (Fin 2) → ℝ :=
      Sum.elim ![1, 1] (fun (i, _, td) ↦
        if i = 0 then (if td = 0 then 35 else 80)
        else if i = 2 ∧ td = 0 then 65 else 0)
    let zEin : EstDecisionVar (Fin 2) (Fin 4) (Fin 1) (Fin 2) → ℝ :=
      Sum.elim ![1, 1] (fun (i, _, td) ↦
        if i = 0 then (if td = 0 then 35 else 80)
        else if i = 3 ∧ td = 0 then 65 else 0)
    let Pm : Finset (EstDecisionVar (Fin 2) (Fin 4) (Fin 1) (Fin 2) → ℝ) := {zCost, zEin}
    let hPm : Pm.Nonempty := Finset.insert_nonempty zCost {zEin}
    let ε : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let rExo : Finset (Fin 4) := {1, 2, 3}
    typicalDayWeight estdDemoThtd (0, 0) = 3 ∧ typicalDayWeight estdDemoThtd (0, 1) = 1 ∧
      (∀ z ∈ estdDemoSpace, dotProduct gVec z ≤ gwpBudgetBelgium2035) ∧
      IsNonnegObjectives estdDemoSpace estdDemoObj ∧
      zCost ∈ Optimization.argminOn estdDemoSpace (dotProduct cVec) ∧
      zEin ∈ Optimization.argminOn estdDemoSpace (dotProduct eVec) ∧
      IsApproxParetoFront estdDemoSpace estdDemoObj 2 Pm ∧
      pointEpsOptimalSpace estdDemoSpace estdDemoObj ε zCost =
        lpFeasibleSpace (Matrix.fromRows estdDemoMatrix (biObjNearOptimalRows cVec eVec))
          (Sum.elim estdDemoRhs (biObjNearOptimalRhs cVec eVec (1 / 2) (1 / 2) zCost)) ∧
      multiOptimalThreshold estdDemoSpace estdDemoObj ε
        (estResourceGroupVec estdDemoThtd rExo) = 195 ∧
      alg2Threshold estdDemoSpace estdDemoObj Pm hPm ε
        (estResourceGroupVec estdDemoThtd rExo) = 195 ∧
      multiNonImpliedNecessaryConditions estdDemoSpace estdDemoObj ε
        (linearSumCondSet estdDemoSpace (estResourceGroupVec estdDemoThtd rExo)) =
          {linearSumCond estdDemoSpace (estResourceGroupVec estdDemoThtd rExo) 195} ∧
      (∀ i : Fin 4,
        multiOptimalThreshold estdDemoSpace estdDemoObj ε
          (estResourceGroupVec estdDemoThtd ({i} : Finset (Fin 4))) = 0 ∧
        alg2Threshold estdDemoSpace estdDemoObj Pm hPm ε
          (estResourceGroupVec estdDemoThtd ({i} : Finset (Fin 4))) = 0) := by
  intro cVec eVec gVec zCost zEin Pm hPm ε rExo
  have hzCost : zCost ∈ estdDemoSpace := mem_estdDemoSpace_iff.mpr
    ⟨fun v ↦ by
        rcases v with j | ⟨i, h, td⟩
        · fin_cases j <;> simp [zCost]
        · fin_cases i <;> fin_cases h <;> fin_cases td <;> norm_num [zCost],
     by norm_num [estdDemoFlow, zCost]⟩
  have hzEin : zEin ∈ estdDemoSpace := mem_estdDemoSpace_iff.mpr
    ⟨fun v ↦ by
        rcases v with j | ⟨i, h, td⟩
        · fin_cases j <;> simp [zEin]
        · fin_cases i <;> fin_cases h <;> fin_cases td <;> norm_num [zEin],
     by norm_num [estdDemoFlow, zEin]⟩
  have hFlowNonneg : ∀ z ∈ estdDemoSpace, ∀ i : Fin 4, 0 ≤ estdDemoFlow z i := fun z hz i ↦ by
    have hv := (mem_estdDemoSpace_iff.mp hz).1
    have h0 := hv (.inr (i, 0, 0)); have h1 := hv (.inr (i, 0, 1))
    dsimp [estdDemoFlow]; linarith
  have hfNonneg : IsNonnegObjectives estdDemoSpace estdDemoObj := by
    rw [estdDemoObj, isNonnegObjectives_biObj_iff]
    constructor <;> intro z hz
    · obtain ⟨hv, _⟩ := mem_estdDemoSpace_iff.mp hz
      have h0 := hv (.inl 0); have h1 := hv (.inl 1)
      have u0 := hFlowNonneg z hz 0; have u1 := hFlowNonneg z hz 1
      have u2 := hFlowNonneg z hz 2; have u3 := hFlowNonneg z hz 3
      rw [(estdDemo_linear_eval z).2.2.2.1]; linarith
    · obtain ⟨hv, _⟩ := mem_estdDemoSpace_iff.mp hz
      have h0 := hv (.inl 0); have h1 := hv (.inl 1)
      have u0 := hFlowNonneg z hz 0; have u1 := hFlowNonneg z hz 1
      have u2 := hFlowNonneg z hz 2; have u3 := hFlowNonneg z hz 3
      rw [(estdDemo_linear_eval z).2.2.2.2.1]; linarith
  have hcCost : dotProduct cVec zCost = 600 ∧ dotProduct eVec zCost = 995 := by
    change dotProduct (estCostVec _ _ _) zCost = 600 ∧ dotProduct (estEnergyVec _ _ _) zCost = 995
    rw [(estdDemo_linear_eval zCost).2.2.2.1, (estdDemo_linear_eval zCost).2.2.2.2.1]
    norm_num [estdDemoFlow, zCost]
  have hcEin : dotProduct cVec zEin = 990 ∧ dotProduct eVec zEin = 605 := by
    change dotProduct (estCostVec _ _ _) zEin = 990 ∧ dotProduct (estEnergyVec _ _ _) zEin = 605
    rw [(estdDemo_linear_eval zEin).2.2.2.1, (estdDemo_linear_eval zEin).2.2.2.2.1]
    norm_num [estdDemoFlow, zEin]
  have hMinCost : ∀ y ∈ estdDemoSpace, 600 ≤ dotProduct cVec y := fun y hy ↦ by
    obtain ⟨hv, hsum, hgen, hc0, hc1, _⟩ := mem_estdDemoSpace_iff.mp hy
    have u1 := hFlowNonneg y hy 1; have u3 := hFlowNonneg y hy 3
    change 600 ≤ dotProduct (estCostVec _ _ _) y
    rw [(estdDemo_linear_eval y).2.2.2.1]; linarith
  have hMinEin : ∀ y ∈ estdDemoSpace, 605 ≤ dotProduct eVec y := fun y hy ↦ by
    obtain ⟨hv, hsum, hgen, hc0, hc1, _⟩ := mem_estdDemoSpace_iff.mp hy
    have u1 := hFlowNonneg y hy 1; have u2 := hFlowNonneg y hy 2
    change 605 ≤ dotProduct (estEnergyVec _ _ _) y
    rw [(estdDemo_linear_eval y).2.2.2.2.1]; linarith
  have hzCostPar : zCost ∈ Multiobjective.paretoSet estdDemoSpace estdDemoObj := by
    rw [mem_paretoSet_paper_iff]; refine ⟨hzCost, ?_⟩
    rintro ⟨y, hy, hle, k, hlt⟩
    obtain ⟨_, hsum, hgen, hc0, hc1, _⟩ := mem_estdDemoSpace_iff.mp hy
    have u1 := hFlowNonneg y hy 1; have u3 := hFlowNonneg y hy 3
    have hc : dotProduct cVec y ≤ 600 := by simpa [estdDemoObj, cVec, hcCost.1] using hle 0
    have he : dotProduct eVec y ≤ 995 := by simpa [estdDemoObj, eVec, hcCost.2] using hle 1
    change dotProduct (estCostVec _ _ _) y ≤ 600 at hc
    change dotProduct (estEnergyVec _ _ _) y ≤ 995 at he
    rw [(estdDemo_linear_eval y).2.2.2.1] at hc
    rw [(estdDemo_linear_eval y).2.2.2.2.1] at he
    fin_cases k
    · have hk : dotProduct cVec y < 600 := by simpa [estdDemoObj, cVec, hcCost.1] using hlt
      linarith [hMinCost y hy]
    · have hk : dotProduct (estEnergyVec estdDemoThtd estdDemoTechRates estdDemoResRates) y < 995 :=
        by simpa [estdDemoObj, hcCost.2, eVec] using hlt
      rw [(estdDemo_linear_eval y).2.2.2.2.1] at hk; linarith
  have hzEinPar : zEin ∈ Multiobjective.paretoSet estdDemoSpace estdDemoObj := by
    rw [mem_paretoSet_paper_iff]; refine ⟨hzEin, ?_⟩
    rintro ⟨y, hy, hle, k, hlt⟩
    obtain ⟨_, hsum, hgen, hc0, hc1, _⟩ := mem_estdDemoSpace_iff.mp hy
    have u1 := hFlowNonneg y hy 1; have u2 := hFlowNonneg y hy 2
    have hc : dotProduct cVec y ≤ 990 := by simpa [estdDemoObj, cVec, hcEin.1] using hle 0
    have he : dotProduct eVec y ≤ 605 := by simpa [estdDemoObj, eVec, hcEin.2] using hle 1
    change dotProduct (estCostVec _ _ _) y ≤ 990 at hc
    change dotProduct (estEnergyVec _ _ _) y ≤ 605 at he
    rw [(estdDemo_linear_eval y).2.2.2.1] at hc
    rw [(estdDemo_linear_eval y).2.2.2.2.1] at he
    fin_cases k
    · have hk : dotProduct (estCostVec estdDemoThtd estdDemoTechRates estdDemoResRates) y < 990 :=
        by simpa [estdDemoObj, hcEin.1, cVec] using hlt
      rw [(estdDemo_linear_eval y).2.2.2.1] at hk; linarith
    · have hk : dotProduct eVec y < 605 := by simpa [estdDemoObj, eVec, hcEin.2] using hlt
      linarith [hMinEin y hy]
  have hPmPar : (↑Pm : Set _) ⊆ Multiobjective.paretoSet estdDemoSpace estdDemoObj := by
    intro y hy; simp only [Pm, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl <;> assumption
  have hPmX : (↑Pm : Set _) ⊆ estdDemoSpace :=
    hPmPar.trans (Multiobjective.paretoSet_subset estdDemoSpace estdDemoObj)
  have hε : ∀ k, 0 ≤ ε k := fun k ↦ by fin_cases k <;> norm_num [ε]
  have hzCostApprox : zCost ∈ approxMultiEpsOptimalSpace estdDemoSpace estdDemoObj Pm ε :=
    coe_subset_approxMultiEpsOptimalSpace hfNonneg hε hPmX (by simp [Pm])
  have hzEinApprox : zEin ∈ approxMultiEpsOptimalSpace estdDemoSpace estdDemoObj Pm ε :=
    coe_subset_approxMultiEpsOptimalSpace hfNonneg hε hPmX (by simp [Pm])
  have hzCostMulti : zCost ∈ multiEpsOptimalSpace estdDemoSpace estdDemoObj ε :=
    approxMultiEpsOptimalSpace_subset_multiEpsOptimalSpace hPmPar hzCostApprox
  have hExoCost : dotProduct (estResourceGroupVec estdDemoThtd rExo) zCost = 195 := by
    change dotProduct (estResourceGroupVec estdDemoThtd ({1, 2, 3} : Finset (Fin 4))) zCost = 195
    rw [(estdDemo_linear_eval zCost).2.1]; norm_num [estdDemoFlow, zCost]
  have hExoMinM : IsMinOn (dotProduct (estResourceGroupVec estdDemoThtd rExo))
      (multiEpsOptimalSpace estdDemoSpace estdDemoObj ε) zCost := fun y hy ↦ by
    obtain ⟨_, hsum, hgen, hc0, hc1, _⟩ :=
      mem_estdDemoSpace_iff.mp (multiEpsOptimalSpace_subset _ _ _ hy)
    change dotProduct (estResourceGroupVec estdDemoThtd rExo) zCost ≤
      dotProduct (estResourceGroupVec estdDemoThtd ({1, 2, 3} : Finset (Fin 4))) y
    rw [hExoCost, (estdDemo_linear_eval y).2.1]; linarith
  have hExoMinA : IsMinOn (dotProduct (estResourceGroupVec estdDemoThtd rExo))
      (approxMultiEpsOptimalSpace estdDemoSpace estdDemoObj Pm ε) zCost :=
    fun y hy ↦ hExoMinM (approxMultiEpsOptimalSpace_subset_multiEpsOptimalSpace hPmPar hy)
  obtain ⟨hMultiExo, hUniqExo⟩ :=
    multiNonImpliedNecessaryConditions_linearSumCondSet_of_isMinOn hzCostMulti hExoMinM
  obtain ⟨hAlg2Exo, _⟩ := nonImpliedNecessaryConditionsOn_approxMultiEpsOptimalSpace_of_isMinOn
    hPm hfNonneg hε hPmX hzCostApprox hExoMinA
  rw [hExoCost] at hMultiExo hAlg2Exo; rw [hMultiExo] at hUniqExo
  have hZeroSingle : ∀ (i : Fin 4) (w : EstDecisionVar (Fin 2) (Fin 4) (Fin 1) (Fin 2) → ℝ),
      w ∈ approxMultiEpsOptimalSpace estdDemoSpace estdDemoObj Pm ε → estdDemoFlow w i = 0 →
      multiOptimalThreshold estdDemoSpace estdDemoObj ε
        (estResourceGroupVec estdDemoThtd ({i} : Finset (Fin 4))) = 0 ∧
      alg2Threshold estdDemoSpace estdDemoObj Pm hPm ε
        (estResourceGroupVec estdDemoThtd ({i} : Finset (Fin 4))) = 0 := by
    intro i w hw hwi
    have hwM := approxMultiEpsOptimalSpace_subset_multiEpsOptimalSpace hPmPar hw
    have hdotw : dotProduct (estResourceGroupVec estdDemoThtd ({i} : Finset (Fin 4))) w = 0 :=
      ((estdDemo_linear_eval w).1 i).trans hwi
    have hminM : IsMinOn (dotProduct (estResourceGroupVec estdDemoThtd ({i} : Finset (Fin 4))))
        (multiEpsOptimalSpace estdDemoSpace estdDemoObj ε) w := fun y hy ↦ by
      change dotProduct _ w ≤ dotProduct _ y
      rw [hdotw, (estdDemo_linear_eval y).1 i]
      exact hFlowNonneg y (multiEpsOptimalSpace_subset _ _ _ hy) i
    have hminA : IsMinOn (dotProduct (estResourceGroupVec estdDemoThtd ({i} : Finset (Fin 4))))
        (approxMultiEpsOptimalSpace estdDemoSpace estdDemoObj Pm ε) w :=
      fun y hy ↦ hminM (approxMultiEpsOptimalSpace_subset_multiEpsOptimalSpace hPmPar hy)
    exact ⟨(multiNonImpliedNecessaryConditions_linearSumCondSet_of_isMinOn hwM hminM).1.trans hdotw,
      (nonImpliedNecessaryConditionsOn_approxMultiEpsOptimalSpace_of_isMinOn
        hPm hfNonneg hε hPmX hw hminA).1.trans hdotw⟩
  let zAllExo : EstDecisionVar (Fin 2) (Fin 4) (Fin 1) (Fin 2) → ℝ :=
    Sum.elim 0 (fun (i, _, td) ↦
      if i = 2 then (if td = 0 then 100 else 40)
      else if i = 3 ∧ td = 1 then 40 else 0)
  have hzAllExoApprox : zAllExo ∈ approxMultiEpsOptimalSpace estdDemoSpace estdDemoObj Pm ε := by
    apply pointEpsOptimalSpace_subset_approxMultiEpsOptimalSpace (xHat := zCost) (by simp [Pm])
    rw [mem_pointEpsOptimalSpace_iff]
    refine ⟨mem_estdDemoSpace_iff.mpr
      ⟨fun v ↦ by
          rcases v with j | ⟨i, h, td⟩
          · fin_cases j <;> simp [zAllExo]
          · fin_cases i <;> fin_cases h <;> fin_cases td <;> norm_num [zAllExo],
       by norm_num [estdDemoFlow, zAllExo]⟩, fun k ↦ ?_⟩
    fin_cases k
    · change dotProduct (estCostVec _ _ _) zAllExo ≤ (1 + ε 0) * dotProduct cVec zCost
      rw [(estdDemo_linear_eval zAllExo).2.2.2.1, hcCost.1]; norm_num [estdDemoFlow, zAllExo, ε]
    · change dotProduct (estEnergyVec _ _ _) zAllExo ≤ (1 + ε 1) * dotProduct eVec zCost
      rw [(estdDemo_linear_eval zAllExo).2.2.2.2.1, hcCost.2]; norm_num [estdDemoFlow, zAllExo, ε]
  refine ⟨by decide, by decide, ?_, hfNonneg, ?_, ?_, ?_,
    pointEpsOptimalSpace_lpFeasibleSpace_eq _ _ _ _ _ _ _,
    hMultiExo, hAlg2Exo, hUniqExo, fun i ↦ ?_⟩
  · intro z hz
    rw [(estdDemo_linear_eval z).2.2.2.2.2, gwpBudgetBelgium2035_def]
    exact (mem_estdDemoSpace_iff.mp hz).2.2.2.2.2
  · rw [Optimization.mem_argminOn_iff]; refine ⟨hzCost, fun y hy ↦ ?_⟩
    rw [hcCost.1]; exact hMinCost y hy
  · rw [Optimization.mem_argminOn_iff]; refine ⟨hzEin, fun y hy ↦ ?_⟩
    rw [hcEin.2]; exact hMinEin y hy
  · rw [isApproxParetoFront_iff]; refine ⟨Finset.card_pair fun h ↦ ?_, hPmPar⟩
    have h2 := congr_fun h (.inr (2, 0, 0)); norm_num [zCost, zEin] at h2
  · fin_cases i
    · exact hZeroSingle 0 zAllExo hzAllExoApprox (by norm_num [estdDemoFlow, zAllExo])
    · exact hZeroSingle 1 zCost hzCostApprox (by norm_num [estdDemoFlow, zCost])
    · exact hZeroSingle 2 zEin hzEinApprox (by norm_num [estdDemoFlow, zEin])
    · exact hZeroSingle 3 zCost hzCostApprox (by norm_num [estdDemoFlow, zCost])

end SuperadditivityAndBenchmark

end Papers.arxiv_2302_12654
