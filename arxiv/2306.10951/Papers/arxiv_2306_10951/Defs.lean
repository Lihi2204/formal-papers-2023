module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrica Raheli, Yannick Werner, Jalal
   Kazempour, "A Conic Model for Electrolyzer Scheduling", arXiv:2306.10951,
   https://arxiv.org/abs/2306.10951. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Filter.Extr

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Electrolyzer Scheduling Models and Feasibility Definitions (`arXiv:2306.10951v2`)

Core optimization formulations for the day-ahead scheduling of a wind–electrolyzer hybrid power
plant from Enrica Raheli, Yannick Werner, and Jalal Kazempour, *A Conic Model for Electrolyzer
Scheduling* (`arXiv:2306.10951v2`).

## Main declarations

- **Problem structures**: `HybridPlant`, `QuadraticCurve`, `PiecewiseCurve`, `PlantDispatch`
  (with `AddCommGroup` and `Module ℝ` instances), `ElectrolyzerModes`, `PwlDispatch`.
- **Objective and feasibility**: `profit`, `IsPlantFeasible`, `IsModeFeasible`, `IsHypMilFeasible`,
  `IsHypLFeasible`, `IsHypSocFeasible`, `hypMilFeasibleSet`, `hypLFeasibleSet`,
  `hypLFixedModeFeasibleSet`, `hypSocFeasibleSet`, `hypSocFixedModeFeasibleSet`.
- **Optimality and relaxation exactness**: `IsHypMilOptimal`, `IsHypLOptimal`,
  `IsHypLOptimalFixedMode`, `IsHypSocOptimal`, `IsHypSocOptimalFixedMode`, `IsSocExactAt`,
  `IsSocExactOn`, `IsSocExact`, `IsLinearExactAt`, `IsLinearExactOn`, `IsLinearExact`.

## Source correspondence

Corresponds to `02_Preliminaries.tex`, `03_Model.tex`, `03A_Tightness.tex`, and
`Appendix_proofs.tex` (`arXiv:2306.10951v2`):
- Section 2 (`02_Preliminaries.tex`), objective and hybrid power plant constraints:
  `profit`, `IsPlantFeasible`.
- Section 2 (`02_Preliminaries.tex`), electrolyzer operational-state constraints:
  `IsModeFeasible`.
- Section 3.1 (`03_Model.tex`), Equations `(5a)–(5e)` (`HYP-MIL`):
  `PiecewiseCurve`, `PwlDispatch`, `IsHypMilFeasible`.
- Section 3.2 (`03_Model.tex`), Equations `(6a)–(6c)` (`HYP-L`):
  `IsHypLFeasible`.
- Section 3.3 (`03_Model.tex`), Equations `(7)` and `(8a)–(8c)` (`HYP-SOC`):
  `QuadraticCurve`, `IsHypSocFeasible`.
-/

public section

namespace Papers.arxiv_2306_10951

/-! ### Hybrid power plant and production curve structures -/

/-- Day-ahead scheduling parameters of a wind–electrolyzer hybrid power plant over horizon `T`
and sub-periods `N`. -/
@[ext]
structure HybridPlant (T : ℕ) (N : Type*) where
  /-- Partition subsets `\mathcal{H}_n \subseteq \mathcal{T}` of time steps. -/
  subperiod : N → Finset (Fin T)
  /-- Sub-periods are pairwise disjoint. -/
  subperiod_disjoint : ∀ ⦃n₁ n₂ : N⦄, n₁ ≠ n₂ → Disjoint (subperiod n₁) (subperiod n₂)
  /-- Sub-periods cover all time steps `Fin T`. -/
  subperiod_cover : ∀ t : Fin T, ∃ n : N, t ∈ subperiod n
  /-- Deterministic day-ahead wind power forecast `W_t`. -/
  wind : Fin T → ℝ
  /-- Day-ahead electricity price `\lambda_t`. -/
  powerPrice : Fin T → ℝ
  /-- Constant hydrogen selling price `\chi`. -/
  hydrogenPrice : ℝ
  /-- Standing assumption `\chi > 0`. -/
  hydrogenPrice_pos : 0 < hydrogenPrice
  /-- Cold-startup cost `K^{\mathrm{su}}`. -/
  startupCost : ℝ
  /-- Maximum hydrogen demand `D^{\mathrm{max}}_n` per sub-period. -/
  maxDemand : N → ℝ
  /-- Standby power consumption `P^{\mathrm{sb}}`. -/
  standbyPower : ℝ
  /-- Minimum on-state power consumption `P^{\mathrm{min}}`. -/
  minPower : ℝ
  /-- Maximum on-state power consumption `P^{\mathrm{max}}`. -/
  maxPower : ℝ

/-- Quadratic approximation `A p^2 + B p + C` of the hydrogen production curve with
`A < 0`, `B > 0`, and `C < 0`. -/
@[ext]
structure QuadraticCurve where
  /-- Quadratic coefficient `A`. -/
  quadCoeff : ℝ
  /-- Linear coefficient `B`. -/
  linCoeff : ℝ
  /-- Constant intercept `C`. -/
  constCoeff : ℝ
  /-- Concavity sign `A < 0`. -/
  quadCoeff_neg : quadCoeff < 0
  /-- Positive linear term `B > 0`. -/
  linCoeff_pos : 0 < linCoeff
  /-- Negative constant intercept `C < 0`. -/
  constCoeff_neg : constCoeff < 0

/-- Piecewise-linear approximation segments `s : S` with slopes `B_s`, intercepts `C_s`, and
segment bounds `[\underline{P}_s, \overline{P}_s]`. -/
@[ext]
structure PiecewiseCurve (S : Type*) where
  /-- Segment slope `B_s`. -/
  slope : S → ℝ
  /-- Segment intercept `C_s`. -/
  intercept : S → ℝ
  /-- Segment lower power bound `\underline{P}_s`. -/
  minLoad : S → ℝ
  /-- Segment upper power bound `\overline{P}_s`. -/
  maxLoad : S → ℝ

/-- Hybrid power plant dispatch variables `(f_t, p_t, h_t)` over `Fin T`. -/
@[ext]
structure PlantDispatch (T : ℕ) where
  /-- Power sold to the grid `f_t`. -/
  gridPower : Fin T → ℝ
  /-- Total electrolyzer power consumption `p_t`. -/
  elecPower : Fin T → ℝ
  /-- Hydrogen production `h_t`. -/
  hydrogen : Fin T → ℝ

/-- Zero dispatch profile `(0, 0, 0)`. -/
instance instZeroPlantDispatch (T : ℕ) : Zero (PlantDispatch T) where
  zero := ⟨0, 0, 0⟩

/-- Coordinatewise addition of dispatch profiles. -/
instance instAddPlantDispatch (T : ℕ) : Add (PlantDispatch T) where
  add x y := ⟨x.gridPower + y.gridPower, x.elecPower + y.elecPower, x.hydrogen + y.hydrogen⟩

/-- Coordinatewise negation of dispatch profiles. -/
instance instNegPlantDispatch (T : ℕ) : Neg (PlantDispatch T) where
  neg x := ⟨-x.gridPower, -x.elecPower, -x.hydrogen⟩

/-- Coordinatewise subtraction of dispatch profiles. -/
instance instSubPlantDispatch (T : ℕ) : Sub (PlantDispatch T) where
  sub x y := ⟨x.gridPower - y.gridPower, x.elecPower - y.elecPower, x.hydrogen - y.hydrogen⟩

/-- Coordinatewise real scalar multiplication of dispatch profiles. -/
instance instSMulRealPlantDispatch (T : ℕ) : SMul ℝ (PlantDispatch T) where
  smul c x := ⟨c • x.gridPower, c • x.elecPower, c • x.hydrogen⟩

/-- Coordinatewise `ℕ`-module scalar multiplication of dispatch profiles. -/
instance instSMulNatPlantDispatch (T : ℕ) : SMul ℕ (PlantDispatch T) where
  smul n x := ⟨n • x.gridPower, n • x.elecPower, n • x.hydrogen⟩

/-- Coordinatewise `ℤ`-module scalar multiplication of dispatch profiles. -/
instance instSMulIntPlantDispatch (T : ℕ) : SMul ℤ (PlantDispatch T) where
  smul z x := ⟨z • x.gridPower, z • x.elecPower, z • x.hydrogen⟩

@[simp, grind =] lemma PlantDispatch.zero_gridPower {T : ℕ} :
    (0 : PlantDispatch T).gridPower = 0 := by rfl
@[simp, grind =] lemma PlantDispatch.zero_elecPower {T : ℕ} :
    (0 : PlantDispatch T).elecPower = 0 := by rfl
@[simp, grind =] lemma PlantDispatch.zero_hydrogen {T : ℕ} :
    (0 : PlantDispatch T).hydrogen = 0 := by rfl
@[simp, grind =] lemma PlantDispatch.add_gridPower {T : ℕ} (x y : PlantDispatch T) :
    (x + y).gridPower = x.gridPower + y.gridPower := by rfl
@[simp, grind =] lemma PlantDispatch.add_elecPower {T : ℕ} (x y : PlantDispatch T) :
    (x + y).elecPower = x.elecPower + y.elecPower := by rfl
@[simp, grind =] lemma PlantDispatch.add_hydrogen {T : ℕ} (x y : PlantDispatch T) :
    (x + y).hydrogen = x.hydrogen + y.hydrogen := by rfl
@[simp, grind =] lemma PlantDispatch.neg_gridPower {T : ℕ} (x : PlantDispatch T) :
    (-x).gridPower = -x.gridPower := by rfl
@[simp, grind =] lemma PlantDispatch.neg_elecPower {T : ℕ} (x : PlantDispatch T) :
    (-x).elecPower = -x.elecPower := by rfl
@[simp, grind =] lemma PlantDispatch.neg_hydrogen {T : ℕ} (x : PlantDispatch T) :
    (-x).hydrogen = -x.hydrogen := by rfl
@[simp, grind =] lemma PlantDispatch.sub_gridPower {T : ℕ} (x y : PlantDispatch T) :
    (x - y).gridPower = x.gridPower - y.gridPower := by rfl
@[simp, grind =] lemma PlantDispatch.sub_elecPower {T : ℕ} (x y : PlantDispatch T) :
    (x - y).elecPower = x.elecPower - y.elecPower := by rfl
@[simp, grind =] lemma PlantDispatch.sub_hydrogen {T : ℕ} (x y : PlantDispatch T) :
    (x - y).hydrogen = x.hydrogen - y.hydrogen := by rfl
@[simp, grind =] lemma PlantDispatch.smul_gridPower {T : ℕ} (c : ℝ) (x : PlantDispatch T) :
    (c • x).gridPower = c • x.gridPower := by rfl
@[simp, grind =] lemma PlantDispatch.smul_elecPower {T : ℕ} (c : ℝ) (x : PlantDispatch T) :
    (c • x).elecPower = c • x.elecPower := by rfl
@[simp, grind =] lemma PlantDispatch.smul_hydrogen {T : ℕ} (c : ℝ) (x : PlantDispatch T) :
    (c • x).hydrogen = c • x.hydrogen := by rfl

/-- Coordinatewise additive commutative group structure on `PlantDispatch T`. -/
instance instAddCommGroupPlantDispatch (T : ℕ) : AddCommGroup (PlantDispatch T) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul n x := n • x
  nsmul_zero _ := by ext <;> exact zero_smul ℕ _
  nsmul_succ n _ := by ext <;> exact succ_nsmul _ n
  zsmul z x := z • x
  zsmul_zero' _ := by ext <;> exact zero_zsmul _
  zsmul_succ' n _ := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _

/-- Coordinatewise real vector-space structure on `PlantDispatch T`. -/
instance instModuleRealPlantDispatch (T : ℕ) : Module ℝ (PlantDispatch T) where
  one_smul _ := by ext t <;> simp
  mul_smul _ _ _ := by ext t <;> simp [mul_assoc]
  smul_zero _ := by ext t <;> simp
  smul_add _ _ _ := by ext t <;> simp [mul_add]
  add_smul _ _ _ := by ext t <;> simp [add_mul]
  zero_smul _ := by ext t <;> simp

/-- Electrolyzer binary operational mode indicators `(z^{\mathrm{on}}, z^{\mathrm{off}},
z^{\mathrm{sb}}, z^{\mathrm{su}})` over `Fin T`. -/
@[ext]
structure ElectrolyzerModes (T : ℕ) where
  /-- On-state indicator `z^{\mathrm{on}}_t`. -/
  on : Fin T → ℝ
  /-- Off-state indicator `z^{\mathrm{off}}_t`. -/
  off : Fin T → ℝ
  /-- Standby-state indicator `z^{\mathrm{sb}}_t`. -/
  sb : Fin T → ℝ
  /-- Cold-startup indicator `z^{\mathrm{su}}_t`. -/
  su : Fin T → ℝ

/-- Piecewise-linear segment variables `(\widehat{p}_{s,t}, \widehat{z}_{s,t})` for `HYP-MIL`. -/
@[ext]
structure PwlDispatch (S : Type*) (T : ℕ) where
  /-- Power consumption `\widehat{p}_{s,t}` on segment `s` at time `t`. -/
  segPower : S → Fin T → ℝ
  /-- Active-segment binary indicator `\widehat{z}_{s,t}`. -/
  segActive : S → Fin T → ℝ

/-! ### Curve evaluation and plant sub-period helpers -/

section CurveEval

/-- Evaluate the quadratic hydrogen production curve `A p^2 + B p + C` at power `p`. -/
def QuadraticCurve.eval (curve : QuadraticCurve) (p : ℝ) : ℝ :=
  curve.quadCoeff * p ^ 2 + curve.linCoeff * p + curve.constCoeff

lemma QuadraticCurve.eval_def (curve : QuadraticCurve) :
    curve.eval = fun p ↦ curve.quadCoeff * p ^ 2 + curve.linCoeff * p + curve.constCoeff := by rfl

@[simp, grind =] lemma QuadraticCurve.eval_apply (curve : QuadraticCurve) (p : ℝ) :
    curve.eval p = curve.quadCoeff * p ^ 2 + curve.linCoeff * p + curve.constCoeff := by rfl

/-- Evaluate segment `s` of a piecewise-linear curve at power `p`: `B_s p + C_s`. -/
def PiecewiseCurve.evalAt {S : Type*} (curve : PiecewiseCurve S) (s : S) (p : ℝ) : ℝ :=
  curve.slope s * p + curve.intercept s

lemma PiecewiseCurve.evalAt_def {S : Type*} (curve : PiecewiseCurve S) (s : S) :
    curve.evalAt s = fun p ↦ curve.slope s * p + curve.intercept s := by rfl

@[simp, grind =]
lemma PiecewiseCurve.evalAt_apply {S : Type*} (curve : PiecewiseCurve S) (s : S) (p : ℝ) :
    curve.evalAt s p = curve.slope s * p + curve.intercept s := by rfl

/-- Upper bound `\overline{P}_t = \min(W_t, P^{\mathrm{max}})` on feasible electrolyzer power. -/
def HybridPlant.powerCap {T : ℕ} {N : Type*} (plant : HybridPlant T N) (t : Fin T) : ℝ :=
  min (plant.wind t) plant.maxPower

lemma HybridPlant.powerCap_def {T : ℕ} {N : Type*} (plant : HybridPlant T N) :
    plant.powerCap = fun t ↦ min (plant.wind t) plant.maxPower := by rfl

@[simp, grind =]
lemma HybridPlant.powerCap_apply {T : ℕ} {N : Type*} (plant : HybridPlant T N) (t : Fin T) :
    plant.powerCap t = min (plant.wind t) plant.maxPower := by rfl

/-- Subset `\mathcal{T}_n^- = \{t \in \mathcal{H}_n \mid \lambda_t \le 0\}` of non-positive
electricity price steps in sub-period `n`. -/
noncomputable def HybridPlant.nonposPriceSteps {T : ℕ} {N : Type*}
    (plant : HybridPlant T N) (n : N) : Finset (Fin T) :=
  (plant.subperiod n).filter fun t ↦ plant.powerPrice t ≤ 0

lemma HybridPlant.nonposPriceSteps_def {T : ℕ} {N : Type*} (plant : HybridPlant T N) (n : N) :
    plant.nonposPriceSteps n =
      (plant.subperiod n).filter fun t ↦ plant.powerPrice t ≤ 0 := by rfl

@[simp, grind =]
lemma HybridPlant.mem_nonposPriceSteps {T : ℕ} {N : Type*} {plant : HybridPlant T N}
    {n : N} {t : Fin T} :
    t ∈ plant.nonposPriceSteps n ↔ t ∈ plant.subperiod n ∧ plant.powerPrice t ≤ 0 := by
  simp [HybridPlant.nonposPriceSteps]

/-- Subset `\{t \in \mathcal{H}_n \mid \lambda_t < 0\}` of strictly negative electricity price
steps in sub-period `n`. -/
noncomputable def HybridPlant.negPriceSteps {T : ℕ} {N : Type*}
    (plant : HybridPlant T N) (n : N) : Finset (Fin T) :=
  (plant.subperiod n).filter fun t ↦ plant.powerPrice t < 0

lemma HybridPlant.negPriceSteps_def {T : ℕ} {N : Type*} (plant : HybridPlant T N) (n : N) :
    plant.negPriceSteps n =
      (plant.subperiod n).filter fun t ↦ plant.powerPrice t < 0 := by rfl

@[simp, grind =] lemma HybridPlant.mem_negPriceSteps {T : ℕ} {N : Type*} {plant : HybridPlant T N}
    {n : N} {t : Fin T} :
    t ∈ plant.negPriceSteps n ↔ t ∈ plant.subperiod n ∧ plant.powerPrice t < 0 := by
  simp [HybridPlant.negPriceSteps]

/-- Strictly negative price steps form a subset of non-positive price steps. -/
theorem HybridPlant.negPriceSteps_subset_nonposPriceSteps {T : ℕ} {N : Type*}
    (plant : HybridPlant T N) (n : N) :
    plant.negPriceSteps n ⊆ plant.nonposPriceSteps n := by
  intro t ht
  rw [HybridPlant.mem_negPriceSteps] at ht
  exact HybridPlant.mem_nonposPriceSteps.mpr ⟨ht.1, ht.2.le⟩

/-- Non-positive price steps lie inside the sub-period `subperiod n`. -/
theorem HybridPlant.nonposPriceSteps_subset_subperiod {T : ℕ} {N : Type*}
    (plant : HybridPlant T N) (n : N) :
    plant.nonposPriceSteps n ⊆ plant.subperiod n :=
  Finset.filter_subset _ _

/-- Strictly negative price steps lie inside the sub-period `subperiod n`. -/
theorem HybridPlant.negPriceSteps_subset_subperiod {T : ℕ} {N : Type*}
    (plant : HybridPlant T N) (n : N) :
    plant.negPriceSteps n ⊆ plant.subperiod n :=
  Finset.filter_subset _ _

end CurveEval

/-! ### Objective function and constraints -/

section Constraints

variable {T : ℕ} {N S : Type*}

/-- Total scheduling profit objective
`\sum_{t \in \mathcal{T}} (f_t \lambda_t + h_t \chi - z^{\mathrm{su}}_t K^{\mathrm{su}})`. -/
def profit (plant : HybridPlant T N) (x : PlantDispatch T) (z : ElectrolyzerModes T) : ℝ :=
  ∑ t : Fin T, (x.gridPower t * plant.powerPrice t + x.hydrogen t * plant.hydrogenPrice -
    z.su t * plant.startupCost)

lemma profit_def (plant : HybridPlant T N) (x : PlantDispatch T) (z : ElectrolyzerModes T) :
    profit plant x z =
      ∑ t : Fin T, (x.gridPower t * plant.powerPrice t + x.hydrogen t * plant.hydrogenPrice -
        z.su t * plant.startupCost) := by rfl

@[simp, grind =]
lemma profit_apply (plant : HybridPlant T N) (x : PlantDispatch T) (z : ElectrolyzerModes T) :
    profit plant x z =
      ∑ t : Fin T, (x.gridPower t * plant.powerPrice t + x.hydrogen t * plant.hydrogenPrice -
        z.su t * plant.startupCost) := by rfl

/-- Hybrid power plant balance, grid export nonnegativity, sub-period demand limit, and
hydrogen nonnegativity. -/
def IsPlantFeasible (plant : HybridPlant T N) (x : PlantDispatch T) : Prop :=
  (∀ t : Fin T, plant.wind t - x.gridPower t - x.elecPower t = 0) ∧
  (∀ t : Fin T, 0 ≤ x.gridPower t) ∧
  (∀ n : N, ∑ t ∈ plant.subperiod n, x.hydrogen t ≤ plant.maxDemand n) ∧
  (∀ t : Fin T, 0 ≤ x.hydrogen t)

lemma isPlantFeasible_def (plant : HybridPlant T N) (x : PlantDispatch T) :
    IsPlantFeasible plant x =
      ((∀ t : Fin T, plant.wind t - x.gridPower t - x.elecPower t = 0) ∧
      (∀ t : Fin T, 0 ≤ x.gridPower t) ∧
      (∀ n : N, ∑ t ∈ plant.subperiod n, x.hydrogen t ≤ plant.maxDemand n) ∧
      (∀ t : Fin T, 0 ≤ x.hydrogen t)) := by rfl

@[simp, grind =] lemma isPlantFeasible_iff {plant : HybridPlant T N} {x : PlantDispatch T} :
    IsPlantFeasible plant x ↔
      (∀ t : Fin T, plant.wind t - x.gridPower t - x.elecPower t = 0) ∧
      (∀ t : Fin T, 0 ≤ x.gridPower t) ∧
      (∀ n : N, ∑ t ∈ plant.subperiod n, x.hydrogen t ≤ plant.maxDemand n) ∧
      (∀ t : Fin T, 0 ≤ x.hydrogen t) := by rfl

/-- Power balance `f_t = W_t - p_t` for a feasible plant dispatch. -/
theorem IsPlantFeasible.gridPower_eq {plant : HybridPlant T N} {x : PlantDispatch T}
    (hx : IsPlantFeasible plant x) (t : Fin T) :
    x.gridPower t = plant.wind t - x.elecPower t := by
  linarith [hx.1 t]

/-- Wind upper bound `p_t ≤ W_t` for a feasible plant dispatch. -/
theorem IsPlantFeasible.elecPower_le_wind {plant : HybridPlant T N} {x : PlantDispatch T}
    (hx : IsPlantFeasible plant x) (t : Fin T) :
    x.elecPower t ≤ plant.wind t := by
  linarith [hx.1 t, hx.2.1 t]

/-- Electrolyzer operational-state mutual exclusiveness, power bounds, cold-startup dynamics,
and binary integrality. -/
def IsModeFeasible (plant : HybridPlant T N) (x : PlantDispatch T)
    (z : ElectrolyzerModes T) : Prop :=
  (∀ t : Fin T, z.on t + z.off t + z.sb t = 1) ∧
  (∀ t : Fin T, x.elecPower t ≤ plant.maxPower * z.on t + plant.standbyPower * z.sb t) ∧
  (∀ t : Fin T, plant.minPower * z.on t + plant.standbyPower * z.sb t ≤ x.elecPower t) ∧
  (∀ (t : Fin T) (ht : 0 < t.val),
    z.off ⟨t.val - 1, by omega⟩ + z.on t + z.sb t - 1 ≤ z.su t) ∧
  (∀ h0 : 0 < T, z.su ⟨0, h0⟩ = 0) ∧
  (∀ t : Fin T, Optimization.IsBinary (z.on t) ∧ Optimization.IsBinary (z.off t) ∧
    Optimization.IsBinary (z.sb t) ∧ Optimization.IsBinary (z.su t))

lemma isModeFeasible_def (plant : HybridPlant T N) (x : PlantDispatch T)
    (z : ElectrolyzerModes T) :
    IsModeFeasible plant x z =
      ((∀ t : Fin T, z.on t + z.off t + z.sb t = 1) ∧
      (∀ t : Fin T, x.elecPower t ≤ plant.maxPower * z.on t + plant.standbyPower * z.sb t) ∧
      (∀ t : Fin T, plant.minPower * z.on t + plant.standbyPower * z.sb t ≤ x.elecPower t) ∧
      (∀ (t : Fin T) (ht : 0 < t.val),
        z.off ⟨t.val - 1, by omega⟩ + z.on t + z.sb t - 1 ≤ z.su t) ∧
      (∀ h0 : 0 < T, z.su ⟨0, h0⟩ = 0) ∧
      (∀ t : Fin T, Optimization.IsBinary (z.on t) ∧ Optimization.IsBinary (z.off t) ∧
        Optimization.IsBinary (z.sb t) ∧ Optimization.IsBinary (z.su t))) := by rfl

@[simp, grind =] lemma isModeFeasible_iff {plant : HybridPlant T N} {x : PlantDispatch T}
    {z : ElectrolyzerModes T} :
    IsModeFeasible plant x z ↔
      (∀ t : Fin T, z.on t + z.off t + z.sb t = 1) ∧
      (∀ t : Fin T, x.elecPower t ≤ plant.maxPower * z.on t + plant.standbyPower * z.sb t) ∧
      (∀ t : Fin T, plant.minPower * z.on t + plant.standbyPower * z.sb t ≤ x.elecPower t) ∧
      (∀ (t : Fin T) (ht : 0 < t.val),
        z.off ⟨t.val - 1, by omega⟩ + z.on t + z.sb t - 1 ≤ z.su t) ∧
      (∀ h0 : 0 < T, z.su ⟨0, h0⟩ = 0) ∧
      (∀ t : Fin T, Optimization.IsBinary (z.on t) ∧ Optimization.IsBinary (z.off t) ∧
        Optimization.IsBinary (z.sb t) ∧ Optimization.IsBinary (z.su t)) := by rfl

/-- Mutual exclusiveness: if `z^{\mathrm{sb}}_t + z^{\mathrm{off}}_t = 1`, then
`z^{\mathrm{on}}_t = 0`. -/
theorem IsModeFeasible.on_eq_zero_of_sb_add_off {plant : HybridPlant T N} {x : PlantDispatch T}
    {z : ElectrolyzerModes T} (hz : IsModeFeasible plant x z) {t : Fin T}
    (h : z.sb t + z.off t = 1) : z.on t = 0 := by
  linarith [hz.1 t]

/-- Mutual exclusiveness: if `z^{\mathrm{on}}_t = 1`, then `z^{\mathrm{off}}_t = 0` and
`z^{\mathrm{sb}}_t = 0`. -/
theorem IsModeFeasible.off_and_sb_eq_zero_of_on {plant : HybridPlant T N} {x : PlantDispatch T}
    {z : ElectrolyzerModes T} (hz : IsModeFeasible plant x z) {t : Fin T}
    (hon : z.on t = 1) : z.off t = 0 ∧ z.sb t = 0 := by
  have hsum := hz.1 t
  have hbin := hz.2.2.2.2.2 t
  have hoff_nn : 0 ≤ z.off t := hbin.2.1.nonneg
  have hsb_nn : 0 ≤ z.sb t := hbin.2.2.1.nonneg
  exact ⟨by linarith, by linarith⟩

/-- Piecewise-linear mixed-integer linear constraints for `HYP-MIL`. -/
def IsHypMilFeasible [Fintype S] (plant : HybridPlant T N) (curve : PiecewiseCurve S)
    (x : PlantDispatch T) (z : ElectrolyzerModes T) (w : PwlDispatch S T) : Prop :=
  (∀ t : Fin T, x.hydrogen t =
    ∑ s : S, (curve.slope s * w.segPower s t + curve.intercept s * w.segActive s t)) ∧
  (∀ (t : Fin T) (s : S),
    curve.minLoad s * w.segActive s t ≤ w.segPower s t ∧
      w.segPower s t ≤ curve.maxLoad s * w.segActive s t) ∧
  (∀ t : Fin T, z.on t = ∑ s : S, w.segActive s t) ∧
  (∀ t : Fin T, x.elecPower t = plant.standbyPower * z.sb t + ∑ s : S, w.segPower s t) ∧
  (∀ (t : Fin T) (s : S), Optimization.IsBinary (w.segActive s t))

lemma isHypMilFeasible_def [Fintype S] (plant : HybridPlant T N) (curve : PiecewiseCurve S)
    (x : PlantDispatch T) (z : ElectrolyzerModes T) (w : PwlDispatch S T) :
    IsHypMilFeasible plant curve x z w =
      ((∀ t : Fin T, x.hydrogen t =
        ∑ s : S, (curve.slope s * w.segPower s t + curve.intercept s * w.segActive s t)) ∧
      (∀ (t : Fin T) (s : S),
        curve.minLoad s * w.segActive s t ≤ w.segPower s t ∧
          w.segPower s t ≤ curve.maxLoad s * w.segActive s t) ∧
      (∀ t : Fin T, z.on t = ∑ s : S, w.segActive s t) ∧
      (∀ t : Fin T, x.elecPower t = plant.standbyPower * z.sb t + ∑ s : S, w.segPower s t) ∧
      (∀ (t : Fin T) (s : S), Optimization.IsBinary (w.segActive s t))) := by rfl

@[simp, grind =]
lemma isHypMilFeasible_iff [Fintype S] {plant : HybridPlant T N} {curve : PiecewiseCurve S}
    {x : PlantDispatch T} {z : ElectrolyzerModes T} {w : PwlDispatch S T} :
    IsHypMilFeasible plant curve x z w ↔
      (∀ t : Fin T, x.hydrogen t =
        ∑ s : S, (curve.slope s * w.segPower s t + curve.intercept s * w.segActive s t)) ∧
      (∀ (t : Fin T) (s : S),
        curve.minLoad s * w.segActive s t ≤ w.segPower s t ∧
          w.segPower s t ≤ curve.maxLoad s * w.segActive s t) ∧
      (∀ t : Fin T, z.on t = ∑ s : S, w.segActive s t) ∧
      (∀ t : Fin T, x.elecPower t = plant.standbyPower * z.sb t + ∑ s : S, w.segPower s t) ∧
      (∀ (t : Fin T) (s : S), Optimization.IsBinary (w.segActive s t)) := by rfl

/-- Linear relaxation constraints for `HYP-L`. -/
def IsHypLFeasible (plant : HybridPlant T N) (curve : PiecewiseCurve S)
    (x : PlantDispatch T) (z : ElectrolyzerModes T) (onPower : Fin T → ℝ) : Prop :=
  (∀ (t : Fin T) (s : S), x.hydrogen t ≤ curve.slope s * onPower t + curve.intercept s * z.on t) ∧
  (∀ t : Fin T, plant.minPower * z.on t ≤ onPower t ∧ onPower t ≤ plant.maxPower * z.on t) ∧
  (∀ t : Fin T, x.elecPower t = onPower t + plant.standbyPower * z.sb t)

lemma isHypLFeasible_def (plant : HybridPlant T N) (curve : PiecewiseCurve S)
    (x : PlantDispatch T) (z : ElectrolyzerModes T) (onPower : Fin T → ℝ) :
    IsHypLFeasible plant curve x z onPower =
      ((∀ (t : Fin T) (s : S),
        x.hydrogen t ≤ curve.slope s * onPower t + curve.intercept s * z.on t) ∧
      (∀ t : Fin T, plant.minPower * z.on t ≤ onPower t ∧ onPower t ≤ plant.maxPower * z.on t) ∧
      (∀ t : Fin T, x.elecPower t = onPower t + plant.standbyPower * z.sb t)) := by rfl

@[simp, grind =] lemma isHypLFeasible_iff {plant : HybridPlant T N} {curve : PiecewiseCurve S}
    {x : PlantDispatch T} {z : ElectrolyzerModes T} {onPower : Fin T → ℝ} :
    IsHypLFeasible plant curve x z onPower ↔
      (∀ (t : Fin T) (s : S),
        x.hydrogen t ≤ curve.slope s * onPower t + curve.intercept s * z.on t) ∧
      (∀ t : Fin T, plant.minPower * z.on t ≤ onPower t ∧ onPower t ≤ plant.maxPower * z.on t) ∧
      (∀ t : Fin T, x.elecPower t = onPower t + plant.standbyPower * z.sb t) := by rfl

/-- Conic quadratic relaxation constraints for `HYP-SOC`. -/
def IsHypSocFeasible (plant : HybridPlant T N) (curve : QuadraticCurve)
    (x : PlantDispatch T) (z : ElectrolyzerModes T) (onPower : Fin T → ℝ) : Prop :=
  (∀ t : Fin T,
    x.hydrogen t ≤
      curve.quadCoeff * (onPower t) ^ 2 + curve.linCoeff * onPower t + curve.constCoeff * z.on t) ∧
  (∀ t : Fin T, plant.minPower * z.on t ≤ onPower t ∧ onPower t ≤ plant.maxPower * z.on t) ∧
  (∀ t : Fin T, x.elecPower t = onPower t + plant.standbyPower * z.sb t)

lemma isHypSocFeasible_def (plant : HybridPlant T N) (curve : QuadraticCurve)
    (x : PlantDispatch T) (z : ElectrolyzerModes T) (onPower : Fin T → ℝ) :
    IsHypSocFeasible plant curve x z onPower =
      ((∀ t : Fin T,
        x.hydrogen t ≤ curve.quadCoeff * (onPower t) ^ 2 + curve.linCoeff * onPower t +
          curve.constCoeff * z.on t) ∧
      (∀ t : Fin T, plant.minPower * z.on t ≤ onPower t ∧ onPower t ≤ plant.maxPower * z.on t) ∧
      (∀ t : Fin T, x.elecPower t = onPower t + plant.standbyPower * z.sb t)) := by rfl

@[simp, grind =] lemma isHypSocFeasible_iff {plant : HybridPlant T N} {curve : QuadraticCurve}
    {x : PlantDispatch T} {z : ElectrolyzerModes T} {onPower : Fin T → ℝ} :
    IsHypSocFeasible plant curve x z onPower ↔
      (∀ t : Fin T,
        x.hydrogen t ≤ curve.quadCoeff * (onPower t) ^ 2 + curve.linCoeff * onPower t +
          curve.constCoeff * z.on t) ∧
      (∀ t : Fin T, plant.minPower * z.on t ≤ onPower t ∧ onPower t ≤ plant.maxPower * z.on t) ∧
      (∀ t : Fin T, x.elecPower t = onPower t + plant.standbyPower * z.sb t) := by rfl

end Constraints

/-! ### Feasible sets, optimality predicates, and relaxation exactness -/

section OptimalityAndExactness

variable {T : ℕ} {N S : Type*}

/-- Full feasible set of `HYP-MIL`. -/
def hypMilFeasibleSet [Fintype S] (plant : HybridPlant T N) (curve : PiecewiseCurve S) :
    Set (PlantDispatch T × PwlDispatch S T × ElectrolyzerModes T) :=
  {u | IsPlantFeasible plant u.1 ∧ IsModeFeasible plant u.1 u.2.2 ∧
    IsHypMilFeasible plant curve u.1 u.2.2 u.2.1}

@[simp, grind =] lemma mem_hypMilFeasibleSet_iff [Fintype S] {plant : HybridPlant T N}
    {curve : PiecewiseCurve S} {u : PlantDispatch T × PwlDispatch S T × ElectrolyzerModes T} :
    u ∈ hypMilFeasibleSet plant curve ↔
      IsPlantFeasible plant u.1 ∧ IsModeFeasible plant u.1 u.2.2 ∧
        IsHypMilFeasible plant curve u.1 u.2.2 u.2.1 := by rfl

/-- Full feasible set of `HYP-L`. -/
def hypLFeasibleSet (plant : HybridPlant T N) (curve : PiecewiseCurve S) :
    Set (PlantDispatch T × (Fin T → ℝ) × ElectrolyzerModes T) :=
  {u | IsPlantFeasible plant u.1 ∧ IsModeFeasible plant u.1 u.2.2 ∧
    IsHypLFeasible plant curve u.1 u.2.2 u.2.1}

@[simp, grind =] lemma mem_hypLFeasibleSet_iff {plant : HybridPlant T N} {curve : PiecewiseCurve S}
    {u : PlantDispatch T × (Fin T → ℝ) × ElectrolyzerModes T} :
    u ∈ hypLFeasibleSet plant curve ↔
      IsPlantFeasible plant u.1 ∧ IsModeFeasible plant u.1 u.2.2 ∧
        IsHypLFeasible plant curve u.1 u.2.2 u.2.1 := by rfl

/-- Continuous feasible set of `HYP-L` for fixed operational modes `z`. -/
def hypLFixedModeFeasibleSet (plant : HybridPlant T N) (curve : PiecewiseCurve S)
    (z : ElectrolyzerModes T) : Set (PlantDispatch T × (Fin T → ℝ)) :=
  {u | IsPlantFeasible plant u.1 ∧ IsModeFeasible plant u.1 z ∧
    IsHypLFeasible plant curve u.1 z u.2}

@[simp, grind =]
lemma mem_hypLFixedModeFeasibleSet_iff {plant : HybridPlant T N} {curve : PiecewiseCurve S}
    {z : ElectrolyzerModes T} {u : PlantDispatch T × (Fin T → ℝ)} :
    u ∈ hypLFixedModeFeasibleSet plant curve z ↔
      IsPlantFeasible plant u.1 ∧ IsModeFeasible plant u.1 z ∧
        IsHypLFeasible plant curve u.1 z u.2 := by rfl

/-- Full feasible set of `HYP-SOC`. -/
def hypSocFeasibleSet (plant : HybridPlant T N) (curve : QuadraticCurve) :
    Set (PlantDispatch T × (Fin T → ℝ) × ElectrolyzerModes T) :=
  {u | IsPlantFeasible plant u.1 ∧ IsModeFeasible plant u.1 u.2.2 ∧
    IsHypSocFeasible plant curve u.1 u.2.2 u.2.1}

@[simp, grind =] lemma mem_hypSocFeasibleSet_iff {plant : HybridPlant T N} {curve : QuadraticCurve}
    {u : PlantDispatch T × (Fin T → ℝ) × ElectrolyzerModes T} :
    u ∈ hypSocFeasibleSet plant curve ↔
      IsPlantFeasible plant u.1 ∧ IsModeFeasible plant u.1 u.2.2 ∧
        IsHypSocFeasible plant curve u.1 u.2.2 u.2.1 := by rfl

/-- Continuous feasible set of `HYP-SOC` for fixed operational modes `z`. -/
def hypSocFixedModeFeasibleSet (plant : HybridPlant T N) (curve : QuadraticCurve)
    (z : ElectrolyzerModes T) : Set (PlantDispatch T × (Fin T → ℝ)) :=
  {u | IsPlantFeasible plant u.1 ∧ IsModeFeasible plant u.1 z ∧
    IsHypSocFeasible plant curve u.1 z u.2}

@[simp, grind =]
lemma mem_hypSocFixedModeFeasibleSet_iff {plant : HybridPlant T N} {curve : QuadraticCurve}
    {z : ElectrolyzerModes T} {u : PlantDispatch T × (Fin T → ℝ)} :
    u ∈ hypSocFixedModeFeasibleSet plant curve z ↔
      IsPlantFeasible plant u.1 ∧ IsModeFeasible plant u.1 z ∧
        IsHypSocFeasible plant curve u.1 z u.2 := by rfl

/-- Global optimality for `HYP-MIL` via `IsMaxOn`. -/
def IsHypMilOptimal [Fintype S] (plant : HybridPlant T N) (curve : PiecewiseCurve S)
    (x : PlantDispatch T) (w : PwlDispatch S T) (z : ElectrolyzerModes T) : Prop :=
  (x, w, z) ∈ hypMilFeasibleSet plant curve ∧
    IsMaxOn (fun u ↦ profit plant u.1 u.2.2) (hypMilFeasibleSet plant curve) (x, w, z)

lemma isHypMilOptimal_def [Fintype S] (plant : HybridPlant T N) (curve : PiecewiseCurve S)
    (x : PlantDispatch T) (w : PwlDispatch S T) (z : ElectrolyzerModes T) :
    IsHypMilOptimal plant curve x w z =
      ((x, w, z) ∈ hypMilFeasibleSet plant curve ∧
        IsMaxOn (fun u ↦ profit plant u.1 u.2.2) (hypMilFeasibleSet plant curve) (x, w, z)) :=
  by rfl

@[simp, grind =]
lemma isHypMilOptimal_iff [Fintype S] {plant : HybridPlant T N} {curve : PiecewiseCurve S}
    {x : PlantDispatch T} {w : PwlDispatch S T} {z : ElectrolyzerModes T} :
    IsHypMilOptimal plant curve x w z ↔
      (x, w, z) ∈ hypMilFeasibleSet plant curve ∧
        IsMaxOn (fun u ↦ profit plant u.1 u.2.2) (hypMilFeasibleSet plant curve) (x, w, z) :=
  by rfl

/-- Global optimality for `HYP-L` via `IsMaxOn`. -/
def IsHypLOptimal (plant : HybridPlant T N) (curve : PiecewiseCurve S)
    (x : PlantDispatch T) (onPower : Fin T → ℝ) (z : ElectrolyzerModes T) : Prop :=
  (x, onPower, z) ∈ hypLFeasibleSet plant curve ∧
    IsMaxOn (fun u ↦ profit plant u.1 u.2.2) (hypLFeasibleSet plant curve) (x, onPower, z)

lemma isHypLOptimal_def (plant : HybridPlant T N) (curve : PiecewiseCurve S)
    (x : PlantDispatch T) (onPower : Fin T → ℝ) (z : ElectrolyzerModes T) :
    IsHypLOptimal plant curve x onPower z =
      ((x, onPower, z) ∈ hypLFeasibleSet plant curve ∧
        IsMaxOn (fun u ↦ profit plant u.1 u.2.2) (hypLFeasibleSet plant curve) (x, onPower, z)) :=
  by rfl

@[simp, grind =] lemma isHypLOptimal_iff {plant : HybridPlant T N} {curve : PiecewiseCurve S}
    {x : PlantDispatch T} {onPower : Fin T → ℝ} {z : ElectrolyzerModes T} :
    IsHypLOptimal plant curve x onPower z ↔
      (x, onPower, z) ∈ hypLFeasibleSet plant curve ∧
        IsMaxOn (fun u ↦ profit plant u.1 u.2.2) (hypLFeasibleSet plant curve) (x, onPower, z) :=
  by rfl

/-- Optimality for `HYP-L` with fixed operational modes `z`. -/
def IsHypLOptimalFixedMode (plant : HybridPlant T N) (curve : PiecewiseCurve S)
    (z : ElectrolyzerModes T) (x : PlantDispatch T) (onPower : Fin T → ℝ) : Prop :=
  (x, onPower) ∈ hypLFixedModeFeasibleSet plant curve z ∧
    IsMaxOn (fun u ↦ profit plant u.1 z) (hypLFixedModeFeasibleSet plant curve z) (x, onPower)

lemma isHypLOptimalFixedMode_def (plant : HybridPlant T N) (curve : PiecewiseCurve S)
    (z : ElectrolyzerModes T) (x : PlantDispatch T) (onPower : Fin T → ℝ) :
    IsHypLOptimalFixedMode plant curve z x onPower =
      ((x, onPower) ∈ hypLFixedModeFeasibleSet plant curve z ∧
        IsMaxOn (fun u ↦ profit plant u.1 z)
          (hypLFixedModeFeasibleSet plant curve z) (x, onPower)) := by rfl

@[simp, grind =]
lemma isHypLOptimalFixedMode_iff {plant : HybridPlant T N} {curve : PiecewiseCurve S}
    {z : ElectrolyzerModes T} {x : PlantDispatch T} {onPower : Fin T → ℝ} :
    IsHypLOptimalFixedMode plant curve z x onPower ↔
      (x, onPower) ∈ hypLFixedModeFeasibleSet plant curve z ∧
        IsMaxOn (fun u ↦ profit plant u.1 z)
          (hypLFixedModeFeasibleSet plant curve z) (x, onPower) := by rfl

/-- Global optimality for `HYP-SOC` via `IsMaxOn`. -/
def IsHypSocOptimal (plant : HybridPlant T N) (curve : QuadraticCurve)
    (x : PlantDispatch T) (onPower : Fin T → ℝ) (z : ElectrolyzerModes T) : Prop :=
  (x, onPower, z) ∈ hypSocFeasibleSet plant curve ∧
    IsMaxOn (fun u ↦ profit plant u.1 u.2.2) (hypSocFeasibleSet plant curve) (x, onPower, z)

lemma isHypSocOptimal_def (plant : HybridPlant T N) (curve : QuadraticCurve)
    (x : PlantDispatch T) (onPower : Fin T → ℝ) (z : ElectrolyzerModes T) :
    IsHypSocOptimal plant curve x onPower z =
      ((x, onPower, z) ∈ hypSocFeasibleSet plant curve ∧
        IsMaxOn (fun u ↦ profit plant u.1 u.2.2) (hypSocFeasibleSet plant curve) (x, onPower, z)) :=
  by rfl

@[simp, grind =] lemma isHypSocOptimal_iff {plant : HybridPlant T N} {curve : QuadraticCurve}
    {x : PlantDispatch T} {onPower : Fin T → ℝ} {z : ElectrolyzerModes T} :
    IsHypSocOptimal plant curve x onPower z ↔
      (x, onPower, z) ∈ hypSocFeasibleSet plant curve ∧
        IsMaxOn (fun u ↦ profit plant u.1 u.2.2) (hypSocFeasibleSet plant curve) (x, onPower, z) :=
  by rfl

/-- Optimality for `HYP-SOC` with fixed operational modes `z`. -/
def IsHypSocOptimalFixedMode (plant : HybridPlant T N) (curve : QuadraticCurve)
    (z : ElectrolyzerModes T) (x : PlantDispatch T) (onPower : Fin T → ℝ) : Prop :=
  (x, onPower) ∈ hypSocFixedModeFeasibleSet plant curve z ∧
    IsMaxOn (fun u ↦ profit plant u.1 z) (hypSocFixedModeFeasibleSet plant curve z) (x, onPower)

lemma isHypSocOptimalFixedMode_def (plant : HybridPlant T N) (curve : QuadraticCurve)
    (z : ElectrolyzerModes T) (x : PlantDispatch T) (onPower : Fin T → ℝ) :
    IsHypSocOptimalFixedMode plant curve z x onPower =
      ((x, onPower) ∈ hypSocFixedModeFeasibleSet plant curve z ∧
        IsMaxOn (fun u ↦ profit plant u.1 z)
          (hypSocFixedModeFeasibleSet plant curve z) (x, onPower)) := by rfl

@[simp, grind =]
lemma isHypSocOptimalFixedMode_iff {plant : HybridPlant T N} {curve : QuadraticCurve}
    {z : ElectrolyzerModes T} {x : PlantDispatch T} {onPower : Fin T → ℝ} :
    IsHypSocOptimalFixedMode plant curve z x onPower ↔
      (x, onPower) ∈ hypSocFixedModeFeasibleSet plant curve z ∧
        IsMaxOn (fun u ↦ profit plant u.1 z)
          (hypSocFixedModeFeasibleSet plant curve z) (x, onPower) := by rfl

/-- Global optimality for `HYP-L` implies fixed-mode optimality for the optimal mode `z`. -/
theorem IsHypLOptimal.to_fixedMode {plant : HybridPlant T N} {curve : PiecewiseCurve S}
    {x : PlantDispatch T} {onPower : Fin T → ℝ} {z : ElectrolyzerModes T}
    (hopt : IsHypLOptimal plant curve x onPower z) :
    IsHypLOptimalFixedMode plant curve z x onPower := by
  refine ⟨hopt.1, fun u hu ↦ ?_⟩
  exact @hopt.2 (u.1, u.2, z) hu

/-- Global optimality for `HYP-SOC` implies fixed-mode optimality for the optimal mode `z`. -/
theorem IsHypSocOptimal.to_fixedMode {plant : HybridPlant T N} {curve : QuadraticCurve}
    {x : PlantDispatch T} {onPower : Fin T → ℝ} {z : ElectrolyzerModes T}
    (hopt : IsHypSocOptimal plant curve x onPower z) :
    IsHypSocOptimalFixedMode plant curve z x onPower := by
  refine ⟨hopt.1, fun u hu ↦ ?_⟩
  exact @hopt.2 (u.1, u.2, z) hu

/-- Exactness of the conic quadratic production relaxation at time step `t`. -/
def IsSocExactAt (curve : QuadraticCurve) (x : PlantDispatch T) (z : ElectrolyzerModes T)
    (onPower : Fin T → ℝ) (t : Fin T) : Prop :=
  x.hydrogen t =
    curve.quadCoeff * (onPower t) ^ 2 + curve.linCoeff * onPower t + curve.constCoeff * z.on t

lemma isSocExactAt_def (curve : QuadraticCurve) (x : PlantDispatch T) (z : ElectrolyzerModes T)
    (onPower : Fin T → ℝ) (t : Fin T) :
    IsSocExactAt curve x z onPower t =
      (x.hydrogen t =
        curve.quadCoeff * (onPower t) ^ 2 + curve.linCoeff * onPower t +
          curve.constCoeff * z.on t) := by rfl

@[simp, grind =]
lemma isSocExactAt_iff {curve : QuadraticCurve} {x : PlantDispatch T} {z : ElectrolyzerModes T}
    {onPower : Fin T → ℝ} {t : Fin T} :
    IsSocExactAt curve x z onPower t ↔
      x.hydrogen t =
        curve.quadCoeff * (onPower t) ^ 2 + curve.linCoeff * onPower t +
          curve.constCoeff * z.on t := by rfl

/-- Exactness of the conic quadratic production relaxation on a subset `I : Finset (Fin T)` of
time steps. -/
def IsSocExactOn (curve : QuadraticCurve) (x : PlantDispatch T) (z : ElectrolyzerModes T)
    (onPower : Fin T → ℝ) (I : Finset (Fin T)) : Prop :=
  ∀ t ∈ I, IsSocExactAt curve x z onPower t

lemma isSocExactOn_def (curve : QuadraticCurve) (x : PlantDispatch T) (z : ElectrolyzerModes T)
    (onPower : Fin T → ℝ) (I : Finset (Fin T)) :
    IsSocExactOn curve x z onPower I = ∀ t ∈ I, IsSocExactAt curve x z onPower t := by rfl

@[simp, grind =]
lemma isSocExactOn_iff {curve : QuadraticCurve} {x : PlantDispatch T} {z : ElectrolyzerModes T}
    {onPower : Fin T → ℝ} {I : Finset (Fin T)} :
    IsSocExactOn curve x z onPower I ↔ ∀ t ∈ I, IsSocExactAt curve x z onPower t := by rfl

/-- Global exactness of the conic quadratic production relaxation across all `t : Fin T`. -/
def IsSocExact (curve : QuadraticCurve) (x : PlantDispatch T) (z : ElectrolyzerModes T)
    (onPower : Fin T → ℝ) : Prop :=
  ∀ t : Fin T, IsSocExactAt curve x z onPower t

lemma isSocExact_def (curve : QuadraticCurve) (x : PlantDispatch T) (z : ElectrolyzerModes T)
    (onPower : Fin T → ℝ) :
    IsSocExact curve x z onPower = ∀ t : Fin T, IsSocExactAt curve x z onPower t := by rfl

@[simp, grind =]
lemma isSocExact_iff {curve : QuadraticCurve} {x : PlantDispatch T} {z : ElectrolyzerModes T}
    {onPower : Fin T → ℝ} :
    IsSocExact curve x z onPower ↔ ∀ t : Fin T, IsSocExactAt curve x z onPower t := by rfl

/-- Exactness (binding linear segment inequality) of the linear relaxation `HYP-L` at step `t`:
`h_t` attains some segment `B_s \widetilde{p}_t + C_s z^{\mathrm{on}}_t`. -/
def IsLinearExactAt (curve : PiecewiseCurve S) (x : PlantDispatch T) (z : ElectrolyzerModes T)
    (onPower : Fin T → ℝ) (t : Fin T) : Prop :=
  ∃ s : S, x.hydrogen t = curve.slope s * onPower t + curve.intercept s * z.on t

lemma isLinearExactAt_def (curve : PiecewiseCurve S) (x : PlantDispatch T)
    (z : ElectrolyzerModes T) (onPower : Fin T → ℝ) (t : Fin T) :
    IsLinearExactAt curve x z onPower t =
      (∃ s : S, x.hydrogen t = curve.slope s * onPower t + curve.intercept s * z.on t) := by rfl

@[simp, grind =] lemma isLinearExactAt_iff {curve : PiecewiseCurve S} {x : PlantDispatch T}
    {z : ElectrolyzerModes T} {onPower : Fin T → ℝ} {t : Fin T} :
    IsLinearExactAt curve x z onPower t ↔
      ∃ s : S, x.hydrogen t = curve.slope s * onPower t + curve.intercept s * z.on t := by rfl

/-- Exactness of the linear relaxation `HYP-L` on a subset `I : Finset (Fin T)`. -/
def IsLinearExactOn (curve : PiecewiseCurve S) (x : PlantDispatch T) (z : ElectrolyzerModes T)
    (onPower : Fin T → ℝ) (I : Finset (Fin T)) : Prop :=
  ∀ t ∈ I, IsLinearExactAt curve x z onPower t

@[simp, grind =] lemma isLinearExactOn_iff {curve : PiecewiseCurve S} {x : PlantDispatch T}
    {z : ElectrolyzerModes T} {onPower : Fin T → ℝ} {I : Finset (Fin T)} :
    IsLinearExactOn curve x z onPower I ↔ ∀ t ∈ I, IsLinearExactAt curve x z onPower t := by rfl

/-- Global exactness of the linear relaxation `HYP-L` across all `t : Fin T`. -/
def IsLinearExact (curve : PiecewiseCurve S) (x : PlantDispatch T) (z : ElectrolyzerModes T)
    (onPower : Fin T → ℝ) : Prop :=
  ∀ t : Fin T, IsLinearExactAt curve x z onPower t

@[simp, grind =] lemma isLinearExact_iff {curve : PiecewiseCurve S} {x : PlantDispatch T}
    {z : ElectrolyzerModes T} {onPower : Fin T → ℝ} :
    IsLinearExact curve x z onPower ↔ ∀ t : Fin T, IsLinearExactAt curve x z onPower t := by rfl

end OptimalityAndExactness

end Papers.arxiv_2306_10951
