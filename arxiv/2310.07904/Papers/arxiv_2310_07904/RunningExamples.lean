module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andoni Rodríguez, Cesar Sanchez, "From
   Realizability Modulo Theories to Synthesis Modulo Theories Part 1: Dynamic approach",
   arXiv:2310.07904, https://arxiv.org/abs/2310.07904. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07904.DynamicSynthesis
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.ModelTheory.Order
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith

/-!
# Running Examples, Concrete Dynamic Execution, and Formalization-Note Counterexamples

Formalization of every concrete specification, realizability / unrealizability claim,
Booleanization, dynamic controller execution trace, and formalization-note counterexample from
Sections 2–3 of `arXiv:2310.07904` (`main.tex`).

## Main definitions

* `Papers.arxiv_2310_07904.orderedRingLang`,
  `Papers.arxiv_2310_07904.orderedRingStructure`: first-order language of ordered rings
  `FirstOrder.Language.ring.sum FirstOrder.Language.order` and its standard interpretation on any
  ordered ring (such as `ℤ` and `ℝ`).
* `Papers.arxiv_2310_07904.simpleGtSpec`: `□(y > x)` (`main.tex:589`).
* `Papers.arxiv_2310_07904.phiT`, `Papers.arxiv_2310_07904.phiTPrime`: the motivating running
  examples `φ_T = □(((x < 2) → ○(y > 1)) ∧ ((x ≥ 2) → (y < x)))` (`main.tex:483-486`) and
  `φ_T' = □(((x < 2) → ○(y > 1)) ∧ ((x ≥ 2) → (y ≤ x)))` (`main.tex:645-648`).
* `Papers.arxiv_2310_07904.partPhiT`, `Papers.arxiv_2310_07904.allowedPhiT`,
  `Papers.arxiv_2310_07904.partPhiTPrime`, `Papers.arxiv_2310_07904.allowedPhiTPrime`,
  `Papers.arxiv_2310_07904.boolControllerPhiTPrime`,
  `Papers.arxiv_2310_07904.providerPhiTPrime`,
  `Papers.arxiv_2310_07904.dynamicControllerPhiTPrime`: concrete Booleanizations and dynamic
  synthesized controller for `φ_T` and `φ_T'`.

## Main results

* `Papers.arxiv_2310_07904.simpleGtSpec_realizable_int`: `□(y > x)` is realizable over `ℤ`.
* `Papers.arxiv_2310_07904.phiT_unrealizable_int`,
  `Papers.arxiv_2310_07904.phiT_realizable_real`: `φ_T` is unrealizable over `ℤ` and realizable
  over `ℝ` via `y = 3 / 2` (`main.tex:491-498`).
* `Papers.arxiv_2310_07904.isExactAbstraction_phiT_int`,
  `Papers.arxiv_2310_07904.phiB_unrealizable`: exact Booleanization of `φ_T` over `ℤ` and its
  unrealizability (`main.tex:507-567`).
* `Papers.arxiv_2310_07904.literalPhiLegalMainTex_allows_two_true`,
  `Papers.arxiv_2310_07904.literalPhiBWithoutAlways_realizable`: formalization-note
  counterexamples for the literally printed `φ^legal` (`main.tex:513-514`) and unboxed `φ''`
  (`main.tex:509, 654`).
* `Papers.arxiv_2310_07904.phiTPrime_realizable_int`,
  `Papers.arxiv_2310_07904.isSoundAbstraction_phiTPrime_int`,
  `Papers.arxiv_2310_07904.dynamicControllerPhiTPrime_realizes`,
  `Papers.arxiv_2310_07904.table1_execution_trace`: full end-to-end dynamic synthesis of `φ_T'`
  over `ℤ` reproducing all 5 steps of Table 1 (`main.tex:636-714`).
* `Papers.arxiv_2310_07904.dynamicSynthesis_joint_nonvacuity`: unconditional non-degenerate
  joint-hypothesis witness for the main dynamic synthesis and equi-realizability theorems.
-/

public section

namespace Papers.arxiv_2310_07904

open Cslib FirstOrder

section OrderedRingLanguage

/-- First-order language of ordered rings `{+, *, -, 0, 1, ≤}` built from Mathlib's
`FirstOrder.Language.ring` and `FirstOrder.Language.order`. -/
abbrev orderedRingLang : FirstOrder.Language :=
  FirstOrder.Language.ring.sum FirstOrder.Language.order

/-- Standard first-order interpretation of `orderedRingLang` on any ordered ring `R`. Kept as an
explicit definition (not a global instance) to avoid orphan typeclass instances. -/
@[instance_reducible]
def orderedRingStructure (R : Type*) [Add R] [Mul R] [Neg R] [One R] [Zero R] [LE R] :
    orderedRingLang.Structure R where
  funMap
    | Sum.inl .zero, _ => 0
    | Sum.inl .one, _ => 1
    | Sum.inl .add, v => v 0 + v 1
    | Sum.inl .mul, v => v 0 * v 1
    | Sum.inl .neg, v => -v 0
    | Sum.inr f, _ => Empty.elim f
  RelMap
    | Sum.inl r, _ => Empty.elim r
    | Sum.inr .le, v => v 0 ≤ v 1

/-- Constant term `1` in `orderedRingLang`. -/
def orConstOne {α : Type*} : orderedRingLang.Term α :=
  FirstOrder.Language.Constants.term (Sum.inl FirstOrder.ringFunc.one)

/-- Constant term `2 = 1 + 1` in `orderedRingLang`. -/
def orConstTwo {α : Type*} : orderedRingLang.Term α :=
  FirstOrder.Language.Functions.apply₂ (Sum.inl FirstOrder.ringFunc.add)
    orConstOne orConstOne

/-- First-order `t₁ ≤ t₂` formula in `orderedRingLang`. -/
def orLe {α : Type*} (t₁ t₂ : orderedRingLang.Term α) : orderedRingLang.Formula α :=
  FirstOrder.Language.Relations.formula₂ (Sum.inr FirstOrder.Language.orderRel.le) t₁ t₂

/-- First-order `t₁ < t₂` formula `(t₁ ≤ t₂) ∧ ¬(t₁ = t₂)` in `orderedRingLang`. -/
def orLt {α : Type*} (t₁ t₂ : orderedRingLang.Term α) : orderedRingLang.Formula α :=
  (orLe t₁ t₂) ⊓ (t₁.equal t₂).not

/-- Environment variable `x` in `orderedRingLang.Term (Unit ⊕ Unit)`. -/
def varX : orderedRingLang.Term (Unit ⊕ Unit) := .var (.inl ())

/-- System variable `y` in `orderedRingLang.Term (Unit ⊕ Unit)`. -/
def varY : orderedRingLang.Term (Unit ⊕ Unit) := .var (.inr ())

/-- Single environment variable `x` in `orderedRingLang.Term Unit`. -/
def envVarX : orderedRingLang.Term Unit := .var ()

/-- First-order literal `x < 2`. -/
def litXLt2 : orderedRingLang.Formula (Unit ⊕ Unit) := orLt varX orConstTwo

/-- First-order literal `y > 1` (encoded as `1 < y`). -/
def litYGt1 : orderedRingLang.Formula (Unit ⊕ Unit) := orLt orConstOne varY

/-- First-order literal `y < x`. -/
def litYLtX : orderedRingLang.Formula (Unit ⊕ Unit) := orLt varY varX

/-- First-order literal `y ≤ x`. -/
def litYLeX : orderedRingLang.Formula (Unit ⊕ Unit) := orLe varY varX

/-- First-order literal `y > x` (encoded as `x < y`). -/
def litYGtX : orderedRingLang.Formula (Unit ⊕ Unit) := orLt varX varY

/-- Environment partition formula `x < 2` over `Unit`. -/
def envCellLt2 : orderedRingLang.Formula Unit := orLt envVarX orConstTwo

/-- Environment partition formula `x = 2` over `Unit`. -/
def envCellEq2 : orderedRingLang.Formula Unit := envVarX.equal orConstTwo

/-- Environment partition formula `x > 2` over `Unit`. -/
def envCellGt2 : orderedRingLang.Formula Unit := orLt orConstTwo envVarX

/-- Environment partition formula `x ≥ 2` over `Unit`. -/
def envCellGe2 : orderedRingLang.Formula Unit := orLe orConstTwo envVarX

private theorem realize_orConstOne {R : Type*} [Ring R] [LE R] {α : Type*} (v : α → R) :
    @FirstOrder.Language.Term.realize orderedRingLang R (orderedRingStructure R) α v orConstOne =
      1 := by
  rfl

private theorem realize_orConstTwo {R : Type*} [Ring R] [LE R] {α : Type*} (v : α → R) :
    @FirstOrder.Language.Term.realize orderedRingLang R (orderedRingStructure R) α v orConstTwo =
      (2 : R) :=
  one_add_one_eq_two

private theorem realize_orLe {R : Type*} [Ring R] [LE R] {α : Type*} (v : α → R)
    (t₁ t₂ : orderedRingLang.Term α) :
    @FirstOrder.Language.Formula.Realize orderedRingLang R (orderedRingStructure R) α
      (orLe t₁ t₂) v ↔
      @FirstOrder.Language.Term.realize orderedRingLang R (orderedRingStructure R) α v t₁ ≤
        @FirstOrder.Language.Term.realize orderedRingLang R (orderedRingStructure R) α v t₂ := by
  let _ : orderedRingLang.Structure R := orderedRingStructure R
  simp only [orLe, FirstOrder.Language.Relations.formula₂, FirstOrder.Language.Relations.formula,
    FirstOrder.Language.Relations.boundedFormula, FirstOrder.Language.Formula.Realize,
    FirstOrder.Language.BoundedFormula.Realize, FirstOrder.Language.Term.realize_relabel,
    Function.comp_def, Sum.elim_inl]
  rfl

private theorem realize_orLt {R : Type*} [Ring R] [LinearOrder R] {α : Type*} (v : α → R)
    (t₁ t₂ : orderedRingLang.Term α) :
    @FirstOrder.Language.Formula.Realize orderedRingLang R (orderedRingStructure R) α
      (orLt t₁ t₂) v ↔
      @FirstOrder.Language.Term.realize orderedRingLang R (orderedRingStructure R) α v t₁ <
        @FirstOrder.Language.Term.realize orderedRingLang R (orderedRingStructure R) α v t₂ := by
  let _ : orderedRingLang.Structure R := orderedRingStructure R
  rw [orLt, FirstOrder.Language.Formula.realize_inf, FirstOrder.Language.Formula.realize_not,
    FirstOrder.Language.Formula.realize_equal, realize_orLe, lt_iff_le_and_ne]

/-- Realization of `litXLt2` in any linearly ordered ring `R`. -/
theorem realize_litXLt2 {R : Type*} [Ring R] [LinearOrder R]
    (v : Unit → R) (w : Unit → R) :
    @FirstOrder.Language.Formula.Realize orderedRingLang R (orderedRingStructure R) _
      litXLt2 (Sum.elim v w) ↔ v () < 2 := by
  rw [litXLt2, realize_orLt, realize_orConstTwo]
  rfl

/-- Realization of `litYGt1` in any linearly ordered ring `R`. -/
theorem realize_litYGt1 {R : Type*} [Ring R] [LinearOrder R]
    (v : Unit → R) (w : Unit → R) :
    @FirstOrder.Language.Formula.Realize orderedRingLang R (orderedRingStructure R) _
      litYGt1 (Sum.elim v w) ↔ (1 : R) < w () := by
  rw [litYGt1, realize_orLt, realize_orConstOne]
  rfl

/-- Realization of `litYLtX` in any linearly ordered ring `R`. -/
theorem realize_litYLtX {R : Type*} [Ring R] [LinearOrder R]
    (v : Unit → R) (w : Unit → R) :
    @FirstOrder.Language.Formula.Realize orderedRingLang R (orderedRingStructure R) _
      litYLtX (Sum.elim v w) ↔ w () < v () := by
  rw [litYLtX, realize_orLt]
  rfl

/-- Realization of `litYLeX` in any linearly ordered ring `R`. -/
theorem realize_litYLeX {R : Type*} [Ring R] [LinearOrder R]
    (v : Unit → R) (w : Unit → R) :
    @FirstOrder.Language.Formula.Realize orderedRingLang R (orderedRingStructure R) _
      litYLeX (Sum.elim v w) ↔ w () ≤ v () := by
  rw [litYLeX, realize_orLe]
  rfl

/-- Realization of `litYGtX` in any linearly ordered ring `R`. -/
theorem realize_litYGtX {R : Type*} [Ring R] [LinearOrder R]
    (v : Unit → R) (w : Unit → R) :
    @FirstOrder.Language.Formula.Realize orderedRingLang R (orderedRingStructure R) _
      litYGtX (Sum.elim v w) ↔ v () < w () := by
  rw [litYGtX, realize_orLt]
  rfl

/-- Realization of `envCellLt2` in any linearly ordered ring `R`. -/
theorem realize_envCellLt2 {R : Type*} [Ring R] [LinearOrder R] (v : Unit → R) :
    @FirstOrder.Language.Formula.Realize orderedRingLang R (orderedRingStructure R) _
      envCellLt2 v ↔ v () < 2 := by
  rw [envCellLt2, realize_orLt, realize_orConstTwo]
  rfl

/-- Realization of `envCellEq2` in any linearly ordered ring `R`. -/
theorem realize_envCellEq2 {R : Type*} [Ring R] [LinearOrder R] (v : Unit → R) :
    @FirstOrder.Language.Formula.Realize orderedRingLang R (orderedRingStructure R) _
      envCellEq2 v ↔ v () = 2 := by
  let _ : orderedRingLang.Structure R := orderedRingStructure R
  rw [envCellEq2, FirstOrder.Language.Formula.realize_equal, realize_orConstTwo]
  rfl

/-- Realization of `envCellGt2` in any linearly ordered ring `R`. -/
theorem realize_envCellGt2 {R : Type*} [Ring R] [LinearOrder R] (v : Unit → R) :
    @FirstOrder.Language.Formula.Realize orderedRingLang R (orderedRingStructure R) _
      envCellGt2 v ↔ (2 : R) < v () := by
  rw [envCellGt2, realize_orLt, realize_orConstTwo]
  rfl

/-- Realization of `envCellGe2` in any linearly ordered ring `R`. -/
theorem realize_envCellGe2 {R : Type*} [Ring R] [LinearOrder R] (v : Unit → R) :
    @FirstOrder.Language.Formula.Realize orderedRingLang R (orderedRingStructure R) _
      envCellGe2 v ↔ (2 : R) ≤ v () := by
  rw [envCellGe2, realize_orLe, realize_orConstTwo]
  rfl

end OrderedRingLanguage

section SimpleExample

/-- Simple specification `Φ_T = □(y > x)` from Section 3 (`main.tex:589`). -/
def simpleGtSpec : LTLTFormula orderedRingLang Unit Unit :=
  LTLFormula.always (.atom litYGtX)

/-- One-state Mealy controller outputting `y = x + 1` to realize `□(y > x)` over `ℤ`. -/
def simpleGtController : MealyMachine Unit (Unit → ℤ) (Unit → ℤ) :=
  MealyMachine.memoryless (fun v _ ↦ v () + 1)

/-- `□(y > x)` (`main.tex:589`) is realized over `ℤ` by the memoryless controller `y = x + 1`. -/
theorem simpleGtController_realizes_int :
    @LTLTFormula.MealyRealizes orderedRingLang Unit Unit Unit ℤ (orderedRingStructure ℤ)
      simpleGtController simpleGtSpec := by
  let _ : orderedRingLang.Structure ℤ := orderedRingStructure ℤ
  rw [LTLTFormula.mealyRealizes_iff]
  intro env
  rw [LTLTFormula.satisfies_iff, simpleGtSpec, LTLFormula.satisfies_always]
  intro t
  rw [LTLFormula.satisfies_atom, ωSequence.get_drop, Nat.add_zero, simpleGtController,
    MealyMachine.memoryless_play, foAtomEval_iff, realize_litYGtX]
  exact lt_add_one (env t ())

/-- `□(y > x)` (`main.tex:589`) is realizable over `ℤ`. -/
theorem simpleGtSpec_realizable_int :
    @LTLTFormula.IsRealizable orderedRingLang Unit Unit ℤ (orderedRingStructure ℤ)
      simpleGtSpec :=
  @LTLTFormula.isRealizable_of_mealy orderedRingLang Unit Unit Unit ℤ (orderedRingStructure ℤ)
    simpleGtController simpleGtSpec simpleGtController_realizes_int

end SimpleExample

section RunningExamplePhiT

/-- The 3 literals `l_0 = (x < 2)`, `l_1 = (y > 1)`, `l_2 = (y < x)` of `φ_T`
(`main.tex:485-486, 518-520`). -/
def phiTLits : Fin 3 → orderedRingLang.Formula (Unit ⊕ Unit)
  | 0 => litXLt2
  | 1 => litYGt1
  | 2 => litYLtX

/-- Unboxed body `φ'' = (s_0 → ○ s_1) ∧ (¬s_0 → s_2)` (`main.tex:517-518`). -/
def phiBodyTemplate : LTLFormula (Fin 3) :=
  .and (LTLFormula.imp (.atom 0) (.next (.atom 1)))
    (LTLFormula.imp (.not (.atom 0)) (.atom 2))

/-- Boxed LTL template `□((s_0 → ○ s_1) ∧ (¬s_0 → s_2))` for `φ_T` and `φ_T'`
(`main.tex:483-486, 645-648`). -/
def phiTTemplate : LTLFormula (Fin 3) :=
  LTLFormula.always phiBodyTemplate

/-- Motivating running example `φ_T = □(((x < 2) → ○(y > 1)) ∧ ((x ≥ 2) → (y < x)))`
(`main.tex:483-486`). -/
def phiT : LTLTFormula orderedRingLang Unit Unit :=
  phiTTemplate.map phiTLits

/-- Unrealizability of `φ_T` over `ℤ` (`main.tex:491-496`): if the environment plays `x_0 = 0`
and `x_1 = 2`, the system must satisfy `1 < y_1 < 2` in `ℤ`, which is impossible. -/
theorem phiT_unrealizable_int :
    ¬@LTLTFormula.IsRealizable orderedRingLang Unit Unit ℤ (orderedRingStructure ℤ) phiT := by
  let _ : orderedRingLang.Structure ℤ := orderedRingStructure ℤ
  rw [LTLTFormula.isRealizable_iff]
  rintro ⟨ρ, hρ⟩
  let env : ωSequence (Unit → ℤ) :=
    ⟨fun t _ ↦ if t = 0 then (0 : ℤ) else (2 : ℤ)⟩
  have hsat := (LTLTFormula.realizes_iff ℤ ρ phiT).mp hρ env
  rw [phiT, LTLTFormula.satisfies_map_lits_iff, phiTTemplate, LTLFormula.satisfies_always] at hsat
  have h0 := ((LTLFormula.satisfies_and _ _ _ _).mp (hsat 0)).1
  have h1 := ((LTLFormula.satisfies_and _ _ _ _).mp (hsat 1)).2
  rw [LTLFormula.satisfies_imp, LTLFormula.satisfies_atom, LTLFormula.satisfies_next,
    LTLFormula.satisfies_atom] at h0
  rw [LTLFormula.satisfies_imp, LTLFormula.satisfies_not, LTLFormula.satisfies_atom,
    LTLFormula.satisfies_atom] at h1
  have hx0 : (phiTLits 0).Realize (Sum.elim (env 0) ((ρ.play env 0).2)) := by
    rw [phiTLits, realize_litXLt2]
    change (0 : ℤ) < 2
    omega
  have hy1gt : (1 : ℤ) < (ρ.play env 1).2 () := by
    have hgt := h0 (by simpa [env] using hx0)
    simpa [phiTLits, realize_litYGt1, env] using hgt
  have hnx1 : ¬(phiTLits 0).Realize (Sum.elim (env 1) ((ρ.play env 1).2)) := by
    rw [phiTLits, realize_litXLt2]
    change ¬((2 : ℤ) < 2)
    omega
  have hy1lt : (ρ.play env 1).2 () < 2 := by
    have hlt := h1 (by simpa [env] using hnx1)
    simpa [phiTLits, realize_litYLtX, env] using hlt
  omega

/-- Constant controller outputting `y = 3 / 2` over `ℝ` (`main.tex:497-498`). -/
noncomputable def phiTRealController : MealyMachine Unit (Unit → ℝ) (Unit → ℝ) :=
  MealyMachine.const (fun _ ↦ (3 : ℝ) / 2)

/-- Realizability of `φ_T` over `ℝ` (`main.tex:497-498`) witnessed by always playing `y = 3 / 2`. -/
theorem phiT_realizable_real :
    @LTLTFormula.IsRealizable orderedRingLang Unit Unit ℝ (orderedRingStructure ℝ) phiT := by
  let _ : orderedRingLang.Structure ℝ := orderedRingStructure ℝ
  refine LTLTFormula.isRealizable_of_mealy (ctrl := phiTRealController) ?_
  rw [LTLTFormula.mealyRealizes_iff]
  intro env
  rw [phiT, LTLTFormula.satisfies_map_lits_iff, phiTTemplate, LTLFormula.satisfies_always]
  intro t
  rw [phiBodyTemplate, LTLFormula.satisfies_and]
  constructor
  · rw [LTLFormula.satisfies_imp, LTLFormula.satisfies_atom, LTLFormula.satisfies_next,
      LTLFormula.satisfies_atom]
    intro _
    rw [ωSequence.drop_drop, ωSequence.get_drop, Nat.add_zero, phiTRealController,
      MealyMachine.const_play, phiTLits, realize_litYGt1]
    norm_num
  · rw [LTLFormula.satisfies_imp, LTLFormula.satisfies_not, LTLFormula.satisfies_atom,
      LTLFormula.satisfies_atom]
    intro hnotlt
    rw [ωSequence.get_drop, Nat.add_zero, phiTRealController, MealyMachine.const_play]
      at hnotlt ⊢
    rw [phiTLits, realize_litXLt2] at hnotlt
    rw [phiTLits, realize_litYLtX]
    linarith

/-- System choice `c_1 = s_{01\bar{2}} = s_0 ∧ s_1 ∧ ¬s_2` (`main.tex:527, 555`). -/
def choiceC1 : Fin 3 → Bool := ![true, true, false]

/-- System choice `c_2 = s_{0\bar{1}2} = s_0 ∧ ¬s_1 ∧ s_2` (`main.tex:529, 555`). -/
def choiceC2 : Fin 3 → Bool := ![true, false, true]

/-- System choice `c_3 = s_{0\bar{1}\bar{2}} = s_0 ∧ ¬s_1 ∧ ¬s_2` (`main.tex:531, 555`). -/
def choiceC3 : Fin 3 → Bool := ![true, false, false]

/-- System choice `c_4 = s_{\bar{0}12} = ¬s_0 ∧ s_1 ∧ s_2` (`main.tex:533, 555`). -/
def choiceC4 : Fin 3 → Bool := ![false, true, true]

/-- System choice `c_5 = s_{\bar{0}1\bar{2}} = ¬s_0 ∧ s_1 ∧ ¬s_2` (`main.tex:535, 555`). -/
def choiceC5 : Fin 3 → Bool := ![false, true, false]

/-- System choice `c_6 = s_{\bar{0}\bar{1}2} = ¬s_0 ∧ ¬s_1 ∧ s_2` (`main.tex:537, 555`). -/
def choiceC6 : Fin 3 → Bool := ![false, false, true]

/-- Environment partitioner for `φ_T` over `ℤ` (`main.tex:564-566`):
`e_0 ↔ x < 2`, `e_1 ↔ x = 2`, `e_2 ↔ x > 2`. -/
def partPhiT (v : Unit → ℤ) : Fin 3 :=
  if v () < 2 then 0 else if v () = 2 then 1 else 2

/-- First-order environment cell formulas characterizing `partPhiT`. -/
def envFormulasPhiT : Fin 3 → orderedRingLang.Formula Unit
  | 0 => envCellLt2
  | 1 => envCellEq2
  | 2 => envCellGt2

/-- Exact characterization of `partPhiT` by the first-order formulas `envFormulasPhiT`. -/
theorem envFormulasPhiT_characterizes_partPhiT (v : Unit → ℤ) (k : Fin 3) :
    @FirstOrder.Language.Formula.Realize orderedRingLang ℤ (orderedRingStructure ℤ) _
      (envFormulasPhiT k) v ↔ partPhiT v = k := by
  by_cases hlt : v () < 2
  · have hp : partPhiT v = 0 := by simp [partPhiT, hlt]
    rw [hp]
    fin_cases k
    · simp [envFormulasPhiT, realize_envCellLt2, hlt]
    · simp only [envFormulasPhiT, realize_envCellEq2]
      exact iff_of_false (by omega) (by decide)
    · simp only [envFormulasPhiT, realize_envCellGt2]
      exact iff_of_false (by omega) (by decide)
  · by_cases heq : v () = 2
    · have hp : partPhiT v = 1 := by simp [partPhiT, heq]
      rw [hp]
      fin_cases k
      · simp only [envFormulasPhiT, realize_envCellLt2]
        exact iff_of_false hlt (by decide)
      · simp [envFormulasPhiT, realize_envCellEq2, heq]
      · simp only [envFormulasPhiT, realize_envCellGt2]
        exact iff_of_false (by omega) (by decide)
    · have hp : partPhiT v = 2 := by simp [partPhiT, hlt, heq]
      rw [hp]
      fin_cases k
      · simp only [envFormulasPhiT, realize_envCellLt2]
        exact iff_of_false hlt (by decide)
      · simp only [envFormulasPhiT, realize_envCellEq2]
        exact iff_of_false heq (by decide)
      · simp only [envFormulasPhiT, realize_envCellGt2]
        exact iff_of_true (by omega) rfl

/-- Surjectivity of `partPhiT` (witnessed by `x = 0`, `x = 2`, `x = 3`). -/
theorem partPhiT_surjective : Function.Surjective partPhiT := by
  intro k
  fin_cases k
  · exact ⟨fun _ ↦ 0, by decide⟩
  · exact ⟨fun _ ↦ 2, by decide⟩
  · exact ⟨fun _ ↦ 3, by decide⟩

/-- Reaction table `φ^extra` for `φ_T` over `ℤ` (`main.tex:541-552`):
`e_0 ↦ {c_1, c_2, c_3}`, `e_1 ↦ {c_5, c_6}`, `e_2 ↦ {c_4, c_5, c_6}`. -/
def allowedPhiT : Fin 3 → List (Fin 3 → Bool)
  | 0 => [choiceC1, choiceC2, choiceC3]
  | 1 => [choiceC5, choiceC6]
  | 2 => [choiceC4, choiceC5, choiceC6]

/-- Exactness of the paper's Boolean abstraction `(partPhiT, allowedPhiT)` for `φ_T` over `ℤ`
(`main.tex:541-566`). -/
theorem isExactAbstraction_phiT_int :
    IsExactAbstraction
      (fun i (v w : Unit → ℤ) ↦
        @FirstOrder.Language.Formula.Realize orderedRingLang ℤ (orderedRingStructure ℤ) _
          (phiTLits i) (Sum.elim v w))
      partPhiT allowedPhiT := by
  rw [isExactAbstraction_iff]
  intro v c
  have hsat_iff : IsSatisfiableChoice
      (fun i (v w : Unit → ℤ) ↦
        @FirstOrder.Language.Formula.Realize orderedRingLang ℤ (orderedRingStructure ℤ) _
          (phiTLits i) (Sum.elim v w)) v c ↔
      ∃ y : ℤ, (v () < 2 ↔ c 0 = true) ∧ (1 < y ↔ c 1 = true) ∧ (y < v () ↔ c 2 = true) := by
    rw [isSatisfiableChoice_iff]
    constructor
    · rintro ⟨w, hw⟩
      rw [choiceSatisfied_iff] at hw
      refine ⟨w (), ?_, ?_, ?_⟩
      · simpa [phiTLits, realize_litXLt2] using hw 0
      · simpa [phiTLits, realize_litYGt1] using hw 1
      · simpa [phiTLits, realize_litYLtX] using hw 2
    · rintro ⟨y, h0, h1, h2⟩
      refine ⟨fun _ ↦ y, (choiceSatisfied_iff _ _ _ _).mpr fun i ↦ ?_⟩
      fin_cases i
      · simpa [phiTLits, realize_litXLt2] using h0
      · simpa [phiTLits, realize_litYGt1] using h1
      · simpa [phiTLits, realize_litYLtX] using h2
  rw [hsat_iff]
  have hc_cases : ∀ b0 b1 b2 : Bool, c 0 = b0 → c 1 = b1 → c 2 = b2 → c = ![b0, b1, b2] := by
    intro b0 b1 b2 h0 h1 h2
    funext i
    fin_cases i <;> simp [h0, h1, h2]
  cases h0 : c 0 <;> cases h1 : c 1 <;> cases h2 : c 2 <;>
    have hc := hc_cases _ _ _ h0 h1 h2 <;> subst hc <;>
    (by_cases hlt : v () < 2
     · rw [(show partPhiT v = 0 by simp [partPhiT, hlt])]
       first
       | (refine iff_of_true (by decide) ⟨2, ?_⟩; simp [hlt]; omega)
       | (refine iff_of_true (by decide) ⟨v () - 1, ?_⟩; simp [hlt]; omega)
       | (refine iff_of_true (by decide) ⟨1, ?_⟩; simp [hlt]; omega)
       | (refine iff_of_false (by decide) ?_; rintro ⟨y, a, b, d⟩; simp at a b d; omega)
     · by_cases heq : v () = 2
       · rw [(show partPhiT v = 1 by simp [partPhiT, heq])]
         first
         | (refine iff_of_true (by decide) ⟨2, ?_⟩; simp [heq]; done)
         | (refine iff_of_true (by decide) ⟨1, ?_⟩; simp [heq])
         | (refine iff_of_false (by decide) ?_; rintro ⟨y, a, b, d⟩; simp at a b d; omega)
       · rw [(show partPhiT v = 2 by simp [partPhiT, hlt, heq])]
         first
         | (refine iff_of_true (by decide) ⟨2, ?_⟩; simp [hlt]; omega)
         | (refine iff_of_true (by decide) ⟨v (), ?_⟩; simp [hlt]; omega)
         | (refine iff_of_true (by decide) ⟨1, ?_⟩; simp [hlt]; omega)
         | (refine iff_of_false (by decide) ?_; rintro ⟨y, a, b, d⟩; simp at a b d; omega))

/-- Unrealizability of the Booleanized specification `φ_B` for `φ_T` over `ℤ` (`main.tex:507-567`),
obtained via our equi-realizability theorem from `phiT_unrealizable_int`. -/
theorem phiB_unrealizable : ¬IsBoolRealizable (booleanize phiTTemplate allowedPhiT) := by
  intro hB
  have hT := realizable_of_booleanize_realizable isExactAbstraction_phiT_int.toSound hB
  apply phiT_unrealizable_int
  let _ : orderedRingLang.Structure ℤ := orderedRingStructure ℤ
  rw [LTLTFormula.isRealizable_iff]
  obtain ⟨ρ, hρ⟩ := (isRealizable_iff _ _).mp hT
  refine ⟨ρ, (LTLTFormula.realizes_iff ℤ ρ phiT).mpr fun env ↦ ?_⟩
  rw [phiT, LTLTFormula.satisfies_map_lits_iff]
  exact (ReactiveStrategy.realizes_iff _ _ _).mp hρ env

end RunningExamplePhiT

section FormalizationNoteCounterexamples

/-- Literal formula `φ^legal` as printed in `main.tex:513-514`:
`(e_0 ∨ e_1 ∨ e_2) ∧ (e_0 → ¬(e_1 ∧ e_2)) ∧ (e_1 → ¬(e_0 ∧ e_2)) ∧ (e_2 → ¬(e_0 ∧ e_1))`. -/
def literalPhiLegalMainTex : LTLFormula (Fin 3 ⊕ Fin 3) :=
  .and
    (LTLFormula.or (.atom (.inl 0)) (LTLFormula.or (.atom (.inl 1)) (.atom (.inl 2))))
    (.and
      (LTLFormula.imp (.atom (.inl 0)) (.not (.and (.atom (.inl 1)) (.atom (.inl 2)))))
      (.and
        (LTLFormula.imp (.atom (.inl 1)) (.not (.and (.atom (.inl 0)) (.atom (.inl 2)))))
        (LTLFormula.imp (.atom (.inl 2)) (.not (.and (.atom (.inl 0)) (.atom (.inl 1)))))))

/-- Formalization-note counterexample (`main.tex:513-514`): the literally printed `φ^legal` only
excludes all three `e_0 ∧ e_1 ∧ e_2` from holding simultaneously, and is therefore satisfied by
`e = ![true, true, false]`, which is not a partition (not one-hot). -/
theorem literalPhiLegalMainTex_allows_two_true :
    let e : Fin 3 → Bool := ![true, true, false]
    let σ : ωSequence ((Fin 3 → Bool) × (Fin 3 → Bool)) := ωSequence.const (e, choiceC1)
    LTLFormula.Satisfies boolAtomEval σ literalPhiLegalMainTex ∧
      ¬∃ k : Fin 3, e = oneHot k := by
  dsimp only
  constructor
  · rw [literalPhiLegalMainTex, LTLFormula.satisfies_and]
    constructor
    · rw [LTLFormula.satisfies_or]
      left
      simp
    · rw [LTLFormula.satisfies_and, LTLFormula.satisfies_and]
      refine ⟨?_, ?_, ?_⟩
      · rw [LTLFormula.satisfies_imp, LTLFormula.satisfies_not, LTLFormula.satisfies_and]
        intro _ ⟨_, h2⟩
        simp at h2
      · rw [LTLFormula.satisfies_imp, LTLFormula.satisfies_not, LTLFormula.satisfies_and]
        intro _ ⟨_, h2⟩
        simp at h2
      · rw [LTLFormula.satisfies_imp]
        intro h2
        simp at h2
  · rintro ⟨k, hk⟩
    fin_cases k
    · have h1 := congrFun hk 1
      simp only [Matrix.cons_val_one, oneHot_apply] at h1
      exact absurd h1 (by decide)
    · have h0 := congrFun hk 0
      simp only [Matrix.cons_val_zero, oneHot_apply] at h0
      exact absurd h0 (by decide)
    · have h0 := congrFun hk 0
      simp only [Matrix.cons_val_zero, oneHot_apply] at h0
      exact absurd h0 (by decide)

/-- Literal unboxed formula `φ'' ∧ □(φ^legal → φ^extra)` as printed in `main.tex:509`, omitting
the outer `□` around `φ'' = (s_0 → ○ s_1) ∧ (¬s_0 → s_2)`. -/
def literalPhiBWithoutAlways : LTLFormula (Fin 3 ⊕ Fin 3) :=
  .and (abstractLTL phiBodyTemplate)
    (LTLFormula.always (LTLFormula.imp (phiLegal 3 3) (phiExtra allowedPhiT)))

/-- Two-state Boolean Mealy controller realizing `literalPhiBWithoutAlways`: at `t = 0` (`false`)
it answers `e_0` with `c_1` and `e_1, e_2` with `c_6`; at `t ≥ 1` (`true`) it answers `e_0` with
`c_1` and `e_1, e_2` with `c_5` (so `s_1 = true` always holds at `t = 1`). -/
def counterexampleUnboxedController : MealyMachine Bool (Fin 3 → Bool) (Fin 3 → Bool) where
  start := false
  tr _ _ := true
  out step e :=
    if e = oneHot 0 then choiceC1
    else if step then choiceC5 else choiceC6

/-- Formalization-note counterexample (`main.tex:509`): without enclosing `φ''` in `□`, the literal
Boolean formula `φ'' ∧ □(φ^legal → φ^extra)` is realizable even with exact `phiLegal 3 3`, breaking
equi-realizability with `φ_T` over `ℤ` (compare `phiB_unrealizable`). -/
theorem literalPhiBWithoutAlways_realizable :
    IsBoolRealizable literalPhiBWithoutAlways := by
  rw [isBoolRealizable_iff]
  refine isRealizable_of_mealy (M := counterexampleUnboxedController) ?_
  rw [MealyMachine.realizes_iff]
  intro envB
  have hrun0 : counterexampleUnboxedController.run envB 0 = false := rfl
  have hrun1 : counterexampleUnboxedController.run envB 1 = true := rfl
  rw [literalPhiBWithoutAlways, LTLFormula.satisfies_and]
  constructor
  · rw [satisfies_abstractLTL_iff, phiBodyTemplate, LTLFormula.map_and, LTLFormula.satisfies_and]
    constructor
    · rw [LTLFormula.map_imp, LTLFormula.map_atom, LTLFormula.map_next, LTLFormula.map_atom,
        LTLFormula.satisfies_imp, LTLFormula.satisfies_atom, LTLFormula.satisfies_next,
        LTLFormula.satisfies_atom]
      intro _
      rw [ωSequence.get_drop, Nat.add_zero, boolAtomEval_inr, MealyMachine.play_snd, hrun1]
      change (if envB 1 = oneHot 0 then choiceC1 else choiceC5) 1 = true
      split_ifs <;> decide
    · rw [LTLFormula.map_imp, LTLFormula.map_not, LTLFormula.map_atom, LTLFormula.map_atom,
        LTLFormula.satisfies_imp, LTLFormula.satisfies_not, LTLFormula.satisfies_atom,
        LTLFormula.satisfies_atom]
      intro hns0
      rw [boolAtomEval_inr, MealyMachine.play_snd, hrun0] at hns0 ⊢
      change ¬(if envB 0 = oneHot 0 then choiceC1
        else if false = true then choiceC5 else choiceC6) 0 = true at hns0
      change (if envB 0 = oneHot 0 then choiceC1
        else if false = true then choiceC5 else choiceC6) 2 = true
      by_cases he0 : envB 0 = oneHot 0
      · exfalso
        exact hns0 (by simp [he0, choiceC1])
      · simp [he0, choiceC6]
  · rw [LTLFormula.satisfies_always]
    intro t
    rw [LTLFormula.satisfies_imp, satisfies_phiLegal_iff, satisfies_phiExtra_iff]
    rintro ⟨k, hk⟩ j hj
    have hk' : envB t = oneHot k := by simpa using hk
    have hjk : j = k := by
      have h' : oneHot k j = true := by simpa [hk'] using hj
      simpa [oneHot_apply] using h'
    subst hjk
    simp only [ωSequence.get_drop, Nat.add_zero, MealyMachine.play_snd, hk']
    fin_cases j
    · change (if oneHot (0 : Fin 3) = oneHot 0 then choiceC1
        else if counterexampleUnboxedController.run envB t then choiceC5 else choiceC6) ∈
        [choiceC1, choiceC2, choiceC3]
      simp
    · have hne : (oneHot (1 : Fin 3)) ≠ oneHot 0 := by
        intro h
        exact absurd (oneHot_injective h) (by decide)
      change (if oneHot (1 : Fin 3) = oneHot 0 then choiceC1
        else if counterexampleUnboxedController.run envB t then choiceC5 else choiceC6) ∈
        [choiceC5, choiceC6]
      cases counterexampleUnboxedController.run envB t <;> simp [hne]
    · have hne : (oneHot (2 : Fin 3)) ≠ oneHot 0 := by
        intro h
        exact absurd (oneHot_injective h) (by decide)
      change (if oneHot (2 : Fin 3) = oneHot 0 then choiceC1
        else if counterexampleUnboxedController.run envB t then choiceC5 else choiceC6) ∈
        [choiceC4, choiceC5, choiceC6]
      cases counterexampleUnboxedController.run envB t <;> simp [hne]

end FormalizationNoteCounterexamples

section ModifiedRunningExamplePhiTPrime

/-- The 3 literals `l_0 = (x < 2)`, `l_1 = (y > 1)`, `l_2' = (y ≤ x)` of `φ_T'`
(`main.tex:644-648`). -/
def phiTPrimeLits : Fin 3 → orderedRingLang.Formula (Unit ⊕ Unit)
  | 0 => litXLt2
  | 1 => litYGt1
  | 2 => litYLeX

/-- Modified running example `φ_T' = □(((x < 2) → ○(y > 1)) ∧ ((x ≥ 2) → (y ≤ x)))`
(`main.tex:645-648`). -/
def phiTPrime : LTLTFormula orderedRingLang Unit Unit :=
  phiTTemplate.map phiTPrimeLits

/-- Constant controller outputting `y = 2` over `ℤ` (`main.tex:650-651`). -/
def phiTPrimeConstController : MealyMachine Unit (Unit → ℤ) (Unit → ℤ) :=
  MealyMachine.const (fun _ ↦ (2 : ℤ))

/-- Realizability of `φ_T'` over `ℤ` (`main.tex:650-651`) witnessed by always playing `y = 2`. -/
theorem phiTPrime_realizable_int :
    @LTLTFormula.IsRealizable orderedRingLang Unit Unit ℤ (orderedRingStructure ℤ)
      phiTPrime := by
  let _ : orderedRingLang.Structure ℤ := orderedRingStructure ℤ
  refine LTLTFormula.isRealizable_of_mealy (ctrl := phiTPrimeConstController) ?_
  rw [LTLTFormula.mealyRealizes_iff]
  intro env
  rw [phiTPrime, LTLTFormula.satisfies_map_lits_iff, phiTTemplate, LTLFormula.satisfies_always]
  intro t
  rw [phiBodyTemplate, LTLFormula.satisfies_and]
  constructor
  · rw [LTLFormula.satisfies_imp, LTLFormula.satisfies_atom, LTLFormula.satisfies_next,
      LTLFormula.satisfies_atom]
    intro _
    rw [ωSequence.drop_drop, ωSequence.get_drop, Nat.add_zero, phiTPrimeConstController,
      MealyMachine.const_play, phiTPrimeLits, realize_litYGt1]
    dsimp only
    omega
  · rw [LTLFormula.satisfies_imp, LTLFormula.satisfies_not, LTLFormula.satisfies_atom,
      LTLFormula.satisfies_atom]
    intro hnotlt
    rw [ωSequence.get_drop, Nat.add_zero, phiTPrimeConstController, MealyMachine.const_play]
      at hnotlt ⊢
    rw [phiTPrimeLits, realize_litXLt2] at hnotlt
    rw [phiTPrimeLits, realize_litYLeX]
    dsimp only at hnotlt ⊢
    omega

/-- Two-cell environment partitioner for `φ_T'` over `ℤ` (`main.tex:671-674`):
`e_0 ↔ x < 2`, `e_1 ↔ x ≥ 2`. -/
def partPhiTPrime (v : Unit → ℤ) : Fin 2 :=
  if v () < 2 then 0 else 1

/-- First-order environment cell formulas characterizing `partPhiTPrime`. -/
def envFormulasPhiTPrime : Fin 2 → orderedRingLang.Formula Unit
  | 0 => envCellLt2
  | 1 => envCellGe2

/-- Exact characterization of `partPhiTPrime` by `envFormulasPhiTPrime`. -/
theorem envFormulasPhiTPrime_characterizes_partPhiTPrime (v : Unit → ℤ) (k : Fin 2) :
    @FirstOrder.Language.Formula.Realize orderedRingLang ℤ (orderedRingStructure ℤ) _
      (envFormulasPhiTPrime k) v ↔ partPhiTPrime v = k := by
  by_cases hlt : v () < 2
  · have hp : partPhiTPrime v = 0 := by simp [partPhiTPrime, hlt]
    rw [hp]
    fin_cases k
    · simp [envFormulasPhiTPrime, realize_envCellLt2, hlt]
    · simp only [envFormulasPhiTPrime, realize_envCellGe2]
      exact iff_of_false (by omega) (by decide)
  · have hp : partPhiTPrime v = 1 := by simp [partPhiTPrime, hlt]
    rw [hp]
    fin_cases k
    · simp only [envFormulasPhiTPrime, realize_envCellLt2]
      exact iff_of_false hlt (by decide)
    · simp only [envFormulasPhiTPrime, realize_envCellGe2]
      exact iff_of_true (by omega) rfl

/-- Reaction table `φ^{extra}'` for `φ_T'` over `ℤ` (`main.tex:659-668`):
`e_0 ↦ {c_1, c_2}`, `e_1 ↦ {c_4, c_5, c_6}`. -/
def allowedPhiTPrime : Fin 2 → List (Fin 3 → Bool)
  | 0 => [choiceC1, choiceC2]
  | 1 => [choiceC4, choiceC5, choiceC6]

/-- Soundness of the Boolean abstraction `(partPhiTPrime, allowedPhiTPrime)` for `φ_T'` over `ℤ`
(`main.tex:653-674`). -/
theorem isSoundAbstraction_phiTPrime_int :
    IsSoundAbstraction
      (fun i (v w : Unit → ℤ) ↦
        @FirstOrder.Language.Formula.Realize orderedRingLang ℤ (orderedRingStructure ℤ) _
          (phiTPrimeLits i) (Sum.elim v w))
      partPhiTPrime allowedPhiTPrime := by
  rw [isSoundAbstraction_iff]
  intro v c hc
  rw [isSatisfiableChoice_iff]
  by_cases hlt : v () < 2
  · have hp : partPhiTPrime v = 0 := by simp [partPhiTPrime, hlt]
    rw [hp, allowedPhiTPrime] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · refine ⟨fun _ ↦ 2, (choiceSatisfied_iff _ _ _ _).mpr fun i ↦ ?_⟩
      fin_cases i
      · simp [phiTPrimeLits, realize_litXLt2, choiceC1, hlt]
      · simp [phiTPrimeLits, realize_litYGt1, choiceC1]
      · simp only [phiTPrimeLits, realize_litYLeX, choiceC1]
        exact iff_of_false (by omega) (by decide)
    · refine ⟨fun _ ↦ v (), (choiceSatisfied_iff _ _ _ _).mpr fun i ↦ ?_⟩
      fin_cases i
      · simp [phiTPrimeLits, realize_litXLt2, choiceC2, hlt]
      · simp only [phiTPrimeLits, realize_litYGt1, choiceC2]
        exact iff_of_false (by omega) (by decide)
      · simp [phiTPrimeLits, realize_litYLeX, choiceC2]
  · have hge : 2 ≤ v () := by omega
    have hp : partPhiTPrime v = 1 := by simp [partPhiTPrime, hlt]
    rw [hp, allowedPhiTPrime] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · refine ⟨fun _ ↦ 2, (choiceSatisfied_iff _ _ _ _).mpr fun i ↦ ?_⟩
      fin_cases i
      · simp [phiTPrimeLits, realize_litXLt2, choiceC4, hlt]
      · simp [phiTPrimeLits, realize_litYGt1, choiceC4]
      · simp [phiTPrimeLits, realize_litYLeX, choiceC4, hge]
    · refine ⟨fun _ ↦ v () + 1, (choiceSatisfied_iff _ _ _ _).mpr fun i ↦ ?_⟩
      fin_cases i
      · simp [phiTPrimeLits, realize_litXLt2, choiceC5, hlt]
      · simp only [phiTPrimeLits, realize_litYGt1, choiceC5]
        exact iff_of_true (by omega) rfl
      · simp only [phiTPrimeLits, realize_litYLeX, choiceC5]
        exact iff_of_false (by omega) (by decide)
    · refine ⟨fun _ ↦ 1, (choiceSatisfied_iff _ _ _ _).mpr fun i ↦ ?_⟩
      fin_cases i
      · simp [phiTPrimeLits, realize_litXLt2, choiceC6, hlt]
      · simp [phiTPrimeLits, realize_litYGt1, choiceC6]
      · simp only [phiTPrimeLits, realize_litYLeX, choiceC6]
        exact iff_of_true (by omega) rfl

/-- Sharpness remark on `allowedPhiTPrime` (`main.tex:663`): `choiceC3` is satisfiable at `x = 0`
(via `y = 1`) yet unsatisfiable at `x = 1`, which explains why the merged cell `e_0` (`x < 2`)
soundly restricts reactions to `{c_1, c_2}`. -/
theorem choiceC3_satisfiable_at_zero_and_unsat_at_one :
    IsSatisfiableChoice
      (fun i (v w : Unit → ℤ) ↦
        @FirstOrder.Language.Formula.Realize orderedRingLang ℤ (orderedRingStructure ℤ) _
          (phiTPrimeLits i) (Sum.elim v w)) (fun _ ↦ 0) choiceC3 ∧
    ¬IsSatisfiableChoice
      (fun i (v w : Unit → ℤ) ↦
        @FirstOrder.Language.Formula.Realize orderedRingLang ℤ (orderedRingStructure ℤ) _
          (phiTPrimeLits i) (Sum.elim v w)) (fun _ ↦ 1) choiceC3 := by
  rw [isSatisfiableChoice_iff, isSatisfiableChoice_iff]
  constructor
  · refine ⟨fun _ ↦ 1, (choiceSatisfied_iff _ _ _ _).mpr fun i ↦ ?_⟩
    fin_cases i
    · simp [phiTPrimeLits, realize_litXLt2, choiceC3]
    · simp [phiTPrimeLits, realize_litYGt1, choiceC3]
    · simp [phiTPrimeLits, realize_litYLeX, choiceC3]
  · rintro ⟨w, hw⟩
    rw [choiceSatisfied_iff] at hw
    have h1 : ¬(1 < w ()) := by
      simpa [phiTPrimeLits, realize_litYGt1, choiceC3] using hw 1
    have h2 : ¬(w () ≤ 1) := by
      simpa [phiTPrimeLits, realize_litYLeX, choiceC3] using hw 2
    omega

/-- Two-state Boolean Mealy controller for `φ_B'`: its Boolean state records whether the previous
step triggered `s_0` (requiring `s_1 = true` at the next step). On `e_0` it outputs `c_1` when
`needS1 = true` and `c_2` otherwise; on `e_1` (or illegal inputs) it outputs `c_4`. -/
def boolControllerPhiTPrime : MealyMachine Bool (Fin 2 → Bool) (Fin 3 → Bool) where
  start := false
  tr _ e := decide (e = oneHot 0)
  out needS1 e :=
    if e = oneHot 0 then
      if needS1 then choiceC1 else choiceC2
    else
      choiceC4

/-- `boolControllerPhiTPrime` realizes `booleanize phiTTemplate allowedPhiTPrime`. -/
theorem boolControllerPhiTPrime_realizes :
    boolControllerPhiTPrime.Realizes boolAtomEval
      (booleanize phiTTemplate allowedPhiTPrime) := by
  rw [MealyMachine.realizes_iff]
  intro envB
  rw [satisfies_booleanize_iff]
  constructor
  · rw [phiTTemplate, LTLFormula.map_always, LTLFormula.satisfies_always]
    intro t
    rw [phiBodyTemplate, LTLFormula.map_and, LTLFormula.satisfies_and]
    constructor
    · rw [LTLFormula.map_imp, LTLFormula.map_atom, LTLFormula.map_next, LTLFormula.map_atom,
        LTLFormula.satisfies_imp, LTLFormula.satisfies_atom, LTLFormula.satisfies_next,
        LTLFormula.satisfies_atom]
      intro hs0
      have he0 : envB t = oneHot 0 := by
        by_contra hne
        have : (boolControllerPhiTPrime.play envB t).2 0 = false := by
          simp [boolControllerPhiTPrime, hne, choiceC4]
        simp only [ωSequence.get_drop, Nat.add_zero, boolAtomEval_inr] at hs0
        rw [this] at hs0
        exact absurd hs0 (by decide)
      have hnextState : boolControllerPhiTPrime.run envB (t + 1) = true := by
        rw [Automata.DA.run_succ]
        simp [boolControllerPhiTPrime, he0]
      rw [ωSequence.drop_drop, ωSequence.get_drop, Nat.add_zero, boolAtomEval_inr,
        MealyMachine.play_snd, hnextState]
      change (if envB (t + 1) = oneHot 0 then choiceC1 else choiceC4) 1 = true
      split_ifs <;> decide
    · rw [LTLFormula.map_imp, LTLFormula.map_not, LTLFormula.map_atom, LTLFormula.map_atom,
        LTLFormula.satisfies_imp, LTLFormula.satisfies_not, LTLFormula.satisfies_atom,
        LTLFormula.satisfies_atom]
      intro hns0
      rw [ωSequence.get_drop, Nat.add_zero, boolAtomEval_inr, MealyMachine.play_snd] at hns0 ⊢
      change ¬(if envB t = oneHot 0 then
        if boolControllerPhiTPrime.run envB t then choiceC1 else choiceC2 else choiceC4) 0 =
        true at hns0
      change (if envB t = oneHot 0 then
        if boolControllerPhiTPrime.run envB t then choiceC1 else choiceC2 else choiceC4) 2 = true
      by_cases he0 : envB t = oneHot 0
      · exfalso
        cases hst : boolControllerPhiTPrime.run envB t
        · exact hns0 (by simp [he0, hst, choiceC2])
        · exact hns0 (by simp [he0, hst, choiceC1])
      · simp [he0, choiceC4]
  · intro t ⟨k, hk⟩ j hj
    have hk' : envB t = oneHot k := by simpa using hk
    have hjk : j = k := by
      have h' : oneHot k j = true := by simpa [hk'] using hj
      simpa [oneHot_apply] using h'
    subst hjk
    simp only [ωSequence.get_drop, Nat.add_zero, MealyMachine.play_snd, hk']
    fin_cases j
    · change (if oneHot (0 : Fin 2) = oneHot 0 then
        if boolControllerPhiTPrime.run envB t then choiceC1 else choiceC2 else choiceC4) ∈
        [choiceC1, choiceC2]
      cases boolControllerPhiTPrime.run envB t <;> simp
    · have hne : (oneHot (1 : Fin 2)) ≠ oneHot 0 := by
        intro h
        exact absurd (oneHot_injective h) (by decide)
      change (if oneHot (1 : Fin 2) = oneHot 0 then
        if boolControllerPhiTPrime.run envB t then choiceC1 else choiceC2 else choiceC4) ∈
        [choiceC4, choiceC5, choiceC6]
      simp [hne]

/-- Computable SMT model `provider` for `φ_T'` over `ℤ` (`main.tex:620-626, 686-714`). -/
def providerPhiTPrime :
    ModelProvider (fun i (v w : Unit → ℤ) ↦
      @FirstOrder.Language.Formula.Realize orderedRingLang ℤ (orderedRingStructure ℤ) _
        (phiTPrimeLits i) (Sum.elim v w)) where
  solve v c _ :=
    if c = choiceC1 then 2
    else if c = choiceC2 then v ()
    else if c = choiceC3 then 1
    else if c = choiceC4 then 2
    else if c = choiceC5 then v () + 1
    else if c = choiceC6 then 1
    else 0
  sound v c hsat := by
    rw [isSatisfiableChoice_iff] at hsat
    obtain ⟨w, hw⟩ := hsat
    rw [choiceSatisfied_iff] at hw ⊢
    have hw0 : v () < 2 ↔ c 0 = true := by simpa [phiTPrimeLits, realize_litXLt2] using hw 0
    have hw1 : 1 < w () ↔ c 1 = true := by simpa [phiTPrimeLits, realize_litYGt1] using hw 1
    have hw2 : w () ≤ v () ↔ c 2 = true := by simpa [phiTPrimeLits, realize_litYLeX] using hw 2
    have hc_cases : ∀ b0 b1 b2 : Bool, c 0 = b0 → c 1 = b1 → c 2 = b2 → c = ![b0, b1, b2] := by
      intro b0 b1 b2 h0 h1 h2
      funext i
      fin_cases i <;> simp [h0, h1, h2]
    cases h0 : c 0 <;> cases h1 : c 1 <;> cases h2 : c 2 <;>
      simp only [h0, h1, h2, Bool.false_eq_true, iff_false, iff_true] at hw0 hw1 hw2 <;>
      have hc := hc_cases _ _ _ h0 h1 h2 <;> subst hc
    · omega
    · intro i
      fin_cases i
      · simp [phiTPrimeLits, realize_litXLt2]; omega
      · simp [phiTPrimeLits, realize_litYGt1, choiceC6, choiceC1, choiceC2, choiceC3, choiceC4,
          choiceC5]
      · simp [phiTPrimeLits, realize_litYLeX, choiceC6, choiceC1, choiceC2, choiceC3, choiceC4,
          choiceC5]
        omega
    · intro i
      fin_cases i
      · simp [phiTPrimeLits, realize_litXLt2]; omega
      · simp [phiTPrimeLits, realize_litYGt1, choiceC5, choiceC1, choiceC2, choiceC3, choiceC4]
        omega
      · simp [phiTPrimeLits, realize_litYLeX, choiceC5, choiceC1, choiceC2, choiceC3, choiceC4]
    · intro i
      fin_cases i
      · simp [phiTPrimeLits, realize_litXLt2]; omega
      · simp [phiTPrimeLits, realize_litYGt1, choiceC4, choiceC1, choiceC2, choiceC3]
      · simp [phiTPrimeLits, realize_litYLeX, choiceC4, choiceC1, choiceC2, choiceC3]
        omega
    · intro i
      fin_cases i
      · simp [phiTPrimeLits, realize_litXLt2]; omega
      · simp [phiTPrimeLits, realize_litYGt1, choiceC3, choiceC1, choiceC2]
      · simp [phiTPrimeLits, realize_litYLeX, choiceC3, choiceC1, choiceC2]
        omega
    · intro i
      fin_cases i
      · simpa [phiTPrimeLits, realize_litXLt2] using hw0
      · simp [phiTPrimeLits, realize_litYGt1, choiceC2, choiceC1]; omega
      · simp [phiTPrimeLits, realize_litYLeX, choiceC2, choiceC1]
    · intro i
      fin_cases i
      · simpa [phiTPrimeLits, realize_litXLt2] using hw0
      · simp [phiTPrimeLits, realize_litYGt1, choiceC1]
      · simp [phiTPrimeLits, realize_litYLeX, choiceC1]; omega
    · omega

/-- Dynamically synthesized `ℤ`-controller for `φ_T'` obtained by composing
`boolControllerPhiTPrime`, `partPhiTPrime`, and `providerPhiTPrime` (`main.tex:636-714`). -/
def dynamicControllerPhiTPrime : MealyMachine Bool (Unit → ℤ) (Unit → ℤ) :=
  dynamicController boolControllerPhiTPrime partPhiTPrime providerPhiTPrime

/-- End-to-end dynamic synthesis soundness for `φ_T'` over `ℤ` (`main.tex:591-626, 653-714`). -/
theorem dynamicControllerPhiTPrime_realizes :
    @LTLTFormula.MealyRealizes orderedRingLang Unit Unit Bool ℤ (orderedRingStructure ℤ)
      dynamicControllerPhiTPrime phiTPrime :=
  @LTLTFormula.dynamicController_realizes orderedRingLang Unit Unit Bool 2 3 ℤ
    (orderedRingStructure ℤ) phiTPrimeLits phiTTemplate partPhiTPrime allowedPhiTPrime
    isSoundAbstraction_phiTPrime_int boolControllerPhiTPrime boolControllerPhiTPrime_realizes
    providerPhiTPrime

/-- At every timestep `t`, the existential first-order query `∃ y. c_t^T(v_t, y)` posed to the
`provider` during execution of `dynamicControllerPhiTPrime` is realized in `ℤ`
(`main.tex:617-618, 686-690`). -/
theorem dynamicControllerPhiTPrime_providerQuery_realize
    (env : ωSequence (Unit → ℤ)) (t : ℕ) :
    @FirstOrder.Language.Formula.Realize orderedRingLang ℤ (orderedRingStructure ℤ) _
      (providerQuery phiTPrimeLits
        (boolControllerPhiTPrime.outSeq (env.map (oneHot ∘ partPhiTPrime)) t))
      (env t) :=
  @LTLTFormula.dynamicController_providerQuery_realize orderedRingLang Unit Unit _ Bool 2 3 ℤ
    (orderedRingStructure ℤ) phiTPrimeLits phiTTemplate partPhiTPrime allowedPhiTPrime
    isSoundAbstraction_phiTPrime_int boolControllerPhiTPrime boolControllerPhiTPrime_realizes
    env t

/-- Environment input trace from Table 1 (`main.tex:702-710`) with 5-step prefix `[4, 4, 1, 0, 2]`
followed by `2`. -/
def table1EnvTrace : ωSequence (Unit → ℤ) :=
  ⟨fun t _ ↦
    match t with
    | 0 => 4
    | 1 => 4
    | 2 => 1
    | 3 => 0
    | 4 => 2
    | _ => 2⟩

/-- Exact 5-step dynamic execution verification matching Table 1 (`main.tex:697-714`) verbatim:
* Step 1 (`t = 0`): `x = 4`, partition `e_1` (`1`), choice `c_4`, output `y = 2`;
* Step 2 (`t = 1`): `x = 4`, partition `e_1` (`1`), choice `c_4`, output `y = 2`;
* Step 3 (`t = 2`): `x = 1`, partition `e_0` (`0`), choice `c_2`, output `y = 1`;
* Step 4 (`t = 3`): `x = 0`, partition `e_0` (`0`), choice `c_1`, output `y = 2`;
* Step 5 (`t = 4`): `x = 2`, partition `e_1` (`1`), choice `c_4`, output `y = 2`. -/
theorem table1_execution_trace :
    let envB := table1EnvTrace.map (oneHot ∘ partPhiTPrime)
    (partPhiTPrime (table1EnvTrace 0) = 1 ∧
      boolControllerPhiTPrime.outSeq envB 0 = choiceC4 ∧
      dynamicControllerPhiTPrime.outSeq table1EnvTrace 0 () = 2) ∧
    (partPhiTPrime (table1EnvTrace 1) = 1 ∧
      boolControllerPhiTPrime.outSeq envB 1 = choiceC4 ∧
      dynamicControllerPhiTPrime.outSeq table1EnvTrace 1 () = 2) ∧
    (partPhiTPrime (table1EnvTrace 2) = 0 ∧
      boolControllerPhiTPrime.outSeq envB 2 = choiceC2 ∧
      dynamicControllerPhiTPrime.outSeq table1EnvTrace 2 () = 1) ∧
    (partPhiTPrime (table1EnvTrace 3) = 0 ∧
      boolControllerPhiTPrime.outSeq envB 3 = choiceC1 ∧
      dynamicControllerPhiTPrime.outSeq table1EnvTrace 3 () = 2) ∧
    (partPhiTPrime (table1EnvTrace 4) = 1 ∧
      boolControllerPhiTPrime.outSeq envB 4 = choiceC4 ∧
      dynamicControllerPhiTPrime.outSeq table1EnvTrace 4 () = 2) := by
  dsimp only
  have hp0 : partPhiTPrime (table1EnvTrace 0) = 1 := by decide
  have hp1 : partPhiTPrime (table1EnvTrace 1) = 1 := by decide
  have hp2 : partPhiTPrime (table1EnvTrace 2) = 0 := by decide
  have hp3 : partPhiTPrime (table1EnvTrace 3) = 0 := by decide
  have hp4 : partPhiTPrime (table1EnvTrace 4) = 1 := by decide
  have hne10 : (oneHot (1 : Fin 2)) ≠ oneHot 0 := by
    intro h
    exact absurd (oneHot_injective h) (by decide)
  let envB := table1EnvTrace.map (oneHot ∘ partPhiTPrime)
  have hr0 : boolControllerPhiTPrime.run envB 0 = false := rfl
  have hr1 : boolControllerPhiTPrime.run envB 1 = false := by
    rw [Automata.DA.run_succ]
    simp [boolControllerPhiTPrime, envB, hp0, hne10]
  have hr2 : boolControllerPhiTPrime.run envB 2 = false := by
    rw [Automata.DA.run_succ]
    simp [boolControllerPhiTPrime, envB, hp1, hne10]
  have hr3 : boolControllerPhiTPrime.run envB 3 = true := by
    rw [Automata.DA.run_succ]
    simp [boolControllerPhiTPrime, envB, hp2]
  have hr4 : boolControllerPhiTPrime.run envB 4 = true := by
    rw [Automata.DA.run_succ]
    simp [boolControllerPhiTPrime, envB, hp3]
  have hc0 : boolControllerPhiTPrime.outSeq envB 0 = choiceC4 := by
    rw [MealyMachine.outSeq_apply, hr0]
    simp [boolControllerPhiTPrime, envB, hp0, hne10]
  have hc1 : boolControllerPhiTPrime.outSeq envB 1 = choiceC4 := by
    rw [MealyMachine.outSeq_apply, hr1]
    simp [boolControllerPhiTPrime, envB, hp1, hne10]
  have hc2 : boolControllerPhiTPrime.outSeq envB 2 = choiceC2 := by
    rw [MealyMachine.outSeq_apply, hr2]
    simp [boolControllerPhiTPrime, envB, hp2]
  have hc3 : boolControllerPhiTPrime.outSeq envB 3 = choiceC1 := by
    rw [MealyMachine.outSeq_apply, hr3]
    simp [boolControllerPhiTPrime, envB, hp3]
  have hc4 : boolControllerPhiTPrime.outSeq envB 4 = choiceC4 := by
    rw [MealyMachine.outSeq_apply, hr4]
    simp [boolControllerPhiTPrime, envB, hp4, hne10]
  have hy0 : dynamicControllerPhiTPrime.outSeq table1EnvTrace 0 () = 2 := by
    rw [dynamicControllerPhiTPrime, dynamicController_outSeq_apply]
    change providerPhiTPrime.solve (table1EnvTrace 0) (boolControllerPhiTPrime.outSeq envB 0) () = 2
    rw [hc0]
    decide
  have hy1 : dynamicControllerPhiTPrime.outSeq table1EnvTrace 1 () = 2 := by
    rw [dynamicControllerPhiTPrime, dynamicController_outSeq_apply]
    change providerPhiTPrime.solve (table1EnvTrace 1) (boolControllerPhiTPrime.outSeq envB 1) () = 2
    rw [hc1]
    decide
  have hy2 : dynamicControllerPhiTPrime.outSeq table1EnvTrace 2 () = 1 := by
    rw [dynamicControllerPhiTPrime, dynamicController_outSeq_apply]
    change providerPhiTPrime.solve (table1EnvTrace 2) (boolControllerPhiTPrime.outSeq envB 2) () = 1
    rw [hc2]
    decide
  have hy3 : dynamicControllerPhiTPrime.outSeq table1EnvTrace 3 () = 2 := by
    rw [dynamicControllerPhiTPrime, dynamicController_outSeq_apply]
    change providerPhiTPrime.solve (table1EnvTrace 3) (boolControllerPhiTPrime.outSeq envB 3) () = 2
    rw [hc3]
    decide
  have hy4 : dynamicControllerPhiTPrime.outSeq table1EnvTrace 4 () = 2 := by
    rw [dynamicControllerPhiTPrime, dynamicController_outSeq_apply]
    change providerPhiTPrime.solve (table1EnvTrace 4) (boolControllerPhiTPrime.outSeq envB 4) () = 2
    rw [hc4]
    decide
  exact ⟨⟨hp0, hc0, hy0⟩, ⟨hp1, hc1, hy1⟩, ⟨hp2, hc2, hy2⟩, ⟨hp3, hc3, hy3⟩, ⟨hp4, hc4, hy4⟩⟩

/-- Unconditional non-degenerate joint-hypothesis witness confirming that all hypotheses of
`LTLTFormula.dynamicController_realizes`, `realizable_iff_booleanize_realizable`, and
`isSoundAbstraction_iff_forall_reactionCheck` are simultaneously inhabited on the infinite
first-order structure `ℤ` in `orderedRingLang`. -/
theorem dynamicSynthesis_joint_nonvacuity :
    Infinite ℤ ∧
    IsSoundAbstraction
      (fun i (v w : Unit → ℤ) ↦
        @FirstOrder.Language.Formula.Realize orderedRingLang ℤ (orderedRingStructure ℤ) _
          (phiTPrimeLits i) (Sum.elim v w))
      partPhiTPrime allowedPhiTPrime ∧
    boolControllerPhiTPrime.Realizes boolAtomEval
      (booleanize phiTTemplate allowedPhiTPrime) ∧
    (∀ (k : Fin 2) (c : Fin 3 → Bool), c ∈ allowedPhiTPrime k →
      @FirstOrder.Language.Sentence.Realize orderedRingLang ℤ (orderedRingStructure ℤ)
        (reactionCheckSentence (envFormulasPhiTPrime k) phiTPrimeLits c)) ∧
    Function.Surjective partPhiT ∧
    IsExactAbstraction
      (fun i (v w : Unit → ℤ) ↦
        @FirstOrder.Language.Formula.Realize orderedRingLang ℤ (orderedRingStructure ℤ) _
          (phiTLits i) (Sum.elim v w))
      partPhiT allowedPhiT := by
  let _ : orderedRingLang.Structure ℤ := orderedRingStructure ℤ
  refine ⟨inferInstance, isSoundAbstraction_phiTPrime_int, boolControllerPhiTPrime_realizes, ?_,
    partPhiT_surjective, isExactAbstraction_phiT_int⟩
  exact (isSoundAbstraction_iff_forall_reactionCheck envFormulasPhiTPrime phiTPrimeLits
    partPhiTPrime envFormulasPhiTPrime_characterizes_partPhiTPrime allowedPhiTPrime).mp
    isSoundAbstraction_phiTPrime_int

end ModifiedRunningExamplePhiTPrime

end Papers.arxiv_2310_07904
