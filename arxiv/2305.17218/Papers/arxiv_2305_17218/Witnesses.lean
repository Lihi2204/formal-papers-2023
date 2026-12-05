module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucius Gregory Meredith, Ben Goertzel,
   Jonathan Warrell, Adam Vandervorst, "Meta-MeTTa: an operational semantics for MeTTa",
   arXiv:2305.17218, https://arxiv.org/abs/2305.17218. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17218.MeTTaToRho
public import Papers.arxiv_2305_17218.ResourceBoundedCounterexamples
import Mathlib.Data.Finset.Union
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.MapFold

/-!
# Concrete Intended-Domain Witnesses and Non-Vacuity Checks

This module provides non-degenerate concrete witnesses on intended-domain objects exercising
every major component of our formalization of `arXiv:2305.17218`:

- First-order Robinson unification and multi-step MeTTa evaluation (`Query` with genuine variable
  substitution → `NumAdd2` builtin arithmetic emitting to `o`), plus `Transform`, `AddAtom1`,
  `RemAtom1`, `Output`, `BoolAdd1`, `BoolMult1`, `NumAdd1`, and `StrAdd1`.
- Non-degenerate positive and negative instantiations of **Theorem 1** (`metta2rho_correctness`) on
  distinct actively reducing MeTTa states and distinct non-bisimilar states.
- Multi-step resource-bounded MeTTa execution over `EO = ℤ` with exact effort-object deduction
  (`10 → 9 → 8`) and a concrete budget-exhaustion deadlock witness (`1 + 0 - 1 = 0 ≯ 0`).
- Non-degenerate positive and negative instantiations of **Theorem 2**
  (`resource_bounded_metta2rho_correctness` and `resource_bounded_metta2rho_correctness_with_eos`),
  including a separation witness between `i, w, o` barbs and `i, w, o, c` barbs.

## Main results

- `metta_multistep_unification_trace`: multi-step `Query → NumAdd2` and `Output` witness.
- `metta_core_and_builtin_witnesses`: `Transform`, `AddAtom1`, `RemAtom1`, and builtin steps.
- `thm1_bisimilar_distinct_states_witness`, `thm1_non_bisimilar_states_witness`.
- `rb_multistep_and_budget_exhaustion_witness`.
- `thm2_bisimilar_distinct_states_witness`, `thm2_non_bisimilar_states_witness`,
  `thm2_eos_barbs_witness_and_separation`.
-/

public section

namespace Papers.arxiv_2305_17218

private theorem int64_50_ne_42 : (50 : Int64) ≠ 42 := by decide

private theorem str_a_ne_str_b : Term.str "a" ≠ Term.str "b" := fun h ↦ by
  injection h with h1; injection h1 with h2; injection h2 with h3
  exact (by decide : "a" ≠ "b") h3

private theorem not_mettaStep_empty_iw {S S' : MeTTaState}
    (hi : S.i = 0) (hw : S.w = 0) (hst : MeTTaStep S S') : False := by
  rcases (mettaStep_iff_exists_enabledAction S S').mp hst with ⟨act, hact, _⟩
  have hacc := hact.accounting.1
  cases hreg : act.trigReg with
  | inReg =>
      rw [hreg, hi] at hacc
      have hc := congrArg Multiset.card hacc.1; simp at hc
  | workReg =>
      rw [hreg, hw] at hacc
      rcases hacc.2 with ⟨wRem, hwEq, _⟩
      have hc := congrArg Multiset.card hwEq; simp at hc

private theorem not_rbStep_empty_iw {Key KeyHash EO : Type*} [AddCommGroup EO] [LT EO]
    {cs : CostSpec Key KeyHash EO} {S S' : RBState Key KeyHash EO} {c : EO}
    (hi : S.i = 0) (hw : S.w = 0) (hst : RBStep cs S c S') : False := by
  rcases (rbStep_iff_exists_enabledRBAction cs S S').mp ⟨c, hst⟩ with ⟨act, hact, _⟩
  have hacc := hact.accounting.1
  cases hreg : act.trigReg with
  | inReg =>
      rw [hreg, hi] at hacc
      have hc := congrArg Multiset.card hacc.1; simp at hc
  | workReg =>
      rw [hreg, hw] at hacc
      rcases hacc.2 with ⟨wRem, hwEq, _⟩
      have hc := congrArg Multiset.card hwEq; simp at hc

/-- Concrete multi-step MeTTa trace exercising genuine Robinson unification (`$x ↦ 42`),
builtin workspace arithmetic (`NumAdd2`: `(+ 42 8) ↦ 50` directly to `o`), and insensitivity-guarded
`Output` (`50 → o`). -/
theorem metta_multistep_unification_trace :
    let rule := Term.eqTerm (.int64 42) (.addTerm (.var "x") (.int64 8))
    let S₀ : MeTTaState := ⟨{.var "x"}, {rule}, 0, 0⟩
    let S₁ : MeTTaState := ⟨0, {rule}, {.addTerm (.int64 42) (.int64 8)}, 0⟩
    let S₂ : MeTTaState := ⟨0, {rule}, 0, {.int64 50}⟩
    unify (.var "x") (.int64 42) = some [("x", .int64 42)] ∧
      MeTTaStep S₀ S₁ ∧
      MeTTaStep S₁ S₂ ∧
      MeTTaStep ⟨0, {rule}, {.int64 50}, 0⟩ S₂ := by
  intro rule S₀ S₁ S₂
  have hun : unify (.var "x") (.int64 42) = some [("x", .int64 42)] :=
    unify_var_left (by intro h; cases h) (by simp)
  have hins : insensitive (.int64 50) {rule} := by
    intro t₁ u₁ hmem
    simp only [rule, Multiset.mem_singleton, Term.eqTerm_inj] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact unify_int64_ne int64_50_ne_42
  refine ⟨hun, ?_, ?_, ?_⟩
  · simpa [S₀, S₁, rule] using
      MeTTaStep.query .hole (.var "x") 0 [(.int64 42, .addTerm (.var "x") (.int64 8),
        [("x", .int64 42)])] 0 0 0 (by simp)
        (by
          intro m hm; simp only [List.mem_singleton] at hm; subst hm
          exact hun)
        (insensitive_zero (.var "x"))
  · simpa [S₁, S₂] using MeTTaStep.numAdd2_int64 42 8 0 {rule} 0 0
  · simpa [S₂, rule] using MeTTaStep.output (.int64 50) 0 {rule} 0 0 hins

/-- Concrete single-step witnesses for `Transform`, `AddAtom1`, `RemAtom1`, `BoolAdd1`,
`BoolMult1`, `NumAdd1`, and `StrAdd1`. -/
theorem metta_core_and_builtin_witnesses :
    MeTTaStep
      ⟨{.transformTerm (.var "x") (.list [.str "wrap", .var "x"])}, {.int64 7}, 0, 0⟩
      ⟨0, {.int64 7}, {.list [.str "wrap", .int64 7]}, 0⟩ ∧
    MeTTaStep
      ⟨{.addAtomTerm (.str "fact")}, 0, 0, 0⟩
      ⟨0, {.str "fact"}, 0, {.unit}⟩ ∧
    MeTTaStep
      ⟨{.remAtomTerm (.str "fact")}, {.str "fact"}, 0, 0⟩
      ⟨0, 0, 0, {.unit}⟩ ∧
    MeTTaStep
      ⟨{.addTerm (.bool true) (.bool false)}, 0, 0, 0⟩
      ⟨0, 0, 0, {.bool true}⟩ ∧
    MeTTaStep
      ⟨{.mulTerm (.bool true) (.bool false)}, 0, 0, 0⟩
      ⟨0, 0, 0, {.bool false}⟩ ∧
    MeTTaStep
      ⟨{.addTerm (.int64 10) (.int64 32)}, 0, 0, 0⟩
      ⟨0, 0, 0, {.int64 42}⟩ ∧
    MeTTaStep
      ⟨{.addTerm (.str "Meta-") (.str "MeTTa")}, 0, 0, 0⟩
      ⟨0, 0, 0, {.str "Meta-MeTTa"}⟩ := by
  have hun : unify (.var "x") (.int64 7) = some [("x", .int64 7)] :=
    unify_var_left (by intro h; cases h) (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using
      MeTTaStep.transform (.var "x") (.list [.str "wrap", .var "x"]) 0
        [(.hole, .int64 7, [("x", .int64 7)])] 0 0 0 (by simp)
        (by
          intro m hm; simp only [List.mem_singleton] at hm; subst hm
          exact hun)
        (insensitive_zero (.var "x"))
  · simpa using MeTTaStep.addAtom1 (.str "fact") 0 0 0 0
  · simpa using MeTTaStep.remAtom1 (.str "fact") 0 0 0 0
  · simpa using MeTTaStep.boolAdd1 true false 0 0 0 0
  · simpa using MeTTaStep.boolMult1 true false 0 0 0 0
  · simpa using MeTTaStep.numAdd1_int64 10 32 0 0 0 0
  · simpa using MeTTaStep.strAdd1 "Meta-" "MeTTa" 0 0 0 0

/-- Positive intended-domain witness for **Theorem 1** (`metta2rho_correctness`): two distinct
actively reducing MeTTa states `S₁ ≠ S₂` that are weakly barbed bisimilar, together with the
induced bisimilarity of their ρ-calculus compilations `⟦S₁⟧_M ≈̇ ⟦S₂⟧_M`. -/
theorem thm1_bisimilar_distinct_states_witness :
    let S₁ : MeTTaState := ⟨{.addAtomTerm (.str "a")}, 0, 0, 0⟩
    let S₂ : MeTTaState := ⟨{.addAtomTerm (.str "a")}, 0, 0, {.unit}⟩
    S₁ ≠ S₂ ∧
      HomWeakBarbedBisimilar mettaBarbedSystem S₁ S₂ ∧
      HomWeakBarbedBisimilar mettaRhoBarbedSystem (compileMeTTa S₁) (compileMeTTa S₂) := by
  intro S₁ S₂
  have hne : S₁ ≠ S₂ := by
    intro h
    have ho := congrArg MeTTaState.o h
    have hc := congrArg Multiset.card ho
    simp [S₁, S₂] at hc
  have hbisim : HomWeakBarbedBisimilar mettaBarbedSystem S₁ S₂ :=
    literal_addAtom1_omits_output_refutes_thm1.1
  exact ⟨hne, hbisim, (metta2rho_correctness S₁ S₂).mp hbisim⟩

/-- Negative intended-domain witness for **Theorem 1** (`metta2rho_correctness`): two distinct
MeTTa states with incompatible output barbs are neither MeTTa-bisimilar nor ρ-calculus-bisimilar.
-/
theorem thm1_non_bisimilar_states_witness :
    let S₁ : MeTTaState := ⟨0, 0, 0, {.str "a"}⟩
    let S₂ : MeTTaState := ⟨0, 0, 0, {.str "b"}⟩
    ¬ HomWeakBarbedBisimilar mettaBarbedSystem S₁ S₂ ∧
      ¬ HomWeakBarbedBisimilar mettaRhoBarbedSystem (compileMeTTa S₁) (compileMeTTa S₂) := by
  intro S₁ S₂
  have hnot : ¬ HomWeakBarbedBisimilar mettaBarbedSystem S₁ S₂ := by
    rintro ⟨R, hR12, hbisim⟩
    have hbarb1 : mettaBarbedSystem.barb S₁ (.outReg (.str "a")) := by
      simp [S₁]
    rcases hbisim.barb_fwd hR12 (.outReg (.str "a")) hbarb1 with ⟨T, hws, hbarbT⟩
    have hT : T = S₂ := by
      clear hbarbT
      induction hws with
      | refl => rfl
      | tail _ hst ih =>
          subst ih
          exact False.elim (not_mettaStep_empty_iw rfl rfl hst)
    subst hT
    simp only [mettaBarbedSystem_barb_iff, mettaBarb_outReg, S₂,
      Multiset.mem_singleton] at hbarbT
    exact str_a_ne_str_b hbarbT
  exact ⟨hnot, fun h ↦ hnot ((metta2rho_correctness S₁ S₂).mpr h)⟩

/-- Concrete multi-step resource-bounded execution over `EO = ℤ` (`unitCostSpec`) with exact
effort-object deduction `10 → 9 → 8`, paired with a budget-exhaustion deadlock witness where
`balance = 1` and `cost = 1` leaves `1 + 0 - 1 = 0 ≯ 0`, blocking every `RBStep`. -/
theorem rb_multistep_and_budget_exhaustion_witness :
    let a := Term.str "a"
    let b := Term.str "b"
    let eqAB := Term.eqTerm a b
    let S₀ : RBState String String ℤ :=
      ⟨{.signed a "alice" (some 0)}, {.unsigned eqAB}, 0, 0, {("alice", 10)}⟩
    let S₁ : RBState String String ℤ :=
      ⟨0, {.unsigned eqAB}, {.signed b "alice" none}, 0, {("alice", 9)}⟩
    let S₂ : RBState String String ℤ :=
      ⟨0, {.unsigned eqAB}, 0, {.unsigned b}, {("alice", 8)}⟩
    let S_broke : RBState String String ℤ :=
      ⟨{.signed a "alice" (some 0)}, {.unsigned eqAB}, 0, 0, {("alice", 1)}⟩
    RBStep unitCostSpec S₀ 1 S₁ ∧
      RBStep unitCostSpec S₁ 1 S₂ ∧
      ¬ ∃ c T, RBStep unitCostSpec S_broke c T := by
  intro a b eqAB S₀ S₁ S₂ S_broke
  have hinsB : rbInsensitive (Key := String) (EO := ℤ) b {.unsigned eqAB} := by
    intro t₁ u₁ hmem
    simp only [Multiset.map_singleton, RBItem.term_unsigned, Multiset.mem_singleton, eqAB,
      Term.eqTerm_inj] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact unify_str_ne (by decide)
  refine ⟨?_, ?_, ?_⟩
  · simpa [S₀, S₁, a, b, eqAB] using
      RBStep.query (cs := unitCostSpec) .hole a "alice" 0 10 0
        [(.unsigned eqAB, a, b, [])] 0 0 0 0 (by simp)
        (by
          intro m hm; simp only [List.mem_singleton] at hm; subst hm
          exact ⟨rfl, by rw [show a = Term.atom (.ground (.str "a")) from rfl, unify_self]⟩)
        (rbInsensitive_zero a) (by simp)
  · simpa [S₁, S₂, b, eqAB] using
      RBStep.output (cs := unitCostSpec) b "alice" 9 0 {.unsigned eqAB} 0 0 0 hinsB
        (by simp)
  · rintro ⟨c, T, hst⟩
    generalize hS : S_broke = S' at hst
    cases hst with
    | query K t' p e e' iRem ms kRem w o eosRem hne _ _ hpos =>
        have ⟨hiEq, hkEq, _, _, heosEq⟩ := RBState.mk.inj hS
        have hi0 : iRem = 0 := Multiset.card_eq_zero.mp (by
          have hc := congrArg Multiset.card hiEq
          simp only [Multiset.card_add, Multiset.card_singleton] at hc; omega)
        have heos0 : eosRem = 0 := Multiset.card_eq_zero.mp (by
          have hc := congrArg Multiset.card heosEq
          simp only [Multiset.card_add, Multiset.card_singleton] at hc; omega)
        subst hi0 heos0
        rw [add_zero, Multiset.singleton_inj] at hiEq heosEq
        simp only [RBItem.signed.injEq, Option.some.injEq] at hiEq
        simp only [Prod.mk.injEq] at heosEq
        rcases hiEq with ⟨_, rfl, rfl⟩
        rcases heosEq with ⟨_, rfl⟩
        cases ms with
        | nil => exact hne rfl
        | cons m rest =>
            have hkCard := congrArg Multiset.card hkEq
            simp only [Multiset.card_add, Multiset.coe_card, List.length_map, List.length_cons,
              Multiset.card_singleton] at hkCard
            have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst hrest
            simp at hpos
    | chain _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        have ⟨_, _, hwEq, _, _⟩ := RBState.mk.inj hS
        have hc := congrArg Multiset.card hwEq; simp at hc
    | transform _ _ _ _ _ iRem _ _ _ _ _ _ _ _ _ =>
        have ⟨hiEq, _, _, _, _⟩ := RBState.mk.inj hS
        have hi0 : iRem = 0 := Multiset.card_eq_zero.mp (by
          have hc := congrArg Multiset.card hiEq
          simp only [Multiset.card_add, Multiset.card_singleton] at hc; omega)
        subst hi0; rw [add_zero, Multiset.singleton_inj] at hiEq
        simp [a] at hiEq
    | addAtom1 _ _ _ _ iRem _ _ _ _ _ =>
        have ⟨hiEq, _, _, _, _⟩ := RBState.mk.inj hS
        have hi0 : iRem = 0 := Multiset.card_eq_zero.mp (by
          have hc := congrArg Multiset.card hiEq
          simp only [Multiset.card_add, Multiset.card_singleton] at hc; omega)
        subst hi0; rw [add_zero, Multiset.singleton_inj] at hiEq
        simp [a] at hiEq
    | addAtom2 t p _ _ _ _ =>
        have ⟨_, hkEq, _, _, _⟩ := RBState.mk.inj hS
        have hmem : RBItem.signed (Term.addAtomTerm t) p none ∈
            ({.unsigned eqAB} : Multiset (RBItem String ℤ)) := by
          rw [hkEq]; simp
        simp at hmem
    | remAtom1 _ _ _ _ _ iRem _ _ _ _ _ _ =>
        have ⟨hiEq, _, _, _, _⟩ := RBState.mk.inj hS
        have hi0 : iRem = 0 := Multiset.card_eq_zero.mp (by
          have hc := congrArg Multiset.card hiEq
          simp only [Multiset.card_add, Multiset.card_singleton] at hc; omega)
        subst hi0; rw [add_zero, Multiset.singleton_inj] at hiEq
        simp [a] at hiEq
    | remAtom2 t _ p _ _ _ _ _ =>
        have ⟨_, hkEq, _, _, _⟩ := RBState.mk.inj hS
        have hmem : RBItem.signed (Term.remAtomTerm t) p none ∈
            ({.unsigned eqAB} : Multiset (RBItem String ℤ)) := by
          rw [hkEq]; simp
        simp at hmem
    | output _ _ _ _ _ _ _ _ _ _ =>
        have ⟨_, _, hwEq, _, _⟩ := RBState.mk.inj hS
        have hc := congrArg Multiset.card hwEq; simp at hc
    | builtinIn expr _ _ _ _ _ iRem _ _ _ _ heval _ =>
        have ⟨hiEq, _, _, _, _⟩ := RBState.mk.inj hS
        have hi0 : iRem = 0 := Multiset.card_eq_zero.mp (by
          have hc := congrArg Multiset.card hiEq
          simp only [Multiset.card_add, Multiset.card_singleton] at hc; omega)
        subst hi0; rw [add_zero, Multiset.singleton_inj] at hiEq
        simp only [RBItem.signed.injEq] at hiEq
        rw [← hiEq.1] at heval
        simp [a] at heval
    | builtinWork _ _ _ _ _ _ _ _ _ _ _ _ =>
        have ⟨_, _, hwEq, _, _⟩ := RBState.mk.inj hS
        have hc := congrArg Multiset.card hwEq; simp at hc

/-- Positive intended-domain witness for **Theorem 2** (`resource_bounded_metta2rho_correctness`):
two distinct actively reducing resource-bounded MeTTa states `S₁ ≠ S₂` that are weakly barbed
bisimilar (`i, w, o` barbs), together with the induced bisimilarity of their rholang compilations.
-/
theorem thm2_bisimilar_distinct_states_witness :
    let a := Term.str "a"
    let b := Term.str "b"
    let eqAB := Term.eqTerm a b
    let S₁ : RBState String String ℤ :=
      ⟨{.signed a "alice" (some 0)}, {.unsigned eqAB}, 0, 0, {("alice", 10)}⟩
    let S₂ : RBState String String ℤ :=
      ⟨{.signed a "alice" (some 0)}, {.unsigned eqAB}, 0, {.unsigned b}, {("alice", 10)}⟩
    S₁ ≠ S₂ ∧
      HomWeakBarbedBisimilar (rbBarbedSystem unitCostSpec) S₁ S₂ ∧
      HomWeakBarbedBisimilar (rbRhoBarbedSystem unitCostSpec)
        (compileRBMeTTa S₁) (compileRBMeTTa S₂) := by
  intro a b eqAB S₁ S₂
  have hne : S₁ ≠ S₂ := by
    intro h
    have ho := congrArg RBState.o h
    have hc := congrArg Multiset.card ho
    simp [S₁, S₂] at hc
  have hbisim : HomWeakBarbedBisimilar (rbBarbedSystem unitCostSpec) S₁ S₂ :=
    literal_rb_no_balance_writeback_refutes_thm2.1
  exact ⟨hne, hbisim, (resource_bounded_metta2rho_correctness unitCostSpec S₁ S₂).mp hbisim⟩

/-- Negative intended-domain witness for **Theorem 2** (`resource_bounded_metta2rho_correctness`):
two distinct resource-bounded states with incompatible output barbs are neither source-bisimilar
nor rholang-bisimilar. -/
theorem thm2_non_bisimilar_states_witness :
    let S₁ : RBState String String ℤ := ⟨0, 0, 0, {.unsigned (.str "a")}, {("alice", 10)}⟩
    let S₂ : RBState String String ℤ := ⟨0, 0, 0, {.unsigned (.str "b")}, {("alice", 10)}⟩
    ¬ HomWeakBarbedBisimilar (rbBarbedSystem unitCostSpec) S₁ S₂ ∧
      ¬ HomWeakBarbedBisimilar (rbRhoBarbedSystem unitCostSpec)
          (compileRBMeTTa S₁) (compileRBMeTTa S₂) := by
  intro S₁ S₂
  have hnot : ¬ HomWeakBarbedBisimilar (rbBarbedSystem unitCostSpec) S₁ S₂ := by
    rintro ⟨R, hR12, hbisim⟩
    have hbarb1 : (rbBarbedSystem unitCostSpec).barb S₁ (.outReg (.unsigned (.str "a"))) := by
      simp [S₁]
    rcases hbisim.barb_fwd hR12 (.outReg (.unsigned (.str "a"))) hbarb1 with ⟨T, hws, hbarbT⟩
    have hT : T = S₂ := by
      clear hbarbT
      induction hws with
      | refl => rfl
      | tail _ hst ih =>
          subst ih
          rcases hst with ⟨c, hc⟩
          exact False.elim (not_rbStep_empty_iw rfl rfl hc)
    subst hT
    simp only [rbBarbedSystem_barb_iff, rbBarb_outReg, S₂, Multiset.mem_singleton,
      RBItem.unsigned.injEq] at hbarbT
    exact str_a_ne_str_b hbarbT
  exact ⟨hnot, fun h ↦ hnot ((resource_bounded_metta2rho_correctness unitCostSpec S₁ S₂).mpr h)⟩

/-- Witness for `resource_bounded_metta2rho_correctness_with_eos` (`i, w, o, c` barbs) plus a
separation between `RBBarb` (`i, w, o`) and `RBFullBarb` (`i, w, o, c`):
1. Two states `T₁ ≠ T₂` differing only in their unobserved knowledge base `k` are bisimilar under
   `rbFullBarbedSystem` (and hence their rholang compilations are bisimilar under
   `rbFullRhoBarbedSystem`).
2. Two deadlocked states `U₁, U₂` differing only in their `eos` ledger balance (`10` vs `5`) are
   bisimilar under `rbBarbedSystem` (`i, w, o`), yet NOT bisimilar under `rbFullBarbedSystem` (and
   hence NOT bisimilar under `rbFullRhoBarbedSystem`). -/
theorem thm2_eos_barbs_witness_and_separation :
    let T₁ : RBState String String ℤ :=
      ⟨0, {.unsigned (.str "kb")}, 0, {.unsigned (.str "a")}, {("alice", 10)}⟩
    let T₂ : RBState String String ℤ :=
      ⟨0, 0, 0, {.unsigned (.str "a")}, {("alice", 10)}⟩
    let U₁ : RBState String String ℤ := ⟨0, 0, 0, {.unsigned (.str "a")}, {("alice", 10)}⟩
    let U₂ : RBState String String ℤ := ⟨0, 0, 0, {.unsigned (.str "a")}, {("alice", 5)}⟩
    (T₁ ≠ T₂ ∧
      HomWeakBarbedBisimilar (rbFullBarbedSystem unitCostSpec) T₁ T₂ ∧
      HomWeakBarbedBisimilar (rbFullRhoBarbedSystem unitCostSpec)
        (compileRBMeTTa T₁) (compileRBMeTTa T₂)) ∧
    (HomWeakBarbedBisimilar (rbBarbedSystem unitCostSpec) U₁ U₂ ∧
      ¬ HomWeakBarbedBisimilar (rbFullBarbedSystem unitCostSpec) U₁ U₂ ∧
      ¬ HomWeakBarbedBisimilar (rbFullRhoBarbedSystem unitCostSpec)
          (compileRBMeTTa U₁) (compileRBMeTTa U₂)) := by
  intro T₁ T₂ U₁ U₂
  have hTne : T₁ ≠ T₂ := by
    intro h
    have hk := congrArg RBState.k h
    have hc := congrArg Multiset.card hk
    simp [T₁, T₂] at hc
  have hTbisim : HomWeakBarbedBisimilar (rbFullBarbedSystem unitCostSpec) T₁ T₂ := by
    refine ⟨fun x y ↦ x = T₁ ∧ y = T₂, ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
    · intro x y ⟨hx, hy⟩ μ hμ
      rw [hx] at hμ; rw [hy]
      cases μ with
      | inReg _ | workReg _ => simp [T₁] at hμ
      | outReg _ | eosReg _ =>
          exact ⟨T₂, (rbFullBarbedSystem unitCostSpec).weakStep_refl _,
            by simpa [T₁, T₂] using hμ⟩
    · intro x y ⟨hx, hy⟩ μ hμ
      rw [hy] at hμ; rw [hx]
      cases μ with
      | inReg _ | workReg _ => simp [T₂] at hμ
      | outReg _ | eosReg _ =>
          exact ⟨T₁, (rbFullBarbedSystem unitCostSpec).weakStep_refl _,
            by simpa [T₁, T₂] using hμ⟩
    · intro x y ⟨hx, _⟩ x' ⟨c, hc⟩
      rw [hx] at hc
      exact False.elim (not_rbStep_empty_iw rfl rfl hc)
    · intro x y ⟨_, hy⟩ y' ⟨c, hc⟩
      rw [hy] at hc
      exact False.elim (not_rbStep_empty_iw rfl rfl hc)
  have hUbisim : HomWeakBarbedBisimilar (rbBarbedSystem unitCostSpec) U₁ U₂ := by
    refine ⟨fun x y ↦ x = U₁ ∧ y = U₂, ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
    · intro x y ⟨hx, hy⟩ μ hμ
      rw [hx] at hμ; rw [hy]
      cases μ with
      | inReg _ | workReg _ => simp [U₁] at hμ
      | outReg _ =>
          exact ⟨U₂, (rbBarbedSystem unitCostSpec).weakStep_refl _,
            by simpa [U₁, U₂] using hμ⟩
    · intro x y ⟨hx, hy⟩ μ hμ
      rw [hy] at hμ; rw [hx]
      cases μ with
      | inReg _ | workReg _ => simp [U₂] at hμ
      | outReg _ =>
          exact ⟨U₁, (rbBarbedSystem unitCostSpec).weakStep_refl _,
            by simpa [U₁, U₂] using hμ⟩
    · intro x y ⟨hx, _⟩ x' ⟨c, hc⟩
      rw [hx] at hc
      exact False.elim (not_rbStep_empty_iw rfl rfl hc)
    · intro x y ⟨_, hy⟩ y' ⟨c, hc⟩
      rw [hy] at hc
      exact False.elim (not_rbStep_empty_iw rfl rfl hc)
  have hUnotFull : ¬ HomWeakBarbedBisimilar (rbFullBarbedSystem unitCostSpec) U₁ U₂ := by
    rintro ⟨R, hR12, hbisim⟩
    have hbarb1 : (rbFullBarbedSystem unitCostSpec).barb U₁ (.eosReg ("alice", 10)) := by
      simp [U₁]
    rcases hbisim.barb_fwd hR12 (.eosReg ("alice", 10)) hbarb1 with ⟨T, hws, hbarbT⟩
    have hT : T = U₂ := by
      clear hbarbT
      induction hws with
      | refl => rfl
      | tail _ hst ih =>
          subst ih
          rcases hst with ⟨c, hc⟩
          exact False.elim (not_rbStep_empty_iw rfl rfl hc)
    subst hT
    simp [U₂] at hbarbT
  exact ⟨⟨hTne, hTbisim, (resource_bounded_metta2rho_correctness_with_eos unitCostSpec T₁ T₂).mp
      hTbisim⟩,
    ⟨hUbisim, hUnotFull,
      fun h ↦ hUnotFull ((resource_bounded_metta2rho_correctness_with_eos unitCostSpec U₁ U₂).mpr
        h)⟩⟩

end Papers.arxiv_2305_17218
