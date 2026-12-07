module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenny Ballou, Elena Sherman, "Minimally
   Comparing Relational Abstract Domains", arXiv:2305.16212, https://arxiv.org/abs/2305.16212,
   DOI: https://doi.org/10.1007/978-3-031-45332-8_8. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Mathlib.Data.Fintype.Fin
public import Papers.arxiv_2305_16212.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_2305_16212.Algorithm

/-!
# Complexity Analysis and Worst-Case Tightness of Algorithm 1

This module formalizes the complexity analysis of Algorithm 1 (`CommonVarSet`, Section 3.2,
`main.tex:591–598`) from Kenny Ballou and Elena Sherman, *"Minimally Comparing Relational
Abstract Domains"* (`arXiv:2305.16212`).

## Main results

- **Exact non-asymptotic bounds**:
  - `calls1_le_card_add_one` and `calls2_le_card_add_one`: each minimization operator `Δᵢ` is
    invoked at most `1 + (|U| - |fᵢ dvᵢ|) ≤ |U| + 1` times under boundedness and weak extensivity.
  - `iterations_le_two_mul_card` and `iterations_le_card_of_extensive`: exact iteration depth
    bounds `≤ 2 * |U|` (weak extensivity) and `≤ |U|` (full extensivity).
  - `totalDeltaCost_le`: total `Δ`-evaluation cost `≤ (|U| + 1) * (C₁ + C₂)`.
- **Asymptotic `O(N) · (C_{Δ₁} + C_{Δ₂})` complexity (`main.tex:591–592`)**:
  - `iterations_isBigO` and `totalDeltaCost_isBigO`, using `Cslib.CostIsBigO` from
    `CslibFrontier.Foundations.Analysis.Asymptotics.CostBound`.
- **Worst-case tightness (`main.tex:594–596`)**:
  - `altOp1`, `altOp2`, `altOp_properties`, and `altChain_exact_complexity`: an explicit family of
    Kuratowski closure operators on `Fin N` (`N ≥ 1`) for which Algorithm 1 executes **exactly**
    `N` iterations, `⌊(N + 1)/2⌋ + 1` calls to `Δ₁`, and `⌊N/2⌋ + 1` calls to `Δ₂`, achieving
    tight `Θ(N · (C_{Δ₁} + C_{Δ₂}))` worst-case cost.
-/

public section

namespace Papers.arxiv_2305_16212

/-! ### Exact iteration and `Δ`-call count bounds -/

section UpperBounds

variable {Var : Type*} [DecidableEq Var] {U : Finset Var} {f₁ f₂ : Finset Var → Finset Var}

private lemma card_lt_union_weak {A B : Finset Var} {f : Finset Var → Finset Var}
    (hf : WeaklyExtensiveOn U f) (hAU : A ⊆ U) (hnot : ¬ A ⊆ B) :
    B.card < (B ∪ f (A \ B)).card := by
  have hne : (A \ B).Nonempty := Finset.sdiff_nonempty.mpr hnot
  have hsubU : A \ B ⊆ U := Finset.sdiff_subset.trans hAU
  obtain ⟨v, hvf, hvAB⟩ := hf.exists_mem hsubU hne
  have hvB : v ∉ B := (Finset.mem_sdiff.mp hvAB).2
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset Finset.subset_union_left]
  exact ⟨v, Finset.mem_union_right B hvf, hvB⟩

/-- Per-step accounting invariant: whenever `calls1` increments, `|S₁|` strictly increases;
whenever `calls2` increments, `|S₂|` strictly increases; whenever `iterations` increments,
`|S₁| + |S₂|` strictly increases. -/
theorem runFuel_cost_invariants (hb₁ : BoundedBy U f₁) (hb₂ : BoundedBy U f₂)
    (hw₁ : WeaklyExtensiveOn U f₁) (hw₂ : WeaklyExtensiveOn U f₂)
    (dv₁ dv₂ : Finset Var) (k : ℕ) :
    let st := runFuel f₁ f₂ dv₁ dv₂ k
    st.calls1 + (f₁ dv₁).card ≤ st.s1.card + 1 ∧
      st.calls2 + (f₂ dv₂).card ≤ st.s2.card + 1 ∧
      st.iterations + (f₁ dv₁).card + (f₂ dv₂).card ≤ st.s1.card + st.s2.card ∧
      st.iterations ≤ k := by
  induction k with
  | zero =>
    simp
    omega
  | succ k ih =>
    obtain ⟨hc1, hc2, hiter, hle⟩ := ih
    obtain ⟨hs₁, hs₂⟩ := runFuel_subset_of_bounded hb₁ hb₂ dv₁ dv₂ k
    set st := runFuel f₁ f₂ dv₁ dv₂ k
    rw [runFuel_succ]
    by_cases h0 : st.s1 = st.s2
    · rw [step_of_eq h0]
      exact ⟨hc1, hc2, hiter, Nat.le_succ_of_le hle⟩
    · by_cases h1 : st.s2 ⊂ st.s1
      · rw [step_of_ssubset_left h1]
        have hnot : ¬ st.s1 ⊆ st.s2 := fun h ↦ h1.not_subset h
        have hlt2 := card_lt_union_weak hw₂ hs₁ hnot
        dsimp only
        omega
      · by_cases h2 : st.s1 ⊂ st.s2
        · rw [step_of_ssubset_right h2]
          have hnot : ¬ st.s2 ⊆ st.s1 := fun h ↦ h2.not_subset h
          have hlt1 := card_lt_union_weak hw₁ hs₂ hnot
          dsimp only
          omega
        · rw [step_of_incomp h0 h1 h2]
          have hnot1 : ¬ st.s2 ⊆ st.s1 :=
            fun h ↦ h1 (Finset.ssubset_iff_subset_ne.mpr ⟨h, Ne.symm h0⟩)
          have hnot2 : ¬ st.s1 ⊆ st.s2 :=
            fun h ↦ h2 (Finset.ssubset_iff_subset_ne.mpr ⟨h, h0⟩)
          have hlt1 := card_lt_union_weak hw₁ hs₂ hnot1
          have hlt2 := card_lt_union_weak hw₂ hs₁ hnot2
          dsimp only
          omega

/-- Exact upper bound on the number of calls to `Δ₁`:
`calls1 ≤ 1 + (|U| - |f₁ dv₁|) ≤ |U| + 1`. -/
theorem calls1_le_card_add_one (hb₁ : BoundedBy U f₁) (hb₂ : BoundedBy U f₂)
    (hw₁ : WeaklyExtensiveOn U f₁) (hw₂ : WeaklyExtensiveOn U f₂)
    (dv₁ dv₂ : Finset Var) :
    (commonVarSetState U f₁ f₂ dv₁ dv₂).calls1 ≤ 1 + (U.card - (f₁ dv₁).card) ∧
      (commonVarSetState U f₁ f₂ dv₁ dv₂).calls1 ≤ U.card + 1 := by
  rw [commonVarSetState_eq_runFuel]
  obtain ⟨hc1, _, _, _⟩ := runFuel_cost_invariants hb₁ hb₂ hw₁ hw₂ dv₁ dv₂ (2 * U.card)
  have hs1 : (runFuel f₁ f₂ dv₁ dv₂ (2 * U.card)).s1.card ≤ U.card :=
    Finset.card_le_card (runFuel_subset_of_bounded hb₁ hb₂ dv₁ dv₂ (2 * U.card)).1
  have h01 : (f₁ dv₁).card ≤ U.card := Finset.card_le_card (hb₁.subset dv₁)
  omega

/-- Exact upper bound on the number of calls to `Δ₂`:
`calls2 ≤ 1 + (|U| - |f₂ dv₂|) ≤ |U| + 1`. -/
theorem calls2_le_card_add_one (hb₁ : BoundedBy U f₁) (hb₂ : BoundedBy U f₂)
    (hw₁ : WeaklyExtensiveOn U f₁) (hw₂ : WeaklyExtensiveOn U f₂)
    (dv₁ dv₂ : Finset Var) :
    (commonVarSetState U f₁ f₂ dv₁ dv₂).calls2 ≤ 1 + (U.card - (f₂ dv₂).card) ∧
      (commonVarSetState U f₁ f₂ dv₁ dv₂).calls2 ≤ U.card + 1 := by
  rw [commonVarSetState_eq_runFuel]
  obtain ⟨_, hc2, _, _⟩ := runFuel_cost_invariants hb₁ hb₂ hw₁ hw₂ dv₁ dv₂ (2 * U.card)
  have hs2 : (runFuel f₁ f₂ dv₁ dv₂ (2 * U.card)).s2.card ≤ U.card :=
    Finset.card_le_card (runFuel_subset_of_bounded hb₁ hb₂ dv₁ dv₂ (2 * U.card)).2
  have h02 : (f₂ dv₂).card ≤ U.card := Finset.card_le_card (hb₂.subset dv₂)
  omega

/-- Iteration-depth upper bound under weak extensivity:
`iterations ≤ 2 * |U| - |f₁ dv₁| - |f₂ dv₂| ≤ 2 * |U|`. -/
theorem iterations_le_two_mul_card (hb₁ : BoundedBy U f₁) (hb₂ : BoundedBy U f₂)
    (hw₁ : WeaklyExtensiveOn U f₁) (hw₂ : WeaklyExtensiveOn U f₂)
    (dv₁ dv₂ : Finset Var) :
    (commonVarSetState U f₁ f₂ dv₁ dv₂).iterations ≤
        2 * U.card - (f₁ dv₁).card - (f₂ dv₂).card ∧
      (commonVarSetState U f₁ f₂ dv₁ dv₂).iterations ≤ 2 * U.card := by
  rw [commonVarSetState_eq_runFuel]
  obtain ⟨_, _, hiter, _⟩ := runFuel_cost_invariants hb₁ hb₂ hw₁ hw₂ dv₁ dv₂ (2 * U.card)
  obtain ⟨hs1, hs2⟩ := runFuel_subset_of_bounded hb₁ hb₂ dv₁ dv₂ (2 * U.card)
  have hc1 : (runFuel f₁ f₂ dv₁ dv₂ (2 * U.card)).s1.card ≤ U.card := Finset.card_le_card hs1
  have hc2 : (runFuel f₁ f₂ dv₁ dv₂ (2 * U.card)).s2.card ≤ U.card := Finset.card_le_card hs2
  omega

/-- Tighter iteration-depth upper bound under full extensivity (`ExtensiveOn`):
`iterations ≤ |U|`. -/
theorem iterations_le_card_of_extensive (hb₁ : BoundedBy U f₁) (hb₂ : BoundedBy U f₂)
    (he₁ : ExtensiveOn U f₁) (he₂ : ExtensiveOn U f₂) (dv₁ dv₂ : Finset Var) :
    (commonVarSetState U f₁ f₂ dv₁ dv₂).iterations ≤ U.card := by
  have heq := (terminates_in_card_of_extensive hb₁ hb₂ he₁ he₂ dv₁ dv₂).2
  rw [heq]
  exact (runFuel_cost_invariants hb₁ hb₂ he₁.weaklyExtensiveOn he₂.weaklyExtensiveOn
    dv₁ dv₂ U.card).2.2.2

/-- Non-asymptotic total `Δ`-evaluation cost bound (`main.tex:591–598`):
`calls1 * C_{Δ₁} + calls2 * C_{Δ₂} ≤ (|U| + 1) * (C_{Δ₁} + C_{Δ₂})`. -/
theorem totalDeltaCost_le (hb₁ : BoundedBy U f₁) (hb₂ : BoundedBy U f₂)
    (hw₁ : WeaklyExtensiveOn U f₁) (hw₂ : WeaklyExtensiveOn U f₂)
    (dv₁ dv₂ : Finset Var) (c₁ c₂ : ℕ) :
    totalDeltaCost c₁ c₂ (commonVarSetState U f₁ f₂ dv₁ dv₂) ≤ (U.card + 1) * (c₁ + c₂) := by
  rw [totalDeltaCost_eq]
  have h1 := (calls1_le_card_add_one hb₁ hb₂ hw₁ hw₂ dv₁ dv₂).2
  have h2 := (calls2_le_card_add_one hb₁ hb₂ hw₁ hw₂ dv₁ dv₂).2
  calc
    (commonVarSetState U f₁ f₂ dv₁ dv₂).calls1 * c₁ +
        (commonVarSetState U f₁ f₂ dv₁ dv₂).calls2 * c₂
      ≤ (U.card + 1) * c₁ + (U.card + 1) * c₂ :=
        Nat.add_le_add (Nat.mul_le_mul_right c₁ h1) (Nat.mul_le_mul_right c₂ h2)
    _ = (U.card + 1) * (c₁ + c₂) := by rw [Nat.mul_add]

/-! ### Asymptotic `O(N)` and `O(N) · (C_{Δ₁} + C_{Δ₂})` bounds via `Cslib.CostIsBigO` -/

/-- The iteration count of Algorithm 1 is `O(N)` in the number of program variables `N = |U|`. -/
theorem iterations_isBigO {ι : Type*}
    (U : ι → Finset Var) (f₁ f₂ : ι → Finset Var → Finset Var) (dv₁ dv₂ : ι → Finset Var)
    (hb₁ : ∀ i, BoundedBy (U i) (f₁ i)) (hb₂ : ∀ i, BoundedBy (U i) (f₂ i))
    (hw₁ : ∀ i, WeaklyExtensiveOn (U i) (f₁ i)) (hw₂ : ∀ i, WeaklyExtensiveOn (U i) (f₂ i)) :
    Cslib.CostIsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ)) (fun i ↦ (U i).card)
      (fun i ↦ (commonVarSetState (U i) (f₁ i) (f₂ i) (dv₁ i) (dv₂ i)).iterations) :=
  Cslib.CostIsBigO.of_le_add_mul 0 2 fun i ↦ by
    simpa using (iterations_le_two_mul_card (hb₁ i) (hb₂ i) (hw₁ i) (hw₂ i) (dv₁ i) (dv₂ i)).2

/-- Main asymptotic complexity theorem (`main.tex:591–592`): when per-instance call costs
`c₁ i, c₂ i` are bounded by monotone functions `C₁ N, C₂ N` of `N = |Uᵢ|`, the total
`Δ`-evaluation cost of Algorithm 1 is `O(N) · (C₁(N) + C₂(N))`, formalized via
`Cslib.CostIsBigO`. -/
theorem totalDeltaCost_isBigO {ι : Type*} (C₁ C₂ : ℕ → ℕ)
    (hC₁ : Monotone C₁) (hC₂ : Monotone C₂)
    (c₁ c₂ : ι → ℕ)
    (U : ι → Finset Var) (f₁ f₂ : ι → Finset Var → Finset Var) (dv₁ dv₂ : ι → Finset Var)
    (hc₁ : ∀ i, c₁ i ≤ C₁ (U i).card) (hc₂ : ∀ i, c₂ i ≤ C₂ (U i).card)
    (hb₁ : ∀ i, BoundedBy (U i) (f₁ i)) (hb₂ : ∀ i, BoundedBy (U i) (f₂ i))
    (hw₁ : ∀ i, WeaklyExtensiveOn (U i) (f₁ i)) (hw₂ : ∀ i, WeaklyExtensiveOn (U i) (f₂ i)) :
    Cslib.CostIsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ) * ((C₁ n + C₂ n : ℕ) : ℝ))
      (fun i ↦ (U i).card)
      (fun i ↦ totalDeltaCost (c₁ i) (c₂ i)
        (commonVarSetState (U i) (f₁ i) (f₂ i) (dv₁ i) (dv₂ i))) := by
  refine Cslib.CostIsBigO.of_le_nat (F := fun n ↦ (n + 1) * (C₁ n + C₂ n)) ?_ ?_ ?_
  · intro m n hmn
    exact Nat.mul_le_mul (Nat.add_le_add_right hmn 1) (Nat.add_le_add (hC₁ hmn) (hC₂ hmn))
  · rw [Asymptotics.isBigO_iff]
    refine ⟨2, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
    have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hc : (0 : ℝ) ≤ ((C₁ n + C₂ n : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    push_cast
    nlinarith
  · intro i
    calc
      totalDeltaCost (c₁ i) (c₂ i) (commonVarSetState (U i) (f₁ i) (f₂ i) (dv₁ i) (dv₂ i))
        ≤ ((U i).card + 1) * (c₁ i + c₂ i) :=
          totalDeltaCost_le (hb₁ i) (hb₂ i) (hw₁ i) (hw₂ i) (dv₁ i) (dv₂ i) (c₁ i) (c₂ i)
      _ ≤ ((U i).card + 1) * (C₁ (U i).card + C₂ (U i).card) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add (hc₁ i) (hc₂ i))

end UpperBounds

/-! ### Worst-case tightness: alternating-chain Kuratowski closure operators on `Fin N` -/

section Tightness

/-- Single-vertex expansion for `altOp1`: even vertex `i` pulls in `i + 1` (if `< N`). -/
def altStep1 (N : ℕ) (i : Fin N) : Finset (Fin N) :=
  if h : i.val % 2 = 0 ∧ i.val + 1 < N then {i, ⟨i.val + 1, h.2⟩} else {i}

/-- Single-vertex expansion for `altOp2`: odd vertex `i` pulls in `i + 1` (if `< N`). -/
def altStep2 (N : ℕ) (i : Fin N) : Finset (Fin N) :=
  if h : i.val % 2 = 1 ∧ i.val + 1 < N then {i, ⟨i.val + 1, h.2⟩} else {i}

/-- First alternating-chain variable-minimization operator on `Fin N`. -/
def altOp1 (N : ℕ) (X : Finset (Fin N)) : Finset (Fin N) :=
  X.biUnion (altStep1 N)

/-- Second alternating-chain variable-minimization operator on `Fin N`. -/
def altOp2 (N : ℕ) (X : Finset (Fin N)) : Finset (Fin N) :=
  X.biUnion (altStep2 N)

/-- Initial prefix `{i : Fin N | i.val < k}`. -/
def prefixFinset (N k : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun i : Fin N ↦ i.val < k

private lemma mem_altStep1_self (N : ℕ) (i : Fin N) : i ∈ altStep1 N i := by
  unfold altStep1
  split_ifs <;> simp

private lemma mem_altStep2_self (N : ℕ) (i : Fin N) : i ∈ altStep2 N i := by
  unfold altStep2
  split_ifs <;> simp

private lemma altOp1_altStep1 (N : ℕ) (i : Fin N) : altOp1 N (altStep1 N i) = altStep1 N i := by
  unfold altOp1 altStep1
  split_ifs with h
  · have hodd : ¬ ((i.val + 1) % 2 = 0 ∧ i.val + 1 + 1 < N) := by omega
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨a, rfl | rfl, hj⟩
      · simpa [h] using hj
      · have hj' : j = ⟨i.val + 1, h.2⟩ := by simpa [hodd] using hj
        exact Or.inr hj'
    · rintro (rfl | rfl)
      · exact ⟨j, Or.inl rfl, by simp [h]⟩
      · exact ⟨⟨i.val + 1, h.2⟩, Or.inr rfl, by simp [hodd]⟩
  · ext j
    simp [h]

private lemma altOp2_altStep2 (N : ℕ) (i : Fin N) : altOp2 N (altStep2 N i) = altStep2 N i := by
  unfold altOp2 altStep2
  split_ifs with h
  · have heven : ¬ ((i.val + 1) % 2 = 1 ∧ i.val + 1 + 1 < N) := by omega
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨a, rfl | rfl, hj⟩
      · simpa [h] using hj
      · have hj' : j = ⟨i.val + 1, h.2⟩ := by simpa [heven] using hj
        exact Or.inr hj'
    · rintro (rfl | rfl)
      · exact ⟨j, Or.inl rfl, by simp [h]⟩
      · exact ⟨⟨i.val + 1, h.2⟩, Or.inr rfl, by simp [heven]⟩
  · ext j
    simp [h]

/-- Both `altOp1 N` and `altOp2 N` satisfy all four Kuratowski closure-operator hypotheses
(`BoundedBy`, `ExtensiveOn`, `AdditiveOn`, `IdempotentOn`) on `Finset.univ : Finset (Fin N)`. -/
theorem altOp_properties (N : ℕ) :
    BoundedBy (Finset.univ : Finset (Fin N)) (altOp1 N) ∧
      ExtensiveOn (Finset.univ : Finset (Fin N)) (altOp1 N) ∧
      AdditiveOn (Finset.univ : Finset (Fin N)) (altOp1 N) ∧
      IdempotentOn (Finset.univ : Finset (Fin N)) (altOp1 N) ∧
      BoundedBy (Finset.univ : Finset (Fin N)) (altOp2 N) ∧
      ExtensiveOn (Finset.univ : Finset (Fin N)) (altOp2 N) ∧
      AdditiveOn (Finset.univ : Finset (Fin N)) (altOp2 N) ∧
      IdempotentOn (Finset.univ : Finset (Fin N)) (altOp2 N) := by
  refine ⟨boundedBy_iff.mpr fun _ ↦ Finset.subset_univ _,
    extensiveOn_iff.mpr fun X _ i hi ↦ Finset.mem_biUnion.mpr ⟨i, hi, mem_altStep1_self N i⟩,
    additiveOn_iff.mpr fun _ _ _ _ ↦ Finset.union_biUnion,
    idempotentOn_iff.mpr fun X _ ↦ ?_,
    boundedBy_iff.mpr fun _ ↦ Finset.subset_univ _,
    extensiveOn_iff.mpr fun X _ i hi ↦ Finset.mem_biUnion.mpr ⟨i, hi, mem_altStep2_self N i⟩,
    additiveOn_iff.mpr fun _ _ _ _ ↦ Finset.union_biUnion,
    idempotentOn_iff.mpr fun X _ ↦ ?_⟩
  · ext j
    simp only [altOp1, Finset.mem_biUnion]
    constructor
    · rintro ⟨a, ⟨b, hb, hab⟩, hja⟩
      have hjb : j ∈ altOp1 N (altStep1 N b) := Finset.mem_biUnion.mpr ⟨a, hab, hja⟩
      rw [altOp1_altStep1] at hjb
      exact ⟨b, hb, hjb⟩
    · rintro ⟨b, hb, hjb⟩
      exact ⟨j, ⟨b, hb, hjb⟩, mem_altStep1_self N j⟩
  · ext j
    simp only [altOp2, Finset.mem_biUnion]
    constructor
    · rintro ⟨a, ⟨b, hb, hab⟩, hja⟩
      have hjb : j ∈ altOp2 N (altStep2 N b) := Finset.mem_biUnion.mpr ⟨a, hab, hja⟩
      rw [altOp2_altStep2] at hjb
      exact ⟨b, hb, hjb⟩
    · rintro ⟨b, hb, hjb⟩
      exact ⟨j, ⟨b, hb, hjb⟩, mem_altStep2_self N j⟩

private lemma prefixFinset_zero (N : ℕ) : prefixFinset N 0 = ∅ := by
  ext i
  simp [prefixFinset]

private lemma prefixFinset_one {N : ℕ} (hN : 0 < N) : prefixFinset N 1 = {⟨0, hN⟩} := by
  ext i
  simp only [prefixFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hi
    exact Fin.ext (by simp; omega)
  · rintro rfl
    simp

private lemma prefixFinset_ge_eq_univ {N k : ℕ} (hk : N ≤ k) :
    prefixFinset N k = Finset.univ := by
  ext i
  simp only [prefixFinset, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact lt_of_lt_of_le i.isLt hk

private lemma prefixFinset_ssubset {N k : ℕ} (hk : k < N) :
    prefixFinset N k ⊂ prefixFinset N (k + 1) := by
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨⟨k, hk⟩, ?_, ?_⟩ <;> simp [prefixFinset]
  · intro i hi
    simp only [prefixFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    omega

private lemma prefixFinset_sdiff {N k : ℕ} (hk : k < N) :
    prefixFinset N (k + 1) \ prefixFinset N k = {⟨k, hk⟩} := by
  ext i
  simp only [prefixFinset, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    exact Fin.ext (by simp; omega)
  · rintro rfl
    simp

private lemma prefixFinset_union_altOp1 {N k : ℕ} (hk : k < N) (heven : k % 2 = 0) :
    prefixFinset N k ∪ altOp1 N {⟨k, hk⟩} = prefixFinset N (k + 2) := by
  have h1 : altOp1 N {⟨k, hk⟩} = altStep1 N ⟨k, hk⟩ := by
    simp [altOp1]
  rw [h1]
  unfold altStep1
  ext i
  by_cases hnext : k + 1 < N
  · have hc : k % 2 = 0 ∧ k + 1 < N := ⟨heven, hnext⟩
    simp only [hc, and_self, ↓reduceDIte, Finset.mem_union, prefixFinset, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (hi | rfl | rfl)
      · omega
      · simp
      · simp
    · intro hi
      by_cases hlt : i.val < k
      · exact Or.inl hlt
      · by_cases heq : i.val = k
        · exact Or.inr (Or.inl (Fin.ext (by simp [heq])))
        · exact Or.inr (Or.inr (Fin.ext (by simp; omega)))
  · have hc : ¬ (k % 2 = 0 ∧ k + 1 < N) := fun h ↦ hnext h.2
    simp only [hc, ↓reduceDIte, Finset.mem_union, prefixFinset, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro (hi | rfl)
      · omega
      · simp
    · intro hi
      by_cases hlt : i.val < k
      · exact Or.inl hlt
      · exact Or.inr (Fin.ext (by simp; omega))

private lemma prefixFinset_union_altOp2 {N k : ℕ} (hk : k < N) (hodd : k % 2 = 1) :
    prefixFinset N k ∪ altOp2 N {⟨k, hk⟩} = prefixFinset N (k + 2) := by
  have h2 : altOp2 N {⟨k, hk⟩} = altStep2 N ⟨k, hk⟩ := by
    simp [altOp2]
  rw [h2]
  unfold altStep2
  ext i
  by_cases hnext : k + 1 < N
  · have hc : k % 2 = 1 ∧ k + 1 < N := ⟨hodd, hnext⟩
    simp only [hc, and_self, ↓reduceDIte, Finset.mem_union, prefixFinset, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (hi | rfl | rfl)
      · omega
      · simp
      · simp
    · intro hi
      by_cases hlt : i.val < k
      · exact Or.inl hlt
      · by_cases heq : i.val = k
        · exact Or.inr (Or.inl (Fin.ext (by simp [heq])))
        · exact Or.inr (Or.inr (Fin.ext (by simp; omega)))
  · have hc : ¬ (k % 2 = 1 ∧ k + 1 < N) := fun h ↦ hnext h.2
    simp only [hc, ↓reduceDIte, Finset.mem_union, prefixFinset, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro (hi | rfl)
      · omega
      · simp
    · intro hi
      by_cases hlt : i.val < k
      · exact Or.inl hlt
      · exact Or.inr (Fin.ext (by simp; omega))

private lemma altChain_runFuel_trace {N : ℕ} (hN : 0 < N) :
    ∀ k ≤ N,
      runFuel (altOp1 N) (altOp2 N) ∅ {⟨0, hN⟩} k =
        if k % 2 = 0 then
          { s1 := prefixFinset N k
            s2 := prefixFinset N (k + 1)
            iterations := k
            calls1 := (k + 1) / 2 + 1
            calls2 := k / 2 + 1 }
        else
          { s1 := prefixFinset N (k + 1)
            s2 := prefixFinset N k
            iterations := k
            calls1 := (k + 1) / 2 + 1
            calls2 := k / 2 + 1 } := by
  intro k hk
  induction k with
  | zero =>
    rw [runFuel_zero]
    have h1 : altOp1 N ∅ = prefixFinset N 0 := by
      simp [altOp1, prefixFinset_zero]
    have h2 : altOp2 N {⟨0, hN⟩} = prefixFinset N 1 := by
      rw [prefixFinset_one hN]
      simp [altOp2, altStep2]
    ext a <;> simp [h1, h2]
  | succ k ih =>
    have hklt : k < N := Nat.lt_of_succ_le hk
    have hprev := ih (Nat.le_of_lt hklt)
    rw [runFuel_succ, hprev]
    by_cases heven : k % 2 = 0
    · have hodd : (k + 1) % 2 = 1 := by omega
      simp only [heven, ↓reduceIte, hodd, Nat.one_ne_zero]
      rw [step_of_ssubset_right (prefixFinset_ssubset hklt)]
      dsimp only
      rw [prefixFinset_sdiff hklt, prefixFinset_union_altOp1 hklt heven]
      congr 1 <;> omega
    · have hodd : k % 2 = 1 := by omega
      have heven' : (k + 1) % 2 = 0 := by omega
      simp only [heven, ↓reduceIte, heven']
      rw [step_of_ssubset_left (prefixFinset_ssubset hklt)]
      dsimp only
      rw [prefixFinset_sdiff hklt, prefixFinset_union_altOp2 hklt hodd]
      congr 1 <;> omega

/-- Exact worst-case tightness theorem (`main.tex:594–596`): for every `N ≥ 1`, the alternating
Kuratowski closure operators `altOp1 N`, `altOp2 N` on `Fin N` force Algorithm 1 to take
**exactly** `N` iterations, `(N + 1) / 2 + 1` calls to `Δ₁`, and `N / 2 + 1` calls to `Δ₂`,
matching the `O(N) · (C_{Δ₁} + C_{Δ₂})` upper bound up to a constant factor of `2`. -/
theorem altChain_exact_complexity {N : ℕ} (hN : 0 < N) (c₁ c₂ : ℕ) :
    let st := commonVarSetState (Finset.univ : Finset (Fin N)) (altOp1 N) (altOp2 N) ∅ {⟨0, hN⟩}
    st.s1 = Finset.univ ∧ st.s2 = Finset.univ ∧
      st.iterations = N ∧
      st.calls1 = (N + 1) / 2 + 1 ∧
      st.calls2 = N / 2 + 1 ∧
      (N / 2 + 1) * (c₁ + c₂) ≤ totalDeltaCost c₁ c₂ st := by
  intro st
  have htrace := altChain_runFuel_trace hN N (le_refl N)
  have hterm : (runFuel (altOp1 N) (altOp2 N) ∅ {⟨0, hN⟩} N).s1 =
      (runFuel (altOp1 N) (altOp2 N) ∅ {⟨0, hN⟩} N).s2 := by
    rw [htrace]
    split_ifs <;>
      simp [prefixFinset_ge_eq_univ (le_refl N), prefixFinset_ge_eq_univ (Nat.le_succ N)]
  have hst : st = runFuel (altOp1 N) (altOp2 N) ∅ {⟨0, hN⟩} N := by
    change commonVarSetState (Finset.univ : Finset (Fin N))
      (altOp1 N) (altOp2 N) ∅ {⟨0, hN⟩} = _
    rw [commonVarSetState_eq_runFuel]
    have hcard : (Finset.univ : Finset (Fin N)).card = N := Finset.card_fin N
    rw [hcard]
    exact runFuel_eq_of_eq hterm (by omega)
  rw [hst, htrace]
  split_ifs <;>
    refine ⟨prefixFinset_ge_eq_univ (by omega), prefixFinset_ge_eq_univ (by omega),
      rfl, rfl, rfl, ?_⟩
  · rw [totalDeltaCost_eq]
    dsimp only
    have hdiv : N / 2 ≤ (N + 1) / 2 := Nat.div_le_div_right (Nat.le_succ N)
    calc (N / 2 + 1) * (c₁ + c₂)
        = (N / 2 + 1) * c₁ + (N / 2 + 1) * c₂ := Nat.mul_add _ _ _
      _ ≤ ((N + 1) / 2 + 1) * c₁ + (N / 2 + 1) * c₂ :=
          Nat.add_le_add_right (Nat.mul_le_mul_right c₁ (Nat.add_le_add_right hdiv 1)) _
  · rw [totalDeltaCost_eq]
    dsimp only
    have hdiv : N / 2 ≤ (N + 1) / 2 := Nat.div_le_div_right (Nat.le_succ N)
    calc (N / 2 + 1) * (c₁ + c₂)
        = (N / 2 + 1) * c₁ + (N / 2 + 1) * c₂ := Nat.mul_add _ _ _
      _ ≤ ((N + 1) / 2 + 1) * c₁ + (N / 2 + 1) * c₂ :=
          Nat.add_le_add_right (Nat.mul_le_mul_right c₁ (Nat.add_le_add_right hdiv 1)) _

end Tightness

end Papers.arxiv_2305_16212
