module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Gold, Koray Karabina, Francis C.
   Motta, "An Algorithm for Persistent Homology Computation Using Homomorphic Encryption",
   arXiv:2307.01923 (v1), https://arxiv.org/abs/2307.01923v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01923.LowAndLowComp
public import Papers.arxiv_2307_01923.ArithmeticCircuits
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Homomorphic Encryption Boundary Matrix Reduction (`HE-Reduce`)

This module formalizes the HE-compatible restructuring and approximate homomorphic evaluation of
standard persistent homology boundary matrix reduction over `ZMod 2`:

- exact data-oblivious nested-loop restructuring (`heReduceInner`, `heReduceOuter`,
  `heReduceExactCol`, `heReduceExact`) and its equivalence `heReduceExact_eq_reduce` with
  standard reduction `reduce` on matrices with vanishing final row (and on `boundaryMatrix F`);
- approximate real-valued reduction `heReduce` (`heReduceInnerReal`, `heReduceOuterReal`,
  `heReduceStepReal`, `heReduceAuxReal`) together with entry/matrix rounding `roundEntry`,
  `roundMatrix`;
- error recurrence `errRec`, quantitative error propagation `heReduce_correct_of_bounds`,
  explicit parameter instantiation `heReduce_correct_of_eps_delta` and `heReduce_correct`, and
  specialization to `FilteredSimplexOrdering`.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2307_01923

attribute [local simp] HEScheme.dec_enc HEScheme.dec_constEnc HEScheme.dec_add HEScheme.dec_sub
public section

/-! ### Exact Data-Oblivious Loop Restructuring -/

section ExactRestructuring

/-- Single inner pass of the restructured column reduction loop, scanning `m = 0, ..., j - 1`
and adding `prev j₀` modulo `2` whenever `lowZMod (prev j₀) = lowZMod c`. -/
def heReduceInner {n : ℕ} [NeZero n] (prev : Fin n → Fin n → ZMod 2) (j : Fin n)
    (col : Fin n → ZMod 2) : ℕ → Fin n → ZMod 2
  | 0 => col
  | m + 1 =>
    let c := heReduceInner prev j col m
    if hm : m < j.val then
      let j₀ : Fin n := ⟨m, lt_trans hm j.isLt⟩
      if lowZMod (prev j₀) = lowZMod c then c + prev j₀ else c
    else c

/-- Definitional unfolding of `heReduceInner`. -/
theorem heReduceInner_def {n : ℕ} [NeZero n] (prev : Fin n → Fin n → ZMod 2) (j : Fin n)
    (col : Fin n → ZMod 2) :
    heReduceInner prev j col = fun m ↦ match m with
      | 0 => col
      | k + 1 =>
        let c := heReduceInner prev j col k
        if hk : k < j.val then
          let j₀ : Fin n := ⟨k, lt_trans hk j.isLt⟩
          if lowZMod (prev j₀) = lowZMod c then c + prev j₀ else c
        else c := by
  funext m; cases m <;> rfl

/-- Base case `m = 0` of `heReduceInner`. -/
@[simp] theorem heReduceInner_zero {n : ℕ} [NeZero n] (prev : Fin n → Fin n → ZMod 2)
    (j : Fin n) (col : Fin n → ZMod 2) :
    heReduceInner prev j col 0 = col := by rfl

/-- Successor step of `heReduceInner`. -/
@[simp] theorem heReduceInner_succ {n : ℕ} [NeZero n] (prev : Fin n → Fin n → ZMod 2)
    (j : Fin n) (col : Fin n → ZMod 2) (m : ℕ) :
    heReduceInner prev j col (m + 1) =
      let c := heReduceInner prev j col m
      if hm : m < j.val then
        let j₀ : Fin n := ⟨m, lt_trans hm j.isLt⟩
        if lowZMod (prev j₀) = lowZMod c then c + prev j₀ else c
      else c := by rfl

/-- Outer loop repeating `heReduceInner` `j.val` steps per pass `k` times. -/
def heReduceOuter {n : ℕ} [NeZero n] (prev : Fin n → Fin n → ZMod 2) (j : Fin n)
    (col : Fin n → ZMod 2) : ℕ → Fin n → ZMod 2
  | 0 => col
  | k + 1 => heReduceInner prev j (heReduceOuter prev j col k) j.val

/-- Definitional unfolding of `heReduceOuter`. -/
theorem heReduceOuter_def {n : ℕ} [NeZero n] (prev : Fin n → Fin n → ZMod 2) (j : Fin n)
    (col : Fin n → ZMod 2) :
    heReduceOuter prev j col = fun k ↦ match k with
      | 0 => col
      | r + 1 => heReduceInner prev j (heReduceOuter prev j col r) j.val := by
  funext k; cases k <;> rfl

/-- Base case `k = 0` of `heReduceOuter`. -/
@[simp] theorem heReduceOuter_zero {n : ℕ} [NeZero n] (prev : Fin n → Fin n → ZMod 2)
    (j : Fin n) (col : Fin n → ZMod 2) :
    heReduceOuter prev j col 0 = col := by rfl

/-- Successor step of `heReduceOuter`. -/
@[simp] theorem heReduceOuter_succ {n : ℕ} [NeZero n] (prev : Fin n → Fin n → ZMod 2)
    (j : Fin n) (col : Fin n → ZMod 2) (k : ℕ) :
    heReduceOuter prev j col (k + 1) =
      heReduceInner prev j (heReduceOuter prev j col k) j.val := by rfl

/-- Data-oblivious single-column reduction running `j.val` outer passes of `heReduceInner`. -/
def heReduceExactCol {n : ℕ} [NeZero n] (prev : Fin n → Fin n → ZMod 2) (j : Fin n)
    (col : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  heReduceOuter prev j col j.val

/-- Definitional unfolding of `heReduceExactCol`. -/
theorem heReduceExactCol_def {n : ℕ} [NeZero n] :
    @heReduceExactCol n _ = fun prev j col ↦ heReduceOuter prev j col j.val := by rfl

/-- Evaluation of `heReduceExactCol`. -/
@[simp] theorem heReduceExactCol_apply {n : ℕ} [NeZero n] (prev : Fin n → Fin n → ZMod 2)
    (j : Fin n) (col : Fin n → ZMod 2) :
    heReduceExactCol prev j col = heReduceOuter prev j col j.val := by rfl

/-- Single-column update of `M` at column `j` using `heReduceExactCol`. -/
def heReduceExactStep {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (j : Fin n) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  updateCol M j (heReduceExactCol M.col j (M.col j))

/-- Definitional unfolding of `heReduceExactStep`. -/
theorem heReduceExactStep_def {n : ℕ} [NeZero n] :
    @heReduceExactStep n _ = fun M j ↦ updateCol M j (heReduceExactCol M.col j (M.col j)) := by
  rfl

/-- Column-level equation for `heReduceExactStep`. -/
theorem heReduceExactStep_eq {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (j : Fin n) :
    heReduceExactStep M j = updateCol M j (heReduceExactCol M.col j (M.col j)) := by rfl

/-- Entry evaluation of `heReduceExactStep`. -/
@[simp] theorem heReduceExactStep_apply {n : ℕ} [NeZero n]
    (M : Matrix (Fin n) (Fin n) (ZMod 2)) (j i c : Fin n) :
    heReduceExactStep M j i c =
      if c = j then heReduceExactCol M.col j (M.col j) i else M i c := by
  rw [heReduceExactStep_eq, updateCol_apply]

/-- Iterative prefix exact HE reduction of columns `0, ..., k - 1`. -/
def heReduceExactAux {n : ℕ} [NeZero n] (B : Matrix (Fin n) (Fin n) (ZMod 2)) :
    ℕ → Matrix (Fin n) (Fin n) (ZMod 2)
  | 0 => B
  | k + 1 =>
    let M := heReduceExactAux B k
    if hk : k < n then heReduceExactStep M ⟨k, hk⟩ else M

/-- Definitional unfolding of `heReduceExactAux`. -/
theorem heReduceExactAux_def {n : ℕ} [NeZero n] (B : Matrix (Fin n) (Fin n) (ZMod 2)) :
    heReduceExactAux B = fun k ↦ match k with
      | 0 => B
      | m + 1 =>
        let M := heReduceExactAux B m
        if hm : m < n then heReduceExactStep M ⟨m, hm⟩ else M := by
  funext k; cases k <;> rfl

/-- Base case `k = 0` of `heReduceExactAux`. -/
@[simp] theorem heReduceExactAux_zero {n : ℕ} [NeZero n]
    (B : Matrix (Fin n) (Fin n) (ZMod 2)) :
    heReduceExactAux B 0 = B := by rfl

/-- Successor step of `heReduceExactAux`. -/
@[simp] theorem heReduceExactAux_succ {n : ℕ} [NeZero n]
    (B : Matrix (Fin n) (Fin n) (ZMod 2)) (k : ℕ) :
    heReduceExactAux B (k + 1) =
      let M := heReduceExactAux B k
      if hk : k < n then heReduceExactStep M ⟨k, hk⟩ else M := by rfl

/-- Exact data-oblivious column reduction across all `n` columns. -/
def heReduceExact {n : ℕ} [NeZero n] (B : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  heReduceExactAux B n

/-- Definitional unfolding of `heReduceExact`. -/
theorem heReduceExact_def {n : ℕ} [NeZero n] :
    @heReduceExact n _ = fun B ↦ heReduceExactAux B n := by rfl

/-- Evaluation of `heReduceExact`. -/
@[simp] theorem heReduceExact_apply {n : ℕ} [NeZero n] (B : Matrix (Fin n) (Fin n) (ZMod 2)) :
    heReduceExact B = heReduceExactAux B n := by rfl

private lemma prev_eq_zero_of_lowZMod_eq_zero {n : ℕ} [NeZero n]
    {prev : Fin n → Fin n → ZMod 2} {j j₀ : Fin n} (hj₀ : j₀ < j)
    (hprev_last : ∀ i : Fin n, i < j →
      prev i ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one⟩ = 0)
    (heq : lowZMod (prev j₀) = lowZMod (0 : Fin n → ZMod 2)) :
    prev j₀ = 0 := by
  by_contra hne
  have h1 := apply_lowZMod_eq_one hne
  rw [heq, lowZMod_zero, hprev_last j₀ hj₀] at h1
  exact zero_ne_one h1

private lemma ne_zero_of_lowZMod_eq {n : ℕ} [NeZero n]
    {prev : Fin n → Fin n → ZMod 2} {j₀ : Fin n}
    {c : Fin n → ZMod 2} (hc : c ≠ 0)
    (hc_last : c ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one⟩ = 0)
    (heq : lowZMod (prev j₀) = lowZMod c) :
    prev j₀ ≠ 0 := by
  intro h0
  have h1 := apply_lowZMod_eq_one hc
  rw [← heq, h0, lowZMod_zero, hc_last] at h1
  exact zero_ne_one h1

private lemma heReduceInner_invariant {n : ℕ} [NeZero n] (prev : Fin n → Fin n → ZMod 2)
    (j : Fin n) (col : Fin n → ZMod 2)
    (hprev_last : ∀ i : Fin n, i < j →
      prev i ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one⟩ = 0)
    (hcol_last : col ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one⟩ = 0)
    (huniq : ∀ i₁ i₂ : Fin n, i₁ < i₂ → i₂ < j →
      prev i₁ ≠ 0 → prev i₂ ≠ 0 → lowOption (prev i₁) ≠ lowOption (prev i₂))
    (m : ℕ) :
    let c := heReduceInner prev j col m
    c ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one⟩ = 0 ∧
      reduceCol prev j c = reduceCol prev j col ∧
      (c = 0 ∨ (col ≠ 0 ∧ lowZMod c ≤ lowZMod col)) := by
  induction m with
  | zero =>
    refine ⟨hcol_last, rfl, ?_⟩
    by_cases h0 : col = 0
    · exact Or.inl h0
    · exact Or.inr ⟨h0, le_rfl⟩
  | succ m ih =>
    rcases ih with ⟨ih_last, ih_red, ih_low⟩
    rw [heReduceInner_succ]
    dsimp only
    split_ifs with hm hmatch
    · set c := heReduceInner prev j col m
      set j₀ : Fin n := ⟨m, lt_trans hm j.isLt⟩
      have hj₀ : j₀ < j := hm
      by_cases hc0 : c = 0
      · have hp0 := prev_eq_zero_of_lowZMod_eq_zero hj₀ hprev_last (hc0 ▸ hmatch)
        rw [hc0, hp0, add_zero]
        exact ⟨hc0 ▸ ih_last, hc0 ▸ ih_red, Or.inl rfl⟩
      · have hp0 : prev j₀ ≠ 0 := ne_zero_of_lowZMod_eq hc0 ih_last hmatch
        have hc_opt : lowOption c = some (lowZMod c) := lowOption_eq_some_lowZMod hc0
        have hp_opt : lowOption (prev j₀) = some (lowZMod c) := by
          rw [← hmatch]; exact lowOption_eq_some_lowZMod hp0
        have hlast' : (c + prev j₀) ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one⟩ = 0 := by
          simp only [Pi.add_apply, ih_last, hprev_last j₀ hj₀, add_zero]
        have hred' : reduceCol prev j (c + prev j₀) = reduceCol prev j col := by
          rw [← reduceCol_eq_reduceCol_add prev j c hc_opt hj₀ hp_opt huniq]
          exact ih_red
        refine ⟨hlast', hred', ?_⟩
        by_cases hsum0 : c + prev j₀ = 0
        · exact Or.inl hsum0
        · rcases ih_low with hbad | ⟨hcol0, hle⟩
          · exact absurd hbad hc0
          · refine Or.inr ⟨hcol0, (lowZMod_add_lt hc0 hp0 hmatch.symm hsum0).le.trans hle⟩
    · exact ⟨ih_last, ih_red, ih_low⟩
    · exact ⟨ih_last, ih_red, ih_low⟩

private lemma heReduceInner_eq_self_of_fixed {n : ℕ} [NeZero n]
    (prev : Fin n → Fin n → ZMod 2) (j : Fin n) (c : Fin n → ZMod 2)
    (hprev_last : ∀ i : Fin n, i < j →
      prev i ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one⟩ = 0)
    (hc_last : c ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one⟩ = 0)
    (hfixed : reduceCol prev j c = c) (m : ℕ) :
    heReduceInner prev j c m = c := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [heReduceInner_succ, ih]
    dsimp only
    split_ifs with hm hmatch
    · set j₀ : Fin n := ⟨m, lt_trans hm j.isLt⟩
      by_cases hc0 : c = 0
      · have hp0 := prev_eq_zero_of_lowZMod_eq_zero hm hprev_last (hc0 ▸ hmatch)
        rw [hc0, hp0, add_zero]
      · have hp0 := ne_zero_of_lowZMod_eq hc0 hc_last hmatch
        have hopt : lowOption (prev j₀) = some (lowZMod c) := by
          rw [← hmatch]; exact lowOption_eq_some_lowZMod hp0
        have hred_opt : lowOption (reduceCol prev j c) = some (lowZMod c) := by
          rw [hfixed]; exact lowOption_eq_some_lowZMod hc0
        exact absurd hopt (reduceCol_lowOption_distinct prev j c hred_opt j₀ hm)
    · rfl
    · rfl

private lemma exists_match_of_reduceCol_ne {n : ℕ} [NeZero n]
    (prev : Fin n → Fin n → ZMod 2) (j : Fin n) {c : Fin n → ZMod 2}
    (hne : reduceCol prev j c ≠ c) :
    ∃ j₀ : Fin n, j₀ < j ∧ prev j₀ ≠ 0 ∧ lowZMod (prev j₀) = lowZMod c := by
  have hc0 : c ≠ 0 := fun h0 ↦ by
    apply hne; rw [h0]
    exact reduceCol_of_lowOption_none prev j lowOption_zero
  have hopt : lowOption c = some (lowZMod c) := lowOption_eq_some_lowZMod hc0
  by_contra hnone
  push Not at hnone
  apply hne
  refine reduceCol_of_no_match prev j hopt fun j₀ hj₀ hprev ↦ ?_
  have hp0 : prev j₀ ≠ 0 := fun h0 ↦ by
    rw [h0, lowOption_zero] at hprev; exact absurd hprev (by simp)
  have hlow_eq : lowZMod (prev j₀) = lowZMod c :=
    Option.some.inj ((lowOption_eq_some_lowZMod hp0).symm.trans hprev)
  exact hnone j₀ hj₀ hp0 hlow_eq

private lemma heReduceInner_lowZMod_lt_of_not_fixed {n : ℕ} [NeZero n]
    (prev : Fin n → Fin n → ZMod 2) (j : Fin n) (c : Fin n → ZMod 2)
    (hprev_last : ∀ i : Fin n, i < j →
      prev i ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one⟩ = 0)
    (hc_last : c ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one⟩ = 0)
    (huniq : ∀ i₁ i₂ : Fin n, i₁ < i₂ → i₂ < j →
      prev i₁ ≠ 0 → prev i₂ ≠ 0 → lowOption (prev i₁) ≠ lowOption (prev i₂))
    {j₀ : Fin n} (hj₀ : j₀ < j) (hp0 : prev j₀ ≠ 0) (hmatch : lowZMod (prev j₀) = lowZMod c)
    (hnot : reduceCol prev j (heReduceInner prev j c j.val) ≠ heReduceInner prev j c j.val) :
    c ≠ 0 ∧ heReduceInner prev j c j.val ≠ 0 ∧
      lowZMod (heReduceInner prev j c j.val) < lowZMod c := by
  have hfin_ne : heReduceInner prev j c j.val ≠ 0 := fun h0 ↦
    hnot (by rw [h0]; exact reduceCol_of_lowOption_none prev j lowOption_zero)
  have hc0 : c ≠ 0 := by
    rcases (heReduceInner_invariant prev j c hprev_last hc_last huniq j.val).2.2 with
      h0 | ⟨hc0, _⟩
    · exact absurd h0 hfin_ne
    · exact hc0
  have hstep_le : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ →
      heReduceInner prev j c m₂ = 0 ∨
        (heReduceInner prev j c m₁ ≠ 0 ∧
          lowZMod (heReduceInner prev j c m₂) ≤ lowZMod (heReduceInner prev j c m₁)) := by
    intro m₁ m₂ hm₁₂
    induction hm₁₂ with
    | refl =>
      by_cases hm0 : heReduceInner prev j c m₁ = 0
      · exact Or.inl hm0
      · exact Or.inr ⟨hm0, le_rfl⟩
    | @step m₂ hle ih =>
      rcases ih with ih0 | ⟨hm1, hlow⟩
      · left
        rw [heReduceInner_succ]
        dsimp only
        split_ifs with hm hm2
        · have hp_zero := prev_eq_zero_of_lowZMod_eq_zero hm hprev_last (ih0 ▸ hm2)
          rw [ih0, hp_zero, add_zero]
        · exact ih0
        · exact ih0
      · have hinv := heReduceInner_invariant prev j c hprev_last hc_last huniq m₂
        rw [heReduceInner_succ]
        dsimp only
        split_ifs with hm hm2
        · set cm := heReduceInner prev j c m₂
          set k₀ : Fin n := ⟨m₂, lt_trans hm j.isLt⟩
          by_cases hcm0 : cm = 0
          · have hp_zero := prev_eq_zero_of_lowZMod_eq_zero hm hprev_last (hcm0 ▸ hm2)
            rw [hcm0, hp_zero, add_zero]; exact Or.inl rfl
          · have hk0 := ne_zero_of_lowZMod_eq hcm0 hinv.1 hm2
            by_cases hsum0 : cm + prev k₀ = 0
            · exact Or.inl hsum0
            · exact Or.inr ⟨hm1, (lowZMod_add_lt hcm0 hk0 hm2.symm hsum0).le.trans hlow⟩
        · exact Or.inr ⟨hm1, hlow⟩
        · exact Or.inr ⟨hm1, hlow⟩
  have hj0_lt : lowZMod (heReduceInner prev j c (j₀.val + 1)) < lowZMod c := by
    have hle_j0 : heReduceInner prev j c j₀.val ≠ 0 ∧
        lowZMod (heReduceInner prev j c j₀.val) ≤ lowZMod c := by
      rcases hstep_le (Nat.zero_le j₀.val) with h0 | ⟨_, hlow⟩
      · exfalso
        have hlt_n := hstep_le (Nat.le_of_lt hj₀)
        rcases hlt_n with hn0 | ⟨hn0, _⟩
        · exact hfin_ne hn0
        · exact hn0 h0
      · refine ⟨?_, by simpa using hlow⟩
        rcases hstep_le (Nat.le_of_lt hj₀) with hn0 | ⟨hn0, _⟩
        · exact absurd hn0 hfin_ne
        · exact hn0
    rcases lt_or_eq_of_le hle_j0.2 with hlt | heq
    · have hle1 := hstep_le (Nat.le_succ j₀.val)
      rcases hle1 with h0 | ⟨_, hle'⟩
      · exfalso
        rcases hstep_le (Nat.succ_le_of_lt (Fin.lt_def.mp hj₀)) with hn0 | ⟨hn0, _⟩
        · exact hfin_ne hn0
        · exact hn0 h0
      · exact lt_of_le_of_lt hle' hlt
    · have hstep_eq : heReduceInner prev j c (j₀.val + 1) =
          heReduceInner prev j c j₀.val + prev j₀ := by
        rw [heReduceInner_succ]
        dsimp only
        have hj0v : j₀.val < j.val := hj₀
        split_ifs
        · rfl
        · exact absurd (hmatch.trans heq.symm) ‹_›
      rw [hstep_eq]
      have hne_sum : heReduceInner prev j c j₀.val + prev j₀ ≠ 0 := by
        intro h0
        rcases hstep_le (Nat.succ_le_of_lt (Fin.lt_def.mp hj₀)) with hn0 | ⟨hn0, _⟩
        · exact hfin_ne hn0
        · exact hn0 (hstep_eq.trans h0)
      have hlt' := lowZMod_add_lt hle_j0.1 hp0 (heq.trans hmatch.symm) hne_sum
      exact heq ▸ hlt'
  rcases hstep_le (Nat.succ_le_of_lt (Fin.lt_def.mp hj₀)) with h0 | ⟨_, hle_end⟩
  · exact absurd h0 hfin_ne
  · exact ⟨hc0, hfin_ne, lt_of_le_of_lt hle_end hj0_lt⟩

/-- Equivalence of `heReduceExactCol` and `reduceCol` when preceding nonzero columns have
pairwise distinct `lowOption` and the final row vanishes on `col` and preceding columns. -/
theorem heReduceExactCol_eq_reduceCol {n : ℕ} [NeZero n]
    (prev : Fin n → Fin n → ZMod 2) (j : Fin n) (col : Fin n → ZMod 2)
    (hprev_last : ∀ j₀ : Fin n, j₀ < j →
      prev j₀ ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one⟩ = 0)
    (hcol_last : col ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one⟩ = 0)
    (huniq : ∀ i₁ i₂ : Fin n, i₁ < i₂ → i₂ < j →
      prev i₁ ≠ 0 → prev i₂ ≠ 0 → lowOption (prev i₁) ≠ lowOption (prev i₂)) :
    heReduceExactCol prev j col = reduceCol prev j col := by
  let avail : (Fin n → ZMod 2) → Finset (Fin n) := fun c ↦
    Finset.univ.filter fun i ↦ i < j ∧ prev i ≠ 0 ∧ (c ≠ 0 ∧ lowZMod (prev i) ≤ lowZMod c)
  have havail_le : ∀ c, (avail c).card ≤ j.val := fun c ↦ by
    have hsub : avail c ⊆ Finset.univ.filter fun i : Fin n ↦ i < j :=
      Finset.subset_iff.2 fun i hi ↦
        Finset.mem_filter.2 ⟨Finset.mem_univ i, (Finset.mem_filter.1 hi).2.1⟩
    have hcard : (Finset.univ.filter fun i : Fin n ↦ i < j).card = j.val := by
      have himg : (Finset.univ.filter fun i : Fin n ↦ i < j) =
          (Finset.range j.val).attach.map
            ⟨fun m ↦ ⟨m.1, lt_trans (Finset.mem_range.1 m.2) j.isLt⟩, fun a b h ↦
              Subtype.ext (congrArg Fin.val h)⟩ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range, Fin.ext_iff, Fin.lt_def]
        exact ⟨fun hi ↦ ⟨i.val, hi, rfl⟩, fun ⟨m, hm, hmeq⟩ ↦ hmeq ▸ hm⟩
      rw [himg, Finset.card_map, Finset.card_attach, Finset.card_range]
    exact (Finset.card_le_card hsub).trans_eq hcard
  have houter : ∀ k : ℕ,
      let ck := heReduceOuter prev j col k
      ck ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one⟩ = 0 ∧
        reduceCol prev j ck = reduceCol prev j col ∧
        (reduceCol prev j ck = ck ∨ (avail ck).card + k ≤ (avail col).card) := fun k ↦ by
    induction k with
    | zero =>
      refine ⟨hcol_last, rfl, ?_⟩
      right; rw [heReduceOuter_zero]; omega
    | succ k ih =>
      rcases ih with ⟨ih_last, ih_red, ih_ok⟩
      set ck := heReduceOuter prev j col k
      rw [heReduceOuter_succ]
      have hinv := heReduceInner_invariant prev j ck hprev_last ih_last huniq j.val
      refine ⟨hinv.1, hinv.2.1.trans ih_red, ?_⟩
      rcases ih_ok with hfix | hcard
      · left; rw [heReduceInner_eq_self_of_fixed prev j ck hprev_last ih_last hfix j.val]
        exact hfix
      · by_cases hfix' : reduceCol prev j (heReduceInner prev j ck j.val) =
            heReduceInner prev j ck j.val
        · exact Or.inl hfix'
        · right
          have hne_ck : reduceCol prev j ck ≠ ck := fun hfix ↦
            hfix' (by
              rw [heReduceInner_eq_self_of_fixed prev j ck hprev_last ih_last hfix j.val]
              exact hfix)
          obtain ⟨j₀, hj₀, hp0, hmatch⟩ := exists_match_of_reduceCol_ne prev j hne_ck
          obtain ⟨hck0, _, hlow_lt⟩ := heReduceInner_lowZMod_lt_of_not_fixed prev j ck
            hprev_last ih_last huniq hj₀ hp0 hmatch hfix'
          have hsub : avail (heReduceInner prev j ck j.val) ⊂ avail ck := by
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨j₀, ?_, ?_⟩
              · simp [avail, hj₀, hp0, hck0, hmatch]
              · simp only [avail, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
                intro _ _ _ hle
                exact absurd (hmatch ▸ hle) hlow_lt.not_ge
            · intro i hi
              simp only [avail, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              exact ⟨hi.1, hi.2.1, hck0, hi.2.2.2.trans hlow_lt.le⟩
          have hlt_card := Finset.card_lt_card hsub
          change (avail (heReduceInner prev j ck j.val)).card + (k + 1) ≤ (avail col).card
          omega
  rcases houter j.val with ⟨_, hred, hdone⟩
  rw [heReduceExactCol_apply]
  rcases hdone with hfix | hcard
  · exact hfix.symm.trans hred
  · have hav0 : avail (heReduceOuter prev j col j.val) = ∅ := by
      have hle := havail_le col
      rw [Finset.card_eq_zero.symm]; omega
    by_cases hfix' : reduceCol prev j (heReduceOuter prev j col j.val) =
        heReduceOuter prev j col j.val
    · exact hfix'.symm.trans hred
    · obtain ⟨j₀, hj₀, hp0, hmatch⟩ := exists_match_of_reduceCol_ne prev j hfix'
      have hne0 : heReduceOuter prev j col j.val ≠ 0 := fun h0 ↦
        hfix' (by rw [h0]; exact reduceCol_of_lowOption_none prev j lowOption_zero)
      have hmem : j₀ ∈ avail (heReduceOuter prev j col j.val) := by
        simp [avail, hj₀, hp0, hne0, hmatch]
      rw [hav0] at hmem; exact absurd hmem (Finset.notMem_empty _)

private lemma reduceAux_row_zero {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2)) (i : Fin n)
    (hB : ∀ j : Fin n, B i j = 0) (k : ℕ) (j : Fin n) :
    (reduceAux B k) i j = 0 := by
  induction k generalizing j with
  | zero => rw [reduceAux_def]; exact hB j
  | succ m ih =>
    rw [reduceAux_def]; dsimp only; split_ifs with hm
    · rw [reduceStep_apply]; split_ifs
      · exact reduceCol_row_zero _ ⟨m, hm⟩ _ i (ih ⟨m, hm⟩) fun j₀ _ ↦ ih j₀
      · exact ih j
    · exact ih j

private lemma reduceAux_reduced_prefix {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2)) (k : ℕ) :
    ∀ j₁ j₂ : Fin n, j₁ < j₂ → j₂.val < k →
      (reduceAux B k).col j₁ ≠ 0 → (reduceAux B k).col j₂ ≠ 0 →
      lowOption ((reduceAux B k).col j₁) ≠ lowOption ((reduceAux B k).col j₂) := by
  induction k with
  | zero => intro _ _ _ hj₂; exact absurd hj₂ (Nat.not_lt_zero _)
  | succ m ih =>
    intro j₁ j₂ hj₁₂ hj₂ hne₁ hne₂
    by_cases hm : m < n
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj₂) with hj₂_lt | hj₂_eq
      · rw [reduceAux_col_succ_of_lt B m (lt_trans hj₁₂ hj₂_lt),
          reduceAux_col_succ_of_lt B m hj₂_lt] at *
        exact ih j₁ j₂ hj₁₂ hj₂_lt hne₁ hne₂
      · have hj₂_fin : j₂ = ⟨m, hm⟩ := Fin.ext hj₂_eq
        subst hj₂_fin
        rw [reduceAux_col_succ_of_lt B m hj₁₂] at hne₁ ⊢
        rw [reduceAux_col_succ_self B hm] at hne₂ ⊢
        obtain ⟨l, hl⟩ := lowOption_eq_some_of_ne_zero hne₂
        intro hsame; rw [hl] at hsame
        exact reduceCol_lowOption_distinct _ ⟨m, hm⟩ (B.col ⟨m, hm⟩) hl j₁ hj₁₂ hsame
    · rw [reduceAux_def] at hne₁ hne₂ ⊢; dsimp only at hne₁ hne₂ ⊢
      rw [dite_eq_right_iff.mpr fun h ↦ absurd h hm] at hne₁ hne₂ ⊢
      exact ih j₁ j₂ hj₁₂ (lt_of_lt_of_le j₂.isLt (not_lt.mp hm)) hne₁ hne₂

/-- Prefix equivalence between `heReduceExactAux B k` and `reduceAux B k`. -/
theorem heReduceExactAux_eq_reduceAux {n : ℕ} [NeZero n]
    (B : Matrix (Fin n) (Fin n) (ZMod 2))
    (hB : ∀ j : Fin n, B ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one⟩ j = 0)
    (k : ℕ) :
    heReduceExactAux B k = reduceAux B k := by
  induction k with
  | zero => rw [heReduceExactAux_zero, reduceAux_def]
  | succ m ih =>
    rw [heReduceExactAux_succ, reduceAux_def, ih]
    dsimp only
    split_ifs with hm
    · set M := reduceAux B m
      rw [heReduceExactStep_eq, reduceStep_def]
      congr 1
      refine heReduceExactCol_eq_reduceCol M.col ⟨m, hm⟩ (M.col ⟨m, hm⟩) ?_ ?_ ?_
      · intro j₀ _
        exact reduceAux_row_zero B _ hB m j₀
      · exact reduceAux_row_zero B _ hB m ⟨m, hm⟩
      · intro i₁ i₂ h12 h2 hne1 hne2
        exact reduceAux_reduced_prefix B m i₁ i₂ h12 h2 hne1 hne2
    · rfl

/-- On any binary matrix `B` whose last row vanishes, `heReduceExact B` equals `reduce B`. -/
theorem heReduceExact_eq_reduce {n : ℕ} [NeZero n] (B : Matrix (Fin n) (Fin n) (ZMod 2))
    (hB : ∀ j : Fin n, B ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one⟩ j = 0) :
    heReduceExact B = reduce B := by
  rw [heReduceExact_apply, reduce_def]
  exact heReduceExactAux_eq_reduceAux B hB n

/-- Specialization of `heReduceExact_eq_reduce` to the boundary matrix of a filtered simplicial
ordering `F`. -/
theorem heReduceExact_boundaryMatrix {V : Type*} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} {n : ℕ} (F : FilteredSimplexOrdering V K n) :
    @heReduceExact n ⟨F.n_ne_zero⟩ (boundaryMatrix F) = reduce (boundaryMatrix F) :=
  @heReduceExact_eq_reduce n ⟨F.n_ne_zero⟩ (boundaryMatrix F)
    (boundaryMatrix_last_row_eq_zero F)

end ExactRestructuring

/-! ### Approximate `HE-Reduce` Algorithm, Rounding, and Error Recurrence -/

section ApproximateHEReduce

noncomputable section

/-- Inner loop step of approximate `HE-Reduce` updating column `j` and its cached `lowApprox`
value across preceding indices `0, ..., m - 1`. -/
def heReduceInnerReal {n : ℕ} (dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ) (j : Fin n)
    (st : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ)) :
    ℕ → Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ)
  | 0 => st
  | m + 1 =>
    let st' := heReduceInnerReal dL dL' mL tL dC dC' mC tC ϕ j st m
    if hm : m < j.val then
      let j₀ : Fin n := ⟨m, lt_trans hm j.isLt⟩
      let Ω := lowCompApprox n (st'.2 j₀) (st'.2 j) ϕ dC dC' mC tC
      let col' := gatedModTwoAdd (st'.1.col j) (st'.1.col j₀) Ω
      (updateCol st'.1 j col', Function.update st'.2 j (lowApprox col' dL dL' mL tL))
    else st'

/-- Definitional unfolding of `heReduceInnerReal`. -/
theorem heReduceInnerReal_def {n : ℕ} (dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ) (j : Fin n) :
    heReduceInnerReal dL dL' mL tL dC dC' mC tC ϕ j =
      fun st m ↦ match m with
        | 0 => st
        | k + 1 =>
          let st' := heReduceInnerReal dL dL' mL tL dC dC' mC tC ϕ j st k
          if hk : k < j.val then
            let j₀ : Fin n := ⟨k, lt_trans hk j.isLt⟩
            let Ω := lowCompApprox n (st'.2 j₀) (st'.2 j) ϕ dC dC' mC tC
            let col' := gatedModTwoAdd (st'.1.col j) (st'.1.col j₀) Ω
            (updateCol st'.1 j col', Function.update st'.2 j (lowApprox col' dL dL' mL tL))
          else st' := by
  funext st m; cases m <;> rfl

/-- Base case `m = 0` of `heReduceInnerReal`. -/
@[simp] theorem heReduceInnerReal_zero {n : ℕ} (dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ)
    (j : Fin n) (st : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ)) :
    heReduceInnerReal dL dL' mL tL dC dC' mC tC ϕ j st 0 = st := by rfl

/-- Successor step of `heReduceInnerReal`. -/
@[simp] theorem heReduceInnerReal_succ {n : ℕ} (dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ)
    (j : Fin n) (st : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ)) (m : ℕ) :
    heReduceInnerReal dL dL' mL tL dC dC' mC tC ϕ j st (m + 1) =
      let st' := heReduceInnerReal dL dL' mL tL dC dC' mC tC ϕ j st m
      if hm : m < j.val then
        let j₀ : Fin n := ⟨m, lt_trans hm j.isLt⟩
        let Ω := lowCompApprox n (st'.2 j₀) (st'.2 j) ϕ dC dC' mC tC
        let col' := gatedModTwoAdd (st'.1.col j) (st'.1.col j₀) Ω
        (updateCol st'.1 j col', Function.update st'.2 j (lowApprox col' dL dL' mL tL))
      else st' := by rfl

/-- Outer loop of approximate `HE-Reduce` executing `k` full inner passes at column `j`. -/
def heReduceOuterReal {n : ℕ} (dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ) (j : Fin n)
    (st : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ)) :
    ℕ → Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ)
  | 0 => st
  | k + 1 =>
    heReduceInnerReal dL dL' mL tL dC dC' mC tC ϕ j
      (heReduceOuterReal dL dL' mL tL dC dC' mC tC ϕ j st k) j.val

/-- Definitional unfolding of `heReduceOuterReal`. -/
theorem heReduceOuterReal_def {n : ℕ} (dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ) (j : Fin n) :
    heReduceOuterReal dL dL' mL tL dC dC' mC tC ϕ j =
      fun st k ↦ match k with
        | 0 => st
        | r + 1 =>
          heReduceInnerReal dL dL' mL tL dC dC' mC tC ϕ j
            (heReduceOuterReal dL dL' mL tL dC dC' mC tC ϕ j st r) j.val := by
  funext st k; cases k <;> rfl

/-- Base case `k = 0` of `heReduceOuterReal`. -/
@[simp] theorem heReduceOuterReal_zero {n : ℕ} (dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ)
    (j : Fin n) (st : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ)) :
    heReduceOuterReal dL dL' mL tL dC dC' mC tC ϕ j st 0 = st := by rfl

/-- Successor step of `heReduceOuterReal`. -/
@[simp] theorem heReduceOuterReal_succ {n : ℕ} (dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ)
    (j : Fin n) (st : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ)) (k : ℕ) :
    heReduceOuterReal dL dL' mL tL dC dC' mC tC ϕ j st (k + 1) =
      heReduceInnerReal dL dL' mL tL dC dC' mC tC ϕ j
        (heReduceOuterReal dL dL' mL tL dC dC' mC tC ϕ j st k) j.val := by rfl

/-- Single column step of approximate `HE-Reduce` at column `j`: initializes `L j` with
`lowApprox` on column `j` and runs `j.val` outer passes. -/
def heReduceStepReal {n : ℕ} (dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ)
    (st : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ)) (j : Fin n) :
    Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) :=
  let st₀ := (st.1, Function.update st.2 j (lowApprox (st.1.col j) dL dL' mL tL))
  heReduceOuterReal dL dL' mL tL dC dC' mC tC ϕ j st₀ j.val

/-- Definitional unfolding of `heReduceStepReal`. -/
theorem heReduceStepReal_def {n : ℕ} (dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ) :
    heReduceStepReal (n := n) dL dL' mL tL dC dC' mC tC ϕ =
      fun st j ↦
        let st₀ := (st.1, Function.update st.2 j (lowApprox (st.1.col j) dL dL' mL tL))
        heReduceOuterReal dL dL' mL tL dC dC' mC tC ϕ j st₀ j.val := by rfl

/-- Evaluation of `heReduceStepReal`. -/
@[simp] theorem heReduceStepReal_apply {n : ℕ} (dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ)
    (st : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ)) (j : Fin n) :
    heReduceStepReal dL dL' mL tL dC dC' mC tC ϕ st j =
      heReduceOuterReal dL dL' mL tL dC dC' mC tC ϕ j
        (st.1, Function.update st.2 j (lowApprox (st.1.col j) dL dL' mL tL)) j.val := by rfl

/-- Iterative prefix state of approximate `HE-Reduce` after processing columns `0, ..., k - 1`. -/
def heReduceAuxReal {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2))
    (dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ) :
    ℕ → Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ)
  | 0 => (Matrix.of fun i j ↦ zmodTwoToRealVec (B.col j) i, fun _ ↦ 0)
  | k + 1 =>
    let st := heReduceAuxReal B dL dL' mL tL dC dC' mC tC ϕ k
    if hk : k < n then heReduceStepReal dL dL' mL tL dC dC' mC tC ϕ st ⟨k, hk⟩ else st

/-- Definitional unfolding of `heReduceAuxReal`. -/
theorem heReduceAuxReal_def {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2))
    (dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ) :
    heReduceAuxReal B dL dL' mL tL dC dC' mC tC ϕ =
      fun k ↦ match k with
        | 0 => (Matrix.of fun i j ↦ zmodTwoToRealVec (B.col j) i, fun _ ↦ 0)
        | m + 1 =>
          let st := heReduceAuxReal B dL dL' mL tL dC dC' mC tC ϕ m
          if hm : m < n then heReduceStepReal dL dL' mL tL dC dC' mC tC ϕ st ⟨m, hm⟩ else st := by
  funext k; cases k <;> rfl

/-- Base case `k = 0` of `heReduceAuxReal`. -/
@[simp] theorem heReduceAuxReal_zero {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2))
    (dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ) :
    heReduceAuxReal B dL dL' mL tL dC dC' mC tC ϕ 0 =
      (Matrix.of fun i j ↦ zmodTwoToRealVec (B.col j) i, fun _ ↦ 0) := by rfl

/-- Successor step of `heReduceAuxReal`. -/
@[simp] theorem heReduceAuxReal_succ {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2))
    (dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ) (k : ℕ) :
    heReduceAuxReal B dL dL' mL tL dC dC' mC tC ϕ (k + 1) =
      let st := heReduceAuxReal B dL dL' mL tL dC dC' mC tC ϕ k
      if hk : k < n then heReduceStepReal dL dL' mL tL dC dC' mC tC ϕ st ⟨k, hk⟩ else st := by
  rfl

/-- Approximate homomorphic matrix reduction `HE-Reduce(B; P_L, P_C, ϕ)` returning the real
approximation to the reduced boundary matrix. -/
def heReduce {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2))
    (dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (heReduceAuxReal B dL dL' mL tL dC dC' mC tC ϕ n).1

/-- Definitional unfolding of `heReduce`. -/
theorem heReduce_def {n : ℕ} :
    @heReduce n = fun B dL dL' mL tL dC dC' mC tC ϕ ↦
      (heReduceAuxReal B dL dL' mL tL dC dC' mC tC ϕ n).1 := by rfl

/-- Evaluation of `heReduce`. -/
@[simp] theorem heReduce_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2))
    (dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ) :
    heReduce B dL dL' mL tL dC dC' mC tC ϕ =
      (heReduceAuxReal B dL dL' mL tL dC dC' mC tC ϕ n).1 := by rfl

/-- Round a real scalar entry to `ZMod 2` using threshold `1 / 2`. -/
def roundEntry (x : ℝ) : ZMod 2 :=
  if 1 / 2 ≤ x then 1 else 0

/-- Definitional unfolding of `roundEntry`. -/
theorem roundEntry_def : roundEntry = fun x : ℝ ↦ if 1 / 2 ≤ x then (1 : ZMod 2) else 0 := by rfl

/-- Evaluation of `roundEntry`. -/
@[simp] theorem roundEntry_apply (x : ℝ) :
    roundEntry x = if 1 / 2 ≤ x then 1 else 0 := by rfl

/-- Any real scalar within `< 1 / 2` of `b.val : ℝ` rounds to `b : ZMod 2`. -/
theorem roundEntry_eq_of_abs_sub_lt_half {x : ℝ} {b : ZMod 2}
    (h : |x - ((b.val : ℕ) : ℝ)| < 1 / 2) : roundEntry x = b := by
  have hb_lt := ZMod.val_lt b
  rcases (by omega : b.val = 0 ∨ b.val = 1) with hv | hv
  · have hb0 : b = 0 := (ZMod.natCast_zmod_val b).symm.trans (by rw [hv]; rfl)
    subst hb0
    have hx : x < 1 / 2 := by
      have h0 : ((0 : ZMod 2).val : ℝ) = 0 := by norm_num
      rw [h0, sub_zero] at h
      exact (abs_lt.1 h).2
    rw [roundEntry_apply, ite_eq_right_iff.mpr fun hle ↦ absurd hx (not_lt_of_ge hle)]
  · have hb1 : b = 1 := (ZMod.natCast_zmod_val b).symm.trans (by rw [hv]; rfl)
    subst hb1
    have h1 : ((1 : ZMod 2).val : ℝ) = 1 := by
      have hv1 : (1 : ZMod 2).val = 1 := rfl
      rw [hv1]; norm_num
    rw [h1] at h
    have hx : 1 / 2 ≤ x := by linarith [(abs_sub_lt_iff.1 h).2]
    rw [roundEntry_apply, ite_eq_left_iff.mpr fun hnot ↦ absurd hx hnot]

/-- Entrywise binary rounding of a real `n × n` matrix to `ZMod 2`. -/
def roundMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j ↦ roundEntry (M i j)

/-- Definitional unfolding of `roundMatrix`. -/
theorem roundMatrix_def {n : ℕ} :
    @roundMatrix n = fun M ↦ Matrix.of fun i j ↦ roundEntry (M i j) := by rfl

/-- Entry evaluation of `roundMatrix`. -/
@[simp] theorem roundMatrix_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    roundMatrix M i j = roundEntry (M i j) := by rfl

/-- If every column of `M` lies within sup-norm `< 1 / 2` of `zmodTwoToRealVec (R.col j)`, then
`roundMatrix M = R`. -/
theorem roundMatrix_eq_of_norm_lt_half {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin n) (Fin n) (ZMod 2)}
    (h : ∀ j : Fin n, ‖M.col j - zmodTwoToRealVec (R.col j)‖ < 1 / 2) :
    roundMatrix M = R := by
  ext i j
  rw [roundMatrix_apply]
  refine roundEntry_eq_of_abs_sub_lt_half ?_
  have hpi := (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1 / 2)).mp (h j) i
  simpa [Pi.sub_apply, Real.norm_eq_abs, Matrix.col_apply, zmodTwoToRealVec_apply] using hpi

/-- Linear error-growth recurrence `e 0 = 0`, `e (k + 1) = 4 * e k + η` capturing sup-norm error
across gated modulo-2 column updates. -/
def errRec (η : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => 4 * errRec η k + η

/-- Definitional unfolding of `errRec`. -/
theorem errRec_def (η : ℝ) :
    errRec η = fun k ↦ match k with
      | 0 => 0
      | m + 1 => 4 * errRec η m + η := by
  ext k; cases k <;> rfl

/-- Base case `k = 0` of `errRec`. -/
@[simp] theorem errRec_zero (η : ℝ) : errRec η 0 = 0 := by rfl

/-- Successor step of `errRec`. -/
@[simp] theorem errRec_succ (η : ℝ) (k : ℕ) : errRec η (k + 1) = 4 * errRec η k + η := by rfl

/-- Nonnegativity of `errRec` for `0 ≤ η`. -/
theorem errRec_nonneg {η : ℝ} (hη : 0 ≤ η) (k : ℕ) : 0 ≤ errRec η k := by
  induction k with
  | zero => rw [errRec_zero]
  | succ k ih => rw [errRec_succ]; linarith

/-- Monotonicity of `errRec` in the iteration index when `0 ≤ η`. -/
theorem errRec_mono {η : ℝ} (hη : 0 ≤ η) {a b : ℕ} (hab : a ≤ b) :
    errRec η a ≤ errRec η b := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [errRec_succ]
    linarith [errRec_nonneg hη m]

/-- Closed-form geometric formula `errRec η k = ((4 : ℝ) ^ k - 1) / 3 * η`. -/
theorem errRec_eq (η : ℝ) (k : ℕ) : errRec η k = ((4 : ℝ) ^ k - 1) / 3 * η := by
  induction k with
  | zero => simp
  | succ k ih => rw [errRec_succ, ih, pow_succ]; ring

/-- Coarse exponential upper bound `errRec η k ≤ (4 : ℝ) ^ k * η` for `0 ≤ η`. -/
theorem errRec_le_pow_mul {η : ℝ} (hη : 0 ≤ η) (k : ℕ) : errRec η k ≤ (4 : ℝ) ^ k * η := by
  rw [errRec_eq]
  have hpow : (1 : ℝ) ≤ (4 : ℝ) ^ k := by exact_mod_cast Nat.one_le_pow k 4 (by omega)
  nlinarith

end

end ApproximateHEReduce

/-! ### Error Propagation and Correctness of `HE-Reduce` -/

section Correctness

noncomputable section

private lemma lowCompApprox_mem_Ioo {n : ℕ} [NeZero n] {x y : Fin n → ℝ} {Lx Ly δ ϕ : ℝ}
    {dC dC' mC tC : ℕ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    (hϕ : ϕ ∈ Set.Ioo (2 * δ) (1 - 2 * δ))
    (hLx : |Lx - (lowReal x : ℝ)| < δ) (hLy : |Ly - (lowReal y : ℝ)| < δ)
    (hmC : 1 ≤ mC) :
    lowCompApprox n Lx Ly ϕ dC dC' mC tC ∈ Set.Ioo (0 : ℝ) 1 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have hϕ_pos : 0 < ϕ := by linarith [hϕ.1]
  have hϕ_lt1 : ϕ < 1 := by linarith [hϕ.2]
  have hϕ_lt_n2 : ϕ ^ 2 < (n : ℝ) ^ 2 := by
    have h1 : ϕ ^ 2 < 1 := by nlinarith
    have h2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    linarith
  have hTC_phi : transTC n (ϕ ^ 2) ∈ Set.Ico (1 / 2 : ℝ) (3 / 2) :=
    transTC_mem_Ico (sq_nonneg ϕ) hϕ_lt_n2
  have hlow_diff : |(lowReal x : ℝ) - (lowReal y : ℝ)| ≤ (n : ℝ) - 1 := by
    have hx0 : (0 : ℝ) ≤ (lowReal x : ℝ) := Nat.cast_nonneg _
    have hy0 : (0 : ℝ) ≤ (lowReal y : ℝ) := Nat.cast_nonneg _
    have hxn : (lowReal x : ℝ) ≤ (n : ℝ) - 1 := by
      have hcast : ((lowReal x : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_sub_one_of_lt (lowReal x).isLt
      rwa [Nat.cast_sub (NeZero.pos n), Nat.cast_one] at hcast
    have hyn : (lowReal y : ℝ) ≤ (n : ℝ) - 1 := by
      have hcast : ((lowReal y : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_sub_one_of_lt (lowReal y).isLt
      rwa [Nat.cast_sub (NeZero.pos n), Nat.cast_one] at hcast
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  have hLxLy_lt_n : |Lx - Ly| < (n : ℝ) := by
    have htri1 := abs_sub_le Lx (lowReal x : ℝ) Ly
    have htri2 := abs_sub_le (lowReal x : ℝ) (lowReal y : ℝ) Ly
    have hLy' : |(lowReal y : ℝ) - Ly| < δ := by rw [abs_sub_comm]; exact hLy
    linarith
  have hsq_lt : (Lx - Ly) ^ 2 < (n : ℝ) ^ 2 := by
    rw [← sq_abs (Lx - Ly)]
    exact sq_lt_sq' (by linarith [abs_nonneg (Lx - Ly)]) hLxLy_lt_n
  have hTC_L : transTC n ((Lx - Ly) ^ 2) ∈ Set.Ico (1 / 2 : ℝ) (3 / 2) :=
    transTC_mem_Ico (sq_nonneg _) hsq_lt
  rw [lowCompApprox_eq]
  exact compApprox_mem_Ioo hTC_phi hTC_L dC dC' hmC tC

private lemma heReduceInnerReal_invariant {n : ℕ} [NeZero n]
    {ε δ ϕ η : ℝ} {dL dL' mL tL dC dC' mC tC : ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) (hϕ : ϕ ∈ Set.Ioo (2 * δ) (1 - 2 * δ))
    (hη0 : 0 < η) (hmC : 1 ≤ mC)
    (hLowApprox : ∀ (v v' : Fin n → ℝ), IsBinaryVec v → (∀ i, v' i ∈ Set.Icc (0 : ℝ) 1) →
      ‖v' - v‖ ≤ ε / (2 * (n : ℝ)) → |lowApprox v' dL dL' mL tL - (lowReal v : ℝ)| < δ)
    (hCompApprox : ∀ (Lx Ly : ℝ) (x y : Fin n → ℝ),
      |Lx - (lowReal x : ℝ)| < δ → |Ly - (lowReal y : ℝ)| < δ →
      |lowCompApprox n Lx Ly ϕ dC dC' mC tC -
        lowcomp (lowReal x).val (lowReal y).val| < η)
    (hη_small : errRec η (n ^ 3) ≤ ε / (2 * (n : ℝ)))
    {j : Fin n} {k : ℕ} (hk : k < j.val)
    {M : Matrix (Fin n) (Fin n) (ZMod 2)} {col0 : Fin n → ZMod 2}
    {st0 : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ)}
    (hst0_icc : ∀ c i, st0.1 i c ∈ Set.Icc (0 : ℝ) 1)
    (hst0_err : ∀ c : Fin n, c < j →
      ‖st0.1.col c - zmodTwoToRealVec (M.col c)‖ ≤ errRec η (j.val ^ 3))
    (hst0_low : ∀ c : Fin n, c < j →
      |st0.2 c - (lowReal (zmodTwoToRealVec (M.col c)) : ℝ)| < δ)
    (hcol_err0 : ‖st0.1.col j - zmodTwoToRealVec col0‖ ≤ errRec η (j.val ^ 3 + k * j.val))
    (hcol_low0 : |st0.2 j - (lowReal (zmodTwoToRealVec col0) : ℝ)| < δ)
    {m : ℕ} (hm : m ≤ j.val) :
    let st := heReduceInnerReal dL dL' mL tL dC dC' mC tC ϕ j st0 m
    let col_ex := heReduceInner M.col j col0 m
    (∀ c i, st.1 i c ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ c : Fin n, c ≠ j → st.1.col c = st0.1.col c ∧ st.2 c = st0.2 c) ∧
      ‖st.1.col j - zmodTwoToRealVec col_ex‖ ≤ errRec η (j.val ^ 3 + k * j.val + m) ∧
      |st.2 j - (lowReal (zmodTwoToRealVec col_ex) : ℝ)| < δ := by
  induction m with
  | zero =>
    refine ⟨hst0_icc, fun c _ ↦ ⟨rfl, rfl⟩, ?_, hcol_low0⟩
    simpa [Nat.add_zero] using hcol_err0
  | succ m ih =>
    obtain ⟨ih_icc, ih_other, ih_err, ih_low⟩ := ih (Nat.le_of_succ_le hm)
    have hm_lt : m < j.val := hm
    set st' := heReduceInnerReal dL dL' mL tL dC dC' mC tC ϕ j st0 m
    set col' := heReduceInner M.col j col0 m
    set j₀ : Fin n := ⟨m, lt_trans hm_lt j.isLt⟩
    set Ω := lowCompApprox n (st'.2 j₀) (st'.2 j) ϕ dC dC' mC tC
    set upd := gatedModTwoAdd (st'.1.col j) (st'.1.col j₀) Ω
    have hreal_step : heReduceInnerReal dL dL' mL tL dC dC' mC tC ϕ j st0 (m + 1) =
        (updateCol st'.1 j upd, Function.update st'.2 j (lowApprox upd dL dL' mL tL)) := by
      rw [heReduceInnerReal_succ]
      simp only [hm_lt, ↓reduceDIte]
      rfl
    have hex_step : heReduceInner M.col j col0 (m + 1) =
        if lowZMod (M.col j₀) = lowZMod col' then col' + M.col j₀ else col' := by
      rw [heReduceInner_succ]
      simp only [hm_lt, ↓reduceDIte]
      rfl
    rw [hreal_step, hex_step]
    have hj₀ : j₀ < j := hm_lt
    have hj₀_ne : j₀ ≠ j := ne_of_lt hj₀
    have hj₀_col : st'.1.col j₀ = st0.1.col j₀ := (ih_other j₀ hj₀_ne).1
    have hj₀_L : st'.2 j₀ = st0.2 j₀ := (ih_other j₀ hj₀_ne).2
    have hLj₀ : |st'.2 j₀ - (lowReal (zmodTwoToRealVec (M.col j₀)) : ℝ)| < δ := by
      rw [hj₀_L]; exact hst0_low j₀ hj₀
    have hΩ_mem : Ω ∈ Set.Ioo (0 : ℝ) 1 :=
      lowCompApprox_mem_Ioo hδ0 hδ1 hϕ hLj₀ ih_low hmC
    have hupd_icc : ∀ i : Fin n, upd i ∈ Set.Icc (0 : ℝ) 1 :=
      gatedModTwoAdd_mem_Icc (fun i ↦ ih_icc j i) (fun i ↦ ih_icc j₀ i)
        ⟨hΩ_mem.1.le, hΩ_mem.2.le⟩
    have hΩ_err :
        |Ω - (if lowZMod (M.col j₀) = lowZMod col' then (1 : ℝ) else 0)| < η := by
      have hcomp := hCompApprox (st'.2 j₀) (st'.2 j)
        (zmodTwoToRealVec (M.col j₀)) (zmodTwoToRealVec col') hLj₀ ih_low
      by_cases hlow : lowZMod (M.col j₀) = lowZMod col'
      · have hval : (lowReal (zmodTwoToRealVec (M.col j₀))).val =
            (lowReal (zmodTwoToRealVec col')).val := by
          simp [lowReal_zmodTwoToRealVec, hlow]
        rw [hval, lowcomp_self] at hcomp
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hlow h]
        exact hcomp
      · have hval : (lowReal (zmodTwoToRealVec (M.col j₀))).val ≠
            (lowReal (zmodTwoToRealVec col')).val := by
          simpa [lowReal_zmodTwoToRealVec, Fin.val_injective.ne_iff] using hlow
        rw [lowcomp_ne hval, sub_zero] at hcomp
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlow, sub_zero]
        exact hcomp
    set ω₀ : ℝ := if lowZMod (M.col j₀) = lowZMod col' then 1 else 0
    have hω₀_bin : ω₀ = 0 ∨ ω₀ = 1 := by
      dsimp [ω₀]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
    have hgate_ex :
        gatedModTwoAdd (zmodTwoToRealVec col') (zmodTwoToRealVec (M.col j₀)) ω₀ =
          zmodTwoToRealVec
            (if lowZMod (M.col j₀) = lowZMod col' then col' + M.col j₀ else col') := by
      have hcond : (lowZMod col' = lowZMod (M.col j₀)) ↔
          (lowZMod (M.col j₀) = lowZMod col') := eq_comm
      have hg := gatedModTwoAdd_lowZMod col' (M.col j₀)
      simpa [ω₀, hcond] using hg
    have hj₀_err :
        ‖st'.1.col j₀ - zmodTwoToRealVec (M.col j₀)‖ ≤ errRec η (j.val ^ 3 + k * j.val + m) := by
      rw [hj₀_col]
      exact (hst0_err j₀ hj₀).trans (errRec_mono hη0.le (by omega))
    have hupd_err :
        ‖upd - zmodTwoToRealVec
            (if lowZMod (M.col j₀) = lowZMod col' then col' + M.col j₀ else col')‖ ≤
          errRec η (j.val ^ 3 + k * j.val + (m + 1)) := by
      rw [← hgate_ex, show j.val ^ 3 + k * j.val + (m + 1) =
        (j.val ^ 3 + k * j.val + m) + 1 by omega, errRec_succ]
      exact gatedModTwoAdd_error_bound (isBinaryVec_zmodTwoToRealVec col')
        (isBinaryVec_zmodTwoToRealVec (M.col j₀)) hω₀_bin
        (fun i ↦ ih_icc j i) (fun i ↦ ih_icc j₀ i) ih_err hj₀_err hΩ_err.le
    have hsteps_le : j.val ^ 3 + k * j.val + (m + 1) ≤ n ^ 3 := by
      have hj_le : j.val + 1 ≤ n := j.isLt
      have hk_le : k + 1 ≤ j.val := hk
      have h1 : j.val ^ 3 + k * j.val + (m + 1) ≤ j.val ^ 3 + j.val * j.val := by nlinarith
      have h2 : j.val ^ 3 + j.val * j.val ≤ (j.val + 1) ^ 3 := by nlinarith
      exact h1.trans (h2.trans (Nat.pow_le_pow_left hj_le 3))
    have hupd_low :
        |lowApprox upd dL dL' mL tL -
            (lowReal (zmodTwoToRealVec
              (if lowZMod (M.col j₀) = lowZMod col' then col' + M.col j₀ else col')) : ℝ)| < δ :=
      hLowApprox _ _ (isBinaryVec_zmodTwoToRealVec _) hupd_icc
        (hupd_err.trans ((errRec_mono hη0.le hsteps_le).trans hη_small))
    refine ⟨fun c i ↦ ?_, fun c hc ↦ ?_, ?_, ?_⟩
    · dsimp only; rw [updateCol_apply]
      split_ifs with hcj
      · exact hupd_icc i
      · exact ih_icc c i
    · refine ⟨?_, ?_⟩
      · dsimp only; rw [updateCol_col_of_ne _ _ _ hc]; exact (ih_other c hc).1
      · dsimp only; rw [Function.update_of_ne hc]; exact (ih_other c hc).2
    · dsimp only; rw [updateCol_col_self]; exact hupd_err
    · dsimp only; rw [Function.update_self]; exact hupd_low

private lemma heReduceOuterReal_invariant {n : ℕ} [NeZero n]
    {ε δ ϕ η : ℝ} {dL dL' mL tL dC dC' mC tC : ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) (hϕ : ϕ ∈ Set.Ioo (2 * δ) (1 - 2 * δ))
    (hη0 : 0 < η) (hmC : 1 ≤ mC)
    (hLowApprox : ∀ (v v' : Fin n → ℝ), IsBinaryVec v → (∀ i, v' i ∈ Set.Icc (0 : ℝ) 1) →
      ‖v' - v‖ ≤ ε / (2 * (n : ℝ)) → |lowApprox v' dL dL' mL tL - (lowReal v : ℝ)| < δ)
    (hCompApprox : ∀ (Lx Ly : ℝ) (x y : Fin n → ℝ),
      |Lx - (lowReal x : ℝ)| < δ → |Ly - (lowReal y : ℝ)| < δ →
      |lowCompApprox n Lx Ly ϕ dC dC' mC tC -
        lowcomp (lowReal x).val (lowReal y).val| < η)
    (hη_small : errRec η (n ^ 3) ≤ ε / (2 * (n : ℝ)))
    {j : Fin n} {M : Matrix (Fin n) (Fin n) (ZMod 2)} {col0 : Fin n → ZMod 2}
    {st0 : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ)}
    (hst0_icc : ∀ c i, st0.1 i c ∈ Set.Icc (0 : ℝ) 1)
    (hst0_err : ∀ c : Fin n, c < j →
      ‖st0.1.col c - zmodTwoToRealVec (M.col c)‖ ≤ errRec η (j.val ^ 3))
    (hst0_low : ∀ c : Fin n, c < j →
      |st0.2 c - (lowReal (zmodTwoToRealVec (M.col c)) : ℝ)| < δ)
    (hcol_err0 : ‖st0.1.col j - zmodTwoToRealVec col0‖ ≤ errRec η (j.val ^ 3))
    (hcol_low0 : |st0.2 j - (lowReal (zmodTwoToRealVec col0) : ℝ)| < δ)
    {k : ℕ} (hk : k ≤ j.val) :
    let st := heReduceOuterReal dL dL' mL tL dC dC' mC tC ϕ j st0 k
    let col_ex := heReduceOuter M.col j col0 k
    (∀ c i, st.1 i c ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ c : Fin n, c ≠ j → st.1.col c = st0.1.col c ∧ st.2 c = st0.2 c) ∧
      ‖st.1.col j - zmodTwoToRealVec col_ex‖ ≤ errRec η (j.val ^ 3 + k * j.val) ∧
      |st.2 j - (lowReal (zmodTwoToRealVec col_ex) : ℝ)| < δ := by
  induction k with
  | zero =>
    refine ⟨hst0_icc, fun c _ ↦ ⟨rfl, rfl⟩, ?_, hcol_low0⟩
    simpa using hcol_err0
  | succ k ih =>
    obtain ⟨ih_icc, ih_other, ih_err, ih_low⟩ := ih (Nat.le_of_succ_le hk)
    rw [heReduceOuterReal_succ, heReduceOuter_succ]
    have hstep := heReduceInnerReal_invariant hδ0 hδ1 hϕ hη0 hmC hLowApprox hCompApprox
      hη_small hk ih_icc
      (fun c hc ↦ by rw [(ih_other c (ne_of_lt hc)).1]; exact hst0_err c hc)
      (fun c hc ↦ by rw [(ih_other c (ne_of_lt hc)).2]; exact hst0_low c hc)
      ih_err ih_low le_rfl
    refine ⟨hstep.1, fun c hc ↦ ?_, ?_, hstep.2.2.2⟩
    · exact ⟨(hstep.2.1 c hc).1.trans (ih_other c hc).1,
        (hstep.2.1 c hc).2.trans (ih_other c hc).2⟩
    · simpa [Nat.succ_mul, Nat.add_assoc] using hstep.2.2.1

private lemma heReduceAuxReal_invariant {n : ℕ} [NeZero n] (B : Matrix (Fin n) (Fin n) (ZMod 2))
    {ε δ ϕ η : ℝ} {dL dL' mL tL dC dC' mC tC : ℕ}
    (hε0 : 0 ≤ ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) (hϕ : ϕ ∈ Set.Ioo (2 * δ) (1 - 2 * δ))
    (hη0 : 0 < η) (hmC : 1 ≤ mC)
    (hLowApprox : ∀ (v v' : Fin n → ℝ), IsBinaryVec v → (∀ i, v' i ∈ Set.Icc (0 : ℝ) 1) →
      ‖v' - v‖ ≤ ε / (2 * (n : ℝ)) → |lowApprox v' dL dL' mL tL - (lowReal v : ℝ)| < δ)
    (hCompApprox : ∀ (Lx Ly : ℝ) (x y : Fin n → ℝ),
      |Lx - (lowReal x : ℝ)| < δ → |Ly - (lowReal y : ℝ)| < δ →
      |lowCompApprox n Lx Ly ϕ dC dC' mC tC -
        lowcomp (lowReal x).val (lowReal y).val| < η)
    (hη_small : errRec η (n ^ 3) ≤ ε / (2 * (n : ℝ)))
    {k : ℕ} (hk : k ≤ n) :
    let st := heReduceAuxReal B dL dL' mL tL dC dC' mC tC ϕ k
    let M := heReduceExactAux B k
    (∀ c i, st.1 i c ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ c : Fin n, ‖st.1.col c - zmodTwoToRealVec (M.col c)‖ ≤ errRec η (k ^ 3)) ∧
      (∀ c : Fin n, k ≤ c.val →
        st.1.col c = zmodTwoToRealVec (B.col c) ∧ M.col c = B.col c) ∧
      (∀ c : Fin n, c.val < k →
        |st.2 c - (lowReal (zmodTwoToRealVec (M.col c)) : ℝ)| < δ) := by
  induction k with
  | zero =>
    refine ⟨fun c i ↦ ?_, fun c ↦ ?_, fun c _ ↦ ⟨?_, rfl⟩,
      fun c hc ↦ absurd hc (Nat.not_lt_zero _)⟩
    · rw [heReduceAuxReal_zero]
      rcases (isBinaryVec_iff (zmodTwoToRealVec (B.col c))).1
          (isBinaryVec_zmodTwoToRealVec (B.col c)) i with h0 | h1
      · change zmodTwoToRealVec (B.col c) i ∈ Set.Icc (0 : ℝ) 1
        rw [h0]; exact ⟨le_rfl, zero_le_one⟩
      · change zmodTwoToRealVec (B.col c) i ∈ Set.Icc (0 : ℝ) 1
        rw [h1]; exact ⟨zero_le_one, le_rfl⟩
    · have hcol : (heReduceAuxReal B dL dL' mL tL dC dC' mC tC ϕ 0).1.col c =
          zmodTwoToRealVec (B.col c) := by
        ext i; simp
      rw [hcol, heReduceExactAux_zero, sub_self, norm_zero, zero_pow (by decide), errRec_zero]
    · ext i; simp
  | succ m ih =>
    have hm_lt : m < n := hk
    obtain ⟨ih_icc, ih_err, ih_tail, ih_low⟩ := ih (Nat.le_of_succ_le hk)
    set st := heReduceAuxReal B dL dL' mL tL dC dC' mC tC ϕ m
    set M := heReduceExactAux B m
    set j : Fin n := ⟨m, hm_lt⟩
    have haux_real : heReduceAuxReal B dL dL' mL tL dC dC' mC tC ϕ (m + 1) =
        heReduceStepReal dL dL' mL tL dC dC' mC tC ϕ st j := by
      rw [heReduceAuxReal_succ]; simp only [hm_lt, ↓reduceDIte]; rfl
    have haux_ex : heReduceExactAux B (m + 1) = heReduceExactStep M j := by
      rw [heReduceExactAux_succ]; simp only [hm_lt, ↓reduceDIte]; rfl
    rw [haux_real, haux_ex, heReduceStepReal_apply]
    have hj_tail := ih_tail j le_rfl
    have hj_col : st.1.col j = zmodTwoToRealVec (M.col j) := by
      rw [hj_tail.1, hj_tail.2]
    have hj_icc : ∀ i : Fin n, st.1.col j i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ ih_icc j i
    have hj_err0 : ‖st.1.col j - zmodTwoToRealVec (M.col j)‖ ≤ errRec η (j.val ^ 3) := by
      rw [hj_col, sub_self, norm_zero]
      exact errRec_nonneg hη0.le _
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
    have hj_low0 : |lowApprox (st.1.col j) dL dL' mL tL -
        (lowReal (zmodTwoToRealVec (M.col j)) : ℝ)| < δ :=
      hLowApprox _ _ (isBinaryVec_zmodTwoToRealVec _) hj_icc
        (by rw [hj_col, sub_self, norm_zero]; exact div_nonneg hε0 (by positivity))
    have houter := heReduceOuterReal_invariant hδ0 hδ1 hϕ hη0 hmC hLowApprox hCompApprox
      hη_small (M := M) (col0 := M.col j)
      (st0 := (st.1, Function.update st.2 j (lowApprox (st.1.col j) dL dL' mL tL)))
      ih_icc (fun c hc ↦ ih_err c)
      (fun c hc ↦ by
        dsimp only; rw [Function.update_of_ne (ne_of_lt hc)]
        exact ih_low c hc)
      hj_err0 (by dsimp only; rw [Function.update_self]; exact hj_low0) le_rfl
    have hcube : m ^ 3 + m * m ≤ (m + 1) ^ 3 := by nlinarith
    have hstep_le : m ^ 3 ≤ (m + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ m) 3
    refine ⟨houter.1, fun c ↦ ?_, fun c hc ↦ ?_, fun c hc ↦ ?_⟩
    · rw [heReduceExactStep_eq]
      by_cases hcj : c = j
      · subst hcj
        rw [updateCol_col_self, heReduceExactCol_apply]
        exact houter.2.2.1.trans (errRec_mono hη0.le hcube)
      · rw [updateCol_col_of_ne _ _ _ hcj, (houter.2.1 c hcj).1]
        exact (ih_err c).trans (errRec_mono hη0.le hstep_le)
    · have hc_ne : c ≠ j := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp [j] at hv; omega
      rw [(houter.2.1 c hc_ne).1, heReduceExactStep_eq, updateCol_col_of_ne _ _ _ hc_ne]
      exact ih_tail c (Nat.le_of_succ_le hc)
    · rw [heReduceExactStep_eq]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hc) with hlt | heq
      · have hc_ne : c ≠ j := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp [j] at hv; omega
        rw [(houter.2.1 c hc_ne).2]
        dsimp only
        rw [Function.update_of_ne hc_ne, updateCol_col_of_ne _ _ _ hc_ne]
        exact ih_low c hlt
      · have hcj : c = j := Fin.ext heq
        subst hcj
        rw [updateCol_col_self, heReduceExactCol_apply]
        exact houter.2.2.2

/-- Quantitative approximation theorem comparing `heReduce` against the exact restructured
algorithm `heReduceExact` without requiring the final row to vanish. -/
theorem heReduce_approx_exact_of_bounds {n : ℕ} [NeZero n] (B : Matrix (Fin n) (Fin n) (ZMod 2))
    {ε δ ϕ η : ℝ} {dL dL' mL tL dC dC' mC tC : ℕ}
    (hε0 : 0 ≤ ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    (hϕ : ϕ ∈ Set.Ioo (2 * δ) (1 - 2 * δ)) (hη0 : 0 < η) (hmC : 1 ≤ mC)
    (hLowApprox : ∀ (v v' : Fin n → ℝ), IsBinaryVec v → (∀ i, v' i ∈ Set.Icc (0 : ℝ) 1) →
      ‖v' - v‖ ≤ ε / (2 * (n : ℝ)) → |lowApprox v' dL dL' mL tL - (lowReal v : ℝ)| < δ)
    (hCompApprox : ∀ (Lx Ly : ℝ) (x y : Fin n → ℝ),
      |Lx - (lowReal x : ℝ)| < δ → |Ly - (lowReal y : ℝ)| < δ →
      |lowCompApprox n Lx Ly ϕ dC dC' mC tC -
        lowcomp (lowReal x).val (lowReal y).val| < η)
    (hη_small : errRec η (n ^ 3) ≤ ε / (2 * (n : ℝ))) :
    (∀ i j : Fin n, heReduce B dL dL' mL tL dC dC' mC tC ϕ i j ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ j : Fin n,
        ‖(heReduce B dL dL' mL tL dC dC' mC tC ϕ).col j -
          zmodTwoToRealVec ((heReduceExact B).col j)‖ ≤ ε / (2 * (n : ℝ)) := by
  have hinv := heReduceAuxReal_invariant B hε0 hδ0 hδ1 hϕ hη0 hmC hLowApprox hCompApprox
    hη_small le_rfl
  refine ⟨fun i j ↦ hinv.1 j i, fun j ↦ ?_⟩
  rw [heReduce_apply, heReduceExact_apply]
  exact (hinv.2.1 j).trans hη_small

/-- Full error propagation and rounding correctness of `heReduce` given explicit `lowApprox`,
`lowCompApprox`, and `errRec η (n ^ 3) ≤ ε / (2 * n)` bounds. -/
theorem heReduce_correct_of_bounds {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (B : Matrix (Fin n) (Fin n) (ZMod 2))
    (hB : ∀ j : Fin n, B ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one⟩ j = 0)
    {ε δ ϕ η : ℝ} {dL dL' mL tL dC dC' mC tC : ℕ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    (hϕ : ϕ ∈ Set.Ioo (2 * δ) (1 - 2 * δ)) (hη0 : 0 < η) (hmC : 1 ≤ mC)
    (hLowApprox : ∀ (v v' : Fin n → ℝ), IsBinaryVec v → (∀ i, v' i ∈ Set.Icc (0 : ℝ) 1) →
      ‖v' - v‖ ≤ ε / (2 * (n : ℝ)) → |lowApprox v' dL dL' mL tL - (lowReal v : ℝ)| < δ)
    (hCompApprox : ∀ (Lx Ly : ℝ) (x y : Fin n → ℝ),
      |Lx - (lowReal x : ℝ)| < δ → |Ly - (lowReal y : ℝ)| < δ →
      |lowCompApprox n Lx Ly ϕ dC dC' mC tC -
        lowcomp (lowReal x).val (lowReal y).val| < η)
    (hη_small : errRec η (n ^ 3) ≤ ε / (2 * (n : ℝ))) :
    (∀ i j : Fin n, heReduce B dL dL' mL tL dC dC' mC tC ϕ i j ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ j : Fin n, ‖(heReduce B dL dL' mL tL dC dC' mC tC ϕ).col j -
        zmodTwoToRealVec ((reduce B).col j)‖ ≤ ε / (2 * (n : ℝ))) ∧
      roundMatrix (heReduce B dL dL' mL tL dC dC' mC tC ϕ) = reduce B := by
  obtain ⟨hicc, herr⟩ := heReduce_approx_exact_of_bounds B hε0 hδ0 hδ1 hϕ hη0 hmC hLowApprox
    hCompApprox hη_small
  rw [heReduceExact_eq_reduce B hB] at herr
  refine ⟨hicc, herr, roundMatrix_eq_of_norm_lt_half fun j ↦ ?_⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlt1 : ε / (2 * (n : ℝ)) < 1 / (2 * (n : ℝ)) :=
    div_lt_div_of_pos_right hε1 (by positivity)
  have hle_quarter : 1 / (2 * (n : ℝ)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  exact (herr j).trans_lt
    ((lt_of_lt_of_le hlt1 hle_quarter).trans (by norm_num : (1 / 4 : ℝ) < 1 / 2))

/-- Explicit `(ε, δ)` parameter existence and correctness for `heReduce` via `low_parms` and
`lowcomp_parms`. -/
theorem heReduce_correct_of_eps_delta {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (B : Matrix (Fin n) (Fin n) (ZMod 2))
    (hB : ∀ j : Fin n, B ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one⟩ j = 0)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) :
    ∃ (dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ),
      1 ≤ mL ∧ 1 ≤ mC ∧ ϕ ∈ Set.Ioo (2 * δ) (1 - 2 * δ) ∧
      (∀ i j : Fin n, heReduce B dL dL' mL tL dC dC' mC tC ϕ i j ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ j : Fin n, ‖(heReduce B dL dL' mL tL dC dC' mC tC ϕ).col j -
        zmodTwoToRealVec ((reduce B).col j)‖ ≤ ε / (2 * (n : ℝ))) ∧
      roundMatrix (heReduce B dL dL' mL tL dC dC' mC tC ϕ) = reduce B := by
  obtain ⟨kαL, hkαL⟩ := exists_nat_gt
    (max 1 (Real.logb 2 3 + 2 * Real.logb 2 n - Real.logb 2 δ - 1))
  set αL : ℝ := (kαL : ℝ)
  have hαL_pos : 0 < αL := by
    linarith [le_max_left (1 : ℝ) (Real.logb 2 3 + 2 * Real.logb 2 n - Real.logb 2 δ - 1)]
  have hαL_delta : αL > Real.logb 2 3 + 2 * Real.logb 2 n - Real.logb 2 δ - 1 :=
    (le_max_right _ _).trans_lt hkαL
  set cL : ℝ := 1 + (2 - 2 * ε) / (6 * (n : ℝ) - 4 + ε)
  obtain ⟨tL, htL⟩ := exists_nat_gt
    ((Real.logb 2 (αL + Real.logb 2 n + 2) - Real.logb 2 (Real.logb 2 cL)) / Real.logb 2 2)
  obtain ⟨dL, hdL⟩ := exists_nat_gt
    (Real.logb 2 (2 * αL + 10 + 3 * Real.logb 2 n + max 0 (-Real.logb 2 (Real.logb 2 cL))) +
      ((2 : ℝ) - 1) * Real.logb 2 n - 1)
  have hLowApprox : ∀ (v v' : Fin n → ℝ), IsBinaryVec v →
      (∀ i, v' i ∈ Set.Icc (0 : ℝ) 1) → ‖v' - v‖ ≤ ε / (2 * (n : ℝ)) →
      |lowApprox v' dL dL 2 tL - (lowReal v : ℝ)| < δ := fun v v' hv hv' hnorm ↦ by
    rw [norm_sub_rev] at hnorm
    exact low_parms hn hv hv' hε0.le hε1 hnorm hδ0 hαL_pos hαL_delta (by decide) htL.le
      (by simpa [min_self] using hdL.le)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  set η : ℝ := (ε / (2 * (n : ℝ))) / (4 : ℝ) ^ (n ^ 3)
  have hη0 : 0 < η := div_pos (div_pos hε0 (by positivity)) (by positivity)
  have hη_small : errRec η (n ^ 3) ≤ ε / (2 * (n : ℝ)) := by
    refine (errRec_le_pow_mul hη0.le (n ^ 3)).trans_eq ?_
    dsimp [η]; field_simp
  obtain ⟨kαC, hkαC⟩ := exists_nat_gt (max 1 (-Real.logb 2 η))
  set αC : ℝ := (kαC : ℝ)
  have hαC_pos : 0 < αC := by linarith [le_max_left (1 : ℝ) (-Real.logb 2 η)]
  have hαC_eta : αC > -Real.logb 2 η := (le_max_right _ _).trans_lt hkαC
  set cC : ℝ :=
    Real.sqrt (((n : ℝ) ^ 2 + 2 * (1 - 2 * δ) ^ 2) / ((n : ℝ) ^ 2 + 2 * (2 * δ) ^ 2))
  obtain ⟨tC, htC⟩ := exists_nat_gt
    ((Real.logb 2 (αC + 2) - Real.logb 2 (Real.logb 2 cC)) / Real.logb 2 2)
  obtain ⟨dC', hdC'⟩ := exists_nat_gt
    (Real.logb 2 (αC + 6 + max 0 (-Real.logb 2 (Real.logb 2 cC))) - 1)
  obtain ⟨dC, hdC⟩ := exists_nat_gt
    (Real.logb 2 (2 * αC + 10 + max 0 (-Real.logb 2 (Real.logb 2 cC))) + (2 : ℕ) - 2)
  obtain ⟨hϕ_mem, _⟩ := lowcomp_c_bound (n := n) hδ0 hδ1
  have hCompApprox : ∀ (Lx Ly : ℝ) (x y : Fin n → ℝ),
      |Lx - (lowReal x : ℝ)| < δ → |Ly - (lowReal y : ℝ)| < δ →
      |lowCompApprox n Lx Ly (optimalPhi n δ) dC dC' 2 tC -
        lowcomp (lowReal x).val (lowReal y).val| < η := fun Lx Ly x y hLx hLy ↦
    (lowcomp_parms hδ0 hδ1 hη0 hαC_pos hαC_eta hLx hLy (by decide) htC.le hdC'.le hdC.le).1
  obtain ⟨hicc, herr, hround⟩ := heReduce_correct_of_bounds hn B hB hε0.le hε1 hδ0 hδ1
    hϕ_mem hη0 (by decide) hLowApprox hCompApprox hη_small
  exact ⟨dL, dL, 2, tL, dC, dC', 2, tC, optimalPhi n δ, by decide, by decide, hϕ_mem,
    hicc, herr, hround⟩

/-- Unconditional concrete parameter existence and rounding correctness of `heReduce` on any
`n × n` binary matrix (`2 ≤ n`) with vanishing final row. -/
theorem heReduce_correct {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (B : Matrix (Fin n) (Fin n) (ZMod 2))
    (hB : ∀ j : Fin n, B ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one⟩ j = 0) :
    ∃ (dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ),
      1 ≤ mL ∧ 1 ≤ mC ∧
      (∀ i j : Fin n, heReduce B dL dL' mL tL dC dC' mC tC ϕ i j ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ j : Fin n, ‖(heReduce B dL dL' mL tL dC dC' mC tC ϕ).col j -
        zmodTwoToRealVec ((reduce B).col j)‖ < 1 / (2 * (n : ℝ))) ∧
      roundMatrix (heReduce B dL dL' mL tL dC dC' mC tC ϕ) = reduce B := by
  obtain ⟨dL, dL', mL, tL, dC, dC', mC, tC, ϕ, hmL, hmC, _, hicc, herr, hround⟩ :=
    heReduce_correct_of_eps_delta hn B hB (ε := 1 / 2) (δ := 1 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  exact ⟨dL, dL', mL, tL, dC, dC', mC, tC, ϕ, hmL, hmC, hicc,
    fun j ↦ (herr j).trans_lt (div_lt_div_of_pos_right (by norm_num) (by positivity)), hround⟩

/-- Specialization of `heReduce_correct` to the simplicial boundary matrix of any
`FilteredSimplexOrdering` of dimension `n ≥ 2`. -/
theorem heReduce_boundaryMatrix_round_eq {V : Type*} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} {n : ℕ} (F : FilteredSimplexOrdering V K n)
    (hn : 2 ≤ n) :
    ∃ (dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ),
      1 ≤ mL ∧ 1 ≤ mC ∧
      (∀ i j : Fin n,
        heReduce (boundaryMatrix F) dL dL' mL tL dC dC' mC tC ϕ i j ∈
          Set.Icc (0 : ℝ) 1) ∧
      (∀ j : Fin n,
        ‖(heReduce (boundaryMatrix F) dL dL' mL tL dC dC' mC tC ϕ).col j -
          zmodTwoToRealVec ((reduce (boundaryMatrix F)).col j)‖ < 1 / (2 * (n : ℝ))) ∧
      roundMatrix (heReduce (boundaryMatrix F) dL dL' mL tL dC dC' mC tC ϕ) =
        reduce (boundaryMatrix F) := by
  have : NeZero n := ⟨F.n_ne_zero⟩
  exact heReduce_correct hn (boundaryMatrix F) (boundaryMatrix_last_row_eq_zero F)

/-- Persistence pairs read off directly from the rounded `HE-Reduce` output coincide with
`persistencePairs (boundaryMatrix F)`. -/
theorem persistencePairs_roundMatrix_heReduce {V : Type*} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} {n : ℕ} (F : FilteredSimplexOrdering V K n)
    (hn : 2 ≤ n) :
    ∃ (dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ),
      let R := roundMatrix (heReduce (boundaryMatrix F) dL dL' mL tL dC dC' mC tC ϕ)
      (List.finRange n).filterMap (fun j ↦
        match lowOption (R.col j) with | some i => some (i, j) | none => none) =
          persistencePairs (boundaryMatrix F) := by
  obtain ⟨dL, dL', mL, tL, dC, dC', mC, tC, ϕ, _, _, _, _, hround⟩ :=
    heReduce_boundaryMatrix_round_eq F hn
  refine ⟨dL, dL', mL, tL, dC, dC', mC, tC, ϕ, ?_⟩
  dsimp only
  rw [hround, persistencePairs_def]
  rfl

end

end Correctness

end

end Papers.arxiv_2307_01923
