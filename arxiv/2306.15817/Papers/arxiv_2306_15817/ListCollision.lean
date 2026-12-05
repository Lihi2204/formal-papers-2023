module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huacheng Yu, Wei Zhan, "Randomized vs.
   Deterministic Separation in Time-Space Tradeoffs of Multi-Output Functions",
   arXiv:2306.15817, https://arxiv.org/abs/2306.15817. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15817.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Divide-and-Conquer Collision Finding (Algorithm 2)

This module formalizes the dyadic padding infrastructure and Algorithm 2
(`\label{alg2}`, `main.tex:348-365`, `main.tex:422`) of Yu and Zhan (`arXiv:2306.15817`) as an
explicit finite-state `AdaptiveQueryMachine` reducing `k`-ListCollision (and `SetCollision`) to
deterministic decision branching programs for `ListDistinctness` (and `ElementDistinctness`) in
polylogarithmic space `Õ(1)` and output-sensitive time `max(m, n) · Õ(√n)`.
-/

public section

namespace Papers.arxiv_2306_15817

open PaperLib

/-! ### Injective dyadic domain padding (`Fin n → D` to `Fin (2 ^ K) → PadDomain N D`) -/

/-- Extended finite domain `D ⊕ (Bool × Fin N)` used to pad two length-`n` input lists
`A, B : Fin n → D` to power-of-two length `N = 2 ^ K` without creating any spurious within-list
or cross-list collisions. -/
abbrev PadDomain (N : ℕ) (D : Type*) := D ⊕ (Bool × Fin N)

/-- Cardinality of the padded domain `PadDomain N D`. -/
theorem card_padDomain (N : ℕ) (D : Type*) [Fintype D] :
    Fintype.card (PadDomain N D) = Fintype.card D + 2 * N := by
  simp [PadDomain]

/-- Left padded list `A' : Fin N → PadDomain N D` (tags out-of-range slots with `false`). -/
def padListLeft {n N : ℕ} {D : Type*} (A : Fin n → D) (i : Fin N) : PadDomain N D :=
  if h : i.val < n then Sum.inl (A ⟨i.val, h⟩) else Sum.inr (false, i)

/-- Right padded list `B' : Fin N → PadDomain N D` (tags out-of-range slots with `true`). -/
def padListRight {n N : ℕ} {D : Type*} (B : Fin n → D) (j : Fin N) : PadDomain N D :=
  if h : j.val < n then Sum.inl (B ⟨j.val, h⟩) else Sum.inr (true, j)

/-- `padListLeft` preserves injectivity (so `SetCollision` inputs remain duplicate-free). -/
theorem padListLeft_injective {n N : ℕ} {D : Type*} {A : Fin n → D} (hA : Function.Injective A) :
    Function.Injective (padListLeft (N := N) A) := by
  intro i₁ i₂ heq
  dsimp only [padListLeft] at heq
  by_cases h1 : i₁.val < n <;> by_cases h2 : i₂.val < n
  · rw [dite_eq_left h1, dite_eq_left h2, Sum.inl.injEq] at heq
    exact Fin.ext (congrArg (Fin.val (n := n)) (hA heq))
  · rw [dite_eq_left h1, dite_eq_right h2] at heq; cases heq
  · rw [dite_eq_right h1, dite_eq_left h2] at heq; cases heq
  · rw [dite_eq_right h1, dite_eq_right h2, Sum.inr.injEq, Prod.mk.injEq] at heq
    exact heq.2

/-- `padListRight` preserves injectivity. -/
theorem padListRight_injective {n N : ℕ} {D : Type*} {B : Fin n → D} (hB : Function.Injective B) :
    Function.Injective (padListRight (N := N) B) := by
  intro j₁ j₂ heq
  dsimp only [padListRight] at heq
  by_cases h1 : j₁.val < n <;> by_cases h2 : j₂.val < n
  · rw [dite_eq_left h1, dite_eq_left h2, Sum.inl.injEq] at heq
    exact Fin.ext (congrArg (Fin.val (n := n)) (hB heq))
  · rw [dite_eq_left h1, dite_eq_right h2] at heq; cases heq
  · rw [dite_eq_right h1, dite_eq_left h2] at heq; cases heq
  · rw [dite_eq_right h1, dite_eq_right h2, Sum.inr.injEq, Prod.mk.injEq] at heq
    exact heq.2

/-- Cross-list collisions of `(padListLeft A, padListRight B)` correspond bijectively to
cross-list collisions of `(A, B)`. -/
theorem padListLeft_eq_padListRight_iff {n N : ℕ} {D : Type*} (A B : Fin n → D)
    (i j : Fin N) :
    padListLeft A i = padListRight B j ↔
      ∃ (hi : i.val < n) (hj : j.val < n), A ⟨i.val, hi⟩ = B ⟨j.val, hj⟩ := by
  dsimp only [padListLeft, padListRight]
  by_cases hi : i.val < n <;> by_cases hj : j.val < n
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]

/-- Unpack a padded collision triple `(i, j, e)` back into `Fin n × Fin n × D` when valid. -/
def unpadCollision {n N : ℕ} {D : Type*} (t : Fin N × Fin N × PadDomain N D) :
    Option (Fin n × Fin n × D) :=
  if hi : t.1.val < n then
    if hj : t.2.1.val < n then
      match t.2.2 with
      | Sum.inl d => some (⟨t.1.val, hi⟩, ⟨t.2.1.val, hj⟩, d)
      | Sum.inr _ => none
    else none
  else none

/-- Order-embedding of `setCollision A B` into `setCollision (padListLeft A) (padListRight B)`
when `n ≤ N`. -/
theorem setCollision_padList_eq_map {n N : ℕ} {D : Type*} [DecidableEq D]
    (hN : n ≤ N) (A B : Fin n → D) :
    setCollision (padListLeft (N := N) A) (padListRight (N := N) B) =
      (setCollision A B).map
        ⟨fun t ↦ (⟨t.1.val, t.1.isLt.trans_le hN⟩, ⟨t.2.1.val, t.2.1.isLt.trans_le hN⟩,
            Sum.inl t.2.2),
         by
           rintro ⟨i₁, j₁, d₁⟩ ⟨i₂, j₂, d₂⟩ h
           simp only [Prod.mk.injEq, Fin.ext_iff, Sum.inl.injEq] at h
           exact Prod.ext (Fin.ext h.1) (Prod.ext (Fin.ext h.2.1) h.2.2)⟩ := by
  ext ⟨i, j, e⟩
  simp only [mem_setCollision_iff, Finset.mem_map, Function.Embedding.coeFn_mk, Prod.exists]
  constructor
  · rintro ⟨h1, h2⟩
    have heq : padListLeft A i = padListRight B j := h1.trans h2.symm
    obtain ⟨hi, hj, hab⟩ := (padListLeft_eq_padListRight_iff A B i j).mp heq
    dsimp only [padListLeft] at h1
    rw [dite_eq_left hi] at h1
    subst h1
    exact ⟨⟨i.val, hi⟩, ⟨j.val, hj⟩, A ⟨i.val, hi⟩, ⟨rfl, hab.symm⟩, rfl⟩
  · rintro ⟨i₀, j₀, d, ⟨ha, hb⟩, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    simp [padListLeft, padListRight, i₀.isLt, j₀.isLt, ha, hb]

/-- Cardinality of `setCollision` is unchanged under `padListLeft` / `padListRight`. -/
theorem card_setCollision_padList {n N : ℕ} {D : Type*} [DecidableEq D]
    (hN : n ≤ N) (A B : Fin n → D) :
    (setCollision (padListLeft (N := N) A) (padListRight (N := N) B)).card =
      (setCollision A B).card := by
  rw [setCollision_padList_eq_map hN, Finset.card_map]

/-- Pull back an `AdaptiveQueryMachine` operating on `Fin N ⊕ Fin N → PadDomain N D` to a
machine on `Fin n ⊕ Fin n → D` with the exact same state space `σ` and step count. -/
def unpadQueryMachine {σ : Type*} {n N : ℕ} {D : Type*} (hn : 1 ≤ n)
    (M : AdaptiveQueryMachine σ (Fin N ⊕ Fin N) (PadDomain N D)
      (Fin N × Fin N × PadDomain N D)) :
    AdaptiveQueryMachine σ (Fin n ⊕ Fin n) D (Fin n × Fin n × D) where
  init := M.init
  halted := M.halted
  nextQuery s :=
    match M.nextQuery s with
    | Sum.inl i => if h : i.val < n then Sum.inl ⟨i.val, h⟩ else Sum.inl ⟨0, hn⟩
    | Sum.inr j => if h : j.val < n then Sum.inr ⟨j.val, h⟩ else Sum.inl ⟨0, hn⟩
  transition s d :=
    match M.nextQuery s with
    | Sum.inl i => M.transition s (if i.val < n then Sum.inl d else Sum.inr (false, i))
    | Sum.inr j => M.transition s (if j.val < n then Sum.inl d else Sum.inr (true, j))
  emitOn s d :=
    let raw :=
      match M.nextQuery s with
      | Sum.inl i => M.emitOn s (if i.val < n then Sum.inl d else Sum.inr (false, i))
      | Sum.inr j => M.emitOn s (if j.val < n then Sum.inl d else Sum.inr (true, j))
    raw.filterMap unpadCollision

theorem init_unpadQueryMachine {σ : Type*} {n N : ℕ} {D : Type*} (hn : 1 ≤ n)
    (M : AdaptiveQueryMachine σ (Fin N ⊕ Fin N) (PadDomain N D)
      (Fin N × Fin N × PadDomain N D)) :
    (unpadQueryMachine hn M).init = M.init := by
  rfl

theorem halted_unpadQueryMachine {σ : Type*} {n N : ℕ} {D : Type*} (hn : 1 ≤ n)
    (M : AdaptiveQueryMachine σ (Fin N ⊕ Fin N) (PadDomain N D)
      (Fin N × Fin N × PadDomain N D)) :
    (unpadQueryMachine hn M).halted = M.halted := by
  rfl

/-- Running `unpadQueryMachine hn M` on `Sum.elim A B` tracks `M` on
`Sum.elim (padListLeft A) (padListRight B)` step-for-step. -/
theorem runSteps_unpadQueryMachine {σ : Type*} {n N : ℕ} {D : Type*} (hn : 1 ≤ n)
    (M : AdaptiveQueryMachine σ (Fin N ⊕ Fin N) (PadDomain N D)
      (Fin N × Fin N × PadDomain N D))
    (A B : Fin n → D) (T : ℕ) (s : σ) :
    let r := M.runSteps (Sum.elim (padListLeft A) (padListRight B)) T s
    (unpadQueryMachine hn M).runSteps (Sum.elim A B) T s =
      (r.1, r.2.filterMap unpadCollision) := by
  have hval : ∀ st : σ,
      (match M.nextQuery st with
       | Sum.inl i =>
         let d := Sum.elim A B (if h : i.val < n then Sum.inl ⟨i.val, h⟩ else Sum.inl ⟨0, hn⟩)
         if i.val < n then Sum.inl d else Sum.inr (false, i)
       | Sum.inr j =>
         let d := Sum.elim A B (if h : j.val < n then Sum.inr ⟨j.val, h⟩ else Sum.inl ⟨0, hn⟩)
         if j.val < n then Sum.inl d else Sum.inr (true, j)) =
      Sum.elim (padListLeft A) (padListRight B) (M.nextQuery st) := by
    intro st
    cases hq : M.nextQuery st with
    | inl i =>
      by_cases hi : i.val < n <;> simp [padListLeft, hi]
    | inr j =>
      by_cases hj : j.val < n <;> simp [padListRight, hj]
  have hstep : ∀ st : σ,
      (unpadQueryMachine hn M).stepState (Sum.elim A B) st =
        M.stepState (Sum.elim (padListLeft A) (padListRight B)) st := by
    intro st
    let M' := unpadQueryMachine hn M
    let x' := Sum.elim (padListLeft (N := N) A) (padListRight (N := N) B)
    change (if M'.halted st then st else M'.transition st (Sum.elim A B (M'.nextQuery st))) =
      if M.halted st then st else M.transition st (x' (M.nextQuery st))
    dsimp only [M', unpadQueryMachine, x']
    by_cases hh : M.halted st = true
    · simp [hh]
    · simp only [hh, Bool.false_eq_true, ↓reduceIte]
      specialize hval st
      cases hq : M.nextQuery st with
      | inl i => simp only [hq] at hval; exact congrArg (M.transition st) hval
      | inr j => simp only [hq] at hval; exact congrArg (M.transition st) hval
  have hemit : ∀ st : σ,
      (unpadQueryMachine hn M).stepEmit (Sum.elim A B) st =
        (M.stepEmit (Sum.elim (padListLeft A) (padListRight B)) st).filterMap unpadCollision := by
    intro st
    let M' := unpadQueryMachine hn M
    let x' := Sum.elim (padListLeft (N := N) A) (padListRight (N := N) B)
    change (if M'.halted st then [] else M'.emitOn st (Sum.elim A B (M'.nextQuery st))) =
      (if M.halted st then [] else M.emitOn st (x' (M.nextQuery st))).filterMap unpadCollision
    dsimp only [M', unpadQueryMachine, x']
    by_cases hh : M.halted st = true
    · simp [hh]
    · simp only [hh, Bool.false_eq_true, ↓reduceIte]
      specialize hval st
      cases hq : M.nextQuery st with
      | inl i => simp only [hq] at hval; exact congrArg (fun z ↦ (M.emitOn st z).filterMap _) hval
      | inr j => simp only [hq] at hval; exact congrArg (fun z ↦ (M.emitOn st z).filterMap _) hval
  induction T generalizing s with
  | zero => simp
  | succ T ih =>
    simp only [AdaptiveQueryMachine.runSteps_succ, hstep s, hemit s,
      ih (M.stepState (Sum.elim (padListLeft A) (padListRight B)) s), List.filterMap_append]

/-- Filtering a duplicate-free list of padded collisions via `unpadCollision` preserves
duplicate-freeness, length, and the `IsKListCollisionOutput` specification. -/
theorem isKListCollisionOutput_filterMap_unpad {n N k : ℕ} {D : Type*} [DecidableEq D]
    (hN : n ≤ N) (A B : Fin n → D) (out : List (Fin N × Fin N × PadDomain N D))
    (hnodup : out.Nodup)
    (hsub : out.toFinset ⊆ setCollision (padListLeft (N := N) A) (padListRight (N := N) B))
    (hlen : out.length =
      min k (setCollision (padListLeft (N := N) A) (padListRight (N := N) B)).card) :
    let out' := out.filterMap (unpadCollision (n := n))
    out'.Nodup ∧
      out'.length = min k (setCollision A B).card ∧
      IsKListCollisionOutput k A B out'.toFinset := by
  intro out'
  have hmem_sub : ∀ t ∈ out,
      t ∈ setCollision (padListLeft (N := N) A) (padListRight (N := N) B) :=
    fun t ht ↦ hsub (List.mem_toFinset.mpr ht)
  have hsome : ∀ t ∈ setCollision (padListLeft (N := N) A) (padListRight (N := N) B),
      ∃ u ∈ setCollision A B,
        unpadCollision (n := n) t = some u ∧
          t = (⟨u.1.val, u.1.isLt.trans_le hN⟩, ⟨u.2.1.val, u.2.1.isLt.trans_le hN⟩,
            Sum.inl u.2.2) := by
    intro t ht
    rw [setCollision_padList_eq_map hN, Finset.mem_map] at ht
    rcases ht with ⟨⟨i, j, d⟩, hij, rfl⟩
    refine ⟨(i, j, d), hij, ?_, rfl⟩
    simp [unpadCollision, i.isLt, j.isLt]
  have hnodup' : out'.Nodup := by
    refine hnodup.filterMap fun t₁ t₂ u hu₁ hu₂ ↦ ?_
    dsimp only [unpadCollision] at hu₁ hu₂
    split_ifs at hu₁ with hi₁ hj₁
    swap; · cases hu₁
    swap; · cases hu₁
    split_ifs at hu₂ with hi₂ hj₂
    swap; · cases hu₂
    swap; · cases hu₂
    rcases t₁ with ⟨i₁, j₁, d₁ | _⟩; swap; · cases hu₁
    rcases t₂ with ⟨i₂, j₂, d₂ | _⟩; swap; · cases hu₂
    dsimp only at hu₁ hu₂
    rcases Option.some.inj hu₁ with rfl
    have he2 := Option.some.inj hu₂
    simp only [Prod.mk.injEq, Fin.ext_iff] at he2
    exact Prod.ext (Fin.ext he2.1.symm)
      (Prod.ext (Fin.ext he2.2.1.symm) (congrArg Sum.inl he2.2.2.symm))
  have hlen_eq : out'.length = out.length := by
    have haux : ∀ l : List (Fin N × Fin N × PadDomain N D),
        (∀ t ∈ l, ∃ u, unpadCollision (n := n) t = some u) →
        (l.filterMap (unpadCollision (n := n))).length = l.length := by
      intro l
      induction l with
      | nil => simp
      | cons t rest ih =>
        intro hl
        obtain ⟨u, hu⟩ := hl t List.mem_cons_self
        simp [hu, ih fun x hx ↦ hl x (List.mem_cons_of_mem t hx)]
    exact haux out fun t ht ↦
      let ⟨u, _, hu, _⟩ := hsome t (hmem_sub t ht); ⟨u, hu⟩
  have hsub' : out'.toFinset ⊆ setCollision A B := by
    intro u hu
    rw [List.mem_toFinset, List.mem_filterMap] at hu
    rcases hu with ⟨t, ht, htu⟩
    obtain ⟨u', hu', htu', _⟩ := hsome t (hmem_sub t ht)
    cases htu.symm.trans htu'
    exact hu'
  have hlen' : out'.length = min k (setCollision A B).card := by
    rw [hlen_eq, hlen, card_setCollision_padList hN]
  refine ⟨hnodup', hlen', hsub', ?_⟩
  rw [List.toFinset_card_of_nodup hnodup', hlen']

/-- Convert a deterministic decision branching program computing `ElementDistinctness` on
`Fin (2 * m) → E` into one computing `ListDistinctness` on all pairs of duplicate-free lists
`A, B : Fin m → E` with the exact same space, time, and obliviousness. -/
def listDistinctnessOfElementDistinctness {m : ℕ} {E : Type*}
    (P : DecisionBranchingProgram (Fin (2 * m)) E) :
    DecisionBranchingProgram (Fin m ⊕ Fin m) E :=
  (P.rename (fun i : Fin (2 * m) ↦
    if h : i.val < m then Sum.inl (⟨i.val, h⟩ : Fin m)
    else Sum.inr (⟨i.val - m, by omega⟩ : Fin m))).mapOutput Bool.not

theorem hasTimeSpace_listDistinctnessOfED {m S T : ℕ} {E : Type*}
    {P : DecisionBranchingProgram (Fin (2 * m)) E} (h : P.HasTimeSpace S T) :
    (listDistinctnessOfElementDistinctness P).HasTimeSpace S T :=
  TerminalBranchingProgram.hasTimeSpace_mapOutput _ _
    (TerminalBranchingProgram.hasTimeSpace_rename _ _ h)

theorem isOblivious_listDistinctnessOfED {m : ℕ} {E : Type*}
    {P : DecisionBranchingProgram (Fin (2 * m)) E} (h : P.IsOblivious) :
    (listDistinctnessOfElementDistinctness P).IsOblivious :=
  TerminalBranchingProgram.isOblivious_mapOutput _ _
    (TerminalBranchingProgram.isOblivious_rename _ _ h)

theorem eval_listDistinctnessOfED {m : ℕ} {E : Type*} [DecidableEq E]
    {P : DecisionBranchingProgram (Fin (2 * m)) E}
    (hP : P.Computes (elementDistinctness (n := 2 * m) (D := E)))
    {A B : Fin m → E} (hA : Function.Injective A) (hB : Function.Injective B) :
    (listDistinctnessOfElementDistinctness P).eval (Sum.elim A B) =
      listDistinctness (Sum.elim A B) := by
  dsimp only [listDistinctnessOfElementDistinctness]
  rw [TerminalBranchingProgram.eval_mapOutput, TerminalBranchingProgram.eval_rename,
    ((TerminalBranchingProgram.computes_iff P).mp hP)]
  set g : Fin (2 * m) → Fin m ⊕ Fin m := fun i ↦
    if h : i.val < m then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val - m, by omega⟩
  have hiff : ¬Function.Injective (Sum.elim A B ∘ g) ↔ ∃ i j : Fin m, A i = B j := by
    constructor
    · intro hnot
      simp only [Function.Injective, not_forall] at hnot
      rcases hnot with ⟨u, v, heq, hne⟩
      dsimp only [Function.comp_apply, g] at heq
      by_cases hu : u.val < m <;> by_cases hv : v.val < m
      · rw [dite_eq_left hu, dite_eq_left hv] at heq
        have hv : u.val = v.val := congrArg (Fin.val (n := m)) (hA heq)
        exact absurd (Fin.ext hv) hne
      · rw [dite_eq_left hu, dite_eq_right hv] at heq
        exact ⟨⟨u.val, hu⟩, ⟨v.val - m, by omega⟩, heq⟩
      · rw [dite_eq_right hu, dite_eq_left hv] at heq
        exact ⟨⟨v.val, hv⟩, ⟨u.val - m, by omega⟩, heq.symm⟩
      · rw [dite_eq_right hu, dite_eq_right hv] at heq
        have hsub : u.val - m = v.val - m := congrArg (Fin.val (n := m)) (hB heq)
        exact absurd (Fin.ext (by omega)) hne
    · rintro ⟨i, j, hij⟩ hinj
      let u : Fin (2 * m) := ⟨i.val, by omega⟩
      let v : Fin (2 * m) := ⟨m + j.val, by omega⟩
      have huv : (Sum.elim A B ∘ g) u = (Sum.elim A B ∘ g) v := by
        have hu : u.val < m := i.isLt
        have hv : ¬(v.val < m) := by dsimp [v]; omega
        have hsub : (⟨v.val - m, by dsimp [v]; omega⟩ : Fin m) = j := by ext; dsimp [v]; omega
        dsimp only [Function.comp_apply, g]
        rw [dite_eq_left hu, dite_eq_right hv, hsub]
        exact hij
      have heq := congrArg Fin.val (hinj huv)
      dsimp [u, v] at heq
      omega
  by_cases hex : ∃ i j : Fin m, A i = B j
  · have hld : listDistinctness (Sum.elim A B) = true :=
      listDistinctness_eq_true_iff.mpr hex
    have hed : elementDistinctness (Sum.elim A B ∘ g) = false :=
      elementDistinctness_eq_false_iff.mpr (hiff.mpr hex)
    rw [hld, hed]; rfl
  · have hld : listDistinctness (Sum.elim A B) = false :=
      listDistinctness_eq_false_iff.mpr (by push Not at hex; exact hex)
    have hed : elementDistinctness (Sum.elim A B ∘ g) = true :=
      elementDistinctness_eq_true_iff.mpr (by by_contra hn; exact hex (hiff.mp hn))
    rw [hld, hed]; rfl

/-! ### Dyadic sub-square collisions on `Fin (2 ^ K) × Fin (2 ^ K)` -/

/-- The subset of `setCollision A B` lying in the square `[s, s + ℓ) × [s', s' + ℓ)`. -/
@[expose]
def squareCollisions {N : ℕ} {E : Type*} [DecidableEq E]
    (A B : Fin N → E) (ℓ s s' : ℕ) : Finset (Fin N × Fin N × E) :=
  (setCollision A B).filter fun t ↦
    s ≤ t.1.val ∧ t.1.val < s + ℓ ∧ s' ≤ t.2.1.val ∧ t.2.1.val < s' + ℓ

/-- The root square `[0, N) × [0, N)` equals the full `setCollision A B`. -/
theorem squareCollisions_full {N : ℕ} {E : Type*} [DecidableEq E] (A B : Fin N → E) :
    squareCollisions A B N 0 0 = setCollision A B :=
  Finset.filter_eq_self.mpr fun t _ ↦ ⟨Nat.zero_le _, by simp, Nat.zero_le _, by simp⟩

/-- A `1 × 1` square `[s, s + 1) × [s', s' + 1)` contains `{(s, s', A s)}` if `A s = B s'`, and
`∅` otherwise. -/
theorem squareCollisions_one {N : ℕ} {E : Type*} [DecidableEq E] (A B : Fin N → E)
    {s s' : ℕ} (hs : s < N) (hs' : s' < N) :
    squareCollisions A B 1 s s' =
      if A ⟨s, hs⟩ = B ⟨s', hs'⟩ then {(⟨s, hs⟩, ⟨s', hs'⟩, A ⟨s, hs⟩)} else ∅ := by
  ext ⟨i, j, d⟩
  simp only [squareCollisions, Finset.mem_filter, mem_setCollision_iff]
  by_cases heq : A ⟨s, hs⟩ = B ⟨s', hs'⟩
  · rw [ite_eq_left heq, Finset.mem_singleton, Prod.mk.injEq, Prod.mk.injEq, Fin.ext_iff,
      Fin.ext_iff]
    dsimp only
    constructor
    · rintro ⟨⟨ha, _⟩, h1, h2, h3, h4⟩
      have hie : i = ⟨s, hs⟩ := Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp h2) h1)
      have hje : j = ⟨s', hs'⟩ := Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp h4) h3)
      subst hie; subst hje
      exact ⟨rfl, rfl, ha.symm⟩
    · rintro ⟨hi, hj, rfl⟩
      have hie : i = ⟨s, hs⟩ := Fin.ext hi
      have hje : j = ⟨s', hs'⟩ := Fin.ext hj
      subst hie; subst hje
      exact ⟨⟨rfl, heq.symm⟩, le_rfl, Nat.lt_succ_self _, le_rfl, Nat.lt_succ_self _⟩
  · rw [ite_eq_right heq]
    refine ⟨?_, fun h ↦ (Finset.notMem_empty _ h).elim⟩
    rintro ⟨⟨ha, hb⟩, h1, h2, h3, h4⟩
    have hie : i = ⟨s, hs⟩ := Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp h2) h1)
    have hje : j = ⟨s', hs'⟩ := Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp h4) h3)
    subst hie; subst hje
    exact (heq (ha.trans hb.symm)).elim

/-- Row offset (`0` or `1`) of quadrant `q : Fin 4`. -/
@[expose]
def quadRow (q : Fin 4) : ℕ := q.val / 2

/-- Column offset (`0` or `1`) of quadrant `q : Fin 4`. -/
@[expose]
def quadCol (q : Fin 4) : ℕ := q.val % 2

/-- A `(2 * ℓ) × (2 * ℓ)` square partitions into its four pairwise-disjoint `ℓ × ℓ` quadrants. -/
theorem squareCollisions_two_mul {N : ℕ} {E : Type*} [DecidableEq E] (A B : Fin N → E)
    (ℓ s s' : ℕ) :
    squareCollisions A B (2 * ℓ) s s' =
      Finset.univ.biUnion fun q : Fin 4 ↦
        squareCollisions A B ℓ (s + quadRow q * ℓ) (s' + quadCol q * ℓ) := by
  ext ⟨i, j, d⟩
  simp only [squareCollisions, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hmem, h1, h2, h3, h4⟩
    let qr : ℕ := if i.val < s + ℓ then 0 else 1
    let qc : ℕ := if j.val < s' + ℓ then 0 else 1
    have hq_lt : 2 * qr + qc < 4 := by dsimp [qr, qc]; split_ifs <;> omega
    refine ⟨⟨2 * qr + qc, hq_lt⟩, hmem, ?_⟩
    have hr : quadRow ⟨2 * qr + qc, hq_lt⟩ = qr := by dsimp [quadRow, qr, qc]; split_ifs <;> omega
    have hc : quadCol ⟨2 * qr + qc, hq_lt⟩ = qc := by dsimp [quadCol, qr, qc]; split_ifs <;> omega
    rw [hr, hc]
    dsimp [qr, qc]
    split_ifs <;> omega
  · rintro ⟨q, hmem, h1, h2, h3, h4⟩
    have hqr : quadRow q ≤ 1 := by dsimp [quadRow]; omega
    have hqc : quadCol q ≤ 1 := by dsimp [quadCol]; omega
    have : quadRow q * ℓ ≤ ℓ := by simpa using Nat.mul_le_mul_right ℓ hqr
    have : quadCol q * ℓ ≤ ℓ := by simpa using Nat.mul_le_mul_right ℓ hqc
    exact ⟨hmem, by omega, by omega, by omega, by omega⟩

/-- The four `ℓ × ℓ` child quadrants of `(s, s')` are pairwise disjoint. -/
theorem pairwiseDisjoint_squareCollisions_quad {N : ℕ} {E : Type*} [DecidableEq E]
    (A B : Fin N → E) (ℓ s s' : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin 4))
      (fun q ↦ squareCollisions A B ℓ (s + quadRow q * ℓ) (s' + quadCol q * ℓ)) := by
  intro q₁ _ q₂ _ hne
  refine Finset.disjoint_left.mpr fun t h1 h2 ↦ hne ?_
  rcases (Finset.mem_filter.mp h1).2 with ⟨a1, a2, a3, a4⟩
  rcases (Finset.mem_filter.mp h2).2 with ⟨b1, b2, b3, b4⟩
  have hℓ : 0 < ℓ := by omega
  have hr : quadRow q₁ = quadRow q₂ := by
    by_contra h
    rcases lt_or_gt_of_ne h with hlt | hlt
    · have : (quadRow q₁ + 1) * ℓ ≤ quadRow q₂ * ℓ := Nat.mul_le_mul_right ℓ hlt
      rw [add_mul, one_mul] at this; omega
    · have : (quadRow q₂ + 1) * ℓ ≤ quadRow q₁ * ℓ := Nat.mul_le_mul_right ℓ hlt
      rw [add_mul, one_mul] at this; omega
  have hc : quadCol q₁ = quadCol q₂ := by
    by_contra h
    rcases lt_or_gt_of_ne h with hlt | hlt
    · have : (quadCol q₁ + 1) * ℓ ≤ quadCol q₂ * ℓ := Nat.mul_le_mul_right ℓ hlt
      rw [add_mul, one_mul] at this; omega
    · have : (quadCol q₂ + 1) * ℓ ≤ quadCol q₁ * ℓ := Nat.mul_le_mul_right ℓ hlt
      rw [add_mul, one_mul] at this; omega
  dsimp [quadRow, quadCol] at hr hc
  exact Fin.ext (by omega)

/-- Sub-slice `Fin ℓ ⊕ Fin ℓ → E` corresponding to `[s, s + ℓ) × [s', s' + ℓ)`. -/
@[expose]
def subSliceInput {N : ℕ} {E : Type*} (x : Fin N ⊕ Fin N → E) (ℓ s s' : ℕ)
    (hs : s + ℓ ≤ N) (hs' : s' + ℓ ≤ N) : Fin ℓ ⊕ Fin ℓ → E
  | Sum.inl i => x (Sum.inl ⟨s + i.val, by omega⟩)
  | Sum.inr j => x (Sum.inr ⟨s' + j.val, by omega⟩)

/-- `listDistinctness` on `subSliceInput` equals `true` iff `squareCollisions` is nonempty. -/
theorem listDistinctness_subSlice_eq_true_iff {N : ℕ} {E : Type*} [DecidableEq E]
    (A B : Fin N → E) {ℓ s s' : ℕ} (hs : s + ℓ ≤ N) (hs' : s' + ℓ ≤ N) :
    listDistinctness (subSliceInput (Sum.elim A B) ℓ s s' hs hs') = true ↔
      (squareCollisions A B ℓ s s').Nonempty := by
  rw [listDistinctness_eq_true_iff]
  constructor
  · rintro ⟨i, j, hij⟩
    dsimp only [subSliceInput, Sum.elim_inl, Sum.elim_inr] at hij
    have hi := i.isLt; have hj := j.isLt
    exact ⟨(⟨s + i.val, by omega⟩, ⟨s' + j.val, by omega⟩, A ⟨s + i.val, by omega⟩),
      Finset.mem_filter.mpr ⟨mem_setCollision_iff.mpr ⟨rfl, hij.symm⟩,
        by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩⟩
  · rintro ⟨⟨i, j, d⟩, ht⟩
    rcases Finset.mem_filter.mp ht with ⟨hmem, h1, h2, h3, h4⟩
    rcases mem_setCollision_iff.mp hmem with ⟨ha, hb⟩
    have h1' : s ≤ i.val := h1; have h2' : i.val < s + ℓ := h2
    have h3' : s' ≤ j.val := h3; have h4' : j.val < s' + ℓ := h4
    refine ⟨⟨i.val - s, by omega⟩, ⟨j.val - s', by omega⟩, ?_⟩
    dsimp only [subSliceInput, Sum.elim_inl, Sum.elim_inr]
    have hi : (⟨s + (i.val - s), by omega⟩ : Fin N) = i := Fin.ext (Nat.add_sub_of_le h1')
    have hj : (⟨s' + (j.val - s'), by omega⟩ : Fin N) = j := Fin.ext (Nat.add_sub_of_le h3')
    rw [hi, hj, ha, hb]

/-! ### Algorithm 2 (`\label{alg2}`, `main.tex:348-365`) as a finite-state `AdaptiveQueryMachine` -/

/-- Local control phase of Algorithm 2 at the current dyadic square `(len, digits)`:
* `inl ()`: leaf phase 1 (`len = K`, `ℓ = 1`) — query `A[s]`;
* `inr (inl val)`: leaf phase 2 — query `B[s']`, emit `(s, s', val)` if equal, and advance;
* `inr (inr (τ, v))`: internal node (`len < K`, `ℓ = 2^(K - len) ≥ 2`) — execute step `τ` of
  the level-`(K - len)` `ListDistinctness` decision branching program from state `v`. -/
private abbrev Alg2Phase (E : Type*) (Tmax W : ℕ) :=
  Unit ⊕ E ⊕ (Fin (Tmax + 1) × Fin W)

/-- Complete finite state space of Algorithm 2 on `N = 2 ^ K` with quota `k`:
`(halted, depth, quadDigits, emittedCount, phase)`. Cardinality is
`2 * (K + 1) * 4 ^ K * (k + 1) * (1 + |E| + (Tmax + 1) * W) = 2 ^ Õ(1)`. -/
private abbrev Alg2State (K k Tmax W : ℕ) (E : Type*) :=
  Bool × Fin (K + 1) × (Fin K → Fin 4) × Fin (k + 1) × Alg2Phase E Tmax W

/-- Top-left coordinates `(s, s')` of the dyadic square at depth `d ≤ K` encoded by the first
`d` entries of `digits : Fin K → Fin 4`. -/
private def alg2Coord (K : ℕ) (digits : Fin K → Fin 4) : (d : ℕ) → d ≤ K → ℕ × ℕ
  | 0, _ => (0, 0)
  | d + 1, hd =>
    let p := alg2Coord K digits d (Nat.le_of_succ_le hd)
    let q := digits ⟨d, hd⟩
    let half := 2 ^ (K - (d + 1))
    (p.1 + quadRow q * half, p.2 + quadCol q * half)

private theorem alg2Coord_bound (K : ℕ) (digits : Fin K → Fin 4) :
    ∀ (d : ℕ) (hd : d ≤ K),
      (alg2Coord K digits d hd).1 + 2 ^ (K - d) ≤ 2 ^ K ∧
      (alg2Coord K digits d hd).2 + 2 ^ (K - d) ≤ 2 ^ K
  | 0, _ => by simp [alg2Coord]
  | d + 1, hd => by
    obtain ⟨h1, h2⟩ := alg2Coord_bound K digits d (Nat.le_of_succ_le hd)
    have hpow : 2 ^ (K - d) = 2 * 2 ^ (K - (d + 1)) := by
      rw [show K - d = (K - (d + 1)) + 1 by omega, pow_succ']
    set q := digits ⟨d, hd⟩
    have hqr : quadRow q * 2 ^ (K - (d + 1)) ≤ 2 ^ (K - (d + 1)) := by
      simpa using Nat.mul_le_mul_right (2 ^ (K - (d + 1))) (show quadRow q ≤
        1 by dsimp [quadRow]; omega)
    have hqc : quadCol q * 2 ^ (K - (d + 1)) ≤ 2 ^ (K - (d + 1)) := by
      simpa using Nat.mul_le_mul_right (2 ^ (K - (d + 1))) (show quadCol q ≤
        1 by dsimp [quadCol]; omega)
    change (alg2Coord K digits d _).1 + quadRow q * 2 ^ (K - (d + 1)) + 2 ^ (K - (d + 1)) ≤ _ ∧
      (alg2Coord K digits d _).2 + quadCol q * 2 ^ (K - (d + 1)) + 2 ^ (K - (d + 1)) ≤ _
    exact ⟨by omega, by omega⟩

private theorem alg2Coord_congr (K : ℕ) {dig₁ dig₂ : Fin K → Fin 4} :
    ∀ (d : ℕ) (hd : d ≤ K), (∀ i : Fin K, i.val < d → dig₁ i = dig₂ i) →
      alg2Coord K dig₁ d hd = alg2Coord K dig₂ d hd
  | 0, _, _ => rfl
  | d + 1, hd, h => by
    dsimp only [alg2Coord]
    rw [alg2Coord_congr K d (Nat.le_of_succ_le hd) (fun i hi ↦ h i (Nat.lt_succ_of_lt hi)),
      h ⟨d, hd⟩ (Nat.lt_succ_self d)]

/-- Pop trailing `3`s from depth `d` and increment the deepest `< 3` quadrant digit (zeroing
popped slots so the resulting canonical state depends only on the prefix). -/
private def alg2Pop (K : ℕ) : (d : ℕ) → d ≤ K → (Fin K → Fin 4) →
    Option (Fin (K + 1) × (Fin K → Fin 4))
  | 0, _, _ => none
  | d + 1, hd, dig =>
    let idx : Fin K := ⟨d, hd⟩
    let q := dig idx
    if hq : q.val + 1 < 4 then
      some (⟨d + 1, Nat.succ_lt_succ hd⟩, Function.update dig idx ⟨q.val + 1, hq⟩)
    else
      alg2Pop K d (Nat.le_of_succ_le hd) (Function.update dig idx 0)

/-- Construct the entry state for visiting the dyadic square `(d, dig)` with emitted count `c`. -/
private def alg2Enter {K k Tmax W : ℕ} {E : Type*} (_hWpos : 0 < W)
    (startOf : (h : ℕ) → 1 ≤ h → h ≤ K → Fin W)
    (d : Fin (K + 1)) (dig : Fin K → Fin 4) (c : Fin (k + 1)) :
    Alg2State K k Tmax W E :=
  if hd : d.val = K then
    (false, d, dig, c, Sum.inl ())
  else
    let h := K - d.val
    (false, d, dig, c, Sum.inr (Sum.inr (0, startOf h (by omega) (Nat.sub_le K d.val))))

/-- Construct the exit state upon finishing `(d, dig)` with updated emitted count `c`. -/
private def alg2Exit {K k Tmax W : ℕ} {E : Type*} (hWpos : 0 < W)
    (startOf : (h : ℕ) → 1 ≤ h → h ≤ K → Fin W)
    (d : Fin (K + 1)) (dig : Fin K → Fin 4) (c : Fin (k + 1)) :
    Alg2State K k Tmax W E :=
  if c.val = k then
    (true, 0, (fun _ ↦ 0), c, Sum.inl ())
  else
    match alg2Pop K d.val (Nat.le_of_lt_succ d.isLt) dig with
    | none => (true, 0, (fun _ ↦ 0), c, Sum.inl ())
    | some (d', dig') => alg2Enter hWpos startOf d' dig' c

/-- **Core Algorithm 2 Machine on Dyadic Lists (`\label{alg2}`, `main.tex:348-365, 422`).**
Given `K, k, S₀, Tmax : ℕ` (`1 ≤ k`) and, for every height `1 ≤ h ≤ K` (interval length `2 ^ h`),
a deterministic decision branching program `P h` of space `S₀` and time `T_h ≤ Tmax` deciding
`ListDistinctness` on all sub-slices of `(A, B : Fin (2 ^ K) → E)`, produces a finite-state
`AdaptiveQueryMachine` of state cardinality
`2 * (K + 1) * 4 ^ K * (k + 1) * (1 + |E| + (Tmax + 1) * 2 ^ S₀)` that halts on `(A, B)` in at
most `2 * min (4 ^ K) (4 * m + 4) + ∑_{h=1}^K min (4 ^ (K - h)) (4 * m + 4) * (T_h + 1)` steps,
emitting a duplicate-free list of `m = min k |setCollision A B|` cross-list collisions. -/
theorem exists_alg2_dyadic_machine {K k S₀ Tmax : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (hk : 1 ≤ k)
    (Tlev : ℕ → ℕ) (hTlev : ∀ h, 1 ≤ h → h ≤ K → Tlev h ≤ Tmax)
    (P : (h : ℕ) → DecisionBranchingProgram (Fin (2 ^ h) ⊕ Fin (2 ^ h)) E)
    (hPTS : ∀ h, 1 ≤ h → h ≤ K → (P h).HasTimeSpace S₀ (Tlev h)) :
    ∃ (σ : Type) (_ : Fintype σ)
      (M : AdaptiveQueryMachine σ (Fin (2 ^ K) ⊕ Fin (2 ^ K)) E
        (Fin (2 ^ K) × Fin (2 ^ K) × E)),
      Fintype.card σ =
        2 * (K + 1) * 4 ^ K * (k + 1) * (1 + Fintype.card E + (Tmax + 1) * 2 ^ S₀) ∧
      ∀ (A B : Fin (2 ^ K) → E),
        (∀ (h s s' : ℕ) (hs : s + 2 ^ h ≤ 2 ^ K) (hs' : s' + 2 ^ h ≤ 2 ^ K),
          1 ≤ h → h ≤ K →
          (P h).eval (subSliceInput (Sum.elim A B) (2 ^ h) s s' hs hs') =
            listDistinctness (subSliceInput (Sum.elim A B) (2 ^ h) s s' hs hs')) →
        let m := min k (setCollision A B).card
        ∃ (t : ℕ) (sf : σ) (out : List (Fin (2 ^ K) × Fin (2 ^ K) × E)),
          M.runSteps (Sum.elim A B) t M.init = (sf, out) ∧
          M.halted sf = true ∧
          out.Nodup ∧
          out.toFinset ⊆ setCollision A B ∧
          out.length = m ∧
          t ≤ 2 * min (4 ^ K) (4 * m + 4) +
            ∑ h ∈ Finset.Icc 1 K, min (4 ^ (K - h)) (4 * m + 4) * (Tlev h + 1) := by
  let N : ℕ := 2 ^ K
  have hNpos : 0 < N := Nat.two_pow_pos K
  let W : ℕ := 2 ^ S₀
  have hWpos : 0 < W := Nat.two_pow_pos S₀
  let σ := Alg2State K k Tmax W E
  have hPW : ∀ h, 1 ≤ h → h ≤ K → ∀ τ, (P h).width τ ≤ W :=
    fun h h1 h2 τ ↦ ((TerminalBranchingProgram.hasTimeSpace_iff _).mp (hPTS h h1 h2)).2 τ
  have hPT : ∀ h, 1 ≤ h → h ≤ K → (P h).time ≤ Tlev h :=
    fun h h1 h2 ↦ ((TerminalBranchingProgram.hasTimeSpace_iff _).mp (hPTS h h1 h2)).1
  let startOf : (h : ℕ) → 1 ≤ h → h ≤ K → Fin W := fun h h1 h2 ↦
    ((P h).start).castLE (hPW h h1 h2 0)
  let dummyIdx : Fin N ⊕ Fin N := Sum.inl ⟨0, hNpos⟩
  let liftQuery : (h s s' : ℕ) → s + 2 ^ h ≤ N → s' + 2 ^ h ≤ N →
      Fin (2 ^ h) ⊕ Fin (2 ^ h) → Fin N ⊕ Fin N := fun h s s' hs hs' q ↦
    match q with
    | Sum.inl i => Sum.inl ⟨s + i.val, by omega⟩
    | Sum.inr j => Sum.inr ⟨s' + j.val, by omega⟩
  let M : AdaptiveQueryMachine σ (Fin N ⊕ Fin N) E (Fin N × Fin N × E) :=
    { init := alg2Enter hWpos startOf 0 (fun _ ↦ 0) 0
      halted := fun st ↦ st.1
      nextQuery := fun ⟨_, d, dig, _, ph⟩ ↦
        let hd : d.val ≤ K := Nat.le_of_lt_succ d.isLt
        let coord := alg2Coord K dig d.val hd
        let hb := alg2Coord_bound K dig d.val hd
        match ph with
        | Sum.inl () =>
          if hEq : d.val = K then
            Sum.inl ⟨coord.1, by
              have h1 : coord.1 + 2 ^ (K - d.val) ≤ N := hb.1
              rw [hEq, Nat.sub_self, pow_zero] at h1; omega⟩
          else dummyIdx
        | Sum.inr (Sum.inl _) =>
          if hEq : d.val = K then
            Sum.inr ⟨coord.2, by
              have h2 : coord.2 + 2 ^ (K - d.val) ≤ N := hb.2
              rw [hEq, Nat.sub_self, pow_zero] at h2; omega⟩
          else dummyIdx
        | Sum.inr (Sum.inr (τ, v)) =>
          if hlt : d.val < K then
            let h := K - d.val
            if hτ : τ.val < (P h).time then
              let q0 : Fin (2 ^ h) ⊕ Fin (2 ^ h) := Sum.inl ⟨0, Nat.two_pow_pos h⟩
              liftQuery h coord.1 coord.2 hb.1 hb.2 ((P h).queryUniform W q0 ⟨τ.val, hτ⟩ v)
            else dummyIdx
          else dummyIdx
      transition := fun ⟨_, d, dig, c, ph⟩ sym ↦
        match ph with
        | Sum.inl () => (false, d, dig, c, Sum.inr (Sum.inl sym))
        | Sum.inr (Sum.inl val) =>
          let c' : Fin (k + 1) :=
            if val = sym then (if hc : c.val < k then ⟨c.val + 1, by omega⟩ else c) else c
          alg2Exit hWpos startOf d dig c'
        | Sum.inr (Sum.inr (τ, v)) =>
          if hlt : d.val < K then
            let h := K - d.val
            have hh1 : 1 ≤ h := by omega
            have hhK : h ≤ K := Nat.sub_le K d.val
            if hτ : τ.val < (P h).time then
              have hτmax : τ.val + 1 < Tmax + 1 := by
                have := (hPT h hh1 hhK).trans (hTlev h hh1 hhK); omega
              let v' := (P h).stepUniform W (hPW h hh1 hhK) ⟨τ.val, hτ⟩ v sym
              (false, d, dig, c, Sum.inr (Sum.inr (⟨τ.val + 1, hτmax⟩, v')))
            else
              -- Terminal check: if `LD = true`, push quadrant `0`; else pop/advance!
              if (P h).outputUniform W false v = true then
                let dig' := Function.update dig ⟨d.val, hlt⟩ 0
                alg2Enter hWpos startOf ⟨d.val + 1, Nat.succ_lt_succ hlt⟩ dig' c
              else
                alg2Exit hWpos startOf d dig c
          else alg2Exit hWpos startOf d dig c
      emitOn := fun ⟨_, d, dig, _, ph⟩ sym ↦
        match ph with
        | Sum.inr (Sum.inl val) =>
          if hEq : d.val = K then
            if val = sym then
              let hd : d.val ≤ K := Nat.le_of_lt_succ d.isLt
              let coord := alg2Coord K dig d.val hd
              let hb := alg2Coord_bound K dig d.val hd
              have hs : coord.1 < N := by
                have h1 : coord.1 + 2 ^ (K - d.val) ≤ N :=
                  hb.1; rw [hEq, Nat.sub_self, pow_zero] at h1; omega
              have hs' : coord.2 < N := by
                have h2 : coord.2 + 2 ^ (K - d.val) ≤ N :=
                  hb.2; rw [hEq, Nat.sub_self, pow_zero] at h2; omega
              [(⟨coord.1, hs⟩, ⟨coord.2, hs'⟩, val)]
            else []
          else []
        | _ => [] }
  have hcard : Fintype.card σ =
      2 * (K + 1) * 4 ^ K * (k + 1) * (1 + Fintype.card E + (Tmax + 1) * W) := by
    dsimp only [σ, Alg2State, Alg2Phase]
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_pi,
      Finset.prod_const, Finset.card_univ, Fintype.card_sum, Fintype.card_unit]
    ring
  refine ⟨σ, inferInstance, M, by simpa [W] using hcard, fun A B hP_ok ↦ ?_⟩
  let x := Sum.elim A B
  -- Helper: running `P h` inside `M` takes `(P h).time + 1` steps, emits `[]`, and branches on
  -- `LD`.
  have hrun_LD : ∀ (d : Fin (K + 1)) (hlt : d.val < K) (dig : Fin K → Fin 4) (c : Fin (k + 1)),
      let h := K - d.val
      let coord := alg2Coord K dig d.val hlt.le
      let hb := alg2Coord_bound K dig d.val hlt.le
      let res := listDistinctness (subSliceInput x (2 ^ h) coord.1 coord.2 hb.1 hb.2)
      M.runSteps x ((P h).time + 1) (alg2Enter hWpos startOf d dig c) =
        ((if res = true then
            alg2Enter hWpos startOf ⟨d.val + 1, Nat.succ_lt_succ hlt⟩
              (Function.update dig ⟨d.val, hlt⟩ 0) c
          else alg2Exit hWpos startOf d dig c), []) := by
    intro d hlt dig c h coord hb res
    have hh1 : 1 ≤ h := by dsimp [h]; omega
    have hhK : h ≤ K := Nat.sub_le K d.val
    let sub := subSliceInput x (2 ^ h) coord.1 coord.2 hb.1 hb.2
    have hPtime_max : (P h).time ≤ Tmax := (hPT h hh1 hhK).trans (hTlev h hh1 hhK)
    have hloop : ∀ (rem : ℕ), rem ≤ (P h).time →
        let τ := (P h).time - rem
        M.runSteps x (rem + 1)
          (false, d, dig, c,
            Sum.inr (Sum.inr (⟨τ, by omega⟩,
              ((P h).stateAt sub ⟨τ, by omega⟩).castLE (hPW h hh1 hhK _)))) =
        ((if (P h).eval sub = true then
            alg2Enter hWpos startOf ⟨d.val + 1, Nat.succ_lt_succ hlt⟩
              (Function.update dig ⟨d.val, hlt⟩ 0) c
          else alg2Exit hWpos startOf d dig c), []) := by
      intro rem
      induction rem with
      | zero =>
        intro _
        change M.runSteps x 1 (false, d, dig, c,
          Sum.inr (Sum.inr (⟨(P h).time, by omega⟩,
            ((P h).stateAt sub (Fin.last (P h).time)).castLE (hPW h hh1 hhK _)))) = _
        rw [AdaptiveQueryMachine.runSteps_succ, AdaptiveQueryMachine.runSteps_zero]
        have hnτ : ¬((P h).time < (P h).time) := Nat.lt_irrefl _
        set stEnd : σ := (false, d, dig, c,
          Sum.inr (Sum.inr (⟨(P h).time, by omega⟩,
            ((P h).stateAt sub (Fin.last (P h).time)).castLE (hPW h hh1 hhK _))))
        change (M.transition stEnd (x (M.nextQuery stEnd)),
          M.emitOn stEnd (x (M.nextQuery stEnd)) ++ []) = _
        dsimp only [stEnd, M]
        dsimp only [h] at hnτ ⊢
        simp only [hlt, ↓reduceDIte, hnτ, List.append_nil]
        have hout : (P (K - d.val)).outputUniform W false
            (((P (K - d.val)).stateAt sub (Fin.last (P (K - d.val)).time)).castLE
              (hPW h hh1 hhK _)) =
            (P (K - d.val)).eval sub :=
          (P h).outputUniform_stateAt W (hPW h hh1 hhK) false sub
        rw [hout]
      | succ rem ih =>
        intro hrem
        let τ₀ : Fin (P h).time := ⟨(P h).time - (rem + 1), by omega⟩
        have hτlt : τ₀.val < (P h).time := τ₀.isLt
        have hst1 : M.stepState x
            (false, d, dig, c,
              Sum.inr (Sum.inr (⟨τ₀.val, by omega⟩,
                ((P h).stateAt sub τ₀.castSucc).castLE (hPW h hh1 hhK _)))) =
            (false, d, dig, c,
              Sum.inr (Sum.inr (⟨(P h).time - rem, by omega⟩,
                ((P h).stateAt sub ⟨(P h).time - rem, by omega⟩).castLE (hPW h hh1 hhK _)))) := by
          set stCur : σ := (false, d, dig, c,
            Sum.inr (Sum.inr (⟨τ₀.val, by omega⟩,
              ((P h).stateAt sub τ₀.castSucc).castLE (hPW h hh1 hhK _))))
          change M.transition stCur (x (M.nextQuery stCur)) = _
          dsimp only [stCur, M]
          dsimp only [h] at hτlt ⊢
          simp only [hlt, ↓reduceDIte, hτlt,
            TerminalBranchingProgram.stepUniform_castLE]
          have hqu : x (liftQuery (K - d.val)
              (alg2Coord K dig d.val (Nat.le_of_lt_succ d.isLt)).1
              (alg2Coord K dig d.val (Nat.le_of_lt_succ d.isLt)).2
              (alg2Coord_bound K dig d.val (Nat.le_of_lt_succ d.isLt)).1
              (alg2Coord_bound K dig d.val (Nat.le_of_lt_succ d.isLt)).2
              ((P (K - d.val)).queryUniform W (Sum.inl ⟨0, Nat.two_pow_pos _⟩) ⟨τ₀.val, hτlt⟩
                (((P (K - d.val)).stateAt sub τ₀.castSucc).castLE
                  (hPW (K - d.val) hh1 hhK τ₀.castSucc)))) =
              sub ((P (K - d.val)).query τ₀ ((P (K - d.val)).stateAt sub τ₀.castSucc)) := by
            rw [TerminalBranchingProgram.queryUniform_castLE]
            change x (liftQuery h coord.1 coord.2 hb.1 hb.2
              ((P h).query τ₀ ((P h).stateAt sub τ₀.castSucc))) = _
            cases (P h).query τ₀ ((P h).stateAt sub τ₀.castSucc) <;> rfl
          rw [hqu]
          have hidx : τ₀.val + 1 = (P h).time - rem := by dsimp [τ₀]; omega
          have hsucc : τ₀.succ = ⟨(P h).time - rem, by omega⟩ := Fin.ext hidx
          have hsc := (P h).stateAt_succ sub τ₀
          refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl
            (congrArg (fun z ↦ Sum.inr (Sum.inr z)) (Prod.ext (Fin.ext hidx) ?_)))))
          have hstep_eq : ((P h).step τ₀ ((P h).stateAt sub τ₀.castSucc)
              (sub ((P h).query τ₀ ((P h).stateAt sub τ₀.castSucc)))).castLE
                (hPW h hh1 hhK τ₀.succ) =
              ((P h).stateAt sub τ₀.succ).castLE (hPW h hh1 hhK τ₀.succ) := by
            rw [← hsc]
          refine hstep_eq.trans (Fin.ext ?_)
          simp only [Fin.val_castLE]
          exact congrArg (fun idx ↦ ((P h).stateAt sub idx).val) hsucc
        have hem1 : M.stepEmit x
            (false, d, dig, c,
              Sum.inr (Sum.inr (⟨τ₀.val, by omega⟩,
                ((P h).stateAt sub τ₀.castSucc).castLE (hPW h hh1 hhK _)))) = [] := rfl
        change M.runSteps x ((rem + 1) + 1)
          (false, d, dig, c, Sum.inr (Sum.inr (⟨τ₀.val, by omega⟩,
            ((P h).stateAt sub τ₀.castSucc).castLE (hPW h hh1 hhK _)))) = _
        rw [AdaptiveQueryMachine.runSteps_succ, hem1, List.nil_append, hst1,
          ih (Nat.le_of_succ_le hrem)]
    have h0 := hloop (P h).time le_rfl
    have hst0 : ((false, d, dig, c,
          Sum.inr (Sum.inr (⟨(P h).time - (P h).time, by omega⟩,
            ((P h).stateAt sub ⟨(P h).time - (P h).time, by omega⟩).castLE
              (hPW h hh1 hhK _)))) : σ) =
        alg2Enter (E := E) hWpos startOf d dig c := by
      have hz : (⟨(P h).time - (P h).time,
          Nat.lt_succ_of_le (Nat.sub_le (P h).time (P h).time)⟩ :
          Fin ((P h).time + 1)) = 0 := Fin.ext (Nat.sub_self _)
      dsimp only [alg2Enter]
      simp only [Nat.ne_of_lt hlt, ↓reduceDIte, Prod.mk.injEq, true_and]
      refine congrArg (fun z ↦ Sum.inr (Sum.inr z))
        (Prod.ext (Fin.ext (Nat.sub_self _)) (Fin.ext ?_))
      simp only [Fin.val_castLE, startOf]
      rw [hz, TerminalBranchingProgram.stateAt_zero]
    rw [← hst0, h0, hP_ok h coord.1 coord.2 hb.1 hb.2 hh1 hhK]
  -- Structural induction on subtree height `h : ℕ` (`h ≤ K`, `d = K - h`)!
  have hsubtree : ∀ (h : ℕ) (hhK : h ≤ K) (d : Fin (K + 1)) (hd : d.val = K - h)
      (dig : Fin K → Fin 4) (hzero : ∀ i : Fin K, d.val ≤ i.val → dig i = 0)
      (c : Fin (k + 1)) (hc : c.val < k),
      let coord := alg2Coord K dig d.val (by omega)
      let Csub := squareCollisions A B (2 ^ h) coord.1 coord.2
      let m := min (k - c.val) Csub.card
      ∃ (t : ℕ) (out : List (Fin N × Fin N × E)) (calls : ℕ → ℕ),
        M.runSteps x t (alg2Enter hWpos startOf d dig c) =
          (alg2Exit hWpos startOf d dig ⟨c.val + m, by omega⟩, out) ∧
        out.Nodup ∧
        out.toFinset ⊆ Csub ∧
        out.length = m ∧
        calls h ≤ 1 ∧
        (∀ r < h, calls r ≤ 4 ^ (h - r) ∧
          calls r ≤ (if c.val + m < k then 4 * m else 4 * m + 4)) ∧
        t ≤ 2 * calls 0 + ∑ r ∈ Finset.Icc 1 h, calls r * (Tlev r + 1) := by
    intro h
    induction h with
    | zero =>
      intro hhK d hd dig _ c hc coord Csub m
      have hdK : d.val = K := by omega
      have hb := alg2Coord_bound K dig d.val hdK.le
      have hs : coord.1 < N := by
        have h1 : coord.1 + 2 ^ (K - d.val) ≤ N :=
          hb.1; rw [hdK, Nat.sub_self, pow_zero] at h1; omega
      have hs' : coord.2 < N := by
        have h2 : coord.2 + 2 ^ (K - d.val) ≤ N :=
          hb.2; rw [hdK, Nat.sub_self, pow_zero] at h2; omega
      have hC1 : Csub = if A ⟨coord.1, hs⟩ = B ⟨coord.2, hs'⟩ then
          {(⟨coord.1, hs⟩, ⟨coord.2, hs'⟩, A ⟨coord.1, hs⟩)} else ∅ := by
        simpa [Csub, pow_zero] using squareCollisions_one A B hs hs'
      let calls : ℕ → ℕ := fun r ↦ if r = 0 then 1 else 0
      by_cases heq : A ⟨coord.1, hs⟩ = B ⟨coord.2, hs'⟩
      · have hm1 : m = 1 := by
          dsimp only [m]; rw [hC1, ite_eq_left heq, Finset.card_singleton]; omega
        refine ⟨2, [(⟨coord.1, hs⟩, ⟨coord.2, hs'⟩, A ⟨coord.1, hs⟩)], calls, ?_,
          List.nodup_singleton _, ?_, by simp [hm1], by simp [calls],
          fun r hr ↦ (Nat.not_lt_zero r hr).elim, by simp [calls]⟩
        · rw [AdaptiveQueryMachine.runSteps_succ, AdaptiveQueryMachine.runSteps_succ,
            AdaptiveQueryMachine.runSteps_zero]
          set st0 := alg2Enter (E := E) hWpos startOf d dig c
          change (let s1 := if M.halted st0 then st0 else M.transition st0 (x (M.nextQuery st0))
            (if M.halted s1 then s1 else M.transition s1 (x (M.nextQuery s1)),
             (if M.halted st0 then [] else M.emitOn st0 (x (M.nextQuery st0))) ++
             ((if M.halted s1 then [] else M.emitOn s1 (x (M.nextQuery s1))) ++ []))) = _
          dsimp only [st0, alg2Enter, M, x]
          have hA : ∀ h1, (⟨(alg2Coord K dig K le_rfl).1, h1⟩ : Fin N) = ⟨coord.1, hs⟩ :=
            fun _ ↦ Fin.ext (by dsimp [coord]; simp [hdK])
          have hB : ∀ h2, (⟨(alg2Coord K dig K le_rfl).2, h2⟩ : Fin N) = ⟨coord.2, hs'⟩ :=
            fun _ ↦ Fin.ext (by dsimp [coord]; simp [hdK])
          simp [hdK, hA, hB, heq, hc, hm1]
        · rw [hC1, ite_eq_left heq]; simp
      · have hm0 : m = 0 := by
          dsimp only [m]; rw [hC1, ite_eq_right heq, Finset.card_empty]; simp
        refine ⟨2, [], calls, ?_, List.nodup_nil, Finset.empty_subset _, by simp [hm0],
          by simp [calls], fun r hr ↦ (Nat.not_lt_zero r hr).elim, by simp [calls]⟩
        rw [AdaptiveQueryMachine.runSteps_succ, AdaptiveQueryMachine.runSteps_succ,
          AdaptiveQueryMachine.runSteps_zero]
        set st0 := alg2Enter (E := E) hWpos startOf d dig c
        change (let s1 := if M.halted st0 then st0 else M.transition st0 (x (M.nextQuery st0))
          (if M.halted s1 then s1 else M.transition s1 (x (M.nextQuery s1)),
           (if M.halted st0 then [] else M.emitOn st0 (x (M.nextQuery st0))) ++
           ((if M.halted s1 then [] else M.emitOn s1 (x (M.nextQuery s1))) ++ []))) = _
        dsimp only [st0, alg2Enter, M, x]
        have hA : ∀ h1, (⟨(alg2Coord K dig K le_rfl).1, h1⟩ : Fin N) = ⟨coord.1, hs⟩ :=
          fun _ ↦ Fin.ext (by dsimp [coord]; simp [hdK])
        have hB : ∀ h2, (⟨(alg2Coord K dig K le_rfl).2, h2⟩ : Fin N) = ⟨coord.2, hs'⟩ :=
          fun _ ↦ Fin.ext (by dsimp [coord]; simp [hdK])
        simp [hdK, hA, hB, heq, hm0]
    | succ h ih =>
      intro hhK d hd dig hzero c hc coord Csub m
      have hlt : d.val < K := by omega
      have hh_eq : K - d.val = h + 1 := by omega
      have hb := alg2Coord_bound K dig d.val hlt.le
      have hld_run := hrun_LD d hlt dig c
      dsimp only at hld_run
      have hPT_le : (P (K - d.val)).time + 1 ≤ Tlev (h + 1) + 1 := by
        rw [hh_eq]; exact Nat.succ_le_succ (hPT (h + 1) (by omega) hhK)
      by_cases hres :
          listDistinctness (subSliceInput x (2 ^ (K - d.val)) coord.1 coord.2 hb.1 hb.2) = true
      · -- Collision exists in `Csub` (`1 ≤ Csub.card`, so `1 ≤ m`): run up to 4 children!
        have hCne : Csub.Nonempty := by
          have h1 := (listDistinctness_subSlice_eq_true_iff A B hb.1 hb.2).mp hres
          rwa [hh_eq] at h1
        have hCpos : 1 ≤ Csub.card := Finset.card_pos.mpr hCne
        have hm_pos : 1 ≤ m := by dsimp [m]; omega
        let dChild : Fin (K + 1) := ⟨d.val + 1, Nat.succ_lt_succ hlt⟩
        have hdChild : dChild.val = K - h := by dsimp [dChild]; omega
        let digQ : Fin 4 → Fin K → Fin 4 := fun q ↦ Function.update dig ⟨d.val, hlt⟩ q
        have hcoordQ : ∀ q : Fin 4,
            alg2Coord K (digQ q) dChild.val (by omega) =
              (coord.1 + quadRow q * 2 ^ h, coord.2 + quadCol q * 2 ^ h) := by
          intro q
          dsimp only [dChild, alg2Coord, digQ]
          have hpre : alg2Coord K (Function.update dig ⟨d.val, hlt⟩ q) d.val hlt.le = coord :=
            alg2Coord_congr K d.val hlt.le fun i hi ↦
              Function.update_of_ne (fun e ↦ (ne_of_lt hi) (congrArg Fin.val e)) q dig
          rw [hpre, Function.update_self, show K - (d.val + 1) = h by omega]
        let CQ : Fin 4 → Finset (Fin N × Fin N × E) := fun q ↦
          squareCollisions A B (2 ^ h) (coord.1 + quadRow q * 2 ^ h)
            (coord.2 + quadCol q * 2 ^ h)
        have hC_part : Csub = Finset.univ.biUnion CQ := by
          dsimp only [Csub, CQ]
          rw [pow_succ', squareCollisions_two_mul]
        have hC_disj : Set.PairwiseDisjoint (Set.univ : Set (Fin 4)) CQ :=
          pairwiseDisjoint_squareCollisions_quad A B (2 ^ h) coord.1 coord.2
        have hpop_step : ∀ (q : Fin 4) (hq : q.val + 1 < 4) (c' : Fin (k + 1)),
            c'.val < k →
            alg2Exit (Tmax := Tmax) (E := E) hWpos startOf dChild (digQ q) c' =
              alg2Enter (Tmax := Tmax) (E := E) hWpos startOf dChild
                (digQ ⟨q.val + 1, hq⟩) c' := by
          intro q hq c' hc'
          have hne : c'.val ≠ k := ne_of_lt hc'
          dsimp only [alg2Exit, dChild, alg2Pop, digQ]
          rw [ite_eq_right hne]
          simp [hq, Function.update_idem]
        have hquads : ∀ (u : ℕ) (hu : u ≤ 4),
            let Cu := (Finset.univ.filter fun q : Fin 4 ↦ q.val < u).biUnion CQ
            let mu := min (k - c.val) Cu.card
            ∃ (tu : ℕ) (outu : List (Fin N × Fin N × E)) (callsu : ℕ → ℕ),
              M.runSteps x tu (alg2Enter hWpos startOf dChild (digQ 0) c) =
                ((if c.val + mu = k then
                    ((true, 0, (fun _ ↦ 0), ⟨k, Nat.lt_succ_self k⟩, Sum.inl ()) : σ)
                  else if hu4 : u < 4 then
                    alg2Enter hWpos startOf dChild (digQ ⟨u, hu4⟩) ⟨c.val + mu, by omega⟩
                  else alg2Exit hWpos startOf dChild (digQ 3) ⟨c.val + mu, by omega⟩), outu) ∧
              outu.Nodup ∧
              outu.toFinset ⊆ Cu ∧
              outu.length = mu ∧
              callsu h ≤ u ∧
              (∀ r < h, callsu r ≤ u * 4 ^ (h - r) ∧
                callsu r ≤ (if c.val + mu < k then 4 * mu else 4 * mu + 4)) ∧
              tu ≤ 2 * callsu 0 + ∑ r ∈ Finset.Icc 1 h, callsu r * (Tlev r + 1) := by
          intro u
          induction u with
          | zero =>
            intro _ Cu mu
            have hCu : Cu = ∅ := by simp [Cu]
            have hmu : mu = 0 := by simp [mu, hCu]
            have hck : c.val + mu ≠ k := by omega
            refine ⟨0, [], fun _ ↦ 0, ?_, List.nodup_nil, Finset.empty_subset _,
              by simp [hmu], le_rfl, fun r _ ↦ ⟨by simp, by simp⟩, by simp⟩
            rw [AdaptiveQueryMachine.runSteps_zero, ite_eq_right hck,
              dite_eq_left (show 0 < 4 by norm_num)]
            have h0eq : (⟨0, show 0 < 4 by norm_num⟩ : Fin 4) = 0 := rfl
            have hceq : (⟨c.val + mu, by omega⟩ : Fin (k + 1)) = c := Fin.ext (by simp [hmu])
            rw [h0eq, hceq]
          | succ u ihu =>
            intro hu Cu1 mu1
            have hu4 : u < 4 := hu
            let qu : Fin 4 := ⟨u, hu4⟩
            let Cu := (Finset.univ.filter fun q : Fin 4 ↦ q.val < u).biUnion CQ
            let mu := min (k - c.val) Cu.card
            obtain ⟨tu, outu, callsu, hrunu, hndu, hsubu, hlenu, hchu, hcru, htu⟩ :=
              ihu (Nat.le_of_succ_le hu)
            have hCu1_eq : Cu1 = Cu ∪ CQ qu := by
              dsimp only [Cu1, Cu]
              have hfilt : (Finset.univ.filter fun q : Fin 4 ↦ q.val < u + 1) =
                  insert qu (Finset.univ.filter fun q : Fin 4 ↦ q.val < u) := by
                ext q
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Fin.ext_iff, qu]
                omega
              rw [hfilt, Finset.biUnion_insert, Finset.union_comm]
            have hdisj_u : Disjoint Cu (CQ qu) :=
              Finset.disjoint_left.mpr fun a ha1 ha2 ↦ by
                rcases Finset.mem_biUnion.mp ha1 with ⟨q, hq, haq⟩
                have hne : q ≠ qu := fun e ↦ by
                  have hltq := (Finset.mem_filter.mp hq).2
                  rw [e] at hltq; exact Nat.lt_irrefl u hltq
                exact Finset.disjoint_left.mp (hC_disj trivial trivial hne) haq ha2
            have hCu1_card : Cu1.card = Cu.card + (CQ qu).card := by
              rw [hCu1_eq, Finset.card_union_of_disjoint hdisj_u]
            by_cases hhit : c.val + mu = k
            · -- Already hit quota `k` before child `u`!
              have hmu1 : mu1 = mu := by dsimp [mu1, mu] at hhit ⊢; rw [hCu1_card]; omega
              have hhit1 : c.val + mu1 = k := hmu1 ▸ hhit
              refine ⟨tu, outu, callsu, ?_, hndu,
                hsubu.trans (by rw [hCu1_eq]; exact Finset.subset_union_left),
                hlenu.trans hmu1.symm, hchu.trans (Nat.le_succ u),
                fun r hr ↦ ⟨(hcru r hr).1.trans (Nat.mul_le_mul_right _ (Nat.le_succ u)),
                  by rw [hmu1]; exact (hcru r hr).2⟩, htu⟩
              rw [hrunu, ite_eq_left hhit, ite_eq_left hhit1]
            · -- Quota not yet reached (`c + mu < k`): execute child `qu`!
              have hlt_k : c.val + mu < k := by dsimp [mu] at hhit ⊢; omega
              have hmu_eq : mu = Cu.card := by dsimp [mu] at hlt_k ⊢; omega
              obtain ⟨tq, outq, callsq, hrunq, hndq, hsubq, hlenq, hchq, hcrq, htq⟩ :=
                ih (Nat.le_of_succ_le hhK) dChild hdChild (digQ qu)
                  (fun i hi ↦ by
                    have hne : i ≠ ⟨d.val, hlt⟩ := fun e ↦ by
                      have hv := congrArg Fin.val e
                      change i.val = d.val at hv
                      change d.val + 1 ≤ i.val at hi
                      omega
                    dsimp [digQ]; rw [Function.update_of_ne hne]
                    exact hzero i (by change d.val + 1 ≤ i.val at hi; omega))
                  ⟨c.val + mu, by omega⟩ hlt_k
              dsimp only at hrunq hsubq hlenq hcrq
              rw [hcoordQ qu] at hsubq hlenq hcrq
              change outq.toFinset ⊆ CQ qu at hsubq
              set mq := min (k - (c.val + mu)) (CQ qu).card
              have hm_add : mu + mq = mu1 := by
                dsimp [mu1, mq]; rw [hCu1_card, hmu_eq]; omega
              let calls' : ℕ → ℕ := fun r ↦ callsu r + callsq r
              refine ⟨tu + tq, outu ++ outq, calls', ?_, ?_, ?_, ?_,
                by dsimp [calls']; omega, ?_, ?_⟩
              · rw [AdaptiveQueryMachine.runSteps_add, hrunu]
                dsimp only
                rw [ite_eq_right hhit, dite_eq_left hu4, hrunq]
                congr 1
                have hc_eq : (⟨(⟨c.val + mu, by omega⟩ : Fin (k + 1)).val +
                    min (k - (⟨c.val + mu, by omega⟩ : Fin (k + 1)).val)
                      (squareCollisions A B (2 ^ h)
                        (alg2Coord K (digQ qu) dChild.val (by omega)).1
                        (alg2Coord K (digQ qu) dChild.val (by omega)).2).card,
                    by omega⟩ : Fin (k + 1)) =
                    ⟨c.val + mu1, by omega⟩ := by
                  refine Fin.ext ?_
                  change c.val + mu + min (k - (c.val + mu))
                    (squareCollisions A B (2 ^ h)
                      (alg2Coord K (digQ qu) dChild.val _).1
                      (alg2Coord K (digQ qu) dChild.val _).2).card = c.val + mu1
                  rw [hcoordQ qu]
                  change c.val + mu + mq = c.val + mu1
                  omega
                rw [hc_eq]
                by_cases hhit1 : c.val + mu1 = k
                · rw [ite_eq_left hhit1]; simp [alg2Exit, hhit1]
                · rw [ite_eq_right hhit1]
                  have hlt1 : c.val + mu1 < k := by omega
                  by_cases hu1 : u + 1 < 4
                  · rw [dite_eq_left hu1]
                    exact hpop_step qu hu1 ⟨c.val + mu1, by omega⟩ hlt1
                  · rw [dite_eq_right hu1]
                    have hqu3 : qu = 3 := Fin.ext (by dsimp [qu]; omega)
                    rw [hqu3]
              · refine List.nodup_append.mpr ⟨hndu, hndq, fun a hau b hbq hab ↦ ?_⟩
                subst hab
                exact Finset.disjoint_left.mp hdisj_u
                  (hsubu (List.mem_toFinset.mpr hau)) (hsubq (List.mem_toFinset.mpr hbq))
              · rw [List.toFinset_append, hCu1_eq]
                exact Finset.union_subset_union hsubu hsubq
              · rw [List.length_append, hlenu, hlenq, hm_add]
              · intro r hr
                refine ⟨?_, ?_⟩
                · dsimp only [calls']
                  rw [Nat.succ_mul]
                  exact Nat.add_le_add (hcru r hr).1 (hcrq r hr).1
                · dsimp only [calls']
                  have h1 : callsu r ≤ 4 * mu := by
                    have := (hcru r hr).2; rwa [ite_eq_left hlt_k] at this
                  have h2 := (hcrq r hr).2
                  rw [show c.val + mu + mq = c.val + mu1 by omega] at h2
                  by_cases hlt1 : c.val + mu1 < k
                  · rw [ite_eq_left hlt1] at h2 ⊢; omega
                  · rw [ite_eq_right hlt1] at h2 ⊢; omega
              · dsimp only [calls']
                have hsum : (∑ r ∈ Finset.Icc 1 h, (callsu r + callsq r) * (Tlev r + 1)) =
                    (∑ r ∈ Finset.Icc 1 h, callsu r * (Tlev r + 1)) +
                    (∑ r ∈ Finset.Icc 1 h, callsq r * (Tlev r + 1)) := by
                  simp_rw [add_mul]; exact Finset.sum_add_distrib
                rw [hsum]; linarith
        obtain ⟨t4, out4, calls4, hrun4, hnd4, hsub4, hlen4, hch4, hcr4, ht4⟩ :=
          hquads 4 le_rfl
        have hC4 : ((Finset.univ.filter fun q : Fin 4 ↦ q.val < 4).biUnion CQ) = Csub := by
          rw [hC_part]; exact congrArg (fun S ↦ S.biUnion CQ) (Finset.filter_eq_self.mpr
            fun q _ ↦ q.isLt)
        have hm4 : min (k - c.val)
            ((Finset.univ.filter fun q : Fin 4 ↦ q.val < 4).biUnion CQ).card = m := by
          rw [hC4]
        rw [hC4] at hsub4 hlen4 hcr4
        change out4.length = m at hlen4
        let calls : ℕ → ℕ := fun r ↦ if r = h + 1 then 1 else calls4 r
        refine ⟨((P (K - d.val)).time + 1) + t4, out4, calls, ?_, hnd4, hsub4, hlen4,
          by simp [calls], ?_, ?_⟩
        · rw [AdaptiveQueryMachine.runSteps_add, hld_run]
          dsimp only
          rw [ite_eq_left hres, hrun4, List.nil_append]
          congr 1
          by_cases hhit : c.val + m = k
          · have hhit4 : c.val + min (k - c.val)
                ((Finset.univ.filter fun q : Fin 4 ↦ q.val < 4).biUnion CQ).card = k :=
              hm4.symm ▸ hhit
            rw [ite_eq_left hhit4]; simp [alg2Exit, hhit]
          · have hhit4 : c.val + min (k - c.val)
                ((Finset.univ.filter fun q : Fin 4 ↦ q.val < 4).biUnion CQ).card ≠ k :=
              hm4.symm ▸ hhit
            have hn4 : ¬(4 < 4) := Nat.lt_irrefl 4
            rw [ite_eq_right hhit4, dite_eq_right hn4]
            have hcf4 : (⟨c.val + min (k - c.val)
                ((Finset.univ.filter fun q : Fin 4 ↦ q.val < 4).biUnion CQ).card,
                by omega⟩ : Fin (k + 1)) = ⟨c.val + m, by omega⟩ :=
              Fin.ext (congrArg (c.val + ·) hm4)
            rw [hcf4]
            dsimp only [alg2Exit, dChild, alg2Pop, digQ]
            rw [ite_eq_right hhit, ite_eq_right hhit]
            have h3 : ¬((3 : Fin 4).val + 1 < 4) := by decide
            have hupd0 : Function.update dig ⟨d.val, hlt⟩ 0 = dig := by
              funext i
              by_cases hi : i = ⟨d.val, hlt⟩
              · subst hi; simp [hzero ⟨d.val, hlt⟩ le_rfl]
              · simp [hi]
            simp only [Function.update_self, h3, ↓reduceDIte, Function.update_idem, hupd0]
        · intro r hr
          have hr_ne : r ≠ h + 1 := ne_of_lt hr
          dsimp only [calls]; rw [ite_eq_right hr_ne]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt_h | rfl
          · refine ⟨?_, (hcr4 r hlt_h).2⟩
            rw [show h + 1 - r = (h - r) + 1 by omega, pow_succ']
            exact (hcr4 r hlt_h).1
          · rw [Nat.add_sub_cancel_left, pow_one]
            refine ⟨hch4, ?_⟩
            split_ifs <;> omega
        · have h0_ne : (0 : ℕ) ≠ h + 1 := Nat.zero_ne_add_one h
          have hsum_split : (∑ r ∈ Finset.Icc 1 (h + 1), calls r * (Tlev r + 1)) =
              (∑ r ∈ Finset.Icc 1 h, calls4 r * (Tlev r + 1)) + (Tlev (h + 1) + 1) := by
            have hins : Finset.Icc 1 (h + 1) = insert (h + 1) (Finset.Icc 1 h) := by
              ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hins, Finset.sum_insert (by simp)]
            have hrest : (∑ r ∈ Finset.Icc 1 h, calls r * (Tlev r + 1)) =
                ∑ r ∈ Finset.Icc 1 h, calls4 r * (Tlev r + 1) :=
              Finset.sum_congr rfl fun r hr ↦ by
                have hne : r ≠ h + 1 := by have := (Finset.mem_Icc.mp hr).2; omega
                simp [calls, hne]
            rw [hrest]; simp [calls]; ring
          dsimp only [calls]
          rw [ite_eq_right h0_ne, hsum_split]
          linarith
      · -- `LD = false`: square has ZERO collisions (`Csub = ∅`, `m = 0`), exits immediately!
        have hCemp : Csub = ∅ := by
          refine Finset.not_nonempty_iff_eq_empty.mp fun hne ↦ hres ?_
          refine (listDistinctness_subSlice_eq_true_iff A B hb.1 hb.2).mpr ?_
          rwa [hh_eq]
        have hm0 : m = 0 := by simp [m, hCemp]
        let calls : ℕ → ℕ := fun r ↦ if r = h + 1 then 1 else 0
        refine ⟨(P (K - d.val)).time + 1, [], calls, ?_, List.nodup_nil,
          Finset.empty_subset _, by simp [hm0], by simp [calls], ?_, ?_⟩
        · rw [hld_run, ite_eq_right hres]; simp [hm0]
        · intro r hr
          have hne : r ≠ h + 1 := ne_of_lt hr
          simp [calls, hne]
        · have hins : Finset.Icc 1 (h + 1) = insert (h + 1) (Finset.Icc 1 h) := by
            ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hins, Finset.sum_insert (by simp)]
          have hrest : (∑ r ∈ Finset.Icc 1 h, calls r * (Tlev r + 1)) = 0 :=
            Finset.sum_eq_zero fun r hr ↦ by
              have hne : r ≠ h + 1 := by have := (Finset.mem_Icc.mp hr).2; omega
              simp [calls, hne]
          rw [hrest]
          have h0_ne : (0 : ℕ) ≠ h + 1 := Nat.zero_ne_add_one h
          dsimp only [calls]
          rw [ite_eq_right h0_ne, ite_eq_left rfl]
          omega
  -- Apply `hsubtree` at the root `h = K`, `d = 0`, `dig = fun _ ↦ 0`, `c = 0 < k`!
  obtain ⟨t, out, calls, hrun, hnd, hsub, hlen, hcK, hcr, ht⟩ :=
    hsubtree K le_rfl 0 (Nat.sub_self K).symm (fun _ ↦ 0) (fun _ _ ↦ rfl) 0 hk
  set m := min k (setCollision A B).card
  have hCroot : squareCollisions A B (2 ^ K)
      (alg2Coord K (fun _ ↦ 0) (0 : Fin (K + 1)).val (Nat.zero_le K)).1
      (alg2Coord K (fun _ ↦ 0) (0 : Fin (K + 1)).val (Nat.zero_le K)).2 =
      setCollision A B := squareCollisions_full A B
  have hmroot : min (k - (0 : Fin (k + 1)).val)
      (squareCollisions A B (2 ^ K)
        (alg2Coord K (fun _ ↦ 0) (0 : Fin (K + 1)).val (Nat.zero_le K)).1
        (alg2Coord K (fun _ ↦ 0) (0 : Fin (K + 1)).val (Nat.zero_le K)).2).card = m := by
    rw [hCroot, Fin.val_zero, Nat.sub_zero]
  have hexit_root : ∀ (c' : Fin (k + 1)), c'.val = m →
      alg2Exit (Tmax := Tmax) (E := E) hWpos startOf 0 (fun _ ↦ 0) c' =
        ((true, 0, (fun _ ↦ 0), ⟨m, by omega⟩, Sum.inl ()) : σ) := by
    intro c' hc'
    rw [show c' = ⟨m, by omega⟩ from Fin.ext hc']
    dsimp only [alg2Exit, Fin.val_zero, alg2Pop]
    split_ifs <;> rfl
  rw [hexit_root _ ((zero_add _).trans hmroot)] at hrun
  rw [hCroot] at hsub
  rw [hmroot] at hlen
  have hcalls_ub : ∀ r ≤ K, calls r ≤ min (4 ^ (K - r)) (4 * m + 4) := by
    intro r hr
    rcases lt_or_eq_of_le hr with hlt | rfl
    · have hrc := (hcr r hlt).2
      have hcond : (if (0 : Fin (k + 1)).val + min (k - (0 : Fin (k + 1)).val)
            (squareCollisions A B (2 ^ K)
              (alg2Coord K (fun _ ↦ 0) (0 : Fin (K + 1)).val (Nat.zero_le K)).1
              (alg2Coord K (fun _ ↦ 0) (0 : Fin (K + 1)).val (Nat.zero_le K)).2).card < k
          then 4 * min (k - (0 : Fin (k + 1)).val)
            (squareCollisions A B (2 ^ K)
              (alg2Coord K (fun _ ↦ 0) (0 : Fin (K + 1)).val (Nat.zero_le K)).1
              (alg2Coord K (fun _ ↦ 0) (0 : Fin (K + 1)).val (Nat.zero_le K)).2).card
          else 4 * min (k - (0 : Fin (k + 1)).val)
            (squareCollisions A B (2 ^ K)
              (alg2Coord K (fun _ ↦ 0) (0 : Fin (K + 1)).val (Nat.zero_le K)).1
              (alg2Coord K (fun _ ↦ 0) (0 : Fin (K + 1)).val (Nat.zero_le K)).2).card + 4) ≤
          4 * m + 4 := by
        rw [hmroot, Fin.val_zero, zero_add]
        split_ifs <;> omega
      exact le_min (hcr r hlt).1 (hrc.trans hcond)
    · rw [Nat.sub_self, pow_zero]
      exact le_min hcK (by omega)
  refine ⟨t, (true, 0, (fun _ ↦ 0), ⟨m, by omega⟩, Sum.inl ()), out, hrun,
    rfl, hnd, hsub, hlen, ?_⟩
  refine ht.trans (Nat.add_le_add ?_ (Finset.sum_le_sum fun r hr ↦ ?_))
  · simpa using Nat.mul_le_mul_left 2 (hcalls_ub 0 (Nat.zero_le K))
  · exact Nat.mul_le_mul_right _ (hcalls_ub r (Finset.mem_Icc.mp hr).2)

end Papers.arxiv_2306_15817
