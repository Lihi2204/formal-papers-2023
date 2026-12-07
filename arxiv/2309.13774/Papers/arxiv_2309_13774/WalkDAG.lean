module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Kozik, "Combinatorial summation of
   Feynman diagrams: Equation of state of the 2D SU(N) Hubbard model", arXiv:2309.13774 (v4),
   https://arxiv.org/abs/2309.13774, DOI: https://doi.org/10.1038/s41467-024-52000-6. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2309_13774.CycleWalks

/-!
# Walk-Step Sequence Dynamic-Programming Bridge

Proves `optionDAG_totalVal_eq_sum_walks`, expressing the total dynamic-programming value
of any layered DAG over `Option State` whose transitions follow a partial step function
`step : State → Bool → Fin (2 * n) → Option State` as a sum over surviving walk-step
sequences.

## Main declarations

- `Papers.arxiv_2309_13774.WalkStepSeq`, `walkCycles`, `openPrefixWeight`, `evalStepSeq`:
  Walk-step sequences, their traced cycle lists, open-prefix weights, and partial step
  evaluation.
- `Papers.arxiv_2309_13774.optionDAG_totalVal_eq_sum_walks`: General layered DAG path-sum
  reduction to walk-step sequences.

## Source correspondence

- `main.tex`

## Formalization Notes

None.
-/

namespace Papers.arxiv_2309_13774

public section

/-! ### Walk-step sequence dynamic-programming bridge -/

/-- A sequence of `k` transition choices `(isClose, v')` starting from an initial vertex `v₀`. -/
abbrev WalkStepSeq (n k : ℕ) := Fin (2 * n) × (Fin k → Bool × Fin (2 * n))

/-- Appends `v'` to the last cycle of a cycle list, or creates `[[v']]` if empty. -/
def appendToLastCycle {α : Type*} : List (List α) → α → List (List α)
  | [], v' => [[v']]
  | [c], v' => [c ++ [v']]
  | c :: d :: cs, v' => c :: appendToLastCycle (d :: cs) v'

@[simp]
theorem appendToLastCycle_nil {α : Type*} (v' : α) :
    appendToLastCycle [] v' = [[v']] := by rfl

@[simp]
theorem appendToLastCycle_singleton {α : Type*} (c : List α) (v' : α) :
    appendToLastCycle [c] v' = [c ++ [v']] := by rfl

@[simp]
theorem appendToLastCycle_cons_cons {α : Type*} (c d : List α) (cs : List (List α)) (v' : α) :
    appendToLastCycle (c :: d :: cs) v' = c :: appendToLastCycle (d :: cs) v' := by rfl

/-- Ordered list of fermionic cycles traced by a walk-step sequence. -/
def walkCycles {n : ℕ} : {k : ℕ} → WalkStepSeq n k → List (List (Fin (2 * n)))
  | 0, (v₀, _) => [[v₀]]
  | k + 1, (v₀, steps) =>
    let cs := walkCycles (v₀, Fin.init steps)
    let st := steps (Fin.last k)
    if st.1 then cs ++ [[st.2]] else appendToLastCycle cs st.2

@[simp]
theorem walkCycles_zero {n : ℕ} (v₀ : Fin (2 * n)) (steps : Fin 0 → Bool × Fin (2 * n)) :
    walkCycles (v₀, steps) = [[v₀]] := by rfl

theorem walkCycles_succ {n k : ℕ} (v₀ : Fin (2 * n)) (steps : Fin (k + 1) → Bool × Fin (2 * n)) :
    walkCycles (v₀, steps) =
      if (steps (Fin.last k)).1 then walkCycles (v₀, Fin.init steps) ++ [[(steps (Fin.last k)).2]]
      else appendToLastCycle (walkCycles (v₀, Fin.init steps)) (steps (Fin.last k)).2 := by
  rfl

theorem appendToLastCycle_eq_dropLast {α : Type*} :
    ∀ (cs : List (List α)) (v' : α) (hcs : cs ≠ []),
      appendToLastCycle cs v' = cs.dropLast ++ [cs.getLast hcs ++ [v']]
  | [], _, hcs => (hcs rfl).elim
  | [c], _, _ => rfl
  | c :: d :: cs, v', _ => by
    simp [appendToLastCycle_eq_dropLast (d :: cs) v' (by simp)]

theorem flatten_appendToLastCycle {α : Type*} :
    ∀ (cs : List (List α)) (v' : α),
      (appendToLastCycle cs v').flatten = cs.flatten ++ [v']
  | [], _ => rfl
  | [c], v' => by simp
  | c :: d :: cs, v' => by simp [flatten_appendToLastCycle (d :: cs) v']

theorem mem_appendToLastCycle_iff {α : Type*} :
    ∀ (cs : List (List α)) (hcs : cs ≠ []) (v' : α) (e : List α),
      e ∈ appendToLastCycle cs v' ↔
        e ∈ cs.dropLast ∨ e = cs.getLast hcs ++ [v']
  | [], hcs, _, _ => (hcs rfl).elim
  | [c], _, v', e => by simp [List.dropLast_singleton]
  | c :: d :: cs, _, v', e => by
    rw [appendToLastCycle_cons_cons, List.mem_cons,
      mem_appendToLastCycle_iff (d :: cs) (List.cons_ne_nil d cs) v' e,
      List.dropLast_cons_of_ne_nil (List.cons_ne_nil d cs), List.mem_cons]
    refine ⟨?_, ?_⟩
    · rintro (rfl | h | rfl)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr h)
      · exact Or.inr rfl
    · rintro ((rfl | h) | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr rfl)

theorem walkCycles_nonempty {n : ℕ} :
    ∀ {k : ℕ} (w : WalkStepSeq n k), walkCycles w ≠ [] ∧ ∀ c ∈ walkCycles w, c ≠ []
  | 0, (v₀, _) => ⟨by simp, fun c hc ↦ by simp at hc; simp [hc]⟩
  | k + 1, (v₀, steps) => by
    obtain ⟨hne, hmem⟩ := walkCycles_nonempty (v₀, Fin.init steps)
    rw [walkCycles_succ]
    split_ifs
    · refine ⟨by simp, fun c hc ↦ ?_⟩
      rcases List.mem_append.mp hc with hc | hc
      · exact hmem c hc
      · simp at hc; simp [hc]
    · rw [appendToLastCycle_eq_dropLast _ _ hne]
      refine ⟨by simp, fun c hc ↦ ?_⟩
      rcases List.mem_append.mp hc with hc | hc
      · exact hmem c (List.dropLast_subset _ hc)
      · simp at hc; simp [hc]

theorem walkCycles_length_flatten {n : ℕ} :
    ∀ {k : ℕ} (w : WalkStepSeq n k), (walkCycles w).flatten.length = k + 1
  | 0, (v₀, _) => by simp
  | k + 1, (v₀, steps) => by
    have ih := walkCycles_length_flatten (v₀, Fin.init steps)
    obtain ⟨hne, _⟩ := walkCycles_nonempty (v₀, Fin.init steps)
    rw [walkCycles_succ]
    split_ifs
    · simp [List.flatten_append, ih]
    · rw [flatten_appendToLastCycle, List.length_append, List.length_singleton, ih]

private def openSingleCycleWeight {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) : List (Fin (2 * n)) → R
  | [] => 1
  | [_] => 1
  | a :: b :: rest => g a b * openSingleCycleWeight g (b :: rest)

/-- Partial weight of closed cycles and the open trailing cycle of a walk prefix. -/
def openPrefixWeight {n : ℕ} {R : Type*} [CommRing R]
    (loopWeight : R) (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    List (List (Fin (2 * n))) → R
  | [] => 1
  | [c] => openSingleCycleWeight g c
  | c :: d :: cs => (-loopWeight * singleCycleWeight g c) * openPrefixWeight loopWeight g (d :: cs)

/-- Head (first vertex) of the active last cycle in a cycle list. -/
def lastCycleHead {n : ℕ} (hn : 0 < n) : List (List (Fin (2 * n))) → Fin (2 * n)
  | [] => ⟨0, by omega⟩
  | [c] => c.headD ⟨0, by omega⟩
  | _ :: d :: cs => lastCycleHead hn (d :: cs)

/-- Current (last vertex) of the active last cycle in a cycle list. -/
def lastCycleCurr {n : ℕ} (hn : 0 < n) : List (List (Fin (2 * n))) → Fin (2 * n)
  | [] => ⟨0, by omega⟩
  | [c] => c.getLastD ⟨0, by omega⟩
  | _ :: d :: cs => lastCycleCurr hn (d :: cs)

@[simp]
theorem lastCycleHead_nil {n : ℕ} (hn : 0 < n) :
    lastCycleHead hn [] = ⟨0, by omega⟩ := by rfl

@[simp]
theorem lastCycleHead_singleton {n : ℕ} (hn : 0 < n) (c : List (Fin (2 * n))) :
    lastCycleHead hn [c] = c.headD ⟨0, by omega⟩ := by rfl

@[simp]
theorem lastCycleHead_cons_cons {n : ℕ} (hn : 0 < n) (c d : List (Fin (2 * n)))
    (cs : List (List (Fin (2 * n)))) :
    lastCycleHead hn (c :: d :: cs) = lastCycleHead hn (d :: cs) := by rfl

@[simp]
theorem lastCycleCurr_nil {n : ℕ} (hn : 0 < n) :
    lastCycleCurr hn [] = ⟨0, by omega⟩ := by rfl

@[simp]
theorem lastCycleCurr_singleton {n : ℕ} (hn : 0 < n) (c : List (Fin (2 * n))) :
    lastCycleCurr hn [c] = c.getLastD ⟨0, by omega⟩ := by rfl

@[simp]
theorem lastCycleCurr_cons_cons {n : ℕ} (hn : 0 < n) (c d : List (Fin (2 * n)))
    (cs : List (List (Fin (2 * n)))) :
    lastCycleCurr hn (c :: d :: cs) = lastCycleCurr hn (d :: cs) := by rfl

theorem lastCycleHead_eq_getLast {n : ℕ} (hn : 0 < n) :
    ∀ (cs : List (List (Fin (2 * n)))) (hcs : cs ≠ []) (hne : ∀ c ∈ cs, c ≠ []),
      lastCycleHead hn cs = (cs.getLast hcs).head (hne _ (List.getLast_mem hcs))
  | [], hcs, _ => (hcs rfl).elim
  | [c], _, hne => by
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil (hne c (List.mem_cons_self ..)); rfl
  | _ :: d :: cs, _, hne =>
    lastCycleHead_eq_getLast hn (d :: cs) (by simp) fun e he ↦ hne e (List.mem_cons_of_mem _ he)

theorem lastCycleCurr_mem_getLast {n : ℕ} (hn : 0 < n) :
    ∀ (cs : List (List (Fin (2 * n)))) (hcs : cs ≠ []), (∀ c ∈ cs, c ≠ []) →
      lastCycleCurr hn cs ∈ cs.getLast hcs
  | [], hcs, _ => (hcs rfl).elim
  | [c], _, hne => by
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil (hne c (List.mem_cons_self ..))
    have hmem : ∀ (x : Fin (2 * n)) (xs : List (Fin (2 * n))),
        (x :: xs).getLastD ⟨0, by omega⟩ ∈ x :: xs := by
      intro x xs
      induction xs generalizing x with
      | nil => simp
      | cons y ys ih =>
        have hlast : (x :: y :: ys).getLastD ⟨0, by omega⟩ =
            (y :: ys).getLastD ⟨0, by omega⟩ := rfl
        rw [hlast]
        exact List.mem_cons_of_mem x (ih y)
    simpa [lastCycleCurr_singleton] using hmem a l
  | _ :: d :: cs, _, hne =>
    lastCycleCurr_mem_getLast hn (d :: cs) (by simp) fun e he ↦ hne e (List.mem_cons_of_mem _ he)

theorem lastCycle_append_singleton {n : ℕ} (hn : 0 < n) (v' : Fin (2 * n)) :
    ∀ (cs : List (List (Fin (2 * n)))), cs ≠ [] →
      lastCycleCurr hn (cs ++ [[v']]) = v' ∧ lastCycleHead hn (cs ++ [[v']]) = v'
  | [], hcs => (hcs rfl).elim
  | [_], _ => ⟨rfl, rfl⟩
  | _ :: d :: cs, _ => lastCycle_append_singleton hn v' (d :: cs) (by simp)

theorem lastCycle_appendToLastCycle {n : ℕ} (hn : 0 < n) (v' : Fin (2 * n)) :
    ∀ (cs : List (List (Fin (2 * n)))), cs ≠ [] → (∀ c ∈ cs, c ≠ []) →
      lastCycleCurr hn (appendToLastCycle cs v') = v' ∧
      lastCycleHead hn (appendToLastCycle cs v') = lastCycleHead hn cs
  | [], hcs, _ => (hcs rfl).elim
  | [c], _, hne => by
    obtain ⟨a, rest, rfl⟩ := List.exists_cons_of_ne_nil (hne c (List.mem_cons_self ..))
    refine ⟨?_, rfl⟩
    induction rest generalizing a with
    | nil => rfl
    | cons b bs ih =>
      exact ih b (by simp) fun e he ↦ List.mem_singleton.mp he ▸ List.cons_ne_nil b bs
  | c :: d :: cs, _, hne => by
    have hne' : ∀ e ∈ d :: cs, e ≠ [] := fun e he ↦ hne e (List.mem_cons_of_mem c he)
    obtain ⟨u, us, hus⟩ := List.exists_cons_of_ne_nil (show appendToLastCycle (d :: cs) v' ≠ [] by
      cases cs <;> simp)
    rw [appendToLastCycle_cons_cons, hus, lastCycleCurr_cons_cons, lastCycleHead_cons_cons, ← hus]
    exact lastCycle_appendToLastCycle hn v' (d :: cs) (by simp) hne'

private theorem openSingleCycleWeight_append {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (hn : 0 < n) (v' : Fin (2 * n)) :
    ∀ (c : List (Fin (2 * n))), c ≠ [] →
      openSingleCycleWeight g (c ++ [v']) =
        openSingleCycleWeight g c * g (c.getLastD ⟨0, by omega⟩) v'
  | [], hc => (hc rfl).elim
  | [a], _ => by simp [openSingleCycleWeight]
  | a :: b :: rest, _ => by
    have h1 : (a :: b :: rest) ++ [v'] = a :: ((b :: rest) ++ [v']) := rfl
    rw [h1]
    change g a b * openSingleCycleWeight g ((b :: rest) ++ [v']) =
      (g a b * openSingleCycleWeight g (b :: rest)) *
        g ((a :: b :: rest).getLastD ⟨0, by omega⟩) v'
    rw [openSingleCycleWeight_append g hn v' (b :: rest) (by simp), mul_assoc]; rfl

private theorem openSingleCycleWeight_close {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (hn : 0 < n) :
    ∀ (c : List (Fin (2 * n))), c ≠ [] →
      openSingleCycleWeight g c *
        g (c.getLastD ⟨0, by omega⟩) (c.headD ⟨0, by omega⟩) = singleCycleWeight g c
  | [], hc => (hc rfl).elim
  | [a], _ => by simp [openSingleCycleWeight]
  | a :: b :: rest, _ => by
    suffices h : ∀ (prev : Fin (2 * n)) (l : List (Fin (2 * n))), l ≠ [] →
        openSingleCycleWeight g (prev :: l) * g ((prev :: l).getLastD ⟨0, by omega⟩) a =
          singleCycleWeightGo g a prev l from by
      simpa [singleCycleWeight_cons] using h a (b :: rest) (by simp)
    intro prev l hl
    induction l generalizing prev with
    | nil => exact (hl rfl).elim
    | cons x xs ih =>
      cases xs with
      | nil => simp [openSingleCycleWeight]
      | cons y ys =>
        have hlast : (prev :: x :: y :: ys).getLastD ⟨0, by omega⟩ =
            (x :: y :: ys).getLastD ⟨0, by omega⟩ := rfl
        have ho : openSingleCycleWeight g (prev :: x :: y :: ys) =
            g prev x * openSingleCycleWeight g (x :: y :: ys) := rfl
        rw [hlast, ho, singleCycleWeightGo_cons, mul_assoc, ih x (by simp)]

private theorem openPrefixWeight_appendToLastCycle {n : ℕ} {R : Type*} [CommRing R]
    (loopWeight : R) (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (hn : 0 < n)
    (v' : Fin (2 * n)) :
    ∀ (cs : List (List (Fin (2 * n)))), cs ≠ [] → (∀ c ∈ cs, c ≠ []) →
      openPrefixWeight loopWeight g (appendToLastCycle cs v') =
        openPrefixWeight loopWeight g cs * g (lastCycleCurr hn cs) v'
  | [], hcs, _ => (hcs rfl).elim
  | [c], _, hne => openSingleCycleWeight_append g hn v' c (hne c (List.mem_cons_self ..))
  | c :: d :: cs, _, hne => by
    have hne' : ∀ e ∈ d :: cs, e ≠ [] := fun e he ↦ hne e (List.mem_cons_of_mem c he)
    obtain ⟨u, us, hus⟩ := List.exists_cons_of_ne_nil (show appendToLastCycle (d :: cs) v' ≠ [] by
      cases cs <;> simp)
    have h2 : openPrefixWeight loopWeight g (c :: appendToLastCycle (d :: cs) v') =
        (-loopWeight * singleCycleWeight g c) *
          openPrefixWeight loopWeight g (appendToLastCycle (d :: cs) v') := by rw [hus]; rfl
    change openPrefixWeight loopWeight g (c :: appendToLastCycle (d :: cs) v') = _
    rw [h2, openPrefixWeight_appendToLastCycle loopWeight g hn v' (d :: cs) (by simp) hne']
    change (-loopWeight * singleCycleWeight g c) *
        (openPrefixWeight loopWeight g (d :: cs) * g (lastCycleCurr hn (d :: cs)) v') =
      ((-loopWeight * singleCycleWeight g c) * openPrefixWeight loopWeight g (d :: cs)) *
        g (lastCycleCurr hn (d :: cs)) v'
    ring

private theorem openPrefixWeight_closeFinal {n : ℕ} {R : Type*} [CommRing R]
    (loopWeight : R) (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (hn : 0 < n) :
    ∀ (cs : List (List (Fin (2 * n)))), cs ≠ [] → (∀ c ∈ cs, c ≠ []) →
      openPrefixWeight loopWeight g cs *
        (-loopWeight * g (lastCycleCurr hn cs) (lastCycleHead hn cs)) =
        (-loopWeight) ^ cs.length * cycleListWeight g cs
  | [], hcs, _ => (hcs rfl).elim
  | [c], _, hne => by
    rw [openPrefixWeight, lastCycleCurr_singleton, lastCycleHead_singleton, List.length_singleton,
      pow_one, cycleListWeight_cons, cycleListWeight_nil, mul_one, ← mul_assoc,
      mul_comm (openSingleCycleWeight g c) (-loopWeight), mul_assoc,
      openSingleCycleWeight_close g hn c (hne c (List.mem_cons_self ..))]
  | c :: d :: cs, _, hne => by
    have hne' : ∀ e ∈ d :: cs, e ≠ [] := fun e he ↦ hne e (List.mem_cons_of_mem c he)
    rw [openPrefixWeight, lastCycleCurr_cons_cons, lastCycleHead_cons_cons, List.length_cons,
      pow_succ', cycleListWeight_cons, mul_assoc,
      openPrefixWeight_closeFinal loopWeight g hn (d :: cs) (by simp) hne']
    ring

private theorem openPrefixWeight_append_singleton_aux {n : ℕ} {R : Type*} [CommRing R]
    (loopWeight : R) (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (v' : Fin (2 * n)) :
    ∀ (cs : List (List (Fin (2 * n)))), cs ≠ [] →
      openPrefixWeight loopWeight g (cs ++ [[v']]) =
        (-loopWeight) ^ cs.length * cycleListWeight g cs
  | [], hcs => (hcs rfl).elim
  | [c], _ => by
    rw [List.singleton_append, openPrefixWeight, openPrefixWeight, openSingleCycleWeight, mul_one,
      List.length_singleton, pow_one, cycleListWeight_cons, cycleListWeight_nil, mul_one]
  | c :: d :: cs, _ => by
    have h1 : (c :: d :: cs) ++ [[v']] = c :: ((d :: cs) ++ [[v']]) := rfl
    have h2 : openPrefixWeight loopWeight g (c :: ((d :: cs) ++ [[v']])) =
        (-loopWeight * singleCycleWeight g c) *
          openPrefixWeight loopWeight g ((d :: cs) ++ [[v']]) := by cases cs <;> rfl
    rw [h1, h2, openPrefixWeight_append_singleton_aux loopWeight g v' (d :: cs) (by simp)]
    simp only [List.length_cons, pow_succ, cycleListWeight_cons]
    ring

private theorem openPrefixWeight_append_singleton_cycle {n : ℕ} {R : Type*} [CommRing R]
    (loopWeight : R) (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (hn : 0 < n)
    (v' : Fin (2 * n)) (cs : List (List (Fin (2 * n)))) (hcs : cs ≠ []) (hne : ∀ c ∈ cs, c ≠ []) :
    openPrefixWeight loopWeight g (cs ++ [[v']]) =
      openPrefixWeight loopWeight g cs *
        (-loopWeight * g (lastCycleCurr hn cs) (lastCycleHead hn cs)) := by
  rw [openPrefixWeight_append_singleton_aux loopWeight g v' cs hcs,
    openPrefixWeight_closeFinal loopWeight g hn cs hcs hne]

/-- Evaluates a transition step function along a walk-step sequence starting from `s₀` at `0`. -/
def evalStepSeq {n : ℕ} {State : Type*} (s₀ : State)
    (step : State → Bool → Fin (2 * n) → Option State) :
    {k : ℕ} → WalkStepSeq n k → Option State
  | 0, (v₀, _) => if v₀ = ⟨0, by by_contra h0; have hv := v₀.isLt; omega⟩ then some s₀ else none
  | k + 1, (v₀, steps) =>
    match evalStepSeq s₀ step (v₀, Fin.init steps) with
    | none => none
    | some s => step s (steps (Fin.last k)).1 (steps (Fin.last k)).2

@[simp]
theorem evalStepSeq_zero {n : ℕ} {State : Type*} (s₀ : State)
    (step : State → Bool → Fin (2 * n) → Option State)
    (v₀ : Fin (2 * n)) (steps : Fin 0 → Bool × Fin (2 * n)) :
    evalStepSeq s₀ step (v₀, steps) =
      if v₀ = ⟨0, by by_contra h0; have hv := v₀.isLt; omega⟩ then some s₀ else none := by rfl

@[simp]
theorem evalStepSeq_succ {n k : ℕ} {State : Type*} (s₀ : State)
    (step : State → Bool → Fin (2 * n) → Option State)
    (v₀ : Fin (2 * n)) (steps : Fin (k + 1) → Bool × Fin (2 * n)) :
    evalStepSeq s₀ step (v₀, steps) =
      match evalStepSeq s₀ step (v₀, Fin.init steps) with
      | none => none
      | some s => step s (steps (Fin.last k)).1 (steps (Fin.last k)).2 := by rfl

private def walkStepSnocEquiv (n k : ℕ) :
    WalkStepSeq n (k + 1) ≃ WalkStepSeq n k × Bool × Fin (2 * n) where
  toFun w := ((w.1, Fin.init w.2), (w.2 (Fin.last k)).1, (w.2 (Fin.last k)).2)
  invFun p := (p.1.1, Fin.snoc p.1.2 (p.2.1, p.2.2))
  left_inv w := by rcases w with ⟨v₀, steps⟩; dsimp only; rw [Fin.snoc_init_self]
  right_inv p := by rcases p with ⟨⟨v₀, steps⟩, b, v'⟩; simp [Fin.init_snoc, Fin.snoc_last]

private theorem sum_fiber_option {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [AddCommMonoid R] (p : α → Option β) (f : α → R) (hnone : ∀ a, p a = none → f a = 0) :
    ∑ a : α, f a = ∑ b : β, ∑ a ∈ Finset.univ.filter (fun a ↦ p a = some b), f a := by
  have h1 : ∑ a : α, f a = ∑ a : α, ∑ b : β, if p a = some b then f a else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rcases hp : p a with _ | b₀
    · simp [hnone a hp]
    · rw [Finset.sum_eq_single b₀]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_filter]

private theorem optionDAG_nodeVal_eq_sum_walkStepSeq {n : ℕ} (hn : 0 < n)
    {State : Type*} [Fintype State] [DecidableEq State]
    {R : Type*} [CommRing R] (loopWeight : R)
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R)
    (s₀ : State) (currOf : State → Fin (2 * n)) (headOf : State → Fin (2 * n))
    (hs₀_curr : currOf s₀ = ⟨0, by omega⟩) (hs₀_head : headOf s₀ = ⟨0, by omega⟩)
    (step : State → Bool → Fin (2 * n) → Option State)
    (hstep_curr : ∀ s b v' s', step s b v' = some s' → currOf s' = v')
    (hstep_head : ∀ s b v' s', step s b v' = some s' → headOf s' = if b then v' else headOf s)
    (hstep_disj : ∀ s v' s', ¬ (step s false v' = some s' ∧ step s true v' = some s'))
    (G : LayeredDAG (2 * n) (Option State) R)
    (hG_init : ∀ x, G.init x = if x = some s₀ then 1 else 0)
    (hG_step : ∀ (l : Fin (2 * n)), l.val + 1 < 2 * n → ∀ (s s' : State),
      G.weight l (some s) (some s') =
        (if step s false (currOf s') = some s' then g (currOf s) (currOf s') else 0) +
          (if step s true (currOf s') = some s' then -loopWeight * g (currOf s) (headOf s) else 0))
    (hG_none_left : ∀ (l : Fin (2 * n)) (b : Option State), G.weight l none b = 0)
    (hG_none_right : ∀ (l : Fin (2 * n)), l.val + 1 < 2 * n → ∀ (a : Option State),
      G.weight l a none = 0) :
    ∀ (k : ℕ) (hk : k < 2 * n),
      G.nodeVal ⟨k, by omega⟩ none = 0 ∧
      (∀ (w : WalkStepSeq n k) (s : State),
        evalStepSeq s₀ step w = some s →
        currOf s = lastCycleCurr hn (walkCycles w) ∧
        headOf s = lastCycleHead hn (walkCycles w)) ∧
      (∀ s : State,
        G.nodeVal ⟨k, by omega⟩ (some s) =
          ∑ w ∈ Finset.univ.filter (fun w : WalkStepSeq n k ↦ evalStepSeq s₀ step w = some s),
            openPrefixWeight loopWeight g (walkCycles w))
  | 0, hk => by
    have h0 : (⟨0, by omega⟩ : Fin (2 * n + 1)) = 0 := rfl
    rw [h0]
    refine ⟨by rw [LayeredDAG.nodeVal_zero, hG_init]; simp, ?_, ?_⟩
    · intro ⟨v₀, steps⟩ s hev
      dsimp only [evalStepSeq] at hev
      split_ifs at hev with hv₀
      injection hev with hs; cases hs
      simp [walkCycles, hs₀_curr, hs₀_head, hv₀]
    · intro s
      rw [LayeredDAG.nodeVal_zero, hG_init]
      by_cases hs : s = s₀
      · subst s
        let w₀ : WalkStepSeq n 0 := (⟨0, by omega⟩, fun i ↦ Fin.elim0 i)
        have hfilt :
            Finset.univ.filter
              (fun w : WalkStepSeq n 0 ↦ evalStepSeq s₀ step w = some s₀) = {w₀} := by
          ext ⟨v₀, steps⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Prod.mk.injEq, w₀]
          dsimp only [evalStepSeq]
          split_ifs with hv₀
          · exact ⟨fun _ ↦ ⟨hv₀, funext fun i ↦ Fin.elim0 i⟩, fun _ ↦ rfl⟩
          · exact ⟨by simp, fun h ↦ (hv₀ h.1).elim⟩
        rw [hfilt, Finset.sum_singleton]
        simp [walkCycles, openPrefixWeight, openSingleCycleWeight]
      · have hfilt :
            Finset.univ.filter (fun w : WalkStepSeq n 0 ↦ evalStepSeq s₀ step w = some s) = ∅ := by
          ext ⟨v₀, steps⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          dsimp only [evalStepSeq]
          split_ifs with hv₀ <;> simp [Ne.symm hs]
        rw [hfilt, Finset.sum_empty]; simp [hs]
  | k + 1, hk => by
    obtain ⟨ih_none, ih_ends, ih_some⟩ :=
      optionDAG_nodeVal_eq_sum_walkStepSeq hn loopWeight g s₀ currOf headOf hs₀_curr hs₀_head
        step hstep_curr hstep_head hstep_disj G hG_init hG_step hG_none_left hG_none_right
        k (by omega)
    let l : Fin (2 * n) := ⟨k, by omega⟩
    have hsucc : (⟨k + 1, by omega⟩ : Fin (2 * n + 1)) = l.succ := rfl
    have hcast : (⟨k, by omega⟩ : Fin (2 * n + 1)) = l.castSucc := rfl
    rw [hsucc]
    refine ⟨?_, ?_, ?_⟩
    · rw [LayeredDAG.nodeVal_succ, ← hcast, Fintype.sum_option, ih_none, zero_mul, zero_add]
      exact Finset.sum_eq_zero fun s _ ↦ by rw [hG_none_right l (by dsimp [l]; omega), mul_zero]
    · intro ⟨v₀, steps⟩ s' hev
      dsimp only [evalStepSeq] at hev
      cases hprev : evalStepSeq s₀ step (v₀, Fin.init steps) with
      | none => rw [hprev] at hev; simp at hev
      | some s =>
        rw [hprev] at hev
        obtain ⟨hcurr_s, hhead_s⟩ := ih_ends (v₀, Fin.init steps) s hprev
        have hcurr_s' := hstep_curr s _ _ s' hev
        have hhead_s' := hstep_head s _ _ s' hev
        obtain ⟨hne, hmem⟩ := walkCycles_nonempty (v₀, Fin.init steps)
        dsimp only [walkCycles]
        split_ifs with hclose
        · obtain ⟨hc1, hc2⟩ := lastCycle_append_singleton hn (steps (Fin.last k)).2 _ hne
          simp only [hclose, ↓reduceIte] at hhead_s'
          exact ⟨hcurr_s'.trans hc1.symm, hhead_s'.trans hc2.symm⟩
        · obtain ⟨hc1, hc2⟩ := lastCycle_appendToLastCycle hn (steps (Fin.last k)).2 _ hne hmem
          simp only [hclose, Bool.false_eq_true, ↓reduceIte] at hhead_s'
          exact ⟨hcurr_s'.trans hc1.symm, hhead_s'.trans (hhead_s.trans hc2.symm)⟩
    · intro s'
      rw [LayeredDAG.nodeVal_succ, ← hcast, Fintype.sum_option, ih_none, zero_mul, zero_add]
      have hrhs :
          (∑ w ∈ Finset.univ.filter
              (fun w : WalkStepSeq n (k + 1) ↦ evalStepSeq s₀ step w = some s'),
            openPrefixWeight loopWeight g (walkCycles w)) =
          ∑ p : WalkStepSeq n k × Bool × Fin (2 * n),
            if evalStepSeq s₀ step ((walkStepSnocEquiv n k).symm p) = some s' then
              openPrefixWeight loopWeight g (walkCycles ((walkStepSnocEquiv n k).symm p))
            else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_nbij' (walkStepSnocEquiv n k) (walkStepSnocEquiv n k).symm
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
          (fun w _ ↦ (walkStepSnocEquiv n k).left_inv w)
          (fun p _ ↦ (walkStepSnocEquiv n k).right_inv p)
          (fun w _ ↦ by
            have hsymm : (walkStepSnocEquiv n k).symm (walkStepSnocEquiv n k w) = w :=
              (walkStepSnocEquiv n k).left_inv w
            rw [hsymm])
      rw [hrhs, Fintype.sum_prod_type, sum_fiber_option (evalStepSeq s₀ step) _ (fun w₀ hw₀ ↦ by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun v' _ ↦ ?_
        rcases w₀ with ⟨v₀, steps₀⟩
        dsimp only [walkStepSnocEquiv, Equiv.coe_fn_symm_mk, evalStepSeq]
        simp [Fin.init_snoc, hw₀])]
      simp_rw [Fintype.sum_prod_type, ih_some, hG_step l (by dsimp [l]; omega)]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun w₀ hw₀ ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₀
      obtain ⟨hcurr_s, hhead_s⟩ := ih_ends w₀ s hw₀
      obtain ⟨hne, hmem⟩ := walkCycles_nonempty w₀
      have hterm :
          ∀ (b : Bool) (v' : Fin (2 * n)),
            (if evalStepSeq s₀ step ((walkStepSnocEquiv n k).symm (w₀, b, v')) = some s' then
              openPrefixWeight loopWeight g
                (walkCycles ((walkStepSnocEquiv n k).symm (w₀, b, v')))
            else 0) =
            if v' = currOf s' ∧ step s b (currOf s') = some s' then
              openPrefixWeight loopWeight g (walkCycles w₀) *
                (if b then -loopWeight * g (currOf s) (headOf s) else g (currOf s) (currOf s'))
            else 0 := by
        intro b v'
        have hev_eq :
            evalStepSeq s₀ step ((walkStepSnocEquiv n k).symm (w₀, b, v')) = step s b v' := by
          rcases w₀ with ⟨v₀, steps₀⟩
          dsimp only [walkStepSnocEquiv, Equiv.coe_fn_symm_mk, evalStepSeq]
          rw [Fin.init_snoc, Fin.snoc_last, hw₀]
        have hcyc_eq :
            walkCycles ((walkStepSnocEquiv n k).symm (w₀, b, v')) =
              if b then walkCycles w₀ ++ [[v']] else appendToLastCycle (walkCycles w₀) v' := by
          rcases w₀ with ⟨v₀, steps₀⟩
          dsimp only [walkStepSnocEquiv, Equiv.coe_fn_symm_mk, walkCycles]
          rw [Fin.init_snoc, Fin.snoc_last]
        rw [hev_eq]
        by_cases hst : step s b v' = some s'
        · have hv'_eq : v' = currOf s' := (hstep_curr s b v' s' hst).symm
          subst hv'_eq
          simp only [hst, and_self, ↓reduceIte, hcyc_eq]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [openPrefixWeight_appendToLastCycle loopWeight g hn (currOf s') _ hne hmem,
              ← hcurr_s]
          · simp only [↓reduceIte]
            rw [openPrefixWeight_append_singleton_cycle loopWeight g hn (currOf s') _ hne hmem,
              ← hcurr_s, ← hhead_s]
        · have hnot : ¬ (v' = currOf s' ∧ step s b (currOf s') = some s') := by
            rintro ⟨rfl, h⟩; exact hst h
          simp [hst, hnot]
      simp_rw [hterm]
      rw [Fintype.sum_bool]
      have hsum_v :
          ∀ b : Bool,
            (∑ v' : Fin (2 * n),
              if v' = currOf s' ∧ step s b (currOf s') = some s' then
                openPrefixWeight loopWeight g (walkCycles w₀) *
                  (if b then -loopWeight * g (currOf s) (headOf s) else g (currOf s) (currOf s'))
              else 0) =
            openPrefixWeight loopWeight g (walkCycles w₀) *
              (if step s b (currOf s') = some s' then
                if b then -loopWeight * g (currOf s) (headOf s) else g (currOf s) (currOf s')
              else 0) := by
        intro b
        rw [Finset.sum_eq_single (currOf s')]
        · by_cases hst : step s b (currOf s') = some s' <;>
            simp only [hst, and_self, and_false, ↓reduceIte, mul_zero]
        · intro v' _ hv'; exact ite_eq_right_iff.mpr fun h ↦ (hv' h.1).elim
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      rw [hsum_v true, hsum_v false, add_comm, ← mul_add]; rfl

/-- Evaluates the total DP sum of a layered DAG over `Option State` as a sum over surviving
walk-step sequences weighted by `(-loopWeight) ^ m * cycleListWeight g cs`. -/
theorem optionDAG_totalVal_eq_sum_walks {n : ℕ} (hn : 0 < n)
    {State : Type*} [Fintype State] [DecidableEq State]
    {R : Type*} [CommRing R] (loopWeight : R)
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R)
    (s₀ : State) (currOf : State → Fin (2 * n)) (headOf : State → Fin (2 * n))
    (hs₀_curr : currOf s₀ = ⟨0, by omega⟩) (hs₀_head : headOf s₀ = ⟨0, by omega⟩)
    (step : State → Bool → Fin (2 * n) → Option State)
    (hstep_curr : ∀ s b v' s', step s b v' = some s' → currOf s' = v')
    (hstep_head : ∀ s b v' s', step s b v' = some s' → headOf s' = if b then v' else headOf s)
    (hstep_disj : ∀ s v' s', ¬ (step s false v' = some s' ∧ step s true v' = some s'))
    (finalPred : State → Prop) [DecidablePred finalPred]
    (G : LayeredDAG (2 * n) (Option State) R)
    (hG_init : ∀ x, G.init x = if x = some s₀ then 1 else 0)
    (hG_step : ∀ (l : Fin (2 * n)), l.val + 1 < 2 * n → ∀ (s s' : State),
      G.weight l (some s) (some s') =
        (if step s false (currOf s') = some s' then g (currOf s) (currOf s') else 0) +
          (if step s true (currOf s') = some s' then -loopWeight * g (currOf s) (headOf s) else 0))
    (hG_final : ∀ (l : Fin (2 * n)), l.val + 1 = 2 * n → ∀ (a b : Option State),
      G.weight l a b =
        match a, b with
        | some s, none => if finalPred s then -loopWeight * g (currOf s) (headOf s) else 0
        | _, _ => 0)
    (hG_none_left : ∀ (l : Fin (2 * n)) (b : Option State), G.weight l none b = 0)
    (hG_none_right : ∀ (l : Fin (2 * n)), l.val + 1 < 2 * n → ∀ (a : Option State),
      G.weight l a none = 0) :
    G.totalVal =
      ∑ w ∈ Finset.univ.filter (fun w : WalkStepSeq n (2 * n - 1) ↦
          ∃ s, evalStepSeq s₀ step w = some s ∧ finalPred s),
        (-loopWeight) ^ (walkCycles w).length * cycleListWeight g (walkCycles w) := by
  obtain ⟨ih_none, ih_ends, ih_some⟩ :=
    optionDAG_nodeVal_eq_sum_walkStepSeq hn loopWeight g s₀ currOf headOf hs₀_curr hs₀_head
      step hstep_curr hstep_head hstep_disj G hG_init hG_step hG_none_left hG_none_right
      (2 * n - 1) (by omega)
  let l : Fin (2 * n) := ⟨2 * n - 1, by omega⟩
  have hl_eq : l.val + 1 = 2 * n := by dsimp [l]; omega
  have hlast : Fin.last (2 * n) = l.succ := by ext; simp [l]; omega
  have hcast : (⟨2 * n - 1, by omega⟩ : Fin (2 * n + 1)) = l.castSucc := rfl
  rw [LayeredDAG.totalVal_def, Fintype.sum_option, hlast]
  have hsome_zero : (∑ s : State, G.nodeVal l.succ (some s)) = 0 := by
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [LayeredDAG.nodeVal_succ]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [hG_final l hl_eq a (some s)]
    cases a <;> simp
  rw [hsome_zero, add_zero, LayeredDAG.nodeVal_succ, ← hcast, Fintype.sum_option, ih_none,
    zero_mul, zero_add]
  symm
  rw [Finset.sum_filter,
    sum_fiber_option (evalStepSeq s₀ step) _ (fun w hw ↦ by simp [hw])]
  simp_rw [ih_some, hG_final l hl_eq _ none, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
  obtain ⟨hcurr, hhead⟩ := ih_ends w s hw
  obtain ⟨hne, hmem⟩ := walkCycles_nonempty w
  by_cases hpred : finalPred s
  · simp only [hw, Option.some.injEq, exists_eq_left', hpred, ↓reduceIte, hcurr, hhead]
    exact (openPrefixWeight_closeFinal loopWeight g hn _ hne hmem).symm
  · simp [hw, hpred]

/-- Weighted variant of `optionDAG_totalVal_eq_sum_walks` multiplying the terminal closing edge
at level `2 * n - 1` by a state-dependent factor `finalFactor s`. -/
theorem optionDAG_totalVal_eq_sum_walks_weighted {n : ℕ} (hn : 0 < n)
    {State : Type*} [Fintype State] [DecidableEq State]
    {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R)
    (s₀ : State) (currOf : State → Fin (2 * n)) (headOf : State → Fin (2 * n))
    (hs₀_curr : currOf s₀ = ⟨0, by omega⟩) (hs₀_head : headOf s₀ = ⟨0, by omega⟩)
    (step : State → Bool → Fin (2 * n) → Option State)
    (hstep_curr : ∀ s b v' s', step s b v' = some s' → currOf s' = v')
    (hstep_head : ∀ s b v' s', step s b v' = some s' → headOf s' = if b then v' else headOf s)
    (hstep_disj : ∀ s v' s', ¬ (step s false v' = some s' ∧ step s true v' = some s'))
    (finalPred : State → Prop) [DecidablePred finalPred]
    (finalFactor : State → R)
    (G : LayeredDAG (2 * n) (Option State) R)
    (hG_init : ∀ x, G.init x = if x = some s₀ then 1 else 0)
    (hG_step : ∀ (l : Fin (2 * n)), l.val + 1 < 2 * n → ∀ (s s' : State),
      G.weight l (some s) (some s') =
        (if step s false (currOf s') = some s' then g (currOf s) (currOf s') else 0) +
          (if step s true (currOf s') = some s' then -g (currOf s) (headOf s) else 0))
    (hG_final : ∀ (l : Fin (2 * n)), l.val + 1 = 2 * n → ∀ (a b : Option State),
      G.weight l a b =
        match a, b with
        | some s, none =>
          if finalPred s then finalFactor s * (-g (currOf s) (headOf s)) else 0
        | _, _ => 0)
    (hG_none_left : ∀ (l : Fin (2 * n)) (b : Option State), G.weight l none b = 0)
    (hG_none_right : ∀ (l : Fin (2 * n)), l.val + 1 < 2 * n → ∀ (a : Option State),
      G.weight l a none = 0) :
    G.totalVal =
      ∑ w ∈ Finset.univ.filter (fun w : WalkStepSeq n (2 * n - 1) ↦
          ∃ s, evalStepSeq s₀ step w = some s ∧ finalPred s),
        (match evalStepSeq s₀ step w with | some s => finalFactor s | none => 0) *
          ((-1 : R) ^ (walkCycles w).length * cycleListWeight g (walkCycles w)) := by
  have hG_step' : ∀ (l : Fin (2 * n)), l.val + 1 < 2 * n → ∀ (s s' : State),
      G.weight l (some s) (some s') =
        (if step s false (currOf s') = some s' then g (currOf s) (currOf s') else 0) +
          (if step s true (currOf s') = some s' then -(1 : R) * g (currOf s) (headOf s) else 0) :=
    fun l hl s s' ↦ by simpa using hG_step l hl s s'
  obtain ⟨ih_none, ih_ends, ih_some⟩ :=
    optionDAG_nodeVal_eq_sum_walkStepSeq hn (1 : R) g s₀ currOf headOf hs₀_curr hs₀_head
      step hstep_curr hstep_head hstep_disj G hG_init hG_step' hG_none_left hG_none_right
      (2 * n - 1) (by omega)
  let l : Fin (2 * n) := ⟨2 * n - 1, by omega⟩
  have hl_eq : l.val + 1 = 2 * n := by dsimp [l]; omega
  have hlast : Fin.last (2 * n) = l.succ := by ext; simp [l]; omega
  have hcast : (⟨2 * n - 1, by omega⟩ : Fin (2 * n + 1)) = l.castSucc := rfl
  rw [LayeredDAG.totalVal_def, Fintype.sum_option, hlast]
  have hsome_zero : (∑ s : State, G.nodeVal l.succ (some s)) = 0 := by
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [LayeredDAG.nodeVal_succ]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [hG_final l hl_eq a (some s)]
    cases a <;> simp
  rw [hsome_zero, add_zero, LayeredDAG.nodeVal_succ, ← hcast, Fintype.sum_option, ih_none,
    zero_mul, zero_add]
  symm
  rw [Finset.sum_filter,
    sum_fiber_option (evalStepSeq s₀ step) _ (fun w hw ↦ by simp [hw])]
  simp_rw [ih_some, hG_final l hl_eq _ none, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
  obtain ⟨hcurr, hhead⟩ := ih_ends w s hw
  obtain ⟨hne, hmem⟩ := walkCycles_nonempty w
  by_cases hpred : finalPred s
  · simp only [hw, Option.some.injEq, exists_eq_left', hpred, ↓reduceIte, hcurr, hhead]
    have hcl := openPrefixWeight_closeFinal (1 : R) g hn (walkCycles w) hne hmem
    simp only [neg_mul, one_mul] at hcl
    rw [← hcl]; ring
  · simp [hw, hpred]

private def stepCycles {α : Type*} (cs : List (List α)) (b : Bool) (v' : α) : List (List α) :=
  if b then cs ++ [[v']] else appendToLastCycle cs v'

private theorem stepCycles_cons {α : Type*} (c d : List α) (ds : List (List α))
    (b : Bool) (v' : α) :
    stepCycles (c :: d :: ds) b v' = c :: stepCycles (d :: ds) b v' := by
  cases b <;> rfl

private theorem stepCycles_inj {α : Type*} :
    ∀ (cs₁ cs₂ : List (List α)),
      cs₁ ≠ [] → cs₂ ≠ [] → (∀ c ∈ cs₁, c ≠ []) → (∀ c ∈ cs₂, c ≠ []) →
      ∀ (b₁ b₂ : Bool) (v₁ v₂ : α),
      stepCycles cs₁ b₁ v₁ = stepCycles cs₂ b₂ v₂ → cs₁ = cs₂ ∧ b₁ = b₂ ∧ v₁ = v₂
  | [], _, hcs₁, _, _, _, _, _, _, _, _ => (hcs₁ rfl).elim
  | _, [], _, hcs₂, _, _, _, _, _, _, _ => (hcs₂ rfl).elim
  | [c₁], [c₂], _, _, _, _, b₁, b₂, v₁, v₂, h => by
    cases b₁ <;> cases b₂ <;>
      simp only [stepCycles, appendToLastCycle_singleton, Bool.false_eq_true, ↓reduceIte,
        List.singleton_append] at h
    · injection h with h'
      exact ⟨by rw [List.append_inj_left' h' rfl], rfl,
        List.singleton_inj.mp (List.append_inj_right' h' rfl)⟩
    · injection h with _ htl; cases htl
    · injection h with _ htl; cases htl
    · injection h with hc htl; injection htl with hv _
      exact ⟨by rw [hc], rfl, List.singleton_inj.mp hv⟩
  | [c₁], c₂ :: d₂ :: ds₂, _, _, _, hne₂, b₁, b₂, v₁, v₂, h => by
    exfalso
    cases b₁ <;> cases b₂ <;>
      simp only [stepCycles, appendToLastCycle_cons_cons, Bool.false_eq_true, ↓reduceIte] at h
    · injection h with _ htl; cases ds₂ <;> simp at htl
    · have hlen := congrArg List.length h; simp at hlen
    · injection h with _ htl
      cases ds₂ with
      | nil =>
        simp only [appendToLastCycle_singleton] at htl
        cases d₂ with
        | nil => exact hne₂ [] (by simp) rfl
        | cons _ tail => cases tail <;> simp at htl
      | cons _ tl => cases tl <;> simp at htl
    · have hlen := congrArg List.length h; simp at hlen
  | c₁ :: d₁ :: ds₁, [c₂], hcs₁, hcs₂, hne₁, hne₂, b₁, b₂, v₁, v₂, h => by
    obtain ⟨h1, h2, h3⟩ :=
      stepCycles_inj [c₂] (c₁ :: d₁ :: ds₁) hcs₂ hcs₁ hne₂ hne₁ b₂ b₁ v₂ v₁ h.symm
    exact ⟨h1.symm, h2.symm, h3.symm⟩
  | c₁ :: d₁ :: ds₁, c₂ :: d₂ :: ds₂, _, _, hne₁, hne₂, b₁, b₂, v₁, v₂, h => by
    rw [stepCycles_cons, stepCycles_cons] at h
    injection h with hc htl
    obtain ⟨h1, h2, h3⟩ := stepCycles_inj (d₁ :: ds₁) (d₂ :: ds₂) (by simp) (by simp)
      (fun e he ↦ hne₁ e (List.mem_cons_of_mem _ he))
      (fun e he ↦ hne₂ e (List.mem_cons_of_mem _ he)) b₁ b₂ v₁ v₂ htl
    exact ⟨by rw [hc, h1], h2, h3⟩
termination_by cs₁ => cs₁.length

theorem walkCycles_inj {n : ℕ} :
    ∀ {k : ℕ} {w₁ w₂ : WalkStepSeq n k}, walkCycles w₁ = walkCycles w₂ → w₁ = w₂
  | 0, (v₁, _), (v₂, _), h => by
    simp only [walkCycles_zero, List.cons.injEq, and_true] at h
    exact Prod.ext h (funext fun i ↦ Fin.elim0 i)
  | k + 1, (v₁, s₁), (v₂, s₂), h => by
    obtain ⟨hne₁, hmem₁⟩ := walkCycles_nonempty (v₁, Fin.init s₁)
    obtain ⟨hne₂, hmem₂⟩ := walkCycles_nonempty (v₂, Fin.init s₂)
    rw [walkCycles_succ, walkCycles_succ] at h
    obtain ⟨hcs, hb, hv⟩ := stepCycles_inj _ _ hne₁ hne₂ hmem₁ hmem₂ _ _ _ _ h
    have hinit := walkCycles_inj hcs
    have hst : s₁ (Fin.last k) = s₂ (Fin.last k) := Prod.ext hb hv
    exact Prod.ext (congrArg (Prod.fst (β := Fin k → Bool × Fin (2 * n))) hinit)
      (by
        rw [← Fin.snoc_init_self s₁, ← Fin.snoc_init_self s₂]
        have hsnd : Fin.init s₁ = Fin.init s₂ :=
          congrArg (Prod.snd (α := Fin (2 * n))) hinit
        rw [hsnd, hst])

/-- Constructs the unique `WalkStepSeq n k` tracing a given list of non-empty cycles of total
length `k + 1`. -/
def cyclesToWalkSeq {n : ℕ} :
    ∀ (k : ℕ) (cs : List (List (Fin (2 * n)))),
      (∀ c ∈ cs, c ≠ []) → cs.flatten.length = k + 1 →
      {w : WalkStepSeq n k // walkCycles w = cs}
  | 0, [], _, hlen => by simp at hlen
  | 0, [c], hne, hlen =>
    match c, hne c (List.mem_cons_self ..), hlen with
    | [], h0, _ => (h0 rfl).elim
    | [v₀], _, _ => ⟨(v₀, fun i ↦ Fin.elim0 i), rfl⟩
    | _ :: _ :: _, _, hlen => by simp at hlen
  | 0, _ :: _ :: _, hne, hlen => by
    have h1 := List.length_pos_of_ne_nil (hne _ (List.mem_cons_self ..))
    have h2 := List.length_pos_of_ne_nil (hne _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    simp at hlen; omega
  | k + 1, cs, hne, hlen => by
    have hcs : cs ≠ [] := by rintro rfl; simp at hlen
    let cl := cs.getLast hcs
    have hcl : cl ≠ [] := hne cl (List.getLast_mem hcs)
    let v' := cl.getLast hcl
    by_cases hdl_empty : cl.dropLast = []
    · have hcl_eq : cl = [v'] := by
        rw [← List.dropLast_append_getLast hcl, hdl_empty, List.nil_append]
      have hprev_len : cs.dropLast.flatten.length = k + 1 := by
        have h1 := congrArg (fun l ↦ l.flatten.length) (List.dropLast_append_getLast hcs)
        change (cs.dropLast ++ [cl]).flatten.length = cs.flatten.length at h1
        rw [List.flatten_append, List.length_append, hcl_eq, List.flatten_singleton,
          List.length_singleton, hlen] at h1; omega
      obtain ⟨w₀, hw₀⟩ := cyclesToWalkSeq k cs.dropLast
        (fun c hc ↦ hne c (List.dropLast_subset _ hc)) hprev_len
      refine ⟨(w₀.1, Fin.snoc w₀.2 (true, v')), ?_⟩
      rw [walkCycles_succ]
      simp only [Fin.init_snoc, Fin.snoc_last, ↓reduceIte, hw₀, ← hcl_eq]
      exact List.dropLast_append_getLast hcs
    · let cs' := cs.dropLast ++ [cl.dropLast]
      have hne' : ∀ c ∈ cs', c ≠ [] := fun c hc ↦ by
        rcases List.mem_append.mp hc with hc | hc
        · exact hne c (List.dropLast_subset _ hc)
        · simp only [List.mem_singleton] at hc; subst hc; exact hdl_empty
      have hprev_len : cs'.flatten.length = k + 1 := by
        have h1 := congrArg (fun l ↦ l.flatten.length) (List.dropLast_append_getLast hcs)
        change (cs.dropLast ++ [cl]).flatten.length = cs.flatten.length at h1
        have h2 := congrArg List.length (List.dropLast_append_getLast hcl)
        rw [List.flatten_append, List.flatten_singleton, List.length_append] at h1
        rw [List.length_append, List.length_singleton] at h2
        simp only [cs', List.flatten_append, List.flatten_singleton, List.length_append]; omega
      obtain ⟨w₀, hw₀⟩ := cyclesToWalkSeq k cs' hne' hprev_len
      refine ⟨(w₀.1, Fin.snoc w₀.2 (false, v')), ?_⟩
      rw [walkCycles_succ]
      simp only [Fin.init_snoc, Fin.snoc_last, Bool.false_eq_true, ↓reduceIte, hw₀]
      rw [appendToLastCycle_eq_dropLast _ _ (by simp [cs'])]
      simp only [cs', List.dropLast_concat, List.getLast_concat]
      rw [List.dropLast_append_getLast hcl, List.dropLast_append_getLast hcs]

theorem walkCycles_head_eq {n : ℕ} :
    ∀ {k : ℕ} (w : WalkStepSeq n k),
      ∃ cs_tl tl, walkCycles w = (w.1 :: cs_tl) :: tl
  | 0, (u₀, _) => ⟨[], [], rfl⟩
  | k + 1, (u₀, st) => by
    obtain ⟨cs_tl, tl, hih⟩ := walkCycles_head_eq (u₀, Fin.init st)
    rw [walkCycles_succ]
    split_ifs
    · rw [hih]; exact ⟨cs_tl, tl ++ [[(st (Fin.last k)).2]], rfl⟩
    · rw [hih]; cases tl with
      | nil => exact ⟨cs_tl ++ [(st (Fin.last k)).2], [], rfl⟩
      | cons d ds => exact ⟨cs_tl, appendToLastCycle (d :: ds) (st (Fin.last k)).2, rfl⟩

theorem isCanonicalCycleList_step_iff {n : ℕ} (hn : 0 < n) (b : Bool) :
    ∀ (cs : List (List (Fin (2 * n)))), cs ≠ [] → (∀ c ∈ cs, c ≠ []) →
      ∀ (v' : Fin (2 * n)),
      IsCanonicalCycleList (if b then cs ++ [[v']] else appendToLastCycle cs v') ↔
        IsCanonicalCycleList cs ∧ v' ∉ cs.flatten ∧ lastCycleHead hn cs < v'
  | [], hcs, _, _ => (hcs rfl).elim
  | [c], _, hne, v' => by
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil (hne c (List.mem_cons_self ..))
    cases b
    · have h_eq : (if false = true then [a :: l] ++ [[v']]
          else appendToLastCycle [a :: l] v') = [a :: (l ++ [v'])] := rfl
      rw [h_eq, isCanonicalCycleList_def, isCanonicalCycleList_def, lastCycleHead_singleton,
        List.headD_cons]
      constructor
      · rintro ⟨_, hnd, hmin, _⟩
        rw [List.flatten_singleton, List.nodup_cons, List.nodup_append, List.mem_append,
          List.mem_singleton, not_or] at hnd
        have hle_v : a ≤ v' :=
          hmin (a :: (l ++ [v'])) (List.mem_singleton.mpr rfl) v' (by simp) (by simp)
        refine ⟨⟨fun d hd ↦ by simp only [List.mem_singleton] at hd; subst hd; simp, ?_, ?_,
          List.pairwise_singleton _ _⟩, ?_, lt_of_le_of_ne hle_v hnd.1.2⟩
        · rw [List.flatten_singleton, List.nodup_cons]
          exact ⟨hnd.1.1, hnd.2.1⟩
        · intro d hd x hx _
          simp only [List.mem_singleton] at hd; subst hd
          rcases List.mem_cons.mp hx with rfl | hxl
          · exact le_rfl
          · exact hmin (a :: (l ++ [v'])) (List.mem_singleton.mpr rfl) x
              (List.mem_cons_of_mem _ (List.mem_append_left _ hxl)) (by simp)
        · rw [List.flatten_singleton, List.mem_cons, not_or]
          exact ⟨Ne.symm hnd.1.2, fun h ↦ hnd.2.2.2 v' h v' (List.mem_singleton.mpr rfl) rfl⟩
      · rintro ⟨⟨_, hnd, hmin, _⟩, hv', hlt⟩
        rw [List.flatten_singleton, List.nodup_cons] at hnd
        rw [List.flatten_singleton, List.mem_cons, not_or] at hv'
        refine ⟨fun d hd ↦ by simp only [List.mem_singleton] at hd; subst hd; simp, ?_, ?_,
          List.pairwise_singleton _ _⟩
        · rw [List.flatten_singleton, List.nodup_cons, List.nodup_append, List.mem_append,
            List.mem_singleton, not_or]
          refine ⟨⟨hnd.1, Ne.symm hv'.1⟩, hnd.2, List.nodup_singleton v', fun x hx y hy ↦ ?_⟩
          simp only [List.mem_singleton] at hy; subst hy; rintro rfl; exact hv'.2 hx
        · intro d hd x hx _
          simp only [List.mem_singleton] at hd; subst hd
          rcases List.mem_cons.mp hx with rfl | hxl
          · exact le_rfl
          · rcases List.mem_append.mp hxl with hxl | hxv
            · exact hmin (a :: l) (List.mem_singleton.mpr rfl) x
                (List.mem_cons_of_mem _ hxl) (by simp)
            · simp only [List.mem_singleton] at hxv; subst hxv; exact le_of_lt hlt
    · have h_eq : (if true = true then [a :: l] ++ [[v']]
          else appendToLastCycle [a :: l] v') = [a :: l, [v']] := rfl
      rw [h_eq, isCanonicalCycleList_def, isCanonicalCycleList_def, lastCycleHead_singleton,
        List.headD_cons]
      constructor
      · rintro ⟨_, hnd, hmin, hpw⟩
        rw [List.flatten_cons, List.flatten_singleton, List.nodup_append, List.nodup_cons] at hnd
        have hlt : a < v' :=
          (List.pairwise_cons.mp hpw).1 [v'] (List.mem_singleton.mpr rfl) (by simp) (by simp)
        refine ⟨⟨fun d hd ↦ by simp only [List.mem_singleton] at hd; subst hd; simp, ?_, ?_,
          List.pairwise_singleton _ _⟩, ?_, hlt⟩
        · rw [List.flatten_singleton, List.nodup_cons]
          exact hnd.1
        · intro d hd x hx _
          simp only [List.mem_singleton] at hd; subst hd
          exact hmin (a :: l) (List.mem_cons_self ..) x hx (by simp)
        · rw [List.flatten_singleton, List.mem_cons, not_or]
          exact ⟨fun h ↦ hnd.2.2 a (List.mem_cons_self ..) v' (List.mem_singleton.mpr rfl) h.symm,
            fun h ↦ hnd.2.2 v' (List.mem_cons_of_mem _ h) v' (List.mem_singleton.mpr rfl) rfl⟩
      · rintro ⟨⟨_, hnd, hmin, _⟩, hv', hlt⟩
        rw [List.flatten_singleton, List.nodup_cons] at hnd
        rw [List.flatten_singleton, List.mem_cons, not_or] at hv'
        refine ⟨fun d hd ↦ ?_, ?_, ?_, ?_⟩
        · rcases List.mem_cons.mp hd with rfl | hd
          · simp
          · simp only [List.mem_singleton] at hd; subst hd; simp
        · rw [List.flatten_cons, List.flatten_singleton, List.nodup_append, List.nodup_cons]
          refine ⟨hnd, List.nodup_singleton v', fun x hx y hy ↦ ?_⟩
          simp only [List.mem_singleton] at hy; subst hy
          rcases List.mem_cons.mp hx with rfl | hxl
          · exact Ne.symm hv'.1
          · rintro rfl; exact hv'.2 hxl
        · intro d hd x hx _
          rcases List.mem_cons.mp hd with rfl | hd
          · exact hmin (a :: l) (List.mem_singleton.mpr rfl) x hx (by simp)
          · simp only [List.mem_singleton] at hd; subst hd
            simp only [List.mem_singleton] at hx; subst hx; exact le_rfl
        · exact List.pairwise_cons.mpr ⟨fun d hd _ _ ↦ by
            simp only [List.mem_singleton] at hd; subst hd; exact hlt, List.pairwise_singleton _ _⟩
  | c :: d :: cs, _, hne, v' => by
    have hne' : ∀ e ∈ d :: cs, e ≠ [] := fun e he ↦ hne e (List.mem_cons_of_mem c he)
    have hstep_eq :
        (if b then (c :: d :: cs) ++ [[v']] else appendToLastCycle (c :: d :: cs) v') =
        c :: (if b then (d :: cs) ++ [[v']] else appendToLastCycle (d :: cs) v') := by
      cases b <;> rfl
    have hflat_step :
        (if b then (d :: cs) ++ [[v']] else appendToLastCycle (d :: cs) v').flatten =
        (d :: cs).flatten ++ [v'] := by
      cases b
      · exact flatten_appendToLastCycle (d :: cs) v'
      · simp [List.flatten_append]
    have hhead_step : ∀ e (he : e ≠ []),
        e ∈ (if b then (d :: cs) ++ [[v']] else appendToLastCycle (d :: cs) v') →
        (∃ (e₀ : List (Fin (2 * n))) (he₀ : e₀ ∈ d :: cs) (he₀_ne : e₀ ≠ []),
          e.head he = e₀.head he₀_ne) ∨
        (b = true ∧ e = [v']) := by
      intro e he hmem; cases b
      · simp only [Bool.false_eq_true, ↓reduceIte,
          mem_appendToLastCycle_iff (d :: cs) (List.cons_ne_nil d cs)] at hmem
        rcases hmem with hmem | rfl
        · exact Or.inl ⟨e, List.dropLast_subset _ hmem, hne' e (List.dropLast_subset _ hmem), rfl⟩
        · refine Or.inl ⟨(d :: cs).getLast (by simp), List.getLast_mem (List.cons_ne_nil d cs),
            hne' _ (List.getLast_mem (List.cons_ne_nil d cs)), ?_⟩
          obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil
            (hne' _ (List.getLast_mem (List.cons_ne_nil d cs)))
          simp [hal]
      · simp only [↓reduceIte, List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hmem | rfl
        · exact Or.inl ⟨e, hmem, hne' e hmem, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
    obtain ⟨ih_mp, ih_mpr⟩ := isCanonicalCycleList_step_iff hn b (d :: cs) (by simp) hne' v'
    rw [hstep_eq, isCanonicalCycleList_cons_iff, isCanonicalCycleList_cons_iff]
    simp only [lastCycleHead_cons_cons]
    refine ⟨fun ⟨⟨hc_ne, hne_st⟩, ⟨hnd_c, hnd_st, hdisj_st⟩, ⟨hmin_c, hmin_st⟩, hpw_c, hpw_st⟩ ↦ ?_,
      fun ⟨⟨⟨hc_ne, hne_d⟩, ⟨hnd_c, hnd_d, hdisj_d⟩, ⟨hmin_c, hmin_d⟩, hpw_c, hpw_d⟩, hv', hlt⟩ ↦
        ?_⟩
    · have ih1 := ih_mp (isCanonicalCycleList_def _ |>.mpr ⟨hne_st, hnd_st, hmin_st, hpw_st⟩)
      rw [isCanonicalCycleList_def] at ih1
      obtain ⟨⟨hne_d, hnd_d, hmin_d, hpw_d⟩, hv'_d, hlt_d⟩ := ih1
      refine ⟨⟨⟨hc_ne, hne_d⟩, ⟨hnd_c, hnd_d, fun x hxc y hyd ↦ ?_⟩, ⟨hmin_c, hmin_d⟩,
        fun e he hc1 he1 ↦ ?_, hpw_d⟩, ?_, hlt_d⟩
      · exact hdisj_st x hxc y (by rw [hflat_step]; exact List.mem_append_left _ hyd)
      · cases b
        · by_cases hlast : e = (d :: cs).getLast (by simp)
          · have hmem_last : ((d :: cs).getLast (by simp) ++ [v']) ∈
                if false = true then (d :: cs) ++ [[v']] else appendToLastCycle (d :: cs) v' := by
              simp only [Bool.false_eq_true, ↓reduceIte,
                mem_appendToLastCycle_iff (d :: cs) (List.cons_ne_nil d cs)]
              exact Or.inr trivial
            have hlt_last := hpw_c _ hmem_last hc1 (by simp)
            subst hlast
            obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil he1
            simpa [hal] using hlt_last
          · have he_st : e ∈ if false = true then (d :: cs) ++ [[v']]
                else appendToLastCycle (d :: cs) v' := by
              simp only [Bool.false_eq_true, ↓reduceIte,
                mem_appendToLastCycle_iff (d :: cs) (List.cons_ne_nil d cs)]
              refine Or.inl ?_
              have hdecomp := List.dropLast_append_getLast (show d :: cs ≠ [] by simp)
              rw [← hdecomp, List.mem_append, List.mem_singleton] at he
              exact he.resolve_right hlast
            exact hpw_c e he_st hc1 he1
        · exact hpw_c e (List.mem_append_left _ he) hc1 he1
      · rw [List.flatten_cons, List.mem_append, not_or]; refine ⟨fun hvc ↦ ?_, hv'_d⟩
        exact hdisj_st v' hvc v' (by rw [hflat_step]; simp) rfl
    · rw [List.flatten_cons, List.mem_append, not_or] at hv'
      have ih2 := ih_mpr ⟨isCanonicalCycleList_def _ |>.mpr ⟨hne_d, hnd_d, hmin_d, hpw_d⟩,
        hv'.2, hlt⟩
      rw [isCanonicalCycleList_def] at ih2
      obtain ⟨hne_st, hnd_st, hmin_st, hpw_st⟩ := ih2
      refine ⟨⟨hc_ne, hne_st⟩, ⟨hnd_c, hnd_st, fun x hxc y hyd ↦ ?_⟩, ⟨hmin_c, hmin_st⟩,
        fun e he hc1 he1 ↦ ?_, hpw_st⟩
      · rw [hflat_step, List.mem_append, List.mem_singleton] at hyd
        rcases hyd with hyd | rfl
        · exact hdisj_d x hxc y hyd
        · rintro rfl; exact hv'.1 hxc
      · rcases hhead_step e he1 he with ⟨e₀, he₀, he₀_ne, hhd⟩ | ⟨_, rfl⟩
        · rw [hhd]; exact hpw_c e₀ he₀ hc1 he₀_ne
        · have hlast_mem : (d :: cs).getLast (by simp) ∈ d :: cs := List.getLast_mem (by simp)
          have hlast_ne := hne' _ hlast_mem
          have hlt1 := hpw_c _ hlast_mem hc1 hlast_ne
          have hlt2 := lastCycleHead_eq_getLast hn (d :: cs) (by simp) hne' ▸ hlt
          simpa using lt_trans hlt1 hlt2


end

end Papers.arxiv_2309_13774
