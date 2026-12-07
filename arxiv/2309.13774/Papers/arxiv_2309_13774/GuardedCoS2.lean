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

public import Papers.arxiv_2309_13774.NonsymmetrisedSum
import Mathlib.Tactic.Ring

/-!
# Guarded CoS-2 Layered DAGs, Reachability, and Orbit Bijections

Shared infrastructure for nonsymmetrised CoS-2 variants (`main.tex:124-137`, Section II.E):
- Vertex-set guarded transitions (`guardedCoS2Step`, `guardedCoS2Graph`) and exact evaluation
  (`guardedCoS2Graph_eval_eq_sum`).
- Guarded reachability (`IsGuardedCoS2Reachable`) and general node/edge complexity upper bounds
  (`guardedCoS2_nodes_le`, `guardedCoS2_edges_le`).
- Orbit equivalence (`connectedOrbitSetoid`, `orbit_equiv_of_free_unique`) and group-factorization
  identities (`connectedPerms_card_and_sum_of_free_unique`).

## Source correspondence

- `main.tex` (Section II.E, lines 124-137)

## Formalization Notes

None.
-/

namespace Papers.arxiv_2309_13774

public section

/-! ### Guarded CoS-2 layered DAG and walk evaluation -/

/-- Permutation satisfies ordered-interaction-ends condition if `i` precedes `i + n` in
`cos2WalkCycles n σ`. -/
def OrderedEndsP (n : ℕ) (σ : Equiv.Perm (Fin (2 * n))) : Prop :=
  PrefixOrderedEnds n (cos2WalkCycles n σ).flatten

theorem orderedEndsP_iff (n : ℕ) (σ : Equiv.Perm (Fin (2 * n))) :
    OrderedEndsP n σ ↔ PrefixOrderedEnds n (cos2WalkCycles n σ).flatten := by rfl

/-- Permutation satisfies full vertex ordering if both `i` precedes `i + n` and `0..n-1` appear
in increasing order in `cos2WalkCycles n σ`. -/
def OrderedAllP (n : ℕ) (σ : Equiv.Perm (Fin (2 * n))) : Prop :=
  PrefixOrderedEnds n (cos2WalkCycles n σ).flatten ∧
    PrefixOrderedVerts n (cos2WalkCycles n σ).flatten

theorem orderedAllP_iff (n : ℕ) (σ : Equiv.Perm (Fin (2 * n))) :
    OrderedAllP n σ ↔ PrefixOrderedEnds n (cos2WalkCycles n σ).flatten ∧
      PrefixOrderedVerts n (cos2WalkCycles n σ).flatten := by rfl

/-- Computable `DecidablePred` instance for `OrderedEndsP n`. -/
instance instDecidablePredOrderedEndsP (n : ℕ) : DecidablePred (OrderedEndsP n) := fun σ ↦
  decidable_of_iff (PrefixOrderedEnds n (cos2WalkCycles n σ).flatten)
    (orderedEndsP_iff n σ).symm

/-- Computable `DecidablePred` instance for `OrderedAllP n`. -/
instance instDecidablePredOrderedAllP (n : ℕ) : DecidablePred (OrderedAllP n) := fun σ ↦
  decidable_of_iff
    (PrefixOrderedEnds n (cos2WalkCycles n σ).flatten ∧
      PrefixOrderedVerts n (cos2WalkCycles n σ).flatten)
    (orderedAllP_iff n σ).symm

/-- `cos2Step` restricted by a vertex-set guard `guard s.visited v`. -/
def guardedCoS2Step {n : ℕ} (P : Pairing n) (guard : Finset (Fin (2 * n)) → Fin (2 * n) → Prop)
    [∀ V v, Decidable (guard V v)] (s : CoS2State n) (isClose : Bool) (v : Fin (2 * n)) :
    Option (CoS2State n) :=
  if guard s.visited v then cos2Step P s isClose v else none

theorem guardedCoS2Step_eq_some_iff {n : ℕ} (P : Pairing n)
    (guard : Finset (Fin (2 * n)) → Fin (2 * n) → Prop) [∀ V v, Decidable (guard V v)]
    (s : CoS2State n) (b : Bool) (v : Fin (2 * n)) (s' : CoS2State n) :
    guardedCoS2Step P guard s b v = some s' ↔
      guard s.visited v ∧ cos2Step P s b v = some s' := by
  dsimp only [guardedCoS2Step]; split_ifs with h <;> simp [h]

theorem guardedCoS2Step_curr {n : ℕ} (P : Pairing n)
    (guard : Finset (Fin (2 * n)) → Fin (2 * n) → Prop) [∀ V v, Decidable (guard V v)]
    (s : CoS2State n) (b : Bool) (v : Fin (2 * n)) (s' : CoS2State n)
    (h : guardedCoS2Step P guard s b v = some s') : s'.curr = v := by
  dsimp only [guardedCoS2Step] at h; split_ifs at h; exact cos2Step_curr P s b v s' h

theorem guardedCoS2Step_head {n : ℕ} (P : Pairing n)
    (guard : Finset (Fin (2 * n)) → Fin (2 * n) → Prop) [∀ V v, Decidable (guard V v)]
    (s : CoS2State n) (b : Bool) (v : Fin (2 * n)) (s' : CoS2State n)
    (h : guardedCoS2Step P guard s b v = some s') : s'.head = if b then v else s.head := by
  dsimp only [guardedCoS2Step] at h; split_ifs at h; exact cos2Step_head P s b v s' h

theorem guardedCoS2Step_disj {n : ℕ} (P : Pairing n)
    (guard : Finset (Fin (2 * n)) → Fin (2 * n) → Prop) [∀ V v, Decidable (guard V v)]
    (s : CoS2State n) (v : Fin (2 * n)) (s' : CoS2State n) :
    ¬ (guardedCoS2Step P guard s false v = some s' ∧
        guardedCoS2Step P guard s true v = some s') := by
  rintro ⟨hf, ht⟩; dsimp only [guardedCoS2Step] at hf ht; split_ifs at hf ht
  exact cos2Step_disj P s v s' ⟨hf, ht⟩

/-- Guarded CoS-2 layered DAG restricting transitions by `guard s.visited s'.curr`. -/
def guardedCoS2Graph (n : ℕ) (P : Pairing n) (guard : Finset (Fin (2 * n)) → Fin (2 * n) → Prop)
    [∀ V v, Decidable (guard V v)] (N : ℕ) {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) : LayeredDAG (2 * n) (CoS2Node n) R where
  init x :=
    if hn : 0 < n then
      let v₀ : Fin (2 * n) := ⟨0, by omega⟩; if x = some ⟨v₀, v₀, {v₀}⟩ then 1 else 0
    else if x = none then 1 else 0
  weight l a b :=
    if l.val + 1 < 2 * n then match a, b with
      | some s, some s' =>
        (if guardedCoS2Step P guard s false s'.curr = some s' then g s.curr s'.curr else 0) +
          (if guardedCoS2Step P guard s true s'.curr = some s'
           then -(N : R) * g s.curr s.head else 0)
      | _, _ => 0
    else match a, b with
      | some s, none => if s.visited = Finset.univ then -(N : R) * g s.curr s.head else 0
      | _, _ => 0

private theorem evalStepSeq_guarded_eq {n : ℕ} (hn : 0 < n) (P : Pairing n)
    (guard : Finset (Fin (2 * n)) → Fin (2 * n) → Prop) [∀ V v, Decidable (guard V v)]
    (GPred : List (Fin (2 * n)) → Prop) (hG_base : ∀ v₀, v₀ = ⟨0, by omega⟩ → GPred [v₀])
    (hG_step : ∀ l v', l ≠ [] → (GPred (l ++ [v']) ↔ GPred l ∧ guard l.toFinset v')) :
    ∀ {k : ℕ} (w : WalkStepSeq n k),
      ((∃ s, evalStepSeq ⟨⟨0, by omega⟩, ⟨0, by omega⟩, {⟨0, by omega⟩}⟩
        (guardedCoS2Step P guard) w = some s) ↔
        (∃ s, evalStepSeq ⟨⟨0, by omega⟩, ⟨0, by omega⟩, {⟨0, by omega⟩}⟩
          (cos2Step P) w = some s) ∧ GPred (walkCycles w).flatten) ∧
      (∀ s, evalStepSeq ⟨⟨0, by omega⟩, ⟨0, by omega⟩, {⟨0, by omega⟩}⟩
        (guardedCoS2Step P guard) w = some s →
        evalStepSeq ⟨⟨0, by omega⟩, ⟨0, by omega⟩, {⟨0, by omega⟩}⟩ (cos2Step P) w = some s)
  | 0, (v₀, _) => by
    rw [evalStepSeq_zero, evalStepSeq_zero, walkCycles_zero]; split_ifs with hv₀
    · exact ⟨⟨fun _ ↦ ⟨⟨_, rfl⟩, hG_base v₀ hv₀⟩, fun _ ↦ ⟨_, rfl⟩⟩, fun _ hs ↦ hs⟩
    · exact ⟨⟨fun ⟨_, hs⟩ ↦ by simp at hs, fun ⟨⟨_, hs⟩, _⟩ ↦ by simp at hs⟩,
        fun _ hs ↦ by simp at hs⟩
  | k + 1, (v₀, steps) => by
    obtain ⟨ih_iff, ih_eq⟩ :=
      evalStepSeq_guarded_eq hn P guard GPred hG_base hG_step (v₀, Fin.init steps)
    rw [evalStepSeq_succ, evalStepSeq_succ, walkCycles_succ]
    rcases steps (Fin.last k) with ⟨b, v'⟩; dsimp only
    have hflat : (if b = true then walkCycles (v₀, Fin.init steps) ++ [[v']] else
        appendToLastCycle (walkCycles (v₀, Fin.init steps)) v').flatten =
        (walkCycles (v₀, Fin.init steps)).flatten ++ [v'] := by
      cases b
      · exact flatten_appendToLastCycle _ _
      · simp [List.flatten_append]
    have hfl_ne : (walkCycles (v₀, Fin.init steps)).flatten ≠ [] := by
      obtain ⟨c₀, _, hc⟩ := walkCycles_head_eq (v₀, Fin.init steps); rw [hc]; simp
    rw [hflat, hG_step _ v' hfl_ne]
    refine ⟨⟨?_, ?_⟩, fun s' hev ↦ ?_⟩
    · rintro ⟨s', hev⟩
      cases hprev : evalStepSeq _ (guardedCoS2Step P guard) (v₀, Fin.init steps) with
      | none => rw [hprev] at hev; simp at hev
      | some s =>
        rw [hprev] at hev; dsimp only [guardedCoS2Step] at hev; split_ifs at hev with hgd
        have heq_s := ih_eq s hprev; rw [heq_s]
        exact ⟨⟨s', hev⟩, (ih_iff.mp ⟨s, hprev⟩).2,
          ((evalStepSeq_cos2Step_spec hn P _).2 s heq_s).1 ▸ hgd⟩
    · rintro ⟨⟨s', hev⟩, hgp, hgd⟩
      cases hprev : evalStepSeq _ (cos2Step P) (v₀, Fin.init steps) with
      | none => rw [hprev] at hev; simp at hev
      | some s =>
        rw [hprev] at hev; obtain ⟨s₀, hs₀⟩ := ih_iff.mpr ⟨⟨s, hprev⟩, hgp⟩
        have hs₀_eq : s₀ = s := Option.some.inj ((ih_eq s₀ hs₀).symm.trans hprev)
        subst hs₀_eq; rw [hs₀]; refine ⟨s', ?_⟩; dsimp only [guardedCoS2Step]
        have hgd' := ((evalStepSeq_cos2Step_spec hn P _).2 s₀ hprev).1 ▸ hgd
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hgd' h)]; exact hev
    · cases hprev : evalStepSeq _ (guardedCoS2Step P guard) (v₀, Fin.init steps) with
      | none => rw [hprev] at hev; simp at hev
      | some s =>
        rw [hprev] at hev; dsimp only [guardedCoS2Step] at hev; split_ifs at hev
        rw [ih_eq s hprev]; exact hev

theorem guardedCoS2Graph_eval_eq_sum (n : ℕ)
    (guard : Finset (Fin (2 * n)) → Fin (2 * n) → Prop) [∀ V v, Decidable (guard V v)]
    (GPred : List (Fin (2 * n)) → Prop) (hG_nil : GPred [])
    (hG_base : ∀ hn : 0 < n, ∀ v₀, v₀ = ⟨0, by omega⟩ → GPred [v₀])
    (hG_step : ∀ l v', l ≠ [] → (GPred (l ++ [v']) ↔ GPred l ∧ guard l.toFinset v'))
    (Q : Equiv.Perm (Fin (2 * n)) → Prop) [DecidablePred Q]
    (hQ : ∀ σ, Q σ ↔ IsConnectedPerm (canonicalPairing n) σ ∧ GPred (cos2WalkCycles n σ).flatten)
    (N : ℕ) {R : Type*} [CommRing R] (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    (guardedCoS2Graph n (canonicalPairing n) guard N g).totalVal =
      ∑ σ ∈ Finset.univ.filter Q,
        (Equiv.Perm.sign σ : R) * (N : R) ^ permNumCycles σ * permWeight g σ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have htot : (guardedCoS2Graph 0 (canonicalPairing 0) guard N g).totalVal = 1 := by
      rw [LayeredDAG.totalVal_def, show Fin.last (2 * 0) = 0 from rfl, Fintype.sum_option]
      simp [guardedCoS2Graph]
    have hfilt : (Finset.univ.filter Q : Finset (Equiv.Perm (Fin (2 * 0)))) = {1} := by
      ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hQ]
      refine ⟨fun _ ↦ Equiv.ext fun x ↦ Fin.elim0 x, fun h ↦ ?_⟩
      subst h; refine ⟨by rw [isConnectedPerm_def]; intro x; exact Fin.elim0 x, ?_⟩
      rw [cos2WalkCycles_zero, List.flatten_nil]; exact hG_nil
    rw [htot, hfilt, Finset.sum_singleton, permNumCycles_zero_one, permWeight_def]; simp
  · let s₀ : CoS2State n := ⟨⟨0, by omega⟩, ⟨0, by omega⟩, {⟨0, by omega⟩}⟩
    let step := guardedCoS2Step (canonicalPairing n) guard
    rw [optionDAG_totalVal_eq_sum_walks hn (N : R) g s₀ CoS2State.curr CoS2State.head rfl rfl
      step (guardedCoS2Step_curr _ guard) (guardedCoS2Step_head _ guard)
      (guardedCoS2Step_disj _ guard) (fun s : CoS2State n ↦ s.visited = Finset.univ)
      (guardedCoS2Graph n (canonicalPairing n) guard N g)
      (fun x ↦ by simp [guardedCoS2Graph, hn, s₀])
      (fun l hl s s' ↦ by dsimp only [guardedCoS2Graph, step]; simp [hl])
      (fun l hl a b ↦ by
        have hnot : ¬ l.val + 1 < 2 * n := by omega
        simp only [guardedCoS2Graph, hnot, ↓reduceIte]; cases a <;> cases b <;> simp)
      (fun l b ↦ by simp only [guardedCoS2Graph]; split_ifs <;> rfl)
      (fun l hl a ↦ by simp only [guardedCoS2Graph, hl, ↓reduceIte])]
    refine sum_cos2Walks_eq_perm_sum hn (canonicalPairing n) N g s₀ step
      (fun s : CoS2State n ↦ s.visited = Finset.univ) Q (fun w ↦ ?_)
      (fun σ hσ ↦ ((hQ σ).mp hσ).1)
    have hev := evalStepSeq_guarded_eq hn (canonicalPairing n) guard GPred (hG_base hn) hG_step w
    refine ⟨fun ⟨s, hs, hvis⟩ ↦ ?_, fun ⟨hcan, huniv, hq⟩ ↦ ?_⟩
    · have hs0 := hev.2 s hs
      have hcan := ((evalStepSeq_cos2Step_spec hn (canonicalPairing n) w).1.mp ⟨s, hs0⟩).2
      have hvis0 := ((evalStepSeq_cos2Step_spec hn (canonicalPairing n) w).2 s hs0).1
      have huniv : ∀ x, x ∈ (walkCycles w).flatten := fun x ↦
        List.mem_toFinset.mp (hvis0 ▸ hvis ▸ Finset.mem_univ x)
      have hgp := (hev.1.mp ⟨s, hs⟩).2
      rw [← cos2WalkCycles_cycleListPerm hn (walkCycles_nonempty w).2 hcan huniv] at hgp
      exact ⟨hcan, huniv, (hQ _).mpr ⟨isCoS2CycleList_connected hn _ hcan huniv, hgp⟩⟩
    · have hgp := ((hQ _).mp hq).2
      rw [cos2WalkCycles_cycleListPerm hn (walkCycles_nonempty w).2 hcan huniv] at hgp
      obtain ⟨s₀, hs₀⟩ := (evalStepSeq_cos2Step_spec hn (canonicalPairing n) w).1.mpr
        ⟨walkCycles_head_zero_of_isCoS2 hcan, hcan⟩
      obtain ⟨s, hs⟩ := hev.1.mpr ⟨⟨s₀, hs₀⟩, hgp⟩
      have hs_eq : s = s₀ := Option.some.inj ((hev.2 s hs).symm.trans hs₀)
      have hvis0 := ((evalStepSeq_cos2Step_spec hn (canonicalPairing n) w).2 s₀ hs₀).1
      exact ⟨s, hs,
        hs_eq ▸ hvis0 ▸ Finset.eq_univ_of_forall fun x ↦ List.mem_toFinset.mpr (huniv x)⟩

/-! ### Guarded reachability, complexity bounds, and orbit equivalences -/

/-- Reachability for `guardedCoS2Graph`: `s` is reached from `s₀` in `l < 2 * n` steps. -/
def IsGuardedCoS2Reachable {n : ℕ} (P : Pairing n)
    (guard : Finset (Fin (2 * n)) → Fin (2 * n) → Prop) [∀ V v, Decidable (guard V v)] :
    ℕ → CoS2State n → Prop
  | 0, s => ∃ hn : 0 < n, s = ⟨⟨0, by omega⟩, ⟨0, by omega⟩, {⟨0, by omega⟩}⟩
  | l + 1, s' => l + 1 < 2 * n ∧
      ∃ s, IsGuardedCoS2Reachable P guard l s ∧ ∃ b v, guardedCoS2Step P guard s b v = some s'

theorem isGuardedCoS2Reachable_zero {n : ℕ} (P : Pairing n)
    (guard : Finset (Fin (2 * n)) → Fin (2 * n) → Prop) [∀ V v, Decidable (guard V v)]
    (s : CoS2State n) :
    IsGuardedCoS2Reachable P guard 0 s ↔
      ∃ hn : 0 < n, s = ⟨⟨0, by omega⟩, ⟨0, by omega⟩, {⟨0, by omega⟩}⟩ := by rfl

theorem isGuardedCoS2Reachable_succ {n : ℕ} (P : Pairing n)
    (guard : Finset (Fin (2 * n)) → Fin (2 * n) → Prop) [∀ V v, Decidable (guard V v)]
    (l : ℕ) (s' : CoS2State n) :
    IsGuardedCoS2Reachable P guard (l + 1) s' ↔
      l + 1 < 2 * n ∧
        ∃ s, IsGuardedCoS2Reachable P guard l s ∧
          ∃ b v, guardedCoS2Step P guard s b v = some s' := by rfl

instance instDecidableIsGuardedCoS2Reachable {n : ℕ} (P : Pairing n)
    (guard : Finset (Fin (2 * n)) → Fin (2 * n) → Prop) [∀ V v, Decidable (guard V v)] :
    ∀ (l : ℕ) (s : CoS2State n), Decidable (IsGuardedCoS2Reachable P guard l s)
  | 0, s =>
    if h : 0 < n then
      decidable_of_iff (s = ⟨⟨0, by omega⟩, ⟨0, by omega⟩, {⟨0, by omega⟩}⟩)
        (by dsimp only [IsGuardedCoS2Reachable]; exact ⟨fun hs ↦ ⟨h, hs⟩, fun ⟨_, hs⟩ ↦ hs⟩)
    else isFalse (by dsimp only [IsGuardedCoS2Reachable]; exact fun ⟨hn, _⟩ ↦ h hn)
  | l + 1, s' =>
    have : ∀ s, Decidable (IsGuardedCoS2Reachable P guard l s) :=
      instDecidableIsGuardedCoS2Reachable P guard l
    inferInstanceAs (Decidable (l + 1 < 2 * n ∧
      ∃ s, IsGuardedCoS2Reachable P guard l s ∧ ∃ b v, guardedCoS2Step P guard s b v = some s'))

theorem isGuardedCoS2Reachable_inv {n : ℕ} {P : Pairing n}
    {guard : Finset (Fin (2 * n)) → Fin (2 * n) → Prop} [∀ V v, Decidable (guard V v)] :
    ∀ {l : ℕ} {s : CoS2State n}, IsGuardedCoS2Reachable P guard l s →
      l < 2 * n ∧ s.visited.card = l + 1 ∧ s.head ∈ s.visited ∧ s.curr ∈ s.visited
  | 0, s, ⟨hn, hs⟩ => by subst hs; exact ⟨by omega, by simp, by simp, by simp⟩
  | l + 1, s', ⟨hlt, s, hs, b, v, hstep⟩ => by
    obtain ⟨_, hcard, hhead, _⟩ := isGuardedCoS2Reachable_inv hs
    obtain ⟨_, hcs⟩ := (guardedCoS2Step_eq_some_iff P guard s b v s').mp hstep
    cases b
    · obtain ⟨hv, _, rfl⟩ := (cos2Step_false_eq_some_iff P s v s').mp hcs
      exact ⟨hlt, by rw [Finset.card_insert_of_notMem hv, hcard],
        Finset.mem_insert_of_mem hhead, Finset.mem_insert_self v _⟩
    · obtain ⟨hv, _, rfl⟩ := (cos2Step_true_eq_some_iff P s v s').mp hcs
      exact ⟨hlt, by rw [Finset.card_insert_of_notMem hv, hcard],
        Finset.mem_insert_self v _, Finset.mem_insert_self v _⟩

theorem isGuardedCoS2Reachable_of_nonzero_prefix {n : ℕ} (P : Pairing n)
    (guard : Finset (Fin (2 * n)) → Fin (2 * n) → Prop) [∀ V v, Decidable (guard V v)]
    (N : ℕ) {R : Type*} [CommRing R] (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R)
    (p : Fin (2 * n + 1) → CoS2Node n)
    (hinit : (guardedCoS2Graph n P guard N g).init (p 0) ≠ 0) :
    ∀ (k : ℕ) (hk : k < 2 * n),
      (∀ j : Fin (2 * n), j.val < k →
        (guardedCoS2Graph n P guard N g).weight j (p j.castSucc) (p j.succ) ≠ 0) →
      ∀ s : CoS2State n, p ⟨k, by omega⟩ = some s → IsGuardedCoS2Reachable P guard k s
  | 0, hk, _, s, hp0 => by
    have hn : 0 < n := by omega
    rw [show (⟨0, by omega⟩ : Fin (2 * n + 1)) = 0 from rfl] at hp0
    dsimp only [guardedCoS2Graph] at hinit; simp only [hn, ↓reduceDIte, hp0] at hinit
    split_ifs at hinit with heq
    · exact ⟨hn, Option.some.inj heq⟩
    · exact (hinit rfl).elim
  | k + 1, hk, hstep, s', hpk => by
    let j : Fin (2 * n) := ⟨k, by omega⟩
    have hwt := hstep j (by dsimp [j]; omega); have hj_succ : p j.succ = some s' := hpk
    dsimp only [guardedCoS2Graph] at hwt
    rw [hj_succ, ite_eq_left_iff.mpr (fun h ↦ (h hk).elim)] at hwt
    cases hpj : p j.castSucc with
    | none => rw [hpj] at hwt; exact (hwt rfl).elim
    | some s =>
      rw [hpj] at hwt
      refine ⟨hk, s, isGuardedCoS2Reachable_of_nonzero_prefix P guard N g p hinit k (by omega)
        (fun i hi ↦ hstep i (by omega)) s hpj, ?_⟩
      by_cases hf : guardedCoS2Step P guard s false s'.curr = some s'
      · exact ⟨false, s'.curr, hf⟩
      · by_cases ht : guardedCoS2Step P guard s true s'.curr = some s'
        · exact ⟨true, s'.curr, ht⟩
        · simp [hf, ht] at hwt

theorem guardedCoS2_nodes_le {n : ℕ} (Reach : ℕ → CoS2State n → Prop)
    [∀ l s, Decidable (Reach l s)] (S : Finset (Finset (Fin (2 * n)) × Fin (2 * n)))
    (hinv : ∀ l s, Reach l s → l < 2 * n ∧ s.visited.card = l + 1 ∧ (s.visited, s.head) ∈ S) :
    (Finset.univ.filter (fun p : Fin (2 * n) × CoS2State n ↦ Reach p.1.val p.2)).card ≤
      S.card * (2 * n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (Fin (2 * 0) × CoS2State 0) := ⟨fun p ↦ Fin.elim0 p.1⟩; simp
  · let f : (Finset (Fin (2 * n)) × Fin (2 * n)) × Fin (2 * n) → Fin (2 * n) × CoS2State n :=
      fun p ↦ (⟨min (p.1.1.card - 1) (2 * n - 1), by omega⟩, ⟨p.1.2, p.2, p.1.1⟩)
    have hsub : Finset.univ.filter (fun p : Fin (2 * n) × CoS2State n ↦ Reach p.1.val p.2) ⊆
        (S ×ˢ (Finset.univ : Finset (Fin (2 * n)))).image f := by
      intro ⟨l, s⟩ hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨hlt, hcard, hS⟩ := hinv l.val s hp
      refine Finset.mem_image.mpr ⟨((s.visited, s.head), s.curr), Finset.mem_product.mpr
        ⟨hS, Finset.mem_univ _⟩, ?_⟩
      ext <;> simp [f, hcard, Nat.min_eq_left (by omega : l.val ≤ 2 * n - 1)]
    calc (Finset.univ.filter _).card ≤ ((S ×ˢ Finset.univ).image f).card := Finset.card_le_card hsub
      _ ≤ (S ×ˢ (Finset.univ : Finset (Fin (2 * n)))).card := Finset.card_image_le
      _ = S.card * (2 * n) := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]

theorem guardedCoS2_edges_le {n : ℕ} (P : Pairing n)
    (guard : Finset (Fin (2 * n)) → Fin (2 * n) → Prop) [∀ V v, Decidable (guard V v)]
    (N : ℕ) {R : Type*} [CommRing R] [DecidableEq R] (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R)
    (Reach : ℕ → CoS2State n → Prop) [∀ l s, Decidable (Reach l s)]
    (S : Finset (Finset (Fin (2 * n)) × Fin (2 * n)))
    (hinv : ∀ l s, Reach l s →
      l < 2 * n ∧ s.visited.card = l + 1 ∧ s.head ∈ s.visited ∧ (s.visited, s.head) ∈ S) :
    (Finset.univ.filter (fun e : Fin (2 * n) × CoS2Node n × CoS2Node n ↦
      (∃ s, e.2.1 = some s ∧ Reach e.1.val s) ∧
        (guardedCoS2Graph n P guard N g).weight e.1 e.2.1 e.2.2 ≠ 0)).card ≤
      S.card * (2 * n) * (2 * n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (Fin (2 * 0) × CoS2Node 0 × CoS2Node 0) := ⟨fun e ↦ Fin.elim0 e.1⟩; simp
  · let f : (Finset (Fin (2 * n)) × Fin (2 * n)) × (Fin (2 * n) × Fin (2 * n)) →
        Fin (2 * n) × CoS2Node n × CoS2Node n := fun p ↦
      let l : Fin (2 * n) := ⟨min (p.1.1.card - 1) (2 * n - 1), by omega⟩
      (l, some ⟨p.1.2, p.2.1, p.1.1⟩,
        if p.2.2 ∉ p.1.1 then some ⟨p.1.2, p.2.2, insert p.2.2 p.1.1⟩
        else if l.val + 1 < 2 * n then
          (cos2NextHead? P p.1.1).map fun nh ↦ ⟨nh, nh, insert nh p.1.1⟩
        else none)
    have hsub : Finset.univ.filter (fun e : Fin (2 * n) × CoS2Node n × CoS2Node n ↦
        (∃ s, e.2.1 = some s ∧ Reach e.1.val s) ∧
          (guardedCoS2Graph n P guard N g).weight e.1 e.2.1 e.2.2 ≠ 0) ⊆
        (S ×ˢ (Finset.univ : Finset (Fin (2 * n) × Fin (2 * n)))).image f := by
      intro ⟨l, a, b⟩ he; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      obtain ⟨⟨s, rfl, hreach⟩, hwt⟩ := he; obtain ⟨hlt, hcard, hhead, hS⟩ := hinv l.val s hreach
      have hmin : min (s.visited.card - 1) (2 * n - 1) = l.val := by
        rw [hcard]; exact Nat.min_eq_left (by omega)
      have hl_eq : (⟨min (s.visited.card - 1) (2 * n - 1), by omega⟩ : Fin (2 * n)) = l :=
        Fin.ext hmin
      dsimp only [guardedCoS2Graph] at hwt; split_ifs at hwt with hlt2
      · cases b with
        | none => exact (hwt rfl).elim
        | some s' =>
          by_cases hf : guardedCoS2Step P guard s false s'.curr = some s'
          · dsimp only [guardedCoS2Step] at hf; split_ifs at hf
            obtain ⟨hv, _, hs'⟩ := (cos2Step_false_eq_some_iff P s s'.curr s').mp hf
            refine Finset.mem_image.mpr ⟨((s.visited, s.head), (s.curr, s'.curr)),
              Finset.mem_product.mpr ⟨hS, Finset.mem_univ _⟩,
              Prod.ext hl_eq (Prod.ext rfl (by dsimp only [f]; simp [hv, ← hs']))⟩
          · by_cases ht : guardedCoS2Step P guard s true s'.curr = some s'
            · dsimp only [guardedCoS2Step] at ht; split_ifs at ht
              obtain ⟨_, hnext, hs'⟩ := (cos2Step_true_eq_some_iff P s s'.curr s').mp ht
              refine Finset.mem_image.mpr ⟨((s.visited, s.head), (s.curr, s.head)),
                Finset.mem_product.mpr ⟨hS, Finset.mem_univ _⟩,
                Prod.ext hl_eq (Prod.ext rfl (by
                  dsimp only [f]; simp [hhead, hmin, hlt2, hnext, ← hs']))⟩
            · simp [hf, ht] at hwt
      · cases b with
        | some _ => exact (hwt rfl).elim
        | none =>
          refine Finset.mem_image.mpr ⟨((s.visited, s.head), (s.curr, s.head)),
            Finset.mem_product.mpr ⟨hS, Finset.mem_univ _⟩,
            Prod.ext hl_eq (Prod.ext rfl (by dsimp only [f]; simp [hhead, hmin, hlt2]))⟩
    calc (Finset.univ.filter _).card ≤ ((S ×ˢ Finset.univ).image f).card := Finset.card_le_card hsub
      _ ≤ (S ×ˢ (Finset.univ : Finset (Fin (2 * n) × Fin (2 * n)))).card := Finset.card_image_le
      _ = S.card * (2 * n) * (2 * n) := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring

/-- Orbit equivalence relation on connected permutations under `hom : G →* Hyperoctahedral n`. -/
def connectedOrbitSetoid (n : ℕ) {G : Type*} [Group G] (hom : G →* Hyperoctahedral n) :
    Setoid {σ : Equiv.Perm (Fin (2 * n)) // IsConnectedPerm (canonicalPairing n) σ} where
  r σ₁ σ₂ := ∃ g : G, hyperoctahedralConj (hom g) σ₁.1 = σ₂.1
  iseqv :=
    ⟨fun _ ↦ ⟨1, by simp⟩,
     fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by
       rw [← hg, ← hyperoctahedralConj_mul, ← map_mul, inv_mul_cancel, map_one,
         hyperoctahedralConj_one]⟩,
     fun ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ ↦ ⟨g₂ * g₁, by rw [map_mul, hyperoctahedralConj_mul, h₁, h₂]⟩⟩

/-- Orbit quotient equivalence from existence and uniqueness of `Rep` representatives. -/
noncomputable def orbit_equiv_of_free_unique (n : ℕ) {G : Type*} [Group G]
    (hom : G →* Hyperoctahedral n) (Rep : Equiv.Perm (Fin (2 * n)) → Prop)
    (hexists : ∀ σ, IsConnectedPerm (canonicalPairing n) σ →
      ∃ g : G, Rep (hyperoctahedralConj (hom g) σ))
    (hunique : ∀ (g : G) σ, IsConnectedPerm (canonicalPairing n) σ → Rep σ →
      Rep (hyperoctahedralConj (hom g) σ) → g = 1) :
    Quotient (connectedOrbitSetoid n hom) ≃
      {σ : Equiv.Perm (Fin (2 * n)) // IsConnectedPerm (canonicalPairing n) σ ∧ Rep σ} where
  toFun := Quotient.lift
    (fun s ↦
      let g := Classical.choose (hexists s.1 s.2)
      ⟨hyperoctahedralConj (hom g) s.1, (isConnectedPerm_hyperoctahedralConj _ _).mpr s.2,
        Classical.choose_spec (hexists s.1 s.2)⟩)
    fun s₁ s₂ ⟨k, hk⟩ ↦ by
      classical
      let g₁ := Classical.choose (hexists s₁.1 s₁.2)
      let g₂ := Classical.choose (hexists s₂.1 s₂.2)
      have h1 := Classical.choose_spec (hexists s₁.1 s₁.2)
      have h2 := Classical.choose_spec (hexists s₂.1 s₂.2)
      have hrel : hyperoctahedralConj (hom (g₂ * k * g₁⁻¹)) (hyperoctahedralConj (hom g₁) s₁.1) =
          hyperoctahedralConj (hom g₂) s₂.1 := by
        rw [map_mul, map_mul, map_inv, hyperoctahedralConj_mul, hyperoctahedralConj_mul,
          ← hyperoctahedralConj_mul (hom g₁)⁻¹ (hom g₁), inv_mul_cancel,
          hyperoctahedralConj_one, hk]
      have hid := hunique (g₂ * k * g₁⁻¹) _ ((isConnectedPerm_hyperoctahedralConj _ _).mpr s₁.2) h1
        (hrel ▸ h2)
      ext1; exact (hrel.symm.trans (by rw [hid, map_one, hyperoctahedralConj_one])).symm
  invFun r := Quotient.mk _ ⟨r.1, r.2.1⟩
  left_inv q := Quotient.inductionOn q fun s ↦ Quotient.sound
    ⟨(Classical.choose (hexists s.1 s.2))⁻¹, by
      change hyperoctahedralConj (hom (Classical.choose (hexists s.1 s.2))⁻¹)
        (hyperoctahedralConj (hom (Classical.choose (hexists s.1 s.2))) s.1) = s.1
      rw [map_inv, ← hyperoctahedralConj_mul, inv_mul_cancel, hyperoctahedralConj_one]⟩
  right_inv r := by
    classical
    have hg := hunique (Classical.choose (hexists r.1 r.2.1)) r.1 r.2.1 r.2.2
      (Classical.choose_spec (hexists r.1 r.2.1))
    ext1; change hyperoctahedralConj (hom (Classical.choose (hexists r.1 r.2.1))) r.1 = r.1
    rw [hg, map_one, hyperoctahedralConj_one]

theorem connectedPerms_card_and_sum_of_free_unique (n : ℕ) {G : Type*} [Group G] [Fintype G]
    (hom : G →* Hyperoctahedral n) (Rep : Equiv.Perm (Fin (2 * n)) → Prop)
    [DecidablePred (IsConnectedPerm (canonicalPairing n))] [DecidablePred Rep]
    (hexists : ∀ σ, IsConnectedPerm (canonicalPairing n) σ →
      ∃ g : G, Rep (hyperoctahedralConj (hom g) σ))
    (hunique : ∀ (g : G) σ, IsConnectedPerm (canonicalPairing n) σ → Rep σ →
      Rep (hyperoctahedralConj (hom g) σ) → g = 1) :
    (Finset.univ.filter (IsConnectedPerm (canonicalPairing n))).card =
      Fintype.card G *
        (Finset.univ.filter (fun σ ↦ IsConnectedPerm (canonicalPairing n) σ ∧ Rep σ)).card ∧
    (∀ (N : ℕ) {R : Type*} [CommRing R] (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R),
      (∀ (k : G) x y, g (hyperoctahedralVertAction n (hom k) x)
        (hyperoctahedralVertAction n (hom k) y) = g x y) →
      (∑ σ ∈ Finset.univ.filter (IsConnectedPerm (canonicalPairing n)),
        (Equiv.Perm.sign σ : R) * (N : R) ^ permNumCycles σ * permWeight g σ) =
      (Fintype.card G : R) * ∑ σ ∈ Finset.univ.filter
        (fun σ ↦ IsConnectedPerm (canonicalPairing n) σ ∧ Rep σ),
        (Equiv.Perm.sign σ : R) * (N : R) ^ permNumCycles σ * permWeight g σ) := by
  classical
  let e : (G × {σ : Equiv.Perm (Fin (2 * n)) // IsConnectedPerm (canonicalPairing n) σ ∧ Rep σ}) ≃
      {σ : Equiv.Perm (Fin (2 * n)) // IsConnectedPerm (canonicalPairing n) σ} :=
    Equiv.ofBijective
      (fun p ↦ ⟨hyperoctahedralConj (hom p.1) p.2.1,
        (isConnectedPerm_hyperoctahedralConj _ _).mpr p.2.2.1⟩)
      ⟨fun ⟨g₁, σ₁, h1, hr1⟩ ⟨g₂, σ₂, h2, hr2⟩ heq ↦ by
        have hperm : hyperoctahedralConj (hom (g₂⁻¹ * g₁)) σ₁ = σ₂ := by
          have := congrArg Subtype.val heq; dsimp only at this
          rw [map_mul, map_inv, hyperoctahedralConj_mul, this, ← hyperoctahedralConj_mul,
            inv_mul_cancel, hyperoctahedralConj_one]
        have hg : g₂⁻¹ * g₁ = 1 := hunique (g₂⁻¹ * g₁) σ₁ h1 hr1 (hperm ▸ hr2)
        have hg' : g₂ = g₁ := eq_of_inv_mul_eq_one hg
        subst hg'; have hσ : σ₁ = σ₂ := by simpa [hg] using hperm
        subst hσ; rfl,
       fun ⟨σ, hconn⟩ ↦ by
        obtain ⟨g, hg⟩ := hexists σ hconn
        refine ⟨(g⁻¹, ⟨hyperoctahedralConj (hom g) σ,
          (isConnectedPerm_hyperoctahedralConj _ _).mpr hconn, hg⟩), Subtype.ext ?_⟩
        dsimp only
        rw [map_inv, ← hyperoctahedralConj_mul, inv_mul_cancel, hyperoctahedralConj_one]⟩
  refine ⟨by simpa [Fintype.card_subtype] using (Fintype.card_congr e).symm,
    fun N R _ gmat hg_inv ↦ ?_⟩
  have hsum_sub : ∀ (P : Equiv.Perm (Fin (2 * n)) → Prop) [DecidablePred P]
      (f : Equiv.Perm (Fin (2 * n)) → R),
      (∑ σ ∈ Finset.univ.filter P, f σ) = ∑ x : {σ // P σ}, f x.1 := fun P _ f ↦ by
    rw [← Finset.sum_subtype (Finset.univ.filter P) (by simp)]
  rw [hsum_sub, hsum_sub, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hconst : ∀ (k : G) (r : {σ // IsConnectedPerm (canonicalPairing n) σ ∧ Rep σ}),
      (Equiv.Perm.sign (e (k, r)).1 : R) * (N : R) ^ permNumCycles (e (k, r)).1 *
        permWeight gmat (e (k, r)).1 =
      (Equiv.Perm.sign r.1 : R) * (N : R) ^ permNumCycles r.1 * permWeight gmat r.1 := by
    intro k r
    change (Equiv.Perm.sign (hyperoctahedralConj (hom k) r.1) : R) *
        (N : R) ^ permNumCycles (hyperoctahedralConj (hom k) r.1) *
        permWeight gmat (hyperoctahedralConj (hom k) r.1) = _
    rw [sign_hyperoctahedralConj, permNumCycles_hyperoctahedralConj,
      permWeight_hyperoctahedralConj gmat _ r.1 (hg_inv k)]
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end

end Papers.arxiv_2309_13774
