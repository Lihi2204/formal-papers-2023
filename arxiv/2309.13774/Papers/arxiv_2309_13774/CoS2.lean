module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Kozik, "Combinatorial summation of
   Feynman diagrams: Equation of state of the 2D SU(N) Hubbard model", arXiv:2309.13774 (v1),
   https://arxiv.org/abs/2309.13774, DOI: https://doi.org/10.1038/s41467-024-52000-6. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13774.WalkDAG
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
# Approach 2: Connected-by-Construction (CoS-2) Layered DAG

Formalizes the `CoS-2` connected-by-construction layered DAG with
spin-symmetric loop factor `N`, exact bijection with connected permutations
(`cos2Graph_eval_eq_connected_sum`), and `O(n^2 4^n)` node and `O(n^3 4^n)` edge complexity
bounds (`cos2Graph_reachable_nodes_le`, `cos2Graph_reachable_edges_le`).

## Main declarations

- `Papers.arxiv_2309_13774.CoS2State`, `cos2NextHead?`, `cos2Step`, `cos2Graph`:
  CoS-2 state `[h, e] ⊗ V`, minimum-partner next-head selector, transition step, and layered DAG.
- `Papers.arxiv_2309_13774.cos2PermCycles`, `IsCoS2CycleList`,
  `cos2Graph_eval_eq_connected_sum`: Canonical CoS-2 cycle decomposition and exact evaluation over
  connected permutations.
- `Papers.arxiv_2309_13774.IsCoS2Reachable`, `cos2Graph_reachable_nodes_le`,
  `cos2Graph_reachable_edges_le`, `cos2Graph_visited_minimal`, `cos2Graph_unprunable`:
  Reachability invariant, `O(n^2 4^n)` node / `O(n^3 4^n)` edge bounds, and unprunability of
  `cos2Graph` (`main.tex:99`).

## Source correspondence

- `main.tex`

## Formalization Notes

None.
-/

namespace Papers.arxiv_2309_13774

public section

/-! ### CoS-2 state, next-head selector, and layered DAG (`subsec:approach2`) -/

/-- State `[h, e] ⊗ V` of CoS-2 tracking cycle head `head`, current vertex `curr`, and visited
vertex set `visited`. -/
@[ext]
structure CoS2State (n : ℕ) where
  /-- First vertex (head) of the current cycle (not required to be the cycle minimum). -/
  head : Fin (2 * n)
  /-- Current vertex within the current cycle. -/
  curr : Fin (2 * n)
  /-- Set of vertices visited up to the current step. -/
  visited : Finset (Fin (2 * n))
deriving DecidableEq

instance instFintypeCoS2State (n : ℕ) : Fintype (CoS2State n) :=
  Fintype.ofEquiv (Fin (2 * n) × Fin (2 * n) × Finset (Fin (2 * n)))
    { toFun := fun ⟨h, c, v⟩ ↦ ⟨h, c, v⟩, invFun := fun s ↦ ⟨s.head, s.curr, s.visited⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Node type of the CoS-2 layered DAG (`none` denotes the terminal `result` node). -/
abbrev CoS2Node (n : ℕ) := Option (CoS2State n)

/-- Selects `P.bar u` for the smallest `u ∈ V` with `P.bar u ∉ V`, else `none`. -/
def cos2NextHead? {n : ℕ} (P : Pairing n) (V : Finset (Fin (2 * n))) : Option (Fin (2 * n)) :=
  let avail := V.filter (fun u ↦ P.bar u ∉ V)
  if h : avail.Nonempty then some (P.bar (avail.min' h)) else none

theorem cos2NextHead?_eq_none_iff {n : ℕ} (P : Pairing n) (V : Finset (Fin (2 * n))) :
    cos2NextHead? P V = none ↔ ∀ u ∈ V, P.bar u ∈ V := by
  dsimp only [cos2NextHead?]; split_ifs with h
  · obtain ⟨u, hu⟩ := h; rw [Finset.mem_filter] at hu
    simp only [false_iff, not_forall]; exact ⟨u, hu.1, hu.2⟩
  · simp only [true_iff]; intro u hu; by_contra hn; exact h ⟨u, Finset.mem_filter.mpr ⟨hu, hn⟩⟩

theorem cos2NextHead?_eq_some_iff {n : ℕ} (P : Pairing n) (V : Finset (Fin (2 * n)))
    (v : Fin (2 * n)) :
    cos2NextHead? P V = some v ↔
      v ∉ V ∧ P.bar v ∈ V ∧ ∀ w ∈ V, P.bar w ∉ V → P.bar v ≤ w := by
  dsimp only [cos2NextHead?]; split_ifs with h
  · simp only [Option.some.injEq]
    have hm := Finset.mem_filter.mp (Finset.min'_mem _ h)
    refine ⟨fun h' ↦ ?_, fun ⟨hv, hbv, hmin⟩ ↦ ?_⟩
    · subst h'; exact ⟨by simpa using hm.2, by simpa using hm.1, fun w hw hnw ↦ by
        simpa using Finset.min'_le _ w (Finset.mem_filter.mpr ⟨hw, hnw⟩)⟩
    · have heq := le_antisymm (Finset.min'_le _ (P.bar v)
        (Finset.mem_filter.mpr ⟨hbv, by simpa using hv⟩)) (hmin _ hm.1 hm.2)
      rw [heq, P.bar_bar]
  · simp only [false_iff, not_and]
    exact fun hv hbv _ ↦ h ⟨P.bar v, Finset.mem_filter.mpr ⟨hbv, by simpa using hv⟩⟩

theorem cos2NextHead?_not_mem {n : ℕ} {P : Pairing n} {V : Finset (Fin (2 * n))}
    {v : Fin (2 * n)} (h : cos2NextHead? P V = some v) : v ∉ V :=
  ((cos2NextHead?_eq_some_iff P V v).mp h).1

theorem cos2NextHead?_bar_mem {n : ℕ} {P : Pairing n} {V : Finset (Fin (2 * n))}
    {v : Fin (2 * n)} (h : cos2NextHead? P V = some v) : P.bar v ∈ V :=
  ((cos2NextHead?_eq_some_iff P V v).mp h).2.1

private theorem cos2NextHead?_isSome_of_connected {n : ℕ} (P : Pairing n)
    {σ : Equiv.Perm (Fin (2 * n))} (hconn : IsConnectedPerm P σ) {V : Finset (Fin (2 * n))}
    (hne : V.Nonempty) (huniv : V ≠ Finset.univ) (hclosed : ∀ x, x ∈ V ↔ σ x ∈ V) :
    ∃ v, cos2NextHead? P V = some v := by
  cases hres : cos2NextHead? P V with
  | some v => exact ⟨v, rfl⟩
  | none =>
    exfalso; have hbar := (cos2NextHead?_eq_none_iff P V).mp hres; obtain ⟨x₀, hx₀⟩ := hne
    have ⟨y₀, hy₀⟩ : ∃ y₀ : Fin (2 * n), y₀ ∉ V := by
      by_contra hall; push Not at hall; exact huniv (Finset.eq_univ_of_forall hall)
    rw [isConnectedPerm_def, permPairRel_def] at hconn
    have hpres : ∀ x y, Relation.EqvGen (fun a b ↦ b = σ a ∨ b = P.bar a) x y →
        (x ∈ V ↔ y ∈ V) := fun x y hxy ↦ by
      induction hxy with
      | rel u _ huw =>
        rcases huw with rfl | rfl
        · exact hclosed u
        · exact ⟨hbar u, fun h ↦ by simpa using hbar _ h⟩
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
    exact hy₀ ((hpres x₀ y₀ (hconn x₀ y₀)).mp hx₀)

/-- Single transition step of CoS-2: requires `v ∉ s.visited`; when `isClose = false`, continues
current cycle to `v ≠ s.head`, and when `isClose = true`, opens a new cycle at
`cos2NextHead? P s.visited`. -/
def cos2Step {n : ℕ} (P : Pairing n) (s : CoS2State n) (isClose : Bool) (v : Fin (2 * n)) :
    Option (CoS2State n) :=
  if v ∉ s.visited then
    if isClose then
      if cos2NextHead? P s.visited = some v then some ⟨v, v, insert v s.visited⟩ else none
    else if v ≠ s.head then some ⟨s.head, v, insert v s.visited⟩ else none
  else none

theorem cos2Step_false_eq_some_iff {n : ℕ} (P : Pairing n) (s : CoS2State n) (v : Fin (2 * n))
    (s' : CoS2State n) :
    cos2Step P s false v = some s' ↔
      v ∉ s.visited ∧ v ≠ s.head ∧ s' = ⟨s.head, v, insert v s.visited⟩ := by
  dsimp only [cos2Step]
  by_cases hv : v ∉ s.visited <;> by_cases hne : v ≠ s.head <;> simp [hv, hne, eq_comm]

theorem cos2Step_true_eq_some_iff {n : ℕ} (P : Pairing n) (s : CoS2State n) (v : Fin (2 * n))
    (s' : CoS2State n) :
    cos2Step P s true v = some s' ↔
      v ∉ s.visited ∧ cos2NextHead? P s.visited = some v ∧ s' = ⟨v, v, insert v s.visited⟩ := by
  dsimp only [cos2Step]
  by_cases hv : v ∉ s.visited <;> by_cases hn : cos2NextHead? P s.visited = some v <;>
    simp [hv, hn, eq_comm]

/-- Any valid `cos2Step` transition updates `curr` to the target vertex `v`. -/
theorem cos2Step_curr {n : ℕ} (P : Pairing n) (s : CoS2State n) (b : Bool)
    (v : Fin (2 * n)) (s' : CoS2State n) (h : cos2Step P s b v = some s') : s'.curr = v := by
  cases b
  · rw [(cos2Step_false_eq_some_iff P s v s').mp h |>.2.2]
  · rw [(cos2Step_true_eq_some_iff P s v s').mp h |>.2.2]

/-- Any valid `cos2Step` transition sets `head` to `v` when opening a new cycle (`b = true`)
and preserves `s.head` otherwise. -/
theorem cos2Step_head {n : ℕ} (P : Pairing n) (s : CoS2State n) (b : Bool)
    (v : Fin (2 * n)) (s' : CoS2State n) (h : cos2Step P s b v = some s') :
    s'.head = if b then v else s.head := by
  cases b
  · rw [(cos2Step_false_eq_some_iff P s v s').mp h |>.2.2]; rfl
  · rw [(cos2Step_true_eq_some_iff P s v s').mp h |>.2.2]; rfl

/-- Closing (`b = false`) and opening (`b = true`) `cos2Step` transitions cannot both reach the
same target state `s'` at vertex `v`. -/
theorem cos2Step_disj {n : ℕ} (P : Pairing n) (s : CoS2State n) (v : Fin (2 * n))
    (s' : CoS2State n) : ¬ (cos2Step P s false v = some s' ∧ cos2Step P s true v = some s') := by
  rintro ⟨hf, ht⟩
  exact ((cos2Step_false_eq_some_iff P s v s').mp hf).2.1
    (congrArg CoS2State.head (((cos2Step_false_eq_some_iff P s v s').mp hf).2.2.symm.trans
      ((cos2Step_true_eq_some_iff P s v s').mp ht).2.2)).symm

/-- Connected-by-construction CoS-2 layered DAG with spin-symmetric loop factor `N`. -/
def cos2Graph (n : ℕ) (P : Pairing n) (N : ℕ) {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) : LayeredDAG (2 * n) (CoS2Node n) R where
  init x :=
    if hn : 0 < n then
      let v₀ : Fin (2 * n) := ⟨0, by omega⟩; if x = some ⟨v₀, v₀, {v₀}⟩ then 1 else 0
    else if x = none then 1 else 0
  weight l a b :=
    if l.val + 1 < 2 * n then match a, b with
      | some s, some s' =>
        (if cos2Step P s false s'.curr = some s' then g s.curr s'.curr else 0) +
          (if cos2Step P s true s'.curr = some s' then -(N : R) * g s.curr s.head else 0)
      | _, _ => 0
    else match a, b with
      | some s, none => if s.visited = Finset.univ then -(N : R) * g s.curr s.head else 0
      | _, _ => 0

/-! ### Canonical CoS-2 cycle decomposition and connected evaluation -/

/-- A permutation step `σ x = y` relates `x` and `y` in `permPairRel P σ`. -/
theorem permPairRel_step {n : ℕ} {P : Pairing n} {σ : Equiv.Perm (Fin (2 * n))}
    {x y : Fin (2 * n)} (h : σ x = y) : permPairRel P σ x y := by
  rw [permPairRel_def]; exact Relation.EqvGen.rel _ _ (Or.inl h.symm)

/-- An interaction line relates `x` and `P.bar x` in `permPairRel P σ`. -/
theorem permPairRel_bar {n : ℕ} {P : Pairing n} {σ : Equiv.Perm (Fin (2 * n))}
    (x : Fin (2 * n)) : permPairRel P σ x (P.bar x) := by
  rw [permPairRel_def]; exact Relation.EqvGen.rel _ _ (Or.inr rfl)

/-- Symmetry of `permPairRel P σ`. -/
theorem permPairRel_symm {n : ℕ} {P : Pairing n} {σ : Equiv.Perm (Fin (2 * n))}
    {x y : Fin (2 * n)} (h : permPairRel P σ x y) : permPairRel P σ y x := by
  rw [permPairRel_def] at *; exact Relation.EqvGen.symm _ _ h

/-- Transitivity of `permPairRel P σ`. -/
theorem permPairRel_trans {n : ℕ} {P : Pairing n} {σ : Equiv.Perm (Fin (2 * n))}
    {x y z : Fin (2 * n)} (h1 : permPairRel P σ x y) (h2 : permPairRel P σ y z) :
    permPairRel P σ x z := by
  rw [permPairRel_def] at *; exact Relation.EqvGen.trans _ _ _ h1 h2

/-- Iterating `cycleListPerm cs` `k` times shifts an index `i` in `cyc ∈ cs` modulo
`cyc.length`. -/
theorem cycleListPerm_pow_cycle {n : ℕ} {cs : List (List (Fin (2 * n)))}
    (hnd : cs.flatten.Nodup) {cyc : List (Fin (2 * n))} (hc : cyc ∈ cs)
    {i : ℕ} (hi : i < cyc.length) :
    ∀ k : ℕ, ((cycleListPerm cs) ^ k) (GetElem.getElem cyc i hi) =
      GetElem.getElem cyc ((i + k) % cyc.length) (Nat.mod_lt _ (by omega))
  | 0 => by simp only [pow_zero, Equiv.Perm.coe_one, id_eq, add_zero, Nat.mod_eq_of_lt hi]
  | k + 1 => by
    rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, cycleListPerm_pow_cycle hnd hc hi k,
      cycleListPerm_next cs hnd hc]
    simp only [Nat.mod_add_mod, add_assoc]

/-- The `i`-th entry of `permOrbitCycle σ a` equals `(σ ^ i) a`. -/
theorem permOrbitCycle_getElem_eq_pow {n : ℕ} (σ : Equiv.Perm (Fin (2 * n)))
    (a : Fin (2 * n)) (i : ℕ) (hi : i < (permOrbitCycle σ a).length) :
    GetElem.getElem (permOrbitCycle σ a) i hi = (σ ^ i) a := by
  induction i with
  | zero =>
    rw [pow_zero, Equiv.Perm.coe_one, id_eq, ← List.head_eq_getElem (permOrbitCycle_ne_nil σ a)]
    exact permOrbitCycle_head σ a
  | succ i ih =>
    have hp : i < (permOrbitCycle σ a).length := by omega
    have hn := cycleListPerm_next [permOrbitCycle σ a] (by simpa using permOrbitCycle_nodup σ a)
      (List.mem_singleton.mpr rfl) i hp
    have ha := permOrbitCycle_singleCyclePerm σ a (GetElem.getElem (permOrbitCycle σ a) i hp)
    rw [ite_eq_left_iff.mpr fun h ↦ (h (List.getElem_mem hp)).elim] at ha
    simp only [cycleListPerm_cons, cycleListPerm_nil, mul_one, Nat.mod_eq_of_lt hi] at hn
    rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, ← ih hp, ← ha, hn]

/-- If `V` is `σ`-invariant and `h ∉ V`, then the entire `σ`-orbit cycle of `h` is disjoint from
`V`. -/
theorem permOrbitCycle_disjoint_of_closed {n : ℕ} {σ : Equiv.Perm (Fin (2 * n))}
    {V : Finset (Fin (2 * n))} (hclosed : ∀ x, x ∈ V ↔ σ x ∈ V) {h : Fin (2 * n)}
    (hh : h ∉ V) : ∀ x ∈ permOrbitCycle σ h, x ∉ V := by
  intro x hx hxV; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [permOrbitCycle_getElem_eq_pow σ h i hi] at hxV
  have hb : ∀ k : ℕ, (σ ^ k) h ∈ V → h ∈ V := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk; rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply] at hk
      exact ih ((hclosed _).mpr hk)
  exact hh (hb i hxV)

private def buildCos2Cycles {n : ℕ} (P : Pairing n) (σ : Equiv.Perm (Fin (2 * n)))
    (V : Finset (Fin (2 * n))) : List (List (Fin (2 * n))) :=
  if h : (cos2NextHead? P V).isSome then
    let c := permOrbitCycle σ ((cos2NextHead? P V).get h)
    c :: buildCos2Cycles P σ (V ∪ c.toFinset)
  else []
termination_by 2 * n - V.card
decreasing_by
  have hnot := cos2NextHead?_not_mem (Option.some_get h).symm
  have hin : (cos2NextHead? P V).get h ∈
      V ∪ (permOrbitCycle σ ((cos2NextHead? P V).get h)).toFinset :=
    Finset.mem_union_right V (List.mem_toFinset.mpr (permOrbitCycle_mem_self σ _))
  have hne : V ≠ V ∪ (permOrbitCycle σ ((cos2NextHead? P V).get h)).toFinset :=
    fun heq ↦ hnot ((Finset.ext_iff.mp heq _).mpr hin)
  have hlt :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, hne⟩)
  have hle : (V ∪ (permOrbitCycle σ ((cos2NextHead? P V).get h)).toFinset).card ≤ 2 * n :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin (2 * n))
  omega

private theorem buildCos2Cycles_none {n : ℕ} (P : Pairing n) (σ : Equiv.Perm (Fin (2 * n)))
    {V : Finset (Fin (2 * n))} (h : cos2NextHead? P V = none) :
    buildCos2Cycles P σ V = [] := by rw [buildCos2Cycles]; simp [h]

private theorem buildCos2Cycles_some {n : ℕ} (P : Pairing n) (σ : Equiv.Perm (Fin (2 * n)))
    {V : Finset (Fin (2 * n))} {a : Fin (2 * n)} (h : cos2NextHead? P V = some a) :
    buildCos2Cycles P σ V =
      permOrbitCycle σ a :: buildCos2Cycles P σ (V ∪ (permOrbitCycle σ a).toFinset) := by
  rw [buildCos2Cycles]; simp [h]

/-- Canonical CoS-2 cycle decomposition of `σ` under `P`: cycle 1 starts at `0`, and each
subsequent cycle starts at `cos2NextHead? P V`. -/
def cos2PermCycles {n : ℕ} (P : Pairing n) (σ : Equiv.Perm (Fin (2 * n))) :
    List (List (Fin (2 * n))) :=
  if hn : 0 < n then
    let c₀ := permOrbitCycle σ ⟨0, by omega⟩; c₀ :: buildCos2Cycles P σ c₀.toFinset
  else []

private def IsCoS2Tail {n : ℕ} (P : Pairing n) :
    Finset (Fin (2 * n)) → List (List (Fin (2 * n))) → Prop
  | _, [] => True
  | V, c :: cs =>
    ∃ hc : c ≠ [], cos2NextHead? P V = some (c.head hc) ∧ IsCoS2Tail P (V ∪ c.toFinset) cs

/-- Predicate characterizing cycle lists produced by valid CoS-2 walks. -/
def IsCoS2CycleList {n : ℕ} (hn : 0 < n) (P : Pairing n)
    (cs : List (List (Fin (2 * n)))) : Prop :=
  (∀ c ∈ cs, c ≠ []) ∧ cs.flatten.Nodup ∧ match cs with
    | [] => False
    | c₀ :: rest => (∃ hc₀ : c₀ ≠ [], c₀.head hc₀ = ⟨0, by omega⟩) ∧ IsCoS2Tail P c₀.toFinset rest

/-- Every valid CoS-2 cycle list has duplicate-free flattened vertices. -/
theorem IsCoS2CycleList.nodup_flatten {n : ℕ} {hn : 0 < n} {P : Pairing n}
    {cs : List (List (Fin (2 * n)))} (h : IsCoS2CycleList hn P cs) : cs.flatten.Nodup :=
  h.2.1

/-- Any walk-step sequence tracing a valid CoS-2 cycle list starts at vertex `0`. -/
theorem walkCycles_head_zero_of_isCoS2 {n k : ℕ} {hn : 0 < n} {P : Pairing n}
    {w : WalkStepSeq n k} (hcan : IsCoS2CycleList hn P (walkCycles w)) :
    w.1 = ⟨0, by omega⟩ := by
  obtain ⟨_, _, hhd⟩ := walkCycles_head_eq w; rw [hhd] at hcan; exact hcan.2.2.1.2

private theorem isCoS2Tail_appendToLastCycle {n : ℕ} (P : Pairing n) :
    ∀ (cs : List (List (Fin (2 * n)))) (V : Finset (Fin (2 * n))) (v' : Fin (2 * n)),
      cs ≠ [] → (∀ c ∈ cs, c ≠ []) →
      (IsCoS2Tail P V (appendToLastCycle cs v') ↔ IsCoS2Tail P V cs)
  | [], _, _, hcs, _ => (hcs rfl).elim
  | [c], V, v', _, hne => by
    obtain ⟨_, _, rfl⟩ := List.exists_cons_of_ne_nil (hne c (List.mem_cons_self ..))
    rw [appendToLastCycle_singleton]; simp [IsCoS2Tail]
  | c :: d :: ds, V, v', _, hne => by
    rw [appendToLastCycle_cons_cons, IsCoS2Tail, IsCoS2Tail,
      isCoS2Tail_appendToLastCycle P (d :: ds) (V ∪ c.toFinset) v' (by simp)
        (fun e he ↦ hne e (List.mem_cons_of_mem c he))]

private theorem isCoS2Tail_append_singleton {n : ℕ} (P : Pairing n) :
    ∀ (cs : List (List (Fin (2 * n)))) (V : Finset (Fin (2 * n))) (v' : Fin (2 * n)),
      IsCoS2Tail P V (cs ++ [[v']]) ↔
        IsCoS2Tail P V cs ∧ cos2NextHead? P (V ∪ cs.flatten.toFinset) = some v'
  | [], V, v' => by simp [IsCoS2Tail]
  | c :: cs, V, v' => by
    rw [List.cons_append, IsCoS2Tail, IsCoS2Tail,
      isCoS2Tail_append_singleton P cs (V ∪ c.toFinset) v']
    simp only [List.flatten_cons, List.toFinset_append, Finset.union_assoc]; tauto

private theorem isCoS2CycleList_step_iff {n : ℕ} (hn : 0 < n) (P : Pairing n) (b : Bool)
    (cs : List (List (Fin (2 * n)))) (hcs : cs ≠ []) (hne : ∀ c ∈ cs, c ≠ []) (v' : Fin (2 * n)) :
    IsCoS2CycleList hn P (if b then cs ++ [[v']] else appendToLastCycle cs v') ↔
      IsCoS2CycleList hn P cs ∧ v' ∉ cs.flatten ∧
        (b = true → cos2NextHead? P cs.flatten.toFinset = some v') := by
  obtain ⟨c₀, rest, rfl⟩ := List.exists_cons_of_ne_nil hcs
  have hc₀_ne : c₀ ≠ [] := hne c₀ (List.mem_cons_self ..)
  have hnd_snoc : ∀ l : List (Fin (2 * n)), (l ++ [v']).Nodup ↔ l.Nodup ∧ v' ∉ l := fun l ↦ by
    rw [List.nodup_append]
    simp only [List.nodup_singleton, List.mem_singleton, forall_eq, true_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun hv ↦ h2 v' hv rfl⟩,
      fun ⟨h1, hv⟩ ↦ ⟨h1, fun _ ha he ↦ hv (he ▸ ha)⟩⟩
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, IsEmpty.forall_iff, and_true,
    forall_true_left]
  · have hnd : (appendToLastCycle (c₀ :: rest) v').flatten.Nodup ↔
        (c₀ :: rest).flatten.Nodup ∧ v' ∉ (c₀ :: rest).flatten := by
      rw [flatten_appendToLastCycle]; exact hnd_snoc _
    have hne' : ∀ c ∈ appendToLastCycle (c₀ :: rest) v', c ≠ [] := fun c hc ↦ by
      rw [mem_appendToLastCycle_iff _ (by simp)] at hc
      exact hc.elim (fun h ↦ hne c (List.dropLast_subset _ h)) (fun h ↦ by simp [h])
    cases rest with
    | nil =>
      rw [appendToLastCycle_singleton] at hnd hne' ⊢
      obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hc₀_ne
      have hhd : (∃ hc : a :: l ++ [v'] ≠ [], (a :: l ++ [v']).head hc = ⟨0, by omega⟩) ↔
          (∃ hc : a :: l ≠ [], (a :: l).head hc = ⟨0, by omega⟩) := by simp
      simp only [IsCoS2CycleList] at hnd ⊢; rw [hnd, hhd]
      exact ⟨fun ⟨_, h2, h3, _⟩ ↦ ⟨⟨hne, h2.1, h3, trivial⟩, h2.2⟩,
        fun ⟨⟨_, h2, h3, _⟩, hv⟩ ↦ ⟨hne', ⟨h2, hv⟩, h3, trivial⟩⟩
    | cons d ds =>
      rw [appendToLastCycle_cons_cons] at hnd hne' ⊢; simp only [IsCoS2CycleList] at hnd ⊢
      rw [hnd, isCoS2Tail_appendToLastCycle P (d :: ds) c₀.toFinset v' (by simp)
        (fun e he ↦ hne e (List.mem_cons_of_mem c₀ he))]
      exact ⟨fun ⟨_, h2, h3, h4⟩ ↦ ⟨⟨hne, h2.1, h3, h4⟩, h2.2⟩,
        fun ⟨⟨_, h2, h3, h4⟩, hv⟩ ↦ ⟨hne', ⟨h2, hv⟩, h3, h4⟩⟩
  · have hnd : ((c₀ :: rest) ++ [[v']]).flatten.Nodup ↔
        (c₀ :: rest).flatten.Nodup ∧ v' ∉ (c₀ :: rest).flatten := by
      rw [List.flatten_append, List.flatten_singleton]; exact hnd_snoc _
    have hne' : ∀ c ∈ (c₀ :: rest) ++ [[v']], c ≠ [] := fun c hc ↦
      (List.mem_append.mp hc).elim (hne c) (fun h ↦ by simp at h; simp [h])
    rw [List.cons_append] at hnd hne' ⊢; simp only [IsCoS2CycleList]
    rw [hnd, isCoS2Tail_append_singleton]; simp only [List.flatten_cons, List.toFinset_append]
    exact ⟨fun ⟨_, h2, h3, h4, h5⟩ ↦ ⟨⟨hne, h2.1, h3, h4⟩, h2.2, h5⟩,
      fun ⟨⟨_, h2, h3, h4⟩, hv, hn⟩ ↦ ⟨hne', ⟨h2, hv⟩, h3, h4, hn⟩⟩

/-- Exact characterization of walk-step evaluation under `cos2Step`: a walk survives iff it starts
at `0` and traces a valid CoS-2 cycle list, and the final state tracks `visited`, `head`, and
`curr`. -/
theorem evalStepSeq_cos2Step_spec {n : ℕ} (hn : 0 < n) (P : Pairing n) :
    ∀ {k : ℕ} (w : WalkStepSeq n k),
      ((∃ s, evalStepSeq ⟨⟨0, by omega⟩, ⟨0, by omega⟩, {⟨0, by omega⟩}⟩
        (cos2Step P) w = some s) ↔ w.1 = ⟨0, by omega⟩ ∧ IsCoS2CycleList hn P (walkCycles w)) ∧
      (∀ s, evalStepSeq ⟨⟨0, by omega⟩, ⟨0, by omega⟩, {⟨0, by omega⟩}⟩
        (cos2Step P) w = some s →
        s.visited = (walkCycles w).flatten.toFinset ∧ s.head = lastCycleHead hn (walkCycles w) ∧
        s.curr = lastCycleCurr hn (walkCycles w) ∧ s.head ∈ s.visited)
  | 0, (v₀, steps) => by
    rw [evalStepSeq_zero, walkCycles_zero]; split_ifs with hv₀
    · refine ⟨⟨fun _ ↦ ⟨hv₀, fun c hc ↦ by simp at hc; simp [hc], by simp,
        ⟨by simp, by simp [hv₀]⟩, trivial⟩, fun _ ↦ ⟨_, rfl⟩⟩, fun s hs ↦ ?_⟩
      injection hs with hs; subst hs
      simp [lastCycleHead_singleton, lastCycleCurr_singleton, hv₀.symm]
    · refine ⟨⟨fun ⟨s, hs⟩ ↦ by simp at hs, fun h ↦ (hv₀ h.1).elim⟩, fun s hs ↦ by simp at hs⟩
  | k + 1, (v₀, steps) => by
    obtain ⟨ih_iff, ih_st⟩ := evalStepSeq_cos2Step_spec hn P (v₀, Fin.init steps)
    obtain ⟨hne, hmem⟩ := walkCycles_nonempty (v₀, Fin.init steps)
    rw [evalStepSeq_succ, walkCycles_succ]; set cs := walkCycles (v₀, Fin.init steps)
    rcases hst : steps (Fin.last k) with ⟨b, v'⟩; dsimp only
    have hstep_can := isCoS2CycleList_step_iff hn P b cs hne hmem v'
    refine ⟨⟨?_, ?_⟩, fun s' hev ↦ ?_⟩
    · rintro ⟨s', hev⟩
      cases hprev : evalStepSeq _ (cos2Step P) (v₀, Fin.init steps) with
      | none => rw [hprev] at hev; simp at hev
      | some s =>
        rw [hprev] at hev; obtain ⟨hv₀, hcan⟩ := ih_iff.mp ⟨s, hprev⟩
        obtain ⟨hvis, _⟩ := ih_st s hprev; refine ⟨hv₀, hstep_can.mpr ⟨hcan, ?_, fun hb ↦ ?_⟩⟩
        · cases b
          · rw [← List.mem_toFinset, ← hvis]
            exact ((cos2Step_false_eq_some_iff P s v' s').mp hev).1
          · rw [← List.mem_toFinset, ← hvis]
            exact ((cos2Step_true_eq_some_iff P s v' s').mp hev).1
        · subst hb; rw [← hvis]; exact ((cos2Step_true_eq_some_iff P s v' s').mp hev).2.1
    · rintro ⟨hv₀, hcan'⟩; obtain ⟨hcan, hv', hnext⟩ := hstep_can.mp hcan'
      obtain ⟨s, hprev⟩ := ih_iff.mpr ⟨hv₀, hcan⟩; obtain ⟨hvis, _, _, hhm⟩ := ih_st s hprev
      rw [hprev]; have hnv : v' ∉ s.visited := by rw [hvis, List.mem_toFinset]; exact hv'
      cases b
      · exact ⟨⟨s.head, v', insert v' s.visited⟩,
          (cos2Step_false_eq_some_iff P s v' _).mpr ⟨hnv, fun heq ↦ hnv (heq ▸ hhm), rfl⟩⟩
      · exact ⟨⟨v', v', insert v' s.visited⟩,
          (cos2Step_true_eq_some_iff P s v' _).mpr ⟨hnv, hvis ▸ hnext rfl, rfl⟩⟩
    · cases hprev : evalStepSeq _ (cos2Step P) (v₀, Fin.init steps) with
      | none => rw [hprev] at hev; simp at hev
      | some s =>
        rw [hprev] at hev; obtain ⟨hvis, hhead, _, hhm⟩ := ih_st s hprev; cases b
        · obtain ⟨_, _, rfl⟩ := (cos2Step_false_eq_some_iff P s v' s').mp hev
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [flatten_appendToLastCycle cs v', List.toFinset_append, List.toFinset_cons,
            List.toFinset_nil, insert_empty_eq, ← hvis, Finset.union_comm,
            (lastCycle_appendToLastCycle hn v' cs hne hmem).2,
            (lastCycle_appendToLastCycle hn v' cs hne hmem).1, ← hhead]
          exact ⟨rfl, rfl, rfl, Finset.mem_insert_of_mem hhm⟩
        · obtain ⟨_, _, rfl⟩ := (cos2Step_true_eq_some_iff P s v' s').mp hev
          simp only [↓reduceIte]
          rw [List.flatten_append, List.flatten_singleton, List.toFinset_append,
            List.toFinset_cons, List.toFinset_nil, insert_empty_eq, ← hvis, Finset.union_comm,
            (lastCycle_append_singleton hn v' cs hne).2,
            (lastCycle_append_singleton hn v' cs hne).1]
          exact ⟨rfl, rfl, rfl, Finset.mem_insert_self v' _⟩

private theorem permPairRel_cycle_same {n : ℕ} (P : Pairing n)
    {cs : List (List (Fin (2 * n)))} (hnd : cs.flatten.Nodup)
    {cyc : List (Fin (2 * n))} (hc : cyc ∈ cs) {x y : Fin (2 * n)} (hx : x ∈ cyc) (hy : y ∈ cyc) :
    permPairRel P (cycleListPerm cs) x y := by
  have hpow_rel : ∀ (z : Fin (2 * n)) (m : ℕ),
      permPairRel P (cycleListPerm cs) z (((cycleListPerm cs) ^ m) z) := fun z m ↦ by
    induction m with
    | zero =>
      rw [pow_zero, Equiv.Perm.coe_one, id_eq, permPairRel_def]; exact Relation.EqvGen.refl _
    | succ m ih =>
      refine permPairRel_trans ih ?_
      rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply]; exact permPairRel_step rfl
  obtain ⟨ix, hix, rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨iy, hiy, rfl⟩ := List.mem_iff_getElem.mp hy
  have hpow := cycleListPerm_pow_cycle hnd hc hix (cyc.length - ix + iy)
  have hdiff : (ix + (cyc.length - ix + iy)) % cyc.length = iy := by
    rw [show ix + (cyc.length - ix + iy) = iy + cyc.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hiy]
  have hrel := hpow_rel (GetElem.getElem cyc ix hix) (cyc.length - ix + iy)
  rw [hpow] at hrel; simpa only [hdiff] using hrel

/-- Any exhaustive CoS-2 cycle list induces a connected permutation under `P`. -/
theorem isCoS2CycleList_connected {n : ℕ} (hn : 0 < n) (P : Pairing n)
    {cs : List (List (Fin (2 * n)))} (hcan : IsCoS2CycleList hn P cs)
    (huniv : ∀ x : Fin (2 * n), x ∈ cs.flatten) : IsConnectedPerm P (cycleListPerm cs) := by
  obtain ⟨_, hnd, hcs⟩ := hcan; cases cs with
  | nil => exact hcs.elim
  | cons c₀ rest =>
    obtain ⟨⟨hc₀, h0⟩, htail⟩ := hcs; set σ := cycleListPerm (c₀ :: rest)
    have hrel0 : ∀ (ds : List (List (Fin (2 * n)))) (V : Finset (Fin (2 * n))),
        (∀ z ∈ V, permPairRel P σ ⟨0, by omega⟩ z) → (∀ d ∈ ds, d ∈ c₀ :: rest) →
        IsCoS2Tail P V ds → ∀ z ∈ V ∪ ds.flatten.toFinset, permPairRel P σ ⟨0, by omega⟩ z := by
      intro ds; induction ds with
      | nil => intro V hV _ _ z hz; simpa using hV z (by simpa using hz)
      | cons d ds ih =>
        intro V hV hsub ⟨hd_ne, hd_next, htail'⟩ z hz
        have hhd := permPairRel_trans (hV _ (cos2NextHead?_bar_mem hd_next))
          (permPairRel_symm (permPairRel_bar (d.head hd_ne)))
        have hd_rel : ∀ w ∈ d, permPairRel P σ ⟨0, by omega⟩ w := fun w hw ↦ permPairRel_trans hhd
          (permPairRel_cycle_same P hnd (hsub d (List.mem_cons_self ..)) (List.head_mem hd_ne) hw)
        exact ih (V ∪ d.toFinset) (fun w hw ↦ (Finset.mem_union.mp hw).elim (hV w)
          (fun h ↦ hd_rel w (List.mem_toFinset.mp h)))
          (fun e he ↦ hsub e (List.mem_cons_of_mem d he)) htail' z
          (by simpa [List.flatten_cons, List.toFinset_append, Finset.union_assoc] using hz)
    have h0_all : ∀ z : Fin (2 * n), permPairRel P σ ⟨0, by omega⟩ z := fun z ↦
      hrel0 rest c₀.toFinset (fun w hw ↦ permPairRel_cycle_same P hnd (List.mem_cons_self ..)
        (h0 ▸ List.head_mem hc₀) (List.mem_toFinset.mp hw))
        (fun e he ↦ List.mem_cons_of_mem c₀ he) htail z
        (by simpa [List.flatten_cons, List.toFinset_append] using List.mem_toFinset.mpr (huniv z))
    rw [isConnectedPerm_def]
    exact fun x y ↦ permPairRel_trans (permPairRel_symm (h0_all x)) (h0_all y)

private theorem buildCos2Cycles_props {n : ℕ} (P : Pairing n) (σ : Equiv.Perm (Fin (2 * n)))
    (hconn : IsConnectedPerm P σ) :
    ∀ (V : Finset (Fin (2 * n))), V.Nonempty → (∀ x, x ∈ V ↔ σ x ∈ V) →
      (∀ c ∈ buildCos2Cycles P σ V, c ≠ []) ∧ (buildCos2Cycles P σ V).flatten.Nodup ∧
      (buildCos2Cycles P σ V).flatten.toFinset = Finset.univ \ V ∧
      IsCoS2Tail P V (buildCos2Cycles P σ V) ∧
      (∀ x, cycleListPerm (buildCos2Cycles P σ V) x = if x ∈ V then x else σ x)
  | V, hV_ne, hV_closed => by
    cases hres : cos2NextHead? P V with
    | none =>
      rw [buildCos2Cycles_none P σ hres]
      have hV_univ : V = Finset.univ := by
        by_contra hne
        obtain ⟨v, hv⟩ := cos2NextHead?_isSome_of_connected P hconn hV_ne hne hV_closed
        rw [hres] at hv; cases hv
      refine ⟨by simp, by simp, by simp [hV_univ], trivial, fun x ↦ by simp [hV_univ]⟩
    | some h =>
      rw [buildCos2Cycles_some P σ hres]; set c := permOrbitCycle σ h
      have hh_not := cos2NextHead?_not_mem hres; have hc_ne := permOrbitCycle_ne_nil σ h
      have hc_closed := permOrbitCycle_mem_inv σ h
      have hc_disj := permOrbitCycle_disjoint_of_closed hV_closed hh_not
      have hV'_ne : (V ∪ c.toFinset).Nonempty :=
        ⟨h, Finset.mem_union_right V (List.mem_toFinset.mpr (permOrbitCycle_mem_self σ h))⟩
      have hV'_closed : ∀ x, x ∈ V ∪ c.toFinset ↔ σ x ∈ V ∪ c.toFinset := fun x ↦ by
        simp only [Finset.mem_union, List.mem_toFinset]; rw [hV_closed x, hc_closed x]
      have hlt : V.card < (V ∪ c.toFinset).card := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun heq ↦
          hh_not (heq ▸ Finset.mem_union_right V
            (List.mem_toFinset.mpr (permOrbitCycle_mem_self σ h)))⟩)
      have _hdec : 2 * n - (V ∪ c.toFinset).card < 2 * n - V.card := by
        have hle : (V ∪ c.toFinset).card ≤ 2 * n :=
          (Finset.card_le_univ _).trans_eq (Fintype.card_fin (2 * n)); omega
      obtain ⟨ih_ne, ih_nd, ih_fin, ih_tail, ih_perm⟩ :=
        buildCos2Cycles_props P σ hconn (V ∪ c.toFinset) hV'_ne hV'_closed
      refine ⟨fun d hd ↦ (List.mem_cons.mp hd).elim (fun h ↦ h ▸ hc_ne) (ih_ne d), ?_, ?_,
        ⟨hc_ne, by rw [permOrbitCycle_head, hres], ih_tail⟩, fun x ↦ ?_⟩
      · rw [List.flatten_cons, List.nodup_append]
        refine ⟨permOrbitCycle_nodup σ h, ih_nd, fun x hxc y hy hxy ↦ ?_⟩; subst hxy
        exact (Finset.mem_sdiff.mp (ih_fin ▸ List.mem_toFinset.mpr hy)).2
          (Finset.mem_union_right V (List.mem_toFinset.mpr hxc))
      · rw [List.flatten_cons, List.toFinset_append, ih_fin]; ext x
        simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_sdiff, Finset.mem_univ,
          true_and, not_or]
        exact ⟨fun h ↦ h.elim (hc_disj x) And.left,
          fun h ↦ if hxc : x ∈ c then Or.inl hxc else Or.inr ⟨h, hxc⟩⟩
      · rw [cycleListPerm_cons, Equiv.Perm.coe_mul, Function.comp_apply, ih_perm x,
          permOrbitCycle_singleCyclePerm]
        by_cases hxV : x ∈ V
        · simp only [hxV, Finset.mem_union, true_or, ↓reduceIte, ite_eq_right_iff]
          exact fun h ↦ (hc_disj x h hxV).elim
        · by_cases hxc : x ∈ c
          · simp only [Finset.mem_union, List.mem_toFinset, hxc, or_true, ↓reduceIte, hxV]
            exact ite_eq_left_iff.mpr fun hn ↦ (hn hxc).elim
          · simp only [Finset.mem_union, List.mem_toFinset, hxV, hxc, or_self, ↓reduceIte,
              ite_eq_right_iff]
            exact fun h ↦ (hxc ((hc_closed x).mpr h)).elim
termination_by V => 2 * n - V.card

/-- For any connected permutation `σ`, `cos2PermCycles P σ` is an exhaustive valid CoS-2 cycle
list whose induced permutation is `σ`. -/
theorem cos2PermCycles_spec {n : ℕ} (hn : 0 < n) (P : Pairing n)
    {σ : Equiv.Perm (Fin (2 * n))} (hconn : IsConnectedPerm P σ) :
    IsCoS2CycleList hn P (cos2PermCycles P σ) ∧
    (∀ x : Fin (2 * n), x ∈ (cos2PermCycles P σ).flatten) ∧
    cycleListPerm (cos2PermCycles P σ) = σ := by
  dsimp only [cos2PermCycles]; split_ifs
  set v₀ : Fin (2 * n) := ⟨0, by omega⟩; set c₀ := permOrbitCycle σ v₀
  have hc₀_ne := permOrbitCycle_ne_nil σ v₀
  obtain ⟨hne_r, hnd_r, hfin_r, htail_r, hperm_r⟩ := buildCos2Cycles_props P σ hconn c₀.toFinset
    ⟨v₀, List.mem_toFinset.mpr (permOrbitCycle_mem_self σ v₀)⟩
    (fun x ↦ by simpa [List.mem_toFinset] using permOrbitCycle_mem_inv σ v₀ x)
  refine ⟨⟨fun d hd ↦ (List.mem_cons.mp hd).elim (fun h ↦ h ▸ hc₀_ne) (hne_r d), ?_,
    ⟨hc₀_ne, permOrbitCycle_head σ v₀⟩, htail_r⟩, fun x ↦ ?_, ?_⟩
  · rw [List.flatten_cons, List.nodup_append]
    refine ⟨permOrbitCycle_nodup σ v₀, hnd_r, fun x hxc y hy hxy ↦ ?_⟩; subst hxy
    exact (Finset.mem_sdiff.mp (hfin_r ▸ List.mem_toFinset.mpr hy)).2 (List.mem_toFinset.mpr hxc)
  · rw [← List.mem_toFinset, List.flatten_cons, List.toFinset_append, hfin_r]; simp
  · ext x; rw [cycleListPerm_cons, Equiv.Perm.coe_mul, Function.comp_apply, hperm_r x,
      permOrbitCycle_singleCyclePerm]
    by_cases hxc : x ∈ c₀
    · simp only [List.mem_toFinset, hxc, ↓reduceIte]
      exact congrArg Fin.val (ite_eq_left_iff.mpr fun hn ↦ (hn hxc).elim)
    · have hσx0 : σ x ∉ c₀ := fun h ↦ hxc ((permOrbitCycle_mem_inv σ v₀ x).mpr h)
      simp only [List.mem_toFinset, hxc, ↓reduceIte]
      exact congrArg Fin.val (ite_eq_right_iff.mpr fun h ↦ (hσx0 h).elim)

private theorem buildCos2Cycles_eq_of_isCoS2Tail {n : ℕ} (P : Pairing n)
    (cs_full : List (List (Fin (2 * n)))) (hnd_full : cs_full.flatten.Nodup) :
    ∀ (rest : List (List (Fin (2 * n)))) (V : Finset (Fin (2 * n))),
      (∀ d ∈ rest, d ∈ cs_full) → (∀ d ∈ rest, d ≠ []) → IsCoS2Tail P V rest →
      V ∪ rest.flatten.toFinset = Finset.univ →
      buildCos2Cycles P (cycleListPerm cs_full) V = rest
  | [], V, _, _, _, huniv =>
    have hV : V = Finset.univ := by simpa using huniv
    buildCos2Cycles_none P _
      ((cos2NextHead?_eq_none_iff P V).mpr fun u _ ↦ hV ▸ Finset.mem_univ _)
  | d :: ds, V, hsub, hne, ⟨hd_ne, hd_next, htail⟩, huniv => by
    rw [buildCos2Cycles_some P _ hd_next,
      permOrbitCycle_cycleListPerm hnd_full (hsub d (List.mem_cons_self ..)) hd_ne]
    congr 1; exact buildCos2Cycles_eq_of_isCoS2Tail P cs_full hnd_full ds (V ∪ d.toFinset)
      (fun e he ↦ hsub e (List.mem_cons_of_mem d he))
      (fun e he ↦ hne e (List.mem_cons_of_mem d he)) htail
      (by simpa [List.flatten_cons, List.toFinset_append, Finset.union_assoc] using huniv)

private theorem cos2PermCycles_cycleListPerm {n : ℕ} (hn : 0 < n) (P : Pairing n)
    {cs : List (List (Fin (2 * n)))} (hcan : IsCoS2CycleList hn P cs)
    (huniv : ∀ x : Fin (2 * n), x ∈ cs.flatten) : cos2PermCycles P (cycleListPerm cs) = cs := by
  obtain ⟨hne, hnd, hcs⟩ := hcan; cases cs with
  | nil => exact hcs.elim
  | cons c₀ rest =>
    obtain ⟨⟨hc₀_ne, hc₀_hd⟩, htail⟩ := hcs; dsimp only [cos2PermCycles]; split_ifs
    rw [← hc₀_hd, permOrbitCycle_cycleListPerm hnd (List.mem_cons_self ..) hc₀_ne]
    congr 1; exact buildCos2Cycles_eq_of_isCoS2Tail P (c₀ :: rest) hnd rest c₀.toFinset
      (fun e he ↦ List.mem_cons_of_mem c₀ he) (fun e he ↦ hne e (List.mem_cons_of_mem c₀ he))
      htail (by rw [← List.toFinset_append, ← List.flatten_cons]
                exact Finset.eq_univ_of_forall fun x ↦ List.mem_toFinset.mpr (huniv x))

/-- A cycle partition of `Fin (2 * n)` covers all elements of `Finset.univ`. -/
theorem isCyclePartition_univ {n : ℕ} {cs : List (List (Fin (2 * n)))}
    (hp : IsCyclePartition n cs) : cs.flatten.toFinset = Finset.univ := by
  rw [isCyclePartition_def] at hp
  have hcard : cs.flatten.toFinset.card = (Finset.univ : Finset (Fin (2 * n))).card := by
    rw [List.toFinset_card_of_nodup hp.2.1, hp.2.2, Finset.card_univ, Fintype.card_fin]
  exact Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by omega)

/-- The number of cycles in a cycle partition equals `permNumCycles` of its induced
permutation. -/
theorem cyclePartition_length_eq_permNumCycles {n : ℕ} {cs : List (List (Fin (2 * n)))}
    (hp : IsCyclePartition n cs) : cs.length = permNumCycles (cycleListPerm cs) := by
  rw [permNumCycles_def]; set σ := cycleListPerm cs
  have hp2 := permCycles_isCyclePartition σ; have hσ2 := cycleListPerm_permCycles σ
  have hsub : ∀ csA csB, IsCyclePartition n csA → IsCyclePartition n csB →
      cycleListPerm csA = cycleListPerm csB →
      ∀ cyc ∈ csA, ∃ d ∈ csB, cyc.toFinset = d.toFinset := fun csA csB hpA hpB hpeq cyc hc ↦ by
    have hunivB := isCyclePartition_univ hpB; rw [isCyclePartition_def] at hpA hpB
    have ⟨x, hxc⟩ : ∃ x, x ∈ cyc := match cyc, hpA.1 cyc hc with
      | [], h0 => (h0 rfl).elim | x :: _, _ => ⟨x, List.mem_cons_self ..⟩
    obtain ⟨d, hd, hxd⟩ := List.mem_flatten.mp (List.mem_toFinset.mp (hunivB ▸ Finset.mem_univ x))
    have hin : ∀ cs₁ cs₂ (h1 : cs₁.flatten.Nodup) (h2 : cs₂.flatten.Nodup)
        (he : cycleListPerm cs₁ = cycleListPerm cs₂) {c₁ c₂} (hc1 : c₁ ∈ cs₁) (hc2 : c₂ ∈ cs₂),
        x ∈ c₁ → x ∈ c₂ → c₁.toFinset ⊆ c₂.toFinset :=
      fun cs₁ cs₂ h1 h2 he c₁ c₂ hc1 hc2 hx1 hx2 y hy ↦ by
        obtain ⟨ix, hix, rfl⟩ := List.mem_iff_getElem.mp hx1
        obtain ⟨iy, hiy, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hy)
        obtain ⟨i2, hi2, hi2_eq⟩ := List.mem_iff_getElem.mp hx2
        have hk := cycleListPerm_pow_cycle h1 hc1 hix (c₁.length - ix + iy)
        have hdiff : (ix + (c₁.length - ix + iy)) % c₁.length = iy := by
          rw [show ix + (c₁.length - ix + iy) = iy + c₁.length by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hiy]
        have hk2 : GetElem.getElem c₁ ((ix + (c₁.length - ix + iy)) % c₁.length)
            (Nat.mod_lt _ (by omega)) = GetElem.getElem c₁ iy hiy := by simp only [hdiff]
        rw [hk2, he, ← hi2_eq, cycleListPerm_pow_cycle h2 hc2 hi2] at hk
        rw [← hk, List.mem_toFinset]; exact List.getElem_mem _
    exact ⟨d, hd, Finset.Subset.antisymm (hin _ _ hpA.2.1 hpB.2.1 hpeq hc hd hxc hxd)
      (hin _ _ hpB.2.1 hpA.2.1 hpeq.symm hd hc hxd hxc)⟩
  have hnd_map : ∀ {l : List (List (Fin (2 * n)))}, (∀ c ∈ l, c ≠ []) → l.flatten.Nodup →
      (l.map List.toFinset).Nodup := fun {l} hne hnd ↦ by
    induction l with
    | nil => simp
    | cons a as ih =>
      have hnd' := List.nodup_append.mp (List.flatten_cons ▸ hnd)
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm ↦ ?_, ih (fun e he ↦ hne e (List.mem_cons_of_mem a he)) hnd'.2.1⟩
      obtain ⟨d, hd, heq⟩ := List.mem_map.mp hm
      obtain ⟨x, hxa⟩ : ∃ x, x ∈ a := match a, hne a (List.mem_cons_self ..) with
        | [], h0 => (h0 rfl).elim | x :: _, _ => ⟨x, List.mem_cons_self ..⟩
      exact hnd'.2.2 x hxa x (List.mem_flatten.mpr ⟨d, hd, List.mem_toFinset.mp (heq ▸
        List.mem_toFinset.mpr hxa)⟩) rfl
  have hpa := (isCyclePartition_def n _).mp hp; have hpb := (isCyclePartition_def n _).mp hp2
  have hperm : (cs.map List.toFinset).Perm ((permCycles σ).map List.toFinset) :=
    (List.perm_ext_iff_of_nodup (hnd_map hpa.1 hpa.2.1) (hnd_map hpb.1 hpb.2.1)).mpr fun S ↦ by
      simp only [List.mem_map]
      exact ⟨fun ⟨c, hc, h⟩ ↦ let ⟨d, hd, he⟩ := hsub cs _ hp hp2 hσ2.symm c hc; ⟨d, hd, he ▸ h⟩,
        fun ⟨d, hd, h⟩ ↦ let ⟨c, hc, he⟩ := hsub _ cs hp2 hp hσ2 d hd; ⟨c, hc, he ▸ h⟩⟩
  simpa using hperm.length_eq

/-- General CoS-2 walk-sum to permutation-sum bijection for any state predicate `Q` implying
connectivity under `P`. -/
theorem sum_cos2Walks_eq_perm_sum {n : ℕ} (hn : 0 < n) (P : Pairing n) (N : ℕ)
    {R : Type*} [CommRing R] (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R)
    {State : Type*} (s₀ : State) (step : State → Bool → Fin (2 * n) → Option State)
    (finalPred : State → Prop) [DecidablePred finalPred]
    (Q : Equiv.Perm (Fin (2 * n)) → Prop) [DecidablePred Q]
    (hspec : ∀ w : WalkStepSeq n (2 * n - 1),
      (∃ s, evalStepSeq s₀ step w = some s ∧ finalPred s) ↔
        IsCoS2CycleList hn P (walkCycles w) ∧
        (∀ x : Fin (2 * n), x ∈ (walkCycles w).flatten) ∧ Q (cycleListPerm (walkCycles w)))
    (hQ_conn : ∀ σ, Q σ → IsConnectedPerm P σ) :
    (∑ w ∈ Finset.univ.filter (fun w : WalkStepSeq n (2 * n - 1) ↦
        ∃ s, evalStepSeq s₀ step w = some s ∧ finalPred s),
      (-(N : R)) ^ (walkCycles w).length * cycleListWeight g (walkCycles w)) =
    ∑ σ ∈ Finset.univ.filter Q,
      (Equiv.Perm.sign σ : R) * (N : R) ^ permNumCycles σ * permWeight g σ := by
  let inv : Equiv.Perm (Fin (2 * n)) → WalkStepSeq n (2 * n - 1) := fun σ ↦
    if hQ : Q σ then
      have hs := cos2PermCycles_spec hn P (hQ_conn σ hQ)
      have hlen : (cos2PermCycles P σ).flatten.length = 2 * n := by
        rw [← List.toFinset_card_of_nodup hs.1.2.1,
          Finset.eq_univ_of_forall fun x ↦ List.mem_toFinset.mpr (hs.2.1 x),
          Finset.card_univ, Fintype.card_fin]
      (cyclesToWalkSeq (2 * n - 1) (cos2PermCycles P σ) hs.1.1 (by omega)).1
    else (⟨0, by omega⟩, fun _ ↦ (false, ⟨0, by omega⟩))
  refine Finset.sum_nbij' (fun w ↦ cycleListPerm (walkCycles w)) inv ?_ ?_ ?_ ?_ ?_
  · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact ((hspec w).mp hw).2.2
  · intro σ hσ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    dsimp only [inv]; simp only [hσ, ↓reduceDIte]
    set cw := cyclesToWalkSeq (2 * n - 1) (cos2PermCycles P σ) _ _
    have hs := cos2PermCycles_spec hn P (hQ_conn σ hσ)
    exact (hspec cw.1).mpr ⟨by rw [cw.2]; exact hs.1, by rw [cw.2]; exact hs.2.1,
      by rw [cw.2, hs.2.2]; exact hσ⟩
  · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨hcan, huniv, hQ⟩ := (hspec w).mp hw; dsimp only [inv]; simp only [hQ, ↓reduceDIte]
    exact walkCycles_inj
      (by rw [(cyclesToWalkSeq _ _ _ _).2, cos2PermCycles_cycleListPerm hn P hcan huniv])
  · intro σ hσ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    dsimp only [inv]; simp only [hσ, ↓reduceDIte]
    rw [(cyclesToWalkSeq _ _ _ _).2, (cos2PermCycles_spec hn P (hQ_conn σ hσ)).2.2]
  · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨hcan, huniv, _⟩ := (hspec w).mp hw
    have hlen : (walkCycles w).flatten.length = 2 * n := by
      rw [← List.toFinset_card_of_nodup hcan.2.1,
        Finset.eq_univ_of_forall fun x ↦ List.mem_toFinset.mpr (huniv x),
        Finset.card_univ, Fintype.card_fin]
    have hpart : IsCyclePartition n (walkCycles w) :=
      (isCyclePartition_def n _).mpr ⟨hcan.1, hcan.2.1, hlen⟩
    have hsign := sign_cycleListPerm hpart
    rw [show 2 * n + (walkCycles w).length = (walkCycles w).length + 2 * n by omega,
      pow_add, pow_mul] at hsign; norm_num at hsign
    have hsignR : (((-1 : ℤ) ^ (walkCycles w).length : ℤ) : R) =
        (Equiv.Perm.sign (cycleListPerm (walkCycles w)) : R) := congrArg Int.cast hsign.symm
    push_cast at hsignR
    rw [show -(N : R) = (-1 : R) * (N : R) from by ring, mul_pow, hsignR,
      cyclePartition_length_eq_permNumCycles hpart, permWeight_cycleListPerm g hpart, mul_assoc]

/-- The unique permutation on `Fin (2 * 0)` has `0` cycles. -/
theorem permNumCycles_zero_one : permNumCycles (1 : Equiv.Perm (Fin (2 * 0))) = 0 := by
  have hp := permCycles_isCyclePartition (1 : Equiv.Perm (Fin (2 * 0)))
  rw [isCyclePartition_def] at hp; rw [permNumCycles_def]
  cases hc : permCycles (1 : Equiv.Perm (Fin (2 * 0))) with
  | nil => rfl
  | cons c _ =>
    have hlen := hp.2.2
    have hpos := List.length_pos_of_ne_nil (hp.1 c (hc ▸ List.mem_cons_self ..))
    rw [hc, List.flatten_cons, List.length_append] at hlen; omega

/-- Dynamic-programming evaluation of the CoS-2 layered DAG equals the sum over connected
permutations weighted by `sign(σ) * N ^ (#cycles) * weight(g, σ)`. -/
theorem cos2Graph_eval_eq_connected_sum (n : ℕ) (P : Pairing n)
    [DecidablePred (IsConnectedPerm P)] (N : ℕ)
    {R : Type*} [CommRing R] (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    (cos2Graph n P N g).totalVal =
      ∑ σ ∈ Finset.univ.filter (IsConnectedPerm P),
        (Equiv.Perm.sign σ : R) * (N : R) ^ permNumCycles σ * permWeight g σ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have htot : (cos2Graph 0 P N g).totalVal = 1 := by
      rw [LayeredDAG.totalVal_def, show Fin.last (2 * 0) = 0 from rfl, Fintype.sum_option]
      simp [cos2Graph]
    have hfilt : (Finset.univ.filter (IsConnectedPerm P) : Finset (Equiv.Perm (Fin (2 * 0)))) =
        {1} := by
      ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun _ ↦ Equiv.ext fun x ↦ Fin.elim0 x, fun h ↦ ?_⟩
      subst h; rw [isConnectedPerm_def]; intro x; exact Fin.elim0 x
    rw [htot, hfilt, Finset.sum_singleton, permNumCycles_zero_one, permWeight_def]; simp
  let s₀ : CoS2State n := ⟨⟨0, by omega⟩, ⟨0, by omega⟩, {⟨0, by omega⟩}⟩
  rw [optionDAG_totalVal_eq_sum_walks hn (N : R) g s₀ CoS2State.curr CoS2State.head rfl rfl
    (cos2Step P) (cos2Step_curr P) (cos2Step_head P) (cos2Step_disj P)
    (fun s : CoS2State n ↦ s.visited = Finset.univ) (cos2Graph n P N g)
    (fun x ↦ by simp [cos2Graph, hn, s₀]) (fun l hl s s' ↦ by simp [cos2Graph, hl])
    (fun l hl a b ↦ by
      have hnot : ¬ l.val + 1 < 2 * n := by omega
      simp only [cos2Graph, hnot, ↓reduceIte]; cases a <;> cases b <;> simp)
    (fun l b ↦ by simp only [cos2Graph]; split_ifs <;> rfl)
    (fun l hl a ↦ by simp only [cos2Graph, hl, ↓reduceIte])]
  refine sum_cos2Walks_eq_perm_sum hn P N g s₀ (cos2Step P)
    (fun s : CoS2State n ↦ s.visited = Finset.univ) (IsConnectedPerm P) (fun w ↦ ?_) (fun _ h ↦ h)
  refine ⟨fun ⟨s, hev, hvis⟩ ↦ ?_, fun ⟨hcan, huniv, _⟩ ↦ ?_⟩
  · have hcan := ((evalStepSeq_cos2Step_spec hn P w).1.mp ⟨s, hev⟩).2
    have hvis_eq := ((evalStepSeq_cos2Step_spec hn P w).2 s hev).1
    have huniv : ∀ x, x ∈ (walkCycles w).flatten := fun x ↦
      List.mem_toFinset.mp (hvis_eq ▸ hvis ▸ Finset.mem_univ x)
    exact ⟨hcan, huniv, isCoS2CycleList_connected hn P hcan huniv⟩
  · obtain ⟨s, hev⟩ := (evalStepSeq_cos2Step_spec hn P w).1.mpr
      ⟨walkCycles_head_zero_of_isCoS2 hcan, hcan⟩
    have hvis_eq := ((evalStepSeq_cos2Step_spec hn P w).2 s hev).1
    exact ⟨s, hev, hvis_eq ▸ Finset.eq_univ_of_forall fun x ↦ List.mem_toFinset.mpr (huniv x)⟩

/-! ### Reachable node and edge complexity bounds (`O(n^2 4^n)` nodes, `O(n^3 4^n)` edges) -/

/-- Transition reachability for `cos2Graph`: `s` is reached from `s₀` in `l < 2 * n` steps. -/
def IsCoS2Reachable {n : ℕ} (P : Pairing n) : ℕ → CoS2State n → Prop
  | 0, s => ∃ hn : 0 < n, s = ⟨⟨0, by omega⟩, ⟨0, by omega⟩, {⟨0, by omega⟩}⟩
  | l + 1, s' => l + 1 < 2 * n ∧ ∃ s, IsCoS2Reachable P l s ∧ ∃ b v, cos2Step P s b v = some s'

instance instDecidableIsCoS2Reachable {n : ℕ} (P : Pairing n) :
    ∀ (l : ℕ) (s : CoS2State n), Decidable (IsCoS2Reachable P l s)
  | 0, s =>
    if h : 0 < n then
      decidable_of_iff (s = ⟨⟨0, by omega⟩, ⟨0, by omega⟩, {⟨0, by omega⟩}⟩)
        (by dsimp only [IsCoS2Reachable]; exact ⟨fun hs ↦ ⟨h, hs⟩, fun ⟨_, hs⟩ ↦ hs⟩)
    else isFalse (by dsimp only [IsCoS2Reachable]; exact fun ⟨hn, _⟩ ↦ h hn)
  | l + 1, s' =>
    have : ∀ s, Decidable (IsCoS2Reachable P l s) := instDecidableIsCoS2Reachable P l
    inferInstanceAs (Decidable
      (l + 1 < 2 * n ∧ ∃ s, IsCoS2Reachable P l s ∧ ∃ b v, cos2Step P s b v = some s'))

theorem isCoS2Reachable_inv {n : ℕ} {P : Pairing n} :
    ∀ {l : ℕ} {s : CoS2State n}, IsCoS2Reachable P l s →
      l < 2 * n ∧ s.visited.card = l + 1 ∧ s.head ∈ s.visited ∧ s.curr ∈ s.visited
  | 0, s, ⟨hn, hs⟩ => by subst hs; exact ⟨by omega, by simp, by simp, by simp⟩
  | l + 1, s', ⟨hlt, s, hs, b, v, hstep⟩ => by
    obtain ⟨_, hcard, hhead, _⟩ := isCoS2Reachable_inv hs; cases b
    · obtain ⟨hv, _, rfl⟩ := (cos2Step_false_eq_some_iff P s v s').mp hstep
      exact ⟨hlt, by rw [Finset.card_insert_of_notMem hv, hcard],
        Finset.mem_insert_of_mem hhead, Finset.mem_insert_self v _⟩
    · obtain ⟨hv, _, rfl⟩ := (cos2Step_true_eq_some_iff P s v s').mp hstep
      exact ⟨hlt, by rw [Finset.card_insert_of_notMem hv, hcard],
        Finset.mem_insert_self v _, Finset.mem_insert_self v _⟩

theorem isCoS2Reachable_of_nonzero_prefix {n : ℕ} (P : Pairing n) (N : ℕ)
    {R : Type*} [CommRing R] (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R)
    (p : Fin (2 * n + 1) → CoS2Node n) (hinit : (cos2Graph n P N g).init (p 0) ≠ 0) :
    ∀ (k : ℕ) (hk : k < 2 * n),
      (∀ j : Fin (2 * n), j.val < k →
        (cos2Graph n P N g).weight j (p j.castSucc) (p j.succ) ≠ 0) →
      ∀ s : CoS2State n, p ⟨k, by omega⟩ = some s → IsCoS2Reachable P k s
  | 0, hk, _, s, hp0 => by
    have hn : 0 < n := by omega
    rw [show (⟨0, by omega⟩ : Fin (2 * n + 1)) = 0 from rfl] at hp0
    dsimp only [cos2Graph] at hinit; simp only [hn, ↓reduceDIte, hp0] at hinit
    split_ifs at hinit with heq
    · exact ⟨hn, Option.some.inj heq⟩
    · exact (hinit rfl).elim
  | k + 1, hk, hstep, s', hpk => by
    let j : Fin (2 * n) := ⟨k, by omega⟩
    have hwt := hstep j (by dsimp [j]; omega); have hj_succ : p j.succ = some s' := hpk
    dsimp only [cos2Graph] at hwt; rw [hj_succ, ite_eq_left_iff.mpr (fun h ↦ (h hk).elim)] at hwt
    cases hpj : p j.castSucc with
    | none => rw [hpj] at hwt; exact (hwt rfl).elim
    | some s =>
      rw [hpj] at hwt
      refine ⟨hk, s, isCoS2Reachable_of_nonzero_prefix P N g p hinit k (by omega)
        (fun i hi ↦ hstep i (by omega)) s hpj, ?_⟩
      by_cases hf : cos2Step P s false s'.curr = some s'; · exact ⟨false, s'.curr, hf⟩
      · by_cases ht : cos2Step P s true s'.curr = some s'; · exact ⟨true, s'.curr, ht⟩
        · simp [hf, ht] at hwt

/-- Binomial-weighted sum bound `∑ l, C(2n, l + 1) * f(l) ≤ C * 4^n` when `f(l) ≤ C`. -/
theorem sum_choose_mul_le {n C : ℕ} {f : ℕ → ℕ} (hf : ∀ l < 2 * n, f l ≤ C) :
    (∑ l : Fin (2 * n), Nat.choose (2 * n) (l.val + 1) * f l.val) ≤ C * 4 ^ n := by
  have hsum : ∑ l : Fin (2 * n), Nat.choose (2 * n) (l.val + 1) ≤ 4 ^ n := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ Nat.choose (2 * n) (k + 1))]
    calc ∑ k ∈ Finset.range (2 * n), Nat.choose (2 * n) (k + 1)
        ≤ ∑ k ∈ Finset.range (2 * n + 1), Nat.choose (2 * n) k := by
          rw [Finset.sum_range_succ']; exact Nat.le_add_right _ _
      _ = 2 ^ (2 * n) := Nat.sum_range_choose (2 * n)
      _ = 4 ^ n := by rw [pow_mul]; norm_num
  calc (∑ l : Fin (2 * n), Nat.choose (2 * n) (l.val + 1) * f l.val)
      ≤ ∑ l : Fin (2 * n), Nat.choose (2 * n) (l.val + 1) * C :=
        Finset.sum_le_sum fun l _ ↦ Nat.mul_le_mul_left _ (hf l.val l.isLt)
    _ = C * ∑ l : Fin (2 * n), Nat.choose (2 * n) (l.val + 1) := by
        rw [← Finset.sum_mul, mul_comm]
    _ ≤ C * 4 ^ n := Nat.mul_le_mul_left _ hsum

/-- Cardinality formula for sigma types indexed by `(l, V)` with `|V| = l + 1` and fiber size
`f l`. -/
theorem card_reachable_sigma {n : ℕ}
    (G : ∀ l : Fin (2 * n), (Finset.univ : Finset (Fin (2 * n))).powersetCard (l.val + 1) → Type)
    [∀ l V, Fintype (G l V)] (f : ℕ → ℕ) (hf : ∀ l V, Fintype.card (G l V) = f l.val) :
    Fintype.card (Σ l : Fin (2 * n),
      Σ V : (Finset.univ : Finset (Fin (2 * n))).powersetCard (l.val + 1), G l V) =
    ∑ l : Fin (2 * n), Nat.choose (2 * n) (l.val + 1) * f l.val := by
  simp only [Fintype.card_sigma, hf, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    Finset.card_powersetCard, Fintype.card_fin, smul_eq_mul]

/-- Total reachable `(level, state)` pairs across all `2 * n` levels of `cos2Graph` is
at most `4 * n ^ 2 * 4 ^ n` (`O(n^2 4^n)`). -/
theorem cos2Graph_reachable_nodes_le (n : ℕ) (P : Pairing n) :
    (Finset.univ.filter (fun p : Fin (2 * n) × CoS2State n ↦
      IsCoS2Reachable P p.1.val p.2)).card ≤ 4 * n ^ 2 * 4 ^ n := by
  let G := fun (l : Fin (2 * n))
    (V : (Finset.univ : Finset (Fin (2 * n))).powersetCard (l.val + 1)) ↦ V.1 × V.1
  let f : (Σ l, Σ V, G l V) → Fin (2 * n) × CoS2State n := fun ⟨l, V, h, c⟩ ↦ (l, ⟨h.1, c.1, V.1⟩)
  have hsub : Finset.univ.filter (fun p : Fin (2 * n) × CoS2State n ↦
      IsCoS2Reachable P p.1.val p.2) ⊆ Finset.univ.image f := by
    intro ⟨l, s⟩ hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨_, hcard, hhead, hcurr⟩ := isCoS2Reachable_inv hp
    exact Finset.mem_image.mpr ⟨⟨l, ⟨s.visited, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, hcard⟩⟩, ⟨s.head, hhead⟩, ⟨s.curr, hcurr⟩⟩, Finset.mem_univ _, rfl⟩
  have hcard := card_reachable_sigma G (fun k ↦ (k + 1) ^ 2) fun l V ↦ by
    simp [G, (Finset.mem_powersetCard.mp V.2).2, sq]
  calc (Finset.univ.filter _).card ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ Fintype.card (Σ l, Σ V, G l V) := Finset.card_image_le.trans (by simp)
    _ = ∑ l : Fin (2 * n), Nat.choose (2 * n) (l.val + 1) * (l.val + 1) ^ 2 := hcard
    _ ≤ (2 * n) ^ 2 * 4 ^ n := sum_choose_mul_le fun l hl ↦ Nat.pow_le_pow_left (by omega) 2
    _ = 4 * n ^ 2 * 4 ^ n := by ring

/-- Total nonzero directed edges from reachable nodes across all `2 * n` levels of
`cos2Graph n P N g` is at most `16 * n ^ 3 * 4 ^ n` (`O(n^3 4^n)`). -/
theorem cos2Graph_reachable_edges_le (n : ℕ) (P : Pairing n) (N : ℕ)
    {R : Type*} [CommRing R] [DecidableEq R] (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    (Finset.univ.filter (fun e : Fin (2 * n) × CoS2Node n × CoS2Node n ↦
      (∃ s, e.2.1 = some s ∧ IsCoS2Reachable P e.1.val s) ∧
        (cos2Graph n P N g).weight e.1 e.2.1 e.2.2 ≠ 0)).card ≤ 16 * n ^ 3 * 4 ^ n := by
  let G := fun (l : Fin (2 * n))
    (V : (Finset.univ : Finset (Fin (2 * n))).powersetCard (l.val + 1)) ↦
      V.1 × V.1 × ((Finset.univ \ V.1 : Finset (Fin (2 * n))) ⊕ Unit)
  let f : (Σ l, Σ V, G l V) → Fin (2 * n) × CoS2Node n × CoS2Node n := fun ⟨l, V, h, c, opt⟩ ↦
    let s : CoS2State n := ⟨h.1, c.1, V.1⟩
    match opt with
    | Sum.inl v => (l, some s, some ⟨s.head, v.1, insert v.1 s.visited⟩)
    | Sum.inr () =>
      if l.val + 1 < 2 * n then
        match cos2NextHead? P s.visited with
        | some v => (l, some s, some ⟨v, v, insert v s.visited⟩) | none => (l, some s, none)
      else (l, some s, none)
  have hsub : Finset.univ.filter (fun e : Fin (2 * n) × CoS2Node n × CoS2Node n ↦
      (∃ s, e.2.1 = some s ∧ IsCoS2Reachable P e.1.val s) ∧
        (cos2Graph n P N g).weight e.1 e.2.1 e.2.2 ≠ 0) ⊆ Finset.univ.image f := by
    intro ⟨l, a, b⟩ he; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨⟨⟨sh, sc, sv⟩, rfl, hreach⟩, hwt⟩ := he
    obtain ⟨_, hcard, hhead, hcurr⟩ := isCoS2Reachable_inv hreach
    let V : (Finset.univ : Finset (Fin (2 * n))).powersetCard (l.val + 1) :=
      ⟨sv, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩⟩
    dsimp only [cos2Graph] at hwt; split_ifs at hwt with hlt
    · cases b with
      | none => exact (hwt rfl).elim
      | some s' =>
        by_cases hf : cos2Step P ⟨sh, sc, sv⟩ false s'.curr = some s'
        · obtain ⟨hv, _, hs'⟩ := (cos2Step_false_eq_some_iff P _ _ s').mp hf
          refine Finset.mem_image.mpr ⟨⟨l, V, ⟨sh, hhead⟩, ⟨sc, hcurr⟩,
            Sum.inl ⟨s'.curr, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩⟩,
            Finset.mem_univ _, ?_⟩
          dsimp only [f]
          exact congrArg (fun x ↦ (l, some (⟨sh, sc, sv⟩ : CoS2State n), some x)) hs'.symm
        · by_cases ht : cos2Step P ⟨sh, sc, sv⟩ true s'.curr = some s'
          · obtain ⟨_, hnext, hs'⟩ := (cos2Step_true_eq_some_iff P _ _ s').mp ht
            refine Finset.mem_image.mpr ⟨⟨l, V, ⟨sh, hhead⟩, ⟨sc, hcurr⟩, Sum.inr ()⟩,
              Finset.mem_univ _, ?_⟩
            dsimp only [f]; simp only [hlt, ↓reduceIte, V, hnext, ← hs']
          · simp [hf, ht] at hwt
    · cases b with
      | some _ => exact (hwt rfl).elim
      | none =>
        refine Finset.mem_image.mpr ⟨⟨l, V, ⟨sh, hhead⟩, ⟨sc, hcurr⟩, Sum.inr ()⟩,
          Finset.mem_univ _, ?_⟩
        dsimp only [f]; simp only [hlt, ↓reduceIte, V]
  have hcard := card_reachable_sigma G (fun k ↦ (k + 1) ^ 2 * (2 * n - k)) fun l V ↦ by
    have hVc := (Finset.mem_powersetCard.mp V.2).2
    have hsdiff : (Finset.univ \ V.1).card = 2 * n - (l.val + 1) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, hVc]
    have hl : l.val + 1 ≤ 2 * n := l.isLt
    simp only [G, Fintype.card_prod, Fintype.card_sum, Fintype.card_unit, Fintype.card_coe,
      hVc, hsdiff]
    rw [show 2 * n - (l.val + 1) + 1 = 2 * n - l.val by omega, sq, mul_assoc]
  calc (Finset.univ.filter _).card ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ Fintype.card (Σ l, Σ V, G l V) := Finset.card_image_le.trans (by simp)
    _ = ∑ l : Fin (2 * n), Nat.choose (2 * n) (l.val + 1) * ((l.val + 1) ^ 2 * (2 * n - l.val)) :=
        hcard
    _ ≤ ((2 * n) ^ 2 * (2 * n)) * 4 ^ n := sum_choose_mul_le fun l hl ↦
        Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega)
    _ ≤ 16 * n ^ 3 * 4 ^ n := by
        rw [show (2 * n) ^ 2 * (2 * n) = 8 * n ^ 3 by ring]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

/-- Minimality of the visited-set record `R` in `cos2Graph` (`main.tex:99`): if `g` has nonzero
off-diagonal entries, any two reachable states at level `l` (`l + 1 < 2n`) with identical outgoing
edge weights must have identical `visited` sets. -/
theorem cos2Graph_visited_minimal (n : ℕ) (P : Pairing n) (N : ℕ)
    {R : Type*} [CommRing R] (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R)
    (hg_nz : ∀ u v, u ≠ v → g u v ≠ 0) (l : Fin (2 * n)) (hl : l.val + 1 < 2 * n)
    (s₁ s₂ : CoS2State n) (hr₁ : IsCoS2Reachable P l.val s₁) (hr₂ : IsCoS2Reachable P l.val s₂)
    (hout : ∀ w : CoS2Node n,
      (cos2Graph n P N g).weight l (some s₁) w = (cos2Graph n P N g).weight l (some s₂) w) :
    s₁.visited = s₂.visited := by
  by_contra hne
  obtain ⟨_, hcard₁, _, _⟩ := isCoS2Reachable_inv hr₁
  obtain ⟨_, hcard₂, _, hcurr₂⟩ := isCoS2Reachable_inv hr₂
  have hnot : ¬ s₁.visited ⊆ s₂.visited := fun hsub ↦
    hne (Finset.eq_of_subset_of_card_le hsub (by omega))
  obtain ⟨v, hv₁, hv₂⟩ := Finset.not_subset.mp hnot
  have hne_curr : s₂.curr ≠ v := fun h ↦ hv₂ (h ▸ hcurr₂)
  let s' : CoS2State n := ⟨s₂.head, v, insert v s₂.visited⟩
  have hw2 : cos2Step P s₂ false v = some s' :=
    (cos2Step_false_eq_some_iff P s₂ v s').mpr
      ⟨hv₂, fun h ↦ hv₂ (h ▸ (isCoS2Reachable_inv hr₂).2.2.1), rfl⟩
  have hw2t : ¬ cos2Step P s₂ true v = some s' := fun ht ↦ cos2Step_disj P s₂ v s' ⟨hw2, ht⟩
  have hw1f : ¬ cos2Step P s₁ false v = some s' := fun hf ↦
    ((cos2Step_false_eq_some_iff P s₁ v s').mp hf).1 hv₁
  have hw1t : ¬ cos2Step P s₁ true v = some s' := fun ht ↦
    ((cos2Step_true_eq_some_iff P s₁ v s').mp ht).1 hv₁
  have hweq := hout (some s')
  dsimp only [cos2Graph] at hweq
  simp only [hl, ↓reduceIte, show s'.curr = v from rfl, hw1f, hw1t, hw2, hw2t] at hweq
  simp only [add_zero] at hweq
  exact hg_nz s₂.curr v hne_curr hweq.symm

/-- Unprunability of `cos2Graph` (`main.tex:99`): if `g` has nonzero off-diagonal entries that are
distinct across rows to each column `v`, no two distinct reachable states at level `l`
(`l + 1 < 2n`) share identical outgoing edge weights, so `LayeredDAG.merge_nodes_invariant` cannot
merge any pair of reachable nodes. -/
theorem cos2Graph_unprunable (n : ℕ) (P : Pairing n) (N : ℕ)
    {R : Type*} [CommRing R] (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R)
    (hg_nz : ∀ u v, u ≠ v → g u v ≠ 0)
    (hg_row : ∀ u₁ u₂ v, u₁ ≠ u₂ → v ≠ u₁ → v ≠ u₂ → g u₁ v ≠ g u₂ v)
    (l : Fin (2 * n)) (hl : l.val + 1 < 2 * n) (s₁ s₂ : CoS2State n)
    (hr₁ : IsCoS2Reachable P l.val s₁) (hr₂ : IsCoS2Reachable P l.val s₂)
    (hout : ∀ w : CoS2Node n,
      (cos2Graph n P N g).weight l (some s₁) w = (cos2Graph n P N g).weight l (some s₂) w) :
    s₁ = s₂ := by
  have hvis := cos2Graph_visited_minimal n P N g hg_nz l hl s₁ s₂ hr₁ hr₂ hout
  obtain ⟨_, hcard₁, hhead₁, hcurr₁⟩ := isCoS2Reachable_inv hr₁
  obtain ⟨_, _, hhead₂, hcurr₂⟩ := isCoS2Reachable_inv hr₂
  have hnot_univ : s₁.visited ≠ Finset.univ := fun hu ↦ by
    have := congrArg Finset.card hu
    rw [hcard₁, Finset.card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨v, hv⟩ : ∃ v : Fin (2 * n), v ∉ s₁.visited := by
    by_contra hall; push Not at hall; exact hnot_univ (Finset.eq_univ_of_forall hall)
  have hv₂ : v ∉ s₂.visited := hvis ▸ hv
  let s' : CoS2State n := ⟨s₁.head, v, insert v s₁.visited⟩
  have hhead : s₁.head = s₂.head := by
    by_contra hne_h
    have hw1f : cos2Step P s₁ false v = some s' :=
      (cos2Step_false_eq_some_iff P s₁ v s').mpr ⟨hv, fun h ↦ hv (h ▸ hhead₁), rfl⟩
    have hw1t : ¬ cos2Step P s₁ true v = some s' := fun ht ↦ cos2Step_disj P s₁ v s' ⟨hw1f, ht⟩
    have hw2f : ¬ cos2Step P s₂ false v = some s' := fun hf ↦ by
      have h_eq := congrArg CoS2State.head ((cos2Step_false_eq_some_iff P s₂ v s').mp hf).2.2
      dsimp only [s'] at h_eq; exact hne_h h_eq
    have hw2t : ¬ cos2Step P s₂ true v = some s' := fun ht ↦ by
      have h_eq := congrArg CoS2State.head ((cos2Step_true_eq_some_iff P s₂ v s').mp ht).2.2
      dsimp only [s'] at h_eq; exact hv (h_eq ▸ hhead₁)
    have hweq := hout (some s')
    dsimp only [cos2Graph] at hweq
    simp only [hl, ↓reduceIte, show s'.curr = v from rfl, hw1f, hw1t, hw2f, hw2t] at hweq
    simp only [add_zero] at hweq
    exact hg_nz s₁.curr v (fun h ↦ hv (h ▸ hcurr₁)) hweq
  have hcurr : s₁.curr = s₂.curr := by
    by_contra hne_c
    have hw1f : cos2Step P s₁ false v = some s' :=
      (cos2Step_false_eq_some_iff P s₁ v s').mpr ⟨hv, fun h ↦ hv (h ▸ hhead₁), rfl⟩
    have hw1t : ¬ cos2Step P s₁ true v = some s' := fun ht ↦ cos2Step_disj P s₁ v s' ⟨hw1f, ht⟩
    have hw2f : cos2Step P s₂ false v = some s' :=
      (cos2Step_false_eq_some_iff P s₂ v s').mpr
        ⟨hv₂, fun h ↦ hv₂ (h ▸ hhead₂), by ext <;> simp [s', hhead, hvis]⟩
    have hw2t : ¬ cos2Step P s₂ true v = some s' := fun ht ↦ cos2Step_disj P s₂ v s' ⟨hw2f, ht⟩
    have hweq := hout (some s')
    dsimp only [cos2Graph] at hweq
    simp only [hl, ↓reduceIte, show s'.curr = v from rfl, hw1f, hw1t, hw2f, hw2t] at hweq
    simp only [add_zero] at hweq
    exact hg_row s₁.curr s₂.curr v hne_c
      (fun h ↦ hv (h ▸ hcurr₁)) (fun h ↦ hv₂ (h ▸ hcurr₂)) hweq
  exact CoS2State.ext hhead hcurr hvis

end

end Papers.arxiv_2309_13774
