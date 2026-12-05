module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Gustavson and Sarah Rosen,
   "A Reduction Algorithm for Volterra Integral Equations", arXiv:2301.08308 (v1),
   https://arxiv.org/abs/2301.08308. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2301_08308.IntegralEquation
public import Papers.arxiv_2301_08308.RootedTreeGraph

/-!
# Maximum-Height Branching Positions and Step-Invariant Dichotomies

Extracts the maximum-height branching position theory, contextual $D(T)$ replacement balance,
exact `(a)`/`(b)` step-invariant dichotomies on $(N(T), D(T))$, and the Case-1 strict-inequality
counterexample and sharp repair for Theorem 4 (`arXiv:2301.08308v1`, Section 4).

## Main declarations

- `DecoratedTree.IsBranchingPos`, `DecoratedTree.isBranchingPos_def`,
  `DecoratedTree.isBranchingPos_iff`, `DecoratedTree.IsMaxBranchingPos`,
  `DecoratedTree.isMaxBranchingPos_def`, `DecoratedTree.isMaxBranchingPos_iff`:
  branching positions and maximum-height branching positions in `DecoratedTree`.
- `DecoratedTree.hasBranchingPoint_iff_exists_isBranchingPos`,
  `DecoratedTree.hasBranchingPoint_of_subtreeAt`,
  `DecoratedTree.children_isBranchless_of_isMaxBranchingPos`: structural properties of
  maximum-height branching nodes.
- `DecoratedTree.maxBranchingPos`, `DecoratedTree.maxBranchingPos_def`,
  `DecoratedTree.maxBranchingPos_eq_none_iff`,
  `DecoratedTree.isMaxBranchingPos_of_maxBranchingPos_eq_some`,
  `DecoratedTree.exists_maxBranchingPos_eq_some_of_hasBranchingPoint`,
  `DecoratedTree.exists_isMaxBranchingPos_of_hasBranchingPoint`: computable selector and
  existence of maximum-height branching positions.
- `DecoratedTree.terminalEdgeSum_replaceAt_of_hasBranchingPoint`: contextual $D(T)$ balance
  under subtree replacement.
- `edgeCount_stepLeft`, `edgeCount_stepRight`, `terminalBranchCount_stepLeft_of_zero`,
  `hasBranchingPoint_stepLeft_of_pos`, `terminalBranchCount_stepLeft_of_pos`,
  `terminalEdgeSum_stepLeft_of_pos`, `terminalBranchCount_stepRight_of_zero`,
  `hasBranchingPoint_stepRight_of_pos`, `terminalBranchCount_stepRight_of_pos`,
  `terminalEdgeSum_stepRight_of_pos`, `invariant_lt_stepLeft`, `invariant_lt_stepRight`:
  edge-count preservation and exact `(a)`/`(b)` step-invariant dichotomies.
- `not_forall_terminalEdgeSum_lt_edgeCount`, `terminalEdgeSum_le_edgeCount_of_wyeTree_witness`:
  Case-1 counterexample refuting `$D(T) < E(F_0)$` (`main.tex` line 553) and sharp `$D(T) \le E(T)$`
  repair witness.
-/

public section

namespace Papers.arxiv_2301_08308

/-! ### 1. Maximum-height branching positions and contextual terminal-edge balance -/

namespace DecoratedTree
section MaxBranchingPos

variable {B Ω : Type*}

/-- Position `p` is a branching position of `T` if `T.subtreeAt p` has at least two branches. -/
@[expose] def IsBranchingPos (T : DecoratedTree B Ω) (p : List ℕ) : Prop :=
  ∃ S, T.subtreeAt p = some S ∧ 2 ≤ S.branches.length

/-- Definitional equation for `DecoratedTree.IsBranchingPos`. -/
theorem isBranchingPos_def (T : DecoratedTree B Ω) (p : List ℕ) :
    T.IsBranchingPos p = (∃ S, T.subtreeAt p = some S ∧ 2 ≤ S.branches.length) := rfl

@[simp, grind =]
theorem isBranchingPos_iff (T : DecoratedTree B Ω) (p : List ℕ) :
    T.IsBranchingPos p ↔ ∃ S, T.subtreeAt p = some S ∧ 2 ≤ S.branches.length := Iff.rfl

/-- Position `p` is a branching position of maximum height in `T` if every branching position `q`
satisfies `q.length ≤ p.length`. -/
@[expose] def IsMaxBranchingPos (T : DecoratedTree B Ω) (p : List ℕ) : Prop :=
  T.IsBranchingPos p ∧ ∀ q, T.IsBranchingPos q → q.length ≤ p.length

/-- Definitional equation for `DecoratedTree.IsMaxBranchingPos`. -/
theorem isMaxBranchingPos_def (T : DecoratedTree B Ω) (p : List ℕ) :
    T.IsMaxBranchingPos p =
      (T.IsBranchingPos p ∧ ∀ q, T.IsBranchingPos q → q.length ≤ p.length) := rfl

@[simp, grind =]
theorem isMaxBranchingPos_iff (T : DecoratedTree B Ω) (p : List ℕ) :
    T.IsMaxBranchingPos p ↔
      T.IsBranchingPos p ∧ ∀ q, T.IsBranchingPos q → q.length ≤ p.length := Iff.rfl

/-- `T` has a branching point if and only if some position `p` satisfies `T.IsBranchingPos p`. -/
theorem hasBranchingPoint_iff_exists_isBranchingPos (T : DecoratedTree B Ω) :
    T.HasBranchingPoint ↔ ∃ p, T.IsBranchingPos p :=
  hasBranchingPoint_iff_exists_pos T

/-- If `T.subtreeAt p = some S` and `S` has a branching point, then `T` has a branching point. -/
theorem hasBranchingPoint_of_subtreeAt {T S : DecoratedTree B Ω} {p : List ℕ}
    (hSub : T.subtreeAt p = some S) (hS : S.HasBranchingPoint) : T.HasBranchingPoint := by
  obtain ⟨q, U, hq, hU⟩ := (hasBranchingPoint_iff_exists_pos S).mp hS
  exact (hasBranchingPoint_iff_exists_pos T).mpr
    ⟨p ++ q, U, by rw [subtreeAt_append, hSub, Option.bind_some, hq], hU⟩

/-- Every child subtree of a maximum-height branching node in `T` is branchless. -/
theorem children_isBranchless_of_isMaxBranchingPos {T S : DecoratedTree B Ω} {p : List ℕ}
    (hmax : T.IsMaxBranchingPos p) (hSub : T.subtreeAt p = some S) :
    ∀ y ∈ S.branches, y.2.IsBranchless := by
  intro y hy; by_contra hnb
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
  rw [isBranchless_def, not_not] at hnb
  obtain ⟨r, U, hr, hU⟩ := (hasBranchingPoint_iff_exists_pos _).mp hnb
  have hpos : T.IsBranchingPos (p ++ i :: r) := ⟨U, by
    simp only [subtreeAt_append, hSub, Option.bind_some, subtreeAt_cons,
      List.getElem?_eq_getElem hi, hr], hU⟩
  have hle := ((isMaxBranchingPos_iff T p).mp hmax).2 (p ++ i :: r) hpos
  simp only [List.length_append, List.length_cons] at hle; omega

private lemma foldr_longest_eq_none_iff (ps : List (List ℕ)) :
    ps.foldr (fun p acc ↦ Option.elim acc (some p)
      fun q ↦ if q.length ≤ p.length then some p else some q) none = none ↔ ps = [] := by
  induction ps with
  | nil => simp
  | cons p ps _ =>
    simp only [List.foldr_cons, reduceCtorEq, iff_false]
    cases ps.foldr _ none with
    | none => simp
    | some q => dsimp only [Option.elim]; split_ifs <;> simp

private lemma foldr_longest_eq_some {ps : List (List ℕ)} {p : List ℕ}
    (h : ps.foldr (fun p acc ↦ Option.elim acc (some p)
      fun q ↦ if q.length ≤ p.length then some p else some q) none = some p) :
    p ∈ ps ∧ ∀ q ∈ ps, q.length ≤ p.length := by
  induction ps generalizing p with
  | nil => simp at h
  | cons a ps ih =>
    simp only [List.foldr_cons] at h
    cases hps : ps.foldr (fun p acc ↦ Option.elim acc (some p)
      fun q ↦ if q.length ≤ p.length then some p else some q) none with
    | none =>
      rw [hps] at h; obtain rfl := Option.some.inj h
      have hnil := (foldr_longest_eq_none_iff ps).mp hps; subst hnil; simp
    | some q =>
      rw [hps] at h; obtain ⟨hq_mem, hq_max⟩ := ih hps
      dsimp only [Option.elim] at h; split_ifs at h with hle
      · obtain rfl := Option.some.inj h
        exact ⟨List.mem_cons_self, fun r hr ↦
          (List.mem_cons.mp hr).elim (fun e ↦ e ▸ le_rfl) fun hr' ↦ (hq_max r hr').trans hle⟩
      · obtain rfl := Option.some.inj h
        exact ⟨List.mem_cons_of_mem _ hq_mem, fun r hr ↦
          (List.mem_cons.mp hr).elim (fun e ↦ e ▸ by omega) fun hr' ↦ hq_max r hr'⟩

private lemma mem_filter_branching_iff (T : DecoratedTree B Ω) (p : List ℕ) :
    p ∈ T.positions.filter (fun q ↦ (T.subtreeAt q).elim false
      fun S ↦ decide (2 ≤ S.branches.length)) ↔ T.IsBranchingPos p := by
  simp only [List.mem_filter, mem_positions_iff_validPos, isBranchingPos_iff]
  refine ⟨fun ⟨_, hm⟩ ↦ ?_, fun ⟨S, hS, h2⟩ ↦ ?_⟩
  · cases hsub : T.subtreeAt p with
    | none => simp [hsub] at hm
    | some S => simp only [hsub, Option.elim_some, decide_eq_true_eq] at hm; exact ⟨S, rfl, hm⟩
  · exact ⟨(validPos_iff_exists_subtreeAt T p).mpr ⟨S, hS⟩, by simp [hS, h2]⟩

/-- Computable selector returning a maximum-height branching position of `T`, or `none` if `T` is
branchless. -/
@[expose] def maxBranchingPos (T : DecoratedTree B Ω) : Option (List ℕ) :=
  (T.positions.filter fun q ↦ (T.subtreeAt q).elim false
    fun S ↦ decide (2 ≤ S.branches.length)).foldr
    (fun p acc ↦ Option.elim acc (some p)
      fun q ↦ if q.length ≤ p.length then some p else some q)
    none

/-- Definitional equation for `DecoratedTree.maxBranchingPos`. -/
theorem maxBranchingPos_def (T : DecoratedTree B Ω) :
    T.maxBranchingPos =
      (T.positions.filter fun q ↦ (T.subtreeAt q).elim false
        fun S ↦ decide (2 ≤ S.branches.length)).foldr
        (fun p acc ↦ Option.elim acc (some p)
          fun q ↦ if q.length ≤ p.length then some p else some q)
        none := rfl

/-- `T.maxBranchingPos = none` if and only if `T` is branchless. -/
theorem maxBranchingPos_eq_none_iff (T : DecoratedTree B Ω) :
    T.maxBranchingPos = none ↔ T.IsBranchless := by
  rw [maxBranchingPos_def, foldr_longest_eq_none_iff, List.eq_nil_iff_forall_not_mem,
    isBranchless_def, hasBranchingPoint_iff_exists_isBranchingPos]
  push Not; exact forall_congr' fun p ↦ not_congr (mem_filter_branching_iff T p)

/-- Any position `p` returned by `T.maxBranchingPos` is a maximum-height branching position. -/
theorem isMaxBranchingPos_of_maxBranchingPos_eq_some {T : DecoratedTree B Ω} {p : List ℕ}
    (h : T.maxBranchingPos = some p) : T.IsMaxBranchingPos p := by
  rw [maxBranchingPos_def] at h; obtain ⟨hp, hmax⟩ := foldr_longest_eq_some h
  exact ⟨(mem_filter_branching_iff T p).mp hp,
    fun q hq ↦ hmax q ((mem_filter_branching_iff T q).mpr hq)⟩

/-- Whenever `T` has a branching point, `T.maxBranchingPos` returns `some p` with
`T.IsMaxBranchingPos p`. -/
theorem exists_maxBranchingPos_eq_some_of_hasBranchingPoint {T : DecoratedTree B Ω}
    (hT : T.HasBranchingPoint) : ∃ p, T.maxBranchingPos = some p ∧ T.IsMaxBranchingPos p := by
  have hne : T.maxBranchingPos ≠ none := fun h ↦ ((maxBranchingPos_eq_none_iff T).mp h) hT
  cases h : T.maxBranchingPos with
  | none => exact (hne h).elim
  | some p => exact ⟨p, rfl, isMaxBranchingPos_of_maxBranchingPos_eq_some h⟩

/-- Every decorated tree containing a branching point has a maximum-height branching position. -/
theorem exists_isMaxBranchingPos_of_hasBranchingPoint {T : DecoratedTree B Ω}
    (hT : T.HasBranchingPoint) : ∃ p, T.IsMaxBranchingPos p :=
  let ⟨p, _, hp⟩ := exists_maxBranchingPos_eq_some_of_hasBranchingPoint hT; ⟨p, hp⟩

private lemma list_sum_set_add (L : List ℕ) (i : ℕ) (hi : i < L.length) (y : ℕ) :
    (L.set i y).sum + L[i] = L.sum + y := by
  induction L generalizing i with
  | nil => nomatch hi
  | cons x xs ih =>
    cases i with
    | zero => simp; omega
    | succ j =>
      have hj := ih j (Nat.lt_of_succ_lt_succ hi)
      simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]; omega

/-- Terminal-edge-sum balance under replacing a branching subtree `S` at position `p` by a
branching subtree `U`. -/
theorem terminalEdgeSum_replaceAt_of_hasBranchingPoint {T S : DecoratedTree B Ω} {p : List ℕ}
    (U : DecoratedTree B Ω) (hSub : T.subtreeAt p = some S)
    (hS : S.HasBranchingPoint) (hU : U.HasBranchingPoint) :
    (T.replaceAt p U).terminalEdgeSum + S.terminalEdgeSum =
      T.terminalEdgeSum + U.terminalEdgeSum := by
  induction p generalizing T with
  | nil => simp only [subtreeAt_nil, Option.some.injEq] at hSub; subst hSub; exact Nat.add_comm _ _
  | cons i q ih =>
    obtain ⟨ω, c, hx, hq⟩ := subtreeAt_cons_eq_some_iff.mp hSub
    obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hx
    have hc : c.HasBranchingPoint := hasBranchingPoint_of_subtreeAt hq hS
    have hcU : (c.replaceAt q U).HasBranchingPoint := hasBranchingPoint_of_subtreeAt
      (c.subtreeAt_replaceAt_self U ((c.validPos_iff_exists_subtreeAt q).mpr ⟨S, hq⟩)) hU
    have ihc := ih hq
    by_cases h2 : 2 ≤ T.branches.length
    · let f : Ω × DecoratedTree B Ω → ℕ :=
        fun x ↦ if x.2.hasBranchingBool then x.2.terminalEdgeSum else 1 + x.2.edgeCount
      let L : List ℕ := T.branches.map f
      have hiL : i < L.length := by simpa [L] using hi
      have hcB : c.hasBranchingBool = true := hc
      have hcUB : (c.replaceAt q U).hasBranchingBool = true := hcU
      have hLi : L[i] = c.terminalEdgeSum := by simp [L, f, hget, hcB]
      have hset := list_sum_set_add L i hiL (c.replaceAt q U).terminalEdgeSum
      have h2set : 2 ≤ (T.branches.set i (ω, c.replaceAt q U)).length := by simpa using h2
      rw [← T.node_label_branches, terminalEdgeSum_node_of_two_le T.label h2, node_label_branches]
      simp only [replaceAt_cons, hx, terminalEdgeSum_node_of_two_le T.label h2set,
        List.map_set, hcUB, ↓reduceIte]
      change (L.set i (c.replaceAt q U).terminalEdgeSum).sum + S.terminalEdgeSum =
        L.sum + U.terminalEdgeSum; omega
    · have hlen1 : T.branches.length = 1 := by omega
      rcases T with ⟨b, _ | ⟨⟨ω₀, c₀⟩, _ | _⟩⟩
      · simp at hi
      · have hi0 : i = 0 := by
          simpa only [branches_node, List.length_singleton, Nat.lt_one_iff] using hi
        subst hi0
        simp only [branches_node, List.getElem_cons_zero, Prod.mk.injEq] at hget
        rcases hget with ⟨rfl, rfl⟩
        simp only [replaceAt_cons, branches_node, List.getElem?_cons_zero, label_node,
          List.set_cons_zero, terminalEdgeSum_node_singleton_of_hasBranchingPoint b ω₀ hc,
          terminalEdgeSum_node_singleton_of_hasBranchingPoint b ω₀ hcU]
        exact ihc
      · simp at hlen1

end MaxBranchingPos
end DecoratedTree

/-! ### 2. Local and contextual step-invariant equations -/

section TreeStepHelpers

variable {B Ω : Type*}

private lemma edgeCount_trunkAt_replaceAt {T S : DecoratedTree B Ω} {p : List ℕ}
    (U : DecoratedTree B Ω) (hSub : T.subtreeAt p = some S) (hU : U.edgeCount = S.edgeCount) :
    ((T.trunkAt p).replaceAt p U).edgeCount = T.edgeCount := by
  have hp : T.ValidPos p := (T.validPos_iff_exists_subtreeAt p).mpr ⟨S, hSub⟩
  rw [DecoratedTree.trunkAt_replaceAt_eq U hp]
  exact DecoratedTree.edgeCount_replaceAt_eq_of_edgeCount_eq hSub hU

private lemma exists_singleton_branch_of_isBranchless_of_pos {c : DecoratedTree B Ω}
    (hc : c.IsBranchless) (hpos : 0 < c.edgeCount) :
    ∃ β d, c.branches = [(β, d)] ∧ d.IsBranchless ∧
      c.edgeCount = 1 + d.edgeCount ∧ c.terminalBranchCount = 1 := by
  rcases c with ⟨b, _ | ⟨⟨β, d⟩, _ | ⟨x₂, xs⟩⟩⟩
  · simp at hpos
  · have hd : d.IsBranchless :=
      ((DecoratedTree.isBranchless_node_iff b [(β, d)]).mp hc).2 (β, d) List.mem_cons_self
    exact ⟨β, d, rfl, hd, by simp, DecoratedTree.terminalBranchCount_of_isBranchless hc⟩
  · have hlen := ((DecoratedTree.isBranchless_node_iff b _).mp hc).1; simp at hlen

private lemma terminalBranchCount_of_node_cons (y : B) (β : Ω) (c : DecoratedTree B Ω)
    (rest : List (Ω × DecoratedTree B Ω)) :
    (DecoratedTree.node y ((β, c) :: rest)).terminalBranchCount =
      c.terminalBranchCount + (rest.map fun w ↦ w.2.terminalBranchCount).sum := by
  cases rest with
  | nil => simp
  | cons r rs => rw [DecoratedTree.terminalBranchCount_node_of_two_le y (by simp)]; simp

private lemma terminalEdgeSum_of_node_cons_hasBranching (y : B) (β : Ω) {c : DecoratedTree B Ω}
    (hc : c.HasBranchingPoint) (rest : List (Ω × DecoratedTree B Ω)) :
    (DecoratedTree.node y ((β, c) :: rest)).terminalEdgeSum =
      c.terminalEdgeSum + (rest.map fun w ↦
        if w.2.hasBranchingBool then w.2.terminalEdgeSum else 1 + w.2.edgeCount).sum := by
  cases rest with
  | nil => rw [DecoratedTree.terminalEdgeSum_node_singleton_of_hasBranchingPoint y β hc]; simp
  | cons r rs =>
    rw [DecoratedTree.terminalEdgeSum_node_of_two_le y (by simp)]
    have hcB : c.hasBranchingBool = true := hc; simp [hcB]

private lemma two_branch_invariants (z : B) (γ δ : Ω) {d e : DecoratedTree B Ω}
    (hd : d.IsBranchless) :
    (DecoratedTree.node z [(γ, d), (δ, e)]).HasBranchingPoint ∧
      (DecoratedTree.node z [(γ, d), (δ, e)]).terminalBranchCount = 1 + e.terminalBranchCount ∧
      (DecoratedTree.node z [(γ, d), (δ, e)]).terminalEdgeSum = (1 + d.edgeCount) +
        (if e.hasBranchingBool then e.terminalEdgeSum else 1 + e.edgeCount) := by
  refine ⟨by rw [DecoratedTree.hasBranchingPoint_node_iff]; exact Or.inl (by simp), ?_, ?_⟩
  · rw [DecoratedTree.terminalBranchCount_node_of_two_le z (by simp)]
    simp [DecoratedTree.terminalBranchCount_of_isBranchless hd]
  · rw [DecoratedTree.terminalEdgeSum_node_of_two_le z (by simp)]
    simp [DecoratedTree.isBranchless_iff_hasBranchingBool_eq_false.mp hd]

private lemma terminalBranchCount_step_of_zero_aux {T : DecoratedTree B Ω} {p : List ℕ}
    {x y : B} {α₁ α₂ β : Ω} {c₁ c₂ c' : DecoratedTree B Ω} {rest : List (Ω × DecoratedTree B Ω)}
    (hSub : T.subtreeAt p = some (.node x ((α₁, c₁) :: (α₂, c₂) :: rest)))
    (hc' : c'.terminalBranchCount + 1 = c₁.terminalBranchCount + c₂.terminalBranchCount) :
    let T' := (T.trunkAt p).replaceAt p (.node y ((β, c') :: rest))
    T'.terminalBranchCount = T.terminalBranchCount - 1 ∧
      T'.terminalBranchCount < T.terminalBranchCount := by
  intro T'
  have hp : T.ValidPos p := (T.validPos_iff_exists_subtreeAt p).mpr ⟨_, hSub⟩
  have hT' : T' = T.replaceAt p (.node y ((β, c') :: rest)) :=
    DecoratedTree.trunkAt_replaceAt_eq _ hp
  have hS : (DecoratedTree.node x ((α₁, c₁) :: (α₂, c₂) :: rest)).terminalBranchCount =
      c₁.terminalBranchCount + c₂.terminalBranchCount +
        (rest.map fun w ↦ w.2.terminalBranchCount).sum := by
    rw [DecoratedTree.terminalBranchCount_node_of_two_le x (by simp)]; simp [add_assoc]
  have hU : (DecoratedTree.node y ((β, c') :: rest)).terminalBranchCount + 1 =
      (DecoratedTree.node x ((α₁, c₁) :: (α₂, c₂) :: rest)).terminalBranchCount := by
    rw [terminalBranchCount_of_node_cons, hS]; omega
  have hbal := DecoratedTree.terminalBranchCount_replaceAt (.node y ((β, c') :: rest)) hSub
  rw [← hT'] at hbal; omega

private lemma step_of_pos_aux {T : DecoratedTree B Ω} {p : List ℕ}
    {x y : B} {α₁ α₂ β : Ω} {c₁ c₂ c' : DecoratedTree B Ω} {rest : List (Ω × DecoratedTree B Ω)}
    (hSub : T.subtreeAt p = some (.node x ((α₁, c₁) :: (α₂, c₂) :: rest)))
    (hc'B : c'.HasBranchingPoint)
    (hc'N : c'.terminalBranchCount = c₁.terminalBranchCount + c₂.terminalBranchCount)
    (hc'D : c'.terminalEdgeSum + 1 =
      (if c₁.hasBranchingBool then c₁.terminalEdgeSum else 1 + c₁.edgeCount) +
        (if c₂.hasBranchingBool then c₂.terminalEdgeSum else 1 + c₂.edgeCount)) :
    let T' := (T.trunkAt p).replaceAt p (.node y ((β, c') :: rest))
    T'.HasBranchingPoint ∧ T'.terminalBranchCount = T.terminalBranchCount ∧
      T'.terminalEdgeSum = T.terminalEdgeSum - 1 ∧ T'.terminalEdgeSum < T.terminalEdgeSum := by
  intro T'
  have hp : T.ValidPos p := (T.validPos_iff_exists_subtreeAt p).mpr ⟨_, hSub⟩
  have hT' : T' = T.replaceAt p (.node y ((β, c') :: rest)) :=
    DecoratedTree.trunkAt_replaceAt_eq _ hp
  have hUB : (DecoratedTree.node y ((β, c') :: rest)).HasBranchingPoint := by
    rw [DecoratedTree.hasBranchingPoint_node_iff]; exact Or.inr ⟨(β, c'), List.mem_cons_self, hc'B⟩
  have hSB : (DecoratedTree.node x ((α₁, c₁) :: (α₂, c₂) :: rest)).HasBranchingPoint := by
    rw [DecoratedTree.hasBranchingPoint_node_iff]; exact Or.inl (by simp)
  have hT'B : T'.HasBranchingPoint := by
    rw [hT']
    exact DecoratedTree.hasBranchingPoint_of_subtreeAt
      (T.subtreeAt_replaceAt_self (.node y ((β, c') :: rest)) hp) hUB
  have hSN : (DecoratedTree.node x ((α₁, c₁) :: (α₂, c₂) :: rest)).terminalBranchCount =
      c₁.terminalBranchCount + c₂.terminalBranchCount +
        (rest.map fun w ↦ w.2.terminalBranchCount).sum := by
    rw [DecoratedTree.terminalBranchCount_node_of_two_le x (by simp)]; simp [add_assoc]
  have hUN : (DecoratedTree.node y ((β, c') :: rest)).terminalBranchCount =
      (DecoratedTree.node x ((α₁, c₁) :: (α₂, c₂) :: rest)).terminalBranchCount := by
    rw [terminalBranchCount_of_node_cons, hSN, hc'N]
  have hNbal := DecoratedTree.terminalBranchCount_replaceAt (.node y ((β, c') :: rest)) hSub
  rw [← hT'] at hNbal
  have hSD : (DecoratedTree.node x ((α₁, c₁) :: (α₂, c₂) :: rest)).terminalEdgeSum =
      (if c₁.hasBranchingBool then c₁.terminalEdgeSum else 1 + c₁.edgeCount) +
        (if c₂.hasBranchingBool then c₂.terminalEdgeSum else 1 + c₂.edgeCount) +
        (rest.map fun w ↦
          if w.2.hasBranchingBool then w.2.terminalEdgeSum else 1 + w.2.edgeCount).sum := by
    rw [DecoratedTree.terminalEdgeSum_node_of_two_le x (by simp)]; simp [add_assoc]
  have hUD : (DecoratedTree.node y ((β, c') :: rest)).terminalEdgeSum + 1 =
      (DecoratedTree.node x ((α₁, c₁) :: (α₂, c₂) :: rest)).terminalEdgeSum := by
    rw [terminalEdgeSum_of_node_cons_hasBranching y β hc'B rest, hSD]; omega
  have hDbal := DecoratedTree.terminalEdgeSum_replaceAt_of_hasBranchingPoint
    (.node y ((β, c') :: rest)) hSub hSB hUB
  rw [← hT'] at hDbal
  exact ⟨hT'B, by omega, by omega, by omega⟩

end TreeStepHelpers

section StepInvariants

variable {A B Ω : Type*} [CommSemiring A] [Semiring B] [Algebra A B]
variable (τ : Ω → Aˣ) {T : DecoratedTree B Ω} {p : List ℕ} {x : B} {α₁ α₂ : Ω}
  {c₁ c₂ : DecoratedTree B Ω} {rest : List (Ω × DecoratedTree B Ω)}

/-- Replacing at `p` in `T.trunkAt p` by `rewriteBranchPairLeft` preserves `edgeCount`. -/
theorem edgeCount_stepLeft
    (hSub : T.subtreeAt p = some (.node x ((α₁, c₁) :: (α₂, c₂) :: rest))) :
    ((T.trunkAt p).replaceAt p (rewriteBranchPairLeft τ x α₁ c₁ α₂ c₂ rest)).edgeCount =
      T.edgeCount :=
  edgeCount_trunkAt_replaceAt _ hSub (edgeCount_rewriteBranchPairLeft τ x α₁ c₁ α₂ c₂ rest)

/-- Replacing at `p` in `T.trunkAt p` by `rewriteBranchPairRight` preserves `edgeCount`. -/
theorem edgeCount_stepRight
    (hSub : T.subtreeAt p = some (.node x ((α₁, c₁) :: (α₂, c₂) :: rest))) :
    ((T.trunkAt p).replaceAt p (rewriteBranchPairRight τ x α₁ c₁ α₂ c₂ rest)).edgeCount =
      T.edgeCount :=
  edgeCount_trunkAt_replaceAt _ hSub (edgeCount_rewriteBranchPairRight τ x α₁ c₁ α₂ c₂ rest)

private lemma stepLeft_of_pos_bundle
    (hSub : T.subtreeAt p = some (.node x ((α₁, c₁) :: (α₂, c₂) :: rest)))
    (hc₁ : c₁.IsBranchless) (hc₁_pos : 0 < c₁.edgeCount) :
    let T₁ := (T.trunkAt p).replaceAt p (rewriteBranchPairLeft τ x α₁ c₁ α₂ c₂ rest)
    T₁.HasBranchingPoint ∧ T₁.terminalBranchCount = T.terminalBranchCount ∧
      T₁.terminalEdgeSum = T.terminalEdgeSum - 1 ∧ T₁.terminalEdgeSum < T.terminalEdgeSum := by
  obtain ⟨β, d, hbr, hd, hc₁E, hc₁N⟩ :=
    exists_singleton_branch_of_isBranchless_of_pos hc₁ hc₁_pos
  obtain ⟨hB, hN, hD⟩ := two_branch_invariants ((↑(τ α₂)⁻¹ : A) • c₁.label) β α₂ (e := c₂) hd
  rw [rewriteBranchPairLeft_def, hbr, List.singleton_append]
  refine step_of_pos_aux hSub hB (by rw [hN, hc₁N]) ?_
  rw [hD, DecoratedTree.isBranchless_iff_hasBranchingBool_eq_false.mp hc₁]; simp [hc₁E]; omega

private lemma stepRight_of_pos_bundle
    (hSub : T.subtreeAt p = some (.node x ((α₁, c₁) :: (α₂, c₂) :: rest)))
    (hc₂ : c₂.IsBranchless) (hc₂_pos : 0 < c₂.edgeCount) :
    let T₂ := (T.trunkAt p).replaceAt p (rewriteBranchPairRight τ x α₁ c₁ α₂ c₂ rest)
    T₂.HasBranchingPoint ∧ T₂.terminalBranchCount = T.terminalBranchCount ∧
      T₂.terminalEdgeSum = T.terminalEdgeSum - 1 ∧ T₂.terminalEdgeSum < T.terminalEdgeSum := by
  obtain ⟨β, d, hbr, hd, hc₂E, hc₂N⟩ :=
    exists_singleton_branch_of_isBranchless_of_pos hc₂ hc₂_pos
  have hc'B : (DecoratedTree.node ((↑(τ α₁)⁻¹ : A) • c₂.label)
      ([(α₁, c₁)] ++ c₂.branches)).HasBranchingPoint := by
    rw [hbr, DecoratedTree.hasBranchingPoint_node_iff]; exact Or.inl (by simp)
  rw [rewriteBranchPairRight_def]
  refine step_of_pos_aux hSub hc'B ?_ ?_
  · rw [hbr, List.singleton_append, DecoratedTree.terminalBranchCount_node_of_two_le _ (by simp),
      List.map_cons, List.map_singleton, List.sum_cons, List.sum_singleton,
      DecoratedTree.terminalBranchCount_of_isBranchless hd, hc₂N]
  · rw [hbr, List.singleton_append, DecoratedTree.terminalEdgeSum_node_of_two_le _ (by simp),
      List.map_cons, List.map_singleton, List.sum_cons, List.sum_singleton,
      DecoratedTree.isBranchless_iff_hasBranchingBool_eq_false.mp hc₂,
      DecoratedTree.isBranchless_iff_hasBranchingBool_eq_false.mp hd]
    simp [hc₂E]; omega

/-- Case `(a)` for `rewriteBranchPairLeft`: `c₁.edgeCount = 0` decreases `terminalBranchCount`
by `1`. -/
theorem terminalBranchCount_stepLeft_of_zero
    (hSub : T.subtreeAt p = some (.node x ((α₁, c₁) :: (α₂, c₂) :: rest)))
    (hc₁ : c₁.edgeCount = 0) :
    let T₁ := (T.trunkAt p).replaceAt p (rewriteBranchPairLeft τ x α₁ c₁ α₂ c₂ rest)
    T₁.terminalBranchCount = T.terminalBranchCount - 1 ∧
      T₁.terminalBranchCount < T.terminalBranchCount := by
  have hbr : c₁.branches = [] := by rcases c₁ with ⟨b, _ | _⟩ <;> simp_all
  have hc₁N : c₁.terminalBranchCount = 1 := by
    rw [← c₁.node_label_branches, hbr, ← DecoratedTree.single_def,
      DecoratedTree.terminalBranchCount_single]
  rw [rewriteBranchPairLeft_def, hbr, List.nil_append]
  refine terminalBranchCount_step_of_zero_aux hSub ?_
  rw [DecoratedTree.terminalBranchCount_node_singleton, hc₁N]; omega

/-- Case `(b)` for `rewriteBranchPairLeft`: `c₁` branchless and `0 < c₁.edgeCount` retains a
branching point. -/
theorem hasBranchingPoint_stepLeft_of_pos
    (hSub : T.subtreeAt p = some (.node x ((α₁, c₁) :: (α₂, c₂) :: rest)))
    (hc₁ : c₁.IsBranchless) (hc₁_pos : 0 < c₁.edgeCount) :
    ((T.trunkAt p).replaceAt p (rewriteBranchPairLeft τ x α₁ c₁ α₂ c₂ rest)).HasBranchingPoint :=
  (stepLeft_of_pos_bundle τ hSub hc₁ hc₁_pos).1

/-- Case `(b)` for `rewriteBranchPairLeft`: `c₁` branchless and `0 < c₁.edgeCount` preserves
`terminalBranchCount`. -/
theorem terminalBranchCount_stepLeft_of_pos
    (hSub : T.subtreeAt p = some (.node x ((α₁, c₁) :: (α₂, c₂) :: rest)))
    (hc₁ : c₁.IsBranchless) (hc₁_pos : 0 < c₁.edgeCount) :
    ((T.trunkAt p).replaceAt p
      (rewriteBranchPairLeft τ x α₁ c₁ α₂ c₂ rest)).terminalBranchCount = T.terminalBranchCount :=
  (stepLeft_of_pos_bundle τ hSub hc₁ hc₁_pos).2.1

/-- Case `(b)` for `rewriteBranchPairLeft`: `c₁` branchless and `0 < c₁.edgeCount` decreases
`terminalEdgeSum` by `1`. -/
theorem terminalEdgeSum_stepLeft_of_pos
    (hSub : T.subtreeAt p = some (.node x ((α₁, c₁) :: (α₂, c₂) :: rest)))
    (hc₁ : c₁.IsBranchless) (hc₁_pos : 0 < c₁.edgeCount) :
    let T₁ := (T.trunkAt p).replaceAt p (rewriteBranchPairLeft τ x α₁ c₁ α₂ c₂ rest)
    T₁.terminalEdgeSum = T.terminalEdgeSum - 1 ∧ T₁.terminalEdgeSum < T.terminalEdgeSum :=
  (stepLeft_of_pos_bundle τ hSub hc₁ hc₁_pos).2.2

/-- Case `(a)` for `rewriteBranchPairRight`: `c₂.edgeCount = 0` decreases `terminalBranchCount`
by `1`. -/
theorem terminalBranchCount_stepRight_of_zero
    (hSub : T.subtreeAt p = some (.node x ((α₁, c₁) :: (α₂, c₂) :: rest)))
    (hc₂ : c₂.edgeCount = 0) :
    let T₂ := (T.trunkAt p).replaceAt p (rewriteBranchPairRight τ x α₁ c₁ α₂ c₂ rest)
    T₂.terminalBranchCount = T.terminalBranchCount - 1 ∧
      T₂.terminalBranchCount < T.terminalBranchCount := by
  have hbr : c₂.branches = [] := by rcases c₂ with ⟨b, _ | _⟩ <;> simp_all
  have hc₂N : c₂.terminalBranchCount = 1 := by
    rw [← c₂.node_label_branches, hbr, ← DecoratedTree.single_def,
      DecoratedTree.terminalBranchCount_single]
  rw [rewriteBranchPairRight_def, hbr, List.append_nil]
  refine terminalBranchCount_step_of_zero_aux hSub ?_
  rw [DecoratedTree.terminalBranchCount_node_singleton, hc₂N]

/-- Case `(b)` for `rewriteBranchPairRight`: `c₂` branchless and `0 < c₂.edgeCount` retains a
branching point. -/
theorem hasBranchingPoint_stepRight_of_pos
    (hSub : T.subtreeAt p = some (.node x ((α₁, c₁) :: (α₂, c₂) :: rest)))
    (hc₂ : c₂.IsBranchless) (hc₂_pos : 0 < c₂.edgeCount) :
    ((T.trunkAt p).replaceAt p
      (rewriteBranchPairRight τ x α₁ c₁ α₂ c₂ rest)).HasBranchingPoint :=
  (stepRight_of_pos_bundle τ hSub hc₂ hc₂_pos).1

/-- Case `(b)` for `rewriteBranchPairRight`: `c₂` branchless and `0 < c₂.edgeCount` preserves
`terminalBranchCount`. -/
theorem terminalBranchCount_stepRight_of_pos
    (hSub : T.subtreeAt p = some (.node x ((α₁, c₁) :: (α₂, c₂) :: rest)))
    (hc₂ : c₂.IsBranchless) (hc₂_pos : 0 < c₂.edgeCount) :
    ((T.trunkAt p).replaceAt p
      (rewriteBranchPairRight τ x α₁ c₁ α₂ c₂ rest)).terminalBranchCount = T.terminalBranchCount :=
  (stepRight_of_pos_bundle τ hSub hc₂ hc₂_pos).2.1

/-- Case `(b)` for `rewriteBranchPairRight`: `c₂` branchless and `0 < c₂.edgeCount` decreases
`terminalEdgeSum` by `1`. -/
theorem terminalEdgeSum_stepRight_of_pos
    (hSub : T.subtreeAt p = some (.node x ((α₁, c₁) :: (α₂, c₂) :: rest)))
    (hc₂ : c₂.IsBranchless) (hc₂_pos : 0 < c₂.edgeCount) :
    let T₂ := (T.trunkAt p).replaceAt p (rewriteBranchPairRight τ x α₁ c₁ α₂ c₂ rest)
    T₂.terminalEdgeSum = T.terminalEdgeSum - 1 ∧ T₂.terminalEdgeSum < T.terminalEdgeSum :=
  (stepRight_of_pos_bundle τ hSub hc₂ hc₂_pos).2.2

/-- Combined lexicographic decrease in `(N(T), D(T))` for `rewriteBranchPairLeft`. -/
theorem invariant_lt_stepLeft
    (hSub : T.subtreeAt p = some (.node x ((α₁, c₁) :: (α₂, c₂) :: rest)))
    (hc₁ : c₁.IsBranchless) :
    let T₁ := (T.trunkAt p).replaceAt p (rewriteBranchPairLeft τ x α₁ c₁ α₂ c₂ rest)
    T₁.terminalBranchCount < T.terminalBranchCount ∨
      (T₁.terminalBranchCount = T.terminalBranchCount ∧
        T₁.terminalEdgeSum < T.terminalEdgeSum) := by
  by_cases h0 : c₁.edgeCount = 0
  · exact Or.inl (terminalBranchCount_stepLeft_of_zero τ hSub h0).2
  · exact Or.inr ⟨terminalBranchCount_stepLeft_of_pos τ hSub hc₁ (Nat.pos_of_ne_zero h0),
      (terminalEdgeSum_stepLeft_of_pos τ hSub hc₁ (Nat.pos_of_ne_zero h0)).2⟩

/-- Combined lexicographic decrease in `(N(T), D(T))` for `rewriteBranchPairRight`. -/
theorem invariant_lt_stepRight
    (hSub : T.subtreeAt p = some (.node x ((α₁, c₁) :: (α₂, c₂) :: rest)))
    (hc₂ : c₂.IsBranchless) :
    let T₂ := (T.trunkAt p).replaceAt p (rewriteBranchPairRight τ x α₁ c₁ α₂ c₂ rest)
    T₂.terminalBranchCount < T.terminalBranchCount ∨
      (T₂.terminalBranchCount = T.terminalBranchCount ∧
        T₂.terminalEdgeSum < T.terminalEdgeSum) := by
  by_cases h0 : c₂.edgeCount = 0
  · exact Or.inl (terminalBranchCount_stepRight_of_zero τ hSub h0).2
  · exact Or.inr ⟨terminalBranchCount_stepRight_of_pos τ hSub hc₂ (Nat.pos_of_ne_zero h0),
      (terminalEdgeSum_stepRight_of_pos τ hSub hc₂ (Nat.pos_of_ne_zero h0)).2⟩

end StepInvariants

/-! ### 3. Case-1 strict-inequality counterexample and sharp repair for Theorem 4 -/

section Theorem4StrictInequalityErratum

/-- Case-1 disproof of the strict-inequality typo `$D(T) < E(F_0)$` in the proof of Theorem 4
(`arXiv:2301.08308v1`, `main.tex` line 553): for the branching wye tree
`T = wyeTree (0 : ℕ) 0 0 () ()`, we have `T.HasBranchingPoint` and `D(T) = 2 = E(T)`, refuting
`D(T) < E(T)` (even for the initial singleton forest `F₀ = {T}`, where `E(F₀) = E(T)`). -/
theorem not_forall_terminalEdgeSum_lt_edgeCount :
    ¬ ∀ (T : DecoratedTree ℕ Unit), T.HasBranchingPoint → T.terminalEdgeSum < T.edgeCount := by
  intro h
  have hB : (wyeTree (0 : ℕ) 0 0 () ()).HasBranchingPoint := by
    simp [wyeTree_def, DecoratedTree.hasBranchingPoint_node_iff]
  have hlt := h (wyeTree (0 : ℕ) 0 0 () ()) hB
  have hD : (wyeTree (0 : ℕ) 0 0 () ()).terminalEdgeSum = 2 := by
    simp [wyeTree_def, DecoratedTree.single_def]
  have hE : (wyeTree (0 : ℕ) 0 0 () ()).edgeCount = 2 := by
    simp [wyeTree_def, DecoratedTree.single_def]
  omega

/-- Sharp non-strict bound `D(T) ≤ E(T)` (repairing the strict-inequality typo `$D(T) < E(F_0)$`
in `main.tex` line 553) alongside equality realization `D(T) = 2 = E(T)` on the branching wye
witness `wyeTree (0 : ℕ) 0 0 () ()`. -/
theorem terminalEdgeSum_le_edgeCount_of_wyeTree_witness :
    (∀ (T : DecoratedTree ℕ Unit), T.terminalEdgeSum ≤ T.edgeCount) ∧
      let T : DecoratedTree ℕ Unit := wyeTree (0 : ℕ) 0 0 () ()
      T.HasBranchingPoint ∧ T.terminalEdgeSum = 2 ∧ T.edgeCount = 2 := by
  refine ⟨DecoratedTree.terminalEdgeSum_le_edgeCount, ?_⟩
  simp [wyeTree_def, DecoratedTree.hasBranchingPoint_node_iff, DecoratedTree.single_def]

end Theorem4StrictInequalityErratum

end Papers.arxiv_2301_08308
