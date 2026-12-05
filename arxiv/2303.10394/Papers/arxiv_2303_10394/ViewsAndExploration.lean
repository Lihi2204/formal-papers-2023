module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Pelc, "Explorable families of
   graphs", arXiv:2303.10394, https://arxiv.org/abs/2303.10394. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10394.CanonEnum

import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Dedup

/-!
# Truncated Views, Mobile-Agent Execution, and Bounded-Size Exploration (`arXiv:2303.10394`)

Core semantic definitions and foundational lemmas for Andrzej Pelc,
*"Explorable families of graphs"* (`arXiv:2303.10394`, Sections 1–2):

* Port-coded walks (`followWalk`), non-backtracking walks (`IsNonBacktracking`), walk reduction
  (`reduceWalk`), and the Yamashita–Kameda truncated view `truncatedView N v k` ($\cV(v, G, k)$),
  including equivalence with all-walks views (`truncatedView_eq_iff_allWalksView_eq`) and
  invariance along `Cslib.Distributed.LocalGraph.PortCovering` and `PortIso`.
* Deterministic mobile-agent execution (`History`, `ExplorationAlg`, `runState`), graph and
  family explorability (`ExploresGraph`, `ExploresFamily`, `IsExplorable`), and the
  Yamashita–Kameda view-indistinguishability lemma (`runState_eq_of_truncatedView_eq`).
* Stateful agent machines (`AgentMachine`) and a constructive bounded-depth DFS exploration
  procedure `boundedSizeExplore M` ($R(M)$) exploring every connected graph of size `≤ M`,
  yielding `isExplorable_of_finite`.
-/

public section

namespace Papers.arxiv_2303_10394

open Cslib.Distributed.LocalGraph

/-! ### Port-coded walks, walk reduction, and truncated views -/

section TruncatedViews

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

/-- Follow a port-coded walk (list of `(exitPort, entryPort)` pairs) from vertex `u`, returning
the destination vertex if every outgoing port is in range and every entry port matches. -/
def followWalk (N : PortNumbering G) : V → List (ℕ × ℕ) → Option V
  | u, [] => some u
  | u, (p, q) :: rest =>
    if hp : p < G.degree u then
      if (entryPort N u ⟨p, hp⟩).val = q then
        followWalk N (stepVertex N u ⟨p, hp⟩) rest
      else none
    else none

/-- Following the empty walk returns the starting vertex. -/
@[simp]
theorem followWalk_nil (N : PortNumbering G) (u : V) : followWalk N u [] = some u := by
  rfl

/-- Following a nonempty port-coded walk `(p, q) :: rest`. -/
theorem followWalk_cons (N : PortNumbering G) (u : V) (p q : ℕ) (rest : List (ℕ × ℕ)) :
    followWalk N u ((p, q) :: rest) =
      if hp : p < G.degree u then
        if (entryPort N u ⟨p, hp⟩).val = q then
          followWalk N (stepVertex N u ⟨p, hp⟩) rest
        else none
      else none := by
  rfl

/-- Following a single-step walk `(p, q)`. -/
theorem followWalk_singleton_iff (N : PortNumbering G) (u x : V) (p q : ℕ) :
    followWalk N u [(p, q)] = some x ↔
      ∃ hp : p < G.degree u, (entryPort N u ⟨p, hp⟩).val = q ∧ stepVertex N u ⟨p, hp⟩ = x := by
  dsimp only [followWalk]
  split_ifs with hp hq
  · simp only [Option.some.injEq]
    exact ⟨fun h => ⟨hp, hq, h⟩, fun ⟨_, _, h⟩ => h⟩
  · simp only [false_iff]
    rintro ⟨_, hq', _⟩
    exact hq hq'
  · simp only [false_iff]
    rintro ⟨hp', _, _⟩
    exact hp hp'

/-- Following concatenated walks composes via `Option.bind`. -/
theorem followWalk_append (N : PortNumbering G) (u : V) (w₁ w₂ : List (ℕ × ℕ)) :
    followWalk N u (w₁ ++ w₂) = (followWalk N u w₁).bind (fun x => followWalk N x w₂) := by
  induction w₁ generalizing u with
  | nil => rfl
  | cons s rest ih =>
    rcases s with ⟨p, q⟩
    dsimp only [List.cons_append, followWalk]
    split_ifs <;> simp only [Option.bind_none, ih]

/-- Following a walk extended by one step `(p, q)` at the end. -/
theorem followWalk_concat_iff (N : PortNumbering G) (u x : V) (w : List (ℕ × ℕ)) (p q : ℕ) :
    followWalk N u (w ++ [(p, q)]) = some x ↔
      ∃ y, followWalk N u w = some y ∧
        ∃ hp : p < G.degree y, (entryPort N y ⟨p, hp⟩).val = q ∧ stepVertex N y ⟨p, hp⟩ = x := by
  rw [followWalk_append, Option.bind_eq_some_iff]
  simp only [followWalk_singleton_iff]

/-- A port-coded walk is non-backtracking if no step exits via the port by which the previous
step entered (`main.tex:220-221`). -/
@[expose] def IsNonBacktracking : List (ℕ × ℕ) → Prop
  | [] => True
  | [_] => True
  | (_, q) :: (p', q') :: rest => p' ≠ q ∧ IsNonBacktracking ((p', q') :: rest)

/-- Decidability of `IsNonBacktracking`. -/
instance instDecidablePredIsNonBacktracking : DecidablePred IsNonBacktracking
  | [] => isTrue trivial
  | [_] => isTrue trivial
  | (_, q) :: (p', q') :: rest =>
    let _ := instDecidablePredIsNonBacktracking ((p', q') :: rest)
    inferInstanceAs (Decidable (p' ≠ q ∧ IsNonBacktracking ((p', q') :: rest)))

/-- The empty walk is non-backtracking. -/
@[simp]
theorem isNonBacktracking_nil : IsNonBacktracking [] := trivial

/-- Every length-1 walk is non-backtracking. -/
@[simp]
theorem isNonBacktracking_singleton (s : ℕ × ℕ) : IsNonBacktracking [s] := trivial

/-- Prefix of a non-backtracking walk is non-backtracking. -/
theorem isNonBacktracking_of_append_left {w₁ w₂ : List (ℕ × ℕ)}
    (h : IsNonBacktracking (w₁ ++ w₂)) : IsNonBacktracking w₁ := by
  induction w₁ with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil => trivial
    | cons b t' =>
      rcases a with ⟨p, q⟩
      rcases b with ⟨p', q'⟩
      exact ⟨h.1, ih h.2⟩

/-- Appending a step `(p, q)` to a non-backtracking walk preserves `IsNonBacktracking` iff `p`
differs from the previous entry port (if any). -/
theorem isNonBacktracking_concat_iff (w : List (ℕ × ℕ)) (p q : ℕ) :
    IsNonBacktracking (w ++ [(p, q)]) ↔
      IsNonBacktracking w ∧ ∀ s, w.getLast? = some s → p ≠ s.2 := by
  induction w with
  | nil => simp [IsNonBacktracking]
  | cons a t ih =>
    cases t with
    | nil =>
      rcases a with ⟨p₀, q₀⟩
      simp [IsNonBacktracking]
    | cons b t' =>
      rcases a with ⟨p₀, q₀⟩
      rcases b with ⟨p₁, q₁⟩
      change (p₁ ≠ q₀ ∧ IsNonBacktracking (((p₁, q₁) :: t') ++ [(p, q)])) ↔
        (p₁ ≠ q₀ ∧ IsNonBacktracking ((p₁, q₁) :: t')) ∧ _
      have hlast : ((p₀, q₀) :: (p₁, q₁) :: t').getLast? = ((p₁, q₁) :: t').getLast? := rfl
      rw [hlast, ih]
      tauto

/-- Push one step onto a reversed non-backtracking stack, canceling an immediate backtrack
`(p, q)` followed by `(q, p)`. -/
def pushReduce (stk : List (ℕ × ℕ)) (s : ℕ × ℕ) : List (ℕ × ℕ) :=
  match stk with
  | (p, q) :: rest => if s.1 = q ∧ s.2 = p then rest else s :: (p, q) :: rest
  | [] => [s]

/-- Reduce a port-coded walk by canceling all immediate backtracks. -/
def reduceWalk (w : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (w.foldl pushReduce []).reverse

private theorem reduceWalk_spec (N : PortNumbering G) (u : V) (w : List (ℕ × ℕ)) :
    ∀ x, followWalk N u w = some x →
      followWalk N u (reduceWalk w) = some x ∧
      (reduceWalk w).length ≤ w.length ∧
      IsNonBacktracking (reduceWalk w) := by
  have haux : ∀ (w stk : List (ℕ × ℕ)) (x : V),
      followWalk N u stk.reverse = some x →
      IsNonBacktracking stk.reverse →
      ∀ y, followWalk N x w = some y →
        followWalk N u (w.foldl pushReduce stk).reverse = some y ∧
        (w.foldl pushReduce stk).length ≤ stk.length + w.length ∧
        IsNonBacktracking (w.foldl pushReduce stk).reverse := by
    intro w
    induction w with
    | nil =>
      intro stk x hx hnb y hy
      simp only [followWalk_nil, Option.some.injEq] at hy
      subst hy
      exact ⟨hx, by simp, hnb⟩
    | cons s rest ih =>
      intro stk x hx hnb y hy
      rcases s with ⟨p, q⟩
      have hstep : ∃ hp : p < G.degree x, (entryPort N x ⟨p, hp⟩).val = q ∧
          followWalk N (stepVertex N x ⟨p, hp⟩) rest = some y := by
        dsimp only [followWalk] at hy
        split_ifs at hy with hp hq
        · exact ⟨hp, hq, hy⟩
      obtain ⟨hp, hq, hrest⟩ := hstep
      dsimp only [List.foldl]
      cases stk with
      | nil =>
        have h1 : followWalk N u [(p, q)] = some (stepVertex N x ⟨p, hp⟩) := by
          simp only [List.reverse_nil, followWalk_nil, Option.some.injEq] at hx
          subst hx
          exact (followWalk_singleton_iff N u _ p q).2 ⟨hp, hq, rfl⟩
        obtain ⟨hf, hl, hnb'⟩ := ih [(p, q)] (stepVertex N x ⟨p, hp⟩) h1 trivial y hrest
        dsimp only [pushReduce]
        exact ⟨hf, by simp at hl ⊢; omega, hnb'⟩
      | cons top stk' =>
        rcases top with ⟨p₀, q₀⟩
        dsimp only [pushReduce]
        split_ifs with hcancel
        · rcases hcancel with ⟨hp_eq, hq_eq⟩
          have hrev : ((p₀, q₀) :: stk').reverse = stk'.reverse ++ [(p₀, q₀)] :=
            List.reverse_cons
          rw [hrev, followWalk_concat_iff] at hx
          rcases hx with ⟨z, hz, hp₀, hq₀, hzx⟩
          have hback : stepVertex N x ⟨p, hp⟩ = z := by
            subst hzx
            have hfin : (⟨p, hp⟩ : Fin (G.degree (stepVertex N z ⟨p₀, hp₀⟩))) =
                entryPort N z ⟨p₀, hp₀⟩ := Fin.ext (hp_eq.trans hq₀.symm)
            rw [hfin, stepVertex_entryPort]
          rw [hback] at hrest
          have hnb' : IsNonBacktracking stk'.reverse :=
            isNonBacktracking_of_append_left (hrev ▸ hnb)
          obtain ⟨hf, hl, hnb''⟩ := ih stk' z hz hnb' y hrest
          exact ⟨hf, by simp at hl ⊢; omega, hnb''⟩
        · have hrev : ((p₀, q₀) :: stk').reverse = stk'.reverse ++ [(p₀, q₀)] :=
            List.reverse_cons
          have hne : p ≠ q₀ := by
            intro hpq
            apply hcancel
            refine ⟨hpq, ?_⟩
            rw [hrev, followWalk_concat_iff] at hx
            rcases hx with ⟨z, _, hp₀, hq₀, hzx⟩
            subst hzx
            have hfin : (⟨p, hp⟩ : Fin (G.degree (stepVertex N z ⟨p₀, hp₀⟩))) =
                entryPort N z ⟨p₀, hp₀⟩ := Fin.ext (hpq.trans hq₀.symm)
            have hret := entryPort_entryPort_val N z ⟨p₀, hp₀⟩
            rw [← hfin] at hret
            exact hq.symm.trans hret
          have h1 : followWalk N u ((p, q) :: (p₀, q₀) :: stk').reverse =
              some (stepVertex N x ⟨p, hp⟩) := by
            rw [List.reverse_cons, followWalk_concat_iff]
            exact ⟨x, hx, hp, hq, rfl⟩
          have hnb1 : IsNonBacktracking ((p, q) :: (p₀, q₀) :: stk').reverse := by
            rw [List.reverse_cons, isNonBacktracking_concat_iff]
            refine ⟨hnb, fun s hs => ?_⟩
            rw [hrev, List.getLast?_concat] at hs
            simp only [Option.some.injEq] at hs
            subst hs
            exact hne
          obtain ⟨hf, hl, hnb'⟩ := ih ((p, q) :: (p₀, q₀) :: stk') (stepVertex N x ⟨p, hp⟩)
            h1 hnb1 y hrest
          exact ⟨hf, by simp at hl ⊢; omega, hnb'⟩
  intro x hx
  obtain ⟨hf, hl, hnb⟩ := haux w [] u rfl trivial x hx
  exact ⟨hf,
    by simpa only [reduceWalk, List.length_reverse, List.length_nil, Nat.zero_add] using hl, hnb⟩

private theorem exists_concat_of_getLast?_eq_some {α : Type*} {l : List α} {a : α}
    (h : l.getLast? = some a) : ∃ pref : List α, l = pref ++ [a] := by
  induction l using List.reverseRecOn with
  | nil => simp at h
  | append_singleton pref b _ =>
    rw [List.getLast?_concat, Option.some.injEq] at h
    exact ⟨pref, h ▸ rfl⟩

/-- The truncated view $\cV(v, G, k)$ of depth `k` from vertex `v` in `(G, N)`: the prefix-closed
tree of all non-backtracking port-coded walks of length `≤ k` starting from `v`
(following the Yamashita–Kameda equivalence cited in `main.tex:189-192`). -/
def truncatedView (N : PortNumbering G) (v : V) (k : ℕ) : Set (List (ℕ × ℕ)) :=
  { w | w.length ≤ k ∧ IsNonBacktracking w ∧ (followWalk N v w).isSome }

/-- The all-walks truncated view of depth `k` from vertex `v` in `(G, N)`. -/
def allWalksView (N : PortNumbering G) (v : V) (k : ℕ) : Set (List (ℕ × ℕ)) :=
  { w | w.length ≤ k ∧ (followWalk N v w).isSome }

/-- Membership characterization for `truncatedView`. -/
theorem mem_truncatedView_iff (N : PortNumbering G) (v : V) (k : ℕ) (w : List (ℕ × ℕ)) :
    w ∈ truncatedView N v k ↔ w.length ≤ k ∧ IsNonBacktracking w ∧ (followWalk N v w).isSome :=
  Iff.rfl

/-- Membership characterization for `allWalksView`. -/
theorem mem_allWalksView_iff (N : PortNumbering G) (v : V) (k : ℕ) (w : List (ℕ × ℕ)) :
    w ∈ allWalksView N v k ↔ w.length ≤ k ∧ (followWalk N v w).isSome :=
  Iff.rfl

/-- `truncatedView` equality is downward closed in depth. -/
theorem truncatedView_eq_of_le {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [G₁.LocallyFinite] [G₂.LocallyFinite] {N₁ : PortNumbering G₁} {N₂ : PortNumbering G₂}
    {v₁ : V₁} {v₂ : V₂} {k k' : ℕ} (hle : k ≤ k')
    (h : truncatedView N₁ v₁ k' = truncatedView N₂ v₂ k') :
    truncatedView N₁ v₁ k = truncatedView N₂ v₂ k := by
  ext w
  simp only [mem_truncatedView_iff]
  constructor
  · rintro ⟨hl, hnb, hs⟩
    have h' : w ∈ truncatedView N₂ v₂ k' := h ▸ ⟨le_trans hl hle, hnb, hs⟩
    exact ⟨hl, h'.2.1, h'.2.2⟩
  · rintro ⟨hl, hnb, hs⟩
    have h' : w ∈ truncatedView N₁ v₁ k' := h.symm ▸ ⟨le_trans hl hle, hnb, hs⟩
    exact ⟨hl, h'.2.1, h'.2.2⟩

private theorem allWalks_of_truncatedView_eq {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [G₁.LocallyFinite] [G₂.LocallyFinite]
    {N₁ : PortNumbering G₁} {N₂ : PortNumbering G₂} {v₁ : V₁} {v₂ : V₂} {k : ℕ}
    (heq : truncatedView N₁ v₁ k = truncatedView N₂ v₂ k) (w : List (ℕ × ℕ))
    (hlen : w.length ≤ k) (hsome : (followWalk N₁ v₁ w).isSome) :
    (followWalk N₂ v₂ w).isSome := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w₀ s ih =>
    rcases s with ⟨p, q⟩
    obtain ⟨x₁, hx₁⟩ := Option.isSome_iff_exists.1 hsome
    rw [followWalk_concat_iff] at hx₁
    rcases hx₁ with ⟨y₁, hy₁, hp₁, hq₁, _⟩
    have hlen₀ : w₀.length ≤ k := by simp at hlen; omega
    have hy₂_some : (followWalk N₂ v₂ w₀).isSome :=
      ih hlen₀ (Option.isSome_iff_exists.2 ⟨y₁, hy₁⟩)
    obtain ⟨y₂, hy₂⟩ := Option.isSome_iff_exists.1 hy₂_some
    obtain ⟨hr₁, hrlen, hrnb⟩ := reduceWalk_spec N₁ v₁ w₀ y₁ hy₁
    obtain ⟨hr₂, _, _⟩ := reduceWalk_spec N₂ v₂ w₀ y₂ hy₂
    cases hlast : (reduceWalk w₀).getLast? with
    | none =>
      have hnb_ext : IsNonBacktracking (reduceWalk w₀ ++ [(p, q)]) := by
        rw [isNonBacktracking_concat_iff]
        exact ⟨hrnb, fun _ hs => by rw [hlast] at hs; cases hs⟩
      have hin₁ : reduceWalk w₀ ++ [(p, q)] ∈ truncatedView N₁ v₁ k := by
        refine ⟨by simp at hlen ⊢; omega, hnb_ext,
          Option.isSome_iff_exists.2 ⟨stepVertex N₁ y₁ ⟨p, hp₁⟩, ?_⟩⟩
        rw [followWalk_concat_iff]
        exact ⟨y₁, hr₁, hp₁, hq₁, rfl⟩
      have hin₂ : reduceWalk w₀ ++ [(p, q)] ∈ truncatedView N₂ v₂ k := heq ▸ hin₁
      obtain ⟨z₂, hz₂⟩ := Option.isSome_iff_exists.1 hin₂.2.2
      rw [followWalk_concat_iff] at hz₂
      rcases hz₂ with ⟨y₂', hy₂', hp₂, hq₂, _⟩
      have hy_eq : y₂' = y₂ := Option.some.inj (hy₂'.symm.trans hr₂)
      subst hy_eq
      refine Option.isSome_iff_exists.2 ⟨stepVertex N₂ y₂' ⟨p, hp₂⟩, ?_⟩
      rw [followWalk_concat_iff]
      exact ⟨y₂', hy₂, hp₂, hq₂, rfl⟩
    | some prev =>
      rcases prev with ⟨p₀, q₀⟩
      by_cases hpq : p = q₀
      · subst hpq
        obtain ⟨pref, hpref⟩ := exists_concat_of_getLast?_eq_some hlast
        rw [hpref, followWalk_concat_iff] at hr₁ hr₂
        rcases hr₁ with ⟨z₁, _, hp₀₁, hq₀₁, hz₁⟩
        rcases hr₂ with ⟨z₂, _, hp₀₂, hq₀₂, hz₂⟩
        subst hz₁ hz₂
        have hfin₁ : (⟨p, hp₁⟩ : Fin (G₁.degree (stepVertex N₁ z₁ ⟨p₀, hp₀₁⟩))) =
            entryPort N₁ z₁ ⟨p₀, hp₀₁⟩ := Fin.ext hq₀₁.symm
        have hq_eq : q = p₀ := by
          rw [← hq₁, hfin₁, entryPort_entryPort_val]
        have hp₂ : p < G₂.degree (stepVertex N₂ z₂ ⟨p₀, hp₀₂⟩) := by
          rw [← hq₀₂]
          exact (entryPort N₂ z₂ ⟨p₀, hp₀₂⟩).isLt
        have hfin₂ : (⟨p, hp₂⟩ : Fin (G₂.degree (stepVertex N₂ z₂ ⟨p₀, hp₀₂⟩))) =
            entryPort N₂ z₂ ⟨p₀, hp₀₂⟩ := Fin.ext hq₀₂.symm
        refine Option.isSome_iff_exists.2 ⟨stepVertex N₂ _ ⟨p, hp₂⟩, ?_⟩
        rw [followWalk_concat_iff]
        refine ⟨_, hy₂, hp₂, ?_, rfl⟩
        rw [hfin₂, entryPort_entryPort_val, hq_eq]
      · have hnb_ext : IsNonBacktracking (reduceWalk w₀ ++ [(p, q)]) := by
          rw [isNonBacktracking_concat_iff]
          refine ⟨hrnb, fun s hs => ?_⟩
          rw [hlast, Option.some.injEq] at hs
          subst hs
          exact hpq
        have hin₁ : reduceWalk w₀ ++ [(p, q)] ∈ truncatedView N₁ v₁ k := by
          refine ⟨by simp at hlen ⊢; omega, hnb_ext,
            Option.isSome_iff_exists.2 ⟨stepVertex N₁ y₁ ⟨p, hp₁⟩, ?_⟩⟩
          rw [followWalk_concat_iff]
          exact ⟨y₁, hr₁, hp₁, hq₁, rfl⟩
        have hin₂ : reduceWalk w₀ ++ [(p, q)] ∈ truncatedView N₂ v₂ k := heq ▸ hin₁
        obtain ⟨z₂, hz₂⟩ := Option.isSome_iff_exists.1 hin₂.2.2
        rw [followWalk_concat_iff] at hz₂
        rcases hz₂ with ⟨y₂', hy₂', hp₂, hq₂, _⟩
        have hy_eq : y₂' = y₂ := Option.some.inj (hy₂'.symm.trans hr₂)
        subst hy_eq
        refine Option.isSome_iff_exists.2 ⟨stepVertex N₂ y₂' ⟨p, hp₂⟩, ?_⟩
        rw [followWalk_concat_iff]
        exact ⟨y₂', hy₂, hp₂, hq₂, rfl⟩

/-- Equivalence between the non-backtracking truncated view and the all-walks truncated view
(Yamashita–Kameda [YK], `main.tex:190`). -/
theorem truncatedView_eq_iff_allWalksView_eq {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} [G₁.LocallyFinite] [G₂.LocallyFinite]
    {N₁ : PortNumbering G₁} {N₂ : PortNumbering G₂} {v₁ : V₁} {v₂ : V₂} {k : ℕ} :
    truncatedView N₁ v₁ k = truncatedView N₂ v₂ k ↔
      allWalksView N₁ v₁ k = allWalksView N₂ v₂ k := by
  constructor
  · intro htv
    ext w
    simp only [mem_allWalksView_iff]
    exact ⟨fun ⟨hl, hs⟩ => ⟨hl, allWalks_of_truncatedView_eq htv w hl hs⟩,
      fun ⟨hl, hs⟩ => ⟨hl, allWalks_of_truncatedView_eq htv.symm w hl hs⟩⟩
  · intro haw
    ext w
    simp only [mem_truncatedView_iff]
    constructor
    · rintro ⟨hl, hnb, hs⟩
      have h' : w ∈ allWalksView N₂ v₂ k := haw ▸ ⟨hl, hs⟩
      exact ⟨hl, hnb, h'.2⟩
    · rintro ⟨hl, hnb, hs⟩
      have h' : w ∈ allWalksView N₁ v₁ k := haw.symm ▸ ⟨hl, hs⟩
      exact ⟨hl, hnb, h'.2⟩

/-- Equal depth-`(k + 1)` truncated views imply identical vertex degrees and entry ports at the
endpoints of every valid walk of length `≤ k`. -/
theorem degree_and_entryPort_eq_of_truncatedView_eq {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [G₁.LocallyFinite] [G₂.LocallyFinite]
    {N₁ : PortNumbering G₁} {N₂ : PortNumbering G₂} {v₁ : V₁} {v₂ : V₂} {k : ℕ}
    (htv : truncatedView N₁ v₁ (k + 1) = truncatedView N₂ v₂ (k + 1))
    {w : List (ℕ × ℕ)} (hlen : w.length ≤ k) {x₁ : V₁} {x₂ : V₂}
    (hx₁ : followWalk N₁ v₁ w = some x₁) (hx₂ : followWalk N₂ v₂ w = some x₂) :
    G₁.degree x₁ = G₂.degree x₂ ∧
      ∀ (p : ℕ) (hp₁ : p < G₁.degree x₁) (hp₂ : p < G₂.degree x₂),
        (entryPort N₁ x₁ ⟨p, hp₁⟩).val = (entryPort N₂ x₂ ⟨p, hp₂⟩).val := by
  have haw := truncatedView_eq_iff_allWalksView_eq.1 htv
  have hport_iff : ∀ p q : ℕ,
      (∃ hp₁ : p < G₁.degree x₁, (entryPort N₁ x₁ ⟨p, hp₁⟩).val = q) ↔
      (∃ hp₂ : p < G₂.degree x₂, (entryPort N₂ x₂ ⟨p, hp₂⟩).val = q) := by
    intro p q
    have hmem : w ++ [(p, q)] ∈ allWalksView N₁ v₁ (k + 1) ↔
        w ++ [(p, q)] ∈ allWalksView N₂ v₂ (k + 1) := by rw [haw]
    simp only [mem_allWalksView_iff, Option.isSome_iff_exists, followWalk_concat_iff] at hmem
    have hl : (w ++ [(p, q)]).length ≤ k + 1 := by simp; omega
    constructor
    · rintro ⟨hp₁, hq₁⟩
      have h2 := (hmem.1 ⟨hl, stepVertex N₁ x₁ ⟨p, hp₁⟩, x₁, hx₁, hp₁, hq₁, rfl⟩).2
      rcases h2 with ⟨_, y₂, hy₂, hp₂, hq₂, _⟩
      have hy : y₂ = x₂ := Option.some.inj (hy₂.symm.trans hx₂)
      subst hy
      exact ⟨hp₂, hq₂⟩
    · rintro ⟨hp₂, hq₂⟩
      have h1 := (hmem.2 ⟨hl, stepVertex N₂ x₂ ⟨p, hp₂⟩, x₂, hx₂, hp₂, hq₂, rfl⟩).2
      rcases h1 with ⟨_, y₁, hy₁, hp₁, hq₁, _⟩
      have hy : y₁ = x₁ := Option.some.inj (hy₁.symm.trans hx₁)
      subst hy
      exact ⟨hp₁, hq₁⟩
  have hdeg : G₁.degree x₁ = G₂.degree x₂ := by
    have hlt : ∀ p, p < G₁.degree x₁ ↔ p < G₂.degree x₂ := fun p => by
      constructor
      · intro hp₁
        obtain ⟨hp₂, _⟩ := (hport_iff p (entryPort N₁ x₁ ⟨p, hp₁⟩).val).1 ⟨hp₁, rfl⟩
        exact hp₂
      · intro hp₂
        obtain ⟨hp₁, _⟩ := (hport_iff p (entryPort N₂ x₂ ⟨p, hp₂⟩).val).2 ⟨hp₂, rfl⟩
        exact hp₁
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h2
    · exact lt_irrefl _ ((hlt (G₁.degree x₁)).2 h1)
    · exact lt_irrefl _ ((hlt (G₂.degree x₂)).1 h2)
  refine ⟨hdeg, fun p hp₁ hp₂ => ?_⟩
  obtain ⟨hp₂', hq₂⟩ := (hport_iff p (entryPort N₁ x₁ ⟨p, hp₁⟩).val).1 ⟨hp₁, rfl⟩
  exact hq₂.symm

/-- A `Cslib.Distributed.LocalGraph.PortCovering` preserves `followWalk` and hence all truncated
views. -/
theorem followWalk_of_portCovering {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [G₁.LocallyFinite] [G₂.LocallyFinite] {N₁ : PortNumbering G₁} {N₂ : PortNumbering G₂}
    {φ : V₁ → V₂} (hφ : PortCovering N₁ N₂ φ) (u : V₁) (w : List (ℕ × ℕ)) :
    followWalk N₂ (φ u) w = (followWalk N₁ u w).map φ := by
  induction w generalizing u with
  | nil => rfl
  | cons s rest ih =>
    rcases s with ⟨p, q⟩
    dsimp only [followWalk]
    by_cases hp₁ : p < G₁.degree u
    · have hp₂ : p < G₂.degree (φ u) := hφ.degree_eq u ▸ hp₁
      have hstep := portCovering_map_stepVertex hφ u ⟨p, hp₁⟩
      have hentry := portCovering_map_entryPort_val hφ u ⟨p, hp₁⟩
      simp only [hp₁, hp₂, ↓reduceDIte, hentry]
      split_ifs with hq
      · rw [hstep, ih]
      · rfl
    · have hp₂ : ¬ p < G₂.degree (φ u) := fun h => hp₁ (hφ.degree_eq u ▸ h)
      simp only [hp₁, hp₂, ↓reduceDIte, Option.map_none]

/-- A `Cslib.Distributed.LocalGraph.PortCovering` preserves truncated views of every depth. -/
theorem truncatedView_of_portCovering {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [G₁.LocallyFinite] [G₂.LocallyFinite] {N₁ : PortNumbering G₁} {N₂ : PortNumbering G₂}
    {φ : V₁ → V₂} (hφ : PortCovering N₁ N₂ φ) (v : V₁) (k : ℕ) :
    truncatedView N₁ v k = truncatedView N₂ (φ v) k := by
  ext w
  simp only [mem_truncatedView_iff, followWalk_of_portCovering hφ, Option.isSome_map]

/-- A `PortIso` preserves truncated views of every depth. -/
theorem truncatedView_of_portIso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [G₁.LocallyFinite] [G₂.LocallyFinite] {N₁ : PortNumbering G₁} {N₂ : PortNumbering G₂}
    (e : PortIso N₁ N₂) (v : V₁) (k : ℕ) :
    truncatedView N₁ v k = truncatedView N₂ (e.toEquiv v) k :=
  truncatedView_of_portCovering e.toPortCovering v k

end TruncatedViews

/-! ### Mobile-agent execution and graph / family explorability -/

/-- Execution history observed by a mobile agent: initial node degree followed by the
`(entryPort, newDegree)` observations after each move (`main.tex:111-113`). -/
@[ext]
structure History where
  /-- Degree of the starting node. -/
  initDeg : ℕ
  /-- List of `(entryPort, newDegree)` pairs observed after each move in chronological order. -/
  steps : List (ℕ × ℕ)
  deriving DecidableEq

namespace History

/-- Degree of the agent's current node given its observed history. -/
@[expose] def currentDeg (h : History) : ℕ :=
  (h.steps.getLast?.map Prod.snd).getD h.initDeg

/-- Append one move observation `(entry, deg)` to the history. -/
@[expose] def push (h : History) (entry deg : ℕ) : History :=
  ⟨h.initDeg, h.steps ++ [(entry, deg)]⟩

/-- Current degree of the initial history equals `initDeg`. -/
@[simp]
theorem currentDeg_nil (d : ℕ) : (History.mk d []).currentDeg = d := rfl

/-- Current degree after pushing `(entry, deg)` equals `deg`. -/
@[simp]
theorem currentDeg_push (h : History) (entry deg : ℕ) :
    (h.push entry deg).currentDeg = deg := by
  simp [push, currentDeg]

/-- Equivalence between `History` and `ℕ × List (ℕ × ℕ)`. -/
def equivProd : History ≃ ℕ × List (ℕ × ℕ) where
  toFun h := (h.initDeg, h.steps)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Primcodable` instance on `History` for computability statements in Section 3. -/
instance instPrimcodable : Primcodable History :=
  Primcodable.ofEquiv _ equivProd

/-- `History.push` is primitive recursive. -/
theorem primrec_push : Primrec fun p : History × ℕ × ℕ => p.1.push p.2.1 p.2.2 := by
  have heq : Primrec (equivProd : History → ℕ × List (ℕ × ℕ)) :=
    Primrec.of_equiv (e := equivProd)
  have hinv : Primrec (equivProd.symm : ℕ × List (ℕ × ℕ) → History) :=
    Primrec.of_equiv_symm (e := equivProd)
  have h1 : Primrec fun p : History × ℕ × ℕ => (equivProd p.1).1 :=
    Primrec.fst.comp (heq.comp Primrec.fst)
  have h2 : Primrec fun p : History × ℕ × ℕ => (equivProd p.1).2 ++ [(p.2.1, p.2.2)] :=
    Primrec.list_append.comp (Primrec.snd.comp (heq.comp Primrec.fst))
      (Primrec.list_cons.comp (Primrec.pair (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd)) (Primrec.const []))
  exact (hinv.comp (Primrec.pair h1 h2)).of_eq fun _ => rfl

end History

/-- A deterministic mobile-agent exploration algorithm choosing at each observed history either
to stop (`none`) or to traverse a valid outgoing port (`some p`) at the current node. -/
abbrev ExplorationAlg := (h : History) → Option (Fin h.currentDeg)

/-- Snapshot of a mobile-agent execution on a graph with vertex type `V`. -/
structure ExecState (V : Type*) where
  /-- Current vertex occupied by the agent. -/
  pos : V
  /-- History observed so far. -/
  history : History
  /-- Whether the agent has already stopped. -/
  halted : Bool
  /-- Chronological (reversed) list of vertices visited so far, including the starting node. -/
  visited : List V
  /-- Port-coded walk from the starting node to `pos`. -/
  walk : List (ℕ × ℕ)

section AgentExecution

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

/-- Single step of a deterministic mobile agent executing `alg` on `(G, N)`. -/
def runStep (N : PortNumbering G) (alg : ExplorationAlg) (st : ExecState V) : ExecState V :=
  if st.halted then st
  else
    match alg st.history with
    | none => { st with halted := true }
    | some p =>
      if hp : p.val < G.degree st.pos then
        let w := stepVertex N st.pos ⟨p.val, hp⟩
        let q := (entryPort N st.pos ⟨p.val, hp⟩).val
        { pos := w
          history := st.history.push q (G.degree w)
          halted := false
          visited := w :: st.visited
          walk := st.walk ++ [(p.val, q)] }
      else { st with halted := true }

/-- `runStep` is a no-op once halted. -/
theorem runStep_of_halted (N : PortNumbering G) (alg : ExplorationAlg) {st : ExecState V}
    (hh : st.halted = true) : runStep N alg st = st := by
  dsimp only [runStep]
  simp [hh]

/-- `runStep` halts when `alg` returns `none`. -/
theorem runStep_of_none (N : PortNumbering G) (alg : ExplorationAlg) {st : ExecState V}
    (hh : st.halted = false) (ha : alg st.history = none) :
    runStep N alg st = { st with halted := true } := by
  dsimp only [runStep]
  simp [hh, ha]

/-- `runStep` advances along port `p` when `alg` returns `some p` with `p.val < G.degree st.pos`. -/
theorem runStep_of_some (N : PortNumbering G) (alg : ExplorationAlg) {st : ExecState V}
    (hh : st.halted = false) {p : Fin st.history.currentDeg} (ha : alg st.history = some p)
    (hp : p.val < G.degree st.pos) :
    runStep N alg st =
      let w := stepVertex N st.pos ⟨p.val, hp⟩
      let q := (entryPort N st.pos ⟨p.val, hp⟩).val
      { pos := w
        history := st.history.push q (G.degree w)
        halted := false
        visited := w :: st.visited
        walk := st.walk ++ [(p.val, q)] } := by
  dsimp only [runStep]
  simp [hh, ha, hp]

/-- State of the mobile agent after `t` steps executing `alg` on `(G, N)` starting at `v`. -/
def runState (N : PortNumbering G) (alg : ExplorationAlg) (v : V) : ℕ → ExecState V
  | 0 =>
    { pos := v
      history := ⟨G.degree v, []⟩
      halted := false
      visited := [v]
      walk := [] }
  | t + 1 => runStep N alg (runState N alg v t)

/-- Execution state at step `0`. -/
@[simp]
theorem runState_zero (N : PortNumbering G) (alg : ExplorationAlg) (v : V) :
    runState N alg v 0 =
      { pos := v, history := ⟨G.degree v, []⟩, halted := false, visited := [v], walk := [] } := by
  rfl

/-- Execution state at step `t + 1`. -/
theorem runState_succ (N : PortNumbering G) (alg : ExplorationAlg) (v : V) (t : ℕ) :
    runState N alg v (t + 1) = runStep N alg (runState N alg v t) := by
  rfl

/-- Basic execution invariants at every step `t`: current degree matches `G.degree pos`,
`walk` reaches `pos` with length `≤ t`, `pos ∈ visited`, and `visited.length ≤ t + 1`. -/
theorem runState_invariants (N : PortNumbering G) (alg : ExplorationAlg) (v : V) (t : ℕ) :
    let st := runState N alg v t
    st.history.currentDeg = G.degree st.pos ∧
    followWalk N v st.walk = some st.pos ∧
    st.walk.length ≤ t ∧
    st.pos ∈ st.visited ∧
    st.visited.length ≤ t + 1 := by
  induction t with
  | zero =>
    refine ⟨rfl, rfl, Nat.zero_le 0, List.mem_singleton_self v, le_rfl⟩
  | succ t ih =>
    rcases ih with ⟨hdeg, hwalk, hwlen, hpos_vis, hvlen⟩
    rw [runState_succ]
    cases hh : (runState N alg v t).halted
    · cases ha : alg (runState N alg v t).history with
      | none =>
        rw [runStep_of_none N alg hh ha]
        exact ⟨hdeg, hwalk, Nat.le_succ_of_le hwlen, hpos_vis, Nat.le_succ_of_le hvlen⟩
      | some p =>
        have hp : p.val < G.degree (runState N alg v t).pos := hdeg ▸ p.isLt
        rw [runStep_of_some N alg hh ha hp]
        refine ⟨by simp, ?_, by simp; omega, List.mem_cons_self, by simp; omega⟩
        rw [followWalk_concat_iff]
        exact ⟨(runState N alg v t).pos, hwalk, hp, rfl, rfl⟩
    · rw [runStep_of_halted N alg hh]
      exact ⟨hdeg, hwalk, Nat.le_succ_of_le hwlen, hpos_vis, Nat.le_succ_of_le hvlen⟩

/-- Current degree invariant of `runState`. -/
theorem runState_currentDeg (N : PortNumbering G) (alg : ExplorationAlg) (v : V) (t : ℕ) :
    (runState N alg v t).history.currentDeg = G.degree (runState N alg v t).pos :=
  (runState_invariants N alg v t).1

/-- Current vertex is always in `visited`. -/
theorem runState_pos_mem_visited (N : PortNumbering G) (alg : ExplorationAlg) (v : V) (t : ℕ) :
    (runState N alg v t).pos ∈ (runState N alg v t).visited :=
  (runState_invariants N alg v t).2.2.2.1

/-- Visited-vertex count bound after `t` steps: at most `t + 1` vertices can be visited. -/
theorem runState_visited_length_le (N : PortNumbering G) (alg : ExplorationAlg) (v : V) (t : ℕ) :
    (runState N alg v t).visited.length ≤ t + 1 :=
  (runState_invariants N alg v t).2.2.2.2

/-- Once halted, the execution state never changes. -/
theorem runState_eq_of_halted (N : PortNumbering G) (alg : ExplorationAlg) (v : V)
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (hh : (runState N alg v t₁).halted = true) :
    runState N alg v t₂ = runState N alg v t₁ := by
  induction hle with
  | refl => rfl
  | @step m _ ih =>
    rw [runState_succ, ih, runStep_of_halted N alg hh]

/-- The set of visited vertices is monotone in step count. -/
theorem runState_visited_subset (N : PortNumbering G) (alg : ExplorationAlg) (v : V)
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) {u : V} (hu : u ∈ (runState N alg v t₁).visited) :
    u ∈ (runState N alg v t₂).visited := by
  induction hle with
  | refl => exact hu
  | @step m _ ih =>
    rw [runState_succ]
    cases hh : (runState N alg v m).halted
    · cases ha : alg (runState N alg v m).history with
      | none =>
        rw [runStep_of_none N alg hh ha]
        exact ih
      | some p =>
        have hp : p.val < G.degree (runState N alg v m).pos :=
          runState_currentDeg N alg v m ▸ p.isLt
        rw [runStep_of_some N alg hh ha hp]
        exact List.mem_cons_of_mem _ ih
    · rw [runStep_of_halted N alg hh]
      exact ih

/-- Yamashita–Kameda view-indistinguishability lemma (`main.tex:190-192`): if two starting nodes
have equal truncated views of depth `t + 1`, any deterministic algorithm produces identical
histories, walks, and halting decisions during the first `t` steps. -/
theorem runState_eq_of_truncatedView_eq {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [G₁.LocallyFinite] [G₂.LocallyFinite]
    {N₁ : PortNumbering G₁} {N₂ : PortNumbering G₂} {v₁ : V₁} {v₂ : V₂}
    (alg : ExplorationAlg) (t : ℕ)
    (htv : truncatedView N₁ v₁ (t + 1) = truncatedView N₂ v₂ (t + 1)) :
    (runState N₁ alg v₁ t).history = (runState N₂ alg v₂ t).history ∧
    (runState N₁ alg v₁ t).halted = (runState N₂ alg v₂ t).halted ∧
    (runState N₁ alg v₁ t).walk = (runState N₂ alg v₂ t).walk := by
  have hstrong : ∀ s ≤ t,
      (runState N₁ alg v₁ s).history = (runState N₂ alg v₂ s).history ∧
      (runState N₁ alg v₁ s).halted = (runState N₂ alg v₂ s).halted ∧
      (runState N₁ alg v₁ s).walk = (runState N₂ alg v₂ s).walk := by
    intro s
    induction s with
    | zero =>
      intro _
      have hdeg := (degree_and_entryPort_eq_of_truncatedView_eq htv
        (w := []) (by simp) rfl rfl).1
      simp only [runState_zero, hdeg, and_self]
    | succ s ih =>
      intro hs
      obtain ⟨hhist, hhalt, hwalk_eq⟩ := ih (Nat.le_of_succ_le hs)
      obtain ⟨hdeg₁, hfw₁, hwlen₁, _, _⟩ := runState_invariants N₁ alg v₁ s
      obtain ⟨hdeg₂, hfw₂, _, _, _⟩ := runState_invariants N₂ alg v₂ s
      rw [runState_succ, runState_succ]
      cases hh₁ : (runState N₁ alg v₁ s).halted
      · have hh₂ : (runState N₂ alg v₂ s).halted = false := hhalt.symm.trans hh₁
        cases ha₂ : alg (runState N₂ alg v₂ s).history with
        | none =>
          have ha₁ : alg (runState N₁ alg v₁ s).history = none := by
            have hcast : ∀ (h₁ h₂ : History), h₁ = h₂ → alg h₂ = none → alg h₁ = none := by
              rintro _ _ rfl h; exact h
            exact hcast _ _ hhist ha₂
          rw [runStep_of_none N₁ alg hh₁ ha₁, runStep_of_none N₂ alg hh₂ ha₂]
          exact ⟨hhist, rfl, hwalk_eq⟩
        | some p₂ =>
          have ha₁ : ∃ p₁ : Fin (runState N₁ alg v₁ s).history.currentDeg,
              alg (runState N₁ alg v₁ s).history = some p₁ ∧ p₁.val = p₂.val := by
            have hcast : ∀ (h₁ h₂ : History) (_ : h₁ = h₂) (q₂ : Fin h₂.currentDeg),
                alg h₂ = some q₂ →
                  ∃ q₁ : Fin h₁.currentDeg, alg h₁ = some q₁ ∧ q₁.val = q₂.val := by
              rintro _ _ rfl q₂ h; exact ⟨q₂, h, rfl⟩
            exact hcast _ _ hhist p₂ ha₂
          obtain ⟨p₁, ha₁_eq, hp_val⟩ := ha₁
          have hp₁ : p₁.val < G₁.degree (runState N₁ alg v₁ s).pos := hdeg₁ ▸ p₁.isLt
          have hp₂ : p₂.val < G₂.degree (runState N₂ alg v₂ s).pos := hdeg₂ ▸ p₂.isLt
          rw [runStep_of_some N₁ alg hh₁ ha₁_eq hp₁, runStep_of_some N₂ alg hh₂ ha₂ hp₂]
          have hstep_info := degree_and_entryPort_eq_of_truncatedView_eq htv
            (w := (runState N₁ alg v₁ s).walk) (by omega) hfw₁ (hwalk_eq ▸ hfw₂)
          have hq : (entryPort N₁ (runState N₁ alg v₁ s).pos ⟨p₁.val, hp₁⟩).val =
              (entryPort N₂ (runState N₂ alg v₂ s).pos ⟨p₂.val, hp₂⟩).val := by
            have := hstep_info.2 p₁.val hp₁ (hp_val ▸ hp₂)
            have hfin : (⟨p₁.val, hp_val ▸ hp₂⟩ : Fin (G₂.degree (runState N₂ alg v₂ s).pos)) =
                ⟨p₂.val, hp₂⟩ := Fin.ext hp_val
            rwa [hfin] at this
          have hfw₁' : followWalk N₁ v₁ ((runState N₁ alg v₁ s).walk ++
              [(p₁.val, (entryPort N₁ (runState N₁ alg v₁ s).pos ⟨p₁.val, hp₁⟩).val)]) =
              some (stepVertex N₁ (runState N₁ alg v₁ s).pos ⟨p₁.val, hp₁⟩) := by
            rw [followWalk_concat_iff]
            exact ⟨_, hfw₁, hp₁, rfl, rfl⟩
          have hfw₂' : followWalk N₂ v₂ ((runState N₁ alg v₁ s).walk ++
              [(p₁.val, (entryPort N₁ (runState N₁ alg v₁ s).pos ⟨p₁.val, hp₁⟩).val)]) =
              some (stepVertex N₂ (runState N₂ alg v₂ s).pos ⟨p₂.val, hp₂⟩) := by
            rw [followWalk_concat_iff]
            refine ⟨_, hwalk_eq ▸ hfw₂, hp_val ▸ hp₂, ?_, ?_⟩
            · have hfin : (⟨p₁.val, hp_val ▸ hp₂⟩ : Fin (G₂.degree (runState N₂ alg v₂ s).pos)) =
                  ⟨p₂.val, hp₂⟩ := Fin.ext hp_val
              rw [hfin, hq]
            · have hfin : (⟨p₁.val, hp_val ▸ hp₂⟩ : Fin (G₂.degree (runState N₂ alg v₂ s).pos)) =
                  ⟨p₂.val, hp₂⟩ := Fin.ext hp_val
              rw [hfin]
          have hnext_deg : G₁.degree (stepVertex N₁ (runState N₁ alg v₁ s).pos ⟨p₁.val, hp₁⟩) =
              G₂.degree (stepVertex N₂ (runState N₂ alg v₂ s).pos ⟨p₂.val, hp₂⟩) :=
            (degree_and_entryPort_eq_of_truncatedView_eq htv
              (by simp; omega) hfw₁' hfw₂').1
          refine ⟨?_, rfl, ?_⟩
          · exact congr (congrArg₂ History.push hhist hq) hnext_deg
          · exact congrArg₂ List.append hwalk_eq (congrArg List.singleton (Prod.ext hp_val hq))
      · have hh₂ : (runState N₂ alg v₂ s).halted = true := hhalt.symm.trans hh₁
        rw [runStep_of_halted N₁ alg hh₁, runStep_of_halted N₂ alg hh₂]
        exact ⟨hhist, hhalt, hwalk_eq⟩
  exact hstrong t le_rfl

/-- An algorithm `alg` explores `(G, N)` from starting node `v` if it stops after finitely many
steps having visited every vertex of `G` (`main.tex:130-132`). -/
@[expose] def ExploresGraph (alg : ExplorationAlg) (N : PortNumbering G) (v : V) : Prop :=
  ∃ t : ℕ, (runState N alg v t).halted = true ∧ ∀ w : V, w ∈ (runState N alg v t).visited

/-- If `alg` visits all vertices of a finite graph by step `t`, then `Fintype.card V ≤ t + 1`. -/
theorem card_le_of_visited_all [Fintype V] (N : PortNumbering G) (alg : ExplorationAlg)
    (v : V) (t : ℕ) (hall : ∀ w : V, w ∈ (runState N alg v t).visited) :
    Fintype.card V ≤ t + 1 := by
  classical
  have hsub : (Finset.univ : Finset V) ⊆ (runState N alg v t).visited.toFinset :=
    fun w _ => List.mem_toFinset.2 (hall w)
  calc Fintype.card V = (Finset.univ : Finset V).card := rfl
    _ ≤ (runState N alg v t).visited.toFinset.card := Finset.card_le_card hsub
    _ ≤ (runState N alg v t).visited.length := List.toFinset_card_le _
    _ ≤ t + 1 := runState_visited_length_le N alg v t

/-- `runState` commutes with any `PortIso`. -/
theorem runState_of_portIso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [G₁.LocallyFinite] [G₂.LocallyFinite] {N₁ : PortNumbering G₁} {N₂ : PortNumbering G₂}
    (e : PortIso N₁ N₂) (alg : ExplorationAlg) (v : V₁) (t : ℕ) :
    let st₁ := runState N₁ alg v t
    let st₂ := runState N₂ alg (e.toEquiv v) t
    st₂.pos = e.toEquiv st₁.pos ∧
    st₂.history = st₁.history ∧
    st₂.halted = st₁.halted ∧
    st₂.visited = st₁.visited.map e.toEquiv := by
  induction t with
  | zero =>
    simp [runState, e.degree_eq v]
  | succ t ih =>
    rcases ih with ⟨hpos, hhist, hhalt, hvis⟩
    rw [runState_succ, runState_succ]
    cases hh₁ : (runState N₁ alg v t).halted
    · have hh₂ : (runState N₂ alg (e.toEquiv v) t).halted = false := hhalt.trans hh₁
      cases ha₁ : alg (runState N₁ alg v t).history with
      | none =>
        have ha₂ : alg (runState N₂ alg (e.toEquiv v) t).history = none := by
          have hcast : ∀ (h₁ h₂ : History), h₂ = h₁ → alg h₁ = none → alg h₂ = none := by
            rintro _ _ rfl h; exact h
          exact hcast _ _ hhist ha₁
        rw [runStep_of_none N₁ alg hh₁ ha₁, runStep_of_none N₂ alg hh₂ ha₂]
        exact ⟨hpos, hhist, rfl, hvis⟩
      | some p₁ =>
        have ha₂ : ∃ p₂ : Fin (runState N₂ alg (e.toEquiv v) t).history.currentDeg,
            alg (runState N₂ alg (e.toEquiv v) t).history = some p₂ ∧ p₂.val = p₁.val := by
          have hcast : ∀ (h₁ h₂ : History) (heq : h₂ = h₁) (q₁ : Fin h₁.currentDeg),
              alg h₁ = some q₁ → ∃ q₂ : Fin h₂.currentDeg, alg h₂ = some q₂ ∧ q₂.val = q₁.val := by
            rintro _ _ rfl q₁ h; exact ⟨q₁, h, rfl⟩
          exact hcast _ _ hhist p₁ ha₁
        obtain ⟨p₂, ha₂_eq, hp_val⟩ := ha₂
        have hp₁ : p₁.val < G₁.degree (runState N₁ alg v t).pos :=
          runState_currentDeg N₁ alg v t ▸ p₁.isLt
        have hp₂ : p₂.val < G₂.degree (runState N₂ alg (e.toEquiv v) t).pos :=
          runState_currentDeg N₂ alg (e.toEquiv v) t ▸ p₂.isLt
        rw [runStep_of_some N₁ alg hh₁ ha₁ hp₁, runStep_of_some N₂ alg hh₂ ha₂_eq hp₂]
        have hstep : stepVertex N₂ (runState N₂ alg (e.toEquiv v) t).pos ⟨p₂.val, hp₂⟩ =
            e.toEquiv (stepVertex N₁ (runState N₁ alg v t).pos ⟨p₁.val, hp₁⟩) := by
          have hcast : ∀ (x₂ : V₂) (hx : x₂ = e.toEquiv (runState N₁ alg v t).pos)
              (q : ℕ) (hqeq : q = p₁.val) (hq : q < G₂.degree x₂),
              stepVertex N₂ x₂ ⟨q, hq⟩ =
                e.toEquiv (stepVertex N₁ (runState N₁ alg v t).pos ⟨p₁.val, hp₁⟩) := by
            rintro _ rfl _ rfl hq
            exact (e.map_stepVertex _ ⟨p₁.val, hp₁⟩).symm
          exact hcast _ hpos p₂.val hp_val hp₂
        have hentry :
            (entryPort N₂ (runState N₂ alg (e.toEquiv v) t).pos ⟨p₂.val, hp₂⟩).val =
              (entryPort N₁ (runState N₁ alg v t).pos ⟨p₁.val, hp₁⟩).val := by
          have hcast : ∀ (x₂ : V₂) (hx : x₂ = e.toEquiv (runState N₁ alg v t).pos)
              (q : ℕ) (hqeq : q = p₁.val) (hq : q < G₂.degree x₂),
              (entryPort N₂ x₂ ⟨q, hq⟩).val =
                (entryPort N₁ (runState N₁ alg v t).pos ⟨p₁.val, hp₁⟩).val := by
            rintro _ rfl _ rfl hq
            exact e.map_entryPort_val _ ⟨p₁.val, hp₁⟩
          exact hcast _ hpos p₂.val hp_val hp₂
        refine ⟨hstep, ?_, rfl, ?_⟩
        · have hdeg' :
              G₂.degree (stepVertex N₂ (runState N₂ alg (e.toEquiv v) t).pos ⟨p₂.val, hp₂⟩) =
              G₁.degree (stepVertex N₁ (runState N₁ alg v t).pos ⟨p₁.val, hp₁⟩) :=
            (congrArg (fun x => G₂.degree x) hstep).trans (e.degree_eq _).symm
          exact congr (congrArg₂ History.push hhist hentry) hdeg'
        · dsimp only
          rw [List.map_cons, hstep, hvis]
    · have hh₂ : (runState N₂ alg (e.toEquiv v) t).halted = true := hhalt.trans hh₁
      rw [runStep_of_halted N₁ alg hh₁, runStep_of_halted N₂ alg hh₂]
      exact ⟨hpos, hhist, hhalt, hvis⟩

/-- `ExploresGraph` is invariant under `PortIso`. -/
theorem exploresGraph_of_portIso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [G₁.LocallyFinite] [G₂.LocallyFinite] {N₁ : PortNumbering G₁} {N₂ : PortNumbering G₂}
    (e : PortIso N₁ N₂) (alg : ExplorationAlg) (v : V₁) :
    ExploresGraph alg N₁ v ↔ ExploresGraph alg N₂ (e.toEquiv v) := by
  constructor
  · rintro ⟨t, hh, hall⟩
    obtain ⟨_, _, hhalt, hvis⟩ := runState_of_portIso e alg v t
    refine ⟨t, hhalt.trans hh, fun w => ?_⟩
    rw [hvis, List.mem_map]
    exact ⟨e.toEquiv.symm w, hall _, Equiv.apply_symm_apply _ _⟩
  · rintro ⟨t, hh, hall⟩
    obtain ⟨_, _, hhalt, hvis⟩ := runState_of_portIso e alg v t
    refine ⟨t, hhalt.symm.trans hh, fun w => ?_⟩
    have hmem := hall (e.toEquiv w)
    rw [hvis, List.mem_map] at hmem
    rcases hmem with ⟨u, hu, heu⟩
    exact e.toEquiv.injective heu ▸ hu

end AgentExecution

/-- An algorithm `alg` explores a family `F : Set CanonGraph` if it explores every graph `G ∈ F`
starting from every vertex of `G` (`main.tex:129-132`). -/
@[expose] def ExploresFamily (alg : ExplorationAlg) (F : Set CanonGraph) : Prop :=
  ∀ G ∈ F, ∀ v : Fin G.1.size, ExploresGraph alg G.1.toPortNumbering v

/-- A family `F : Set CanonGraph` is explorable if some deterministic exploration algorithm
explores every graph in `F` from every starting node (`main.tex:129-132`). -/
@[expose] def IsExplorable (F : Set CanonGraph) : Prop :=
  ∃ alg : ExplorationAlg, ExploresFamily alg F

/-! ### Stateful agent machines and bounded-size exploration `R(M)` -/

/-- A stateful deterministic mobile-agent machine, compiled to an `ExplorationAlg` by folding
over the observed `History`. -/
structure AgentMachine (S : Type*) where
  /-- Initial internal state from the degree of the starting vertex. -/
  init : ℕ → S
  /-- Action at current degree `d` and internal state `s`: `none` to halt, `some p` to take
  port `p`. -/
  step : (d : ℕ) → S → Option (Fin d)
  /-- State update upon arriving via `entryPort` at a vertex of degree `newDeg`. -/
  update : S → ℕ → ℕ → S

namespace AgentMachine

/-- Internal state of machine `M` determined by history `h`. -/
def stateOf {S : Type*} (M : AgentMachine S) (h : History) : S :=
  h.steps.foldl (fun s pq => M.update s pq.1 pq.2) (M.init h.initDeg)

/-- Initial state equation for an empty history. -/
@[simp]
theorem stateOf_init {S : Type*} (M : AgentMachine S) (d : ℕ) :
    M.stateOf ⟨d, []⟩ = M.init d := by
  rfl

/-- State update equation for `History.push`. -/
@[simp]
theorem stateOf_push {S : Type*} (M : AgentMachine S) (h : History) (q d : ℕ) :
    M.stateOf (h.push q d) = M.update (M.stateOf h) q d := by
  simp [stateOf, History.push, List.foldl_append]

/-- Compile a stateful `AgentMachine` into a history-based `ExplorationAlg`. -/
def toAlg {S : Type*} (M : AgentMachine S) : ExplorationAlg :=
  fun h => M.step h.currentDeg (M.stateOf h)

/-- Action of `M.toAlg` on history `h`. -/
theorem toAlg_apply {S : Type*} (M : AgentMachine S) (h : History) :
    M.toAlg h = M.step h.currentDeg (M.stateOf h) := by
  rfl

/-- Step transition of `M.toAlg` in terms of `M.stateOf`. -/
theorem runState_succ_of_step_some {S V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (M : AgentMachine S) (v : V) (t : ℕ)
    (hh : (runState N M.toAlg v t).halted = false)
    {p : Fin (G.degree (runState N M.toAlg v t).pos)}
    (hact : M.step (G.degree (runState N M.toAlg v t).pos)
      (M.stateOf (runState N M.toAlg v t).history) = some p) :
    let st := runState N M.toAlg v t
    let st' := runState N M.toAlg v (t + 1)
    let w := stepVertex N st.pos p
    let q := (entryPort N st.pos p).val
    st'.pos = w ∧
    st'.halted = false ∧
    M.stateOf st'.history = M.update (M.stateOf st.history) q (G.degree w) ∧
    st'.visited = w :: st.visited := by
  have hdeg := runState_currentDeg N M.toAlg v t
  have hact' : M.toAlg (runState N M.toAlg v t).history =
      some ⟨p.val, hdeg.symm ▸ p.isLt⟩ := by
    dsimp only [toAlg]
    have hcast : ∀ (d : ℕ) (hd : d = G.degree (runState N M.toAlg v t).pos),
        M.step d (M.stateOf (runState N M.toAlg v t).history) =
          some ⟨p.val, hd.symm ▸ p.isLt⟩ := by
      rintro _ rfl
      exact hact
    exact hcast _ hdeg
  rw [runState_succ, runStep_of_some N M.toAlg hh hact' p.isLt]
  refine ⟨rfl, rfl, ?_, rfl⟩
  dsimp only
  rw [stateOf_push]

/-- Halting transition of `M.toAlg` when `M.step` returns `none`. -/
theorem runState_succ_of_step_none {S V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (M : AgentMachine S) (v : V) (t : ℕ)
    (hh : (runState N M.toAlg v t).halted = false)
    (hact : M.step (G.degree (runState N M.toAlg v t).pos)
      (M.stateOf (runState N M.toAlg v t).history) = none) :
    (runState N M.toAlg v (t + 1)).halted = true ∧
    (runState N M.toAlg v (t + 1)).visited = (runState N M.toAlg v t).visited := by
  have hdeg := runState_currentDeg N M.toAlg v t
  have hact' : M.toAlg (runState N M.toAlg v t).history = none := by
    dsimp only [toAlg]
    rw [hdeg]
    exact hact
  rw [runState_succ, runStep_of_none N M.toAlg hh hact']
  exact ⟨rfl, rfl⟩

end AgentMachine

/-- Mode-tagged state for bounded-depth DFS so `update` knows whether the previous step descended
or backtracked. -/
structure BoundedDFSState where
  /-- Next outgoing port index to explore from the current vertex. -/
  curPort : ℕ
  /-- Ancestor stack of `(parentNextPort, returnPortFromHere)` frames. -/
  ancestors : List (ℕ × ℕ)
  /-- `true` if the next arrival is a descent, `false` if it is a backtrack. -/
  descending : Bool

/-- Clean bounded-depth DFS agent machine exploring all vertices within distance `maxDepth`. -/
def boundedDFSMachine (maxDepth : ℕ) : AgentMachine BoundedDFSState where
  init d := ⟨0, [], decide (0 < maxDepth ∧ 0 < d)⟩
  step d s :=
    if h : s.ancestors.length < maxDepth ∧ s.curPort < d then
      some ⟨s.curPort, h.2⟩
    else
      match s.ancestors with
      | [] => none
      | (_, retPort) :: _ =>
        if hr : retPort < d then some ⟨retPort, hr⟩ else none
  update s entryPort newDeg :=
    if s.descending then
      let anc' := (s.curPort + 1, entryPort) :: s.ancestors
      ⟨0, anc', decide (anc'.length < maxDepth ∧ 0 < newDeg)⟩
    else
      match s.ancestors with
      | [] => s
      | (parentNext, _) :: rest =>
        ⟨parentNext, rest, decide (rest.length < maxDepth ∧ parentNext < newDeg)⟩

/-- Constructive deterministic algorithm `R(M)` that visits all nodes of every connected graph of
size at most `M` and stops (`main.tex:122, 257-258`). -/
@[expose] def boundedSizeExplore (M : ℕ) : ExplorationAlg :=
  (boundedDFSMachine M).toAlg

private theorem boundedDFSMachine_step_desc (maxDepth d : ℕ) (s : BoundedDFSState)
    (h : s.ancestors.length < maxDepth ∧ s.curPort < d) :
    (boundedDFSMachine maxDepth).step d s = some ⟨s.curPort, h.2⟩ := by
  dsimp only [boundedDFSMachine]
  rw [dite_eq_left_of_eq_true (eq_true h)]

private theorem boundedDFSMachine_step_back (maxDepth d p retPort : ℕ) (parentNext : ℕ)
    (rest : List (ℕ × ℕ)) (b : Bool)
    (hnot : ¬ (((parentNext, retPort) :: rest).length < maxDepth ∧ p < d))
    (hr : retPort < d) :
    (boundedDFSMachine maxDepth).step d ⟨p, (parentNext, retPort) :: rest, b⟩ =
      some ⟨retPort, hr⟩ := by
  dsimp only [boundedDFSMachine]
  rw [dite_eq_right_of_eq_false (eq_false hnot), dite_eq_left_of_eq_true (eq_true hr)]

private theorem boundedDFSMachine_step_halt (maxDepth d p : ℕ) (b : Bool)
    (hnot : ¬ (([] : List (ℕ × ℕ)).length < maxDepth ∧ p < d)) :
    (boundedDFSMachine maxDepth).step d ⟨p, [], b⟩ = none := by
  dsimp only [boundedDFSMachine]
  rw [dite_eq_right_of_eq_false (eq_false hnot)]

private theorem boundedDFSMachine_update_desc (maxDepth p : ℕ) (anc : List (ℕ × ℕ))
    (entryPort newDeg : ℕ) :
    (boundedDFSMachine maxDepth).update ⟨p, anc, true⟩ entryPort newDeg =
      ⟨0, (p + 1, entryPort) :: anc,
        decide (((p + 1, entryPort) :: anc).length < maxDepth ∧ 0 < newDeg)⟩ := rfl

private theorem boundedDFSMachine_update_back (maxDepth p parentNext retPort : ℕ)
    (rest : List (ℕ × ℕ)) (entryPort newDeg : ℕ) :
    (boundedDFSMachine maxDepth).update ⟨p, (parentNext, retPort) :: rest, false⟩
      entryPort newDeg =
      ⟨parentNext, rest, decide (rest.length < maxDepth ∧ parentNext < newDeg)⟩ := rfl

/-- Core DFS subtree invariant: starting at step `t` at vertex `u` with `curPort = p`,
ancestor stack `anc` of length `maxDepth - rem`, and matching `descending` flag, `boundedDFSMachine`
returns to `u` at some step `t' ≥ t` with `descending = false`, identical `anc`, having visited
every vertex reachable from `u` by a walk of length `≤ rem` whose first port (if nonempty) is
`≥ p`. -/
private theorem boundedDFS_subtree {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (maxDepth : ℕ) (v : V) :
    ∀ (rem : ℕ) (t : ℕ) (u : V) (p : ℕ) (anc : List (ℕ × ℕ)),
      anc.length + rem = maxDepth →
      p ≤ G.degree u →
      (runState N (boundedDFSMachine maxDepth).toAlg v t).pos = u →
      (runState N (boundedDFSMachine maxDepth).toAlg v t).halted = false →
      (boundedDFSMachine maxDepth).stateOf
        (runState N (boundedDFSMachine maxDepth).toAlg v t).history =
        ⟨p, anc, decide (anc.length < maxDepth ∧ p < G.degree u)⟩ →
      ∃ t' ≥ t,
        (runState N (boundedDFSMachine maxDepth).toAlg v t').pos = u ∧
        (runState N (boundedDFSMachine maxDepth).toAlg v t').halted = false ∧
        (∃ p', (boundedDFSMachine maxDepth).stateOf
            (runState N (boundedDFSMachine maxDepth).toAlg v t').history = ⟨p', anc, false⟩ ∧
          (anc.length < maxDepth → p' = G.degree u)) ∧
        ∀ (w : V) (walk : G.Walk u w), walk.length ≤ rem →
          (∀ (y : V) (huy : G.Adj u y) (rest : G.Walk y w),
            walk = SimpleGraph.Walk.cons huy rest → p ≤ (N.port u ⟨y, huy⟩).val) →
          w ∈ (runState N (boundedDFSMachine maxDepth).toAlg v t').visited := by
  intro rem
  induction rem with
  | zero =>
    intro t u p anc hlen _ hpos hh hst
    have hanc : anc.length = maxDepth := by omega
    have hdesc : decide (anc.length < maxDepth ∧ p < G.degree u) = false := by
      simp [hanc]
    refine ⟨t, le_rfl, hpos, hh, ⟨p, hdesc ▸ hst, fun hlt => by omega⟩, ?_⟩
    intro w walk hwlen _
    cases walk with
    | nil => exact hpos ▸ runState_pos_mem_visited N _ v t
    | cons _ _ => simp at hwlen
  | succ rem ih =>
    intro t u p anc hlen hp hpos hh hst
    have hanc_lt : anc.length < maxDepth := by omega
    have hloop : ∀ (k : ℕ) (t₀ : ℕ) (p₀ : ℕ),
        p₀ + k = G.degree u →
        (runState N (boundedDFSMachine maxDepth).toAlg v t₀).pos = u →
        (runState N (boundedDFSMachine maxDepth).toAlg v t₀).halted = false →
        (boundedDFSMachine maxDepth).stateOf
          (runState N (boundedDFSMachine maxDepth).toAlg v t₀).history =
          ⟨p₀, anc, decide (anc.length < maxDepth ∧ p₀ < G.degree u)⟩ →
        ∃ t' ≥ t₀,
          (runState N (boundedDFSMachine maxDepth).toAlg v t').pos = u ∧
          (runState N (boundedDFSMachine maxDepth).toAlg v t').halted = false ∧
          (boundedDFSMachine maxDepth).stateOf
            (runState N (boundedDFSMachine maxDepth).toAlg v t').history =
            ⟨G.degree u, anc, false⟩ ∧
          ∀ (w : V) (walk : G.Walk u w), walk.length ≤ rem + 1 →
            (∀ (y : V) (huy : G.Adj u y) (rest : G.Walk y w),
              walk = SimpleGraph.Walk.cons huy rest → p₀ ≤ (N.port u ⟨y, huy⟩).val) →
            w ∈ (runState N (boundedDFSMachine maxDepth).toAlg v t').visited := by
      intro k
      induction k with
      | zero =>
        intro t₀ p₀ hp₀ hpos₀ hh₀ hst₀
        have hp_eq : p₀ = G.degree u := by omega
        subst hp_eq
        have hdesc : decide (anc.length < maxDepth ∧ G.degree u < G.degree u) = false := by simp
        refine ⟨t₀, le_rfl, hpos₀, hh₀, hdesc ▸ hst₀, ?_⟩
        intro w walk _ hport
        cases walk with
        | nil => exact hpos₀ ▸ runState_pos_mem_visited N _ v t₀
        | cons huy rest =>
          have hge := hport _ huy rest rfl
          have hlt := (N.port u ⟨_, huy⟩).isLt
          omega
      | succ k ihk =>
        intro t₀ p₀ hp₀ hpos₀ hh₀ hst₀
        have hp_lt : p₀ < G.degree u := by omega
        let y := stepVertex N u ⟨p₀, hp_lt⟩
        let q := entryPort N u ⟨p₀, hp_lt⟩
        have hact1 : (boundedDFSMachine maxDepth).step
            (G.degree (runState N (boundedDFSMachine maxDepth).toAlg v t₀).pos)
            ((boundedDFSMachine maxDepth).stateOf
              (runState N (boundedDFSMachine maxDepth).toAlg v t₀).history) =
            some ⟨p₀, hpos₀.symm ▸ hp_lt⟩ := by
          rw [hst₀]
          exact boundedDFSMachine_step_desc maxDepth _ _ ⟨hanc_lt, hpos₀.symm ▸ hp_lt⟩
        have hstep1 := AgentMachine.runState_succ_of_step_some N (boundedDFSMachine maxDepth) v t₀
          hh₀ hact1
        have hpos1 : (runState N (boundedDFSMachine maxDepth).toAlg v (t₀ + 1)).pos = y := by
          have h := hstep1.1
          have hcast : ∀ (u' : V) (hu' : u' = u) (hp' : p₀ < G.degree u'),
              stepVertex N u' ⟨p₀, hp'⟩ = y := by
            rintro _ rfl _; rfl
          exact h.trans (hcast _ hpos₀ _)
        have hq1 : (entryPort N (runState N (boundedDFSMachine maxDepth).toAlg v t₀).pos
            ⟨p₀, hpos₀.symm ▸ hp_lt⟩).val = q.val := by
          have hcast : ∀ (u' : V) (hu' : u' = u) (hp' : p₀ < G.degree u'),
              (entryPort N u' ⟨p₀, hp'⟩).val = q.val := by
            rintro _ rfl _; rfl
          exact hcast _ hpos₀ _
        have hst1 : (boundedDFSMachine maxDepth).stateOf
            (runState N (boundedDFSMachine maxDepth).toAlg v (t₀ + 1)).history =
            ⟨0, (p₀ + 1, q.val) :: anc,
              decide (((p₀ + 1, q.val) :: anc).length < maxDepth ∧ 0 < G.degree y)⟩ := by
          have h := hstep1.2.2.1
          have hdesc1 : decide (anc.length < maxDepth ∧ p₀ < G.degree u) = true :=
            decide_eq_true ⟨hanc_lt, hp_lt⟩
          have hstep_pos : stepVertex N (runState N (boundedDFSMachine maxDepth).toAlg v t₀).pos
              ⟨p₀, hpos₀.symm ▸ hp_lt⟩ = y := hstep1.1.symm.trans hpos1
          have hdeg_y :
              G.degree (stepVertex N (runState N (boundedDFSMachine maxDepth).toAlg v t₀).pos
                ⟨p₀, hpos₀.symm ▸ hp_lt⟩) = G.degree y :=
            congrArg (fun x => G.degree x) hstep_pos
          rw [hst₀, hdesc1, boundedDFSMachine_update_desc, hq1, hdeg_y] at h
          exact h
        obtain ⟨t₁, ht₁, hpos_t1, hh_t1, ⟨p₁, hst_t1, hp₁_eq⟩, Hvis_y⟩ :=
          ih (t₀ + 1) y 0 ((p₀ + 1, q.val) :: anc) (by simp; omega) (Nat.zero_le _)
            hpos1 hstep1.2.1 hst1
        have hnot_desc : ¬ (((p₀ + 1, q.val) :: anc).length < maxDepth ∧ p₁ < G.degree y) := by
          intro ⟨hlt_len, hlt_deg⟩
          have heq := hp₁_eq hlt_len
          omega
        have hact2 : (boundedDFSMachine maxDepth).step
            (G.degree (runState N (boundedDFSMachine maxDepth).toAlg v t₁).pos)
            ((boundedDFSMachine maxDepth).stateOf
              (runState N (boundedDFSMachine maxDepth).toAlg v t₁).history) =
            some ⟨q.val, hpos_t1.symm ▸ q.isLt⟩ := by
          rw [hst_t1]
          have hnd2 : ¬ (((p₀ + 1, q.val) :: anc).length < maxDepth ∧
              p₁ < G.degree (runState N (boundedDFSMachine maxDepth).toAlg v t₁).pos) := by
            rw [hpos_t1]
            exact hnot_desc
          exact boundedDFSMachine_step_back maxDepth _ p₁ q.val (p₀ + 1) anc false hnd2
            (hpos_t1.symm ▸ q.isLt)
        have hstep2 := AgentMachine.runState_succ_of_step_some N (boundedDFSMachine maxDepth) v t₁
          hh_t1 hact2
        have hpos2 : (runState N (boundedDFSMachine maxDepth).toAlg v (t₁ + 1)).pos = u := by
          have h := hstep2.1
          have hret : stepVertex N (runState N (boundedDFSMachine maxDepth).toAlg v t₁).pos
              ⟨q.val, hpos_t1.symm ▸ q.isLt⟩ = u := by
            have hcast : ∀ (y' : V) (hy' : y' = y) (hq' : q.val < G.degree y'),
                stepVertex N y' ⟨q.val, hq'⟩ = u := by
              rintro _ rfl _
              exact stepVertex_entryPort N u ⟨p₀, hp_lt⟩
            exact hcast _ hpos_t1 _
          exact h.trans hret
        have hst2 : (boundedDFSMachine maxDepth).stateOf
            (runState N (boundedDFSMachine maxDepth).toAlg v (t₁ + 1)).history =
            ⟨p₀ + 1, anc, decide (anc.length < maxDepth ∧ p₀ + 1 < G.degree u)⟩ := by
          have h := hstep2.2.2.1
          have hret : stepVertex N (runState N (boundedDFSMachine maxDepth).toAlg v t₁).pos
              ⟨q.val, hpos_t1.symm ▸ q.isLt⟩ = u := hstep2.1.symm.trans hpos2
          have hdeg_u :
              G.degree (stepVertex N (runState N (boundedDFSMachine maxDepth).toAlg v t₁).pos
                ⟨q.val, hpos_t1.symm ▸ q.isLt⟩) = G.degree u :=
            congrArg (fun x => G.degree x) hret
          rw [hst_t1, boundedDFSMachine_update_back, hdeg_u] at h
          exact h
        obtain ⟨t', ht', hpos', hh', hst', Hvis_rest⟩ :=
          ihk (t₁ + 1) (p₀ + 1) (by omega) hpos2 hstep2.2.1 hst2
        refine ⟨t', by omega, hpos', hh', hst', ?_⟩
        intro w walk hwlen hport
        cases walk with
        | nil => exact hpos' ▸ runState_pos_mem_visited N _ v t'
        | @cons _ y' _ huy' rest =>
          have hpy : p₀ ≤ (N.port u ⟨y', huy'⟩).val := hport y' huy' rest rfl
          by_cases hpeq : (N.port u ⟨y', huy'⟩).val = p₀
          · have hy'_eq : y' = y := by
              have hfin : N.port u ⟨y', huy'⟩ = ⟨p₀, hp_lt⟩ := Fin.ext hpeq
              rw [← stepVertex_port N huy', hfin]
            subst hy'_eq
            have hmem_t1 : w ∈ (runState N (boundedDFSMachine maxDepth).toAlg v t₁).visited :=
              Hvis_y w rest (by simp at hwlen; omega) (fun _ _ _ _ => Nat.zero_le _)
            exact runState_visited_subset N _ v (by omega) hmem_t1
          · exact Hvis_rest w (SimpleGraph.Walk.cons huy' rest) hwlen (fun y'' huy'' r'' hceq => by
              have hval := hport y'' huy'' r'' hceq
              cases hceq
              omega)
    obtain ⟨t', ht', hpos', hh', hst', Hvis⟩ := hloop (G.degree u - p) t p (by omega) hpos hh hst
    exact ⟨t', ht', hpos', hh', ⟨G.degree u, hst', fun _ => rfl⟩, Hvis⟩

/-- `boundedSizeExplore M` visits all nodes of every finite connected port-numbered graph of size
at most `M` and halts (`R(M)` in `main.tex:122, 257-258`). -/
theorem boundedSizeExplore_explores {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] (hConn : G.Connected) (N : PortNumbering G) {M : ℕ}
    (hSize : Fintype.card V ≤ M) (v : V) :
    ExploresGraph (boundedSizeExplore M) N v := by
  classical
  dsimp only [boundedSizeExplore]
  have hst0 : (boundedDFSMachine M).stateOf
      (runState N (boundedDFSMachine M).toAlg v 0).history =
      ⟨0, [], decide (([] : List (ℕ × ℕ)).length < M ∧ 0 < G.degree v)⟩ := rfl
  obtain ⟨t', _, hpos', hh', ⟨p', hst', hp'_eq⟩, Hvis⟩ :=
    boundedDFS_subtree N M v M 0 v 0 [] (by simp) (Nat.zero_le _) rfl rfl hst0
  have hnone : (boundedDFSMachine M).step
      (G.degree (runState N (boundedDFSMachine M).toAlg v t').pos)
      ((boundedDFSMachine M).stateOf
        (runState N (boundedDFSMachine M).toAlg v t').history) = none := by
    rw [hst', hpos']
    have hnot : ¬ (([] : List (ℕ × ℕ)).length < M ∧ p' < G.degree v) := by
      intro ⟨hlt, hdeg⟩
      have heq := hp'_eq hlt
      omega
    exact boundedDFSMachine_step_halt M (G.degree v) p' false hnot
  have hhalt := AgentMachine.runState_succ_of_step_none N (boundedDFSMachine M) v t' hh' hnone
  refine ⟨t' + 1, hhalt.1, fun w => ?_⟩
  rw [hhalt.2]
  obtain ⟨p⟩ := hConn.preconnected v w
  let q := p.toPath
  have hlen : q.1.length ≤ M := by
    have hnd := q.2.support_nodup.length_le_card
    simp only [SimpleGraph.Walk.length_support] at hnd
    omega
  exact Hvis w q.1 hlen (fun _ _ _ _ => Nat.zero_le _)

/-- Every finite family of graphs is explorable (`main.tex:79, 121-123`). -/
theorem isExplorable_of_finite {F : Set CanonGraph} (hFin : F.Finite) : IsExplorable F := by
  classical
  let M : ℕ := hFin.toFinset.sup fun G => G.1.size
  refine ⟨boundedSizeExplore M, fun G hG v => ?_⟩
  have hle : Fintype.card (Fin G.1.size) ≤ M := by
    rw [Fintype.card_fin]
    exact Finset.le_sup (f := fun H : CanonGraph => H.1.size) (hFin.mem_toFinset.2 hG)
  exact boundedSizeExplore_explores G.1.toSimpleGraph_connected G.1.toPortNumbering hle v

end Papers.arxiv_2303_10394

end
