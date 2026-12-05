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

public import Papers.arxiv_2305_17218.BarbedBisim
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Data.Multiset.Filter

/-!
# Operational Semantics of the ρ-Calculus / Rholang Target

This module formalizes the ρ-calculus / rholang process calculus used as the compilation target
in Sections 2.1.3 and 7 of Meredith, Goertzel, Warrell, and Vandervorst,
"Meta-MeTTa: an operational semantics for MeTTa" (`arXiv:2305.17218`).

## Main definitions

- `RhoProc`: process syntax parameterized by channel identifiers `Chan`, ground data `Z`,
  and recursive process identifiers `ProcId`, supporting `nil`, `ground`, `var`, `send`, `par`,
  `drop`, `new`, guarded linear-join `choice`, conditional `ite`, and recursive `call`.
- `MatchGuard` / `substAt`: pattern matching and positional substitution for `for(...)` joins.
- `RhoCong`: structural congruence `≡` (commutative monoid for `par`/`nil` plus scope extrusion,
  idempotence, commutativity, and garbage collection for `new`).
- `RhoStep`: small-step operational semantics (`comm`, `iteTrue`, `iteFalse`, `callUnfold`,
  `dropQuote`, `par`, `new`, `struct`).
- `RhoBarb` / `exposedSends` / `rhoBarbedSystem`: output barbs `P ↓ c!(v)` and the resulting
  `BarbedSystem`.

## Main results

- `exposedSends_of_cong` and `rhoBarb_iff_mem_exposedSends`: exact characterization of output
  barbs invariant under structural congruence.
- `freeChans_of_cong` and `freeChans_subset_of_step`: channel-interface preservation under
  structural congruence and closed recursive reductions.
-/

public section

namespace Papers.arxiv_2305_17218

universe u v w

/-- Process terms of the ρ-calculus / rholang target language (§2.1.3 and §7), parameterized by
channel identifiers `Chan`, ground processes `Z`, and recursive process identifiers `ProcId`. -/
inductive RhoProc (Chan : Type u) (Z : Type v) (ProcId : Type w) : Type (max u v w) where
  /-- Inert process `0`. -/
  | nil : RhoProc Chan Z ProcId
  /-- Ground literal / data process from `Z` (§2.1.3). -/
  | ground (z : Z) : RhoProc Chan Z ProcId
  /-- Positional process variable bound by an enclosing `for(...)` input guard. -/
  | var (idx : ℕ) : RhoProc Chan Z ProcId
  /-- Output process `c!(msg)`. -/
  | send (chan : Chan) (msg : RhoProc Chan Z ProcId) : RhoProc Chan Z ProcId
  /-- Parallel composition `P | Q`. -/
  | par (lhs rhs : RhoProc Chan Z ProcId) : RhoProc Chan Z ProcId
  /-- Dereference / drop `*(@P)` (§2.1.3). -/
  | drop (proc : RhoProc Chan Z ProcId) : RhoProc Chan Z ProcId
  /-- Fresh channel restriction `(new c) P` (§2.1.2, §7). -/
  | new (chan : Chan) (body : RhoProc Chan Z ProcId) : RhoProc Chan Z ProcId
  /-- Guarded summation of linear-join inputs `Σ_j for(g_j){ body_j }` (§7).
  Each guard item `(c, some t)` matches exact message `t` on channel `c`; `(c, none)` binds
  any received message on channel `c` positionally. -/
  | choice (branches : List (List (Chan × Option (RhoProc Chan Z ProcId)) ×
      RhoProc Chan Z ProcId)) : RhoProc Chan Z ProcId
  /-- Conditional process `if (cond) { thenBr } else { elseBr }` (§7.3). -/
  | ite (cond : Bool) (thenBr elseBr : RhoProc Chan Z ProcId) : RhoProc Chan Z ProcId
  /-- Recursive process invocation `id` (§7). -/
  | call (id : ProcId) : RhoProc Chan Z ProcId

namespace RhoProc

section Helpers

variable {Chan : Type u} {Z : Type v} {ProcId : Type w}

/-- Parallel composition of a list of processes. -/
@[expose]
def parList : List (RhoProc Chan Z ProcId) → RhoProc Chan Z ProcId
  | [] => .nil
  | p :: ps => .par p (parList ps)

/-- Parallel composition of sends `c_1!(m_1) | ... | c_k!(m_k)`. -/
@[expose]
def parSends : List (Chan × RhoProc Chan Z ProcId) → RhoProc Chan Z ProcId
  | [] => .nil
  | (c, m) :: rest => .par (.send c m) (parSends rest)

theorem parSends_eq_parList (sends : List (Chan × RhoProc Chan Z ProcId)) :
    parSends sends = parList (sends.map fun e ↦ .send e.1 e.2) := by
  induction sends with
  | nil => rfl
  | cons e rest ih =>
      rcases e with ⟨c, m⟩
      simp only [parSends, List.map_cons, parList, ih]

/-- Single-branch linear-join input `for(g){ body }`. -/
@[expose]
def forJoin (g : List (Chan × Option (RhoProc Chan Z ProcId)))
    (body : RhoProc Chan Z ProcId) : RhoProc Chan Z ProcId :=
  .choice [(g, body)]

/-- Single-input guard `for(pat <- c){ body }`. -/
@[expose]
def forOne (c : Chan) (pat : Option (RhoProc Chan Z ProcId))
    (body : RhoProc Chan Z ProcId) : RhoProc Chan Z ProcId :=
  .choice [([(c, pat)], body)]

/-- Number of variable-binding (`none`) entries in a linear join guard. -/
@[expose]
def guardBindCount (g : List (Chan × Option (RhoProc Chan Z ProcId))) : ℕ :=
  g.countP (fun entry ↦ entry.2.isNone)

/-- Positional substitution of bound process variables starting at depth `depth`. -/
@[expose]
def substAt (depth : ℕ) (env : List (RhoProc Chan Z ProcId)) :
    RhoProc Chan Z ProcId → RhoProc Chan Z ProcId
  | .nil => .nil
  | .ground z => .ground z
  | .var idx =>
      if idx < depth then .var idx
      else
        match env[idx - depth]? with
        | some p => p
        | none => .var idx
  | .send c m => .send c (substAt depth env m)
  | .par p q => .par (substAt depth env p) (substAt depth env q)
  | .drop p => .drop (substAt depth env p)
  | .new c p => .new c (substAt depth env p)
  | .choice bs => .choice (substBranches depth env bs)
  | .ite b p q => .ite b (substAt depth env p) (substAt depth env q)
  | .call id => .call id
where
  /-- Substitute into an optional match pattern. -/
  substOpt (depth : ℕ) (env : List (RhoProc Chan Z ProcId)) :
      Option (RhoProc Chan Z ProcId) → Option (RhoProc Chan Z ProcId)
    | none => none
    | some p => some (substAt depth env p)
  /-- Substitute into a linear-join guard list. -/
  substGuard (depth : ℕ) (env : List (RhoProc Chan Z ProcId)) :
      List (Chan × Option (RhoProc Chan Z ProcId)) →
        List (Chan × Option (RhoProc Chan Z ProcId))
    | [] => []
    | (c, o) :: rest => (c, substOpt depth env o) :: substGuard depth env rest
  /-- Substitute into a list of guarded summation branches. -/
  substBranches (depth : ℕ) (env : List (RhoProc Chan Z ProcId)) :
      List (List (Chan × Option (RhoProc Chan Z ProcId)) × RhoProc Chan Z ProcId) →
        List (List (Chan × Option (RhoProc Chan Z ProcId)) × RhoProc Chan Z ProcId)
    | [] => []
    | (g, body) :: rest =>
        (substGuard depth env g, substAt (depth + guardBindCount g) env body) ::
          substBranches depth env rest

/-- A process has no free occurrences of `var` at or above depth `depth`. -/
@[expose]
def noFreeVars (depth : ℕ) : RhoProc Chan Z ProcId → Prop
  | .nil => True
  | .ground _ => True
  | .var idx => idx < depth
  | .send _ m => noFreeVars depth m
  | .par p q => noFreeVars depth p ∧ noFreeVars depth q
  | .drop p => noFreeVars depth p
  | .new _ p => noFreeVars depth p
  | .choice bs => noFreeVarsBranches depth bs
  | .ite _ p q => noFreeVars depth p ∧ noFreeVars depth q
  | .call _ => True
where
  /-- Free-variable bound predicate on a linear-join guard list. -/
  noFreeVarsGuard (depth : ℕ) : List (Chan × Option (RhoProc Chan Z ProcId)) → Prop
    | [] => True
    | (_, none) :: rest => noFreeVarsGuard depth rest
    | (_, some p) :: rest => noFreeVars depth p ∧ noFreeVarsGuard depth rest
  /-- Free-variable bound predicate on a list of guarded summation branches. -/
  noFreeVarsBranches (depth : ℕ) :
      List (List (Chan × Option (RhoProc Chan Z ProcId)) × RhoProc Chan Z ProcId) → Prop
    | [] => True
    | (g, body) :: rest =>
        noFreeVarsGuard depth g ∧ noFreeVars (depth + guardBindCount g) body ∧
          noFreeVarsBranches depth rest

theorem substAt_nil (depth : ℕ) (p : RhoProc Chan Z ProcId) :
    substAt depth [] p = p := by
  cases p with
  | nil | ground _ | call _ => rfl
  | var idx =>
      simp only [substAt]
      split_ifs <;> simp
  | send c m => simp only [substAt, substAt_nil depth m]
  | par p q => simp only [substAt, substAt_nil depth p, substAt_nil depth q]
  | drop p => simp only [substAt, substAt_nil depth p]
  | new c p => simp only [substAt, substAt_nil depth p]
  | ite b p q => simp only [substAt, substAt_nil depth p, substAt_nil depth q]
  | choice bs =>
      simp only [substAt]
      congr 1
      exact substBranches_nil depth bs
where
  substOpt_nil (depth : ℕ) : ∀ o : Option (RhoProc Chan Z ProcId),
      substAt.substOpt depth [] o = o
    | none => rfl
    | some p => by simp only [substAt.substOpt, substAt_nil depth p]
  substGuard_nil (depth : ℕ) : ∀ g : List (Chan × Option (RhoProc Chan Z ProcId)),
      substAt.substGuard depth [] g = g
    | [] => rfl
    | (c, o) :: rest => by
        simp only [substAt.substGuard, substOpt_nil depth o, substGuard_nil depth rest]
  substBranches_nil (depth : ℕ) :
      ∀ bs : List (List (Chan × Option (RhoProc Chan Z ProcId)) × RhoProc Chan Z ProcId),
        substAt.substBranches depth [] bs = bs
    | [] => rfl
    | (g, body) :: rest => by
        simp only [substAt.substBranches, substGuard_nil depth g,
          substAt_nil (depth + guardBindCount g) body, substBranches_nil depth rest]

theorem substAt_of_noFreeVars {depth : ℕ} {env : List (RhoProc Chan Z ProcId)}
    {p : RhoProc Chan Z ProcId} (h : noFreeVars depth p) :
    substAt depth env p = p := by
  cases p with
  | nil | ground _ | call _ => rfl
  | var idx =>
      simp only [noFreeVars] at h
      simp only [substAt, h, ↓reduceIte]
  | send c m =>
      simp only [noFreeVars] at h
      simp only [substAt, substAt_of_noFreeVars h]
  | par p q =>
      simp only [noFreeVars] at h
      simp only [substAt, substAt_of_noFreeVars h.1, substAt_of_noFreeVars h.2]
  | drop p =>
      simp only [noFreeVars] at h
      simp only [substAt, substAt_of_noFreeVars h]
  | new c p =>
      simp only [noFreeVars] at h
      simp only [substAt, substAt_of_noFreeVars h]
  | ite b p q =>
      simp only [noFreeVars] at h
      simp only [substAt, substAt_of_noFreeVars h.1, substAt_of_noFreeVars h.2]
  | choice bs =>
      simp only [noFreeVars] at h
      simp only [substAt]
      congr 1
      exact substBranches_of_noFreeVars h
where
  substGuard_of_noFreeVars {depth : ℕ} {env : List (RhoProc Chan Z ProcId)} :
      ∀ {g : List (Chan × Option (RhoProc Chan Z ProcId))},
        noFreeVars.noFreeVarsGuard depth g → substAt.substGuard depth env g = g
    | [], _ => rfl
    | (_, none) :: rest, h => by
        simp only [noFreeVars.noFreeVarsGuard] at h
        simp only [substAt.substGuard, substAt.substOpt, substGuard_of_noFreeVars h]
    | (_, some p) :: rest, h => by
        simp only [noFreeVars.noFreeVarsGuard] at h
        simp only [substAt.substGuard, substAt.substOpt, substAt_of_noFreeVars h.1,
          substGuard_of_noFreeVars h.2]
  substBranches_of_noFreeVars {depth : ℕ} {env : List (RhoProc Chan Z ProcId)} :
      ∀ {bs : List (List (Chan × Option (RhoProc Chan Z ProcId)) × RhoProc Chan Z ProcId)},
        noFreeVars.noFreeVarsBranches depth bs → substAt.substBranches depth env bs = bs
    | [], _ => rfl
    | (g, body) :: rest, h => by
        simp only [noFreeVars.noFreeVarsBranches] at h
        simp only [substAt.substBranches, substGuard_of_noFreeVars h.1,
          substAt_of_noFreeVars h.2.1, substBranches_of_noFreeVars h.2.2]

theorem noFreeVars_parList {depth : ℕ} {ps : List (RhoProc Chan Z ProcId)}
    (h : ∀ p ∈ ps, noFreeVars depth p) : noFreeVars depth (parList ps) := by
  induction ps with
  | nil => trivial
  | cons p ps ih =>
      exact ⟨h p (by simp), ih (fun q hq ↦ h q (by simp [hq]))⟩

theorem noFreeVars_parSends {depth : ℕ} {sends : List (Chan × RhoProc Chan Z ProcId)}
    (h : ∀ e ∈ sends, noFreeVars depth e.2) : noFreeVars depth (parSends sends) := by
  induction sends with
  | nil => trivial
  | cons e rest ih =>
      rcases e with ⟨c, m⟩
      exact ⟨h (c, m) (by simp), ih (fun e' he' ↦ h e' (by simp [he']))⟩

/-- Build parallel sends `c!(var start) | c!(var (start+1)) | ... | c!(var (start+n-1))`. -/
@[expose]
def sendVars (c : Chan) : ℕ → ℕ → RhoProc Chan Z ProcId
  | _, 0 => .nil
  | start, n + 1 => .par (.send c (.var start)) (sendVars c (start + 1) n)

theorem substAt_sendVars (c : Chan) (env : List (RhoProc Chan Z ProcId)) :
    ∀ (start n : ℕ), start + n ≤ env.length →
      substAt 0 env (sendVars c start n) =
        parList ((env.drop start).take n |>.map (.send c)) := by
  intro start n hlen
  induction n generalizing start with
  | zero => simp [sendVars, substAt, parList]
  | succ n ih =>
      have hlt : start < env.length := by omega
      have hdrop : (env.drop start).take (n + 1) =
          env[start] :: (env.drop (start + 1)).take n := by
        rw [List.drop_eq_getElem_cons hlt, List.take_succ_cons]
      simp only [sendVars, substAt, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero,
        List.getElem?_eq_getElem hlt, hdrop, List.map_cons, parList]
      rw [ih (start + 1) (by omega)]

theorem substAt_sendVars_zero (c : Chan) (env : List (RhoProc Chan Z ProcId)) :
    substAt 0 env (sendVars c 0 env.length) = parList (env.map (.send c)) := by
  rw [substAt_sendVars c env 0 env.length (by simp)]
  simp

/-- Pattern matching between a linear join guard and a list of channel messages, producing the
positional environment `env` of bound messages. -/
inductive MatchGuard :
    List (Chan × Option (RhoProc Chan Z ProcId)) →
    List (Chan × RhoProc Chan Z ProcId) →
    List (RhoProc Chan Z ProcId) → Prop where
  | nil : MatchGuard [] [] []
  | exact {c target g sends env} :
      MatchGuard g sends env →
      MatchGuard ((c, some target) :: g) ((c, target) :: sends) env
  | bind {c msg g sends env} :
      MatchGuard g sends env →
      MatchGuard ((c, none) :: g) ((c, msg) :: sends) (msg :: env)

theorem MatchGuard.exact_list {sends : List (Chan × RhoProc Chan Z ProcId)} :
    MatchGuard (sends.map fun (c, m) ↦ (c, some m)) sends [] := by
  induction sends with
  | nil => exact .nil
  | cons e rest ih =>
      rcases e with ⟨c, m⟩
      exact .exact ih

theorem MatchGuard.exact_list_inv {pat sends : List (Chan × RhoProc Chan Z ProcId)}
    {env : List (RhoProc Chan Z ProcId)}
    (h : MatchGuard (pat.map fun (c, m) ↦ (c, some m)) sends env) :
    sends = pat ∧ env = [] := by
  induction pat generalizing sends env with
  | nil =>
      cases h
      exact ⟨rfl, rfl⟩
  | cons e rest ih =>
      rcases e with ⟨c, m⟩
      cases h with
      | exact hrest =>
          obtain ⟨rfl, rfl⟩ := ih hrest
          exact ⟨rfl, rfl⟩

theorem MatchGuard.replicate_none {c : Chan} {ms : List (RhoProc Chan Z ProcId)} :
    MatchGuard (List.replicate ms.length (c, none)) (ms.map (c, ·)) ms := by
  induction ms with
  | nil => exact .nil
  | cons m ms ih =>
      simpa [List.replicate_succ] using MatchGuard.bind ih

theorem MatchGuard.replicate_none_inv {c : Chan} {n : ℕ}
    {sends : List (Chan × RhoProc Chan Z ProcId)} {env : List (RhoProc Chan Z ProcId)}
    (h : MatchGuard (List.replicate n (c, none)) sends env) :
    sends = env.map (c, ·) ∧ env.length = n := by
  induction n generalizing sends env with
  | zero =>
      cases h
      exact ⟨rfl, rfl⟩
  | succ n ih =>
      rw [List.replicate_succ] at h
      cases h with
      | bind hrest =>
          obtain ⟨rfl, rfl⟩ := ih hrest
          exact ⟨rfl, rfl⟩

end Helpers

section FreeChans

variable {Chan : Type u} {Z : Type v} {ProcId : Type w} [DecidableEq Chan]

/-- Free channels of a process, given the free channel interface `callFree` of process
identifiers (matching `⟦S⟧_E(i, k, w, o)` in §7). -/
@[expose]
def freeChans (callFree : ProcId → Finset Chan) : RhoProc Chan Z ProcId → Finset Chan
  | .nil => ∅
  | .ground _ => ∅
  | .var _ => ∅
  | .send c m => insert c (freeChans callFree m)
  | .par p q => freeChans callFree p ∪ freeChans callFree q
  | .drop p => freeChans callFree p
  | .new c p => (freeChans callFree p).erase c
  | .choice bs => freeChansBranches callFree bs
  | .ite _ p q => freeChans callFree p ∪ freeChans callFree q
  | .call id => callFree id
where
  /-- Free channels appearing in a linear-join guard list. -/
  freeChansGuard (callFree : ProcId → Finset Chan) :
      List (Chan × Option (RhoProc Chan Z ProcId)) → Finset Chan
    | [] => ∅
    | (c, none) :: rest => insert c (freeChansGuard callFree rest)
    | (c, some p) :: rest => insert c (freeChans callFree p ∪ freeChansGuard callFree rest)
  /-- Free channels appearing across a list of guarded summation branches. -/
  freeChansBranches (callFree : ProcId → Finset Chan) :
      List (List (Chan × Option (RhoProc Chan Z ProcId)) × RhoProc Chan Z ProcId) → Finset Chan
    | [] => ∅
    | (g, body) :: rest =>
        freeChansGuard callFree g ∪ freeChans callFree body ∪ freeChansBranches callFree rest

theorem freeChans_parList (callFree : ProcId → Finset Chan) (ps : List (RhoProc Chan Z ProcId))
    {x : Chan} :
    x ∈ freeChans callFree (parList ps) ↔ ∃ p ∈ ps, x ∈ freeChans callFree p := by
  induction ps with
  | nil => simp [parList, freeChans]
  | cons p ps ih =>
      simp only [parList, freeChans, Finset.mem_union, ih, List.mem_cons, exists_eq_or_imp]

theorem freeChans_parSends (callFree : ProcId → Finset Chan)
    (sends : List (Chan × RhoProc Chan Z ProcId)) {x : Chan} :
    x ∈ freeChans callFree (parSends sends) ↔
      ∃ e ∈ sends, x = e.1 ∨ x ∈ freeChans callFree e.2 := by
  induction sends with
  | nil => simp [parSends, freeChans]
  | cons e rest ih =>
      rcases e with ⟨c, m⟩
      simp only [parSends, freeChans, Finset.mem_union, Finset.mem_insert, ih, List.mem_cons,
        exists_eq_or_imp]

theorem freeChans_sendVars_subset (callFree : ProcId → Finset Chan) (c : Chan) :
    ∀ (start n : ℕ), freeChans callFree (sendVars (Z := Z) c start n) ⊆ {c}
  | _, 0 => by simp [sendVars, freeChans]
  | start, n + 1 => by
      intro x hx
      rw [sendVars, freeChans, Finset.mem_union] at hx
      rcases hx with hx1 | hx2
      · simp only [freeChans, Finset.mem_insert, Finset.notMem_empty, or_false] at hx1
        simp [hx1]
      · exact freeChans_sendVars_subset callFree c (start + 1) n hx2

theorem freeChans_mem_of_mem_branches {callFree : ProcId → Finset Chan}
    {bs : List (List (Chan × Option (RhoProc Chan Z ProcId)) × RhoProc Chan Z ProcId)}
    {g body} (hmem : (g, body) ∈ bs) :
    freeChans callFree body ⊆ freeChans.freeChansBranches callFree bs := by
  induction bs with
  | nil => cases hmem
  | cons b rest ih =>
      rcases b with ⟨g', body'⟩
      simp only [List.mem_cons] at hmem
      simp only [freeChans.freeChansBranches]
      rcases hmem with hEq | hmem'
      · cases hEq
        intro x hx
        exact Finset.mem_union_left _ (Finset.mem_union_right _ hx)
      · intro x hx
        exact Finset.mem_union_right _ (ih hmem' hx)

theorem freeChans_env_of_matchGuard {callFree : ProcId → Finset Chan}
    {g : List (Chan × Option (RhoProc Chan Z ProcId))}
    {sends : List (Chan × RhoProc Chan Z ProcId)}
    {env : List (RhoProc Chan Z ProcId)}
    (hm : MatchGuard g sends env) :
    ∀ m ∈ env, freeChans callFree m ⊆ freeChans callFree (parSends sends) := by
  induction hm with
  | nil => intro m hm; cases hm
  | exact _ ih =>
      intro m hm x hx
      simp only [parSends, freeChans, Finset.mem_union]
      exact Or.inr (ih m hm hx)
  | bind _ ih =>
      intro m hm x hx
      simp only [List.mem_cons] at hm
      simp only [parSends, freeChans, Finset.mem_union, Finset.mem_insert]
      rcases hm with rfl | hm'
      · exact Or.inl (Or.inr hx)
      · exact Or.inr (ih m hm' hx)

theorem freeChans_substAt_subset (callFree : ProcId → Finset Chan) (depth : ℕ)
    (env : List (RhoProc Chan Z ProcId)) (p : RhoProc Chan Z ProcId) {x : Chan}
    (hx : x ∈ freeChans callFree (substAt depth env p)) :
    x ∈ freeChans callFree p ∨ ∃ m ∈ env, x ∈ freeChans callFree m := by
  cases p with
  | nil | ground _ => simp [substAt, freeChans] at hx
  | call id =>
      simp only [substAt, freeChans] at hx ⊢
      exact Or.inl hx
  | var idx =>
      simp only [substAt] at hx
      split_ifs at hx with hlt
      · simp [freeChans] at hx
      · cases hget : env[idx - depth]? with
        | none => simp [hget, freeChans] at hx
        | some m =>
            rw [hget] at hx
            exact Or.inr ⟨m, List.mem_of_getElem? hget, hx⟩
  | send c m =>
      simp only [substAt, freeChans, Finset.mem_insert] at hx ⊢
      rcases hx with rfl | hx'
      · exact Or.inl (Or.inl rfl)
      · rcases freeChans_substAt_subset callFree depth env m hx' with h1 | h2
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h2
  | par p q =>
      simp only [substAt, freeChans, Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · rcases freeChans_substAt_subset callFree depth env p hx with h1 | h2
        · exact Or.inl (Or.inl h1)
        · exact Or.inr h2
      · rcases freeChans_substAt_subset callFree depth env q hx with h1 | h2
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h2
  | drop p =>
      simp only [substAt, freeChans] at hx ⊢
      exact freeChans_substAt_subset callFree depth env p hx
  | new c p =>
      simp only [substAt, freeChans, Finset.mem_erase] at hx ⊢
      rcases freeChans_substAt_subset callFree depth env p hx.2 with h1 | h2
      · exact Or.inl ⟨hx.1, h1⟩
      · exact Or.inr h2
  | ite b p q =>
      simp only [substAt, freeChans, Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · rcases freeChans_substAt_subset callFree depth env p hx with h1 | h2
        · exact Or.inl (Or.inl h1)
        · exact Or.inr h2
      · rcases freeChans_substAt_subset callFree depth env q hx with h1 | h2
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h2
  | choice bs =>
      simp only [substAt, freeChans] at hx ⊢
      exact freeChans_substBranches_subset callFree depth env bs hx
where
  freeChans_substGuard_subset (callFree : ProcId → Finset Chan) (depth : ℕ)
      (env : List (RhoProc Chan Z ProcId)) :
      ∀ (g : List (Chan × Option (RhoProc Chan Z ProcId))) {x : Chan},
        x ∈ freeChans.freeChansGuard callFree (substAt.substGuard depth env g) →
        x ∈ freeChans.freeChansGuard callFree g ∨ ∃ m ∈ env, x ∈ freeChans callFree m
    | [], _, hx => by simp [substAt.substGuard, freeChans.freeChansGuard] at hx
    | (c, none) :: rest, x, hx => by
        simp only [substAt.substGuard, substAt.substOpt, freeChans.freeChansGuard,
          Finset.mem_insert] at hx ⊢
        rcases hx with rfl | hx'
        · exact Or.inl (Or.inl rfl)
        · rcases freeChans_substGuard_subset callFree depth env rest hx' with h1 | h2
          · exact Or.inl (Or.inr h1)
          · exact Or.inr h2
    | (c, some p) :: rest, x, hx => by
        simp only [substAt.substGuard, substAt.substOpt, freeChans.freeChansGuard,
          Finset.mem_insert, Finset.mem_union] at hx ⊢
        rcases hx with rfl | hx1 | hx2
        · exact Or.inl (Or.inl rfl)
        · rcases freeChans_substAt_subset callFree depth env p hx1 with h1 | h2
          · exact Or.inl (Or.inr (Or.inl h1))
          · exact Or.inr h2
        · rcases freeChans_substGuard_subset callFree depth env rest hx2 with h1 | h2
          · exact Or.inl (Or.inr (Or.inr h1))
          · exact Or.inr h2
  freeChans_substBranches_subset (callFree : ProcId → Finset Chan) (depth : ℕ)
      (env : List (RhoProc Chan Z ProcId)) :
      ∀ (bs : List (List (Chan × Option (RhoProc Chan Z ProcId)) × RhoProc Chan Z ProcId))
        {x : Chan},
        x ∈ freeChans.freeChansBranches callFree (substAt.substBranches depth env bs) →
        x ∈ freeChans.freeChansBranches callFree bs ∨ ∃ m ∈ env, x ∈ freeChans callFree m
    | [], _, hx => by simp [substAt.substBranches, freeChans.freeChansBranches] at hx
    | (g, body) :: rest, x, hx => by
        simp only [substAt.substBranches, freeChans.freeChansBranches, Finset.mem_union] at hx ⊢
        rcases hx with (hx1 | hx2) | hx3
        · rcases freeChans_substGuard_subset callFree depth env g hx1 with h1 | h2
          · exact Or.inl (Or.inl (Or.inl h1))
          · exact Or.inr h2
        · rcases freeChans_substAt_subset callFree (depth + guardBindCount g) env body hx2 with
            h1 | h2
          · exact Or.inl (Or.inl (Or.inr h1))
          · exact Or.inr h2
        · rcases freeChans_substBranches_subset callFree depth env rest hx3 with h1 | h2
          · exact Or.inl (Or.inr h1)
          · exact Or.inr h2

/-- A recursive process environment `defs` respects the channel interface `callFree` if every
definition's free channels lie within `callFree id`. -/
@[expose]
def ClosedDefs (defs : ProcId → RhoProc Chan Z ProcId) (callFree : ProcId → Finset Chan) : Prop :=
  ∀ id, freeChans callFree (defs id) ⊆ callFree id

end FreeChans

section Semantics

variable {Chan : Type u} {Z : Type v} {ProcId : Type w} [DecidableEq Chan]

/-- Structural congruence `≡` for the ρ-calculus / rholang target (§2.1.2, §2.1.3, §7):
the smallest equivalence relation making `(RhoProc, |, 0)` a commutative monoid, congruent
under `|` and `new`, and obeying restriction nil, idempotence, swap, and scope extrusion. -/
inductive RhoCong (callFree : ProcId → Finset Chan) :
    RhoProc Chan Z ProcId → RhoProc Chan Z ProcId → Prop where
  | refl (p) : RhoCong callFree p p
  | symm {p q} : RhoCong callFree p q → RhoCong callFree q p
  | trans {p q r} : RhoCong callFree p q → RhoCong callFree q r → RhoCong callFree p r
  | par_congr {p₁ p₂ q₁ q₂} :
      RhoCong callFree p₁ p₂ → RhoCong callFree q₁ q₂ →
      RhoCong callFree (.par p₁ q₁) (.par p₂ q₂)
  | new_congr {x p q} :
      RhoCong callFree p q → RhoCong callFree (.new x p) (.new x q)
  | par_comm (p q) : RhoCong callFree (.par p q) (.par q p)
  | par_assoc (p q r) : RhoCong callFree (.par (.par p q) r) (.par p (.par q r))
  | par_nil (p) : RhoCong callFree (.par p .nil) p
  | new_nil (x) : RhoCong callFree (.new x .nil) .nil
  | new_idem (x p) : RhoCong callFree (.new x (.new x p)) (.new x p)
  | new_swap (x y p) : RhoCong callFree (.new x (.new y p)) (.new y (.new x p))
  | new_extrude {x p q} :
      x ∉ freeChans callFree q →
      RhoCong callFree (.par (.new x p) q) (.new x (.par p q))

theorem RhoCong.nil_par {callFree : ProcId → Finset Chan} (p : RhoProc Chan Z ProcId) :
    RhoCong callFree (.par .nil p) p :=
  .trans (.par_comm .nil p) (.par_nil p)

theorem RhoCong.new_unused {callFree : ProcId → Finset Chan} {x : Chan}
    {p : RhoProc Chan Z ProcId} (hx : x ∉ freeChans callFree p) :
    RhoCong callFree (.new x p) p := by
  have h1 : RhoCong callFree (.new x p) (.new x (.par .nil p)) :=
    .new_congr (.symm (.nil_par p))
  have h2 : RhoCong callFree (.par (.new x .nil) p) (.new x (.par .nil p)) :=
    .new_extrude hx
  have h3 : RhoCong callFree (.par (.new x .nil) p) p :=
    .trans (.par_congr (.new_nil x) (.refl p)) (.nil_par p)
  exact .trans h1 (.trans (.symm h2) h3)

theorem RhoCong.parList_append {callFree : ProcId → Finset Chan}
    (l₁ l₂ : List (RhoProc Chan Z ProcId)) :
    RhoCong callFree (parList (l₁ ++ l₂)) (.par (parList l₁) (parList l₂)) := by
  induction l₁ with
  | nil => exact .symm (.nil_par _)
  | cons p ps ih =>
      exact .trans (.par_congr (.refl p) ih) (.symm (.par_assoc p (parList ps) (parList l₂)))

theorem RhoCong.parList_perm {callFree : ProcId → Finset Chan}
    {l₁ l₂ : List (RhoProc Chan Z ProcId)} (h : l₁.Perm l₂) :
    RhoCong callFree (parList l₁) (parList l₂) := by
  induction h with
  | nil => exact .refl _
  | cons p _ ih => exact .par_congr (.refl p) ih
  | swap x y l =>
      exact .trans (.symm (.par_assoc y x (parList l)))
        (.trans (.par_congr (.par_comm y x) (.refl _)) (.par_assoc x y (parList l)))
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

theorem freeChans_of_cong {callFree : ProcId → Finset Chan}
    {p q : RhoProc Chan Z ProcId} (h : RhoCong callFree p q) :
    freeChans callFree p = freeChans callFree q := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | par_congr _ _ ih₁ ih₂ => simp only [freeChans, ih₁, ih₂]
  | new_congr _ ih => simp only [freeChans, ih]
  | par_comm _ _ => exact Finset.union_comm _ _
  | par_assoc _ _ _ => exact Finset.union_assoc _ _ _
  | par_nil _ => exact Finset.union_empty _
  | new_nil _ => simp [freeChans]
  | new_idem x p =>
      simp only [freeChans]
      ext y
      simp
  | new_swap x y p =>
      simp only [freeChans]
      ext z
      simp [and_left_comm]
  | new_extrude hx =>
      rename_i x p q
      simp only [freeChans]
      ext z
      by_cases hzx : z = x
      · subst hzx
        simp [hx]
      · simp [hzx]

/-- One-step reduction `P → Q` in the ρ-calculus / rholang target semantics. -/
inductive RhoStep (defs : ProcId → RhoProc Chan Z ProcId)
    (callFree : ProcId → Finset Chan) :
    RhoProc Chan Z ProcId → RhoProc Chan Z ProcId → Prop where
  /-- Communication / linear join firing a guarded branch (`COMM`). -/
  | comm {branches g body sends env} :
      (g, body) ∈ branches →
      MatchGuard g sends env →
      RhoStep defs callFree (.par (parSends sends) (.choice branches)) (substAt 0 env body)
  /-- True branch of conditional (`IF-TRUE`). -/
  | iteTrue (p q) : RhoStep defs callFree (.ite true p q) p
  /-- False branch of conditional (`IF-FALSE`). -/
  | iteFalse (p q) : RhoStep defs callFree (.ite false p q) q
  /-- Unfolding a recursive process identifier. -/
  | callUnfold (id) : RhoStep defs callFree (.call id) (defs id)
  /-- Dereferencing a quoted process `*(@P) → P`. -/
  | dropQuote (p) : RhoStep defs callFree (.drop p) p
  /-- Reduction under parallel composition (`PAR`). -/
  | par {p p' q} :
      RhoStep defs callFree p p' → RhoStep defs callFree (.par p q) (.par p' q)
  /-- Reduction under channel restriction (`NEW`). -/
  | new {x p p'} :
      RhoStep defs callFree p p' → RhoStep defs callFree (.new x p) (.new x p')
  /-- Reduction modulo structural congruence (`STRUCT`). -/
  | struct {p p' q' q} :
      RhoCong callFree p p' → RhoStep defs callFree p' q' → RhoCong callFree q' q →
      RhoStep defs callFree p q

theorem freeChans_subset_of_step {defs : ProcId → RhoProc Chan Z ProcId}
    {callFree : ProcId → Finset Chan} (hclosed : ClosedDefs defs callFree)
    {p q : RhoProc Chan Z ProcId} (hstep : RhoStep defs callFree p q) :
    freeChans callFree q ⊆ freeChans callFree p := by
  induction hstep with
  | comm hmem hm =>
      intro x hx
      rcases freeChans_substAt_subset callFree 0 _ _ hx with hbody | ⟨m, hm_env, hxm⟩
      · exact Finset.mem_union_right _ (freeChans_mem_of_mem_branches hmem hbody)
      · exact Finset.mem_union_left _ (freeChans_env_of_matchGuard hm m hm_env hxm)
  | iteTrue p q =>
      intro x hx
      exact Finset.mem_union_left _ hx
  | iteFalse p q =>
      intro x hx
      exact Finset.mem_union_right _ hx
  | callUnfold id => exact hclosed id
  | dropQuote p => exact Finset.Subset.refl _
  | par _ ih =>
      intro x hx
      simp only [freeChans, Finset.mem_union] at hx ⊢
      exact hx.elim (fun h ↦ Or.inl (ih h)) Or.inr
  | new _ ih =>
      intro x hx
      simp only [freeChans, Finset.mem_erase] at hx ⊢
      exact ⟨hx.1, ih hx.2⟩
  | struct hc₁ _ hc₂ ih =>
      rw [← freeChans_of_cong hc₂, freeChans_of_cong hc₁]
      exact ih

/-- Output barb `P ↓ c!(v)` in the ρ-calculus: `P` is structurally congruent to a parallel
composition exposing a top-level output `c!(v)`. -/
def RhoBarb (callFree : ProcId → Finset Chan) (c : Chan) (v : RhoProc Chan Z ProcId)
    (p : RhoProc Chan Z ProcId) : Prop :=
  ∃ r, RhoCong callFree p (.par (.send c v) r)

/-- Multiset of all top-level exposed `(channel, message)` sends whose channel and payload are
not captured by any enclosing `new` restriction. -/
@[expose]
def exposedSends (callFree : ProcId → Finset Chan) :
    RhoProc Chan Z ProcId → Multiset (Chan × RhoProc Chan Z ProcId)
  | .nil => 0
  | .send c v => {(c, v)}
  | .par p q => exposedSends callFree p + exposedSends callFree q
  | .new x p =>
      (exposedSends callFree p).filter (fun e ↦ x ∉ freeChans callFree (.send e.1 e.2))
  | .ground _ | .var _ | .drop _ | .choice _ | .ite _ _ _ | .call _ => 0

theorem freeChans_subset_of_mem_exposedSends {callFree : ProcId → Finset Chan}
    {p : RhoProc Chan Z ProcId} {c : Chan} {v : RhoProc Chan Z ProcId}
    (h : (c, v) ∈ exposedSends callFree p) :
    freeChans callFree (.send c v) ⊆ freeChans callFree p := by
  cases p with
  | nil | ground _ | var _ | drop _ | choice _ | ite _ _ _ | call _ =>
      simp [exposedSends] at h
  | send c' v' =>
      simp only [exposedSends, Multiset.mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact Finset.Subset.refl _
  | par p q =>
      simp only [exposedSends, Multiset.mem_add] at h
      intro x hx
      simp only [freeChans, Finset.mem_union]
      exact h.elim (fun hp ↦ Or.inl (freeChans_subset_of_mem_exposedSends hp hx))
        (fun hq ↦ Or.inr (freeChans_subset_of_mem_exposedSends hq hx))
  | new y p =>
      simp only [exposedSends, Multiset.mem_filter] at h
      intro x hx
      simp only [freeChans, Finset.mem_erase]
      exact ⟨fun hEq ↦ h.2 (hEq ▸ hx), freeChans_subset_of_mem_exposedSends h.1 hx⟩

theorem exposedSends_of_cong {callFree : ProcId → Finset Chan}
    {p q : RhoProc Chan Z ProcId} (h : RhoCong callFree p q) :
    exposedSends callFree p = exposedSends callFree q := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | par_congr _ _ ih₁ ih₂ => simp only [exposedSends, ih₁, ih₂]
  | new_congr _ ih => simp only [exposedSends, ih]
  | par_comm _ _ => exact add_comm _ _
  | par_assoc _ _ _ => exact add_assoc _ _ _
  | par_nil _ => exact add_zero _
  | new_nil _ => simp [exposedSends]
  | new_idem x p =>
      simp only [exposedSends]
      rw [Multiset.filter_filter]
      congr 1
      ext e
      simp
  | new_swap x y p =>
      simp only [exposedSends]
      rw [Multiset.filter_filter, Multiset.filter_filter]
      congr 1
      ext e
      simp [and_comm]
  | new_extrude hx =>
      rename_i x p q
      simp only [exposedSends, Multiset.filter_add]
      congr 1
      symm
      rw [Multiset.filter_eq_self]
      intro e he hmem
      exact hx (freeChans_subset_of_mem_exposedSends he hmem)

private theorem rhoBarb_of_mem_exposedSends {callFree : ProcId → Finset Chan}
    {p : RhoProc Chan Z ProcId} {c : Chan} {v : RhoProc Chan Z ProcId}
    (h : (c, v) ∈ exposedSends callFree p) :
    RhoBarb callFree c v p := by
  cases p with
  | nil | ground _ | var _ | drop _ | choice _ | ite _ _ _ | call _ =>
      simp [exposedSends] at h
  | send c' v' =>
      simp only [exposedSends, Multiset.mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨.nil, .symm (.par_nil _)⟩
  | par p q =>
      simp only [exposedSends, Multiset.mem_add] at h
      rcases h with hp | hq
      · obtain ⟨r, hr⟩ := rhoBarb_of_mem_exposedSends hp
        exact ⟨.par r q, .trans (.par_congr hr (.refl q)) (.par_assoc (.send c v) r q)⟩
      · obtain ⟨r, hr⟩ := rhoBarb_of_mem_exposedSends hq
        exact ⟨.par p r,
          .trans (.par_comm p q)
            (.trans (.par_congr hr (.refl p))
              (.trans (.par_assoc (.send c v) r p) (.par_congr (.refl _) (.par_comm r p))))⟩
  | new x p =>
      simp only [exposedSends, Multiset.mem_filter] at h
      obtain ⟨r, hr⟩ := rhoBarb_of_mem_exposedSends h.1
      refine ⟨.new x r, .trans (.new_congr hr) ?_⟩
      exact .trans (.new_congr (.par_comm (.send c v) r))
        (.trans (.symm (.new_extrude h.2)) (.par_comm (.new x r) (.send c v)))

theorem rhoBarb_iff_mem_exposedSends {callFree : ProcId → Finset Chan}
    {p : RhoProc Chan Z ProcId} {c : Chan} {v : RhoProc Chan Z ProcId} :
    RhoBarb callFree c v p ↔ (c, v) ∈ exposedSends callFree p := by
  constructor
  · rintro ⟨r, hr⟩
    rw [exposedSends_of_cong hr]
    simp [exposedSends]
  · exact rhoBarb_of_mem_exposedSends

theorem exposedSends_parList (callFree : ProcId → Finset Chan)
    (ps : List (RhoProc Chan Z ProcId)) :
    exposedSends callFree (parList ps) = (ps.map (exposedSends callFree)).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [parList, exposedSends, List.map_cons, List.sum_cons, ih]

theorem exposedSends_parSends (callFree : ProcId → Finset Chan)
    (sends : List (Chan × RhoProc Chan Z ProcId)) :
    exposedSends callFree (parSends sends) = (sends : Multiset _) := by
  induction sends with
  | nil => rfl
  | cons e rest ih =>
      rcases e with ⟨c, m⟩
      simp only [parSends, exposedSends, ih]
      exact Multiset.singleton_add (c, m) (rest : Multiset _)

/-- Build the `BarbedSystem` for a ρ-calculus environment given a barb decoder mapping each
observable barb `μ` to its `(channel, payload)` pair `barbChan μ`. -/
@[expose]
def rhoBarbedSystem {Barb : Type*}
    (defs : ProcId → RhoProc Chan Z ProcId)
    (callFree : ProcId → Finset Chan)
    (barbChan : Barb → Chan × RhoProc Chan Z ProcId) :
    BarbedSystem (RhoProc Chan Z ProcId) Barb :=
  BarbedSystem.ofStep (RhoStep defs callFree)
    (fun p μ ↦ RhoBarb callFree (barbChan μ).1 (barbChan μ).2 p)

section API

@[simp] theorem freeChans_nil (callFree : ProcId → Finset Chan) :
    freeChans (Z := Z) callFree .nil = ∅ := rfl
@[simp] theorem freeChans_ground (callFree : ProcId → Finset Chan) (z : Z) :
    freeChans callFree (.ground z : RhoProc Chan Z ProcId) = ∅ := rfl
@[simp] theorem freeChans_var (callFree : ProcId → Finset Chan) (idx : ℕ) :
    freeChans (Z := Z) callFree (.var idx) = ∅ := rfl
@[simp] theorem freeChans_send (callFree : ProcId → Finset Chan)
    (c : Chan) (m : RhoProc Chan Z ProcId) :
    freeChans callFree (.send c m) = insert c (freeChans callFree m) := rfl
@[simp] theorem freeChans_par (callFree : ProcId → Finset Chan) (p q : RhoProc Chan Z ProcId) :
    freeChans callFree (.par p q) = freeChans callFree p ∪ freeChans callFree q := rfl
@[simp] theorem freeChans_drop (callFree : ProcId → Finset Chan) (p : RhoProc Chan Z ProcId) :
    freeChans callFree (.drop p) = freeChans callFree p := rfl
@[simp] theorem freeChans_new (callFree : ProcId → Finset Chan)
    (c : Chan) (p : RhoProc Chan Z ProcId) :
    freeChans callFree (.new c p) = (freeChans callFree p).erase c := rfl
@[simp] theorem freeChans_choice (callFree : ProcId → Finset Chan)
    (bs : List (List (Chan × Option (RhoProc Chan Z ProcId)) × RhoProc Chan Z ProcId)) :
    freeChans callFree (.choice bs) = freeChans.freeChansBranches callFree bs := rfl
@[simp] theorem freeChans_ite (callFree : ProcId → Finset Chan)
    (b : Bool) (p q : RhoProc Chan Z ProcId) :
    freeChans callFree (.ite b p q) = freeChans callFree p ∪ freeChans callFree q := rfl
@[simp] theorem freeChans_call (callFree : ProcId → Finset Chan) (id : ProcId) :
    freeChans (Z := Z) callFree (.call id) = callFree id := rfl
@[simp] theorem freeChansBranches_nil (callFree : ProcId → Finset Chan) :
    freeChans.freeChansBranches (Z := Z) callFree [] = ∅ := rfl
@[simp] theorem freeChansBranches_cons (callFree : ProcId → Finset Chan)
    (g : List (Chan × Option (RhoProc Chan Z ProcId))) (body : RhoProc Chan Z ProcId)
    (rest : List (List (Chan × Option (RhoProc Chan Z ProcId)) × RhoProc Chan Z ProcId)) :
    freeChans.freeChansBranches callFree ((g, body) :: rest) =
      freeChans.freeChansGuard callFree g ∪ freeChans callFree body ∪
        freeChans.freeChansBranches callFree rest := rfl
@[simp] theorem freeChansGuard_nil (callFree : ProcId → Finset Chan) :
    freeChans.freeChansGuard (Z := Z) callFree [] = ∅ := rfl
@[simp] theorem freeChansGuard_cons_none (callFree : ProcId → Finset Chan)
    (c : Chan) (rest : List (Chan × Option (RhoProc Chan Z ProcId))) :
    freeChans.freeChansGuard callFree ((c, none) :: rest) =
      insert c (freeChans.freeChansGuard callFree rest) := rfl
@[simp] theorem freeChansGuard_cons_some (callFree : ProcId → Finset Chan)
    (c : Chan) (p : RhoProc Chan Z ProcId) (rest : List (Chan × Option (RhoProc Chan Z ProcId))) :
    freeChans.freeChansGuard callFree ((c, some p) :: rest) =
      insert c (freeChans callFree p ∪ freeChans.freeChansGuard callFree rest) := rfl
@[simp] theorem freeChans_forJoin (callFree : ProcId → Finset Chan)
    (g : List (Chan × Option (RhoProc Chan Z ProcId))) (body : RhoProc Chan Z ProcId) :
    freeChans callFree (forJoin g body) =
      freeChans.freeChansGuard callFree g ∪ freeChans callFree body := by
  simp [forJoin]
@[simp] theorem freeChans_forOne_some (callFree : ProcId → Finset Chan)
    (c : Chan) (p body : RhoProc Chan Z ProcId) :
    freeChans callFree (forOne c (some p) body) =
      insert c (freeChans callFree p) ∪ freeChans callFree body := by
  simp [forOne]
@[simp] theorem freeChans_forOne_none (callFree : ProcId → Finset Chan)
    (c : Chan) (body : RhoProc Chan Z ProcId) :
    freeChans callFree (forOne c none body) = insert c (freeChans callFree body) := by
  simp [forOne]

@[simp] theorem exposedSends_nil (callFree : ProcId → Finset Chan) :
    exposedSends (Z := Z) callFree .nil = 0 := rfl
@[simp] theorem exposedSends_ground (callFree : ProcId → Finset Chan) (z : Z) :
    exposedSends callFree (.ground z : RhoProc Chan Z ProcId) = 0 := rfl
@[simp] theorem exposedSends_var (callFree : ProcId → Finset Chan) (idx : ℕ) :
    exposedSends (Z := Z) callFree (.var idx) = 0 := rfl
@[simp] theorem exposedSends_send (callFree : ProcId → Finset Chan)
    (c : Chan) (m : RhoProc Chan Z ProcId) :
    exposedSends callFree (.send c m) = {(c, m)} := rfl
@[simp] theorem exposedSends_par (callFree : ProcId → Finset Chan) (p q : RhoProc Chan Z ProcId) :
    exposedSends callFree (.par p q) = exposedSends callFree p + exposedSends callFree q := rfl
@[simp] theorem exposedSends_drop (callFree : ProcId → Finset Chan) (p : RhoProc Chan Z ProcId) :
    exposedSends callFree (.drop p) = 0 := rfl
@[simp] theorem exposedSends_new (callFree : ProcId → Finset Chan)
    (c : Chan) (p : RhoProc Chan Z ProcId) :
    exposedSends callFree (.new c p) =
      (exposedSends callFree p).filter fun e ↦ c ∉ freeChans callFree (.send e.1 e.2) := rfl
@[simp] theorem exposedSends_choice (callFree : ProcId → Finset Chan)
    (bs : List (List (Chan × Option (RhoProc Chan Z ProcId)) × RhoProc Chan Z ProcId)) :
    exposedSends callFree (.choice bs) = 0 := rfl
@[simp] theorem exposedSends_ite (callFree : ProcId → Finset Chan)
    (b : Bool) (p q : RhoProc Chan Z ProcId) :
    exposedSends callFree (.ite b p q) = 0 := rfl
@[simp] theorem exposedSends_call (callFree : ProcId → Finset Chan) (id : ProcId) :
    exposedSends (Z := Z) callFree (.call id) = 0 := rfl
@[simp] theorem exposedSends_forOne (callFree : ProcId → Finset Chan)
    (c : Chan) (pat : Option (RhoProc Chan Z ProcId)) (body : RhoProc Chan Z ProcId) :
    exposedSends callFree (forOne c pat body) = 0 := rfl
@[simp] theorem exposedSends_forJoin (callFree : ProcId → Finset Chan)
    (g : List (Chan × Option (RhoProc Chan Z ProcId))) (body : RhoProc Chan Z ProcId) :
    exposedSends callFree (forJoin g body) = 0 := rfl

@[simp] theorem rhoBarbedSystem_barb_iff {Barb : Type*}
    (defs : ProcId → RhoProc Chan Z ProcId) (callFree : ProcId → Finset Chan)
    (barbChan : Barb → Chan × RhoProc Chan Z ProcId)
    (p : RhoProc Chan Z ProcId) (μ : Barb) :
    (rhoBarbedSystem defs callFree barbChan).barb p μ ↔
      RhoBarb callFree (barbChan μ).1 (barbChan μ).2 p := Iff.rfl

@[simp] theorem rhoBarbedSystem_step_iff {Barb : Type*}
    (defs : ProcId → RhoProc Chan Z ProcId) (callFree : ProcId → Finset Chan)
    (barbChan : Barb → Chan × RhoProc Chan Z ProcId)
    (p q : RhoProc Chan Z ProcId) :
    (rhoBarbedSystem defs callFree barbChan).Step p q ↔ RhoStep defs callFree p q := Iff.rfl

end API

end Semantics

section SyntaxAPI

variable {Chan : Type u} {Z : Type v} {ProcId : Type w}

@[simp] theorem parList_nil : parList (Chan := Chan) (Z := Z) (ProcId := ProcId) [] = .nil := rfl
@[simp] theorem parList_cons (p : RhoProc Chan Z ProcId) (ps : List (RhoProc Chan Z ProcId)) :
    parList (p :: ps) = .par p (parList ps) := rfl

@[simp] theorem parSends_nil :
    parSends (Chan := Chan) (Z := Z) (ProcId := ProcId) [] = .nil := rfl
@[simp] theorem parSends_cons (e : Chan × RhoProc Chan Z ProcId)
    (rest : List (Chan × RhoProc Chan Z ProcId)) :
    parSends (e :: rest) = .par (.send e.1 e.2) (parSends rest) := rfl

@[simp] theorem sendVars_zero (c : Chan) (base : ℕ) :
    sendVars (Z := Z) (ProcId := ProcId) c base 0 = .nil := rfl
@[simp] theorem sendVars_succ (c : Chan) (base n : ℕ) :
    sendVars (Z := Z) (ProcId := ProcId) c base (n + 1) =
      .par (.send c (.var base)) (sendVars c (base + 1) n) := rfl

theorem forJoin_eq_choice (g : List (Chan × Option (RhoProc Chan Z ProcId)))
    (body : RhoProc Chan Z ProcId) :
    forJoin g body = .choice [(g, body)] := rfl

theorem forOne_eq_choice (c : Chan) (pat : Option (RhoProc Chan Z ProcId))
    (body : RhoProc Chan Z ProcId) :
    forOne c pat body = .choice [([(c, pat)], body)] := rfl

@[simp] theorem substAt_nil_proc (depth : ℕ) (env : List (RhoProc Chan Z ProcId)) :
    substAt depth env (.nil : RhoProc Chan Z ProcId) = .nil := rfl
@[simp] theorem substAt_ground (depth : ℕ) (env : List (RhoProc Chan Z ProcId)) (z : Z) :
    substAt depth env (.ground z : RhoProc Chan Z ProcId) = .ground z := rfl
@[simp] theorem substAt_var_zero (p : RhoProc Chan Z ProcId) (rest : List (RhoProc Chan Z ProcId)) :
    substAt 0 (p :: rest) (.var 0) = p := rfl
@[simp] theorem substAt_send (depth : ℕ) (env : List (RhoProc Chan Z ProcId))
    (c : Chan) (m : RhoProc Chan Z ProcId) :
    substAt depth env (.send c m) = .send c (substAt depth env m) := rfl
@[simp] theorem substAt_par (depth : ℕ) (env : List (RhoProc Chan Z ProcId))
    (p q : RhoProc Chan Z ProcId) :
    substAt depth env (.par p q) = .par (substAt depth env p) (substAt depth env q) := rfl
@[simp] theorem substAt_call (depth : ℕ) (env : List (RhoProc Chan Z ProcId)) (id : ProcId) :
    substAt depth env (.call id) = .call id := rfl

end SyntaxAPI

end RhoProc

end Papers.arxiv_2305_17218
