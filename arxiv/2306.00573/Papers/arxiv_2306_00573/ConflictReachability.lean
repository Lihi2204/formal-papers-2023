module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Maneth, Helmut Seidl, "Checking
   in Polynomial Time whether or not a Regular Tree Language is Deterministic Top-Down",
   arXiv:2306.00573, https://arxiv.org/abs/2306.00573. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00573.Characterization
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.OfFn

/-!
# Sparse DBA Representation, Reachability, and Conflict Closure (`T₀`, `T`)

Formalization of the sparse non-trap transition representation, bottom-up reachability reduction,
one-position neighbor lookup table, and the inductive conflict-reachability sets `T₀` and `T`
from the proof of Theorem 2 (`main.tex:727-783`) of Sebastian Maneth and Helmut Seidl,
*"Checking in Polynomial Time whether or not a Regular Tree Language is Deterministic Top-Down"*
(`arXiv:2306.00573`).

## Main definitions

* `Papers.arxiv_2306_00573.SparseTransition`, `Papers.arxiv_2306_00573.SparseDBA`:
  concrete finite DBA given by its state count `n = |Q|`, symbol arities, final-state vector,
  and explicit list of non-trap transitions `δ` (`m = |δ|`), together with `SparseDBA.automatonSize`
  (`|A| = |Q| + ∑ (k + 1)`, `main.tex:734`), `SparseDBA.maxArity` (`a`), and `SparseDBA.toDBA`.
* `Papers.arxiv_2306_00573.SparseDBA.reachIter`, `SparseDBA.isActive`: bottom-up reachability
  fixpoint and active (reachable-LHS) transition predicate.
* `Papers.arxiv_2306_00573.SparseDBA.replaceState`: one-position replacement table
  `δ_comp(lhs[r][j ↦ q'], sym[r])` (returning `numStates` for the implicit trap state `q_trap`).
* `Papers.arxiv_2306_00573.SparseDBA.ConflictSeed` (`T₀`), `SparseDBA.ConflictStep`,
  `SparseDBA.ConflictClosure` (`T`): inductive context-reachability closure of candidate conflict
  triples (`main.tex:752-777`).

## Main results

* `Papers.arxiv_2306_00573.SparseDBA.reach_eq_reachable_of_sandwich`: any monotone in-place
  `n`-round reachability sweep computes exact DBA reachability.
* `Papers.arxiv_2306_00573.SparseDBA.replaceState_eq_of_unique_diff`: exact 1-difference
  characterization justifying `O(m² a + m a n)` construction of the `replaceState` table.
* `Papers.arxiv_2306_00573.SparseDBA.hasConflict_reduce_complete_iff_conflictClosure`:
  `A.reduce.complete` has a conflict iff `T ∩ (F × F × (Q_comp \ F)) ≠ ∅` (`main.tex:777`).
* `Papers.arxiv_2306_00573.SparseDBA.isDeterministicTopDown_iff_no_conflictClosure`:
  `L(S.toDBA)` is deterministic top-down iff `ConflictClosure S` contains no accepting-accepting-
  rejecting triple.
-/

public section

namespace Papers.arxiv_2306_00573

/-! ### Sparse DBA representation -/

/-- A single explicit non-trap transition `f(q₁, …, qₖ) → q` in a sparse DBA. -/
@[ext]
structure SparseTransition where
  /-- Index of the input symbol `f`. -/
  sym : ℕ
  /-- List of LHS states `q₁, …, qₖ`. -/
  lhs : List ℕ
  /-- RHS target state `q`. -/
  rhs : ℕ
  deriving DecidableEq

/-- A concrete finite deterministic bottom-up tree automaton given by its non-trap transitions
(`main.tex:727-748`). State indices are `0, …, numStates - 1` (`n = |Q|`); transitions absent
from `transitions` (`m = |δ|`) implicitly map to the trap state `numStates`. -/
@[ext]
structure SparseDBA where
  /-- Number of non-trap states `n = |Q|`. -/
  numStates : ℕ
  /-- Arity of each symbol `f ∈ Fin arities.length`. -/
  arities : List ℕ
  /-- Boolean indicator of final states `F ⊆ Fin numStates`. -/
  final : List Bool
  /-- Explicit list of non-trap transitions `δ`. -/
  transitions : List SparseTransition
  /-- `final` has one entry per state. -/
  final_length : final.length = numStates
  /-- Every transition uses a valid symbol, matches its arity, and uses states `< numStates`. -/
  wf_transitions : ∀ t ∈ transitions,
    ∃ hsym : t.sym < arities.length,
      t.lhs.length = arities[t.sym] ∧
      (∀ q ∈ t.lhs, q < numStates) ∧
      t.rhs < numStates
  /-- Determinism: transitions sharing `(sym, lhs)` agree on `rhs`. -/
  deterministic : ∀ t₁ ∈ transitions, ∀ t₂ ∈ transitions,
    t₁.sym = t₂.sym → t₁.lhs = t₂.lhs → t₁.rhs = t₂.rhs

namespace SparseDBA

/-- Maximum arity `a` across all symbols in `Σ` (`main.tex:743-744`). -/
def maxArity (S : SparseDBA) : ℕ :=
  S.arities.foldl max 0

/-- Helper: `foldl max acc l` bounds `acc` and every element of `l`. -/
private theorem le_foldl_max (l : List ℕ) (acc : ℕ) :
    acc ≤ l.foldl max acc ∧ ∀ x ∈ l, x ≤ l.foldl max acc := by
  induction l generalizing acc with
  | nil => exact ⟨le_rfl, fun _ h => by cases h⟩
  | cons a t ih =>
    obtain ⟨h1, h2⟩ := ih (max acc a)
    refine ⟨(le_max_left acc a).trans h1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | ht
    · exact (le_max_right acc x).trans h1
    · exact h2 x ht

/-- Every symbol arity is at most `S.maxArity`. -/
theorem arity_le_maxArity (S : SparseDBA) {i : ℕ} (hi : i < S.arities.length) :
    S.arities[i] ≤ S.maxArity :=
  (le_foldl_max S.arities 0).2 S.arities[i] (List.getElem_mem hi)

/-- Every transition's LHS length is at most `S.maxArity`. -/
theorem lhs_length_le_maxArity (S : SparseDBA) {t : SparseTransition} (ht : t ∈ S.transitions) :
    t.lhs.length ≤ S.maxArity := by
  obtain ⟨hsym, hlen, _, _⟩ := S.wf_transitions t ht
  rw [hlen]
  exact S.arity_le_maxArity hsym

/-- The automaton size `|A| = |Q| + ∑_{t ∈ δ} (k + 1)` (`main.tex:734`). -/
def automatonSize (S : SparseDBA) : ℕ :=
  S.numStates + (S.transitions.map (fun t => t.lhs.length + 1)).sum

/-- Unfolding equation for `S.automatonSize`. -/
theorem automatonSize_eq (S : SparseDBA) :
    S.automatonSize = S.numStates + (S.transitions.map (fun t => t.lhs.length + 1)).sum := by rfl

/-- Number of non-trap transitions is at most `S.automatonSize`. -/
theorem transitions_length_le_automatonSize (S : SparseDBA) :
    S.transitions.length ≤ S.automatonSize := by
  have hsum : ∀ l : List SparseTransition, l.length ≤ (l.map (fun t => t.lhs.length + 1)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih => simp; omega
  have := hsum S.transitions
  simp only [automatonSize]
  omega

/-- Boolean test for membership in `F` (returns `false` for indices `≥ numStates`). -/
@[expose] def isFinal (S : SparseDBA) (q : ℕ) : Bool :=
  S.final.getD q false

/-- For `q < S.numStates`, `S.isFinal q` equals `S.final[q]`. -/
theorem isFinal_eq_getElem (S : SparseDBA) {q : ℕ} (hq : q < S.numStates) :
    S.isFinal q = S.final[q]'(S.final_length ▸ hq) := by
  simp only [isFinal, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (S.final_length ▸ hq), Option.getD_some]

/-- For `q ≥ S.numStates`, `S.isFinal q = false`. -/
theorem isFinal_of_ge (S : SparseDBA) {q : ℕ} (hq : S.numStates ≤ q) :
    S.isFinal q = false := by
  simp only [isFinal, List.getD_eq_getElem?_getD,
    List.getElem?_eq_none (S.final_length ▸ hq), Option.getD_none]

/-- The ranked alphabet `Σ = Fin S.arities.length` of `S`. -/
abbrev alphabet (S : SparseDBA) : RankedAlphabet.{0} where
  Sym := Fin S.arities.length
  arity f := S.arities[f]

/-- Lookup of a transition matching `(f, w)` in `S.transitions`. -/
private def lookupTrans (S : SparseDBA) (f : Fin S.arities.length)
    (w : Fin S.arities[f] → Fin S.numStates) : Option (Fin S.numStates) :=
  match h : S.transitions.find? (fun t => t.sym == f.val && t.lhs == List.ofFn (fun i => (w i).val))
    with
  | none => none
  | some t =>
      have hmem : t ∈ S.transitions := List.mem_of_find?_eq_some h
      some ⟨t.rhs, (S.wf_transitions t hmem).2.2.2⟩

/-- The abstract `DBA` semantics of a `SparseDBA`. -/
def toDBA (S : SparseDBA) : DBA S.alphabet (Fin S.numStates) where
  delta f w := S.lookupTrans f w
  final := {q : Fin S.numStates | S.isFinal q.val = true}

/-- Membership in `S.toDBA.final`. -/
theorem toDBA_mem_final_iff (S : SparseDBA) (q : Fin S.numStates) :
    q ∈ S.toDBA.final ↔ S.isFinal q.val = true := by rfl

/-- Exact transition characterization for `S.toDBA`. -/
theorem toDBA_delta_eq_some_iff (S : SparseDBA) (f : Fin S.arities.length)
    (w : Fin S.arities[f] → Fin S.numStates) (q : Fin S.numStates) :
    S.toDBA.delta f w = some q ↔
      ∃ t ∈ S.transitions,
        t.sym = f.val ∧ t.lhs = List.ofFn (fun i => (w i).val) ∧ t.rhs = q.val := by
  simp only [toDBA, lookupTrans]
  constructor
  · intro h
    split at h
    · cases h
    · rename_i t ht
      have hmem : t ∈ S.transitions := List.mem_of_find?_eq_some ht
      have hpred := List.find?_some ht
      simp only [Bool.and_eq_true, beq_iff_eq] at hpred
      have hq : t.rhs = q.val := congrArg Fin.val (Option.some.inj h)
      exact ⟨t, hmem, hpred.1, hpred.2, hq⟩
  · rintro ⟨t, hmem, hsym, hlhs, hrhs⟩
    have hpred : (t.sym == f.val && t.lhs == List.ofFn (fun i => (w i).val)) = true := by
      simp [hsym, hlhs]
    obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.mp
      ((List.find?_isSome (p := fun t =>
        t.sym == f.val && t.lhs == List.ofFn (fun i => (w i).val))).mpr ⟨t, hmem, hpred⟩)
    split
    · rename_i hnone
      rw [ht'] at hnone; cases hnone
    · rename_i t'' ht''
      have hmem'' : t'' ∈ S.transitions := List.mem_of_find?_eq_some ht''
      have hp'' := List.find?_some ht''
      simp only [Bool.and_eq_true, beq_iff_eq] at hp''
      have heq : t''.rhs = t.rhs := S.deterministic t'' hmem'' t hmem
        (hp''.1.trans hsym.symm) (hp''.2.trans hlhs.symm)
      exact congrArg some (Fin.ext (heq.trans hrhs))

/-! ### Bottom-up reachability fixpoint -/

/-- `d`-step synchronous bottom-up reachability indicator on `S`. -/
@[expose] def reachIter (S : SparseDBA) : ℕ → ℕ → Bool
  | 0, _ => false
  | d + 1, q =>
      S.reachIter d q ||
        S.transitions.any (fun t => t.rhs == q && t.lhs.all (fun p => S.reachIter d p))

/-- `reachIter` at step `0` is identically `false`. -/
theorem reachIter_zero (S : SparseDBA) (q : ℕ) : S.reachIter 0 q = false := rfl

/-- One-step characterization of `reachIter (d + 1)`. -/
theorem reachIter_succ_iff (S : SparseDBA) (d q : ℕ) :
    S.reachIter (d + 1) q = true ↔
      S.reachIter d q = true ∨
        ∃ t ∈ S.transitions, t.rhs = q ∧ ∀ p ∈ t.lhs, S.reachIter d p = true := by
  simp only [reachIter, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true]

/-- `reachIter` is monotone in the iteration count `d`. -/
theorem reachIter_mono (S : SparseDBA) {d : ℕ} {q : ℕ} (h : S.reachIter d q = true) :
    S.reachIter (d + 1) q = true := by
  simp [reachIter, h]

/-- Generalized monotonicity of `reachIter`. -/
theorem reachIter_mono_le (S : SparseDBA) {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) {q : ℕ}
    (h : S.reachIter d₁ q = true) : S.reachIter d₂ q = true := by
  induction hle with
  | refl => exact h
  | step _ ih => exact S.reachIter_mono ih

/-- Every state marked by `reachIter` is `< S.numStates` and genuinely reachable in `S.toDBA`. -/
theorem reachIter_sound (S : SparseDBA) (d q : ℕ) (h : S.reachIter d q = true) :
    ∃ hq : q < S.numStates, S.toDBA.Reachable ⟨q, hq⟩ := by
  induction d generalizing q with
  | zero => simp [reachIter] at h
  | succ d ih =>
    simp only [reachIter, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
      beq_iff_eq, List.all_eq_true] at h
    rcases h with hprev | ⟨t, hmem, hrhs, hlhs⟩
    · exact ih q hprev
    · obtain ⟨hsym, hlen, hlt, hrlt⟩ := S.wf_transitions t hmem
      subst hrhs
      refine ⟨hrlt, ?_⟩
      let f : Fin S.arities.length := ⟨t.sym, hsym⟩
      have hflen : t.lhs.length = S.alphabet.arity f := hlen
      have harg_reach : ∀ i : Fin (S.alphabet.arity f),
          ∃ ti : Tree S.alphabet, S.toDBA.eval ti =
            some ⟨t.lhs[i.val]'(by omega), hlt _ (List.getElem_mem (by omega))⟩ := by
        intro i
        have hmi : t.lhs[i.val]'(by omega) ∈ t.lhs := List.getElem_mem (by omega)
        obtain ⟨hi_lt, hreach⟩ := ih (t.lhs[i.val]'(by omega)) (hlhs _ hmi)
        exact (S.toDBA.reachable_iff _).mp hreach
      choose ts hts using harg_reach
      rw [DBA.reachable_iff]
      refine ⟨.node f ts, (S.toDBA.eval_node_eq_some_iff f ts ⟨t.rhs, hrlt⟩).mpr ?_⟩
      refine ⟨fun i => ⟨t.lhs[i.val]'(by omega), hlt _ (List.getElem_mem (by omega))⟩, hts, ?_⟩
      rw [S.toDBA_delta_eq_some_iff]
      refine ⟨t, hmem, rfl, ?_, rfl⟩
      apply List.ext_getElem
      · simp [hflen]
      · intro i h1 h2
        simp [List.getElem_ofFn]

/-- Once `reachIter` stabilizes for one step, it stays constant forever. -/
private theorem reachIter_const_of_eq (S : SparseDBA) {d : ℕ}
    (heq : ∀ q, S.reachIter (d + 1) q = S.reachIter d q) :
    ∀ k q, S.reachIter (d + k) q = S.reachIter d q := by
  intro k
  induction k with
  | zero => intro q; rfl
  | succ k ih =>
    intro q
    rw [show d + (k + 1) = (d + k) + 1 by omega]
    simp only [reachIter, ih]
    exact heq q

/-- `reachIter` stabilizes by iteration `d = S.numStates`. -/
theorem reachIter_stabilizes (S : SparseDBA) (d : ℕ) (q : ℕ) :
    S.reachIter d q = true → S.reachIter S.numStates q = true := by
  by_cases hle : d ≤ S.numStates
  · exact S.reachIter_mono_le hle
  · have hstab : ∃ k ≤ S.numStates, ∀ x, S.reachIter (k + 1) x = S.reachIter k x := by
      by_contra hno
      push Not at hno
      let cardAt : ℕ → ℕ := fun k =>
        (Finset.univ.filter (fun i : Fin S.numStates => S.reachIter k i.val = true)).card
      have hinc : ∀ k ≤ S.numStates, cardAt k < cardAt (k + 1) := by
        intro k hk
        obtain ⟨x, hx⟩ := hno k hk
        have hfalse : S.reachIter k x = false := by
          cases h1 : S.reachIter k x
          · rfl
          · have h2 := S.reachIter_mono h1
            rw [h1, h2] at hx
            exact False.elim (hx rfl)
        have htrue : S.reachIter (k + 1) x = true := by
          cases h2 : S.reachIter (k + 1) x
          · rw [hfalse, h2] at hx; exact False.elim (hx rfl)
          · rfl
        obtain ⟨hxlt, _⟩ := S.reachIter_sound (k + 1) x htrue
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact S.reachIter_mono hi
        · intro heq
          have hmem : (⟨x, hxlt⟩ : Fin S.numStates) ∈
              Finset.univ.filter (fun i : Fin S.numStates => S.reachIter (k + 1) i.val = true) :=
            by simp [htrue]
          rw [← heq] at hmem
          simp [hfalse] at hmem
      have hge : ∀ k ≤ S.numStates + 1, k ≤ cardAt k := by
        intro k
        induction k with
        | zero => intro _; exact Nat.zero_le _
        | succ k ih =>
          intro hk
          have h1 := ih (by omega)
          have h2 := hinc k (by omega)
          omega
      have hcard_le : cardAt (S.numStates + 1) ≤ S.numStates := by
        calc cardAt (S.numStates + 1)
            ≤ (Finset.univ : Finset (Fin S.numStates)).card := Finset.card_filter_le _ _
          _ = S.numStates := Fintype.card_fin S.numStates
      have hgt := hge (S.numStates + 1) le_rfl
      omega
    obtain ⟨k, hk, hconst⟩ := hstab
    intro hd
    have hd_eq : S.reachIter d q = S.reachIter k q := by
      have : d = k + (d - k) := by omega
      rw [this]
      exact S.reachIter_const_of_eq hconst (d - k) q
    rw [hd_eq] at hd
    exact S.reachIter_mono_le hk hd

/-- Completeness of `reachIter`: every reachable state is marked by `reachIter S.numStates`. -/
theorem reachIter_complete (S : SparseDBA) (t : Tree S.alphabet) (q : Fin S.numStates)
    (heval : S.toDBA.eval t = some q) :
    S.reachIter S.numStates q.val = true := by
  have hex : ∀ (u : Tree S.alphabet) (r : Fin S.numStates),
      S.toDBA.eval u = some r → ∃ d : ℕ, S.reachIter d r.val = true := by
    intro u
    induction u with
    | node f cs ih =>
      intro r hr
      obtain ⟨qs, hcs, hδ⟩ := (S.toDBA.eval_node_eq_some_iff f cs r).mp hr
      have hd : ∀ i : Fin S.arities[f], ∃ d, S.reachIter d (qs i).val = true :=
        fun i => ih i (qs i) (hcs i)
      choose ds hds using hd
      let D : ℕ := (List.ofFn ds).foldl max 0
      have hD : ∀ i : Fin S.arities[f], S.reachIter D (qs i).val = true := by
        intro i
        have hle : ds i ≤ D := by
          have := (le_foldl_max (List.ofFn ds) 0).2 (ds i) (by
            rw [List.mem_ofFn]; exact ⟨i, rfl⟩)
          exact this
        exact S.reachIter_mono_le hle (hds i)
      obtain ⟨tr, htr_mem, hsym, hlhs, hrhs⟩ := (S.toDBA_delta_eq_some_iff f qs r).mp hδ
      refine ⟨D + 1, ?_⟩
      simp only [reachIter, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
        beq_iff_eq, List.all_eq_true]
      right
      refine ⟨tr, htr_mem, hrhs, ?_⟩
      intro p hp
      rw [hlhs, List.mem_ofFn] at hp
      obtain ⟨i, rfl⟩ := hp
      exact hD i
  obtain ⟨d, hd⟩ := hex t q heval
  exact S.reachIter_stabilizes d q.val hd

/-- Exact characterization of reachability via `reachIter S.numStates`. -/
theorem reachIter_iff_reachable (S : SparseDBA) (q : Fin S.numStates) :
    S.reachIter S.numStates q.val = true ↔ S.toDBA.Reachable q := by
  constructor
  · intro h
    obtain ⟨_, hreach⟩ := S.reachIter_sound S.numStates q.val h
    exact hreach
  · intro h
    obtain ⟨t, ht⟩ := (S.toDBA.reachable_iff q).mp h
    exact S.reachIter_complete t q ht

/-- Sandwich lemma for in-place `n`-round reachability sweeps (used directly by WordRAM Phase 0):
any sequence `r : ℕ → ℕ → Bool` starting at `false`, staying sound, monotone across rounds, and
applying every transition whose LHS is already marked computes exact DBA reachability by round
`S.numStates`. -/
theorem reach_eq_reachable_of_sandwich (S : SparseDBA) (r : ℕ → ℕ → Bool)
    (hsound : ∀ d q, r d q = true → ∃ hq : q < S.numStates, S.toDBA.Reachable ⟨q, hq⟩)
    (hmono : ∀ d q, r d q = true → r (d + 1) q = true)
    (hstep : ∀ d, ∀ t ∈ S.transitions, (∀ p ∈ t.lhs, r d p = true) → r (d + 1) t.rhs = true) :
    ∀ q : Fin S.numStates, r S.numStates q.val = true ↔ S.toDBA.Reachable q := by
  have hge : ∀ d q, S.reachIter d q = true → r d q = true := by
    intro d
    induction d with
    | zero => intro q h; simp [reachIter] at h
    | succ d ih =>
      intro q h
      simp only [reachIter, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
        beq_iff_eq, List.all_eq_true] at h
      rcases h with hprev | ⟨t, hmem, hrhs, hlhs⟩
      · exact hmono d q (ih q hprev)
      · subst hrhs
        exact hstep d t hmem (fun p hp => ih p (hlhs p hp))
  intro q
  constructor
  · intro h
    obtain ⟨_, hreach⟩ := hsound S.numStates q.val h
    exact hreach
  · intro h
    exact hge S.numStates q.val ((S.reachIter_iff_reachable q).mpr h)

/-! ### Active transitions and one-position replacement table -/

/-- A transition is *active* iff every state in its LHS is reachable. -/
@[expose] def isActive (S : SparseDBA) (t : SparseTransition) : Bool :=
  t.lhs.all (fun p => S.reachIter S.numStates p)

/-- Characterization of `S.isActive`. -/
theorem isActive_iff (S : SparseDBA) (t : SparseTransition) :
    S.isActive t = true ↔ ∀ p ∈ t.lhs, S.reachIter S.numStates p = true := by
  simp [isActive]

/-- If `t ∈ S.transitions` is active, then its RHS state is also reachable. -/
theorem isActive_rhs_reachable (S : SparseDBA) {t : SparseTransition} (hmem : t ∈ S.transitions)
    (hact : S.isActive t = true) : S.reachIter S.numStates t.rhs = true := by
  have hstep : S.reachIter (S.numStates + 1) t.rhs = true := by
    simp only [reachIter, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
      beq_iff_eq, List.all_eq_true]
    right
    exact ⟨t, hmem, rfl, (S.isActive_iff t).mp hact⟩
  exact S.reachIter_stabilizes (S.numStates + 1) t.rhs hstep

/-- One-position replacement lookup: given transition index `r`, position `j`, and replacement
state `q' < S.numStates`, returns `t_s.rhs` if transition `r` is active and there is an active
transition `t_s` with `t_s.sym = t_r.sym` and `t_s.lhs = t_r.lhs.set j q'`; otherwise returns
`S.numStates` (the implicit trap state `q_trap`). -/
@[expose] def replaceState (S : SparseDBA) (r j q' : ℕ) : ℕ :=
  match S.transitions[r]? with
  | none => S.numStates
  | some tr =>
      if S.isActive tr && decide (j < tr.lhs.length) && decide (q' < S.numStates) then
        match S.transitions.find? (fun ts =>
            S.isActive ts && (ts.sym == tr.sym) && (ts.lhs == tr.lhs.set j q')) with
        | none => S.numStates
        | some ts => ts.rhs
      else
        S.numStates

/-- `replaceState` always returns a value `≤ S.numStates`. -/
theorem replaceState_le (S : SparseDBA) (r j q' : ℕ) :
    S.replaceState r j q' ≤ S.numStates := by
  simp only [replaceState]
  split
  · exact le_rfl
  · rename_i tr htr
    split_ifs
    · split
      · exact le_rfl
      · rename_i ts hts
        exact Nat.le_of_lt (S.wf_transitions ts (List.mem_of_find?_eq_some hts)).2.2.2
    · exact le_rfl

/-- Exact characterization of `replaceState S r j q' = q''` when `q'' < S.numStates`. -/
theorem replaceState_eq_of_lt (S : SparseDBA) {r : ℕ} (hr : r < S.transitions.length)
    (hact : S.isActive S.transitions[r] = true)
    {j : ℕ} (hj : j < S.transitions[r].lhs.length) {q' : ℕ} (hq' : q' < S.numStates)
    {q'' : ℕ} (hq'' : q'' < S.numStates) :
    S.replaceState r j q' = q'' ↔
      ∃ ts ∈ S.transitions, S.isActive ts = true ∧
        ts.sym = S.transitions[r].sym ∧
        ts.lhs = S.transitions[r].lhs.set j q' ∧
        ts.rhs = q'' := by
  simp only [replaceState, List.getElem?_eq_getElem hr, hact, hj, hq', decide_true,
    Bool.and_self, ↓reduceIte]
  constructor
  · intro h
    split at h
    · omega
    · rename_i ts hts
      have hmem := List.mem_of_find?_eq_some hts
      have hp := List.find?_some hts
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      exact ⟨ts, hmem, hp.1.1, hp.1.2, hp.2, h⟩
  · rintro ⟨ts, hmem, hts_act, hsym, hlhs, hrhs⟩
    have hp : (S.isActive ts && (ts.sym == S.transitions[r].sym) &&
        (ts.lhs == S.transitions[r].lhs.set j q')) = true := by
      simp [hts_act, hsym, hlhs]
    obtain ⟨ts', hts'⟩ := Option.isSome_iff_exists.mp
      ((List.find?_isSome (p := fun ts =>
        S.isActive ts && (ts.sym == S.transitions[r].sym) &&
        (ts.lhs == S.transitions[r].lhs.set j q'))).mpr ⟨ts, hmem, hp⟩)
    split
    · rename_i hnone
      rw [hts'] at hnone; cases hnone
    · rename_i ts'' hts''
      have hmem'' := List.mem_of_find?_eq_some hts''
      have hp'' := List.find?_some hts''
      simp only [Bool.and_eq_true, beq_iff_eq] at hp''
      exact (S.deterministic ts'' hmem'' ts hmem
        (hp''.1.2.trans hsym.symm) (hp''.2.trans hlhs.symm)).trans hrhs

/-- Exact characterization of `replaceState S r j q' = S.numStates` (trap state). -/
theorem replaceState_eq_trap_iff (S : SparseDBA) {r : ℕ} (hr : r < S.transitions.length)
    (hact : S.isActive S.transitions[r] = true)
    {j : ℕ} (hj : j < S.transitions[r].lhs.length) {q' : ℕ} (hq' : q' < S.numStates) :
    S.replaceState r j q' = S.numStates ↔
      ∀ ts ∈ S.transitions, S.isActive ts = true →
        ts.sym = S.transitions[r].sym →
        ts.lhs ≠ S.transitions[r].lhs.set j q' := by
  constructor
  · intro h ts hmem hts_act hsym hlhs
    have hrlt : ts.rhs < S.numStates := (S.wf_transitions ts hmem).2.2.2
    have heq := (S.replaceState_eq_of_lt hr hact hj hq' hrlt).mpr
      ⟨ts, hmem, hts_act, hsym, hlhs, rfl⟩
    omega
  · intro hno
    have hle := S.replaceState_le r j q'
    by_contra hne
    have hlt : S.replaceState r j q' < S.numStates := by omega
    obtain ⟨ts, hmem, hts_act, hsym, hlhs, _⟩ := (S.replaceState_eq_of_lt hr hact hj hq' hlt).mp rfl
    exact hno ts hmem hts_act hsym hlhs

/-- Self-replacement returns `tr.rhs`. -/
theorem replaceState_self (S : SparseDBA) {r : ℕ} (hr : r < S.transitions.length)
    (hact : S.isActive S.transitions[r] = true) {j : ℕ} (hj : j < S.transitions[r].lhs.length) :
    S.replaceState r j S.transitions[r].lhs[j] = S.transitions[r].rhs := by
  have hrmem := List.getElem_mem hr
  have hwf := S.wf_transitions _ hrmem
  have hqj : S.transitions[r].lhs[j] < S.numStates := hwf.2.2.1 _ (List.getElem_mem hj)
  refine (S.replaceState_eq_of_lt hr hact hj hqj hwf.2.2.2).mpr
    ⟨S.transitions[r], hrmem, hact, rfl, ?_, rfl⟩
  symm
  exact List.set_getElem_self hj

/-- 1-difference characterization (justifying Phase 1 of the WordRAM algorithm): for `q' ≠ lhs[j]`,
`ts.lhs = tr.lhs.set j q'` iff `ts` and `tr` have the same length, differ at `j` with
`ts.lhs[j] = q'`, and agree at all `l ≠ j`. -/
theorem lhs_eq_set_iff_unique_diff {l₁ l₂ : List ℕ} {j q' : ℕ}
    (hj : j < l₁.length) (hlen : l₂.length = l₁.length) (hne : q' ≠ l₁[j]) :
    l₂ = l₁.set j q' ↔
      l₂[j]'(hlen ▸ hj) = q' ∧
        ∀ (l : ℕ) (hl : l < l₁.length), l ≠ j → l₂[l]'(hlen ▸ hl) = l₁[l] := by
  constructor
  · rintro rfl
    refine ⟨by simp, fun l hl hlj => by simp [List.getElem_set_ne hlj.symm]⟩
  · rintro ⟨hat, hother⟩
    apply List.ext_getElem
    · simp [hlen]
    · intro l hl1 hl2
      have hl : l < l₁.length := by simpa [hlen] using hl1
      by_cases hlj : l = j
      · subst hlj
        simp [hat]
      · simp [hother l hl hlj, List.getElem_set_ne (Ne.symm hlj)]

/-! ### Inductive conflict sets `T₀` and `T` (`main.tex:752-777`) -/

/-- Seed set `T₀` of triples `(q, q', q'')` satisfying Conditions (1)–(3) of Definition 4
on active (reachable) transitions (`main.tex:752-753`). Here `q, q' < S.numStates` and
`q'' ≤ S.numStates` (with `q'' = S.numStates` denoting `q_trap`). -/
@[expose]
def ConflictSeed (S : SparseDBA) (q q' q'' : ℕ) : Prop :=
  ∃ (r s : ℕ) (hr : r < S.transitions.length) (hs : s < S.transitions.length),
    S.isActive S.transitions[r] = true ∧
    S.isActive S.transitions[s] = true ∧
    S.transitions[r].sym = S.transitions[s].sym ∧
    2 ≤ S.transitions[r].lhs.length ∧
    ∃ (j : ℕ) (hj : j < S.transitions[r].lhs.length) (hjs : j < S.transitions[s].lhs.length),
      q = S.transitions[r].rhs ∧
      q' = S.transitions[s].rhs ∧
      q'' = S.replaceState r j S.transitions[s].lhs[j]

/-- Single context-closure transition `(q, q', q'') ↦ (q₁, q'₁, q''₁)` (`main.tex:760-768`),
retaining only transitions where both `q₁` and `q'₁` stay non-trap (`< S.numStates`). -/
@[expose]
def ConflictStep (S : SparseDBA) (q q' q'' q₁ q'₁ q''₁ : ℕ) : Prop :=
  ∃ (r : ℕ) (hr : r < S.transitions.length) (j : ℕ) (hj : j < S.transitions[r].lhs.length),
    S.isActive S.transitions[r] = true ∧
    S.transitions[r].lhs[j] = q ∧
    q₁ = S.transitions[r].rhs ∧
    q'₁ = S.replaceState r j q' ∧
    q'₁ < S.numStates ∧
    q''₁ = if q'' < S.numStates then S.replaceState r j q'' else S.numStates

/-- The inductively defined set `T` of triples reachable from `T₀` via contexts
(`main.tex:756-769`). -/
inductive ConflictClosure (S : SparseDBA) : ℕ → ℕ → ℕ → Prop
  /-- Every seed triple in `T₀` lies in `T`. -/
  | seed {q q' q'' : ℕ} : S.ConflictSeed q q' q'' → S.ConflictClosure q q' q''
  /-- Closure under a single non-trap context step. -/
  | step {q q' q'' q₁ q'₁ q''₁ : ℕ} :
      S.ConflictClosure q q' q'' → S.ConflictStep q q' q'' q₁ q'₁ q''₁ →
      S.ConflictClosure q₁ q'₁ q''₁

/-- Every triple `(q, q', q'') ∈ ConflictClosure S` has `q < n`, `q' < n`, `q'' ≤ n`, and
both `q`, `q'` reachable (and `q''` reachable whenever `q'' < n`). -/
theorem conflictClosure_bounds (S : SparseDBA) {q q' q'' : ℕ} (h : S.ConflictClosure q q' q'') :
    q < S.numStates ∧ q' < S.numStates ∧ q'' ≤ S.numStates ∧
      S.reachIter S.numStates q = true ∧ S.reachIter S.numStates q' = true ∧
      (q'' < S.numStates → S.reachIter S.numStates q'' = true) := by
  induction h with
  | seed hs =>
    obtain ⟨r, s, hr, hs', hract, hsact, _, _, j, hj, hjs, rfl, rfl, rfl⟩ := hs
    have hwfr := S.wf_transitions _ (List.getElem_mem hr)
    have hwfs := S.wf_transitions _ (List.getElem_mem hs')
    refine ⟨hwfr.2.2.2, hwfs.2.2.2, S.replaceState_le r j _,
      S.isActive_rhs_reachable (List.getElem_mem hr) hract,
      S.isActive_rhs_reachable (List.getElem_mem hs') hsact, ?_⟩
    intro hlt
    have hqj : S.transitions[s].lhs[j] < S.numStates := hwfs.2.2.1 _ (List.getElem_mem hjs)
    obtain ⟨ts, hmem, hts_act, _, _, hrhs⟩ :=
      (S.replaceState_eq_of_lt hr hract hj hqj hlt).mp rfl
    exact hrhs ▸ S.isActive_rhs_reachable hmem hts_act
  | step _ hst ih =>
    obtain ⟨r, hr, j, hj, hract, _, rfl, rfl, hq'₁_lt, rfl⟩ := hst
    have hwfr := S.wf_transitions _ (List.getElem_mem hr)
    obtain ⟨_, hq'_lt, _, _, _, _⟩ := ih
    obtain ⟨ts', hmem', hts'_act, _, _, hrhs'⟩ :=
      (S.replaceState_eq_of_lt hr hract hj hq'_lt hq'₁_lt).mp rfl
    refine ⟨hwfr.2.2.2, hq'₁_lt, ?_,
      S.isActive_rhs_reachable (List.getElem_mem hr) hract,
      hrhs' ▸ S.isActive_rhs_reachable hmem' hts'_act, ?_⟩
    · split_ifs
      · exact S.replaceState_le r j _
      · exact le_rfl
    · intro hlt
      split_ifs at hlt ⊢ with hq''_lt
      · obtain ⟨ts'', hmem'', hts''_act, _, _, hrhs''⟩ :=
          (S.replaceState_eq_of_lt hr hract hj hq''_lt hlt).mp rfl
        exact hrhs'' ▸ S.isActive_rhs_reachable hmem'' hts''_act
      · omega

/-- Embedding a triple index `q ≤ S.numStates` (with reachable `q` when `q < S.numStates`)
into the state space `Option {x : Fin S.numStates // S.toDBA.Reachable x}` of
`S.toDBA.reduce.complete`. -/
private def toReducedOpt (S : SparseDBA) (q : ℕ)
    (h : q < S.numStates → S.reachIter S.numStates q = true) :
    Option {x : Fin S.numStates // S.toDBA.Reachable x} :=
  if hlt : q < S.numStates then
    some ⟨⟨q, hlt⟩, (S.reachIter_iff_reachable ⟨q, hlt⟩).mp (h hlt)⟩
  else
    none

/-- Project an optional reduced state to `ℕ`, mapping `none` (`q_trap`) to `S.numStates`. -/
private def optToNat (S : SparseDBA)
    (x : Option {x : Fin S.numStates // S.toDBA.Reachable x}) : ℕ :=
  match x with
  | none => S.numStates
  | some z => z.1.val

/-- Bridge lemma: `S.toDBA.reduce.complete.delta` on an active transition tuple with coordinate `j`
replaced by `toReducedOpt S q' _` equals `some (toReducedOpt S (replaceState S r j q') _)`. -/
private theorem reduce_complete_delta_replace (S : SparseDBA)
    {r : ℕ} (hr : r < S.transitions.length) (hract : S.isActive S.transitions[r] = true)
    {j : ℕ} (hj : j < S.transitions[r].lhs.length)
    (q' : ℕ) (hq' : q' < S.numStates → S.reachIter S.numStates q' = true)
    (hq''_reach : (if q' < S.numStates then S.replaceState r j q' else S.numStates) < S.numStates →
      S.reachIter S.numStates
        (if q' < S.numStates then S.replaceState r j q' else S.numStates) = true) :
    let hwf := S.wf_transitions _ (List.getElem_mem hr)
    let f : Fin S.arities.length := ⟨S.transitions[r].sym, hwf.1⟩
    let w : Fin S.arities[f] → Option {x : Fin S.numStates // S.toDBA.Reachable x} := fun i =>
      let hi : i.val < S.transitions[r].lhs.length := by
        have hflen : S.transitions[r].lhs.length = S.arities[f] := hwf.2.1
        omega
      let qi : ℕ := S.transitions[r].lhs[i.val]
      some ⟨⟨qi, hwf.2.2.1 _ (List.getElem_mem hi)⟩,
        (S.reachIter_iff_reachable _).mp ((S.isActive_iff _).mp hract _ (List.getElem_mem hi))⟩
    let jFin : Fin S.arities[f] := ⟨j, by
      have hflen : S.transitions[r].lhs.length = S.arities[f] := hwf.2.1
      omega⟩
    S.toDBA.reduce.complete.delta f (Function.update w jFin (S.toReducedOpt q' hq')) =
      some (S.toReducedOpt
        (if q' < S.numStates then S.replaceState r j q' else S.numStates) hq''_reach) := by
  intro hwf f w jFin
  have hflen : S.transitions[r].lhs.length = S.arities[f] := hwf.2.1
  rw [DBA.complete_delta]
  congr 1
  by_cases hq'_lt : q' < S.numStates
  · simp only [toReducedOpt, hq'_lt, ↓reduceDIte, ↓reduceIte]
    let u : Fin S.arities[f] → {x : Fin S.numStates // S.toDBA.Reachable x} := fun i =>
      if hji : i = jFin then
        ⟨⟨q', hq'_lt⟩, (S.reachIter_iff_reachable ⟨q', hq'_lt⟩).mp (hq' hq'_lt)⟩
      else
        let hi : i.val < S.transitions[r].lhs.length := by omega
        let qi : ℕ := S.transitions[r].lhs[i.val]
        ⟨⟨qi, hwf.2.2.1 _ (List.getElem_mem hi)⟩,
          (S.reachIter_iff_reachable _).mp ((S.isActive_iff _).mp hract _ (List.getElem_mem hi))⟩
    have hseq : optionSeq (Function.update w jFin
        (some ⟨⟨q', hq'_lt⟩, (S.reachIter_iff_reachable ⟨q', hq'_lt⟩).mp (hq' hq'_lt)⟩)) =
        some u := by
      rw [optionSeq_eq_some_iff]
      intro i
      by_cases hji : i = jFin
      · subst hji; simp [u]
      · rw [Function.update_of_ne hji]
        simp only [w, u, hji, ↓reduceDIte]
    rw [hseq, Option.bind_some]
    have hlist : List.ofFn (fun i => (u i).1.val) = S.transitions[r].lhs.set j q' := by
      apply List.ext_getElem
      · simp [hflen]
      · intro l hl1 hl2
        simp only [List.getElem_ofFn, u]
        by_cases hlj : l = j
        · subst hlj
          have hfin : (⟨l, by simpa using hl1⟩ : Fin S.arities[f]) = jFin := Fin.ext rfl
          simp [hfin]
        · have hfin : (⟨l, by simpa using hl1⟩ : Fin S.arities[f]) ≠ jFin :=
            fun heq => hlj (congrArg Fin.val heq)
          simp [hfin, List.getElem_set_ne (Ne.symm hlj)]
    by_cases hres_lt : S.replaceState r j q' < S.numStates
    · simp only [hres_lt, ↓reduceDIte]
      obtain ⟨ts, hmem, _, hsym, hlhs, hrhs⟩ :=
        (S.replaceState_eq_of_lt hr hract hj hq'_lt hres_lt).mp rfl
      have hδ : S.toDBA.delta f (fun i => (u i).1) = some ⟨S.replaceState r j q', hres_lt⟩ := by
        rw [S.toDBA_delta_eq_some_iff]
        exact ⟨ts, hmem, hsym, hlhs.trans hlist.symm, hrhs⟩
      exact (S.toDBA.reduce_delta_eq_some_iff f u _).mpr hδ
    · simp only [hres_lt, ↓reduceDIte]
      have htrap : S.replaceState r j q' = S.numStates := by
        have := S.replaceState_le r j q'; omega
      have hno := (S.replaceState_eq_trap_iff hr hract hj hq'_lt).mp htrap
      have hnone : S.toDBA.delta f (fun i => (u i).1) = none := by
        cases hδ : S.toDBA.delta f (fun i => (u i).1) with
        | none => rfl
        | some res =>
          obtain ⟨ts, hmem, hsym, hlhs, _⟩ := (S.toDBA_delta_eq_some_iff f _ res).mp hδ
          have hts_act : S.isActive ts = true := by
            rw [S.isActive_iff]
            intro p hp
            rw [hlhs, List.mem_ofFn] at hp
            obtain ⟨i, rfl⟩ := hp
            exact (S.reachIter_iff_reachable (u i).1).mpr (u i).2
          exact False.elim (hno ts hmem hts_act hsym (hlhs.trans hlist))
      exact (S.toDBA.reduce_delta_eq_none_iff f u).mpr hnone
  · simp only [toReducedOpt, hq'_lt, ↓reduceDIte, ↓reduceIte, lt_self_iff_false]
    have hnone : optionSeq (Function.update w jFin none) = none :=
      optionSeq_eq_none_iff.mpr ⟨jFin, by simp⟩
    rw [hnone]
    rfl

/-- **Main bridge for Theorem 2 (`main.tex:777`)**: `S.toDBA.reduce.complete` has a conflict
iff `ConflictClosure S` (`T`) contains a triple `(q, q', q'')` with `q ∈ F`, `q' ∈ F`, and
`q'' ∉ F` (including `q'' = S.numStates`, the trap state). -/
theorem hasConflict_reduce_complete_iff_conflictClosure (S : SparseDBA) :
    S.toDBA.reduce.complete.HasConflict ↔
      ∃ q q' q'' : ℕ, S.ConflictClosure q q' q'' ∧
        q < S.numStates ∧ q' < S.numStates ∧ q'' ≤ S.numStates ∧
        S.isFinal q = true ∧ S.isFinal q' = true ∧
        (q'' = S.numStates ∨ S.isFinal q'' = false) := by
  let B := S.toDBA.reduce.complete
  constructor
  · -- Completeness of `ConflictClosure`: extract `(r, r', r'') ∈ T₀` and push along `c`.
    intro hconf
    obtain ⟨q₀, q'₀, q''₀, hconf'⟩ := B.hasConflict_iff.mp hconf
    obtain ⟨f, hk, c, p, p', j, hδ1, hδ2, hδ3, ⟨rf, hrf, hrc⟩, ⟨rf', hrf', hr'c⟩, hnot⟩ :=
      (B.isConflict_iff q₀ q'₀ q''₀).mp hconf'
    have htrap := S.toDBA.reduce.complete_isTrapState_none
    have hp_some : ∀ i, ∃ u, p i = some u := by
      intro i
      cases hi : p i with
      | none =>
        have hq0 : q₀ = none := Option.some.inj (hδ1.symm.trans (htrap.delta_eq f p ⟨i, hi⟩))
        subst hq0
        exact False.elim (DBA.evalContext_trap_not_final htrap c rf hrf hrc)
      | some u => exact ⟨u, rfl⟩
    have hp'_some : ∀ i, ∃ u, p' i = some u := by
      intro i
      cases hi : p' i with
      | none =>
        have hq'0 : q'₀ = none := Option.some.inj (hδ2.symm.trans (htrap.delta_eq f p' ⟨i, hi⟩))
        subst hq'0
        exact False.elim (DBA.evalContext_trap_not_final htrap c rf' hrf' hr'c)
      | some u => exact ⟨u, rfl⟩
    choose u hu using hp_some
    choose u' hu' using hp'_some
    have hq₀_some : ∃ a, q₀ = some a := by
      cases hq : q₀ with
      | none => exact False.elim (DBA.evalContext_trap_not_final htrap c rf hrf (hq ▸ hrc))
      | some a => exact ⟨a, rfl⟩
    have hq'₀_some : ∃ a', q'₀ = some a' := by
      cases hq' : q'₀ with
      | none => exact False.elim (DBA.evalContext_trap_not_final htrap c rf' hrf' (hq' ▸ hr'c))
      | some a' => exact ⟨a', rfl⟩
    obtain ⟨a, rfl⟩ := hq₀_some
    obtain ⟨a', rfl⟩ := hq'₀_some
    have hδu : S.toDBA.delta f (fun i => (u i).1) = some a.1 := by
      have hp_eq : p = fun i => some (u i) := funext hu
      rw [hp_eq, DBA.complete_delta, optionSeq_some, Option.bind_some] at hδ1
      exact (S.toDBA.reduce_delta_eq_some_iff f u a).mp (Option.some.inj hδ1)
    have hδu' : S.toDBA.delta f (fun i => (u' i).1) = some a'.1 := by
      have hp'_eq : p' = fun i => some (u' i) := funext hu'
      rw [hp'_eq, DBA.complete_delta, optionSeq_some, Option.bind_some] at hδ2
      exact (S.toDBA.reduce_delta_eq_some_iff f u' a').mp (Option.some.inj hδ2)
    obtain ⟨tr, htr_mem, htr_sym, htr_lhs, htr_rhs⟩ :=
      (S.toDBA_delta_eq_some_iff f (fun i => (u i).1) a.1).mp hδu
    obtain ⟨ts, hts_mem, hts_sym, hts_lhs, hts_rhs⟩ :=
      (S.toDBA_delta_eq_some_iff f (fun i => (u' i).1) a'.1).mp hδu'
    obtain ⟨rIdx, hrIdx, htr_eq⟩ := List.mem_iff_getElem.mp htr_mem
    obtain ⟨sIdx, hsIdx, hts_eq⟩ := List.mem_iff_getElem.mp hts_mem
    have hract : S.isActive S.transitions[rIdx] = true := by
      rw [htr_eq, S.isActive_iff]
      intro x hx
      rw [htr_lhs, List.mem_ofFn] at hx
      obtain ⟨i, rfl⟩ := hx
      exact (S.reachIter_iff_reachable (u i).1).mpr (u i).2
    have hsact : S.isActive S.transitions[sIdx] = true := by
      rw [hts_eq, S.isActive_iff]
      intro x hx
      rw [hts_lhs, List.mem_ofFn] at hx
      obtain ⟨i, rfl⟩ := hx
      exact (S.reachIter_iff_reachable (u' i).1).mpr (u' i).2
    have hrlen : S.transitions[rIdx].lhs.length = S.alphabet.arity f := by
      rw [htr_eq, htr_lhs, List.length_ofFn]
    have hslen : S.transitions[sIdx].lhs.length = S.alphabet.arity f := by
      rw [hts_eq, hts_lhs, List.length_ofFn]
    have hjr : j.val < S.transitions[rIdx].lhs.length := by have := j.isLt; omega
    have hjs : j.val < S.transitions[sIdx].lhs.length := by have := j.isLt; omega
    have hq''_eq : S.optToNat q''₀ = S.replaceState rIdx j.val S.transitions[sIdx].lhs[j.val] := by
      have hsj : S.transitions[sIdx].lhs[j.val] = (u' j).1.val := by
        simp [hts_eq, hts_lhs, List.getElem_ofFn]
      rw [hsj]
      have hupd_eq : Function.update p j (p' j) = fun i => some (Function.update u j (u' j) i) := by
        funext i
        by_cases hij : i = j
        · subst hij; simp [hu']
        · simp [Function.update_of_ne hij, hu]
      rw [hupd_eq, DBA.complete_delta, optionSeq_some, Option.bind_some] at hδ3
      have hred_δ := Option.some.inj hδ3
      have hlist_upd : List.ofFn (fun i => (Function.update u j (u' j) i).1.val) =
          S.transitions[rIdx].lhs.set j.val (u' j).1.val := by
        apply List.ext_getElem
        · simp [hrlen]
        · intro l hl1 hl2
          simp only [List.getElem_ofFn]
          by_cases hlj : l = j.val
          · subst hlj
            have hfin : (⟨j.val, by simp⟩ : Fin S.arities[f]) = j := Fin.ext rfl
            simp [hfin]
          · have hfin : (⟨l, by simpa using hl1⟩ : Fin S.arities[f]) ≠ j :=
              fun heq => hlj (congrArg Fin.val heq)
            simp [Function.update_of_ne hfin, List.getElem_set_ne (Ne.symm hlj),
              htr_eq, htr_lhs, List.getElem_ofFn]
      cases hq'' : q''₀ with
      | none =>
        simp only [optToNat]
        symm
        rw [S.replaceState_eq_trap_iff hrIdx hract hjr (u' j).1.isLt]
        intro t'' ht''_mem _ ht''_sym ht''_lhs
        have hδ' : S.toDBA.delta f (fun i => (Function.update u j (u' j) i).1) =
            some ⟨t''.rhs, (S.wf_transitions t'' ht''_mem).2.2.2⟩ := by
          rw [S.toDBA_delta_eq_some_iff]
          exact ⟨t'', ht''_mem, ht''_sym.trans (htr_eq ▸ htr_sym), ht''_lhs.trans hlist_upd.symm,
            rfl⟩
        rw [hq'', S.toDBA.reduce_delta_eq_none_iff] at hred_δ
        rw [hred_δ] at hδ'; cases hδ'
      | some b =>
        simp only [optToNat]
        symm
        rw [S.replaceState_eq_of_lt hrIdx hract hjr (u' j).1.isLt b.1.isLt]
        rw [hq'', S.toDBA.reduce_delta_eq_some_iff] at hred_δ
        obtain ⟨t'', ht''_mem, ht''_sym, ht''_lhs, ht''_rhs⟩ :=
          (S.toDBA_delta_eq_some_iff f _ b.1).mp hred_δ
        have ht''_act : S.isActive t'' = true := by
          rw [S.isActive_iff]
          intro x hx
          rw [ht''_lhs, List.mem_ofFn] at hx
          obtain ⟨i, rfl⟩ := hx
          exact (S.reachIter_iff_reachable _).mpr (Function.update u j (u' j) i).2
        exact ⟨t'', ht''_mem, ht''_act, ht''_sym.trans (htr_eq ▸ htr_sym).symm,
          ht''_lhs.trans hlist_upd, ht''_rhs⟩
    have hseed : S.ConflictClosure a.1.val a'.1.val (S.optToNat q''₀) := by
      apply ConflictClosure.seed
      exact ⟨rIdx, sIdx, hrIdx, hsIdx, hract, hsact,
        (htr_eq ▸ htr_sym).trans (hts_eq ▸ hts_sym).symm,
        by omega, j.val, hjr, hjs,
        (htr_eq ▸ htr_rhs).symm, (hts_eq ▸ hts_rhs).symm, hq''_eq⟩
    -- Push `ConflictClosure` upward through context `c`.
    have hpush : ∀ (d : Context S.alphabet)
        (x x' : {v : Fin S.numStates // S.toDBA.Reachable v})
        (x'' : Option {v : Fin S.numStates // S.toDBA.Reachable v})
        (y y' : {v : Fin S.numStates // S.toDBA.Reachable v})
        (y'' : Option {v : Fin S.numStates // S.toDBA.Reachable v}),
        S.ConflictClosure x.1.val x'.1.val (S.optToNat x'') →
        B.evalContext (some x) d = some (some y) →
        B.evalContext (some x') d = some (some y') →
        B.evalContext x'' d = some y'' →
        S.ConflictClosure y.1.val y'.1.val (S.optToNat y'') := by
      intro d
      induction d with
      | hole =>
        intro x x' x'' y y' y'' hcl h1 h2 h3
        rw [DBA.evalContext_hole] at h1 h2 h3
        have hy : x = y := Option.some.inj (Option.some.inj h1)
        have hy' : x' = y' := Option.some.inj (Option.some.inj h2)
        have hy'' : x'' = y'' := Option.some.inj h3
        subst hy hy' hy''
        exact hcl
      | node g pos sub sibs ih =>
        intro x x' x'' y y' y'' hcl h1 h2 h3
        have hcomp_d : Context.node g pos sub sibs =
            (Context.node g pos .hole sibs).comp sub := by
          simp [Context.comp_node, Context.comp_hole_left]
        rw [hcomp_d, B.evalContext_comp] at h1 h2 h3
        obtain ⟨x_sub, hx_sub⟩ := Option.isSome_iff_exists.mp
          (DBA.evalContext_isSome_of_isComplete S.toDBA.reduce.complete_isComplete (some x) sub)
        obtain ⟨x'_sub, hx'_sub⟩ := Option.isSome_iff_exists.mp
          (DBA.evalContext_isSome_of_isComplete S.toDBA.reduce.complete_isComplete (some x') sub)
        obtain ⟨x''_sub, hx''_sub⟩ := Option.isSome_iff_exists.mp
          (DBA.evalContext_isSome_of_isComplete S.toDBA.reduce.complete_isComplete x'' sub)
        rw [hx_sub, Option.bind_some] at h1
        rw [hx'_sub, Option.bind_some] at h2
        rw [hx''_sub, Option.bind_some] at h3
        cases x_sub with
        | none =>
          have h1' : B.evalContext none (.node g pos .hole sibs) = some none := by
            rw [DBA.evalContext_node]
            have hseq : optionSeq (fun l =>
                if h : l = pos then B.evalContext none .hole else B.eval (sibs ⟨l, h⟩)) =
                some (fun l => if h : l = pos then none
                  else S.toDBA.reduce.eval (sibs ⟨l, h⟩)) := by
              rw [optionSeq_eq_some_iff]
              intro l
              by_cases hl : l = pos
              · simp [hl]
              · simp [hl, B, DBA.complete_eval]
            rw [hseq, Option.bind_some]
            exact htrap.delta_eq g _ ⟨pos, by simp⟩
          rw [h1'] at h1; cases h1
        | some xs =>
          cases x'_sub with
          | none =>
            have h2' : B.evalContext none (.node g pos .hole sibs) = some none := by
              rw [DBA.evalContext_node]
              have hseq : optionSeq (fun l =>
                  if h : l = pos then B.evalContext none .hole else B.eval (sibs ⟨l, h⟩)) =
                  some (fun l => if h : l = pos then none
                    else S.toDBA.reduce.eval (sibs ⟨l, h⟩)) := by
                rw [optionSeq_eq_some_iff]
                intro l
                by_cases hl : l = pos
                · simp [hl]
                · simp [hl, B, DBA.complete_eval]
              rw [hseq, Option.bind_some]
              exact htrap.delta_eq g _ ⟨pos, by simp⟩
            rw [h2'] at h2; cases h2
          | some xs' =>
            have hcl_sub := ih x x' x'' xs xs' x''_sub hcl hx_sub hx'_sub hx''_sub
            have hsib_some : ∀ l : {l : Fin S.arities[g] // l ≠ pos},
                ∃ v, S.toDBA.reduce.eval (sibs l) = some v := by
              intro l
              cases hv : S.toDBA.reduce.eval (sibs l) with
              | none =>
                rw [DBA.evalContext_node] at h1
                have hseq : optionSeq (fun m =>
                    if h : m = pos then B.evalContext (some xs) .hole else B.eval (sibs ⟨m, h⟩)) =
                    some (fun m => if h : m = pos then some xs
                      else S.toDBA.reduce.eval (sibs ⟨m, h⟩)) := by
                  rw [optionSeq_eq_some_iff]
                  intro m
                  by_cases hm : m = pos
                  · simp [hm]
                  · simp [hm, B, DBA.complete_eval]
                rw [hseq, Option.bind_some] at h1
                have hnone := htrap.delta_eq g
                  (fun m => if h : m = pos then some xs else S.toDBA.reduce.eval (sibs ⟨m, h⟩))
                  ⟨l.1, by simp [l.2, hv]⟩
                rw [hnone] at h1; cases h1
              | some v => exact ⟨v, rfl⟩
            choose vs hvs using hsib_some
            let w_g : Fin S.arities[g] → {v : Fin S.numStates // S.toDBA.Reachable v} := fun l =>
              if h : l = pos then xs else vs ⟨l, h⟩
            have heval_one : ∀ (z : Option {v : Fin S.numStates // S.toDBA.Reachable v}),
                B.evalContext z (.node g pos .hole sibs) =
                  B.delta g (Function.update (fun l => some (w_g l)) pos z) := by
              intro z
              rw [DBA.evalContext_node]
              have hseq : optionSeq (fun m =>
                  if h : m = pos then B.evalContext z .hole else B.eval (sibs ⟨m, h⟩)) =
                  some (Function.update (fun l => some (w_g l)) pos z) := by
                rw [optionSeq_eq_some_iff]
                intro m
                by_cases hm : m = pos
                · subst hm; simp
                · simp [hm, w_g, B, DBA.complete_eval, hvs ⟨m, hm⟩]
              rw [hseq, Option.bind_some]
            rw [heval_one] at h1 h2 h3
            have hupd_xs : Function.update (fun l => some (w_g l)) pos (some xs) =
                fun l => some (w_g l) := by
              funext l
              by_cases hl : l = pos
              · subst hl; simp [w_g]
              · simp [Function.update_of_ne hl]
            rw [hupd_xs, DBA.complete_delta, optionSeq_some, Option.bind_some] at h1
            have hδ_g : S.toDBA.delta g (fun l => (w_g l).1) = some y.1 :=
              (S.toDBA.reduce_delta_eq_some_iff g w_g y).mp (Option.some.inj h1)
            obtain ⟨tr, htr_mem, htr_sym, htr_lhs, htr_rhs⟩ :=
              (S.toDBA_delta_eq_some_iff g (fun l => (w_g l).1) y.1).mp hδ_g
            obtain ⟨rIdx, hrIdx, htr_eq⟩ := List.mem_iff_getElem.mp htr_mem
            have hract : S.isActive S.transitions[rIdx] = true := by
              rw [htr_eq, S.isActive_iff]
              intro v hv
              rw [htr_lhs, List.mem_ofFn] at hv
              obtain ⟨l, rfl⟩ := hv
              exact (S.reachIter_iff_reachable (w_g l).1).mpr (w_g l).2
            have hrlen : S.transitions[rIdx].lhs.length = S.alphabet.arity g := by
              rw [htr_eq, htr_lhs, List.length_ofFn]
            have hpos_lt : pos.val < S.transitions[rIdx].lhs.length := by have := pos.isLt; omega
            have hpos_val : S.transitions[rIdx].lhs[pos.val] = xs.1.val := by
              simp [htr_eq, htr_lhs, List.getElem_ofFn, w_g]
            have hlist_upd : ∀ (z : {v : Fin S.numStates // S.toDBA.Reachable v}),
                List.ofFn (fun l => (Function.update w_g pos z l).1.val) =
                  S.transitions[rIdx].lhs.set pos.val z.1.val := by
              intro z
              apply List.ext_getElem
              · simp [hrlen]
              · intro l hl1 hl2
                simp only [List.getElem_ofFn]
                by_cases hlp : l = pos.val
                · subst hlp
                  have hfin : (⟨pos.val, by simp⟩ : Fin S.arities[g]) = pos :=
                    Fin.ext rfl
                  simp [hfin]
                · have hfin : (⟨l, by simpa using hl1⟩ : Fin S.arities[g]) ≠ pos :=
                    fun heq => hlp (congrArg Fin.val heq)
                  simp [Function.update_of_ne hfin, List.getElem_set_ne (Ne.symm hlp),
                    htr_eq, htr_lhs, List.getElem_ofFn]
            have hy'_eq : y'.1.val = S.replaceState rIdx pos.val xs'.1.val := by
              have hupd' : Function.update (fun l => some (w_g l)) pos (some xs') =
                  fun l => some (Function.update w_g pos xs' l) := by
                funext l
                by_cases hl : l = pos
                · subst hl; simp
                · simp [Function.update_of_ne hl]
              rw [hupd', DBA.complete_delta, optionSeq_some, Option.bind_some] at h2
              have hδ2' := (S.toDBA.reduce_delta_eq_some_iff g _ y').mp (Option.some.inj h2)
              obtain ⟨ts', hts'_mem, hts'_sym, hts'_lhs, hts'_rhs⟩ :=
                (S.toDBA_delta_eq_some_iff g _ y'.1).mp hδ2'
              have hts'_act : S.isActive ts' = true := by
                rw [S.isActive_iff]
                intro v hv
                rw [hts'_lhs, List.mem_ofFn] at hv
                obtain ⟨l, rfl⟩ := hv
                exact (S.reachIter_iff_reachable _).mpr (Function.update w_g pos xs' l).2
              symm
              exact (S.replaceState_eq_of_lt hrIdx hract hpos_lt xs'.1.isLt y'.1.isLt).mpr
                ⟨ts', hts'_mem, hts'_act, hts'_sym.trans (htr_eq ▸ htr_sym).symm,
                  hts'_lhs.trans (hlist_upd xs'), hts'_rhs⟩
            have hy''_eq : S.optToNat y'' =
                if S.optToNat x''_sub < S.numStates
                then S.replaceState rIdx pos.val (S.optToNat x''_sub)
                else S.numStates := by
              cases x''_sub with
              | none =>
                simp only [optToNat, lt_self_iff_false, ↓reduceIte]
                have hnone := htrap.delta_eq g
                  (Function.update (fun l => some (w_g l)) pos none) ⟨pos, by simp⟩
                rw [hnone] at h3
                have hy''_none : y'' = none := Option.some.inj h3.symm
                simp [hy''_none]
              | some xs'' =>
                simp only [optToNat, xs''.1.isLt, ↓reduceIte]
                have hupd'' : Function.update (fun l => some (w_g l)) pos (some xs'') =
                    fun l => some (Function.update w_g pos xs'' l) := by
                  funext l
                  by_cases hl : l = pos
                  · subst hl; simp
                  · simp [Function.update_of_ne hl]
                rw [hupd'', DBA.complete_delta, optionSeq_some, Option.bind_some] at h3
                have hred_3 := Option.some.inj h3
                cases y'' with
                | none =>
                  symm
                  rw [S.replaceState_eq_trap_iff hrIdx hract hpos_lt xs''.1.isLt]
                  intro ts'' hts''_mem _ hts''_sym hts''_lhs
                  have hδ'' : S.toDBA.delta g (fun l => (Function.update w_g pos xs'' l).1) =
                      some ⟨ts''.rhs, (S.wf_transitions ts'' hts''_mem).2.2.2⟩ := by
                    rw [S.toDBA_delta_eq_some_iff]
                    exact ⟨ts'', hts''_mem, hts''_sym.trans (htr_eq ▸ htr_sym),
                      hts''_lhs.trans (hlist_upd xs'').symm, rfl⟩
                  rw [S.toDBA.reduce_delta_eq_none_iff] at hred_3
                  rw [hred_3] at hδ''; cases hδ''
                | some ys'' =>
                  rw [S.toDBA.reduce_delta_eq_some_iff] at hred_3
                  obtain ⟨ts'', hts''_mem, hts''_sym, hts''_lhs, hts''_rhs⟩ :=
                    (S.toDBA_delta_eq_some_iff g _ ys''.1).mp hred_3
                  have hts''_act : S.isActive ts'' = true := by
                    rw [S.isActive_iff]
                    intro v hv
                    rw [hts''_lhs, List.mem_ofFn] at hv
                    obtain ⟨l, rfl⟩ := hv
                    exact (S.reachIter_iff_reachable _).mpr (Function.update w_g pos xs'' l).2
                  symm
                  exact (S.replaceState_eq_of_lt hrIdx hract hpos_lt xs''.1.isLt ys''.1.isLt).mpr
                    ⟨ts'', hts''_mem, hts''_act, hts''_sym.trans (htr_eq ▸ htr_sym).symm,
                      hts''_lhs.trans (hlist_upd xs''), hts''_rhs⟩
            exact ConflictClosure.step hcl_sub
              ⟨rIdx, hrIdx, pos.val, hpos_lt, hract, hpos_val,
                (htr_eq ▸ htr_rhs).symm, hy'_eq, y'.1.isLt, hy''_eq⟩
    rw [DBA.complete_final] at hrf hrf'
    obtain ⟨yf, hyf, rfl⟩ := hrf
    obtain ⟨yf', hyf', rfl⟩ := hrf'
    obtain ⟨yf'', hyf''⟩ := Option.isSome_iff_exists.mp
      (DBA.evalContext_isSome_of_isComplete S.toDBA.reduce.complete_isComplete q''₀ c)
    have hcl_end := hpush c a a' q''₀ yf yf' yf'' hseed hrc hr'c hyf''
    rw [DBA.reduce_final, Set.mem_ofPred_eq, S.toDBA_mem_final_iff] at hyf hyf'
    refine ⟨yf.1.val, yf'.1.val, S.optToNat yf'',
      hcl_end, yf.1.isLt, yf'.1.isLt, ?_, hyf, hyf', ?_⟩
    · cases yf'' with
      | none => exact le_rfl
      | some z => exact Nat.le_of_lt z.1.isLt
    · cases yf'' with
      | none => exact Or.inl rfl
      | some z =>
        right
        simp only [optToNat]
        cases hz : S.isFinal z.1.val with
        | false => rfl
        | true =>
          have hz_fin : some z ∈ B.final := by
            rw [DBA.complete_final]
            exact ⟨z, by rw [DBA.reduce_final, Set.mem_ofPred_eq, S.toDBA_mem_final_iff]; exact hz,
              rfl⟩
          exact False.elim (hnot (some z) hz_fin hyf'')
  · -- Soundness of `ConflictClosure`: build an explicit context `c` by induction on `T`.
    rintro ⟨q, q', q'', hcl, hq_lt, hq'_lt, _, hfq, hfq', hnotf⟩
    have hbuild : ∀ {a a' a'' : ℕ} (h : S.ConflictClosure a a' a''),
        let hb := S.conflictClosure_bounds h
        ∃ (f : S.alphabet.Sym) (_ : 2 ≤ S.alphabet.arity f) (c : Context S.alphabet)
          (p p' : Fin (S.alphabet.arity f) → Option {x : Fin S.numStates // S.toDBA.Reachable x})
          (j : Fin (S.alphabet.arity f))
          (s s' s'' : Option {x : Fin S.numStates // S.toDBA.Reachable x}),
          B.delta f p = some s ∧
          B.delta f p' = some s' ∧
          B.delta f (Function.update p j (p' j)) = some s'' ∧
          B.evalContext s c = some (S.toReducedOpt a (fun _ => hb.2.2.2.1)) ∧
          B.evalContext s' c = some (S.toReducedOpt a' (fun _ => hb.2.2.2.2.1)) ∧
          B.evalContext s'' c = some (S.toReducedOpt a'' hb.2.2.2.2.2) := by
      intro a a' a'' h
      induction h with
      | seed hseed =>
        intro hb
        obtain ⟨r, s, hr, hs, hract, hsact, hsym, hk2, j, hj, hjs, ha, ha', ha''⟩ := hseed
        have hwfr := S.wf_transitions _ (List.getElem_mem hr)
        have hwfs := S.wf_transitions _ (List.getElem_mem hs)
        let f : Fin S.arities.length := ⟨S.transitions[r].sym, hwfr.1⟩
        have hflen_r : S.transitions[r].lhs.length = S.arities[f] := hwfr.2.1
        have hflen_s : S.transitions[s].lhs.length = S.arities[f] := by
          have := hwfs.2.1
          simpa [f, hsym] using this
        have hf2 : 2 ≤ S.arities[f] := by omega
        let p : Fin S.arities[f] → Option {x : Fin S.numStates // S.toDBA.Reachable x} := fun i =>
          let hi : i.val < S.transitions[r].lhs.length := by omega
          let qi := S.transitions[r].lhs[i.val]
          some ⟨⟨qi, hwfr.2.2.1 _ (List.getElem_mem hi)⟩,
            (S.reachIter_iff_reachable _).mp ((S.isActive_iff _).mp hract _ (List.getElem_mem hi))⟩
        let p' : Fin S.arities[f] → Option {x : Fin S.numStates // S.toDBA.Reachable x} := fun i =>
          let hi : i.val < S.transitions[s].lhs.length := by omega
          let qi := S.transitions[s].lhs[i.val]
          some ⟨⟨qi, hwfs.2.2.1 _ (List.getElem_mem hi)⟩,
            (S.reachIter_iff_reachable _).mp ((S.isActive_iff _).mp hsact _ (List.getElem_mem hi))⟩
        let jFin : Fin S.arities[f] := ⟨j, by omega⟩
        have hδ1 : B.delta f p = some (S.toReducedOpt _ (fun _ => hb.2.2.2.1)) := by
          have hδ1' : S.toDBA.reduce.complete.delta f p =
              some (S.toReducedOpt S.transitions[r].rhs
                (fun _ => S.isActive_rhs_reachable (List.getElem_mem hr) hract)) := by
            let u : Fin S.arities[f] → {x : Fin S.numStates // S.toDBA.Reachable x} := fun i =>
              let hi : i.val < S.transitions[r].lhs.length := by omega
              ⟨⟨S.transitions[r].lhs[i.val], hwfr.2.2.1 _ (List.getElem_mem hi)⟩,
                (S.reachIter_iff_reachable _).mp
                  ((S.isActive_iff _).mp hract _ (List.getElem_mem hi))⟩
            have hseq : optionSeq p = some u := by
              rw [optionSeq_eq_some_iff]
              intro i
              rfl
            rw [DBA.complete_delta, hseq, Option.bind_some]
            have hδr : S.toDBA.delta f (fun i => (u i).1) =
                some ⟨S.transitions[r].rhs, hwfr.2.2.2⟩ := by
              rw [S.toDBA_delta_eq_some_iff]
              refine ⟨S.transitions[r], List.getElem_mem hr, rfl, ?_, rfl⟩
              apply List.ext_getElem
              · simp [hflen_r]
              · intro l hl1 hl2; simp [u, List.getElem_ofFn]
            simp only [toReducedOpt, hwfr.2.2.2, ↓reduceDIte]
            congr 1
            exact (S.toDBA.reduce_delta_eq_some_iff f u _).mpr hδr
          simpa [B, ha] using hδ1'
        have hδ2 : B.delta f p' = some (S.toReducedOpt _ (fun _ => hb.2.2.2.2.1)) := by
          have hδ2' : S.toDBA.reduce.complete.delta f p' =
              some (S.toReducedOpt S.transitions[s].rhs
                (fun _ => S.isActive_rhs_reachable (List.getElem_mem hs) hsact)) := by
            let u' : Fin S.arities[f] → {x : Fin S.numStates // S.toDBA.Reachable x} := fun i =>
              let hi : i.val < S.transitions[s].lhs.length := by omega
              ⟨⟨S.transitions[s].lhs[i.val], hwfs.2.2.1 _ (List.getElem_mem hi)⟩,
                (S.reachIter_iff_reachable _).mp
                  ((S.isActive_iff _).mp hsact _ (List.getElem_mem hi))⟩
            have hseq : optionSeq p' = some u' := by
              rw [optionSeq_eq_some_iff]
              intro i
              rfl
            rw [DBA.complete_delta, hseq, Option.bind_some]
            have hδs : S.toDBA.delta f (fun i => (u' i).1) =
                some ⟨S.transitions[s].rhs, hwfs.2.2.2⟩ := by
              rw [S.toDBA_delta_eq_some_iff]
              refine ⟨S.transitions[s], List.getElem_mem hs, hsym.symm, ?_, rfl⟩
              apply List.ext_getElem
              · simp [hflen_s]
              · intro l hl1 hl2; simp [u', List.getElem_ofFn]
            simp only [toReducedOpt, hwfs.2.2.2, ↓reduceDIte]
            congr 1
            exact (S.toDBA.reduce_delta_eq_some_iff f u' _).mpr hδs
          simpa [B, ha'] using hδ2'
        have hδ3 : B.delta f (Function.update p jFin (p' jFin)) =
            some (S.toReducedOpt _ hb.2.2.2.2.2) := by
          have hlt : S.transitions[s].lhs[j] < S.numStates := hwfs.2.2.1 _ (List.getElem_mem hjs)
          have hrep := S.reduce_complete_delta_replace hr hract hj
            S.transitions[s].lhs[j]
            (fun _ => (S.isActive_iff _).mp hsact _ (List.getElem_mem hjs))
            (by simpa [hlt, ha''] using hb.2.2.2.2.2)
          have hp'j : p' jFin = S.toReducedOpt S.transitions[s].lhs[j]
              (fun _ => (S.isActive_iff _).mp hsact _ (List.getElem_mem hjs)) := by
            simp [p', jFin, toReducedOpt, hlt]
          simpa [B, p, jFin, hp'j, hlt, ha''] using hrep
        exact ⟨f, hf2, .hole, p, p', jFin,
          S.toReducedOpt _ (fun _ => hb.2.2.2.1),
          S.toReducedOpt _ (fun _ => hb.2.2.2.2.1),
          S.toReducedOpt _ hb.2.2.2.2.2,
          hδ1, hδ2, hδ3, DBA.evalContext_hole _ _, DBA.evalContext_hole _ _,
          DBA.evalContext_hole _ _⟩
      | @step x₀ x₀' x₀'' y₀ y₀' y₀'' hprev hst ih =>
        intro hb
        obtain ⟨f, hf2, c, p, p', j, s, s', s'', hδ1, hδ2, hδ3, hc1, hc2, hc3⟩ := ih
        obtain ⟨r, hr, pos, hpos, hract, hlhs_pos, hq1, hq'1, hq'1_lt, hq''1⟩ := hst
        have hprev_b := S.conflictClosure_bounds hprev
        have hwfr := S.wf_transitions _ (List.getElem_mem hr)
        let g : Fin S.arities.length := ⟨S.transitions[r].sym, hwfr.1⟩
        have hflen_g : S.transitions[r].lhs.length = S.arities[g] := hwfr.2.1
        let posFin : Fin S.arities[g] := ⟨pos, by omega⟩
        have hsib_ex : ∀ l : {l : Fin S.arities[g] // l ≠ posFin},
            ∃ tl : Tree S.alphabet,
              S.toDBA.reduce.eval tl =
                some ⟨⟨S.transitions[r].lhs[l.1.val]'(by omega),
                  hwfr.2.2.1 _ (List.getElem_mem (by omega))⟩,
                  (S.reachIter_iff_reachable _).mp
                    ((S.isActive_iff _).mp hract _
                      (List.getElem_mem (by omega)))⟩ := by
          intro l
          exact (S.toDBA.reduce.reachable_iff _).mp
            ((S.toDBA.reduce.isReduced_iff.mp S.toDBA.reduce_isReduced) _)
        choose sibs hsibs using hsib_ex
        let c_new : Context S.alphabet := (Context.node g posFin .hole sibs).comp c
        let w : Fin S.arities[g] → Option {x : Fin S.numStates // S.toDBA.Reachable x} := fun l =>
          let hl : l.val < S.transitions[r].lhs.length := by omega
          some ⟨⟨S.transitions[r].lhs[l.val], hwfr.2.2.1 _ (List.getElem_mem hl)⟩,
            (S.reachIter_iff_reachable _).mp ((S.isActive_iff _).mp hract _ (List.getElem_mem hl))⟩
        have heval_wrap : ∀ (z : Option {x : Fin S.numStates // S.toDBA.Reachable x}),
            B.evalContext z (.node g posFin .hole sibs) =
              B.delta g (Function.update w posFin z) := by
          intro z
          rw [DBA.evalContext_node]
          have hseq : optionSeq (fun l =>
              if h : l = posFin then B.evalContext z .hole else B.eval (sibs ⟨l, h⟩)) =
              some (Function.update w posFin z) := by
            rw [optionSeq_eq_some_iff]
            intro l
            by_cases hl : l = posFin
            · subst hl; simp
            · rw [Function.update_of_ne hl]
              simp only [w, B, DBA.complete_eval, hsibs ⟨l, hl⟩, hl, ↓reduceDIte]
          rw [hseq, Option.bind_some]
        refine ⟨f, hf2, c_new, p, p', j, s, s', s'', hδ1, hδ2, hδ3, ?_, ?_, ?_⟩
        · rw [B.evalContext_comp, hc1, Option.bind_some, heval_wrap]
          have hlt : x₀ < S.numStates := hprev_b.1
          have hval_eq :
              (if x₀ < S.numStates then S.replaceState r pos x₀ else S.numStates) = y₀ := by
            simp only [hlt, ↓reduceIte]
            rw [← hlhs_pos, S.replaceState_self hr hract hpos, ← hq1]
          have hrep := S.reduce_complete_delta_replace hr hract hpos
            x₀ (fun _ => hprev_b.2.2.2.1) (by rw [hval_eq]; exact fun _ => hb.2.2.2.1)
          simpa [B, w, posFin, hval_eq] using hrep
        · rw [B.evalContext_comp, hc2, Option.bind_some, heval_wrap]
          have hlt : x₀' < S.numStates := hprev_b.2.1
          have hrep := S.reduce_complete_delta_replace hr hract hpos
            x₀' (fun _ => hprev_b.2.2.2.2.1)
            (by simpa [hlt, ← hq'1] using fun _ => hb.2.2.2.2.1)
          simpa [B, w, posFin, hlt, ← hq'1] using hrep
        · rw [B.evalContext_comp, hc3, Option.bind_some, heval_wrap]
          have hrep := S.reduce_complete_delta_replace hr hract hpos
            x₀'' hprev_b.2.2.2.2.2
            (by simpa [← hq''1] using hb.2.2.2.2.2)
          simpa [B, w, posFin, ← hq''1] using hrep
    obtain ⟨f, hf2, c, p, p', j, s, s', s'', hδ1, hδ2, hδ3, hc1, hc2, hc3⟩ := hbuild hcl
    have hb := S.conflictClosure_bounds hcl
    rw [B.hasConflict_iff]
    refine ⟨s, s', s'', (B.isConflict_iff s s' s'').mpr
      ⟨f, hf2, c, p, p', j, hδ1, hδ2, hδ3, ?_, ?_, ?_⟩⟩
    · refine ⟨S.toReducedOpt q (fun _ => hb.2.2.2.1), ?_, hc1⟩
      simp only [B, DBA.complete_final, toReducedOpt, hq_lt, ↓reduceDIte]
      exact ⟨_, by rw [DBA.reduce_final, Set.mem_ofPred_eq, S.toDBA_mem_final_iff]; exact hfq, rfl⟩
    · refine ⟨S.toReducedOpt q' (fun _ => hb.2.2.2.2.1), ?_, hc2⟩
      simp only [B, DBA.complete_final, toReducedOpt, hq'_lt, ↓reduceDIte]
      exact ⟨_, by rw [DBA.reduce_final, Set.mem_ofPred_eq, S.toDBA_mem_final_iff]; exact hfq', rfl⟩
    · intro r'' hr'' heq
      rw [hc3] at heq
      have hr''_eq := Option.some.inj heq
      subst hr''_eq
      rw [DBA.complete_final] at hr''
      obtain ⟨z, hz, hz_eq⟩ := hr''
      rw [DBA.reduce_final, Set.mem_ofPred_eq, S.toDBA_mem_final_iff] at hz
      rcases hnotf with rfl | hfalse
      · simp [toReducedOpt] at hz_eq
      · by_cases hlt : q'' < S.numStates
        · simp only [toReducedOpt, hlt, ↓reduceDIte, Option.some.injEq] at hz_eq
          have hval : z.1.val = q'' := congrArg (fun x => x.1.val) hz_eq
          rw [hval, hfalse] at hz
          cases hz
        · simp [toReducedOpt, hlt] at hz_eq

/-- Combining Theorem 1 with `hasConflict_reduce_complete_iff_conflictClosure`: the language
`L(S.toDBA)` is deterministic top-down iff `ConflictClosure S` contains no triple in
`F × F × (Q_comp \ F)`. -/
theorem isDeterministicTopDown_iff_no_conflictClosure (S : SparseDBA) :
    IsDeterministicTopDown S.toDBA.language ↔
      ¬ ∃ q q' q'' : ℕ, S.ConflictClosure q q' q'' ∧
        q < S.numStates ∧ q' < S.numStates ∧ q'' ≤ S.numStates ∧
        S.isFinal q = true ∧ S.isFinal q' = true ∧
        (q'' = S.numStates ∨ S.isFinal q'' = false) := by
  have : Finite (Fin S.numStates) := Finite.intro (Equiv.refl _)
  rw [S.toDBA.isDeterministicTopDown_iff_not_reduce_complete_hasConflict,
    S.hasConflict_reduce_complete_iff_conflictClosure]

/-- BFS completeness lemma (bridge for WordRAM Phase 3): any set `vis` containing `ConflictSeed`,
contained in `ConflictClosure`, and closed under `ConflictStep` equals `ConflictClosure`. -/
theorem bfs_eq_conflictClosure (S : SparseDBA) (vis : ℕ → ℕ → ℕ → Prop)
    (hsound : ∀ q q' q'', vis q q' q'' → S.ConflictClosure q q' q'')
    (hseed : ∀ q q' q'', S.ConflictSeed q q' q'' → vis q q' q'')
    (hstep : ∀ q q' q'' q₁ q'₁ q''₁,
      vis q q' q'' → S.ConflictStep q q' q'' q₁ q'₁ q''₁ → vis q₁ q'₁ q''₁) :
    ∀ q q' q'', vis q q' q'' ↔ S.ConflictClosure q q' q'' := by
  intro q q' q''
  refine ⟨hsound q q' q'', ?_⟩
  intro h
  induction h with
  | seed hs => exact hseed _ _ _ hs
  | step _ hst ih => exact hstep _ _ _ _ _ _ ih hst

end SparseDBA

end Papers.arxiv_2306_00573

end
