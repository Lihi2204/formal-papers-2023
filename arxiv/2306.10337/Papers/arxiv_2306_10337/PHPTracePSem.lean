module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randal E. Bryant, "Notes on "Bounds on
   BDD-Based Bucket Elimination''", arXiv:2306.10337, https://arxiv.org/abs/2306.10337. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_10337.Pigeonhole
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Semantic Functions and `BVar` Invariants for P-Bucket Elimination on `PHPₙ`

This module defines the semantic Boolean functions appearing during pigeon-major (P-bucket)
BDD-based bucket elimination on `phpCNF n`, proves the initial bucket partition under
`pigeonMajorOrder n`, establishes the algebraic existential-quantification step identities and
boundary identifications with `holeElimFn`, and proves the `BVar` persistence lemmas used by
`Papers.arxiv_2306_10337.PHPTraceP`.

## Main definitions

* `Papers.arxiv_2306_10337.holeElimFn`: post-hole-elimination function `F_t`.
* `Papers.arxiv_2306_10337.pHole0StageFn`, `Papers.arxiv_2306_10337.pStageFn`,
  `Papers.arxiv_2306_10337.pLastHoleFn`, `Papers.arxiv_2306_10337.holeClausesPrefix`:
  intermediate semantic functions along the P-bucket elimination trace.
* `Papers.arxiv_2306_10337.IsPTraceFn`: classification predicate for P-bucket trace functions.
* `Papers.arxiv_2306_10337.pBucketInitClauses`: initial clauses routed to each bucket under
  `pigeonMajorOrder n`.

## Main results

* `Papers.arxiv_2306_10337.initBuckets_phpCNF_pigeonMajor`: exact initial buckets of
  `phpCNF n` under `pigeonMajorOrder n`.
* `Papers.arxiv_2306_10337.exists_pHole0_step`, `Papers.arxiv_2306_10337.exists_pStage_step`,
  `Papers.arxiv_2306_10337.exists_pLastHole_step`: exact existential-quantification step
  identities across the three P-bucket regimes.
* `Papers.arxiv_2306_10337.pHole0_acc_bvar`, `Papers.arxiv_2306_10337.pHole0_stage_bvar`,
  `Papers.arxiv_2306_10337.holeElimFn_bvar`, `Papers.arxiv_2306_10337.pStage_acc_bvar`,
  `Papers.arxiv_2306_10337.pLastHole_acc_bvar`: `BVar` persistence lemmas.
-/

public section

namespace Papers.arxiv_2306_10337

open Cslib.Logic.PL

/-! ### General ROBDD fold and `BVar` helpers -/

/-- Folding `OBDD.and` across a list computes the conjunction of all evaluations. -/
theorem eval_foldl_and {V : Type*} {m : ℕ} [DecidableEq V] (bddOrder : V ≃ Fin m)
    (u₀ : OBDD V) (l : List (OBDD V)) (σ : V → Bool) :
    (l.foldl (OBDD.and bddOrder) u₀).eval σ = (u₀.eval σ && l.all fun u => u.eval σ) := by
  induction l generalizing u₀ with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, List.all_cons, ih, OBDD.eval_and, Bool.and_assoc]

/-- Folding `OBDD.and` across a list of ROBDDs yields an ROBDD. -/
theorem isROBDD_foldl_and {V : Type*} {m : ℕ} [DecidableEq V] (bddOrder : V ≃ Fin m)
    {u₀ : OBDD V} {l : List (OBDD V)} (hu₀ : u₀.IsROBDD bddOrder)
    (hl : ∀ u ∈ l, u.IsROBDD bddOrder) :
    (l.foldl (OBDD.and bddOrder) u₀).IsROBDD bddOrder := by
  induction l generalizing u₀ with
  | nil => exact hu₀
  | cons a as ih =>
    exact ih (OBDD.isROBDD_and hu₀ (hl a List.mem_cons_self))
      (fun u hu => hl u (List.mem_cons_of_mem _ hu))

/-- Semantic criterion for `BVar`: an ROBDD `u` has `BVar = x` whenever `u.eval` depends on `x`
and is independent of every variable `y` strictly preceding `x` in `bucketOrder`. -/
theorem bvar_eq_of_depends_and_min {V : Type*} {m : ℕ} [DecidableEq V]
    {bddOrder bucketOrder : V ≃ Fin m} {u : OBDD V} (hu : u.IsROBDD bddOrder) (x : V)
    (hdep : ∃ σ : V → Bool, u.eval (Function.update σ x false) ≠ u.eval (Function.update σ x true))
    (hmin : ∀ y : V, bucketOrder y < bucketOrder x →
      ∀ σ : V → Bool, u.eval (Function.update σ y false) = u.eval (Function.update σ y true)) :
    ∃ h : u.vars.Nonempty, bucketOrder (u.bvar bucketOrder h) = bucketOrder x := by
  have hx_mem : x ∈ u.vars := (OBDD.mem_vars_iff_depends hu x).mpr hdep
  refine ⟨⟨x, hx_mem⟩, ?_⟩
  have hle : bucketOrder (u.bvar bucketOrder ⟨x, hx_mem⟩) ≤ bucketOrder x :=
    u.bvar_le_of_mem_vars bucketOrder ⟨x, hx_mem⟩ hx_mem
  have hge : ¬ bucketOrder (u.bvar bucketOrder ⟨x, hx_mem⟩) < bucketOrder x := by
    intro hlt
    have hmem := u.bvar_mem_vars bucketOrder ⟨x, hx_mem⟩
    obtain ⟨σ, hσ⟩ := (OBDD.mem_vars_iff_depends hu _).mp hmem
    exact hσ (hmin _ hlt σ)
  exact le_antisymm hle (le_of_not_gt hge)

/-- Converts a `bvar` equality witness to `bvar? = some x`. -/
theorem bvar?_eq_some_of_bvar_eq {V : Type*} {m : ℕ} [DecidableEq V]
    (bucketOrder : V ≃ Fin m) {u : OBDD V} {x : V}
    (h : ∃ hne : u.vars.Nonempty, bucketOrder (u.bvar bucketOrder hne) = bucketOrder x) :
    u.bvar? bucketOrder = some x := by
  obtain ⟨hne, heq⟩ := h
  rw [OBDD.bvar?_of_nonempty bucketOrder hne]
  exact congrArg some (bucketOrder.injective heq)

/-! ### Semantic functions along the P-bucket elimination trace -/

/-- Whether pigeon `j` is placed in some strictly later hole `i > t`. -/
def remPigeonPlaced (n t : ℕ) (j : Fin (n + 1)) (σ : PHPVar n → Bool) : Bool :=
  decide (∃ i : Fin n, t < i.val ∧ σ (i, j) = true)

/-- Number of pigeons `j < s` NOT placed in any hole `i > t`. -/
def unplacedBefore (n t s : ℕ) (σ : PHPVar n → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin (n + 1) => j.val < s ∧ remPigeonPlaced n t j σ = false).card

/-- Number of pigeons `j ≥ s` NOT placed in hole `t` or any hole `i > t`. -/
def unplacedFrom (n : ℕ) (t : Fin n) (s : ℕ) (σ : PHPVar n → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin (n + 1) =>
    s ≤ j.val ∧ σ (t, j) = false ∧ remPigeonPlaced n t.val j σ = false).card

/-- Whether hole `t` is unoccupied by every pigeon `k ≥ s`. -/
def holeRowFreeFrom (n : ℕ) (t : Fin n) (s : ℕ) (σ : PHPVar n → Bool) : Bool :=
  decide (∀ k : Fin (n + 1), s ≤ k.val → σ (t, k) = false)

/-- **Post-hole-elimination function `F_t`**: after eliminating holes `0, ..., t - 1`, at most `t`
pigeons are unplaced among remaining holes `i ≥ t` (equivalently at least `n + 1 - t` pigeons
are placed in holes `i ≥ t`). -/
def holeElimFn (n t : ℕ) (σ : PHPVar n → Bool) : Bool :=
  decide ((Finset.univ.filter fun j : Fin (n + 1) =>
    ¬ ∃ i : Fin n, t ≤ i.val ∧ σ (i, j) = true).card ≤ t)

/-- Intermediate semantic function entering bucket `(0, s)` during hole `0` elimination. -/
def pHole0StageFn (n : ℕ) (hn : 0 < n) (s : ℕ) (σ : PHPVar n → Bool) : Bool :=
  decide (unplacedBefore n 0 s σ = 0 ∨
    (holeRowFreeFrom n ⟨0, hn⟩ s σ = true ∧ unplacedBefore n 0 s σ ≤ 1))

/-- Intermediate semantic function entering bucket `(t, s)` during hole `t` (`1 ≤ t < n - 1`). -/
def pStageFn (n : ℕ) (t : Fin n) (s : ℕ) (σ : PHPVar n → Bool) : Bool :=
  decide (unplacedBefore n t.val s σ + unplacedFrom n t s σ ≤ t.val ∨
    (holeRowFreeFrom n t s σ = true ∧ 1 ≤ unplacedBefore n t.val s σ ∧
      unplacedBefore n t.val s σ + unplacedFrom n t s σ ≤ t.val + 1))

/-- Intermediate semantic function entering bucket `(n - 1, s)` during the last hole `n - 1`. -/
def pLastHoleFn (n : ℕ) (hn : 0 < n) (s : ℕ) (σ : PHPVar n → Bool) : Bool :=
  decide (2 ≤ (Finset.univ.filter fun j : Fin (n + 1) =>
    s ≤ j.val ∧ σ (⟨n - 1, by omega⟩, j) = true).card)

/-- Conjunction of the first `r` hole clauses `(¬p_{t, s} ∨ ¬p_{t, k})` with `k > s` in hole `t`. -/
def holeClausesPrefix (n : ℕ) (t : Fin n) (s : Fin (n + 1)) (r : ℕ) (σ : PHPVar n → Bool) : Bool :=
  (((List.finRange (n + 1)).filter (s < ·)).take r).all fun k =>
    (phpHoleClause n t s k).eval σ

/-- Classification of every Boolean function computed by an ROBDD in the P-bucket elimination
trace of `phpCNF n` (`2 ≤ n`). -/
inductive IsPTraceFn (n : ℕ) (f : (PHPVar n → Bool) → Bool) : Prop where
  | false (hf : ∀ σ, f σ = false)
  | pigeonClause (j : Fin (n + 1)) (hf : ∀ σ, f σ = (phpPigeonClause n j).eval σ)
  | holeClause (i : Fin n) (j k : Fin (n + 1)) (hjk : j < k)
      (hf : ∀ σ, f σ = (phpHoleClause n i j k).eval σ)
  | hole0Stage (hn : 0 < n) (s : ℕ) (hf : ∀ σ, f σ = pHole0StageFn n hn s σ)
  | hole0Acc (hn : 0 < n) (s : Fin (n + 1)) (r : ℕ)
      (hf : ∀ σ, f σ = (pHole0StageFn n hn s.val σ && (phpPigeonClause n s).eval σ &&
        holeClausesPrefix n ⟨0, hn⟩ s r σ))
  | midAcc (t : Fin n) (s : Fin (n + 1)) (r : ℕ)
      (hf : ∀ σ, f σ = (pStageFn n t s.val σ && holeClausesPrefix n t s r σ))
  | lastAcc (hn : 0 < n) (s : Fin (n + 1)) (r : ℕ)
      (hf : ∀ σ, f σ = (pLastHoleFn n hn s.val σ &&
        holeClausesPrefix n ⟨n - 1, by omega⟩ s r σ))
  | holeElim (t : ℕ) (hf : ∀ σ, f σ = holeElimFn n t σ)

/-- The list of initial clauses of `phpCNF n` whose `pigeonMajorOrder`-minimum variable is `p`. -/
def pBucketInitClauses (n : ℕ) (p : PHPVar n) : List (Clause (PHPVar n)) :=
  let holeList := ((List.finRange (n + 1)).filter (p.2 < ·)).map (phpHoleClause n p.1 p.2)
  if p.1.val = 0 then phpPigeonClause n p.2 :: holeList else holeList

theorem pBucketInitClauses_eq_zero {n : ℕ} {p : PHPVar n} (hp : p.1.val = 0) :
    pBucketInitClauses n p =
      phpPigeonClause n p.2 ::
        ((List.finRange (n + 1)).filter (p.2 < ·)).map (phpHoleClause n p.1 p.2) := by
  simp [pBucketInitClauses, hp]

theorem pBucketInitClauses_eq_ne_zero {n : ℕ} {p : PHPVar n} (hp : p.1.val ≠ 0) :
    pBucketInitClauses n p =
      ((List.finRange (n + 1)).filter (p.2 < ·)).map (phpHoleClause n p.1 p.2) := by
  simp [pBucketInitClauses, hp]

theorem pHole0StageFn_zero {n : ℕ} (hn : 0 < n) (σ : PHPVar n → Bool) :
    pHole0StageFn n hn 0 σ = true := by
  simp [pHole0StageFn, unplacedBefore]

theorem holeClausesPrefix_zero {n : ℕ} (t : Fin n) (s : Fin (n + 1)) (σ : PHPVar n → Bool) :
    holeClausesPrefix n t s 0 σ = true := by
  simp [holeClausesPrefix]

theorem holeClausesPrefix_eq_all {n : ℕ} (t : Fin n) (s : Fin (n + 1)) (r : ℕ)
    (σ : PHPVar n → Bool) :
    holeClausesPrefix n t s r σ =
      (((List.finRange (n + 1)).filter (s < ·)).take r).all fun k =>
        (phpHoleClause n t s k).eval σ := by
  rw [holeClausesPrefix]

theorem remPigeonPlaced_eq_decide (n t : ℕ) (j : Fin (n + 1)) (σ : PHPVar n → Bool) :
    remPigeonPlaced n t j σ = decide (∃ i : Fin n, t < i.val ∧ σ (i, j) = true) := by
  rw [remPigeonPlaced]

theorem unplacedBefore_eq_card (n t s : ℕ) (σ : PHPVar n → Bool) :
    unplacedBefore n t s σ =
      (Finset.univ.filter fun j : Fin (n + 1) =>
        j.val < s ∧ remPigeonPlaced n t j σ = false).card := by
  rw [unplacedBefore]

theorem unplacedFrom_eq_card (n : ℕ) (t : Fin n) (s : ℕ) (σ : PHPVar n → Bool) :
    unplacedFrom n t s σ =
      (Finset.univ.filter fun j : Fin (n + 1) =>
        s ≤ j.val ∧ σ (t, j) = false ∧ remPigeonPlaced n t.val j σ = false).card := by
  rw [unplacedFrom]

theorem holeRowFreeFrom_eq_decide (n : ℕ) (t : Fin n) (s : ℕ) (σ : PHPVar n → Bool) :
    holeRowFreeFrom n t s σ = decide (∀ k : Fin (n + 1), s ≤ k.val → σ (t, k) = false) := by
  rw [holeRowFreeFrom]

theorem holeElimFn_eq_decide (n t : ℕ) (σ : PHPVar n → Bool) :
    holeElimFn n t σ =
      decide ((Finset.univ.filter fun j : Fin (n + 1) =>
        ¬ ∃ i : Fin n, t ≤ i.val ∧ σ (i, j) = true).card ≤ t) := by
  rw [holeElimFn]

theorem pHole0StageFn_eq_decide (n : ℕ) (hn : 0 < n) (s : ℕ) (σ : PHPVar n → Bool) :
    pHole0StageFn n hn s σ =
      decide (unplacedBefore n 0 s σ = 0 ∨
        (holeRowFreeFrom n ⟨0, hn⟩ s σ = true ∧ unplacedBefore n 0 s σ ≤ 1)) := by
  rw [pHole0StageFn]

theorem pStageFn_eq_decide (n : ℕ) (t : Fin n) (s : ℕ) (σ : PHPVar n → Bool) :
    pStageFn n t s σ =
      decide (unplacedBefore n t.val s σ + unplacedFrom n t s σ ≤ t.val ∨
        (holeRowFreeFrom n t s σ = true ∧ 1 ≤ unplacedBefore n t.val s σ ∧
          unplacedBefore n t.val s σ + unplacedFrom n t s σ ≤ t.val + 1)) := by
  rw [pStageFn]

theorem pLastHoleFn_eq_decide {n : ℕ} (hn : 0 < n) (s : ℕ) (σ : PHPVar n → Bool) :
    pLastHoleFn n hn s σ =
      decide (2 ≤ (Finset.univ.filter fun j : Fin (n + 1) =>
        s ≤ j.val ∧ σ (⟨n - 1, by omega⟩, j) = true).card) := by
  rw [pLastHoleFn]

/-! ### Initial bucket decomposition under `pigeonMajorOrder n` -/

private theorem bvar_phpPigeonClause_pigeonMajor {n : ℕ} (hn : 0 < n)
    (bddOrder : PHPVar n ≃ Fin (n * (n + 1))) (j : Fin (n + 1)) :
    ∃ h : (OBDD.ofClause bddOrder (phpPigeonClause n j)).vars.Nonempty,
      pigeonMajorOrder n ((OBDD.ofClause bddOrder (phpPigeonClause n j)).bvar
        (pigeonMajorOrder n) h) = pigeonMajorOrder n (⟨0, hn⟩, j) := by
  apply bvar_eq_of_depends_and_min (OBDD.isROBDD_ofClause bddOrder _) (⟨0, hn⟩, j)
  · refine ⟨fun _ => false, ?_⟩
    simp only [OBDD.eval_ofClause, ne_eq]
    have h0 : (phpPigeonClause n j).eval
        (Function.update (fun _ : PHPVar n => false) (⟨0, hn⟩, j) false) = false := by
      rw [Bool.eq_false_iff, ne_eq, eval_phpPigeonClause]
      rintro ⟨i, hi⟩
      by_cases h : (i, j) = (⟨0, hn⟩, j)
      · rw [h, Function.update_self] at hi; exact Bool.false_ne_true hi
      · rw [Function.update_of_ne h] at hi; exact Bool.false_ne_true hi
    have h1 : (phpPigeonClause n j).eval
        (Function.update (fun _ : PHPVar n => false) (⟨0, hn⟩, j) true) = true := by
      rw [eval_phpPigeonClause]
      exact ⟨⟨0, hn⟩, by simp⟩
    rw [h0, h1]
    decide
  · intro y hy σ
    simp only [OBDD.eval_ofClause]
    rw [Bool.eq_iff_iff, eval_phpPigeonClause, eval_phpPigeonClause]
    have hy_ne : ∀ i : Fin n, (i, j) ≠ y := by
      intro i heq
      subst heq
      rw [pigeonMajorOrder_lt_iff] at hy
      rcases hy with h1 | ⟨_, h2⟩
      · exact Nat.not_lt_zero i.val h1
      · exact lt_irrefl j h2
    refine exists_congr fun i => ?_
    rw [Function.update_of_ne (hy_ne i), Function.update_of_ne (hy_ne i)]

private theorem bvar_phpHoleClause_pigeonMajor {n : ℕ}
    (bddOrder : PHPVar n ≃ Fin (n * (n + 1))) (i : Fin n) {j k : Fin (n + 1)} (hjk : j < k) :
    ∃ h : (OBDD.ofClause bddOrder (phpHoleClause n i j k)).vars.Nonempty,
      pigeonMajorOrder n ((OBDD.ofClause bddOrder (phpHoleClause n i j k)).bvar
        (pigeonMajorOrder n) h) = pigeonMajorOrder n (i, j) := by
  apply bvar_eq_of_depends_and_min (OBDD.isROBDD_ofClause bddOrder _) (i, j)
  · refine ⟨fun _ => true, ?_⟩
    simp only [OBDD.eval_ofClause, ne_eq]
    have hne : (i, k) ≠ (i, j) := fun h => hjk.ne' (congrArg Prod.snd h)
    have h0 : (phpHoleClause n i j k).eval
        (Function.update (fun _ : PHPVar n => true) (i, j) false) = true := by
      rw [eval_phpHoleClause]
      exact Or.inl (by simp)
    have h1 : (phpHoleClause n i j k).eval
        (Function.update (fun _ : PHPVar n => true) (i, j) true) = false := by
      rw [Bool.eq_false_iff, ne_eq, eval_phpHoleClause]
      simp [Function.update_of_ne hne]
    rw [h0, h1]
    decide
  · intro y hy σ
    simp only [OBDD.eval_ofClause]
    rw [Bool.eq_iff_iff, eval_phpHoleClause, eval_phpHoleClause]
    have hne1 : (i, j) ≠ y := fun h => by subst h; exact lt_irrefl _ hy
    have hne2 : (i, k) ≠ y := by
      intro h; subst h
      have hlt : pigeonMajorOrder n (i, j) < pigeonMajorOrder n (i, k) :=
        (pigeonMajorOrder_lt_iff n (i, j) (i, k)).mpr (Or.inr ⟨rfl, hjk⟩)
      exact lt_asymm hy hlt
    rw [Function.update_of_ne hne1, Function.update_of_ne hne1,
      Function.update_of_ne hne2, Function.update_of_ne hne2]

private theorem flatMap_if_eq_singleton {α β : Type*} [DecidableEq α] (l : List α)
    (a : α) (v : List β) (hnd : l.Nodup) (hmem : a ∈ l) :
    (l.flatMap fun x => if x = a then v else []) = v := by
  induction l with
  | nil => simp at hmem
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons]
    by_cases hxa : x = a
    · subst hxa
      have hrest : (xs.flatMap fun y => if y = x then v else []) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro y hy
        have hyx : y ≠ x := fun h => hnd.1 (h ▸ hy)
        simp [hyx]
      simp [hrest]
    · simp only [hxa, ↓reduceIte, List.nil_append]
      exact ih hnd.2 (by simpa [Ne.symm hxa] using hmem)

/-- Exact initial bucket table of `phpCNF n` (`0 < n`) under `pigeonMajorOrder n`. -/
theorem initBuckets_phpCNF_pigeonMajor {n : ℕ} (hn : 0 < n)
    (bddOrder : PHPVar n ≃ Fin (n * (n + 1))) :
    ∃ st : BucketState (PHPVar n) (n * (n + 1)),
      initBuckets bddOrder (pigeonMajorOrder n) (phpCNF n) = .active st ∧
      (∀ p : PHPVar n, st.buckets (pigeonMajorOrder n p) =
        (pBucketInitClauses n p).map (OBDD.ofClause bddOrder)) ∧
      st.trace = (phpCNF n).map (OBDD.ofClause bddOrder) := by
  have hall : ∀ c ∈ phpCNF n, (OBDD.ofClause bddOrder c).vars.Nonempty := by
    intro c hc
    rw [phpCNF_eq] at hc
    simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and, List.mem_flatMap,
      phpHoleCNF_eq, List.mem_filter, decide_eq_true_eq] at hc
    rcases hc with ⟨j, rfl⟩ | ⟨i, j, k, hjk, rfl⟩
    · exact (bvar_phpPigeonClause_pigeonMajor hn bddOrder j).1
    · exact (bvar_phpHoleClause_pigeonMajor bddOrder i hjk).1
  obtain ⟨st, hst, hbuckets, htrace⟩ :=
    initBuckets_of_all_nonempty bddOrder (pigeonMajorOrder n) (phpCNF n) hall
  refine ⟨st, hst, fun p => ?_, htrace⟩
  rw [hbuckets (pigeonMajorOrder n p), Equiv.symm_apply_apply, phpCNF_eq]
  unfold pBucketInitClauses
  rw [List.map_append, List.filter_append]
  have h1 : (((List.finRange (n + 1)).map (phpPigeonClause n)).map (OBDD.ofClause bddOrder)).filter
      (fun u => decide (u.bvar? (pigeonMajorOrder n) = some p)) =
      if p.1.val = 0 then [OBDD.ofClause bddOrder (phpPigeonClause n p.2)] else [] := by
    rw [List.map_map, List.filter_map]
    have hfilt : ((List.finRange (n + 1)).filter fun j =>
        decide ((OBDD.ofClause bddOrder (phpPigeonClause n j)).bvar?
          (pigeonMajorOrder n) = some p)) =
        if p.1.val = 0 then [p.2] else [] := by
      have hpred : (fun j : Fin (n + 1) =>
          decide ((OBDD.ofClause bddOrder (phpPigeonClause n j)).bvar?
            (pigeonMajorOrder n) = some p)) =
          fun j => decide (p.1.val = 0 ∧ j = p.2) := by
        funext j
        rw [bvar?_eq_some_of_bvar_eq (pigeonMajorOrder n)
          (bvar_phpPigeonClause_pigeonMajor hn bddOrder j)]
        simp only [Option.some.injEq, Prod.ext_iff, Fin.ext_iff, decide_eq_decide]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1.symm, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1.symm, h2⟩
      rw [hpred]
      split_ifs with hp1
      · simp only [hp1, true_and]
        have hnodup : ((List.finRange (n + 1)).filter (fun j => decide (j = p.2))).Nodup :=
          (List.nodup_finRange (n + 1)).filter _
        have hmem : ∀ x, x ∈ (List.finRange (n + 1)).filter (fun j => decide (j = p.2)) ↔
            x = p.2 := by
          intro x; simp
        cases hl : (List.finRange (n + 1)).filter (fun j => decide (j = p.2)) with
        | nil => exact absurd ((hmem p.2).mpr rfl) (by simp [hl])
        | cons a l =>
          have ha : a = p.2 := (hmem a).mp (by simp [hl])
          subst ha
          cases l with
          | nil => rfl
          | cons b l' =>
            rw [hl, List.nodup_cons] at hnodup
            have hb : b = p.2 := (hmem b).mp (by simp [hl])
            subst hb
            exact absurd List.mem_cons_self hnodup.1
      · simp [hp1]
    change List.map (OBDD.ofClause bddOrder ∘ phpPigeonClause n)
      ((List.finRange (n + 1)).filter fun j =>
        decide ((OBDD.ofClause bddOrder (phpPigeonClause n j)).bvar?
          (pigeonMajorOrder n) = some p)) = _
    rw [hfilt]
    split_ifs <;> rfl
  have h2 : (((List.finRange n).flatMap (phpHoleCNF n)).map (OBDD.ofClause bddOrder)).filter
      (fun u => decide (u.bvar? (pigeonMajorOrder n) = some p)) =
      (((List.finRange (n + 1)).filter (p.2 < ·)).map (phpHoleClause n p.1 p.2)).map
        (OBDD.ofClause bddOrder) := by
    rw [List.map_flatMap, List.filter_flatMap]
    have hinner : ∀ i : Fin n,
        ((phpHoleCNF n i).map (OBDD.ofClause bddOrder)).filter
          (fun u => decide (u.bvar? (pigeonMajorOrder n) = some p)) =
        if i = p.1 then
          (((List.finRange (n + 1)).filter (p.2 < ·)).map (phpHoleClause n p.1 p.2)).map
            (OBDD.ofClause bddOrder)
        else [] := by
      intro i
      rw [phpHoleCNF_eq, List.map_flatMap, List.filter_flatMap]
      have hj_inner : ∀ j : Fin (n + 1),
          ((((List.finRange (n + 1)).filter (j < ·)).map (phpHoleClause n i j)).map
            (OBDD.ofClause bddOrder)).filter
            (fun u => decide (u.bvar? (pigeonMajorOrder n) = some p)) =
          if i = p.1 ∧ j = p.2 then
            (((List.finRange (n + 1)).filter (p.2 < ·)).map (phpHoleClause n p.1 p.2)).map
              (OBDD.ofClause bddOrder)
          else [] := by
        intro j
        rw [List.map_map, List.filter_map]
        have hkeep : ∀ k ∈ (List.finRange (n + 1)).filter (j < ·),
            decide ((OBDD.ofClause bddOrder (phpHoleClause n i j k)).bvar?
              (pigeonMajorOrder n) = some p) = decide (i = p.1 ∧ j = p.2) := by
          intro k hk
          have hjk : j < k := by simpa using hk
          rw [bvar?_eq_some_of_bvar_eq (pigeonMajorOrder n)
            (bvar_phpHoleClause_pigeonMajor bddOrder i hjk)]
          simp [Prod.ext_iff]
        split_ifs with hij
        · obtain ⟨rfl, rfl⟩ := hij
          rw [List.filter_eq_self.mpr (fun k hk => by
            dsimp only [Function.comp_def]; rw [hkeep k hk]; simp), List.map_map]
        · rw [List.filter_eq_nil_iff.mpr (fun k hk => by
            dsimp only [Function.comp_def]; rw [hkeep k hk]; simp [hij])]
          rfl
      rw [List.flatMap_congr fun j _ => hj_inner j]
      split_ifs with hip
      · subst hip
        simp only [true_and]
        exact flatMap_if_eq_singleton (List.finRange (n + 1)) p.2 _
          (List.nodup_finRange (n + 1)) (List.mem_finRange _)
      · rw [List.flatMap_eq_nil_iff]
        intro j _
        simp [hip]
    rw [List.flatMap_congr fun i _ => hinner i]
    exact flatMap_if_eq_singleton (List.finRange n) p.1 _
      (List.nodup_finRange n) (List.mem_finRange _)
  rw [h1, h2]
  split_ifs <;> simp

/-! ### Algebraic transition identities for P-bucket elimination -/

private theorem holeClausesPrefix_full_iff {n : ℕ} (t : Fin n) (s : Fin (n + 1))
    (σ : PHPVar n → Bool) :
    holeClausesPrefix n t s ((List.finRange (n + 1)).filter (s < ·)).length σ = true ↔
      (σ (t, s) = true → holeRowFreeFrom n t (s.val + 1) σ = true) := by
  unfold holeClausesPrefix holeRowFreeFrom
  rw [List.take_length, List.all_eq_true]
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, eval_phpHoleClause]
  constructor
  · intro h hts k hk
    have hlt : s < k := Nat.lt_of_succ_le hk
    rcases h k hlt with h1 | h2
    · exact Bool.noConfusion (hts.symm.trans h1)
    · exact h2
  · intro h k hlt
    by_cases hts : σ (t, s) = true
    · exact Or.inr (h hts k hlt)
    · exact Or.inl (Bool.eq_false_iff.mpr hts)

private theorem unplacedBefore_succ {n t : ℕ} (s : Fin (n + 1)) (σ : PHPVar n → Bool) :
    unplacedBefore n t (s.val + 1) σ =
      unplacedBefore n t s.val σ + if remPigeonPlaced n t s σ = false then 1 else 0 := by
  unfold unplacedBefore
  have hdisj : Finset.univ.filter (fun j : Fin (n + 1) =>
      j.val < s.val + 1 ∧ remPigeonPlaced n t j σ = false) =
      (Finset.univ.filter fun j : Fin (n + 1) =>
        j.val < s.val ∧ remPigeonPlaced n t j σ = false) ∪
      (if remPigeonPlaced n t s σ = false then {s} else ∅) := by
    ext j
    split_ifs with hs
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hlt, hr⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
        · exact Or.inl ⟨h1, hr⟩
        · exact Or.inr (Fin.ext h2)
      · rintro (⟨h1, hr⟩ | rfl)
        · exact ⟨Nat.lt_succ_of_lt h1, hr⟩
        · exact ⟨Nat.lt_succ_self _, hs⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.union_empty]
      constructor
      · rintro ⟨hlt, hr⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
        · exact ⟨h1, hr⟩
        · exact absurd (Fin.ext h2 ▸ hr) hs
      · rintro ⟨h1, hr⟩
        exact ⟨Nat.lt_succ_of_lt h1, hr⟩
  rw [hdisj]
  split_ifs with hs
  · rw [Finset.card_union_of_disjoint]
    · simp
    · rw [Finset.disjoint_singleton_right]
      simp
  · simp

private theorem unplacedFrom_eq_succ {n : ℕ} (t : Fin n) (s : Fin (n + 1)) (σ : PHPVar n → Bool) :
    unplacedFrom n t s.val σ =
      unplacedFrom n t (s.val + 1) σ +
        if σ (t, s) = false ∧ remPigeonPlaced n t.val s σ = false then 1 else 0 := by
  unfold unplacedFrom
  have hdisj : Finset.univ.filter (fun j : Fin (n + 1) =>
      s.val ≤ j.val ∧ σ (t, j) = false ∧ remPigeonPlaced n t.val j σ = false) =
      (Finset.univ.filter fun j : Fin (n + 1) =>
        s.val + 1 ≤ j.val ∧ σ (t, j) = false ∧ remPigeonPlaced n t.val j σ = false) ∪
      (if σ (t, s) = false ∧ remPigeonPlaced n t.val s σ = false then {s} else ∅) := by
    ext j
    split_ifs with hs
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hle, ht, hr⟩
        rcases eq_or_lt_of_le hle with h1 | h2
        · exact Or.inr (Fin.ext h1.symm)
        · exact Or.inl ⟨h2, ht, hr⟩
      · rintro (⟨h1, ht, hr⟩ | rfl)
        · exact ⟨Nat.le_of_succ_le h1, ht, hr⟩
        · exact ⟨le_rfl, hs.1, hs.2⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.union_empty]
      constructor
      · rintro ⟨hle, ht, hr⟩
        rcases eq_or_lt_of_le hle with h1 | h2
        · exact absurd ⟨Fin.ext h1.symm ▸ ht, Fin.ext h1.symm ▸ hr⟩ hs
        · exact ⟨h2, ht, hr⟩
      · rintro ⟨h1, ht, hr⟩
        exact ⟨Nat.le_of_succ_le h1, ht, hr⟩
  rw [hdisj]
  split_ifs with hs
  · rw [Finset.card_union_of_disjoint]
    · simp
    · rw [Finset.disjoint_singleton_right]
      simp
  · simp

private theorem remPigeonPlaced_update_le {n t : ℕ} {i : Fin n} (hi : i.val ≤ t)
    (j₁ j₂ : Fin (n + 1)) (σ : PHPVar n → Bool) (b : Bool) :
    remPigeonPlaced n t j₂ (Function.update σ (i, j₁) b) = remPigeonPlaced n t j₂ σ := by
  unfold remPigeonPlaced
  simp only [decide_eq_decide]
  refine exists_congr fun i' => and_congr_right fun hi' => ?_
  have hne : (i', j₂) ≠ (i, j₁) := fun h => by
    have : i' = i := congrArg Prod.fst h
    subst this; omega
  rw [Function.update_of_ne hne]

private theorem unplacedBefore_update_le {n t s : ℕ} {i : Fin n} (hi : i.val ≤ t)
    (j₁ : Fin (n + 1)) (σ : PHPVar n → Bool) (b : Bool) :
    unplacedBefore n t s (Function.update σ (i, j₁) b) = unplacedBefore n t s σ := by
  unfold unplacedBefore
  congr 1
  ext j
  simp [remPigeonPlaced_update_le hi]

private theorem unplacedFrom_update_lt {n : ℕ} {t : Fin n} {s : ℕ} {i : Fin n} {j₁ : Fin (n + 1)}
    (hlt : i.val < t.val ∨ (i = t ∧ j₁.val < s)) (σ : PHPVar n → Bool) (b : Bool) :
    unplacedFrom n t s (Function.update σ (i, j₁) b) = unplacedFrom n t s σ := by
  unfold unplacedFrom
  have hi_le : i.val ≤ t.val := by rcases hlt with h | ⟨rfl, _⟩ <;> omega
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, remPigeonPlaced_update_le hi_le]
  refine and_congr_right fun hj => ?_
  have hne : (t, j) ≠ (i, j₁) := by
    intro h
    rcases Prod.ext_iff.mp h with ⟨ht, hj'⟩
    have ht' : t.val = i.val := congrArg Fin.val ht
    have hj'' : j.val = j₁.val := congrArg Fin.val hj'
    rcases hlt with h1 | ⟨_, h2⟩ <;> omega
  rw [Function.update_of_ne hne]

private theorem holeRowFreeFrom_update_lt {n : ℕ} {t : Fin n} {s : ℕ} {i : Fin n} {j₁ : Fin (n + 1)}
    (hlt : i ≠ t ∨ j₁.val < s) (σ : PHPVar n → Bool) (b : Bool) :
    holeRowFreeFrom n t s (Function.update σ (i, j₁) b) = holeRowFreeFrom n t s σ := by
  unfold holeRowFreeFrom
  simp only [decide_eq_decide]
  refine forall_congr' fun k => imp_congr_right fun hk => ?_
  have hne : (t, k) ≠ (i, j₁) := by
    intro h
    rcases Prod.ext_iff.mp h with ⟨ht, hj⟩
    have hj' : k.val = j₁.val := congrArg Fin.val hj
    rcases hlt with h1 | h2
    · exact h1 ht.symm
    · omega
  rw [Function.update_of_ne hne]

private theorem holeRowFreeFrom_succ_iff {n : ℕ} (t : Fin n) (s : Fin (n + 1))
    (σ : PHPVar n → Bool) :
    holeRowFreeFrom n t s.val σ = true ↔
      σ (t, s) = false ∧ holeRowFreeFrom n t (s.val + 1) σ = true := by
  unfold holeRowFreeFrom
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨h s le_rfl, fun k hk => h k (Nat.le_of_succ_le hk)⟩
  · rintro ⟨hs, hrest⟩ k hk
    rcases eq_or_lt_of_le hk with heq | hlt
    · exact Fin.ext heq.symm ▸ hs
    · exact hrest k hlt

/-- Hole-0 step identity: existentially quantifying `(0, s)` from
`pHole0StageFn n hn s ∧ Pigeon_s ∧ HoleClauses(0, s)` gives `pHole0StageFn n hn (s + 1)`. -/
theorem exists_pHole0_step {n : ℕ} (hn : 0 < n) (s : Fin (n + 1)) (σ : PHPVar n → Bool) :
    (∃ b : Bool,
      let σ' := Function.update σ (⟨0, hn⟩, s) b
      pHole0StageFn n hn s.val σ' = true ∧
      (phpPigeonClause n s).eval σ' = true ∧
      holeClausesPrefix n ⟨0, hn⟩ s ((List.finRange (n + 1)).filter (s < ·)).length σ' = true) ↔
      pHole0StageFn n hn (s.val + 1) σ = true := by
  have hpig_iff : ∀ τ : PHPVar n → Bool,
      (phpPigeonClause n s).eval τ = true ↔
        τ (⟨0, hn⟩, s) = true ∨ remPigeonPlaced n 0 s τ = true := by
    intro τ
    rw [eval_phpPigeonClause]
    unfold remPigeonPlaced
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨i, hi⟩
      by_cases h0 : i.val = 0
      · have hi0 : i = ⟨0, hn⟩ := Fin.ext h0
        exact Or.inl (hi0 ▸ hi)
      · exact Or.inr ⟨i, Nat.pos_of_ne_zero h0, hi⟩
    · rintro (h0 | ⟨i, _, hi⟩)
      · exact ⟨⟨0, hn⟩, h0⟩
      · exact ⟨i, hi⟩
  have h0le : (⟨0, hn⟩ : Fin n).val ≤ 0 := le_rfl
  simp only [Bool.exists_bool, pHole0StageFn,
    decide_eq_true_eq, holeClausesPrefix_full_iff,
    hpig_iff, holeRowFreeFrom_succ_iff, Function.update_self,
    unplacedBefore_update_le h0le, remPigeonPlaced_update_le h0le,
    holeRowFreeFrom_update_lt (Or.inr (Nat.lt_succ_self s.val))]
  rw [unplacedBefore_succ s σ]
  cases hr : remPigeonPlaced n 0 s σ <;>
    cases hf : holeRowFreeFrom n ⟨0, hn⟩ (s.val + 1) σ <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, true_and, false_and,
      and_false, false_or, or_false, or_true, and_true, true_imp_iff, false_imp_iff,
      Nat.add_zero, eq_self, false_iff] <;>
    omega

/-- Middle-hole step identity: existentially quantifying `(t, s)` from
`pStageFn n t s ∧ HoleClauses(t, s)` gives `pStageFn n t (s + 1)`. -/
theorem exists_pStage_step {n : ℕ} (t : Fin n) (s : Fin (n + 1)) (σ : PHPVar n → Bool) :
    (∃ b : Bool,
      let σ' := Function.update σ (t, s) b
      pStageFn n t s.val σ' = true ∧
      holeClausesPrefix n t s ((List.finRange (n + 1)).filter (s < ·)).length σ' = true) ↔
      pStageFn n t (s.val + 1) σ = true := by
  simp only [Bool.exists_bool, pStageFn,
    decide_eq_true_eq, holeClausesPrefix_full_iff,
    holeRowFreeFrom_succ_iff, Function.update_self,
    unplacedBefore_update_le (le_refl t.val),
    holeRowFreeFrom_update_lt (Or.inr (Nat.lt_succ_self s.val))]
  have huf0 : unplacedFrom n t s.val (Function.update σ (t, s) false) =
      unplacedFrom n t (s.val + 1) σ + if remPigeonPlaced n t.val s σ = false then 1 else 0 := by
    rw [unplacedFrom_eq_succ t s, unplacedFrom_update_lt (Or.inr ⟨rfl, Nat.lt_succ_self s.val⟩),
      Function.update_self, remPigeonPlaced_update_le (le_refl t.val)]
    simp
  have huf1 : unplacedFrom n t s.val (Function.update σ (t, s) true) =
      unplacedFrom n t (s.val + 1) σ := by
    rw [unplacedFrom_eq_succ t s, unplacedFrom_update_lt (Or.inr ⟨rfl, Nat.lt_succ_self s.val⟩),
      Function.update_self]
    simp
  rw [huf0, huf1, unplacedBefore_succ s σ]
  cases hr : remPigeonPlaced n t.val s σ <;>
    cases hf : holeRowFreeFrom n t (s.val + 1) σ <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, true_and, false_and,
      and_false, or_false, and_true, true_imp_iff, false_imp_iff,
      Nat.add_zero, eq_self] <;>
    omega

/-- Last-hole step identity (`s < n - 1`): existentially quantifying `(n - 1, s)` from
`pLastHoleFn n hn s ∧ HoleClauses(n - 1, s)` gives `pLastHoleFn n hn (s + 1)`. -/
theorem exists_pLastHole_step {n : ℕ} (hn : 0 < n) (s : Fin (n + 1)) (σ : PHPVar n → Bool) :
    (∃ b : Bool,
      let σ' := Function.update σ (⟨n - 1, by omega⟩, s) b
      pLastHoleFn n hn s.val σ' = true ∧
      holeClausesPrefix n ⟨n - 1, by omega⟩ s
        ((List.finRange (n + 1)).filter (s < ·)).length σ' = true) ↔
      pLastHoleFn n hn (s.val + 1) σ = true := by
  let t : Fin n := ⟨n - 1, by omega⟩
  have hcard_split : ∀ b : Bool,
      (Finset.univ.filter fun j : Fin (n + 1) =>
        s.val ≤ j.val ∧ Function.update σ (t, s) b (t, j) = true).card =
      (Finset.univ.filter fun j : Fin (n + 1) =>
        s.val + 1 ≤ j.val ∧ σ (t, j) = true).card + if b = true then 1 else 0 := by
    intro b
    have hset : (Finset.univ.filter fun j : Fin (n + 1) =>
        s.val ≤ j.val ∧ Function.update σ (t, s) b (t, j) = true) =
        (Finset.univ.filter fun j : Fin (n + 1) => s.val + 1 ≤ j.val ∧ σ (t, j) = true) ∪
        (if b = true then {s} else ∅) := by
      ext j
      by_cases hjs : j = s
      · subst hjs
        cases b <;> simp
      · have hne : (t, j) ≠ (t, s) := fun h => hjs (congrArg Prod.snd h)
        have hlt_iff : s.val ≤ j.val ↔ s.val + 1 ≤ j.val := by
          have : j.val ≠ s.val := fun h => hjs (Fin.ext h)
          omega
        cases b <;>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.update_of_ne hne,
            Finset.mem_union, Finset.mem_singleton, hjs, or_false, ↓reduceIte, Bool.false_eq_true,
            Finset.union_empty, hlt_iff]
    rw [hset]
    cases b
    · simp
    · simp only [↓reduceIte]
      rw [Finset.card_union_of_disjoint]
      · simp
      · rw [Finset.disjoint_singleton_right]
        simp
  simp only [Bool.exists_bool, pLastHoleFn, decide_eq_true_eq, holeClausesPrefix_full_iff,
    Function.update_self, holeRowFreeFrom_update_lt (Or.inr (Nat.lt_succ_self s.val))]
  rw [hcard_split false, hcard_split true]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, false_imp_iff, and_true, true_imp_iff]
  constructor
  · rintro (h0 | ⟨h1, hfree⟩)
    · exact h0
    · exfalso
      have hzero : (Finset.univ.filter fun j : Fin (n + 1) =>
          s.val + 1 ≤ j.val ∧ σ (t, j) = true) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_and]
        intro hj hval
        unfold holeRowFreeFrom at hfree
        rw [decide_eq_true_eq] at hfree
        exact Bool.false_ne_true ((hfree j hj).symm.trans hval)
      rw [hzero, Finset.card_empty] at h1
      omega
  · intro h
    exact Or.inl h

/-! ### Boundary identifications with `holeElimFn` -/

theorem pHole0StageFn_end {n : ℕ} (hn : 0 < n) (σ : PHPVar n → Bool) :
    pHole0StageFn n hn (n + 1) σ = holeElimFn n 1 σ := by
  unfold pHole0StageFn holeElimFn unplacedBefore holeRowFreeFrom remPigeonPlaced
  simp only [decide_eq_decide]
  have hfree : decide (∀ k : Fin (n + 1), n + 1 ≤ k.val → σ (⟨0, hn⟩, k) = false) = true := by
    rw [decide_eq_true_eq]
    intro k hk
    exact absurd hk (Nat.not_le_of_lt k.isLt)
  have hfilt : (Finset.univ.filter fun j : Fin (n + 1) =>
      j.val < n + 1 ∧ decide (∃ i : Fin n, 0 < i.val ∧ σ (i, j) = true) = false) =
      (Finset.univ.filter fun j : Fin (n + 1) => ¬ ∃ i : Fin n, 1 ≤ i.val ∧ σ (i, j) = true) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, j.isLt, decide_eq_false_iff_not,
      Nat.succ_le_iff]
  rw [hfree, hfilt]
  simp only [true_and]
  omega

theorem pStageFn_zero {n : ℕ} (t : Fin n) (σ : PHPVar n → Bool) :
    pStageFn n t 0 σ = holeElimFn n t.val σ := by
  unfold pStageFn holeElimFn unplacedBefore unplacedFrom remPigeonPlaced
  have hA : (Finset.univ.filter fun j : Fin (n + 1) =>
      j.val < 0 ∧ decide (∃ i : Fin n, t.val < i.val ∧ σ (i, j) = true) = false) = ∅ := by
    ext j; simp
  have hB : (Finset.univ.filter fun j : Fin (n + 1) =>
      0 ≤ j.val ∧ σ (t, j) = false ∧
        decide (∃ i : Fin n, t.val < i.val ∧ σ (i, j) = true) = false) =
      (Finset.univ.filter fun j : Fin (n + 1) =>
        ¬ ∃ i : Fin n, t.val ≤ i.val ∧ σ (i, j) = true) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le, decide_eq_false_iff_not]
    constructor
    · rintro ⟨ht, hgt⟩ ⟨i, hi, hval⟩
      rcases eq_or_lt_of_le hi with heq | hlt
      · exact Bool.false_ne_true (ht.symm.trans (Fin.ext heq.symm ▸ hval))
      · exact hgt ⟨i, hlt, hval⟩
    · intro h
      refine ⟨Bool.eq_false_iff.mpr (fun ht => h ⟨t, le_rfl, ht⟩),
        fun ⟨i, hi, hval⟩ => h ⟨i, Nat.le_of_lt hi, hval⟩⟩
  rw [hA, Finset.card_empty, Nat.zero_add, hB, Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  omega

theorem pStageFn_end {n : ℕ} (t : Fin n) (σ : PHPVar n → Bool) :
    pStageFn n t (n + 1) σ = holeElimFn n (t.val + 1) σ := by
  unfold pStageFn holeElimFn unplacedBefore unplacedFrom holeRowFreeFrom remPigeonPlaced
  have huf : (Finset.univ.filter fun j : Fin (n + 1) =>
      n + 1 ≤ j.val ∧ σ (t, j) = false ∧
        decide (∃ i : Fin n, t.val < i.val ∧ σ (i, j) = true) = false) = ∅ := by
    ext j; simp [Nat.not_le_of_lt j.isLt]
  have hfree : decide (∀ k : Fin (n + 1), n + 1 ≤ k.val → σ (t, k) = false) = true := by
    rw [decide_eq_true_eq]
    intro k hk; exact absurd hk (Nat.not_le_of_lt k.isLt)
  have hfilt : (Finset.univ.filter fun j : Fin (n + 1) =>
      j.val < n + 1 ∧ decide (∃ i : Fin n, t.val < i.val ∧ σ (i, j) = true) = false) =
      (Finset.univ.filter fun j : Fin (n + 1) =>
        ¬ ∃ i : Fin n, t.val + 1 ≤ i.val ∧ σ (i, j) = true) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, j.isLt, decide_eq_false_iff_not,
      Nat.succ_le_iff]
  rw [huf, Finset.card_empty, Nat.add_zero, hfree, hfilt]
  simp only [true_and, decide_eq_decide]
  omega

theorem pLastHoleFn_zero {n : ℕ} (hn : 0 < n) (σ : PHPVar n → Bool) :
    pLastHoleFn n hn 0 σ = holeElimFn n (n - 1) σ := by
  unfold pLastHoleFn holeElimFn
  simp only [Nat.zero_le, true_and, decide_eq_decide]
  let t : Fin n := ⟨n - 1, by omega⟩
  have hcompl : (Finset.univ.filter fun j : Fin (n + 1) =>
      ¬ ∃ i : Fin n, n - 1 ≤ i.val ∧ σ (i, j) = true) =
      (Finset.univ.filter fun j : Fin (n + 1) => σ (t, j) = true)ᶜ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
    constructor
    · intro h hval; exact h ⟨t, le_rfl, hval⟩
    · rintro h ⟨i, hi, hval⟩
      have hit : i = t := Fin.ext (by have := i.isLt; simp only [t]; omega)
      exact h (hit ▸ hval)
  rw [hcompl, Finset.card_compl, Fintype.card_fin]
  have hle : (Finset.univ.filter fun j : Fin (n + 1) => σ (t, j) = true).card ≤ n + 1 :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin (n + 1))
  change 2 ≤ (Finset.univ.filter fun j : Fin (n + 1) => σ (t, j) = true).card ↔ _
  omega

/-! ### `BVar` persistence lemmas for the three P-bucket regimes -/

private theorem holeClausesPrefix_update_lt {n : ℕ} (t : Fin n) (s : Fin (n + 1)) (r : ℕ)
    {y : PHPVar n} (hy : pigeonMajorOrder n y < pigeonMajorOrder n (t, s))
    (σ : PHPVar n → Bool) (b : Bool) :
    holeClausesPrefix n t s r (Function.update σ y b) = holeClausesPrefix n t s r σ := by
  unfold holeClausesPrefix
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  refine forall₂_congr fun k hk => ?_
  have hsk : s < k := by
    have := List.mem_of_mem_take hk
    simpa using this
  have hne1 : (t, s) ≠ y := fun h => by subst h; exact lt_irrefl _ hy
  have hne2 : (t, k) ≠ y := fun h => by
    subst h
    exact lt_asymm hy ((pigeonMajorOrder_lt_iff n (t, s) (t, k)).mpr (Or.inr ⟨rfl, hsk⟩))
  rw [eval_phpHoleClause, eval_phpHoleClause, Function.update_of_ne hne1,
    Function.update_of_ne hne2]

/-- `BVar` persistence during hole-0 bucket conjunctions. -/
theorem pHole0_acc_bvar {n : ℕ} (hn2 : 2 ≤ n) (bddOrder : PHPVar n ≃ Fin (n * (n + 1)))
    (s : Fin (n + 1)) (r : ℕ) {u : OBDD (PHPVar n)} (hu : u.IsROBDD bddOrder)
    (hev : ∀ σ, u.eval σ =
      (pHole0StageFn n (by omega) s.val σ && (phpPigeonClause n s).eval σ &&
        holeClausesPrefix n ⟨0, by omega⟩ s r σ)) :
    ∃ h : u.vars.Nonempty,
      pigeonMajorOrder n (u.bvar (pigeonMajorOrder n) h) =
        pigeonMajorOrder n (⟨0, by omega⟩, s) := by
  have hn : 0 < n := by omega
  apply bvar_eq_of_depends_and_min hu (⟨0, hn⟩, s)
  · let σ : PHPVar n → Bool := fun p => decide (p.1.val = 1 ∧ p.2.val < s.val)
    refine ⟨σ, ?_⟩
    have h0le : (⟨0, hn⟩ : Fin n).val ≤ 0 := le_rfl
    have hrem : ∀ (b : Bool) (j : Fin (n + 1)),
        remPigeonPlaced n 0 j (Function.update σ (⟨0, hn⟩, s) b) = decide (j.val < s.val) := by
      intro b j
      rw [remPigeonPlaced_update_le h0le]
      unfold remPigeonPlaced
      simp only [decide_eq_decide]
      constructor
      · rintro ⟨i, _, hi⟩
        simp only [σ, decide_eq_true_eq] at hi
        exact hi.2
      · intro hj
        exact ⟨⟨1, hn2⟩, Nat.zero_lt_one, by simp only [σ, decide_eq_true_eq, true_and]; exact hj⟩
    have hA : ∀ b : Bool, unplacedBefore n 0 s.val (Function.update σ (⟨0, hn⟩, s) b) = 0 := by
      intro b
      unfold unplacedBefore
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ ⟨hj, hrf⟩
      rw [hrem b j, decide_eq_false_iff_not] at hrf
      exact hrf hj
    have hpre : ∀ b : Bool,
        holeClausesPrefix n ⟨0, hn⟩ s r (Function.update σ (⟨0, hn⟩, s) b) = true := by
      intro b
      unfold holeClausesPrefix
      rw [List.all_eq_true]
      intro k hk
      have hsk : s < k := by simpa using List.mem_of_mem_take hk
      have hne : ((⟨0, hn⟩, k) : PHPVar n) ≠ (⟨0, hn⟩, s) :=
        fun h => hsk.ne' (congrArg Prod.snd h)
      rw [eval_phpHoleClause]
      exact Or.inr (by rw [Function.update_of_ne hne]; simp [σ])
    have hpig : ∀ b : Bool,
        (phpPigeonClause n s).eval (Function.update σ (⟨0, hn⟩, s) b) = b := by
      intro b
      rw [Bool.eq_iff_iff, eval_phpPigeonClause]
      constructor
      · rintro ⟨i, hi⟩
        by_cases h0 : i.val = 0
        · have : i = ⟨0, hn⟩ := Fin.ext h0
          subst this; simpa using hi
        · have hne : (i, s) ≠ (⟨0, hn⟩, s) := fun h => h0 (congrArg (fun p => p.1.val) h)
          rw [Function.update_of_ne hne] at hi
          simp [σ] at hi
      · intro hb
        exact ⟨⟨0, hn⟩, by simp [hb]⟩
    rw [hev, hev, hpre false, hpre true, hpig false, hpig true]
    simp [pHole0StageFn, hA false, hA true]
  · intro y hy σ
    rw [hev, hev]
    have hy0 : y.1 = ⟨0, hn⟩ ∧ y.2.val < s.val := by
      rw [pigeonMajorOrder_lt_iff] at hy
      rcases hy with h1 | ⟨h1, h2⟩
      · exact absurd h1 (Nat.not_lt_zero _)
      · exact ⟨h1, h2⟩
    have h1 : pHole0StageFn n hn s.val (Function.update σ y false) =
        pHole0StageFn n hn s.val (Function.update σ y true) := by
      unfold pHole0StageFn
      have hyle : y.1.val ≤ 0 := by rw [hy0.1]
      rw [unplacedBefore_update_le hyle, unplacedBefore_update_le hyle,
        holeRowFreeFrom_update_lt (Or.inr hy0.2), holeRowFreeFrom_update_lt (Or.inr hy0.2)]
    have h2 : (phpPigeonClause n s).eval (Function.update σ y false) =
        (phpPigeonClause n s).eval (Function.update σ y true) := by
      rw [Bool.eq_iff_iff, eval_phpPigeonClause, eval_phpPigeonClause]
      have hne : ∀ i : Fin n, (i, s) ≠ y := fun i h => by
        have : s.val = y.2.val := congrArg (fun p => p.2.val) h
        omega
      refine exists_congr fun i => ?_
      rw [Function.update_of_ne (hne i), Function.update_of_ne (hne i)]
    rw [h1, h2, holeClausesPrefix_update_lt _ _ _ hy, holeClausesPrefix_update_lt _ _ _ hy]

/-- `BVar` of the post-quantification function `pHole0StageFn n hn s` (`s > 0`). -/
theorem pHole0_stage_bvar {n : ℕ} (hn2 : 2 ≤ n) (bddOrder : PHPVar n ≃ Fin (n * (n + 1)))
    (s : Fin (n + 1)) (hs_pos : 0 < s.val) {u : OBDD (PHPVar n)} (hu : u.IsROBDD bddOrder)
    (hev : ∀ σ, u.eval σ = pHole0StageFn n (by omega) s.val σ) :
    ∃ h : u.vars.Nonempty,
      pigeonMajorOrder n (u.bvar (pigeonMajorOrder n) h) =
        pigeonMajorOrder n (⟨0, by omega⟩, s) := by
  have hn : 0 < n := by omega
  apply bvar_eq_of_depends_and_min hu (⟨0, hn⟩, s)
  · let σ : PHPVar n → Bool := fun p => decide (p.1.val = 1 ∧ 0 < p.2.val ∧ p.2.val < s.val)
    refine ⟨σ, ?_⟩
    have h0le : (⟨0, hn⟩ : Fin n).val ≤ 0 := le_rfl
    have hrem : ∀ (b : Bool) (j : Fin (n + 1)),
        remPigeonPlaced n 0 j (Function.update σ (⟨0, hn⟩, s) b) =
          decide (0 < j.val ∧ j.val < s.val) := by
      intro b j
      rw [remPigeonPlaced_update_le h0le]
      unfold remPigeonPlaced
      simp only [decide_eq_decide]
      constructor
      · rintro ⟨i, _, hi⟩; simp only [σ, decide_eq_true_eq] at hi; exact hi.2
      · intro hj; exact ⟨⟨1, hn2⟩, Nat.zero_lt_one, by
          simp only [σ, decide_eq_true_eq, true_and]; exact hj⟩
    have hA : ∀ b : Bool, unplacedBefore n 0 s.val (Function.update σ (⟨0, hn⟩, s) b) = 1 := by
      intro b
      unfold unplacedBefore
      have hset : (Finset.univ.filter fun j : Fin (n + 1) =>
          j.val < s.val ∧ remPigeonPlaced n 0 j (Function.update σ (⟨0, hn⟩, s) b) = false) =
          {⟨0, Nat.zero_lt_succ n⟩} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hrem b j,
          decide_eq_false_iff_not, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hset, Finset.card_singleton]
    have hfree0 :
        holeRowFreeFrom n ⟨0, hn⟩ s.val (Function.update σ (⟨0, hn⟩, s) false) = true := by
      unfold holeRowFreeFrom
      simp only [decide_eq_true_eq]
      intro k hk
      by_cases hks : k = s
      · subst hks; simp
      · have hne : ((⟨0, hn⟩, k) : PHPVar n) ≠ (⟨0, hn⟩, s) :=
          fun h => hks (congrArg Prod.snd h)
        simp [Function.update_of_ne hne, σ]
    have hfree1 :
        holeRowFreeFrom n ⟨0, hn⟩ s.val (Function.update σ (⟨0, hn⟩, s) true) = false := by
      unfold holeRowFreeFrom
      rw [decide_eq_false_iff_not]
      push Not
      exact ⟨s, le_rfl, by simp⟩
    rw [hev, hev]
    simp [pHole0StageFn, hA false, hA true, hfree0, hfree1]
  · intro y hy σ
    rw [hev, hev]
    have hy0 : y.1 = ⟨0, hn⟩ ∧ y.2.val < s.val := by
      rw [pigeonMajorOrder_lt_iff] at hy
      rcases hy with h1 | ⟨h1, h2⟩
      · exact absurd h1 (Nat.not_lt_zero _)
      · exact ⟨h1, h2⟩
    unfold pHole0StageFn
    have hyle : y.1.val ≤ 0 := by rw [hy0.1]
    rw [unplacedBefore_update_le hyle, unplacedBefore_update_le hyle,
      holeRowFreeFrom_update_lt (Or.inr hy0.2), holeRowFreeFrom_update_lt (Or.inr hy0.2)]

/-- `BVar` of the post-hole-elimination function `holeElimFn n t` (`1 ≤ t < n`). -/
theorem holeElimFn_bvar {n : ℕ} (t : Fin n) (ht : 1 ≤ t.val)
    (bddOrder : PHPVar n ≃ Fin (n * (n + 1))) {u : OBDD (PHPVar n)} (hu : u.IsROBDD bddOrder)
    (hev : ∀ σ, u.eval σ = holeElimFn n t.val σ) :
    ∃ h : u.vars.Nonempty,
      pigeonMajorOrder n (u.bvar (pigeonMajorOrder n) h) =
        pigeonMajorOrder n (t, ⟨0, Nat.zero_lt_succ n⟩) := by
  apply bvar_eq_of_depends_and_min hu (t, ⟨0, Nat.zero_lt_succ n⟩)
  · let σ : PHPVar n → Bool := fun p => decide (p.1 = t ∧ t.val < p.2.val)
    refine ⟨σ, ?_⟩
    have hcard : ∀ b : Bool,
        (Finset.univ.filter fun j : Fin (n + 1) =>
          ¬ ∃ i : Fin n, t.val ≤ i.val ∧ Function.update σ (t, ⟨0, Nat.zero_lt_succ n⟩) b (i, j) =
            true).card = t.val + if b = true then 0 else 1 := by
      intro b
      have hset : (Finset.univ.filter fun j : Fin (n + 1) =>
          ¬ ∃ i : Fin n, t.val ≤ i.val ∧
            Function.update σ (t, ⟨0, Nat.zero_lt_succ n⟩) b (i, j) = true) =
          (Finset.univ.filter fun j : Fin (n + 1) => 0 < j.val ∧ j.val ≤ t.val) ∪
          (if b = true then ∅ else {⟨0, Nat.zero_lt_succ n⟩}) := by
        ext j
        by_cases hj0 : j = ⟨0, Nat.zero_lt_succ n⟩
        · subst hj0
          cases b
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.false_eq_true,
              ↓reduceIte, Finset.mem_union, Finset.mem_singleton, or_true, iff_true]
            rintro ⟨i, _, hi⟩
            by_cases hit : i = t
            · subst hit; simp at hi
            · have hne : ((i, ⟨0, Nat.zero_lt_succ n⟩) : PHPVar n) ≠
                  (t, ⟨0, Nat.zero_lt_succ n⟩) :=
                fun h => hit (congrArg Prod.fst h)
              rw [Function.update_of_ne hne] at hi
              simp [σ, hit] at hi
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceIte,
              Finset.union_empty, lt_irrefl, false_and, iff_false, not_not]
            exact ⟨t, le_rfl, by simp⟩
        · have hj_pos : 0 < j.val := Nat.pos_of_ne_zero fun h => hj0 (Fin.ext h)
          have hne : ∀ i : Fin n, (i, j) ≠ (t, ⟨0, Nat.zero_lt_succ n⟩) :=
            fun i h => hj0 (congrArg Prod.snd h)
          cases b <;>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceIte,
              Bool.false_eq_true, Finset.mem_union, Finset.mem_singleton, hj0, or_false,
              Finset.union_empty, hj_pos, true_and]
          · constructor
            · intro h; by_contra hgt; push Not at hgt
              exact h ⟨t, le_rfl, by rw [Function.update_of_ne (hne t)]; simp [σ, hgt]⟩
            · rintro hle ⟨i, _, hi⟩
              rw [Function.update_of_ne (hne i)] at hi
              simp only [σ, decide_eq_true_eq] at hi
              omega
          · constructor
            · intro h; by_contra hgt; push Not at hgt
              exact h ⟨t, le_rfl, by rw [Function.update_of_ne (hne t)]; simp [σ, hgt]⟩
            · rintro hle ⟨i, _, hi⟩
              rw [Function.update_of_ne (hne i)] at hi
              simp only [σ, decide_eq_true_eq] at hi
              omega
      have hcard_mid :
          (Finset.univ.filter fun j : Fin (n + 1) => 0 < j.val ∧ j.val ≤ t.val).card = t.val := by
        have hbij : (Finset.univ.filter fun j : Fin (n + 1) => 0 < j.val ∧ j.val ≤ t.val) =
            (Finset.univ : Finset (Fin t.val)).image (fun x => ⟨x.val + 1, by omega⟩) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨⟨j.val - 1, by omega⟩, Fin.ext (by dsimp only; omega)⟩
          · rintro ⟨x, rfl⟩
            exact ⟨Nat.succ_pos _, x.isLt⟩
        rw [hbij, Finset.card_image_of_injective]
        · simp
        · intro a b hab
          exact Fin.ext (by simpa [Fin.ext_iff] using hab)
      rw [hset]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Finset.card_union_of_disjoint]
        · rw [hcard_mid, Finset.card_singleton]
        · rw [Finset.disjoint_singleton_right]; simp
      · simp only [↓reduceIte, Finset.union_empty, Nat.add_zero]
        exact hcard_mid
    rw [hev, hev]
    unfold holeElimFn
    rw [hcard false, hcard true]
    simp
  · intro y hy σ
    rw [hev, hev]
    have hy_lt : y.1.val < t.val := by
      rw [pigeonMajorOrder_lt_iff] at hy
      rcases hy with h1 | ⟨_, h2⟩
      · exact h1
      · exact absurd h2 (Nat.not_lt_zero _)
    unfold holeElimFn
    congr 1; congr 1; congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine not_congr (exists_congr fun i => and_congr_right fun hi => ?_)
    have hne : (i, j) ≠ y := fun h => by
      have : i.val = y.1.val := congrArg (fun p => p.1.val) h
      omega
    rw [Function.update_of_ne hne, Function.update_of_ne hne]

/-- `BVar` persistence during middle-hole (`1 ≤ t < n - 1`) bucket conjunctions. -/
theorem pStage_acc_bvar {n : ℕ} (t : Fin n) (ht1 : 1 ≤ t.val) (ht2 : t.val + 1 < n)
    (bddOrder : PHPVar n ≃ Fin (n * (n + 1))) (s : Fin (n + 1)) (r : ℕ)
    (hr : r ≤ ((List.finRange (n + 1)).filter (s < ·)).length)
    {u : OBDD (PHPVar n)} (hu : u.IsROBDD bddOrder)
    (hev : ∀ σ, u.eval σ = (pStageFn n t s.val σ && holeClausesPrefix n t s r σ)) :
    ∃ h : u.vars.Nonempty,
      pigeonMajorOrder n (u.bvar (pigeonMajorOrder n) h) = pigeonMajorOrder n (t, s) := by
  apply bvar_eq_of_depends_and_min hu (t, s)
  · by_cases hr0 : r = 0
    · subst hr0
      by_cases hsn : s.val < n
      · let k₀ : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
        have hk₀_val : k₀.val = n := rfl
        have hsk₀ : s ≠ k₀ := fun h => by
          have : s.val = n := congrArg Fin.val h; omega
        let σ : PHPVar n → Bool := fun p =>
          (decide (p = (t, k₀))) ||
          (decide (p.1.val = t.val + 1 ∧
            ¬ (p.2 = s ∨ (p.2.val < s.val ∧ p.2.val < t.val) ∨
              (s.val < p.2.val ∧ p.2.val ≤ t.val))))
        refine ⟨σ, ?_⟩
        have hrem : ∀ (b : Bool) (j : Fin (n + 1)),
            remPigeonPlaced n t.val j (Function.update σ (t, s) b) =
              decide (¬ (j = s ∨ (j.val < s.val ∧ j.val < t.val) ∨
                (s.val < j.val ∧ j.val ≤ t.val))) := by
          intro b j
          rw [remPigeonPlaced_update_le (le_refl t.val)]
          unfold remPigeonPlaced
          simp only [decide_eq_decide]
          constructor
          · rintro ⟨i, hi, hval⟩
            simp only [σ, Bool.or_eq_true, decide_eq_true_eq, Prod.ext_iff] at hval
            rcases hval with ⟨rfl, _⟩ | ⟨_, h2⟩
            · exact absurd hi (lt_irrefl _)
            · exact h2
          · intro hj
            refine ⟨⟨t.val + 1, ht2⟩, Nat.lt_succ_self _, ?_⟩
            simp only [σ, Bool.or_eq_true, decide_eq_true_eq]
            exact Or.inr ⟨trivial, hj⟩
        have hfree : ∀ b : Bool,
            holeRowFreeFrom n t s.val (Function.update σ (t, s) b) = false := by
          intro b
          unfold holeRowFreeFrom
          rw [decide_eq_false_iff_not]
          push Not
          refine ⟨k₀, by omega, ?_⟩
          have hne : (t, k₀) ≠ (t, s) := fun h => hsk₀ (congrArg Prod.snd h).symm
          rw [Function.update_of_ne hne]
          simp [σ]
        have hsum_ab : ∀ b : Bool,
            unplacedBefore n t.val s.val (Function.update σ (t, s) b) +
              unplacedFrom n t s.val (Function.update σ (t, s) b) =
              t.val + if b = true then 0 else 1 := by
          intro b
          have hA_set : (Finset.univ.filter fun j : Fin (n + 1) =>
              j.val < s.val ∧ remPigeonPlaced n t.val j (Function.update σ (t, s) b) = false) =
              Finset.univ.filter fun j : Fin (n + 1) => j.val < s.val ∧ j.val < t.val := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hrem b j,
              decide_eq_false_iff_not, not_not]
            constructor
            · rintro ⟨hjs, h1 | h2 | h3⟩
              · subst h1; omega
              · exact h2
              · omega
            · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inr (Or.inl ⟨h1, h2⟩)⟩
          have hB_set : (Finset.univ.filter fun j : Fin (n + 1) =>
              s.val ≤ j.val ∧ Function.update σ (t, s) b (t, j) = false ∧
                remPigeonPlaced n t.val j (Function.update σ (t, s) b) = false) =
              (Finset.univ.filter fun j : Fin (n + 1) => s.val < j.val ∧ j.val ≤ t.val) ∪
                (if b = true then ∅ else {s}) := by
            ext j
            by_cases hjs : j = s
            · subst hjs
              cases b <;> simp [hrem]
            · have hne : (t, j) ≠ (t, s) := fun h => hjs (congrArg Prod.snd h)
              have hval_j : σ (t, j) = decide (j = k₀) := by
                simp only [σ, Prod.ext_iff, true_and, show t.val ≠ t.val + 1 by omega, false_and,
                  decide_false, Bool.or_false]
              cases b <;>
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.update_of_ne hne,
                  hval_j, hrem, decide_eq_false_iff_not, not_not, Finset.mem_union,
                  Finset.mem_singleton, hjs, or_false, ↓reduceIte, Bool.false_eq_true,
                  Finset.union_empty, false_or] <;>
                (constructor
                 · rintro ⟨hle, _, h2 | h3⟩
                   · omega
                   · exact h3
                 · rintro ⟨h1, h2⟩
                   refine ⟨Nat.le_of_lt h1, ?_, Or.inr ⟨h1, h2⟩⟩
                   intro heq; subst heq; omega)
          have hdisj : Disjoint
              (Finset.univ.filter fun j : Fin (n + 1) => j.val < s.val ∧ j.val < t.val)
              (Finset.univ.filter fun j : Fin (n + 1) => s.val < j.val ∧ j.val ≤ t.val) := by
            rw [Finset.disjoint_filter]
            intro j _ h1 h2; omega
          have htot_t : ((Finset.univ.filter fun j : Fin (n + 1) => j.val < s.val ∧ j.val < t.val) ∪
              (Finset.univ.filter fun j : Fin (n + 1) => s.val < j.val ∧ j.val ≤ t.val)).card =
              t.val := by
            have hbij : (Finset.univ.filter fun j : Fin (n + 1) => j.val < s.val ∧ j.val < t.val) ∪
                (Finset.univ.filter fun j : Fin (n + 1) => s.val < j.val ∧ j.val ≤ t.val) =
                (Finset.univ : Finset (Fin t.val)).image fun x =>
                  if x.val < s.val then ⟨x.val, by omega⟩ else ⟨x.val + 1, by omega⟩ := by
              ext j
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_image]
              constructor
              · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
                · exact ⟨⟨j.val, h2⟩, by simp [h1]⟩
                · refine ⟨⟨j.val - 1, by omega⟩, ?_⟩
                  have hnot : ¬ j.val - 1 < s.val := by omega
                  simp [hnot, Fin.ext_iff]; omega
              · rintro ⟨x, rfl⟩
                split_ifs with hx
                · exact Or.inl ⟨hx, x.isLt⟩
                · exact Or.inr ⟨by dsimp only; omega, x.isLt⟩
            rw [hbij, Finset.card_image_of_injective]
            · simp
            · intro a b hab
              simp only at hab
              split_ifs at hab with ha hb hb <;>
                simp only [Fin.ext_iff] at hab <;>
                exact Fin.ext (by omega)
          unfold unplacedBefore unplacedFrom
          rw [hA_set, hB_set]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr (by simp)),
              Finset.card_singleton, ← add_assoc, ← Finset.card_union_of_disjoint hdisj, htot_t]
          · simp only [↓reduceIte, Finset.union_empty, ← Finset.card_union_of_disjoint hdisj,
              htot_t, Nat.add_zero]
        rw [hev, hev]
        simp [pStageFn, holeClausesPrefix, hfree false, hfree true, hsum_ab false, hsum_ab true]
      · have hsn_eq : s.val = n := by omega
        let σ : PHPVar n → Bool := fun p => decide (p.1.val = t.val + 1 ∧ t.val + 1 ≤ p.2.val)
        refine ⟨σ, ?_⟩
        have hrem : ∀ (b : Bool) (j : Fin (n + 1)),
            remPigeonPlaced n t.val j (Function.update σ (t, s) b) =
              decide (t.val + 1 ≤ j.val) := by
          intro b j
          rw [remPigeonPlaced_update_le (le_refl t.val)]
          unfold remPigeonPlaced
          simp only [decide_eq_decide]
          constructor
          · rintro ⟨i, _, hval⟩; simp only [σ, decide_eq_true_eq] at hval; exact hval.2
          · intro hj; exact ⟨⟨t.val + 1, ht2⟩, Nat.lt_succ_self _, by simp [σ, hj]⟩
        have hA : ∀ b : Bool,
            unplacedBefore n t.val s.val (Function.update σ (t, s) b) = t.val + 1 := by
          intro b
          unfold unplacedBefore
          have hset : (Finset.univ.filter fun j : Fin (n + 1) =>
              j.val < s.val ∧ remPigeonPlaced n t.val j (Function.update σ (t, s) b) = false) =
              (Finset.univ : Finset (Fin (t.val + 1))).image (fun x => ⟨x.val, by omega⟩) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hrem b j,
              decide_eq_false_iff_not, Finset.mem_image]
            constructor
            · rintro ⟨_, hlt⟩; exact ⟨⟨j.val, by omega⟩, rfl⟩
            · rintro ⟨x, rfl⟩; exact ⟨by dsimp only; omega, by dsimp only; omega⟩
          rw [hset, Finset.card_image_of_injective]
          · simp
          · intro a b hab; exact Fin.ext (by simpa [Fin.ext_iff] using hab)
        have hB : ∀ b : Bool,
            unplacedFrom n t s.val (Function.update σ (t, s) b) = 0 := by
          intro b
          unfold unplacedFrom
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j _ ⟨hj, _, hrf⟩
          rw [hrem b j, decide_eq_false_iff_not] at hrf
          omega
        have hfree0 : holeRowFreeFrom n t s.val (Function.update σ (t, s) false) = true := by
          unfold holeRowFreeFrom
          simp only [decide_eq_true_eq]
          intro k hk
          have hks : k = s := Fin.ext (by omega)
          subst hks; simp
        have hfree1 : holeRowFreeFrom n t s.val (Function.update σ (t, s) true) = false := by
          unfold holeRowFreeFrom
          rw [decide_eq_false_iff_not]; push Not
          exact ⟨s, le_rfl, by simp⟩
        rw [hev, hev]
        simp [pStageFn, holeClausesPrefix, hA false, hA true, hB false, hB true, hfree0, hfree1]
    · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
      have htake_ne : (((List.finRange (n + 1)).filter (s < ·)).take r).length > 0 := by
        rw [List.length_take]; omega
      let k₀ := (((List.finRange (n + 1)).filter (s < ·)).take r)[0]'htake_ne
      have hk₀_mem : k₀ ∈ ((List.finRange (n + 1)).filter (s < ·)).take r :=
        List.getElem_mem htake_ne
      have hsk₀ : s < k₀ := by simpa using List.mem_of_mem_take hk₀_mem
      let σ : PHPVar n → Bool := fun p => decide (p = (t, k₀) ∨ p.1.val = t.val + 1)
      refine ⟨σ, ?_⟩
      have hrem : ∀ (b : Bool) (j : Fin (n + 1)),
          remPigeonPlaced n t.val j (Function.update σ (t, s) b) = true := by
        intro b j
        rw [remPigeonPlaced_update_le (le_refl t.val)]
        unfold remPigeonPlaced
        rw [decide_eq_true_eq]
        exact ⟨⟨t.val + 1, ht2⟩, Nat.lt_succ_self _, by simp [σ]⟩
      have hA : ∀ b : Bool, unplacedBefore n t.val s.val (Function.update σ (t, s) b) = 0 := by
        intro b; unfold unplacedBefore
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _ ⟨_, hr⟩; rw [hrem] at hr; exact Bool.noConfusion hr
      have hB : ∀ b : Bool, unplacedFrom n t s.val (Function.update σ (t, s) b) = 0 := by
        intro b; unfold unplacedFrom
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _ ⟨_, _, hr⟩; rw [hrem] at hr; exact Bool.noConfusion hr
      have hpre0 : holeClausesPrefix n t s r (Function.update σ (t, s) false) = true := by
        unfold holeClausesPrefix
        rw [List.all_eq_true]
        intro k _
        rw [eval_phpHoleClause]
        exact Or.inl (by simp)
      have hpre1 : holeClausesPrefix n t s r (Function.update σ (t, s) true) = false := by
        unfold holeClausesPrefix
        rw [Bool.eq_false_iff, ne_eq, List.all_eq_true]
        intro hall
        have hne : (t, k₀) ≠ (t, s) := fun h => hsk₀.ne' (congrArg Prod.snd h)
        have hcl := hall k₀ hk₀_mem
        rw [eval_phpHoleClause] at hcl
        simp [Function.update_of_ne hne, σ] at hcl
      rw [hev, hev, hpre0, hpre1]
      simp [pStageFn, hA false, hB false]
  · intro y hy σ
    rw [hev, hev]
    have hlt : y.1.val < t.val ∨ (y.1 = t ∧ y.2.val < s.val) := by
      rw [pigeonMajorOrder_lt_iff] at hy
      rcases hy with h1 | ⟨h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨h1, h2⟩
    have hyle : y.1.val ≤ t.val := by rcases hlt with h | ⟨h, _⟩ <;> [omega; exact h ▸ le_rfl]
    have hfree_lt : y.1 ≠ t ∨ y.2.val < s.val := by
      rcases hlt with h | ⟨_, h⟩
      · exact Or.inl (fun heq => by rw [heq] at h; exact lt_irrefl _ h)
      · exact Or.inr h
    unfold pStageFn
    rw [unplacedBefore_update_le hyle, unplacedBefore_update_le hyle,
      unplacedFrom_update_lt hlt, unplacedFrom_update_lt hlt,
      holeRowFreeFrom_update_lt hfree_lt, holeRowFreeFrom_update_lt hfree_lt,
      holeClausesPrefix_update_lt _ _ _ hy, holeClausesPrefix_update_lt _ _ _ hy]

/-- `BVar` persistence during last-hole (`t = n - 1`, `s < n - 1`) bucket conjunctions. -/
theorem pLastHole_acc_bvar {n : ℕ} (hn2 : 2 ≤ n) (bddOrder : PHPVar n ≃ Fin (n * (n + 1)))
    (s : Fin (n + 1)) (hs : s.val + 1 < n) (r : ℕ)
    (hr : r ≤ ((List.finRange (n + 1)).filter (s < ·)).length)
    {u : OBDD (PHPVar n)} (hu : u.IsROBDD bddOrder)
    (hev : ∀ σ, u.eval σ =
      (pLastHoleFn n (by omega) s.val σ && holeClausesPrefix n ⟨n - 1, by omega⟩ s r σ)) :
    ∃ h : u.vars.Nonempty,
      pigeonMajorOrder n (u.bvar (pigeonMajorOrder n) h) =
        pigeonMajorOrder n (⟨n - 1, by omega⟩, s) := by
  let t : Fin n := ⟨n - 1, by omega⟩
  apply bvar_eq_of_depends_and_min hu (t, s)
  · by_cases hr0 : r = 0
    · subst hr0
      let k₁ : Fin (n + 1) := ⟨s.val + 1, by omega⟩
      let σ : PHPVar n → Bool := fun p => decide (p = (t, k₁))
      refine ⟨σ, ?_⟩
      have hcard : ∀ b : Bool,
          (Finset.univ.filter fun j : Fin (n + 1) =>
            s.val ≤ j.val ∧ Function.update σ (t, s) b (t, j) = true).card =
          1 + if b = true then 1 else 0 := by
        intro b
        have hset : (Finset.univ.filter fun j : Fin (n + 1) =>
            s.val ≤ j.val ∧ Function.update σ (t, s) b (t, j) = true) =
            {k₁} ∪ (if b = true then {s} else ∅) := by
          ext j
          by_cases hjs : j = s
          · rw [hjs]
            have hne : s ≠ k₁ := fun h => by have : s.val = s.val + 1 := congrArg Fin.val h; omega
            cases b <;> simp [hne]
          · have hne : (t, j) ≠ (t, s) := fun h => hjs (congrArg Prod.snd h)
            cases b <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Function.update_of_ne hne, σ, decide_eq_true_eq, Prod.ext_iff, true_and,
              Finset.mem_union, Finset.mem_singleton, ↓reduceIte, Bool.false_eq_true,
              Finset.union_empty, hjs, or_false]
            · exact ⟨fun h => h.2, fun h => ⟨h ▸ Nat.le_succ s.val, h⟩⟩
            · exact ⟨fun h => h.2, fun h => ⟨h ▸ Nat.le_succ s.val, h⟩⟩
        rw [hset]
        cases b
        · simp
        · simp only [↓reduceIte]
          rw [Finset.card_union_of_disjoint]
          · simp
          · rw [Finset.disjoint_singleton]
            intro h; have : s.val + 1 = s.val := congrArg Fin.val h; omega
      rw [hev, hev]
      unfold pLastHoleFn holeClausesPrefix
      change (decide (2 ≤ (Finset.univ.filter fun j : Fin (n + 1) =>
        s.val ≤ j.val ∧ Function.update σ (t, s) false (t, j) = true).card) && _) ≠
        (decide (2 ≤ (Finset.univ.filter fun j : Fin (n + 1) =>
        s.val ≤ j.val ∧ Function.update σ (t, s) true (t, j) = true).card) && _)
      rw [hcard false, hcard true]
      simp
    · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
      have htake_ne : (((List.finRange (n + 1)).filter (s < ·)).take r).length > 0 := by
        rw [List.length_take]; omega
      let k₁ := (((List.finRange (n + 1)).filter (s < ·)).take r)[0]'htake_ne
      have hk₁_mem : k₁ ∈ ((List.finRange (n + 1)).filter (s < ·)).take r :=
        List.getElem_mem htake_ne
      have hsk₁ : s < k₁ := by simpa using List.mem_of_mem_take hk₁_mem
      let k₂ : Fin (n + 1) :=
        if k₁.val = n then ⟨s.val + 1, by omega⟩ else ⟨n, Nat.lt_succ_self n⟩
      have hsk₂ : s < k₂ := by
        dsimp only [k₂]; split_ifs
        · exact Nat.lt_succ_self _
        · exact Nat.lt_of_succ_lt hs
      have hk₁₂ : k₁ ≠ k₂ := by
        dsimp only [k₂]; split_ifs with hkn
        · intro heq; have : k₁.val = s.val + 1 := congrArg Fin.val heq; omega
        · intro heq; exact hkn (congrArg Fin.val heq)
      let σ : PHPVar n → Bool := fun p => decide (p = (t, k₁) ∨ p = (t, k₂))
      refine ⟨σ, ?_⟩
      have hlast0 : pLastHoleFn n (by omega) s.val (Function.update σ (t, s) false) = true := by
        unfold pLastHoleFn
        rw [decide_eq_true_eq]
        have hsub : ({k₁, k₂} : Finset (Fin (n + 1))) ⊆
            Finset.univ.filter fun j : Fin (n + 1) =>
              s.val ≤ j.val ∧ Function.update σ (t, s) false (t, j) = true := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hj with rfl | rfl
          · have hne : (t, k₁) ≠ (t, s) := fun h => hsk₁.ne' (congrArg Prod.snd h)
            exact ⟨hsk₁.le, by rw [Function.update_of_ne hne]; simp [σ]⟩
          · have hne : (t, k₂) ≠ (t, s) := fun h => hsk₂.ne' (congrArg Prod.snd h)
            exact ⟨hsk₂.le, by rw [Function.update_of_ne hne]; simp [σ]⟩
        calc 2 = ({k₁, k₂} : Finset (Fin (n + 1))).card := (Finset.card_pair hk₁₂).symm
          _ ≤ _ := Finset.card_le_card hsub
      have hpre0 : holeClausesPrefix n t s r (Function.update σ (t, s) false) = true := by
        unfold holeClausesPrefix
        rw [List.all_eq_true]
        intro k _
        rw [eval_phpHoleClause]
        exact Or.inl (by simp)
      have hpre1 : holeClausesPrefix n t s r (Function.update σ (t, s) true) = false := by
        unfold holeClausesPrefix
        rw [Bool.eq_false_iff, ne_eq, List.all_eq_true]
        intro hall
        have hne : (t, k₁) ≠ (t, s) := fun h => hsk₁.ne' (congrArg Prod.snd h)
        have hcl := hall k₁ hk₁_mem
        rw [eval_phpHoleClause] at hcl
        simp [Function.update_of_ne hne, σ] at hcl
      rw [hev, hev, hlast0, hpre0, hpre1]
      simp
  · intro y hy σ
    rw [hev, hev]
    have hlt : y.1 ≠ t ∨ y.2.val < s.val := by
      rw [pigeonMajorOrder_lt_iff] at hy
      rcases hy with h1 | ⟨_, h2⟩
      · exact Or.inl (ne_of_lt h1)
      · exact Or.inr h2
    have hlast : pLastHoleFn n (by omega) s.val (Function.update σ y false) =
        pLastHoleFn n (by omega) s.val (Function.update σ y true) := by
      unfold pLastHoleFn
      congr 1; congr 1; congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine and_congr_right fun hj => ?_
      have hne : (t, j) ≠ y := by
        intro h
        rcases Prod.ext_iff.mp h with ⟨ht, hj'⟩
        have hj'' : j.val = y.2.val := congrArg Fin.val hj'
        rcases hlt with h1 | h2
        · exact h1 ht.symm
        · omega
      rw [Function.update_of_ne hne, Function.update_of_ne hne]
    rw [hlast, holeClausesPrefix_update_lt _ _ _ hy, holeClausesPrefix_update_lt _ _ _ hy]

end Papers.arxiv_2306_10337
