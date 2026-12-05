module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diptarka Chakraborty, Sourav Chakraborty,
   Gunjan Kumar, Kuldeep S. Meel, "Approximate Model Counting: Is SAT Oracle More Powerful than
   NP Oracle?", arXiv:2306.10281, https://arxiv.org/abs/2306.10281, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2023.129. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2306_10281.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# Syntactic Query Deduplication and SAT-to-SAT-Sample Oracle Reduction

This module formalizes under standard Lean axioms the query-preserving reduction from arbitrary
deterministic $\mathsf{SAT}$ oracles to the uniform $\mathsf{SAT\textrm{-}Sample}$ oracle: caching
previous `(query, answer)` pairs eliminates duplicate syntactic queries along every trace without
altering deterministic oracle outputs, so any $q$-query $(\varepsilon, \delta)$-approximate
$\mathsf{SAT}$-oracle counter yields a $q$-query $(\varepsilon, \delta)$-approximate
$\mathsf{SAT\textrm{-}Sample}$ counter.

## Main declarations

- `Papers.arxiv_2306_10281.DetQueryCounter.dedup`,
  `Papers.arxiv_2306_10281.DetQueryCounter.runSatOracle_dedup`: syntactic query deduplication of
  a deterministic $q$-query counter and output equivalence against any deterministic oracle.
- `Papers.arxiv_2306_10281.exists_satSampleCounter_of_satOracleCounter`: reduction showing that
  any $(\varepsilon, \delta)$-approximate $q$-query $\mathsf{SAT}$-oracle counter yields an
  $(\varepsilon, \delta)$-approximate $q$-query $\mathsf{SAT\textrm{-}Sample}$ counter.

## Source correspondence

Formalizes the oracle reduction from Diptarka Chakraborty, Sourav Chakraborty, Gunjan Kumar, and
Kuldeep S. Meel, *Approximate Model Counting: Is SAT Oracle More Powerful than NP Oracle?*
(`arXiv:2306.10281v1`):

- Section 1 (`introduction.tex`, Technical Overview) and Section 3 (`mainfile.tex:503`):
  `DetQueryCounter.dedup`, `DetQueryCounter.runSatOracle_dedup`,
  `exists_satSampleCounter_of_satOracleCounter`.

## Formalization Notes

None.
-/

public section

universe u

open scoped ENNReal

namespace Papers.arxiv_2306_10281

section SatOracleReduction

/-- Iterates `Formula.compl` $k$ times starting from `Formula.bot`, giving formulas of `gateSize`
equal to $k$. -/
private def padFormula {n : ℕ} : ℕ → BooleanCircuit.Formula (Fin n)
  | 0 => .bot
  | k + 1 => (padFormula k).compl

private lemma gateSize_padFormula {n : ℕ} :
    ∀ k : ℕ, (padFormula (n := n) k).gateSize = k
  | 0 => rfl
  | k + 1 => by
    simp only [padFormula, BooleanCircuit.Formula.gateSize_compl, gateSize_padFormula k]

/-- Maximum `gateSize` among all queries $D$ can ever issue. -/
private def maxQueryGateSize {n q : ℕ} (D : DetQueryCounter n q) : ℕ :=
  Finset.univ.sup fun i : Fin q ↦
    Finset.univ.sup fun hist : Fin i.val → Option (Fin n → Bool) ↦ (D.query i hist).gateSize

private lemma gateSize_query_le_maxQueryGateSize {n q : ℕ} (D : DetQueryCounter n q)
    (i : Fin q) (hist : Fin i.val → Option (Fin n → Bool)) :
    (D.query i hist).gateSize ≤ maxQueryGateSize D := by
  refine le_trans ?_ (Finset.le_sup (f := fun j : Fin q ↦
    Finset.univ.sup fun h : Fin j.val → Option (Fin n → Bool) ↦ (D.query j h).gateSize)
    (Finset.mem_univ i))
  exact Finset.le_sup (f := fun h : Fin i.val → Option (Fin n → Bool) ↦ (D.query i h).gateSize)
    (Finset.mem_univ hist)

/-- Fresh padding formula for step $i$ of $D.\mathrm{dedup}$, with `gateSize` strictly larger than
every query of $D$ and injective in $i$. -/
private def freshPad {n q : ℕ} (D : DetQueryCounter n q) (i : ℕ) :
    BooleanCircuit.Formula (Fin n) :=
  padFormula (maxQueryGateSize D + 1 + i)

private lemma gateSize_freshPad {n q : ℕ} (D : DetQueryCounter n q) (i : ℕ) :
    (freshPad D i).gateSize = maxQueryGateSize D + 1 + i :=
  gateSize_padFormula _

private lemma freshPad_ne_query {n q : ℕ} (D : DetQueryCounter n q) (i : ℕ)
    (j : Fin q) (hist : Fin j.val → Option (Fin n → Bool)) :
    freshPad D i ≠ D.query j hist := by
  intro hEq
  have h1 := congr_arg BooleanCircuit.Formula.gateSize hEq
  rw [gateSize_freshPad] at h1
  have h2 := gateSize_query_le_maxQueryGateSize D j hist
  omega

private lemma freshPad_injective {n q : ℕ} (D : DetQueryCounter n q) :
    Function.Injective (freshPad D) := by
  intro i j hEq
  have h1 := congr_arg BooleanCircuit.Formula.gateSize hEq
  rw [gateSize_freshPad, gateSize_freshPad] at h1
  omega

/-- Prefix restriction of a length-$m$ transcript `hist` to its first $j \le m$ entries. -/
private def takeHist {α : Type*} {m : ℕ} (hist : Fin m → α) (j : ℕ) (hj : j ≤ m) : Fin j → α :=
  fun r ↦ hist ⟨r.val, Nat.lt_of_lt_of_le r.isLt hj⟩

/-- Tuple encoding the deduplication simulator state after $k$ original steps: `(cache, origHist,
nextIdx)`. -/
private abbrev DedupTuple (n k : ℕ) : Type :=
  List (BooleanCircuit.Formula (Fin n) × Option (Fin n → Bool)) ×
    (Fin k → Option (Fin n → Bool)) × ℕ

/-- Advances the syntactic deduplication state of $D$ through $k$ original steps while reading new
answers from the first $m$ slots of `hist`. Returns `Sum.inl ψ` if the simulation needs the
$(m + 1)$-th real oracle answer, or `Sum.inr st` if all $k$ steps are resolved within `hist`. -/
private def dedupSim {n q : ℕ} (D : DetQueryCounter n q) {m : ℕ}
    (hist : Fin m → Option (Fin n → Bool)) :
    (k : ℕ) → (hk : k ≤ q) → BooleanCircuit.Formula (Fin n) ⊕ DedupTuple n k
  | 0, _ => Sum.inr ([], Fin.elim0, 0)
  | k + 1, hk =>
    match dedupSim D hist k (Nat.le_of_succ_le hk) with
    | Sum.inl ψ => Sum.inl ψ
    | Sum.inr (cache, origHist, nextIdx) =>
      let ψ := D.query ⟨k, hk⟩ origHist
      match cache.lookup ψ with
      | some a =>
        Sum.inr (cache, Fin.snoc origHist a, nextIdx)
      | none =>
        if hlt : nextIdx < m then
          let a := hist ⟨nextIdx, hlt⟩
          Sum.inr ((ψ, a) :: cache, Fin.snoc origHist a, nextIdx + 1)
        else
          Sum.inl ψ

/-- Syntactically deduplicated version of a deterministic $q$-query counter $D$: caches previous
`(query, answer)` pairs, never submits the same syntactic query formula twice along any trace,
pads unused slots with pairwise distinct fresh formulas, and produces the exact same output as $D$
against every deterministic oracle $O$. -/
def DetQueryCounter.dedup {n q : ℕ} (D : DetQueryCounter n q) : DetQueryCounter n q where
  query i hist :=
    match dedupSim D hist q le_rfl with
    | Sum.inl ψ => ψ
    | Sum.inr _ => freshPad D i.val
  output tr :=
    match dedupSim D tr q le_rfl with
    | Sum.inl _ => 0
    | Sum.inr (_, origHist, _) => D.output origHist

private lemma list_lookup_eq_none_iff {α β : Type*} [DecidableEq α] (a : α) :
    ∀ l : List (α × β), l.lookup a = none ↔ ∀ p ∈ l, p.1 ≠ a
  | [] => by simp
  | (x, y) :: t => by
    simp only [List.lookup_cons, List.mem_cons, forall_eq_or_imp]
    by_cases h : a = x
    · subst h; simp
    · have hbeq : (a == x) = false := beq_false_of_ne h
      rw [hbeq]
      constructor
      · intro hnone
        exact ⟨Ne.symm h, (list_lookup_eq_none_iff a t).mp hnone⟩
      · rintro ⟨_, ht⟩
        exact (list_lookup_eq_none_iff a t).mpr ht

private lemma list_lookup_eq_some_mem {α β : Type*} [DecidableEq α] {a : α} {b : β} :
    ∀ {l : List (α × β)}, l.lookup a = some b → (a, b) ∈ l
  | [], h => by simp at h
  | (x, y) :: t, h => by
    simp only [List.lookup_cons] at h
    by_cases hax : a = x
    · subst hax
      simp only [beq_self_eq_true, Option.some.injEq] at h
      subst h; exact List.mem_cons_self
    · have hbeq : (a == x) = false := beq_false_of_ne hax
      rw [hbeq] at h
      exact List.mem_cons_of_mem _ (list_lookup_eq_some_mem h)

/-- If `dedupSim D hist k hk` finishes in state `st` using at most `j ≤ m` slots (`st.2.2 ≤ j`),
then running `dedupSim` on the prefix `takeHist hist j hj` produces the exact same state `st`. -/
private lemma dedupSim_takeHist_of_le {n q m j : ℕ} (D : DetQueryCounter n q)
    (hist : Fin m → Option (Fin n → Bool)) (hj : j ≤ m) :
    ∀ (k : ℕ) (hk : k ≤ q) (st : DedupTuple n k),
      dedupSim D hist k hk = Sum.inr st → st.2.2 ≤ j →
      dedupSim D (takeHist hist j hj) k hk = Sum.inr st
  | 0, _, st, hst, _ => by
    simp only [dedupSim, Sum.inr.injEq] at hst ⊢; exact hst
  | k + 1, hk, st, hst, hle => by
    dsimp only [dedupSim] at hst ⊢
    cases hrec : dedupSim D hist k (Nat.le_of_succ_le hk) with
    | inl _ => rw [hrec] at hst; cases hst
    | inr st₀ =>
      rcases st₀ with ⟨cache₀, origHist₀, nextIdx₀⟩
      rw [hrec] at hst; dsimp only at hst
      cases hlook : cache₀.lookup (D.query ⟨k, hk⟩ origHist₀) with
      | some a =>
        rw [hlook] at hst; cases hst
        rw [dedupSim_takeHist_of_le D hist hj k (Nat.le_of_succ_le hk) _ hrec hle]
        dsimp only; rw [hlook]
      | none =>
        rw [hlook] at hst; dsimp only at hst
        by_cases hlt : nextIdx₀ < m
        · rw [dite_eq_left hlt] at hst; cases hst
          have hidx_le : nextIdx₀ ≤ j := Nat.le_of_succ_le hle
          have hlt_j : nextIdx₀ < j := hle
          rw [dedupSim_takeHist_of_le D hist hj k (Nat.le_of_succ_le hk) _ hrec hidx_le]
          dsimp only; rw [hlook]; dsimp only; rw [dite_eq_left hlt_j]; rfl
        · rw [dite_eq_right hlt] at hst; cases hst

/-- Once `dedupSim` yields `Sum.inl ψ` at step `k`, it continues to yield `Sum.inl ψ` at every
subsequent step `t ≥ k`. -/
private lemma dedupSim_inl_mono {n q m : ℕ} (D : DetQueryCounter n q)
    (hist : Fin m → Option (Fin n → Bool)) {ψ : BooleanCircuit.Formula (Fin n)} :
    ∀ {k t : ℕ} (hk : k ≤ q) (ht : t ≤ q), k ≤ t →
      dedupSim D hist k hk = Sum.inl ψ → dedupSim D hist t ht = Sum.inl ψ := by
  intro k t hk ht hle hsim
  induction t with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; exact hsim
  | succ t' ih =>
    by_cases hEq : k = t' + 1
    · subst hEq; exact hsim
    · dsimp only [dedupSim]
      rw [ih (Nat.le_of_succ_le ht) (by omega)]

/-- Prefix restriction of `runSatOraclePrefix` to an earlier step recovers that earlier prefix. -/
private lemma takeHist_runSatOraclePrefix {n q : ℕ} (D : DetQueryCounter n q)
    (O : BooleanCircuit.Formula (Fin n) → Option (Fin n → Bool))
    (φ : BooleanCircuit.Formula (Fin n)) :
    ∀ (t : ℕ) (ht : t ≤ q) (j : ℕ) (hj : j ≤ t),
      takeHist (D.runSatOraclePrefix O φ t ht) j hj =
        D.runSatOraclePrefix O φ j (Nat.le_trans hj ht) := by
  intro t ht
  induction t with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0; funext r; exact Fin.elim0 r
  | succ t' ih =>
    intro j hj
    by_cases hEq : j = t' + 1
    · subst hEq; funext r; rfl
    · have hjle : j ≤ t' := by omega
      funext r
      have hr_lt : r.val < t' := Nat.lt_of_lt_of_le r.isLt hjle
      have hfin : (⟨r.val, Nat.lt_of_lt_of_le r.isLt hj⟩ : Fin (t' + 1)) =
          (⟨r.val, hr_lt⟩ : Fin t').castSucc := rfl
      dsimp only [takeHist]
      rw [DetQueryCounter.runSatOraclePrefix_succ, hfin, Fin.snoc_castSucc]
      exact congr_fun (ih (Nat.le_of_succ_le ht) j hjle) r

/-- Core structural invariant of `dedupSim` on a length-$m$ transcript `hist` ($m \le q$). -/
private lemma dedupSim_struct {n q : ℕ} (D : DetQueryCounter n q) {m : ℕ} (hm : m ≤ q)
    (hist : Fin m → Option (Fin n → Bool)) :
    ∀ (k : ℕ) (hk : k ≤ q),
      (∀ ψ, dedupSim D hist k hk = Sum.inl ψ →
        (∃ j : Fin q, ∃ h : Fin j.val → Option (Fin n → Bool), ψ = D.query j h) ∧
        ∀ r : Fin m, D.dedup.query ⟨r.val, Nat.lt_of_lt_of_le r.isLt hm⟩
          (takeHist hist r.val (Nat.le_of_lt r.isLt)) ≠ ψ) ∧
      (∀ st, dedupSim D hist k hk = Sum.inr st →
        st.2.2 ≤ k ∧ st.2.2 ≤ m ∧
        (∀ r : Fin m, r.val < st.2.2 →
          ∃ a, (D.dedup.query ⟨r.val, Nat.lt_of_lt_of_le r.isLt hm⟩
            (takeHist hist r.val (Nat.le_of_lt r.isLt)), a) ∈ st.1) ∧
        (∀ p ∈ st.1,
          ∃ j : Fin q, ∃ h : Fin j.val → Option (Fin n → Bool), p.1 = D.query j h)) := by
  intro k hk
  induction k with
  | zero =>
    constructor
    · intro ψ h; simp [dedupSim] at h
    · intro st h
      simp only [dedupSim, Sum.inr.injEq] at h
      subst h
      exact ⟨Nat.zero_le 0, Nat.zero_le m, fun _ hr ↦ absurd hr (Nat.not_lt_zero _),
        fun _ hp ↦ by simp at hp⟩
  | succ k ih =>
    have ih' := ih (Nat.le_of_succ_le hk)
    constructor
    · intro ψ h
      dsimp only [dedupSim] at h
      cases hrec : dedupSim D hist k (Nat.le_of_succ_le hk) with
      | inl _ => rw [hrec] at h; cases h; exact ih'.1 ψ hrec
      | inr st₀ =>
        rcases st₀ with ⟨cache₀, origHist₀, nextIdx₀⟩
        rw [hrec] at h; dsimp only at h
        obtain ⟨_, hidx_m, hslots, _⟩ := ih'.2 _ hrec
        cases hlook : cache₀.lookup (D.query ⟨k, hk⟩ origHist₀) with
        | some _ => rw [hlook] at h; cases h
        | none =>
          rw [hlook] at h; dsimp only at h
          by_cases hlt : nextIdx₀ < m
          · rw [dite_eq_left hlt] at h; cases h
          · rw [dite_eq_right hlt] at h; cases h
            refine ⟨⟨⟨k, hk⟩, origHist₀, rfl⟩, ?_⟩
            intro r hEq
            have hr_lt : r.val < nextIdx₀ := Nat.lt_of_lt_of_le r.isLt (not_lt.mp hlt)
            obtain ⟨a, ha⟩ := hslots r hr_lt
            rw [hEq] at ha
            exact (list_lookup_eq_none_iff _ _).mp hlook _ ha rfl
    · intro st h
      dsimp only [dedupSim] at h
      cases hrec : dedupSim D hist k (Nat.le_of_succ_le hk) with
      | inl _ => rw [hrec] at h; cases h
      | inr st₀ =>
        rcases st₀ with ⟨cache₀, origHist₀, nextIdx₀⟩
        rw [hrec] at h; dsimp only at h
        obtain ⟨hidx_k, hidx_m, hslots, hcache⟩ := ih'.2 _ hrec
        cases hlook : cache₀.lookup (D.query ⟨k, hk⟩ origHist₀) with
        | some _ =>
          rw [hlook] at h; cases h
          exact ⟨Nat.le_succ_of_le hidx_k, hidx_m, hslots, hcache⟩
        | none =>
          rw [hlook] at h; dsimp only at h
          by_cases hlt : nextIdx₀ < m
          · rw [dite_eq_left hlt] at h; cases h
            refine ⟨Nat.succ_le_succ hidx_k, hlt, ?_, ?_⟩
            · intro r hr
              dsimp only at hr
              by_cases hreq : r.val = nextIdx₀
              · have hsim_r := dedupSim_takeHist_of_le D hist (Nat.le_of_lt r.isLt) k
                  (Nat.le_of_succ_le hk) (cache₀, origHist₀, nextIdx₀) hrec
                  (by dsimp only; omega)
                have hsim_k1 : dedupSim D (takeHist hist r.val (Nat.le_of_lt r.isLt)) (k + 1) hk =
                    Sum.inl (D.query ⟨k, hk⟩ origHist₀) := by
                  dsimp only [dedupSim]; rw [hsim_r]; dsimp only; rw [hlook]; dsimp only
                  rw [dite_eq_right (by omega : ¬ nextIdx₀ < r.val)]
                have hsim_q := dedupSim_inl_mono D _ hk le_rfl hk hsim_k1
                have hq_eq : D.dedup.query ⟨r.val, Nat.lt_of_lt_of_le r.isLt hm⟩
                    (takeHist hist r.val (Nat.le_of_lt r.isLt)) = D.query ⟨k, hk⟩ origHist₀ := by
                  dsimp only [DetQueryCounter.dedup]; rw [hsim_q]
                refine ⟨hist ⟨nextIdx₀, hlt⟩, ?_⟩
                rw [hq_eq]; exact List.mem_cons_self
              · obtain ⟨a, ha⟩ := hslots r (by dsimp only; omega)
                exact ⟨a, List.mem_cons_of_mem _ ha⟩
            · intro p hp
              rw [List.mem_cons] at hp
              rcases hp with rfl | hp'
              · exact ⟨⟨k, hk⟩, origHist₀, rfl⟩
              · exact hcache p hp'
          · rw [dite_eq_right hlt] at h; cases h

/-- Along any length-$q$ transcript `tr`, the $q$ queries issued by `D.dedup` are pairwise
syntactically distinct. -/
private lemma dedup_queries_pairwise_distinct {n q : ℕ} (D : DetQueryCounter n q)
    (tr : Fin q → Option (Fin n → Bool)) {i j : Fin q} (hij : i < j) :
    D.dedup.query i (takeHist tr i.val (Nat.le_of_lt i.isLt)) ≠
      D.dedup.query j (takeHist tr j.val (Nat.le_of_lt j.isLt)) := by
  have hj_le : j.val ≤ q := Nat.le_of_lt j.isLt
  have hstruct_j := dedupSim_struct D hj_le (takeHist tr j.val hj_le) q le_rfl
  dsimp only [DetQueryCounter.dedup]
  cases hsim_j : dedupSim D (takeHist tr j.val hj_le) q le_rfl with
  | inl ψj =>
    obtain ⟨_, hneq⟩ := hstruct_j.1 ψj hsim_j
    exact hneq ⟨i.val, hij⟩
  | inr _ =>
    have hi_le : i.val ≤ q := Nat.le_of_lt i.isLt
    have hstruct_i := dedupSim_struct D hi_le (takeHist tr i.val hi_le) q le_rfl
    cases hsim_i : dedupSim D (takeHist tr i.val hi_le) q le_rfl with
    | inl ψi =>
      obtain ⟨⟨k, hk, hEq⟩, _⟩ := hstruct_i.1 ψi hsim_i
      rw [hEq]; exact (freshPad_ne_query D j.val k hk).symm
    | inr _ =>
      intro hpad
      exact Nat.ne_of_lt hij (freshPad_injective D hpad)

/-- Against any deterministic oracle $O$ and any input formula $\varphi$, `dedupSim` reconstructs
the exact original oracle trace of $D$. -/
private lemma dedupSim_runSatOracle {n q : ℕ} (D : DetQueryCounter n q)
    (O : BooleanCircuit.Formula (Fin n) → Option (Fin n → Bool))
    (φ : BooleanCircuit.Formula (Fin n)) :
    ∀ (k : ℕ) (hk : k ≤ q),
      ∃ st : DedupTuple n k,
        dedupSim D (D.dedup.runSatOracleTrace O φ) k hk = Sum.inr st ∧
        st.2.1 = D.runSatOraclePrefix O φ k hk ∧
        (∀ p ∈ st.1, p.2 = O (φ.inf p.1)) := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨([], Fin.elim0, 0), rfl, ?_, fun _ hp ↦ by simp at hp⟩
    exact (D.runSatOraclePrefix_zero O φ).symm
  | succ k ih =>
    obtain ⟨st₀, hsim₀, hhist₀, hcache₀⟩ := ih (Nat.le_of_succ_le hk)
    rcases st₀ with ⟨cache₀, origHist₀, nextIdx₀⟩
    have hidx_k : nextIdx₀ ≤ k :=
      ((dedupSim_struct D le_rfl (D.dedup.runSatOracleTrace O φ) k
        (Nat.le_of_succ_le hk)).2 (cache₀, origHist₀, nextIdx₀) hsim₀).1
    dsimp only at hhist₀ hcache₀
    cases hlook : cache₀.lookup (D.query ⟨k, hk⟩ origHist₀) with
    | some a =>
      have ha : a = O (φ.inf (D.query ⟨k, hk⟩ origHist₀)) :=
        hcache₀ _ (list_lookup_eq_some_mem hlook)
      refine ⟨(cache₀, Fin.snoc origHist₀ a, nextIdx₀), ?_, ?_, hcache₀⟩
      · dsimp only [dedupSim]; rw [hsim₀]; dsimp only; rw [hlook]
      · simp only [DetQueryCounter.runSatOraclePrefix_succ, hhist₀, ha]
    | none =>
      have hlt : nextIdx₀ < q := Nat.lt_of_le_of_lt hidx_k hk
      set tr := D.dedup.runSatOracleTrace O φ
      have htake_prefix : ∀ (j : ℕ) (hj : j ≤ q),
          takeHist tr j hj = D.dedup.runSatOraclePrefix O φ j hj := fun j hj ↦ by
        dsimp only [tr]; rw [DetQueryCounter.runSatOracleTrace_def]
        exact takeHist_runSatOraclePrefix D.dedup O φ q le_rfl j hj
      have htr_entry : tr ⟨nextIdx₀, hlt⟩ =
          O (φ.inf (D.dedup.query ⟨nextIdx₀, hlt⟩
            (takeHist tr nextIdx₀ (Nat.le_of_lt hlt)))) := by
        have h2 := congr_fun (htake_prefix (nextIdx₀ + 1) hlt) (Fin.last nextIdx₀)
        dsimp only [takeHist] at h2
        rw [DetQueryCounter.runSatOraclePrefix_succ, Fin.snoc_last,
          ← htake_prefix nextIdx₀ (Nat.le_of_lt hlt)] at h2
        exact h2
      have hsim_prefix := dedupSim_takeHist_of_le D tr (Nat.le_of_lt hlt) k
        (Nat.le_of_succ_le hk) (cache₀, origHist₀, nextIdx₀) hsim₀ le_rfl
      have hsim_k1 : dedupSim D (takeHist tr nextIdx₀ (Nat.le_of_lt hlt)) (k + 1) hk =
          Sum.inl (D.query ⟨k, hk⟩ origHist₀) := by
        dsimp only [dedupSim]; rw [hsim_prefix]; dsimp only; rw [hlook]; dsimp only
        rw [dite_eq_right (Nat.lt_irrefl _)]
      have hsim_q := dedupSim_inl_mono D _ hk le_rfl hk hsim_k1
      have hq_eq :
          D.dedup.query ⟨nextIdx₀, hlt⟩ (takeHist tr nextIdx₀ (Nat.le_of_lt hlt)) =
            D.query ⟨k, hk⟩ origHist₀ := by
        dsimp only [DetQueryCounter.dedup]; rw [hsim_q]
      have ha : tr ⟨nextIdx₀, hlt⟩ = O (φ.inf (D.query ⟨k, hk⟩ origHist₀)) := by
        rw [htr_entry, hq_eq]
      refine ⟨((D.query ⟨k, hk⟩ origHist₀, tr ⟨nextIdx₀, hlt⟩) :: cache₀,
        Fin.snoc origHist₀ (tr ⟨nextIdx₀, hlt⟩), nextIdx₀ + 1), ?_, ?_, ?_⟩
      · dsimp only [dedupSim]; rw [hsim₀]; dsimp only; rw [hlook]; dsimp only
        rw [dite_eq_left hlt]
      · simp only [DetQueryCounter.runSatOraclePrefix_succ, hhist₀, ha]
      · intro p hp
        rw [List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact ha
        · exact hcache₀ p hp'

/-- Syntactic query deduplication preserves the deterministic SAT-oracle output of $D$ on every
formula $\varphi$ and every oracle $O$. -/
lemma DetQueryCounter.runSatOracle_dedup {n q : ℕ} (D : DetQueryCounter n q)
    (O : BooleanCircuit.Formula (Fin n) → Option (Fin n → Bool))
    (φ : BooleanCircuit.Formula (Fin n)) :
    D.dedup.runSatOracle O φ = D.runSatOracle O φ := by
  obtain ⟨st, hsim, hhist, _⟩ := dedupSim_runSatOracle D O φ q le_rfl
  rcases st with ⟨cache, origHist, nextIdx⟩
  dsimp only at hhist
  rw [DetQueryCounter.runSatOracle_def, DetQueryCounter.runSatOracle_def]
  change (match dedupSim D (D.dedup.runSatOracleTrace O φ) q le_rfl with
    | Sum.inl _ => 0
    | Sum.inr (_, origHist, _) => D.output origHist) = D.output (D.runSatOracleTrace O φ)
  rw [hsim, hhist, ← DetQueryCounter.runSatOracleTrace_def]

/-- Finite set of all formulas $\varphi \wedge \psi$ that a deterministic $q$-query counter $D$
can ever submit to the oracle on input $\varphi$. -/
private def reachableQueries {n q : ℕ} (D : DetQueryCounter n q)
    (φ : BooleanCircuit.Formula (Fin n)) : Finset (BooleanCircuit.Formula (Fin n)) :=
  Finset.univ.biUnion fun i : Fin q ↦
    Finset.univ.image fun hist : Fin i.val → Option (Fin n → Bool) ↦ φ.inf (D.query i hist)

private lemma mem_reachableQueries {n q : ℕ} (D : DetQueryCounter n q)
    (φ : BooleanCircuit.Formula (Fin n)) (i : Fin q) (hist : Fin i.val → Option (Fin n → Bool)) :
    φ.inf (D.query i hist) ∈ reachableQueries D φ := by
  simp only [reachableQueries, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and]
  exact ⟨i, hist, rfl⟩

/-- Canonical fallback SAT-oracle answer on $\psi$: picks a satisfying assignment when one exists
and `none` otherwise. -/
private noncomputable def defaultSatAnswer {n : ℕ} (ψ : BooleanCircuit.Formula (Fin n)) :
    Option (Fin n → Bool) := by
  classical
  exact if hne : (sol ψ).Nonempty then some hne.choose else none

private lemma defaultSatAnswer_spec {n : ℕ} (ψ : BooleanCircuit.Formula (Fin n)) :
    (∀ s, defaultSatAnswer ψ = some s → s ∈ sol ψ) ∧
      (defaultSatAnswer ψ = none ↔ sol ψ = ∅) := by
  classical
  dsimp only [defaultSatAnswer]
  by_cases hne : (sol ψ).Nonempty
  · rw [dite_eq_left hne]
    refine ⟨fun s hs ↦ ?_, ?_⟩
    · cases hs; exact hne.choose_spec
    · exact ⟨(fun h ↦ by cases h), fun hemp ↦ absurd hemp hne.ne_empty⟩
  · rw [dite_eq_right hne]
    exact ⟨(fun _ hs ↦ by cases hs),
      ⟨fun _ ↦ Finset.not_nonempty_iff_eq_empty.mp hne, fun _ ↦ rfl⟩⟩

/-- Extends a partial oracle table `f` on a finite set `QSet` to a total valid SAT oracle. -/
private noncomputable def extOracle {n : ℕ} (QSet : Finset (BooleanCircuit.Formula (Fin n)))
    (f : QSet → Option (Fin n → Bool)) (ψ : BooleanCircuit.Formula (Fin n)) :
    Option (Fin n → Bool) :=
  if hmem : ψ ∈ QSet then
    match f ⟨ψ, hmem⟩ with
    | some s => if s ∈ sol ψ then some s else defaultSatAnswer ψ
    | none => defaultSatAnswer ψ
  else
    defaultSatAnswer ψ

private lemma isSatOracle_extOracle {n : ℕ} (QSet : Finset (BooleanCircuit.Formula (Fin n)))
    (f : QSet → Option (Fin n → Bool)) : IsSatOracle n (extOracle QSet f) := by
  rw [isSatOracle_iff]
  intro ψ
  dsimp only [extOracle]
  by_cases hmem : ψ ∈ QSet
  · rw [dite_eq_left hmem]
    cases hf : f ⟨ψ, hmem⟩ with
    | none => exact defaultSatAnswer_spec ψ
    | some s =>
      dsimp only
      by_cases hs : s ∈ sol ψ
      · rw [ite_eq_left hs]
        refine ⟨fun s' hs' ↦ ?_, ?_⟩
        · cases hs'; exact hs
        · exact ⟨(fun h ↦ by cases h), fun hemp ↦ absurd (hemp ▸ hs) (Finset.notMem_empty s)⟩
      · rw [ite_eq_right hs]; exact defaultSatAnswer_spec ψ
  · rw [dite_eq_right hmem]; exact defaultSatAnswer_spec ψ

private lemma extOracle_eq_of_valid {n : ℕ} {QSet : Finset (BooleanCircuit.Formula (Fin n))}
    {f : QSet → Option (Fin n → Bool)} {φ ψ : BooleanCircuit.Formula (Fin n)}
    (hmem : φ.inf ψ ∈ QSet)
    (hpos : satSampleOracle φ ψ (f ⟨φ.inf ψ, hmem⟩) ≠ 0) :
    extOracle QSet f (φ.inf ψ) = f ⟨φ.inf ψ, hmem⟩ := by
  dsimp only [extOracle]
  rw [dite_eq_left hmem]
  cases hf : f ⟨φ.inf ψ, hmem⟩ with
  | none =>
    rw [hf, satSampleOracle_apply_none] at hpos
    have hemp : sol (φ.inf ψ) = ∅ := by
      by_contra hne
      rw [ite_eq_right hne] at hpos; exact hpos rfl
    exact (defaultSatAnswer_spec (φ.inf ψ)).2.mpr hemp
  | some s =>
    rw [hf, satSampleOracle_apply_some] at hpos
    have hs : s ∈ sol (φ.inf ψ) := by
      by_contra hnot
      rw [ite_eq_right hnot] at hpos; exact hpos rfl
    dsimp only
    rw [ite_eq_left hs]

/-- Product probability weight of a finite oracle table `f : QSet → Option (Fin n → Bool)` drawn
independently from `satSampleOracle Formula.top ψ` at each $\psi \in QSet$. -/
private noncomputable def tableWeight {n : ℕ} (QSet : Finset (BooleanCircuit.Formula (Fin n)))
    (f : QSet → Option (Fin n → Bool)) : ℝ≥0∞ :=
  ∏ q : QSet, satSampleOracle BooleanCircuit.Formula.top q.val (f q)

private lemma sum_tableWeight {n : ℕ} (QSet : Finset (BooleanCircuit.Formula (Fin n))) :
    ∑ f : QSet → Option (Fin n → Bool), tableWeight QSet f = 1 := by
  dsimp only [tableWeight]
  rw [← Fintype.prod_sum]
  refine Finset.prod_eq_one fun q _ ↦ ?_
  calc ∑ a : Option (Fin n → Bool), satSampleOracle BooleanCircuit.Formula.top q.val a
      = ∑' a : Option (Fin n → Bool), satSampleOracle BooleanCircuit.Formula.top q.val a :=
        (tsum_fintype _).symm
    _ = 1 := (satSampleOracle BooleanCircuit.Formula.top q.val).tsum_coe

/-- Marginalization of `tableWeight QSet` onto a subset `S : Finset QSet`. -/
private lemma sum_tableWeight_restricted {n : ℕ} (QSet : Finset (BooleanCircuit.Formula (Fin n)))
    (S : Finset QSet) (val : QSet → Option (Fin n → Bool)) :
    ∑ f : QSet → Option (Fin n → Bool),
        (if ∀ q ∈ S, f q = val q then tableWeight QSet f else 0) =
      ∏ q ∈ S, satSampleOracle BooleanCircuit.Formula.top q.val (val q) := by
  classical
  have hterm : ∀ f : QSet → Option (Fin n → Bool),
      (if ∀ q ∈ S, f q = val q then tableWeight QSet f else 0) =
        ∏ q : QSet,
          if q ∈ S then
            (if f q = val q then satSampleOracle BooleanCircuit.Formula.top q.val (f q) else 0)
          else
            satSampleOracle BooleanCircuit.Formula.top q.val (f q) := by
    intro f
    by_cases hall : ∀ q ∈ S, f q = val q
    · rw [ite_eq_left hall]
      dsimp only [tableWeight]
      refine Finset.prod_congr rfl fun q _ ↦ ?_
      by_cases hq : q ∈ S
      · rw [ite_eq_left hq, ite_eq_left (hall q hq)]
      · rw [ite_eq_right hq]
    · rw [ite_eq_right hall]
      push Not at hall
      obtain ⟨q₀, hq₀, hne⟩ := hall
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ q₀) ?_
      rw [ite_eq_left hq₀, ite_eq_right hne]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun q a ↦
    if q ∈ S then
      (if a = val q then satSampleOracle BooleanCircuit.Formula.top q.val a else 0)
    else
      satSampleOracle BooleanCircuit.Formula.top q.val a)]
  calc
    ∏ q : QSet, ∑ a : Option (Fin n → Bool),
        (if q ∈ S then
          (if a = val q then satSampleOracle BooleanCircuit.Formula.top q.val a else 0)
        else
          satSampleOracle BooleanCircuit.Formula.top q.val a)
      = ∏ q : QSet,
          if q ∈ S then satSampleOracle BooleanCircuit.Formula.top q.val (val q) else 1 := by
        refine Finset.prod_congr rfl fun q _ ↦ ?_
        by_cases hq : q ∈ S
        · simp only [hq, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
        · simp only [hq, ↓reduceIte]
          calc ∑ a : Option (Fin n → Bool), satSampleOracle BooleanCircuit.Formula.top q.val a
              = ∑' a : Option (Fin n → Bool),
                  satSampleOracle BooleanCircuit.Formula.top q.val a := (tsum_fintype _).symm
            _ = 1 := (satSampleOracle BooleanCircuit.Formula.top q.val).tsum_coe
    _ = ∏ q ∈ S, satSampleOracle BooleanCircuit.Formula.top q.val (val q) := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
        refine Finset.prod_congr ?_ fun _ _ ↦ rfl
        ext q; simp

/-- Transcript probability identity for a query-distinct counter against a finite product oracle
table on `QSet`. -/
private lemma runSatSampleTrace_eq_sum_tableWeight {n q : ℕ} (D : DetQueryCounter n q)
    (φ : BooleanCircuit.Formula (Fin n)) (QSet : Finset (BooleanCircuit.Formula (Fin n)))
    (hQ : reachableQueries D φ ⊆ QSet)
    (hdistinct : ∀ (tr : Fin q → Option (Fin n → Bool)) (i j : Fin q), i < j →
      D.query i (takeHist tr i.val (Nat.le_of_lt i.isLt)) ≠
        D.query j (takeHist tr j.val (Nat.le_of_lt j.isLt)))
    (tr : Fin q → Option (Fin n → Bool)) :
    D.runSatSampleTrace φ tr =
      ∑ f : QSet → Option (Fin n → Bool),
        if D.runSatOracleTrace (extOracle QSet f) φ = tr then tableWeight QSet f else 0 := by
  classical
  have hprod : ∀ (i : ℕ) (hi : i ≤ q),
      D.runSatSamplePrefix φ i hi (takeHist tr i hi) =
        ∏ r : Fin i,
          satSampleOracle φ (D.query ⟨r.val, Nat.lt_of_lt_of_le r.isLt hi⟩
            (takeHist tr r.val (Nat.le_of_lt (Nat.lt_of_lt_of_le r.isLt hi))))
            (tr ⟨r.val, Nat.lt_of_lt_of_le r.isLt hi⟩) := by
    intro i hi
    induction i with
    | zero =>
      have h0 : takeHist tr 0 hi = Fin.elim0 := funext fun r ↦ Fin.elim0 r
      rw [h0, DetQueryCounter.runSatSamplePrefix_zero, PMF.pure_apply_self, Fin.prod_univ_zero]
    | succ i ih =>
      rw [DetQueryCounter.runSatSamplePrefix_succ_apply]
      have hinit : Fin.init (takeHist tr (i + 1) hi) = takeHist tr i (Nat.le_of_succ_le hi) := rfl
      have hlast : takeHist tr (i + 1) hi (Fin.last i) = tr ⟨i, hi⟩ := rfl
      rw [hinit, hlast, ih (Nat.le_of_succ_le hi), Fin.prod_univ_castSucc]
      rfl
  have htrace_prod : D.runSatSampleTrace φ tr =
      ∏ r : Fin q,
        satSampleOracle φ (D.query r (takeHist tr r.val (Nat.le_of_lt r.isLt))) (tr r) := by
    have htake_q : takeHist tr q le_rfl = tr := funext fun _ ↦ rfl
    rw [DetQueryCounter.runSatSampleTrace_def, ← htake_q]
    exact hprod q le_rfl
  let qAt : Fin q → QSet := fun r ↦
    ⟨φ.inf (D.query r (takeHist tr r.val (Nat.le_of_lt r.isLt))),
      hQ (mem_reachableQueries D φ r _)⟩
  have hqAt_inj : Function.Injective qAt := by
    intro r₁ r₂ hEq
    by_contra hne
    have hqeq : D.query r₁ (takeHist tr r₁.val (Nat.le_of_lt r₁.isLt)) =
        D.query r₂ (takeHist tr r₂.val (Nat.le_of_lt r₂.isLt)) :=
      (BooleanCircuit.Formula.inf.inj (congr_arg Subtype.val hEq)).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hdistinct tr r₁ r₂ hlt hqeq
    · exact hdistinct tr r₂ r₁ hgt hqeq.symm
  let S : Finset QSet := Finset.univ.image qAt
  let val : QSet → Option (Fin n → Bool) := fun x ↦
    if h : ∃ r : Fin q, qAt r = x then tr h.choose else none
  have hval_qAt : ∀ r : Fin q, val (qAt r) = tr r := by
    intro r
    dsimp only [val]
    have hex : ∃ r' : Fin q, qAt r' = qAt r := ⟨r, rfl⟩
    rw [dite_eq_left hex, hqAt_inj hex.choose_spec]
  have horacle_top : ∀ r : Fin q,
      satSampleOracle φ (D.query r (takeHist tr r.val (Nat.le_of_lt r.isLt))) =
        satSampleOracle BooleanCircuit.Formula.top (qAt r).val := fun r ↦
    satSampleOracle_eq_of_sol_eq (by simp only [qAt, sol_inf, sol_top, Finset.univ_inter])
  have hsum_eq :
      (∑ f : QSet → Option (Fin n → Bool),
        if D.runSatOracleTrace (extOracle QSet f) φ = tr then tableWeight QSet f else 0) =
      ∑ f : QSet → Option (Fin n → Bool),
        if ∀ x ∈ S, f x = val x then tableWeight QSet f else 0 := by
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases hw : tableWeight QSet f = 0
    · rw [hw]; split_ifs <;> rfl
    · have hf_pos : ∀ x : QSet, satSampleOracle BooleanCircuit.Formula.top x.val (f x) ≠ 0 :=
        fun x hzero ↦ hw (Finset.prod_eq_zero (Finset.mem_univ x) hzero)
      have hiff : D.runSatOracleTrace (extOracle QSet f) φ = tr ↔ ∀ x ∈ S, f x = val x := by
        constructor
        · intro htr x hx
          simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hx
          obtain ⟨r, rfl⟩ := hx
          rw [hval_qAt r]
          have hpref : ∀ (i : ℕ) (hi : i ≤ q),
              D.runSatOraclePrefix (extOracle QSet f) φ i hi = takeHist tr i hi := by
            intro i hi
            have h := takeHist_runSatOraclePrefix D (extOracle QSet f) φ q le_rfl i hi
            rw [← DetQueryCounter.runSatOracleTrace_def, htr] at h
            exact h.symm
          have hr_step := congr_fun (hpref (r.val + 1) r.isLt) (Fin.last r.val)
          rw [DetQueryCounter.runSatOraclePrefix_succ, Fin.snoc_last,
            hpref r.val (Nat.le_of_lt r.isLt)] at hr_step
          have hpos_r : satSampleOracle φ (D.query r (takeHist tr r.val (Nat.le_of_lt r.isLt)))
              (f (qAt r)) ≠ 0 := by
            rw [horacle_top r]; exact hf_pos (qAt r)
          rw [extOracle_eq_of_valid (qAt r).property hpos_r] at hr_step
          exact hr_step
        · intro hall
          have hpref : ∀ (i : ℕ) (hi : i ≤ q),
              D.runSatOraclePrefix (extOracle QSet f) φ i hi = takeHist tr i hi := by
            intro i hi
            induction i with
            | zero =>
              rw [DetQueryCounter.runSatOraclePrefix_zero]
              funext s; exact Fin.elim0 s
            | succ i ih =>
              rw [DetQueryCounter.runSatOraclePrefix_succ, ih (Nat.le_of_succ_le hi)]
              have hmem : qAt ⟨i, hi⟩ ∈ S := Finset.mem_image_of_mem qAt (Finset.mem_univ _)
              have hfr : f (qAt ⟨i, hi⟩) = tr ⟨i, hi⟩ := by rw [hall _ hmem, hval_qAt]
              have hpos_r : satSampleOracle φ
                  (D.query ⟨i, hi⟩ (takeHist tr i (Nat.le_of_succ_le hi)))
                  (f (qAt ⟨i, hi⟩)) ≠ 0 := by
                rw [horacle_top ⟨i, hi⟩]; exact hf_pos (qAt ⟨i, hi⟩)
              have hext := extOracle_eq_of_valid (qAt ⟨i, hi⟩).property hpos_r
              change Fin.snoc (takeHist tr i (Nat.le_of_succ_le hi))
                (extOracle QSet f (qAt ⟨i, hi⟩).val) = takeHist tr (i + 1) hi
              rw [hext, hfr]
              funext s
              by_cases hs : s.val < i
              · have hfin : s = (⟨s.val, hs⟩ : Fin i).castSucc := by ext; rfl
                rw [hfin, Fin.snoc_castSucc]; rfl
              · have hfin : s = Fin.last i := by
                  ext; simp only [Fin.val_last]; have := s.isLt; omega
                rw [hfin, Fin.snoc_last]; rfl
          rw [DetQueryCounter.runSatOracleTrace_def, hpref q le_rfl]
          funext s; rfl
      by_cases hcond : ∀ x ∈ S, f x = val x
      · rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond]
      · rw [ite_eq_right (mt hiff.mp hcond), ite_eq_right hcond]
  rw [hsum_eq, sum_tableWeight_restricted, htrace_prod,
    Finset.prod_image (fun r₁ _ r₂ _ h ↦ hqAt_inj h)]
  exact Finset.prod_congr rfl fun r _ ↦ by rw [horacle_top r, hval_qAt r]

/-- Expected-error equivalence between `D.dedup` against `satSampleOracle` and `D` against random
`extOracle QSet f` tables. -/
private lemma satSampleErrorProb_dedup_eq_expected_satOracle {n q : ℕ} (D : DetQueryCounter n q)
    (ε : ℝ) (φ : BooleanCircuit.Formula (Fin n))
    (QSet : Finset (BooleanCircuit.Formula (Fin n)))
    (hQ : reachableQueries D.dedup φ ⊆ QSet) :
    D.dedup.satSampleErrorProb ε φ =
      ∑ f : QSet → Option (Fin n → Bool),
        tableWeight QSet f *
          @ite ℝ≥0∞ (IsApproxEst (sol φ).card ε (D.runSatOracle (extOracle QSet f) φ))
            (Classical.propDecidable _) 0 1 := by
  classical
  rw [DetQueryCounter.satSampleErrorProb_eq_sum]
  have hstep :
      (∑ tr : Fin q → Option (Fin n → Bool),
        D.dedup.runSatSampleTrace φ tr *
          @ite ℝ≥0∞ (IsApproxEst (sol φ).card ε (D.dedup.output tr))
            (Classical.propDecidable _) 0 1) =
      ∑ tr : Fin q → Option (Fin n → Bool),
        ∑ f : QSet → Option (Fin n → Bool),
          (if D.dedup.runSatOracleTrace (extOracle QSet f) φ = tr then tableWeight QSet f else 0) *
            @ite ℝ≥0∞ (IsApproxEst (sol φ).card ε (D.dedup.output tr))
              (Classical.propDecidable _) 0 1 := by
    refine Finset.sum_congr rfl fun tr _ ↦ ?_
    rw [runSatSampleTrace_eq_sum_tableWeight D.dedup φ QSet hQ
      (fun tr' i j hij ↦ dedup_queries_pairwise_distinct D tr' hij) tr, Finset.sum_mul]
  rw [hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Finset.sum_eq_single (D.dedup.runSatOracleTrace (extOracle QSet f) φ)]
  · rw [ite_eq_left rfl, ← DetQueryCounter.runSatOracle_def, D.runSatOracle_dedup]
  · intro tr _ hne; rw [ite_eq_right (Ne.symm hne), zero_mul]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Reduction from $\mathsf{SAT}$ oracles to $\mathsf{SAT\textrm{-}Sample}$ oracles: any randomized
$q$-query $(\varepsilon, \delta)$-approximate model counter that succeeds against every
deterministic $\mathsf{SAT}$ oracle yields a randomized $q$-query
$(\varepsilon, \delta)$-approximate model counter under `satSampleOracle` (using the same seed
distribution and syntactically deduplicated deterministic counters). -/
theorem exists_satSampleCounter_of_satOracleCounter {n q : ℕ} {ε δ : ℝ}
    (Alg : RandQueryCounter.{u} n q) (hAlg : Alg.IsSatOracleApproxCounter ε δ) :
    ∃ Alg' : RandQueryCounter.{u} n q, Alg'.IsSatSampleApproxCounter ε δ := by
  classical
  refine ⟨⟨Alg.Seed, Alg.seedDist, fun r ↦ (Alg.det r).dedup⟩, ?_⟩
  rw [RandQueryCounter.isSatSampleApproxCounter_iff]
  intro φ
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ ?_
  let QSet : Finset (BooleanCircuit.Formula (Fin n)) :=
    F.biUnion fun r ↦ reachableQueries (Alg.det r).dedup φ
  have hQ : ∀ r ∈ F, reachableQueries (Alg.det r).dedup φ ⊆ QSet := fun r hr ↦
    Finset.subset_biUnion_of_mem (fun r' ↦ reachableQueries (Alg.det r').dedup φ) hr
  calc
    ∑ r ∈ F, Alg.seedDist r * (Alg.det r).dedup.satSampleErrorProb ε φ
        = ∑ r ∈ F, Alg.seedDist r *
            ∑ f : QSet → Option (Fin n → Bool),
              tableWeight QSet f *
                @ite ℝ≥0∞
                  (IsApproxEst (sol φ).card ε ((Alg.det r).runSatOracle (extOracle QSet f) φ))
                  (Classical.propDecidable _) 0 1 := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [satSampleErrorProb_dedup_eq_expected_satOracle (Alg.det r) ε φ QSet (hQ r hr)]
    _ = ∑ f : QSet → Option (Fin n → Bool),
          tableWeight QSet f *
            ∑ r ∈ F, Alg.seedDist r *
              @ite ℝ≥0∞
                (IsApproxEst (sol φ).card ε ((Alg.det r).runSatOracle (extOracle QSet f) φ))
                (Classical.propDecidable _) 0 1 := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
          ring
    _ ≤ ∑ f : QSet → Option (Fin n → Bool), tableWeight QSet f * ENNReal.ofReal δ := by
          refine Finset.sum_le_sum fun f _ ↦ mul_le_mul_right ?_ _
          refine le_trans (sum_le_tsum F) ?_
          exact (RandQueryCounter.isSatOracleApproxCounter_iff.mp hAlg)
            (extOracle QSet f) (isSatOracle_extOracle QSet f) φ
    _ = (∑ f : QSet → Option (Fin n → Bool), tableWeight QSet f) * ENNReal.ofReal δ := by
          rw [← Finset.sum_mul]
    _ = ENNReal.ofReal δ := by rw [sum_tableWeight, one_mul]

end SatOracleReduction

end Papers.arxiv_2306_10281

end
