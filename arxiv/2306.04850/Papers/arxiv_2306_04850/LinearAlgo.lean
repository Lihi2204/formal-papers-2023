module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarno N. Alanko, Elena Biagi, Simon J.
   Puglisi, "Longest Common Prefix Arrays for Succinct k-Spectra", arXiv:2306.04850,
   https://arxiv.org/abs/2306.04850. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Papers.arxiv_2306_04850.LIntervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Time LCS Array Construction (Section 5, Algorithm 2 and Theorem 1)

This module formalizes Algorithm 2 (`alg:linear`, `main.tex:385-412`) and Theorem 1
(`main.tex:436-442`) of Alanko, Biagi, and Puglisi (`arXiv:2306.04850`), together with formal
disproofs of the two Case-1 statement discrepancies in literal Algorithm 2 and sharp repairs.

## Main definitions

* `LinearLCSState`, `linearStepChar`, `linearStepInterval`, `linearLCSRound`: shared state and
  round transition of Algorithm 2 (`main.tex:388-406`).
* `linearLCSLiteral`, `linearLCSLiteralOuterRounds`: literal Algorithm 2 (`main.tex:385-412`) with
  `LCS[0] ← 0` only and unconditional `for i = 1..k` loop.
* `linearLCSAlgo`, `linearLCSSteps`: repaired Algorithm 2 (`LCS[1] ← 0` when `1 < n`, early exit
  when `I = []`), returning `List (Option ℕ)` and its elementary operation count.

## Main results

* `linearLCSLiteral_entry_one_none`, `linearLCSLiteral_ne_lcsArray`: disproof showing literal
  Algorithm 2 leaves index `1` (1-indexed `LCS[2]`) unset (`none`) on every input with
  `2 ≤ sbwtSize k Ts`.
* `sbwtSize_singleton_replicate`, `linearLCSLiteral_not_O_n`: disproof showing literal
  Algorithm 2 executes `k` outer rounds on `T = c₀^k` where `sbwtSize k {c₀^k} = 2`.
* `linearLCSAlgo_correct`, `linearLCSSteps_le`, `linearLCSAlgo_costIsBigO`: Theorem 1
  (`main.tex:436-442`) — repaired Algorithm 2 computes `lcsArray k Ts` in $O(n)$ time for constant
  alphabet size $\sigma$ (independent of $k$).
-/

public section

namespace Papers.arxiv_2306_04850

section LinearState

variable {α : Type*} [LinearOrder α] [Fintype α]

/-- State of Algorithm 2 (`main.tex:388-406`). -/
@[ext]
structure LinearLCSState (n : ℕ) where
  /-- Current partial LCS array (`none` represents `⊥`, `some v` represents finalized value `v`). -/
  lcs : Fin n → Option ℕ
  /-- Queue/list of intervals for the current round (`I`). -/
  curI : List (ℕ × ℕ)
  /-- Queue/list of intervals collected for the next round (`I'`). -/
  nextI : List (ℕ × ℕ)
  /-- Cumulative elementary operation count. -/
  steps : ℕ

/-- One character extension step of Algorithm 2 (`main.tex:396-400`). -/
def linearStepChar (k : ℕ) (Ts : Finset (List α)) (val : ℕ) (ℓ r : ℕ)
    (st : LinearLCSState (sbwtSize k Ts)) (c : α) : LinearLCSState (sbwtSize k Ts) :=
  let ext := extendRight k Ts ℓ r c
  let r' := ext.2
  if h : r' + 1 < sbwtSize k Ts then
    match st.lcs ⟨r' + 1, h⟩ with
    | none =>
      { st with
        lcs := Function.update st.lcs ⟨r' + 1, h⟩ (some val)
        nextI := ext :: st.nextI
        steps := st.steps + 1 }
    | some _ => { st with steps := st.steps + 1 }
  else
    { st with steps := st.steps + 1 }

/-- Processing one popped interval `(ℓ, r)` in Algorithm 2 (`main.tex:394-401`). -/
def linearStepInterval (k : ℕ) (Ts : Finset (List α)) (val : ℕ)
    (st : LinearLCSState (sbwtSize k Ts)) (iv : ℕ × ℕ) : LinearLCSState (sbwtSize k Ts) :=
  let chars := (enumerateRight k Ts iv.1 iv.2).sort (· ≤ ·)
  let st1 := chars.foldl (linearStepChar k Ts val iv.1 iv.2) st
  { st1 with steps := st1.steps + 1 }

/-- One outer round of Algorithm 2 (`main.tex:393-404`). -/
def linearLCSRound (k : ℕ) (Ts : Finset (List α)) (val : ℕ)
    (st : LinearLCSState (sbwtSize k Ts)) : LinearLCSState (sbwtSize k Ts) :=
  let st1 := st.curI.foldl (linearStepInterval k Ts val) st
  { lcs := st1.lcs
    curI := st1.nextI
    nextI := []
    steps := st1.steps + 1 }

private theorem linearStepChar_potential (k : ℕ) (Ts : Finset (List α)) (val ℓ r : ℕ)
    (st : LinearLCSState (sbwtSize k Ts)) (c : α) :
    (linearStepChar k Ts val ℓ r st c).nextI.length +
        unsetCount (linearStepChar k Ts val ℓ r st c).lcs =
      st.nextI.length + unsetCount st.lcs ∧
    (linearStepChar k Ts val ℓ r st c).steps = st.steps + 1 := by
  unfold linearStepChar
  dsimp only
  split_ifs with h
  · cases hval : st.lcs ⟨(extendRight k Ts ℓ r c).2 + 1, h⟩ with
    | none =>
      dsimp only
      have hu := unsetCount_update_some hval val
      refine ⟨?_, rfl⟩
      simp only [List.length_cons]
      omega
    | some _ => exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

private theorem linearStepInterval_potential (k : ℕ) (Ts : Finset (List α)) (val : ℕ)
    (st : LinearLCSState (sbwtSize k Ts)) (iv : ℕ × ℕ) :
    (linearStepInterval k Ts val st iv).nextI.length +
        unsetCount (linearStepInterval k Ts val st iv).lcs =
      st.nextI.length + unsetCount st.lcs ∧
    (linearStepInterval k Ts val st iv).steps ≤ st.steps + Fintype.card α + 1 := by
  unfold linearStepInterval
  dsimp only
  have hfold : ∀ (cs : List α) (s : LinearLCSState (sbwtSize k Ts)),
      (cs.foldl (linearStepChar k Ts val iv.1 iv.2) s).nextI.length +
          unsetCount (cs.foldl (linearStepChar k Ts val iv.1 iv.2) s).lcs =
        s.nextI.length + unsetCount s.lcs ∧
      (cs.foldl (linearStepChar k Ts val iv.1 iv.2) s).steps = s.steps + cs.length := by
    intro cs
    induction cs with
    | nil => intro s; exact ⟨rfl, rfl⟩
    | cons c cs ih =>
      intro s
      simp only [List.foldl_cons, List.length_cons]
      obtain ⟨hp1, hs1⟩ := linearStepChar_potential k Ts val iv.1 iv.2 s c
      obtain ⟨hp2, hs2⟩ := ih (linearStepChar k Ts val iv.1 iv.2 s c)
      omega
  obtain ⟨hp, hs⟩ := hfold ((enumerateRight k Ts iv.1 iv.2).sort (· ≤ ·)) st
  have hcard : ((enumerateRight k Ts iv.1 iv.2).sort (· ≤ ·)).length ≤ Fintype.card α := by
    rw [Finset.length_sort]
    exact Finset.card_le_univ _
  exact ⟨hp, by omega⟩

private theorem linearLCSRound_potential (k : ℕ) (Ts : Finset (List α)) (val : ℕ)
    (st : LinearLCSState (sbwtSize k Ts)) (hne : st.curI ≠ []) :
    (linearLCSRound k Ts val st).curI.length + (linearLCSRound k Ts val st).nextI.length +
        unsetCount (linearLCSRound k Ts val st).lcs + st.curI.length =
      st.curI.length + st.nextI.length + unsetCount st.lcs ∧
    (linearLCSRound k Ts val st).steps ≤
      st.steps + st.curI.length * (Fintype.card α + 2) := by
  unfold linearLCSRound
  dsimp only
  have hfold : ∀ (ivs : List (ℕ × ℕ)) (s : LinearLCSState (sbwtSize k Ts)),
      (ivs.foldl (linearStepInterval k Ts val) s).nextI.length +
          unsetCount (ivs.foldl (linearStepInterval k Ts val) s).lcs =
        s.nextI.length + unsetCount s.lcs ∧
      (ivs.foldl (linearStepInterval k Ts val) s).steps ≤
        s.steps + ivs.length * (Fintype.card α + 1) := by
    intro ivs
    induction ivs with
    | nil =>
      intro s
      exact ⟨rfl, by simp only [List.foldl_nil, List.length_nil, zero_mul, Nat.add_zero, le_rfl]⟩
    | cons iv ivs ih =>
      intro s
      simp only [List.foldl_cons, List.length_cons]
      obtain ⟨hp1, hs1⟩ := linearStepInterval_potential k Ts val s iv
      obtain ⟨hp2, hs2⟩ := ih (linearStepInterval k Ts val s iv)
      refine ⟨hp2.trans hp1, ?_⟩
      have hmul : (ivs.length + 1) * (Fintype.card α + 1) =
          ivs.length * (Fintype.card α + 1) + (Fintype.card α + 1) := by ring
      omega
  obtain ⟨hp, hs⟩ := hfold st.curI st
  have hpos : 1 ≤ st.curI.length := List.length_pos_of_ne_nil hne
  have hmul : st.curI.length * (Fintype.card α + 2) =
      st.curI.length * (Fintype.card α + 1) + st.curI.length := by ring
  exact ⟨by simp only [List.length_nil]; omega, by omega⟩

end LinearState

/-! ### Literal Algorithm 2 (`main.tex:385-412`) and Case-1 Discrepancy Disproofs -/

section LiteralAlgo2

variable {α : Type*} [LinearOrder α]

/-- Initial state of literal Algorithm 2 (`main.tex:388-391`): only `LCS[0]` (`LCS[1]` in
1-indexing) is initialized to `0`, while `I = [(0, n - 1)]` and `I' = [(0, 0)]`. -/
def linearLCSLiteralInit (k : ℕ) (Ts : Finset (List α)) : LinearLCSState (sbwtSize k Ts) where
  lcs := fun j ↦ if j.val = 0 then some 0 else none
  curI := [(0, sbwtSize k Ts - 1)]
  nextI := [(0, 0)]
  steps := 1

/-- Unconditional `k`-iteration outer loop of literal Algorithm 2 (`for i = 1..k`,
`main.tex:392-405`). -/
def linearLCSLiteralLoop [Fintype α] (k : ℕ) (Ts : Finset (List α)) :
    ℕ → ℕ → LinearLCSState (sbwtSize k Ts) → LinearLCSState (sbwtSize k Ts)
  | 0, _, st => st
  | rem + 1, val, st =>
    linearLCSLiteralLoop k Ts rem (val + 1) (linearLCSRound k Ts val st)

/-- Output of literal Algorithm 2 (`main.tex:385-412`). -/
def linearLCSLiteral [Fintype α] (k : ℕ) (Ts : Finset (List α)) : List (Option ℕ) :=
  List.ofFn (linearLCSLiteralLoop k Ts k 0 (linearLCSLiteralInit k Ts)).lcs

/-- Outer iteration count of literal Algorithm 2's `for i = 1..k` loop (`main.tex:392`). -/
def linearLCSLiteralOuterRounds (k : ℕ) (_Ts : Finset (List α)) : ℕ :=
  k

omit [LinearOrder α] in
theorem linearLCSLiteralOuterRounds_eq (k : ℕ) (Ts : Finset (List α)) :
    linearLCSLiteralOuterRounds k Ts = k := by
  rfl

theorem length_linearLCSLiteral [Fintype α] (k : ℕ) (Ts : Finset (List α)) :
    (linearLCSLiteral k Ts).length = sbwtSize k Ts := by
  simp only [linearLCSLiteral, List.length_ofFn]

private theorem linearStepChar_preserves_index_one [Fintype α] {k : ℕ} {Ts : Finset (List α)}
    {val ℓ r : ℕ} {st : LinearLCSState (sbwtSize k Ts)} {c : α}
    (hℓr : ℓ ≤ r) (hc : c ∈ enumerateRight k Ts ℓ r)
    (hn : 1 < sbwtSize k Ts) (h1 : st.lcs ⟨1, hn⟩ = none)
    (hvalid : ∀ iv ∈ st.nextI, iv.1 ≤ iv.2) :
    (linearStepChar k Ts val ℓ r st c).lcs ⟨1, hn⟩ = none ∧
    (∀ iv ∈ (linearStepChar k Ts val ℓ r st c).nextI, iv.1 ≤ iv.2) := by
  have hlt := (sbwtRank_lt_iff_mem_enumerateRight hℓr c).mpr hc
  have hr'_pos : 1 ≤ (extendRight k Ts ℓ r c).2 := by rw [extendRight_snd]; omega
  have hle_ext : (extendRight k Ts ℓ r c).1 ≤ (extendRight k Ts ℓ r c).2 := by
    rw [extendRight_fst, extendRight_snd]; omega
  unfold linearStepChar
  dsimp only
  split_ifs with h
  · cases st.lcs ⟨(extendRight k Ts ℓ r c).2 + 1, h⟩ with
    | none =>
      dsimp only
      have hne : (⟨1, hn⟩ : Fin (sbwtSize k Ts)) ≠ ⟨(extendRight k Ts ℓ r c).2 + 1, h⟩ := by
        intro heq
        have : (1 : ℕ) = (extendRight k Ts ℓ r c).2 + 1 := congrArg Fin.val heq
        omega
      refine ⟨by rw [Function.update_of_ne hne]; exact h1, fun iv hiv ↦ ?_⟩
      rcases List.mem_cons.mp hiv with rfl | hmem
      · exact hle_ext
      · exact hvalid iv hmem
    | some _ => exact ⟨h1, hvalid⟩
  · exact ⟨h1, hvalid⟩

private theorem linearStepInterval_preserves_index_one [Fintype α] {k : ℕ} {Ts : Finset (List α)}
    {val : ℕ} {st : LinearLCSState (sbwtSize k Ts)} {iv : ℕ × ℕ}
    (hiv : iv.1 ≤ iv.2) (hn : 1 < sbwtSize k Ts)
    (h1 : st.lcs ⟨1, hn⟩ = none) (hvalid : ∀ p ∈ st.nextI, p.1 ≤ p.2) :
    (linearStepInterval k Ts val st iv).lcs ⟨1, hn⟩ = none ∧
    (∀ p ∈ (linearStepInterval k Ts val st iv).nextI, p.1 ≤ p.2) := by
  unfold linearStepInterval
  dsimp only
  have hfold : ∀ (cs : List α), (∀ c ∈ cs, c ∈ enumerateRight k Ts iv.1 iv.2) →
      ∀ (s : LinearLCSState (sbwtSize k Ts)),
        s.lcs ⟨1, hn⟩ = none → (∀ p ∈ s.nextI, p.1 ≤ p.2) →
        (cs.foldl (linearStepChar k Ts val iv.1 iv.2) s).lcs ⟨1, hn⟩ = none ∧
        (∀ p ∈ (cs.foldl (linearStepChar k Ts val iv.1 iv.2) s).nextI, p.1 ≤ p.2) := by
    intro cs hcs
    induction cs with
    | nil => intro s h1' hv'; exact ⟨h1', hv'⟩
    | cons c cs ih =>
      intro s h1' hv'
      simp only [List.foldl_cons]
      obtain ⟨h1'', hv''⟩ := linearStepChar_preserves_index_one hiv
        (hcs c List.mem_cons_self) hn h1' hv'
      exact ih (fun x hx ↦ hcs x (List.mem_cons_of_mem c hx)) _ h1'' hv''
  exact hfold _ (fun c hc ↦ (Finset.mem_sort (· ≤ ·)).mp hc) st h1 hvalid

private theorem linearLCSRound_preserves_index_one [Fintype α] {k : ℕ} {Ts : Finset (List α)}
    {val : ℕ} {st : LinearLCSState (sbwtSize k Ts)} (hn : 1 < sbwtSize k Ts)
    (h1 : st.lcs ⟨1, hn⟩ = none)
    (hcur : ∀ p ∈ st.curI, p.1 ≤ p.2) (hnext : ∀ p ∈ st.nextI, p.1 ≤ p.2) :
    (linearLCSRound k Ts val st).lcs ⟨1, hn⟩ = none ∧
    (∀ p ∈ (linearLCSRound k Ts val st).curI, p.1 ≤ p.2) ∧
    (∀ p ∈ (linearLCSRound k Ts val st).nextI, p.1 ≤ p.2) := by
  unfold linearLCSRound
  dsimp only
  have hfold : ∀ (ivs : List (ℕ × ℕ)), (∀ p ∈ ivs, p.1 ≤ p.2) →
      ∀ (s : LinearLCSState (sbwtSize k Ts)),
        s.lcs ⟨1, hn⟩ = none → (∀ p ∈ s.nextI, p.1 ≤ p.2) →
        (ivs.foldl (linearStepInterval k Ts val) s).lcs ⟨1, hn⟩ = none ∧
        (∀ p ∈ (ivs.foldl (linearStepInterval k Ts val) s).nextI, p.1 ≤ p.2) := by
    intro ivs hivs
    induction ivs with
    | nil => intro s h1' hv'; exact ⟨h1', hv'⟩
    | cons iv ivs ih =>
      intro s h1' hv'
      simp only [List.foldl_cons]
      obtain ⟨h1'', hv''⟩ := linearStepInterval_preserves_index_one
        (hivs iv List.mem_cons_self) hn h1' hv'
      exact ih (fun x hx ↦ hivs x (List.mem_cons_of_mem iv hx)) _ h1'' hv''
  obtain ⟨h1', hv'⟩ := hfold st.curI hcur st h1 hnext
  exact ⟨h1', hv', fun _ hmem ↦ absurd hmem List.not_mem_nil⟩

/-- Case-1 discrepancy 1 (`main.tex:388-391`): literal Algorithm 2 never writes to index `1`
(1-indexed `LCS[2]`), leaving it `none` (`⊥`) on every input with `2 ≤ sbwtSize k Ts`. -/
theorem linearLCSLiteral_entry_one_none [Fintype α] {k : ℕ} {Ts : Finset (List α)}
    (hn : 2 ≤ sbwtSize k Ts) :
    (linearLCSLiteral k Ts)[1]'(by rw [length_linearLCSLiteral]; omega) = none := by
  have hn1 : 1 < sbwtSize k Ts := by omega
  simp only [linearLCSLiteral, List.getElem_ofFn]
  have hloop : ∀ (rem val : ℕ) (st : LinearLCSState (sbwtSize k Ts)),
      st.lcs ⟨1, hn1⟩ = none →
      (∀ p ∈ st.curI, p.1 ≤ p.2) → (∀ p ∈ st.nextI, p.1 ≤ p.2) →
      (linearLCSLiteralLoop k Ts rem val st).lcs ⟨1, hn1⟩ = none := by
    intro rem
    induction rem with
    | zero => intro _ _ h1 _ _; exact h1
    | succ rem ih =>
      intro val st h1 hcur hnext
      obtain ⟨h1', hcur', hnext'⟩ := linearLCSRound_preserves_index_one hn1 h1 hcur hnext
      exact ih (val + 1) _ h1' hcur' hnext'
  apply hloop k 0 (linearLCSLiteralInit k Ts)
  · simp only [linearLCSLiteralInit, one_ne_zero, ↓reduceIte]
  · intro p hp
    simp only [linearLCSLiteralInit, List.mem_singleton] at hp
    subst hp
    exact Nat.zero_le _
  · intro p hp
    simp only [linearLCSLiteralInit, List.mem_singleton] at hp
    subst hp
    exact le_rfl

/-- Corollary: literal Algorithm 2 does not match `(lcsArray k Ts).map some` whenever
`2 ≤ sbwtSize k Ts`. -/
theorem linearLCSLiteral_ne_lcsArray [Fintype α] {k : ℕ} {Ts : Finset (List α)}
    (hn : 2 ≤ sbwtSize k Ts) :
    linearLCSLiteral k Ts ≠ (lcsArray k Ts).map some := by
  intro heq
  have h1 := linearLCSLiteral_entry_one_none hn
  have h2 : (linearLCSLiteral k Ts)[1]'(by rw [length_linearLCSLiteral]; omega) =
      some (lcsVal k Ts ⟨1, by omega⟩) := by
    simp only [heq, List.getElem_map]
    rw [getElem_lcsArray k Ts (by omega)]
  rw [h1] at h2
  exact Option.some_ne_none _ h2.symm

/-- Case-1 discrepancy 2 (`main.tex:392`, Theorem 1 `main.tex:437`): for any `k > 0` and any
symbol `c₀ : α`, the singleton text `{c₀^k}` has non-empty $k$-spectrum `{c₀^k}`, empty
$k$-source set, and constant SBWT size `sbwtSize k {c₀^k} = 2`. -/
theorem sbwtSize_singleton_replicate {k : ℕ} (hk : 0 < k) (c₀ : α) :
    sbwtSize k ({List.replicate k c₀} : Finset (List α)) = 2 := by
  let Ts : Finset (List α) := {List.replicate k c₀}
  have hspec : kSpectrumMulti k Ts = {List.replicate k c₀} := by
    ext x
    rw [mem_kSpectrumMulti_iff]
    simp only [Ts, Finset.mem_singleton, exists_eq_left]
    constructor
    · rintro ⟨hxlen, s, t, hst⟩
      have hslen : s.length = 0 := by
        have := congrArg List.length hst
        simp only [List.length_append, List.length_replicate, hxlen] at this
        omega
      have htlen : t.length = 0 := by
        have := congrArg List.length hst
        simp only [List.length_append, List.length_replicate, hxlen] at this
        omega
      rw [List.eq_nil_of_length_eq_zero hslen, List.eq_nil_of_length_eq_zero htlen,
        List.nil_append, List.append_nil] at hst
      exact hst
    · rintro rfl
      exact ⟨List.length_replicate, [], [], by simp only [List.nil_append, List.append_nil]⟩
  have hsrc : kSourceSet k (kSpectrumMulti k Ts) = ∅ := by
    rw [hspec]
    ext x
    rw [mem_kSourceSet_iff]
    simp only [Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and, not_not]
    rintro rfl
    refine ⟨List.replicate k c₀, rfl, ?_⟩
    simp only [List.drop_replicate, List.take_replicate, Nat.min_eq_left (Nat.sub_le k 1)]
  have hpref : kPrefixSetMulti k (kSourceSet k (kSpectrumMulti k Ts)) = ∅ := by
    rw [hsrc]
    ext x
    rw [mem_kPrefixSetMulti_iff]
    simp only [Finset.notMem_empty, false_and, exists_false]
  have hext : extendedKSpectrum k Ts =
      {List.replicate k (⊥ : WithBot α), List.replicate k (c₀ : WithBot α)} := by
    ext x
    rw [mem_extendedKSpectrum_iff, hpref, hspec]
    simp only [Finset.mem_singleton, Finset.notMem_empty, false_or, Finset.mem_insert,
      exists_eq_left, List.map_replicate, eq_comm (a := List.replicate k (c₀ : WithBot α))]
    exact or_comm
  have hne : List.replicate k (⊥ : WithBot α) ≠ List.replicate k (c₀ : WithBot α) := by
    intro h
    have h0 := congrArg (fun l ↦ l[0]?) h
    cases k with
    | zero => omega
    | succ m =>
      simp only [List.replicate_succ, List.getElem?_cons_zero, Option.some.injEq] at h0
      exact WithBot.coe_ne_bot h0.symm
  rw [sbwtSize_eq_card, hext, Finset.card_pair hne]

/-- Literal Algorithm 2's unconditional `for i = 1..k` loop executes `k` outer rounds even when
`sbwtSize k Ts = 2`, so its outer iteration count is not $O(n)$ uniformly in `(k, Ts)`. -/
theorem linearLCSLiteral_not_O_n (c₀ : α) :
    ∀ C : ℕ, ∃ (k : ℕ) (Ts : Finset (List α)),
      0 < k ∧ (kSpectrumMulti k Ts).Nonempty ∧
        C * sbwtSize k Ts < linearLCSLiteralOuterRounds k Ts := by
  intro C
  refine ⟨2 * C + 1, {List.replicate (2 * C + 1) c₀}, by omega, ?_, ?_⟩
  · refine ⟨List.replicate (2 * C + 1) c₀, ?_⟩
    rw [mem_kSpectrumMulti_iff]
    exact ⟨List.replicate (2 * C + 1) c₀, Finset.mem_singleton_self _, List.length_replicate,
      [], [], by simp only [List.nil_append, List.append_nil]⟩
  · rw [sbwtSize_singleton_replicate (by omega) c₀]
    unfold linearLCSLiteralOuterRounds
    omega

end LiteralAlgo2

/-! ### Repaired Algorithm 2 and Theorem 1 (`main.tex:436-442`) -/

section RepairedAlgo2

variable {α : Type*} [LinearOrder α] [Fintype α]

/-- Initial state of repaired Algorithm 2 (`main.tex:388-391` with `LCS[1] ← 0` when `1 < n`,
matching the seeded `$`-interval `[0, 0]` in `I'`). -/
def linearLCSInit (k : ℕ) (Ts : Finset (List α)) : LinearLCSState (sbwtSize k Ts) where
  lcs := fun j ↦ if j.val = 0 ∨ j.val = 1 then some 0 else none
  curI := [(0, sbwtSize k Ts - 1)]
  nextI := if 1 < sbwtSize k Ts then [(0, 0)] else []
  steps := 2

/-- Repaired outer loop of Algorithm 2 (`main.tex:392-405`), terminating early once `I = []`. -/
def linearLCSLoop (k : ℕ) (Ts : Finset (List α)) :
    ℕ → ℕ → LinearLCSState (sbwtSize k Ts) → LinearLCSState (sbwtSize k Ts)
  | 0, _, st => st
  | rem + 1, val, st =>
    match st.curI with
    | [] => { st with steps := st.steps + 1 }
    | _ :: _ => linearLCSLoop k Ts rem (val + 1) (linearLCSRound k Ts val st)

/-- Repaired Algorithm 2 returning the computed `Option ℕ` LCS array (`main.tex:385-412`). -/
def linearLCSAlgo (k : ℕ) (Ts : Finset (List α)) : List (Option ℕ) :=
  List.ofFn (linearLCSLoop k Ts k 0 (linearLCSInit k Ts)).lcs

/-- Elementary operation count of repaired Algorithm 2 (`main.tex:436-442`). -/
def linearLCSSteps (k : ℕ) (Ts : Finset (List α)) : ℕ :=
  (linearLCSLoop k Ts k 0 (linearLCSInit k Ts)).steps

theorem length_linearLCSAlgo (k : ℕ) (Ts : Finset (List α)) :
    (linearLCSAlgo k Ts).length = sbwtSize k Ts := by
  simp only [linearLCSAlgo, List.length_ofFn]

/-- Loop invariant of repaired Algorithm 2 at depth `d ≥ 1`. -/
private def LinearLoopInv (k : ℕ) (Ts : Finset (List α)) (d : ℕ)
    (st : LinearLCSState (sbwtSize k Ts)) : Prop :=
  LCSInv k Ts d st.lcs ∧
  st.nextI = [] ∧
  ∀ ℓ r : ℕ, (ℓ, r) ∈ st.curI ↔ ∃ s : List (WithBot α), s.length = d ∧ IsLInterval k Ts ℓ r s

private def RoundPartialInv (k : ℕ) (Ts : Finset (List α)) (d : ℕ)
    (st : LinearLCSState (sbwtSize k Ts)) : Prop :=
  (∀ j : Fin (sbwtSize k Ts),
    if j.val = 0 then st.lcs j = some 0
    else if lcsVal k Ts j < d then st.lcs j = some (lcsVal k Ts j)
    else if lcsVal k Ts j = d then st.lcs j = none ∨ st.lcs j = some d
    else st.lcs j = none) ∧
  (∀ ℓ' r' : ℕ, (ℓ', r') ∈ st.nextI →
    (∃ s : List (WithBot α), s.length = d + 1 ∧ IsLInterval k Ts ℓ' r' s) ∧
    ∃ hr' : r' + 1 < sbwtSize k Ts, st.lcs ⟨r' + 1, hr'⟩ = some d) ∧
  (∀ j : Fin (sbwtSize k Ts), 0 < j.val → lcsVal k Ts j = d → st.lcs j = some d →
    ∃ ℓ' s, s.length = d + 1 ∧ IsLInterval k Ts ℓ' (j.val - 1) s ∧
      (ℓ', j.val - 1) ∈ st.nextI)

private theorem linearStepChar_roundPartialInv {k : ℕ} (hk : 0 < k) {Ts : Finset (List α)}
    {d ℓ r : ℕ} {s : List (WithBot α)} (hd : d < k) (hs : s.length = d)
    (hL : IsLInterval k Ts ℓ r s) {c : α} (hc : c ∈ enumerateRight k Ts ℓ r)
    {st : LinearLCSState (sbwtSize k Ts)} (hinv : RoundPartialInv k Ts d st) :
    let st' := linearStepChar k Ts d ℓ r st c
    RoundPartialInv k Ts d st' ∧
    (∀ j, st.lcs j ≠ none → st'.lcs j = st.lcs j) ∧
    (∀ p, p ∈ st.nextI → p ∈ st'.nextI) ∧
    (∀ ℓ' r', extendRight k Ts ℓ r c = (ℓ', r') →
      IsLInterval k Ts ℓ' r' (s ++ [(c : WithBot α)]) →
      ∃ hr' : r' + 1 < sbwtSize k Ts, st'.lcs ⟨r' + 1, hr'⟩ = some d ∧ (ℓ', r') ∈ st'.nextI) := by
  have hext_int := isColexInterval_extendRight hk hL.colex (by omega : s.length < k) hc
  obtain ⟨hlcs_inv, hnext_inv, hback_inv⟩ := hinv
  unfold linearStepChar
  dsimp only
  split_ifs with hr'
  · cases hcur : st.lcs ⟨(extendRight k Ts ℓ r c).2 + 1, hr'⟩ with
    | none =>
      dsimp only
      have hge : d ≤ lcsVal k Ts ⟨(extendRight k Ts ℓ r c).2 + 1, hr'⟩ := by
        have hj := hlcs_inv ⟨(extendRight k Ts ℓ r c).2 + 1, hr'⟩
        simp only [Nat.succ_ne_zero, ↓reduceIte] at hj
        by_contra hlt
        push Not at hlt
        simp only [hlt, ↓reduceIte] at hj
        rw [hcur] at hj
        exact Option.some_ne_none _ hj.symm
      have hlen_ext : (s ++ [(c : WithBot α)]).length = d + 1 := by
        simp only [List.length_append, List.length_singleton, hs]
      obtain ⟨hL_ext, hval_eq⟩ := isLInterval_of_ge_lcsVal hext_int hr' (by omega)
        (by rw [hlen_ext, Nat.add_sub_cancel]; exact hge)
      rw [hlen_ext, Nat.add_sub_cancel] at hval_eq
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · intro j
        dsimp only
        by_cases hjeq : j = ⟨(extendRight k Ts ℓ r c).2 + 1, hr'⟩
        · subst hjeq
          simp only [Nat.succ_ne_zero, ↓reduceIte, hval_eq, lt_self_iff_false, Function.update_self,
            or_true]
        · rw [Function.update_of_ne hjeq]
          exact hlcs_inv j
      · intro ℓ₁ r₁ hmem
        dsimp only at hmem ⊢
        rcases List.mem_cons.mp hmem with hpair | hmem_old
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
          exact ⟨⟨s ++ [(c : WithBot α)], hlen_ext, hL_ext⟩, hr', Function.update_self _ _ _⟩
        · obtain ⟨hL1, hr1, hl1⟩ := hnext_inv ℓ₁ r₁ hmem_old
          refine ⟨hL1, hr1, ?_⟩
          by_cases hjeq : (⟨r₁ + 1, hr1⟩ : Fin (sbwtSize k Ts)) =
              ⟨(extendRight k Ts ℓ r c).2 + 1, hr'⟩
          · rw [hjeq, Function.update_self]
          · rw [Function.update_of_ne hjeq]; exact hl1
      · intro j hjpos hjd hsome
        dsimp only at hsome ⊢
        by_cases hjeq : j = ⟨(extendRight k Ts ℓ r c).2 + 1, hr'⟩
        · subst hjeq
          refine ⟨(extendRight k Ts ℓ r c).1, s ++ [(c : WithBot α)], hlen_ext, ?_, ?_⟩
          · simpa only [Nat.add_sub_cancel] using hL_ext
          · simp only [Nat.add_sub_cancel, List.mem_cons, true_or]
        · rw [Function.update_of_ne hjeq] at hsome
          obtain ⟨ℓ₁, s₁, hs₁, hL₁, hm₁⟩ := hback_inv j hjpos hjd hsome
          exact ⟨ℓ₁, s₁, hs₁, hL₁, List.mem_cons_of_mem _ hm₁⟩
      · intro j hne
        by_cases hjeq : j = ⟨(extendRight k Ts ℓ r c).2 + 1, hr'⟩
        · subst hjeq; exact absurd hcur hne
        · rw [Function.update_of_ne hjeq]
      · intro p hp; exact List.mem_cons_of_mem _ hp
      · intro ℓ₁ r₁ hpair _
        have h1 : (extendRight k Ts ℓ r c).1 = ℓ₁ := congrArg Prod.fst hpair
        have h2 : (extendRight k Ts ℓ r c).2 = r₁ := congrArg Prod.snd hpair
        subst h1; subst h2
        exact ⟨hr', Function.update_self _ _ _, List.mem_cons_self⟩
    | some v =>
      dsimp only
      refine ⟨⟨hlcs_inv, hnext_inv, hback_inv⟩, fun _ _ ↦ rfl, fun _ h ↦ h, ?_⟩
      intro ℓ₁ r₁ hpair hL₁
      have h1 : (extendRight k Ts ℓ r c).1 = ℓ₁ := congrArg Prod.fst hpair
      have h2 : (extendRight k Ts ℓ r c).2 = r₁ := congrArg Prod.snd hpair
      subst h1; subst h2
      have hval_eq : lcsVal k Ts ⟨(extendRight k Ts ℓ r c).2 + 1, hr'⟩ = d := by
        cases hsp : s ++ [(c : WithBot α)] with
        | nil => exact absurd hsp (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
        | cons a tl =>
          rw [hsp] at hL₁
          obtain ⟨_, heq⟩ := lemma_L_interval_to_lcs_withBot hL₁
          have htl : tl.length = d := by
            have := congrArg List.length hsp
            simp only [List.length_append, List.length_cons, List.length_nil, hs] at this
            omega
          rw [htl] at heq
          exact heq
      have hj := hlcs_inv ⟨(extendRight k Ts ℓ r c).2 + 1, hr'⟩
      simp only [Nat.succ_ne_zero, ↓reduceIte, hval_eq, lt_self_iff_false, hcur,
        reduceCtorEq, false_or, Option.some.injEq] at hj
      subst hj
      obtain ⟨ℓ₂, s₂, hs₂, hL₂, hmem₂⟩ := hback_inv ⟨(extendRight k Ts ℓ r c).2 + 1, hr'⟩
        (Nat.succ_pos _) hval_eq hcur
      simp only [Nat.add_sub_cancel] at hL₂ hmem₂
      have hℓ_eq : ℓ₂ = (extendRight k Ts ℓ r c).1 := (isLInterval_unique hL₂ hL₁).1
      subst hℓ_eq
      exact ⟨hr', hcur, hmem₂⟩
  · refine ⟨⟨hlcs_inv, hnext_inv, hback_inv⟩, fun _ _ ↦ rfl, fun _ h ↦ h, ?_⟩
    intro ℓ₁ r₁ hpair hL₁
    have h2 : (extendRight k Ts ℓ r c).2 = r₁ := congrArg Prod.snd hpair
    subst h2
    have hlt := succ_lt_of_isLInterval_ne_nil hL₁
      (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
    exact absurd hlt hr'

private theorem linearStepInterval_roundPartialInv {k : ℕ} (hk : 0 < k) {Ts : Finset (List α)}
    {d ℓ r : ℕ} {s : List (WithBot α)} (hd : d < k) (hs : s.length = d)
    (hL : IsLInterval k Ts ℓ r s)
    {st : LinearLCSState (sbwtSize k Ts)} (hinv : RoundPartialInv k Ts d st) :
    let st' := linearStepInterval k Ts d st (ℓ, r)
    RoundPartialInv k Ts d st' ∧
    (∀ j, st.lcs j ≠ none → st'.lcs j = st.lcs j) ∧
    (∀ p, p ∈ st.nextI → p ∈ st'.nextI) ∧
    (∀ (c : α) (ℓ' r' : ℕ), c ∈ enumerateRight k Ts ℓ r →
      extendRight k Ts ℓ r c = (ℓ', r') →
      IsLInterval k Ts ℓ' r' (s ++ [(c : WithBot α)]) →
      ∃ hr' : r' + 1 < sbwtSize k Ts, st'.lcs ⟨r' + 1, hr'⟩ = some d ∧ (ℓ', r') ∈ st'.nextI) := by
  unfold linearStepInterval
  dsimp only
  have hfold : ∀ (cs : List α), (∀ c ∈ cs, c ∈ enumerateRight k Ts ℓ r) →
      ∀ (s₀ : LinearLCSState (sbwtSize k Ts)), RoundPartialInv k Ts d s₀ →
        let sf := cs.foldl (linearStepChar k Ts d ℓ r) s₀
        RoundPartialInv k Ts d sf ∧
        (∀ j, s₀.lcs j ≠ none → sf.lcs j = s₀.lcs j) ∧
        (∀ p, p ∈ s₀.nextI → p ∈ sf.nextI) ∧
        (∀ (c : α) (ℓ' r' : ℕ), c ∈ cs →
          extendRight k Ts ℓ r c = (ℓ', r') →
          IsLInterval k Ts ℓ' r' (s ++ [(c : WithBot α)]) →
          ∃ hr' : r' + 1 < sbwtSize k Ts, sf.lcs ⟨r' + 1, hr'⟩ = some d ∧ (ℓ', r') ∈ sf.nextI) := by
    intro cs hcs
    induction cs with
    | nil =>
      intro s₀ h0
      exact ⟨h0, fun _ _ ↦ rfl, fun _ h ↦ h, fun _ _ _ hm ↦ absurd hm List.not_mem_nil⟩
    | cons c cs ih =>
      intro s₀ h0
      simp only [List.foldl_cons]
      have hc := hcs c List.mem_cons_self
      obtain ⟨hinv1, hpres1, hmem1, hhit1⟩ :=
        linearStepChar_roundPartialInv hk hd hs hL hc h0
      obtain ⟨hinv2, hpres2, hmem2, hhit2⟩ :=
        ih (fun x hx ↦ hcs x (List.mem_cons_of_mem c hx)) _ hinv1
      refine ⟨hinv2, fun j hj ↦ ?_, fun p hp ↦ hmem2 p (hmem1 p hp), fun x ℓ' r' hx hext hLx ↦ ?_⟩
      · have h1 := hpres1 j hj
        have hj1 : (linearStepChar k Ts d ℓ r s₀ c).lcs j ≠ none := by rw [h1]; exact hj
        rw [hpres2 j hj1, h1]
      · rcases List.mem_cons.mp hx with rfl | hx'
        · obtain ⟨hr', hl', hm'⟩ := hhit1 ℓ' r' hext hLx
          refine ⟨hr', ?_, hmem2 _ hm'⟩
          rw [hpres2 ⟨r' + 1, hr'⟩ (by rw [hl']; exact Option.some_ne_none _), hl']
        · exact hhit2 x ℓ' r' hx' hext hLx
  obtain ⟨hinv', hpres', hmem', hhit'⟩ :=
    hfold ((enumerateRight k Ts ℓ r).sort (· ≤ ·))
      (fun c hc ↦ (Finset.mem_sort (· ≤ ·)).mp hc) st hinv
  exact ⟨hinv', hpres', hmem', fun c ℓ' r' hc hext hLx ↦
    hhit' c ℓ' r' ((Finset.mem_sort (· ≤ ·)).mpr hc) hext hLx⟩

private theorem foldl_linearStepInterval_roundPartialInv {k : ℕ} (hk : 0 < k)
    {Ts : Finset (List α)} {d : ℕ} (hd : d < k)
    (ivs : List (ℕ × ℕ))
    (hivs : ∀ p ∈ ivs, ∃ s : List (WithBot α), s.length = d ∧ IsLInterval k Ts p.1 p.2 s)
    (s₀ : LinearLCSState (sbwtSize k Ts)) (h0 : RoundPartialInv k Ts d s₀) :
    let sf := ivs.foldl (linearStepInterval k Ts d) s₀
    RoundPartialInv k Ts d sf ∧
    (∀ j, s₀.lcs j ≠ none → sf.lcs j = s₀.lcs j) ∧
    (∀ p, p ∈ s₀.nextI → p ∈ sf.nextI) ∧
    (∀ (ℓ r ℓ' r' : ℕ) (s : List (WithBot α)) (c : α),
      (ℓ, r) ∈ ivs → s.length = d → IsLInterval k Ts ℓ r s →
      c ∈ enumerateRight k Ts ℓ r → extendRight k Ts ℓ r c = (ℓ', r') →
      IsLInterval k Ts ℓ' r' (s ++ [(c : WithBot α)]) →
      ∃ hr' : r' + 1 < sbwtSize k Ts, sf.lcs ⟨r' + 1, hr'⟩ = some d ∧ (ℓ', r') ∈ sf.nextI) := by
  induction ivs generalizing s₀ with
  | nil =>
    exact ⟨h0, fun _ _ ↦ rfl, fun _ h ↦ h, fun _ _ _ _ _ _ hm ↦ absurd hm List.not_mem_nil⟩
  | cons iv ivs ih =>
    simp only [List.foldl_cons]
    obtain ⟨s₁, hs₁, hL₁⟩ := hivs iv List.mem_cons_self
    obtain ⟨hinv1, hpres1, hmem1, hhit1⟩ :=
      linearStepInterval_roundPartialInv hk hd hs₁ hL₁ h0
    obtain ⟨hinv2, hpres2, hmem2, hhit2⟩ :=
      ih (fun p hp ↦ hivs p (List.mem_cons_of_mem iv hp)) _ hinv1
    refine ⟨hinv2, fun j hj ↦ ?_, fun p hp ↦ hmem2 p (hmem1 p hp), ?_⟩
    · have h1 := hpres1 j hj
      have hj1 : (linearStepInterval k Ts d s₀ iv).lcs j ≠ none := by rw [h1]; exact hj
      rw [hpres2 j hj1, h1]
    · intro ℓ r ℓ' r' s c hmem hs hL hc hext hLx
      rcases List.mem_cons.mp hmem with hpair | hmem'
      · cases iv with
        | mk a b =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
          have heq_s : s = s₁ := (isLInterval_unique hL hL₁).2
          subst heq_s
          obtain ⟨hr', hl', hm'⟩ := hhit1 c ℓ' r' hc hext hLx
          refine ⟨hr', ?_, hmem2 _ hm'⟩
          rw [hpres2 ⟨r' + 1, hr'⟩ (by rw [hl']; exact Option.some_ne_none _), hl']
      · exact hhit2 ℓ r ℓ' r' s c hmem' hs hL hc hext hLx

private theorem linearLCSRound_zero_inv {k : ℕ} (hk : 0 < k) (Ts : Finset (List α)) :
    LinearLoopInv k Ts 1 (linearLCSRound k Ts 0 (linearLCSInit k Ts)) := by
  have hinit_part : RoundPartialInv k Ts 0 (linearLCSInit k Ts) := by
    refine ⟨?_, ?_, ?_⟩
    · intro j
      simp only [linearLCSInit, Nat.not_lt_zero, ↓reduceIte]
      by_cases hj0 : j.val = 0
      · simp only [hj0, true_or, ↓reduceIte]
      · simp only [hj0, false_or, ↓reduceIte]
        by_cases hj1 : j.val = 1
        · have hn1 : 1 < sbwtSize k Ts := by omega
          have hfin : j = ⟨1, hn1⟩ := Fin.ext hj1
          have h0 : lcsVal k Ts j = 0 := by rw [hfin]; exact lcsVal_one_eq_zero hk hn1
          simp only [hj1, ↓reduceIte, h0, or_true]
        · simp only [hj1, ↓reduceIte]
          split_ifs
          exact Or.inl trivial
    · intro ℓ' r' hmem
      simp only [linearLCSInit] at hmem
      split_ifs at hmem with hn1
      · simp only [List.mem_singleton] at hmem
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmem
        refine ⟨⟨[(⊥ : WithBot α)], rfl, isLInterval_singleton_bot hk hn1⟩, hn1, ?_⟩
        simp only [linearLCSInit, or_true, ↓reduceIte]
      · exact absurd hmem List.not_mem_nil
    · intro j hjpos _ hsome
      simp only [linearLCSInit] at hsome
      split_ifs at hsome with h01
      have hj1 : j.val = 1 := by omega
      have hn1 : 1 < sbwtSize k Ts := by omega
      refine ⟨0, [(⊥ : WithBot α)], rfl, ?_, ?_⟩
      · simpa only [hj1] using isLInterval_singleton_bot hk hn1
      · simp only [linearLCSInit, hn1, ↓reduceIte, hj1, List.mem_singleton]
  have hivs : ∀ p ∈ (linearLCSInit k Ts).curI,
      ∃ s : List (WithBot α), s.length = 0 ∧ IsLInterval k Ts p.1 p.2 s := by
    intro p hp
    simp only [linearLCSInit, List.mem_singleton] at hp
    subst hp
    exact ⟨[], rfl, isLInterval_nil k Ts⟩
  obtain ⟨⟨hlcs', hnext', _⟩, hpres', hmem', hhit'⟩ :=
    foldl_linearStepInterval_roundPartialInv hk hk (linearLCSInit k Ts).curI hivs
      (linearLCSInit k Ts) hinit_part
  have hcomplete : ∀ ℓ' r' s, s.length = 1 → IsLInterval k Ts ℓ' r' s →
      ∃ hr' : r' + 1 < sbwtSize k Ts,
        (linearLCSRound k Ts 0 (linearLCSInit k Ts)).lcs ⟨r' + 1, hr'⟩ = some 0 ∧
        (ℓ', r') ∈ (linearLCSRound k Ts 0 (linearLCSInit k Ts)).curI := by
    intro ℓ' r' s hs hL
    cases s with
    | nil => simp only [List.length_nil] at hs; omega
    | cons a tl =>
      have htl : tl = [] :=
        List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hs; omega)
      subst htl
      cases a with
      | bot =>
        have hr' := succ_lt_of_isLInterval_ne_nil hL (List.cons_ne_nil _ _)
        have hn1 : 1 < sbwtSize k Ts := by omega
        obtain ⟨rfl, rfl⟩ := isColexInterval_unique hL.colex (isColexInterval_singleton_bot hk Ts)
        refine ⟨hn1, ?_, ?_⟩
        · unfold linearLCSRound
          dsimp only
          have hinit1 : (linearLCSInit k Ts).lcs ⟨1, hn1⟩ = some 0 := by
            simp only [linearLCSInit, or_true, ↓reduceIte]
          rw [hpres' ⟨1, hn1⟩ (by rw [hinit1]; exact Option.some_ne_none _), hinit1]
        · unfold linearLCSRound
          dsimp only
          exact hmem' (0, 0) (by simp only [linearLCSInit, hn1, ↓reduceIte, List.mem_singleton])
      | coe c =>
        have hL_app : IsLInterval k Ts ℓ' r' ([] ++ [(c : WithBot α)]) := hL
        obtain ⟨ℓ₀, r₀, hL₀, hc₀, hext₀⟩ := lemma_L_interval_tree_withBot hk hL_app
        obtain ⟨rfl, rfl⟩ := isColexInterval_unique hL₀.colex (isColexInterval_nil k Ts)
        have hin : (0, sbwtSize k Ts - 1) ∈ (linearLCSInit k Ts).curI := by
          simp only [linearLCSInit, List.mem_singleton]
        exact hhit' 0 (sbwtSize k Ts - 1) ℓ' r' [] c hin rfl hL₀ hc₀ hext₀ hL_app
  refine ⟨?_, rfl, fun ℓ' r' ↦ ⟨fun hm ↦ (hnext' ℓ' r' hm).1, ?_⟩⟩
  · rw [lcsInv_iff]
    intro j
    have hj := hlcs' j
    by_cases hj0 : j.val = 0
    · simp only [hj0, ↓reduceIte] at hj ⊢; exact hj
    · simp only [hj0, ↓reduceIte] at hj ⊢
      by_cases hlt1 : lcsVal k Ts j < 1
      · have h0 : lcsVal k Ts j = 0 := by omega
        simp only [hlt1, ↓reduceIte]
        rw [h0]
        obtain ⟨ℓ', s, hL⟩ := exists_isLInterval_of_lt (show j.val - 1 < sbwtSize k Ts by omega)
        cases s with
        | nil =>
          have huniq := isColexInterval_unique hL.colex (isColexInterval_nil k Ts)
          omega
        | cons a tl =>
          obtain ⟨hr', heq⟩ := lemma_L_interval_to_lcs_withBot hL
          have hfin : (⟨j.val - 1 + 1, hr'⟩ : Fin (sbwtSize k Ts)) = j :=
            Fin.ext (show j.val - 1 + 1 = j.val by omega)
          rw [hfin, h0] at heq
          have hslen : (a :: tl).length = 1 := by simp only [List.length_cons]; omega
          obtain ⟨hr'', hlcs'', _⟩ := hcomplete ℓ' (j.val - 1) (a :: tl) hslen hL
          have hfin2 : (⟨j.val - 1 + 1, hr''⟩ : Fin (sbwtSize k Ts)) = j :=
            Fin.ext (show j.val - 1 + 1 = j.val by omega)
          rwa [hfin2] at hlcs''
      · have hne0 : lcsVal k Ts j ≠ 0 := by omega
        simp only [hlt1, ↓reduceIte, Nat.not_lt_zero, hne0] at hj ⊢
        exact hj
  · rintro ⟨s, hs, hL⟩
    exact (hcomplete ℓ' r' s hs hL).2.2

private theorem linearLCSRound_pos_inv {k : ℕ} (hk : 0 < k) {Ts : Finset (List α)}
    {d : ℕ} (hd1 : 1 ≤ d) (hdk : d < k) {st : LinearLCSState (sbwtSize k Ts)}
    (hinv : LinearLoopInv k Ts d st) :
    LinearLoopInv k Ts (d + 1) (linearLCSRound k Ts d st) := by
  obtain ⟨hlcs_d, hnext_nil, hcur_d⟩ := hinv
  rw [lcsInv_iff] at hlcs_d
  have hpart : RoundPartialInv k Ts d st := by
    refine ⟨?_, ?_, ?_⟩
    · intro j
      have hj := hlcs_d j
      by_cases hj0 : j.val = 0
      · simp only [hj0, ↓reduceIte] at hj ⊢; exact hj
      · simp only [hj0, ↓reduceIte] at hj ⊢
        by_cases hlt : lcsVal k Ts j < d
        · simp only [hlt, ↓reduceIte] at hj ⊢; exact hj
        · simp only [hlt, ↓reduceIte] at hj ⊢
          split_ifs
          · exact Or.inl hj
          · exact hj
    · intro _ _ hm; rw [hnext_nil] at hm; exact absurd hm List.not_mem_nil
    · intro j hj0 hjd hsome
      have hj := hlcs_d j
      simp only [Nat.ne_of_gt hj0, ↓reduceIte, hjd, lt_self_iff_false] at hj
      rw [hj] at hsome
      exact False.elim (Option.some_ne_none _ hsome.symm)
  have hivs : ∀ p ∈ st.curI,
      ∃ s : List (WithBot α), s.length = d ∧ IsLInterval k Ts p.1 p.2 s :=
    fun p hp ↦ (hcur_d p.1 p.2).mp hp
  obtain ⟨⟨hlcs', hnext', _⟩, _, _, hhit'⟩ :=
    foldl_linearStepInterval_roundPartialInv hk hdk st.curI hivs st hpart
  have hcomplete : ∀ ℓ' r' s, s.length = d + 1 → IsLInterval k Ts ℓ' r' s →
      ∃ hr' : r' + 1 < sbwtSize k Ts,
        (linearLCSRound k Ts d st).lcs ⟨r' + 1, hr'⟩ = some d ∧
        (ℓ', r') ∈ (linearLCSRound k Ts d st).curI := by
    intro ℓ' r' s hs hL
    obtain ⟨t, c, ht_len, rfl⟩ := isLInterval_exists_append_coe hL (by omega)
    obtain ⟨ℓ, r, hLt, hc, hext⟩ := lemma_L_interval_tree_withBot hk hL
    have hin : (ℓ, r) ∈ st.curI := (hcur_d ℓ r).mpr ⟨t, by omega, hLt⟩
    exact hhit' ℓ r ℓ' r' t c hin (by omega) hLt hc hext hL
  refine ⟨?_, rfl, fun ℓ' r' ↦ ⟨fun hm ↦ (hnext' ℓ' r' hm).1, ?_⟩⟩
  · rw [lcsInv_iff]
    intro j
    have hj := hlcs' j
    by_cases hj0 : j.val = 0
    · simp only [hj0, ↓reduceIte] at hj ⊢; exact hj
    · simp only [hj0, ↓reduceIte] at hj ⊢
      by_cases hlt : lcsVal k Ts j < d
      · have hlt' : lcsVal k Ts j < d + 1 := by omega
        simp only [hlt, hlt', ↓reduceIte] at hj ⊢; exact hj
      · by_cases heq : lcsVal k Ts j = d
        · have hlt' : lcsVal k Ts j < d + 1 := by omega
          simp only [hlt', ↓reduceIte]
          rw [heq]
          obtain ⟨ℓ', s, hL⟩ := exists_isLInterval_of_lt (show j.val - 1 < sbwtSize k Ts by omega)
          cases s with
          | nil =>
            have huniq := isColexInterval_unique hL.colex (isColexInterval_nil k Ts)
            omega
          | cons a tl =>
            obtain ⟨hr', htl⟩ := lemma_L_interval_to_lcs_withBot hL
            have hfin : (⟨j.val - 1 + 1, hr'⟩ : Fin (sbwtSize k Ts)) = j :=
              Fin.ext (show j.val - 1 + 1 = j.val by omega)
            rw [hfin, heq] at htl
            have hslen : (a :: tl).length = d + 1 := by simp only [List.length_cons]; omega
            obtain ⟨hr'', hlcs'', _⟩ := hcomplete ℓ' (j.val - 1) (a :: tl) hslen hL
            have hfin2 : (⟨j.val - 1 + 1, hr''⟩ : Fin (sbwtSize k Ts)) = j :=
              Fin.ext (show j.val - 1 + 1 = j.val by omega)
            rwa [hfin2] at hlcs''
        · have hnot : ¬ lcsVal k Ts j < d + 1 := by omega
          simp only [hlt, heq, hnot, ↓reduceIte] at hj ⊢; exact hj
  · rintro ⟨s, hs, hL⟩
    exact (hcomplete ℓ' r' s hs hL).2.2

/-- Correctness of repaired Algorithm 2 (`main.tex:436-442`, Theorem 1): for every `k > 0` and
every `Ts : Finset (List α)`, `linearLCSAlgo k Ts = (lcsArray k Ts).map some`. -/
theorem linearLCSAlgo_correct {k : ℕ} (hk : 0 < k) (Ts : Finset (List α)) :
    linearLCSAlgo k Ts = (lcsArray k Ts).map some := by
  have hloop : ∀ (rem d : ℕ) (st : LinearLCSState (sbwtSize k Ts)),
      1 ≤ d → d + rem ≤ k → LinearLoopInv k Ts d st →
      LCSInv k Ts (d + rem) (linearLCSLoop k Ts rem d st).lcs := by
    intro rem
    induction rem with
    | zero =>
      intro d st _ _ hinv
      simpa only [linearLCSLoop, Nat.add_zero] using hinv.1
    | succ rem ih =>
      intro d st hd1 hle hinv
      unfold linearLCSLoop
      cases hcur : st.curI with
      | nil =>
        dsimp only
        have hno_d : ∀ ℓ r s, s.length = d → ¬ IsLInterval k Ts ℓ r s := by
          intro ℓ r s hs hL
          have hmem := (hinv.2.2 ℓ r).mpr ⟨s, hs, hL⟩
          rw [hcur] at hmem
          exact List.not_mem_nil hmem
        have hno_ge := no_isLInterval_of_ge hk hd1 hno_d
        rw [lcsInv_iff]
        intro j
        have hj := lcsInv_iff.mp hinv.1 j
        by_cases hj0 : j.val = 0
        · simp only [hj0, ↓reduceIte] at hj ⊢; exact hj
        · simp only [hj0, ↓reduceIte] at hj ⊢
          have hlt_d : lcsVal k Ts j < d := by
            by_contra hge
            push Not at hge
            obtain ⟨ℓ', s, hL⟩ := exists_isLInterval_of_lt (show j.val - 1 < sbwtSize k Ts by omega)
            cases s with
            | nil =>
              have huniq := isColexInterval_unique hL.colex (isColexInterval_nil k Ts)
              omega
            | cons a tl =>
              obtain ⟨hr', htl⟩ := lemma_L_interval_to_lcs_withBot hL
              have hfin : (⟨j.val - 1 + 1, hr'⟩ : Fin (sbwtSize k Ts)) = j :=
                Fin.ext (show j.val - 1 + 1 = j.val by omega)
              rw [hfin] at htl
              exact hno_ge (a :: tl).length (by simp only [List.length_cons]; omega)
                ℓ' (j.val - 1) (a :: tl) rfl hL
          have hlt' : lcsVal k Ts j < d + (rem + 1) := by omega
          simp only [hlt_d, hlt', ↓reduceIte] at hj ⊢
          exact hj
      | cons _ _ =>
        have hnext := linearLCSRound_pos_inv hk hd1 (by omega) hinv
        have hres := ih (d + 1) _ (by omega) (by omega) hnext
        have heq : d + 1 + rem = d + (rem + 1) := by omega
        rwa [heq] at hres
  have hfinal : LCSInv k Ts k (linearLCSLoop k Ts k 0 (linearLCSInit k Ts)).lcs := by
    have hstep : ∀ m, m = k →
        linearLCSLoop k Ts m 0 (linearLCSInit k Ts) =
          linearLCSLoop k Ts (k - 1) 1 (linearLCSRound k Ts 0 (linearLCSInit k Ts)) := by
      rintro (_ | m) hm
      · omega
      · have hm' : m = k - 1 := by omega
        subst hm'
        rfl
    rw [hstep k rfl]
    have h1 := linearLCSRound_zero_inv hk Ts
    have hres := hloop (k - 1) 1 _ le_rfl (by omega) h1
    have heq : 1 + (k - 1) = k := by omega
    rwa [heq] at hres
  apply List.ext_getElem
  · simp only [linearLCSAlgo, List.length_ofFn, List.length_map, length_lcsArray]
  · intro i hi1 _
    simp only [linearLCSAlgo, List.length_ofFn] at hi1
    simp only [linearLCSAlgo, List.getElem_ofFn, List.getElem_map, getElem_lcsArray k Ts hi1]
    have hj := lcsInv_iff.mp hfinal ⟨i, hi1⟩
    by_cases hi0 : i = 0
    · subst hi0
      simp only [↓reduceIte] at hj
      rw [hj, lcsVal_zero]
    · simp only [hi0, ↓reduceIte, lcsVal_lt_k hk ⟨i, hi1⟩] at hj
      exact hj

/-- Linear operation bound for repaired Algorithm 2 (`main.tex:436-442`, Theorem 1):
`linearLCSSteps k Ts ≤ (Fintype.card α + 2) * sbwtSize k Ts + 3`, independent of `k`. -/
theorem linearLCSSteps_le (k : ℕ) (Ts : Finset (List α)) :
    linearLCSSteps k Ts ≤ (Fintype.card α + 2) * sbwtSize k Ts + 3 := by
  let Φ (st : LinearLCSState (sbwtSize k Ts)) : ℕ :=
    st.curI.length + st.nextI.length + unsetCount st.lcs
  have hloop : ∀ (rem val : ℕ) (st : LinearLCSState (sbwtSize k Ts)),
      (linearLCSLoop k Ts rem val st).steps +
          (Fintype.card α + 2) * Φ (linearLCSLoop k Ts rem val st) ≤
        st.steps + (Fintype.card α + 2) * Φ st + 1 := by
    intro rem
    induction rem with
    | zero => intro _ _; simp only [linearLCSLoop]; omega
    | succ rem ih =>
      intro val st
      unfold linearLCSLoop
      cases hcur : st.curI with
      | nil =>
        dsimp only [Φ]
        rw [hcur]
        omega
      | cons a tl =>
        dsimp only
        have hne : st.curI ≠ [] := by rw [hcur]; exact List.cons_ne_nil a tl
        obtain ⟨hΦ, hst⟩ := linearLCSRound_potential k Ts val st hne
        have hstep : (linearLCSRound k Ts val st).steps +
            (Fintype.card α + 2) * Φ (linearLCSRound k Ts val st) ≤
            st.steps + (Fintype.card α + 2) * Φ st := by
          have hΦ' : Φ (linearLCSRound k Ts val st) + st.curI.length = Φ st := hΦ
          have hmul : (Fintype.card α + 2) * Φ st =
              (Fintype.card α + 2) * Φ (linearLCSRound k Ts val st) +
                st.curI.length * (Fintype.card α + 2) := by
            rw [← hΦ']; ring
          omega
        have hih := ih (val + 1) (linearLCSRound k Ts val st)
        omega
  have hinit_Φ : Φ (linearLCSInit k Ts) = sbwtSize k Ts := by
    have h01 := unsetCount_init_01 (sbwtSize_pos k Ts)
    dsimp only [Φ, linearLCSInit]
    split_ifs at h01 ⊢ <;> simp only [List.length_singleton, List.length_nil] <;> omega
  have hbound := hloop k 0 (linearLCSInit k Ts)
  unfold linearLCSSteps
  have hinit_steps : (linearLCSInit k Ts).steps = 2 := rfl
  rw [hinit_Φ, hinit_steps] at hbound
  omega

/-- Asymptotic $O(n)$ time complexity of repaired Algorithm 2 for a fixed finite alphabet `α`
(`main.tex:436-442`, Theorem 1, using `Cslib.CostIsBigO`), independent of `k`. -/
theorem linearLCSAlgo_costIsBigO :
    Cslib.CostIsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ))
      (fun p : ℕ × Finset (List α) ↦ sbwtSize p.1 p.2)
      (fun p ↦ linearLCSSteps p.1 p.2) :=
  Cslib.CostIsBigO.of_le_add_mul 3 (Fintype.card α + 2) fun p ↦ by
    have h := linearLCSSteps_le p.1 p.2
    omega

end RepairedAlgo2

end Papers.arxiv_2306_04850
