module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Kiefer, Lê Thành Dũng Nguyên,
   Cécilia Pradic, "Refutations of pebble minimization via output languages", arXiv:2301.09234,
   https://arxiv.org/abs/2301.09234. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09234.FOIndiscern
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
# Active Pair Types, EF Constancy, and Separated 4-Pebble Glueing

This module defines the uniform `ActiveSpec` classification of pair types over a `MultiChainCtx`
(together with fixed external positions), proves Ehrenfeucht–Fraïssé constancy of `I.dom` and
`I.inInterval`, and proves the unified separated 4-pebble EF transfer lemma `ef_equiv_pair_sep`.

## Main definitions

* `Papers.arxiv_2301_09234.bandBuf`, `bandGap`, `chainMinLen`: geometric margin constants
  (`52`, `48`, `256`).
* `Papers.arxiv_2301_09234.MultiChainCtx.IsExtPos`: position strictly outside all chains.
* `Papers.arxiv_2301_09234.ChainIntervals`: packaged 2-spaced interval decomposition on a
  single homogeneous chain.
* `Papers.arxiv_2301_09234.ActiveSpec`: the 8 active pair types (`rect`, `upperTri`, `lowerTri`,
  `diag`, `adjUp`, `adjDown`, `extRight`, `extLeft`).
* `Papers.arxiv_2301_09234.ActiveSpec.RealizesMargin`, `ActiveSpec.InChainBox`: realization of
  an `ActiveSpec` with block coordinates inside `[loB, len - loB)` and chain box bounds.

## Main results

* `Papers.arxiv_2301_09234.ActiveSpec.mem_dom_iff`, `ActiveSpec.inInterval_iff`: `I.dom` and
  `I.inInterval` are constant across all realizations of an `ActiveSpec`.
* `Papers.arxiv_2301_09234.ActiveSpec.ef_equiv_pair_sep`: unified 4-pebble EF glueing for
  any two separated realizations of two `ActiveSpec`s.
-/

public section

namespace Papers.arxiv_2301_09234

open FirstOrder FirstOrder.Language Cslib.Logic.WordMSO Cslib.Logic.FO

/-! ## Geometric margin constants and basic chain position lemmas -/

/-- Interior buffer margin on each end of an active chain (`52` blocks). -/
@[expose] def bandBuf : ℕ := 52
theorem bandBuf_eq : bandBuf = 52 := rfl

/-- Synchronization gap between active types in the same band (`48` blocks). -/
@[expose] def bandGap : ℕ := 48
theorem bandGap_eq : bandGap = 48 := rfl

/-- Minimum length of an active homogeneous chain (`256` blocks). -/
@[expose] def chainMinLen : ℕ := 256
theorem chainMinLen_eq : chainMinLen = 256 := rfl

/-- A position `x : Fin u.length` lies strictly outside every chain in `ctx`. -/
@[expose] def MultiChainCtx.IsExtPos {Γ : Type*} {u : List Γ} {n : ℕ} (ctx : MultiChainCtx u n)
    (x : Fin u.length) : Prop :=
  ∀ c : Fin ctx.numChains,
    x.1 < (ctx.chain c).bdry 0 ∨ (ctx.chain c).bdry (Fin.last (ctx.chain c).len) ≤ x.1

theorem MultiChainCtx.posOf_in_chain {Γ : Type*} {u : List Γ} {n : ℕ}
    (ctx : MultiChainCtx u n) (c : Fin ctx.numChains) (i : Fin (ctx.chain c).len)
    (off : Fin ((ctx.chain c).block i).length) :
    (ctx.chain c).bdry 0 ≤ (ctx.posOf c i off).1 ∧
    (ctx.posOf c i off).1 < (ctx.chain c).bdry (Fin.last (ctx.chain c).len) := by
  have hlen : ((ctx.chain c).block i).length =
      (ctx.chain c).bdry i.succ - (ctx.chain c).bdry i.castSucc :=
    (ctx.chain c).slice_length (a := i.1) (b := i.1 + 1) (by omega) (by omega)
  have hoff : off.1 < (ctx.chain c).bdry i.succ - (ctx.chain c).bdry i.castSucc := hlen ▸ off.2
  have h0 := (ctx.chain c).bdry_le (Fin.zero_le i.castSucc)
  have hle := (ctx.chain c).bdry_le (Fin.le_iff_val_le_val.2 (by simp : i.castSucc.1 ≤ i.succ.1))
  have hlast := (ctx.chain c).bdry_le (Fin.le_last i.succ)
  simp only [MultiChainCtx.posOf_val]; omega

theorem MultiChainCtx.posOf_bounds {Γ : Type*} {u : List Γ} {n : ℕ}
    (ctx : MultiChainCtx u n) (c : Fin ctx.numChains) (i : Fin (ctx.chain c).len)
    (off : Fin ((ctx.chain c).block i).length) :
    (ctx.chain c).bdry i.castSucc ≤ (ctx.posOf c i off).1 ∧
    (ctx.posOf c i off).1 < (ctx.chain c).bdry i.succ := by
  have hlen : ((ctx.chain c).block i).length =
      (ctx.chain c).bdry i.succ - (ctx.chain c).bdry i.castSucc :=
    (ctx.chain c).slice_length (a := i.1) (b := i.1 + 1) (by omega) (by omega)
  have hoff : off.1 < (ctx.chain c).bdry i.succ - (ctx.chain c).bdry i.castSucc := hlen ▸ off.2
  have hle := (ctx.chain c).bdry_le (Fin.le_iff_val_le_val.2 (by simp : i.castSucc.1 ≤ i.succ.1))
  simp only [MultiChainCtx.posOf_val]; omega

theorem MultiChainCtx.posOf_ne_of_ne_chain {Γ : Type*} {u : List Γ} {n : ℕ}
    (ctx : MultiChainCtx u n) {c₁ c₂ : Fin ctx.numChains} (hne : c₁ ≠ c₂)
    (i₁ : Fin (ctx.chain c₁).len) (o₁ : Fin ((ctx.chain c₁).block i₁).length)
    (i₂ : Fin (ctx.chain c₂).len) (o₂ : Fin ((ctx.chain c₂).block i₂).length) :
    ctx.posOf c₁ i₁ o₁ ≠ ctx.posOf c₂ i₂ o₂ := by
  intro heq
  have h1 := ctx.posOf_in_chain c₁ i₁ o₁; have h2 := ctx.posOf_in_chain c₂ i₂ o₂; rw [heq] at h1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := ctx.disjoint_lt c₁ c₂ hlt; omega
  · have := ctx.disjoint_lt c₂ c₁ hgt; omega

theorem MultiChainCtx.posOf_ne_of_ne_block {Γ : Type*} {u : List Γ} {n : ℕ}
    (ctx : MultiChainCtx u n) (c : Fin ctx.numChains)
    {i₁ i₂ : Fin (ctx.chain c).len} (hne : i₁ ≠ i₂)
    (o₁ : Fin ((ctx.chain c).block i₁).length) (o₂ : Fin ((ctx.chain c).block i₂).length) :
    ctx.posOf c i₁ o₁ ≠ ctx.posOf c i₂ o₂ := by
  intro heq
  have h1 := ctx.posOf_bounds c i₁ o₁
  have h2 := ctx.posOf_bounds c i₂ o₂
  rw [heq] at h1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (ctx.chain c).bdry i₁.succ ≤ (ctx.chain c).bdry i₂.castSucc :=
      (ctx.chain c).bdry_le (Fin.mk_le_mk.2 (by have : i₁.1 < i₂.1 := hlt; simp; omega))
    omega
  · have : (ctx.chain c).bdry i₂.succ ≤ (ctx.chain c).bdry i₁.castSucc :=
      (ctx.chain c).bdry_le (Fin.mk_le_mk.2 (by have : i₂.1 < i₁.1 := hgt; simp; omega))
    omega

theorem MultiChainCtx.posOf_block_eq {Γ : Type*} {u : List Γ} {n : ℕ}
    (ctx : MultiChainCtx u n) (c : Fin ctx.numChains)
    {i₁ i₂ : Fin (ctx.chain c).len}
    {o₁ : Fin ((ctx.chain c).block i₁).length} {o₂ : Fin ((ctx.chain c).block i₂).length}
    (heq : ctx.posOf c i₁ o₁ = ctx.posOf c i₂ o₂) : i₁ = i₂ := by
  by_contra hne
  exact ctx.posOf_ne_of_ne_block c hne o₁ o₂ heq

theorem MultiChainCtx.posOf_ne_ext {Γ : Type*} {u : List Γ} {n : ℕ}
    (ctx : MultiChainCtx u n) {x : Fin u.length} (hx : ctx.IsExtPos x)
    (c : Fin ctx.numChains) (i : Fin (ctx.chain c).len)
    (o : Fin ((ctx.chain c).block i).length) :
    ctx.posOf c i o ≠ x := by
  intro heq
  have h1 := ctx.posOf_in_chain c i o
  rw [heq] at h1
  rcases hx c with hlt | hge <;> omega

/-! ## Adjacent 2-block EF glueing and `ChainIntervals` helper -/

/-- Left-block offset embedded into the 2-block slice `ch.slice i (i + 2)`. -/
@[expose] def HomogChain.adjOffL {Γ : Type*} {u : List Γ} {n : ℕ} (ch : HomogChain u n)
    {i : ℕ} (hi : i + 1 < ch.len) (x : Fin (ch.block ⟨i, by omega⟩).length) :
    Fin (ch.slice i (i + 2) (by omega) (by omega)).length :=
  ⟨x.1, by
    have := ch.slice_length (a := i) (b := i + 2) (by omega) (by omega)
    have := ch.slice_length (a := i) (b := i + 1) (by omega) (by omega)
    have hle := ch.bdry_le (a := ⟨i + 1, by omega⟩) (b := ⟨i + 2, by omega⟩)
      (Fin.mk_le_mk.2 (by omega))
    have hx : x.1 < (ch.slice i (i + 1) (by omega) (by omega)).length := x.2
    omega⟩

/-- Right-block offset embedded into the 2-block slice `ch.slice i (i + 2)`. -/
@[expose] def HomogChain.adjOffR {Γ : Type*} {u : List Γ} {n : ℕ} (ch : HomogChain u n)
    {i : ℕ} (hi : i + 1 < ch.len) (y : Fin (ch.block ⟨i + 1, hi⟩).length) :
    Fin (ch.slice i (i + 2) (by omega) (by omega)).length :=
  ⟨(ch.block ⟨i, by omega⟩).length + y.1, by
    have := ch.slice_length (a := i) (b := i + 2) (by omega) (by omega)
    have := ch.slice_length (a := i) (b := i + 1) (by omega) (by omega)
    have := ch.slice_length (a := i + 1) (b := i + 2) (by omega) (by omega)
    have hle1 := ch.bdry_le (a := ⟨i, by omega⟩) (b := ⟨i + 1, by omega⟩)
      (Fin.mk_le_mk.2 (by omega))
    have hle2 := ch.bdry_le (a := ⟨i + 1, by omega⟩) (b := ⟨i + 2, by omega⟩)
      (Fin.mk_le_mk.2 (by omega))
    have hy : y.1 < (ch.slice (i + 1) (i + 2) (by omega) (by omega)).length := y.2
    change (ch.slice i (i + 1) (by omega) (by omega)).length + y.1 < _
    omega⟩

/-- Two-block adjacent slice `ch.slice i (i + 2)` equals `ch.block i ++ ch.block (i + 1)`, with
matched `q`-round EF strategy on `(x, y)` (and swapped `(y, x)`). -/
theorem HomogChain.ef_adj_slice {Γ : Type*} {u : List Γ} {q n : ℕ}
    (ch : HomogChain u n)
    {i₁ i₂ : ℕ} (h1 : i₁ + 1 < ch.len) (h2 : i₂ + 1 < ch.len)
    {x₁ : Fin (ch.block ⟨i₁, by omega⟩).length} {y₁ : Fin (ch.block ⟨i₁ + 1, h1⟩).length}
    {x₂ : Fin (ch.block ⟨i₂, by omega⟩).length} {y₂ : Fin (ch.block ⟨i₂ + 1, h2⟩).length}
    (hx : WordDuplicatorWins q (ch.block ⟨i₁, by omega⟩) (ch.block ⟨i₂, by omega⟩) ![x₁] ![x₂])
    (hy : WordDuplicatorWins q (ch.block ⟨i₁ + 1, h1⟩) (ch.block ⟨i₂ + 1, h2⟩) ![y₁] ![y₂]) :
    WordDuplicatorWins q
      (ch.slice i₁ (i₁ + 2) (by omega) (by omega))
      (ch.slice i₂ (i₂ + 2) (by omega) (by omega))
      ![ch.adjOffL h1 x₁, ch.adjOffR h1 y₁]
      ![ch.adjOffL h2 x₂, ch.adjOffR h2 y₂] := by
  have heq1 : ch.block ⟨i₁, by omega⟩ ++ ch.block ⟨i₁ + 1, h1⟩ =
      ch.slice i₁ (i₁ + 2) (by omega) (by omega) :=
    ch.slice_append (a := i₁) (b := i₁ + 1) (c := i₁ + 2) (by omega) (by omega) (by omega)
  have heq2 : ch.block ⟨i₂, by omega⟩ ++ ch.block ⟨i₂ + 1, h2⟩ =
      ch.slice i₂ (i₂ + 2) (by omega) (by omega) :=
    ch.slice_append (a := i₂) (b := i₂ + 1) (c := i₂ + 2) (by omega) (by omega) (by omega)
  let uF : Fin 2 → List Γ := ![ch.block ⟨i₁, by omega⟩, ch.block ⟨i₁ + 1, h1⟩]
  let vF : Fin 2 → List Γ := ![ch.block ⟨i₂, by omega⟩, ch.block ⟨i₂ + 1, h2⟩]
  let ks : Fin 2 → ℕ := fun _ => 1
  let as : ∀ t : Fin 2, Fin (ks t) → Fin (uF t).length
    | 0, _ => x₁
    | 1, _ => y₁
  let bs : ∀ t : Fin 2, Fin (ks t) → Fin (vF t).length
    | 0, _ => x₂
    | 1, _ => y₂
  let loc : Fin 2 → Σ t : Fin 2, Fin (ks t)
    | 0 => ⟨0, 0⟩
    | 1 => ⟨1, 0⟩
  have hflat1 : (List.ofFn uF).flatten = ch.slice i₁ (i₁ + 2) (by omega) (by omega) := by
    simp [uF, heq1]
  have hflat2 : (List.ofFn vF).flatten = ch.slice i₂ (i₂ + 2) (by omega) (by omega) := by
    simp [vF, heq2]
  have hwin : ∀ t : Fin 2, WordDuplicatorWins q (uF t) (vF t) (as t) (bs t) := by
    intro t; fin_cases t
    · have ha : as 0 = ![x₁] := by funext j; fin_cases j; rfl
      have hb : bs 0 = ![x₂] := by funext j; fin_cases j; rfl
      change WordDuplicatorWins q (ch.block ⟨i₁, by omega⟩) (ch.block ⟨i₂, by omega⟩) (as 0) (bs 0)
      rw [ha, hb]; exact hx
    · have ha : as 1 = ![y₁] := by funext j; fin_cases j; rfl
      have hb : bs 1 = ![y₂] := by funext j; fin_cases j; rfl
      change WordDuplicatorWins q (ch.block ⟨i₁ + 1, h1⟩) (ch.block ⟨i₂ + 1, h2⟩) (as 1) (bs 1)
      rw [ha, hb]; exact hy
  let A : Fin 2 → Fin (ch.slice i₁ (i₁ + 2) (by omega) (by omega)).length :=
    ![ch.adjOffL h1 x₁, ch.adjOffR h1 y₁]
  let B : Fin 2 → Fin (ch.slice i₂ (i₂ + 2) (by omega) (by omega)).length :=
    ![ch.adjOffL h2 x₂, ch.adjOffR h2 y₂]
  have hmain := wordDuplicatorWins_list_append q 2 uF vF ks as bs loc
    (fun p => (A p).cast (congrArg List.length hflat1.symm))
    (fun p => (B p).cast (congrArg List.length hflat2.symm))
    hwin
    (fun p => by fin_cases p <;> simp [A, HomogChain.adjOffL, HomogChain.adjOffR, loc, as, uF])
    (fun p => by fin_cases p <;> simp [B, HomogChain.adjOffL, HomogChain.adjOffR, loc, bs, vF])
  exact ((WordDuplicatorWins.of_eq hflat1.symm q A).trans hmain).trans
    (WordDuplicatorWins.of_eq hflat2.symm q B).symm

/-- Packaged 2-spaced interval decomposition of `K` pebbles inside a single `HomogChain`. -/
structure ChainIntervals {Γ : Type*} {u : List Γ} {n : ℕ} (ch : HomogChain u n)
    (K : ℕ) (A : Fin K → Fin ch.word.length) where
  /-- Number of occupied disjoint 2-spaced block intervals. -/
  d : ℕ
  /-- Left block endpoint of each interval. -/
  s : Fin d → ℕ
  /-- Right block endpoint of each interval. -/
  e : Fin d → ℕ
  /-- Every interval stays strictly right of block `0`. -/
  lo : ∀ t, 1 ≤ s t
  /-- Nonempty block intervals. -/
  le : ∀ t, s t ≤ e t
  /-- Every interval stays strictly left of block `ch.len - 1`. -/
  hi : ∀ t, e t + 1 < ch.len
  /-- Consecutive intervals are 2-spaced. -/
  gap : ∀ t (ht : t + 1 < d), e ⟨t, by omega⟩ + 2 ≤ s ⟨t + 1, ht⟩
  /-- Number of pebbles in each interval. -/
  ks : Fin d → ℕ
  /-- Local pebble offsets inside each interval slice. -/
  as : ∀ t, Fin (ks t) → Fin (ch.slice (s t) (e t + 1)
    (by have := le t; have := hi t; omega) (by have := hi t; omega)).length
  /-- Mapping from global pebble index to `(interval, local index)`. -/
  loc : Fin K → Σ t : Fin d, Fin (ks t)
  /-- Global coordinate formula in `ch.word`. -/
  hA : ∀ p, (A p).1 =
    (ch.bdry ⟨s (loc p).1, by have := le (loc p).1; have := hi (loc p).1; omega⟩ -
      ch.bdry ⟨0, by omega⟩) + (as (loc p).1 (loc p).2).1

/-- Two `ChainIntervals` decompositions with matching combinatorics and interval-wise EF
strategies yield a `q`-round EF strategy on `ch.word`. -/
theorem ChainIntervals.ef_equiv {Γ : Type*} {u : List Γ} {q n : ℕ} (hqn : q ≤ n)
    {ch : HomogChain u n} {K : ℕ} {A B : Fin K → Fin ch.word.length}
    (I₁ : ChainIntervals ch K A) (I₂ : ChainIntervals ch K B)
    (hd : I₁.d = I₂.d)
    (hks : ∀ t : Fin I₁.d, I₁.ks t = I₂.ks (t.cast hd))
    (hloc : ∀ p : Fin K,
      (I₁.loc p).1.1 = (I₂.loc p).1.1 ∧ (I₁.loc p).2.1 = (I₂.loc p).2.1)
    (hwin : ∀ t : Fin I₁.d,
      WordDuplicatorWins q
        (ch.slice (I₁.s t) (I₁.e t + 1) (by have := I₁.le t; have := I₁.hi t; omega)
          (by have := I₁.hi t; omega))
        (ch.slice (I₂.s (t.cast hd)) (I₂.e (t.cast hd) + 1)
          (by have := I₂.le (t.cast hd); have := I₂.hi (t.cast hd); omega)
          (by have := I₂.hi (t.cast hd); omega))
        (I₁.as t)
        (fun j => I₂.as (t.cast hd) (j.cast (hks t)))) :
    WordDuplicatorWins q ch.word ch.word A B := by
  refine ch.ef_equiv_intervals hqn I₁.d I₁.s I₁.e (fun t => I₂.s (t.cast hd))
    (fun t => I₂.e (t.cast hd)) I₁.lo I₁.le I₁.hi I₁.gap
    (fun t => I₂.lo (t.cast hd)) (fun t => I₂.le (t.cast hd)) (fun t => I₂.hi (t.cast hd))
    (fun t ht => I₂.gap t (by omega))
    I₁.ks I₁.as (fun t j => I₂.as (t.cast hd) (j.cast (hks t))) hwin I₁.loc A B I₁.hA ?_
  intro p
  rw [I₂.hA p]
  have ht : (I₁.loc p).1.cast hd = (I₂.loc p).1 := Fin.ext (hloc p).1
  have hbdry : I₂.s ((I₁.loc p).1.cast hd) = I₂.s (I₂.loc p).1 := congrArg I₂.s ht
  have has : (I₂.as ((I₁.loc p).1.cast hd) ((I₁.loc p).2.cast (hks (I₁.loc p).1))).1 =
      (I₂.as (I₂.loc p).1 (I₂.loc p).2).1 := by
    have hdep : ∀ (t₁ t₂ : Fin I₂.d) (h : t₁ = t₂) (j₁ : Fin (I₂.ks t₁)) (j₂ : Fin (I₂.ks t₂)),
        j₁.1 = j₂.1 → (I₂.as t₁ j₁).1 = (I₂.as t₂ j₂).1 := by
      rintro t₁ _ rfl j₁ j₂ hj; rw [Fin.ext hj]
    exact hdep _ _ ht _ _ (by simp [(hloc p).2])
  simp only [hbdry, has]

/-- Combined locator function for `ChainIntervals.append`. -/
private def appendLoc {d₁ d₂ K₁ K₂ : ℕ} {ks₁ : Fin d₁ → ℕ} {ks₂ : Fin d₂ → ℕ}
    (l₁ : Fin K₁ → Σ t : Fin d₁, Fin (ks₁ t)) (l₂ : Fin K₂ → Σ t : Fin d₂, Fin (ks₂ t)) :
    Fin (K₁ + K₂) → Σ t : Fin (d₁ + d₂), Fin (Fin.append ks₁ ks₂ t) :=
  Fin.addCases
    (fun p₁ => ⟨Fin.castAdd d₂ (l₁ p₁).1, (l₁ p₁).2.cast (by rw [Fin.append_left])⟩)
    (fun p₂ => ⟨Fin.natAdd d₁ (l₂ p₂).1, (l₂ p₂).2.cast (by rw [Fin.append_right])⟩)

/-- Cast the pebble count `K` of a `ChainIntervals` transparently (preserving `d, s, e, ks, as`
definitionally). -/
private def ChainIntervals.castK {Γ : Type*} {u : List Γ} {n k₁ k₂ : ℕ} {ch : HomogChain u n}
    (hk : k₁ = k₂) {A : Fin k₁ → Fin ch.word.length}
    (I : ChainIntervals ch k₂ (fun idx => A (idx.cast hk.symm))) :
    ChainIntervals ch k₁ A where
  d := I.d
  s := I.s
  e := I.e
  lo := I.lo
  le := I.le
  hi := I.hi
  gap := I.gap
  ks := I.ks
  as := I.as
  loc := fun p => I.loc (p.cast hk)
  hA := fun p => by simpa using I.hA (p.cast hk)

/-- Concatenation of two `ChainIntervals` decompositions when every interval of `I₁` lies
strictly below (by gap `≥ 2`) every interval of `I₂`. -/
def ChainIntervals.append {Γ : Type*} {u : List Γ} {n : ℕ} {ch : HomogChain u n}
    {K₁ K₂ : ℕ} {A₁ : Fin K₁ → Fin ch.word.length} {A₂ : Fin K₂ → Fin ch.word.length}
    (I₁ : ChainIntervals ch K₁ A₁) (I₂ : ChainIntervals ch K₂ A₂)
    (hsep : ∀ (t₁ : Fin I₁.d) (t₂ : Fin I₂.d), I₁.e t₁ + 2 ≤ I₂.s t₂) :
    ChainIntervals ch (K₁ + K₂) (Fin.append A₁ A₂) :=
  let sFn := Fin.append I₁.s I₂.s
  let eFn := Fin.append I₁.e I₂.e
  let leFn : ∀ t, sFn t ≤ eFn t := fun t =>
    Fin.addCases (fun i => by simp only [sFn, eFn, Fin.append_left]; exact I₁.le i)
      (fun j => by simp only [sFn, eFn, Fin.append_right]; exact I₂.le j) t
  let hiFn : ∀ t, eFn t + 1 < ch.len := fun t =>
    Fin.addCases (fun i => by simp only [eFn, Fin.append_left]; exact I₁.hi i)
      (fun j => by simp only [eFn, Fin.append_right]; exact I₂.hi j) t
  let ksFn := Fin.append I₁.ks I₂.ks
  let asFn : ∀ t : Fin (I₁.d + I₂.d), Fin (ksFn t) →
      Fin (ch.slice (sFn t) (eFn t + 1) (by have := leFn t; have := hiFn t; omega)
        (by have := hiFn t; omega)).length := fun t =>
    if hlt : t.1 < I₁.d then
      fun j =>
        let t₁ : Fin I₁.d := ⟨t.1, hlt⟩
        have ht : t = Fin.castAdd I₂.d t₁ := Fin.ext rfl
        (I₁.as t₁ (j.cast (by simp only [ksFn, ht, Fin.append_left]))).cast (by
          congr 1; simp [HomogChain.slice_eq, sFn, eFn, ht])
    else
      fun j =>
        let t₂ : Fin I₂.d := ⟨t.1 - I₁.d, by omega⟩
        have ht : t = Fin.natAdd I₁.d t₂ := Fin.ext (by simp [t₂]; omega)
        (I₂.as t₂ (j.cast (by simp only [ksFn, ht, Fin.append_right]))).cast (by
          congr 1; simp [HomogChain.slice_eq, sFn, eFn, ht])
  { d := I₁.d + I₂.d
    s := sFn
    e := eFn
    lo := fun t => Fin.addCases (fun i => by simp only [sFn, Fin.append_left]; exact I₁.lo i)
      (fun j => by simp only [sFn, Fin.append_right]; exact I₂.lo j) t
    le := leFn
    hi := hiFn
    gap := fun t ht => by
      by_cases h1 : t + 1 < I₁.d
      · have hL : (⟨t, by omega⟩ : Fin (I₁.d + I₂.d)) = Fin.castAdd I₂.d ⟨t, by omega⟩ := rfl
        have hR : (⟨t + 1, ht⟩ : Fin (I₁.d + I₂.d)) = Fin.castAdd I₂.d ⟨t + 1, h1⟩ := rfl
        simp only [sFn, eFn, hL, hR, Fin.append_left]; exact I₁.gap t h1
      · by_cases h2 : t < I₁.d
        · have hL : (⟨t, by omega⟩ : Fin (I₁.d + I₂.d)) = Fin.castAdd I₂.d ⟨t, h2⟩ := rfl
          have hR : (⟨t + 1, ht⟩ : Fin (I₁.d + I₂.d)) = Fin.natAdd I₁.d ⟨0, by omega⟩ :=
            Fin.ext (by simp; omega)
          simp only [sFn, eFn, hL, hR, Fin.append_left, Fin.append_right]
          exact hsep ⟨t, h2⟩ ⟨0, by omega⟩
        · have hL : (⟨t, by omega⟩ : Fin (I₁.d + I₂.d)) =
              Fin.natAdd I₁.d ⟨t - I₁.d, by omega⟩ := Fin.ext (by simp; omega)
          have hR : (⟨t + 1, ht⟩ : Fin (I₁.d + I₂.d)) =
              Fin.natAdd I₁.d ⟨t - I₁.d + 1, by omega⟩ := Fin.ext (by simp; omega)
          simp only [sFn, eFn, hL, hR, Fin.append_right]; exact I₂.gap (t - I₁.d) (by omega)
    ks := ksFn
    as := asFn
    loc := appendLoc I₁.loc I₂.loc
    hA := fun p => by
      let F : (Σ t : Fin (I₁.d + I₂.d), Fin (ksFn t)) → ℕ := fun q =>
        ch.bdry ⟨sFn q.1, by have := leFn q.1; have := hiFn q.1; omega⟩ -
          ch.bdry ⟨0, by omega⟩ + (asFn q.1 q.2).1
      change (Fin.append A₁ A₂ p).1 = F (appendLoc I₁.loc I₂.loc p)
      refine Fin.addCases (fun p₁ => ?_) (fun p₂ => ?_) p
      · rw [Fin.append_left]
        have hloc : appendLoc I₁.loc I₂.loc (Fin.castAdd K₂ p₁) =
            ⟨Fin.castAdd I₂.d (I₁.loc p₁).1,
              (I₁.loc p₁).2.cast (by rw [Fin.append_left])⟩ :=
          Fin.addCases_left (m := K₁) (n := K₂) p₁
        rw [hloc]
        simp only [F, sFn, asFn, Fin.append_left, Fin.val_castAdd, Fin.is_lt, ↓reduceDIte,
          Fin.val_cast]
        exact I₁.hA p₁
      · rw [Fin.append_right]
        have hloc : appendLoc I₁.loc I₂.loc (Fin.natAdd K₁ p₂) =
            ⟨Fin.natAdd I₁.d (I₂.loc p₂).1,
              (I₂.loc p₂).2.cast (by rw [Fin.append_right])⟩ :=
          Fin.addCases_right (m := K₁) (n := K₂) p₂
        rw [hloc]
        simp only [F, sFn, asFn, Fin.append_right, Fin.val_natAdd,
          show ¬ (I₁.d + (I₂.loc p₂).1.1 < I₁.d) by omega, ↓reduceDIte, Fin.val_cast]
        have hidx : (⟨I₁.d + (I₂.loc p₂).1.1 - I₁.d, by omega⟩ : Fin I₂.d) = (I₂.loc p₂).1 :=
          Fin.ext (by simp)
        have hdep : ∀ (t₁ t₂ : Fin I₂.d) (h : t₁ = t₂) (j₁ : Fin (I₂.ks t₁)) (j₂ : Fin (I₂.ks t₂)),
            j₁.1 = j₂.1 → (I₂.as t₁ j₁).1 = (I₂.as t₂ j₂).1 := by
          rintro t₁ _ rfl j₁ j₂ hj; rw [Fin.ext hj]
        rw [hdep _ _ hidx _ (I₂.loc p₂).2 (by simp)]
        exact I₂.hA p₂ }

/-- Empty `ChainIntervals` for any `K` with `K = 0`. -/
def ChainIntervals.of_zero {Γ : Type*} {u : List Γ} {n K : ℕ} (ch : HomogChain u n)
    (hK : K = 0) (A : Fin K → Fin ch.word.length) : ChainIntervals ch K A where
  d := 0
  s := Fin.elim0
  e := Fin.elim0
  lo := fun t => t.elim0
  le := fun t => t.elim0
  hi := fun t => t.elim0
  gap := fun _ ht => by omega
  ks := Fin.elim0
  as := fun t => t.elim0
  loc := fun p => (p.cast hK).elim0
  hA := fun p => (p.cast hK).elim0

/-! ## Active pair types (`ActiveSpec`) and realization predicate -/

/-- The 8 kinds of active pair types over `S` homogeneous chains and `E` external positions. -/
inductive ActiveSpec (Γ : Type*) (q S E : ℕ) where
  | rect (c₁ c₂ : Fin S) (hne : c₁ ≠ c₂)
      (τ₁ τ₂ : RankType (wordLanguage Γ) q 1)
  | upperTri (c : Fin S) (τ₁ τ₂ : RankType (wordLanguage Γ) q 1)
  | lowerTri (c : Fin S) (τ₁ τ₂ : RankType (wordLanguage Γ) q 1)
  | diag (c : Fin S) (τ : RankType (wordLanguage Γ) q 2)
  | adjUp (c : Fin S) (τ₁ τ₂ : RankType (wordLanguage Γ) q 1)
  | adjDown (c : Fin S) (τ₁ τ₂ : RankType (wordLanguage Γ) q 1)
  | extRight (c : Fin S) (e : Fin E) (τ : RankType (wordLanguage Γ) q 1)
  | extLeft (c : Fin S) (e : Fin E) (τ : RankType (wordLanguage Γ) q 1)

/-- For finite `Γ`, there are only finitely many `ActiveSpec Γ q S E`. -/
instance ActiveSpec.instFinite {Γ : Type*} [Finite Γ] (q S E : ℕ) :
    Finite (ActiveSpec Γ q S E) := by
  let RT1 := RankType (wordLanguage Γ) q 1
  let RT2 := RankType (wordLanguage Γ) q 2
  have _ : Finite (Σ l, (wordLanguage Γ).Relations l) := inferInstance
  have _ : Finite RT1 := RankType.finite q 1
  have _ : Finite RT2 := RankType.finite q 2
  let Enc :=
    (Fin S × Fin S × RT1 × RT1) ⊕ (Fin S × RT1 × RT1) ⊕ (Fin S × RT1 × RT1) ⊕
    (Fin S × RT2) ⊕ (Fin S × RT1 × RT1) ⊕ (Fin S × RT1 × RT1) ⊕
    (Fin S × Fin E × RT1) ⊕ (Fin S × Fin E × RT1)
  let f : ActiveSpec Γ q S E → Enc
    | .rect c₁ c₂ _ τ₁ τ₂ => Sum.inl (c₁, c₂, τ₁, τ₂)
    | .upperTri c τ₁ τ₂ => Sum.inr (Sum.inl (c, τ₁, τ₂))
    | .lowerTri c τ₁ τ₂ => Sum.inr (Sum.inr (Sum.inl (c, τ₁, τ₂)))
    | .diag c τ => Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, τ))))
    | .adjUp c τ₁ τ₂ => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, τ₁, τ₂)))))
    | .adjDown c τ₁ τ₂ => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, τ₁, τ₂))))))
    | .extRight c e τ =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, e, τ)))))))
    | .extLeft c e τ =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (c, e, τ)))))))
  refine Finite.of_injective f fun a b h => ?_
  cases a <;> cases b <;> simp_all [f, Enc]

/-- Block `i` of chain `ch` lies within margin `[loB, ch.len - loB)`. -/
@[expose] def InMargin {Γ : Type*} {u : List Γ} {n : ℕ} (ch : HomogChain u n)
    (loB : ℕ) (i : Fin ch.len) : Prop :=
  loB ≤ i.1 ∧ i.1 + loB < ch.len

theorem InMargin.mono {Γ : Type*} {u : List Γ} {n : ℕ} {ch : HomogChain u n}
    {loB₁ loB₂ : ℕ} (h : loB₁ ≤ loB₂) {i : Fin ch.len} (hi : InMargin ch loB₂ i) :
    InMargin ch loB₁ i :=
  ⟨le_trans h hi.1, by have := hi.2; omega⟩

/-- Pair `p = (x, y)` realizes `α` inside margin `[loB, len - loB)`. -/
@[expose] def ActiveSpec.RealizesMargin {Γ : Type*} {u : List Γ} {q E : ℕ}
    (ctx : MultiChainCtx u (q + 2)) (extPos : Fin E → Fin u.length)
    (loB : ℕ) : ActiveSpec Γ q ctx.numChains E → Fin u.length × Fin u.length → Prop
  | .rect c₁ c₂ _ τ₁ τ₂, p =>
      ∃ (i : Fin (ctx.chain c₁).len) (j : Fin (ctx.chain c₂).len)
        (ox : Fin ((ctx.chain c₁).block i).length) (oy : Fin ((ctx.chain c₂).block j).length),
        InMargin (ctx.chain c₁) loB i ∧ InMargin (ctx.chain c₂) loB j ∧
        p.1 = ctx.posOf c₁ i ox ∧ p.2 = ctx.posOf c₂ j oy ∧
        wordRankType q ((ctx.chain c₁).block i) ![ox] = τ₁ ∧
        wordRankType q ((ctx.chain c₂).block j) ![oy] = τ₂
  | .upperTri c τ₁ τ₂, p =>
      ∃ (i j : Fin (ctx.chain c).len)
        (ox : Fin ((ctx.chain c).block i).length) (oy : Fin ((ctx.chain c).block j).length),
        InMargin (ctx.chain c) loB i ∧ InMargin (ctx.chain c) loB j ∧ i.1 + 2 ≤ j.1 ∧
        p.1 = ctx.posOf c i ox ∧ p.2 = ctx.posOf c j oy ∧
        wordRankType q ((ctx.chain c).block i) ![ox] = τ₁ ∧
        wordRankType q ((ctx.chain c).block j) ![oy] = τ₂
  | .lowerTri c τ₁ τ₂, p =>
      ∃ (i j : Fin (ctx.chain c).len)
        (ox : Fin ((ctx.chain c).block i).length) (oy : Fin ((ctx.chain c).block j).length),
        InMargin (ctx.chain c) loB i ∧ InMargin (ctx.chain c) loB j ∧ j.1 + 2 ≤ i.1 ∧
        p.1 = ctx.posOf c i ox ∧ p.2 = ctx.posOf c j oy ∧
        wordRankType q ((ctx.chain c).block i) ![ox] = τ₁ ∧
        wordRankType q ((ctx.chain c).block j) ![oy] = τ₂
  | .diag c τ, p =>
      ∃ (i : Fin (ctx.chain c).len) (ox oy : Fin ((ctx.chain c).block i).length),
        InMargin (ctx.chain c) loB i ∧
        p.1 = ctx.posOf c i ox ∧ p.2 = ctx.posOf c i oy ∧
        wordRankType q ((ctx.chain c).block i) ![ox, oy] = τ
  | .adjUp c τ₁ τ₂, p =>
      ∃ (i j : Fin (ctx.chain c).len)
        (ox : Fin ((ctx.chain c).block i).length) (oy : Fin ((ctx.chain c).block j).length),
        InMargin (ctx.chain c) loB i ∧ InMargin (ctx.chain c) loB j ∧ j.1 = i.1 + 1 ∧
        p.1 = ctx.posOf c i ox ∧ p.2 = ctx.posOf c j oy ∧
        wordRankType q ((ctx.chain c).block i) ![ox] = τ₁ ∧
        wordRankType q ((ctx.chain c).block j) ![oy] = τ₂
  | .adjDown c τ₁ τ₂, p =>
      ∃ (i j : Fin (ctx.chain c).len)
        (ox : Fin ((ctx.chain c).block i).length) (oy : Fin ((ctx.chain c).block j).length),
        InMargin (ctx.chain c) loB i ∧ InMargin (ctx.chain c) loB j ∧ i.1 = j.1 + 1 ∧
        p.1 = ctx.posOf c i ox ∧ p.2 = ctx.posOf c j oy ∧
        wordRankType q ((ctx.chain c).block i) ![ox] = τ₁ ∧
        wordRankType q ((ctx.chain c).block j) ![oy] = τ₂
  | .extRight c e τ, p =>
      ∃ (i : Fin (ctx.chain c).len) (ox : Fin ((ctx.chain c).block i).length),
        InMargin (ctx.chain c) loB i ∧
        p.1 = ctx.posOf c i ox ∧ p.2 = extPos e ∧
        wordRankType q ((ctx.chain c).block i) ![ox] = τ
  | .extLeft c e τ, p =>
      ∃ (j : Fin (ctx.chain c).len) (oy : Fin ((ctx.chain c).block j).length),
        InMargin (ctx.chain c) loB j ∧
        p.1 = extPos e ∧ p.2 = ctx.posOf c j oy ∧
        wordRankType q ((ctx.chain c).block j) ![oy] = τ

theorem ActiveSpec.RealizesMargin.mono {Γ : Type*} {u : List Γ} {q E : ℕ}
    {ctx : MultiChainCtx u (q + 2)} {extPos : Fin E → Fin u.length}
    {loB₁ loB₂ : ℕ} (h : loB₁ ≤ loB₂) {α : ActiveSpec Γ q ctx.numChains E}
    {p : Fin u.length × Fin u.length} (hp : α.RealizesMargin ctx extPos loB₂ p) :
    α.RealizesMargin ctx extPos loB₁ p := by
  cases α with
  | rect _ _ _ _ _ | upperTri _ _ _ | lowerTri _ _ _ | adjUp _ _ _ | adjDown _ _ _ =>
    rcases hp with ⟨i, j, ox, oy, hi, hj, r⟩
    exact ⟨i, j, ox, oy, hi.mono h, hj.mono h, r⟩
  | diag _ _ =>
    rcases hp with ⟨i, ox, oy, hi, r⟩
    exact ⟨i, ox, oy, hi.mono h, r⟩
  | extRight _ _ _ | extLeft _ _ _ =>
    rcases hp with ⟨i, ox, hi, r⟩
    exact ⟨i, ox, hi.mono h, r⟩

/-- Which chain (if any) each coordinate `k : Fin 2` of `α` lands in. -/
@[expose] def ActiveSpec.coordChain {Γ : Type*} {q S E : ℕ} :
    ActiveSpec Γ q S E → Fin 2 → Option (Fin S)
  | .rect c₁ _ _ _ _, 0 => some c₁
  | .rect _ c₂ _ _ _, 1 => some c₂
  | .upperTri c _ _, _ => some c
  | .lowerTri c _ _, _ => some c
  | .diag c _, _ => some c
  | .adjUp c _ _, _ => some c
  | .adjDown c _ _, _ => some c
  | .extRight c _ _, 0 => some c
  | .extRight _ _ _, 1 => none
  | .extLeft _ _ _, 0 => none
  | .extLeft c _ _, 1 => some c

/-- Whether `α` has at least one coordinate in chain `c`. -/
@[expose] def ActiveSpec.usesChain {Γ : Type*} {q S E : ℕ} (α : ActiveSpec Γ q S E)
    (c : Fin S) : Prop :=
  α.coordChain 0 = some c ∨ α.coordChain 1 = some c

/-- Block bounds `[lo, hi]` occupied by `p` on chain `c` when `p` realizes `α`. -/
@[expose] def ActiveSpec.InChainBox {Γ : Type*} {u : List Γ} {q E : ℕ}
    (ctx : MultiChainCtx u (q + 2))
    (α : ActiveSpec Γ q ctx.numChains E) (p : Fin u.length × Fin u.length)
    (c : Fin ctx.numChains) (lo hi : ℕ) : Prop :=
  (α.coordChain 0 = some c →
    ∃ (i : Fin (ctx.chain c).len) (o : Fin ((ctx.chain c).block i).length),
      p.1 = ctx.posOf c i o ∧ lo ≤ i.1 ∧ i.1 ≤ hi) ∧
  (α.coordChain 1 = some c →
    ∃ (j : Fin (ctx.chain c).len) (o : Fin ((ctx.chain c).block j).length),
      p.2 = ctx.posOf c j o ∧ lo ≤ j.1 ∧ j.1 ≤ hi)

/-! ## Interval extraction for a single realization on each chain -/

/-- Auxiliary single-interval `ChainIntervals` for 1 pebble inside block `i`. -/
private def mkChainInt1 {Γ : Type*} {u : List Γ} {n : ℕ} (ch : HomogChain u n)
    (i : Fin ch.len) (hi1 : 1 ≤ i.1) (hi2 : i.1 + 1 < ch.len)
    (off : Fin (ch.block i).length) (A : Fin 1 → Fin ch.word.length)
    (hA0 : (A 0).1 = (ch.bdry i.castSucc - ch.bdry 0) + off.1) :
    ChainIntervals ch 1 A where
  d := 1
  s := fun _ => i.1
  e := fun _ => i.1
  lo := fun _ => hi1
  le := fun _ => le_refl _
  hi := fun _ => hi2
  gap := fun _ ht => by omega
  ks := fun _ => 1
  as := fun _ _ => off
  loc := fun _ => ⟨0, 0⟩
  hA := fun p => by fin_cases p; exact hA0

/-- Auxiliary single-interval `ChainIntervals` for 2 pebbles inside the same block `i`. -/
private def mkChainIntDiag {Γ : Type*} {u : List Γ} {n : ℕ} (ch : HomogChain u n)
    (i : Fin ch.len) (hi1 : 1 ≤ i.1) (hi2 : i.1 + 1 < ch.len)
    (ox oy : Fin (ch.block i).length) (A : Fin 2 → Fin ch.word.length)
    (hA0 : (A 0).1 = (ch.bdry i.castSucc - ch.bdry 0) + ox.1)
    (hA1 : (A 1).1 = (ch.bdry i.castSucc - ch.bdry 0) + oy.1) :
    ChainIntervals ch 2 A where
  d := 1
  s := fun _ => i.1
  e := fun _ => i.1
  lo := fun _ => hi1
  le := fun _ => le_refl _
  hi := fun _ => hi2
  gap := fun _ ht => by omega
  ks := fun _ => 2
  as := fun _ => ![ox, oy]
  loc := fun p => ⟨0, p⟩
  hA := fun p => by fin_cases p <;> [exact hA0; exact hA1]

/-- Auxiliary single-interval `ChainIntervals` for 2 pebbles in adjacent blocks `[i, i + 1]`
(either `(x, y)` when `swapped = false` or `(y, x)` when `swapped = true`). -/
private def mkChainIntAdj {Γ : Type*} {u : List Γ} {n : ℕ} (ch : HomogChain u n)
    (i : Fin ch.len) (hi1 : 1 ≤ i.1) (hi2 : i.1 + 2 < ch.len)
    (ox : Fin (ch.block i).length) (oy : Fin (ch.block ⟨i.1 + 1, by omega⟩).length)
    (swapped : Bool) (A : Fin 2 → Fin ch.word.length)
    (hA0 : (A 0).1 = if swapped then
        (ch.bdry ⟨i.1 + 1, by omega⟩ - ch.bdry 0) + oy.1
      else (ch.bdry i.castSucc - ch.bdry 0) + ox.1)
    (hA1 : (A 1).1 = if swapped then
        (ch.bdry i.castSucc - ch.bdry 0) + ox.1
      else (ch.bdry ⟨i.1 + 1, by omega⟩ - ch.bdry 0) + oy.1) :
    ChainIntervals ch 2 A where
  d := 1
  s := fun _ => i.1
  e := fun _ => i.1 + 1
  lo := fun _ => hi1
  le := fun _ => by omega
  hi := fun _ => hi2
  gap := fun _ ht => by omega
  ks := fun _ => 2
  as := fun _ =>
    if swapped then ![ch.adjOffR (by omega) oy, ch.adjOffL (by omega) ox]
    else ![ch.adjOffL (by omega) ox, ch.adjOffR (by omega) oy]
  loc := fun p => ⟨0, p⟩
  hA := fun p => by
    have hbl : (ch.block i).length =
        ch.bdry ⟨i.1 + 1, by omega⟩ - ch.bdry ⟨i.1, by omega⟩ :=
      ch.slice_length (a := i.1) (b := i.1 + 1) (by omega) (by omega)
    have h0 : ch.bdry ⟨0, by omega⟩ ≤ ch.bdry ⟨i.1, by omega⟩ :=
      ch.bdry_le (Fin.mk_le_mk.2 (Nat.zero_le _))
    have h1 : ch.bdry ⟨i.1, by omega⟩ ≤ ch.bdry ⟨i.1 + 1, by omega⟩ :=
      ch.bdry_le (Fin.mk_le_mk.2 (by omega))
    have hci : ch.bdry i.castSucc = ch.bdry ⟨i.1, by omega⟩ := rfl
    have hc0 : ch.bdry 0 = ch.bdry ⟨0, by omega⟩ := rfl
    rw [hci, hc0] at hA0 hA1
    fin_cases p <;> cases swapped <;>
      simp_all [HomogChain.adjOffL, HomogChain.adjOffR] <;> omega

/-- Auxiliary two-interval `ChainIntervals` for 2 pebbles in 2-spaced blocks `i + 2 ≤ j`
(either `(x, y)` when `swapped = false` or `(y, x)` when `swapped = true`). -/
private def mkChainIntTwo {Γ : Type*} {u : List Γ} {n : ℕ} (ch : HomogChain u n)
    (i j : Fin ch.len) (hi1 : 1 ≤ i.1) (hij : i.1 + 2 ≤ j.1) (hj2 : j.1 + 1 < ch.len)
    (ox : Fin (ch.block i).length) (oy : Fin (ch.block j).length)
    (swapped : Bool) (A : Fin 2 → Fin ch.word.length)
    (hA0 : (A 0).1 = if swapped then
        (ch.bdry j.castSucc - ch.bdry 0) + oy.1
      else (ch.bdry i.castSucc - ch.bdry 0) + ox.1)
    (hA1 : (A 1).1 = if swapped then
        (ch.bdry i.castSucc - ch.bdry 0) + ox.1
      else (ch.bdry j.castSucc - ch.bdry 0) + oy.1) :
    ChainIntervals ch 2 A where
  d := 2
  s := ![i.1, j.1]
  e := ![i.1, j.1]
  lo := fun t => by fin_cases t <;> simp <;> omega
  le := fun t => by fin_cases t <;> simp
  hi := fun t => by fin_cases t <;> simp <;> omega
  gap := fun t ht => by
    have : t = 0 := by omega
    subst this; exact hij
  ks := fun _ => 1
  as := fun
    | 0, _ => ox
    | 1, _ => oy
  loc := fun p =>
    if swapped then
      if p = 0 then ⟨1, 0⟩ else ⟨0, 0⟩
    else
      if p = 0 then ⟨0, 0⟩ else ⟨1, 0⟩
  hA := fun p => by
    fin_cases p <;> cases swapped <;> simp_all <;> rfl

private theorem ActiveSpec.ext_coord_eq {Γ : Type*} {u : List Γ} {q E : ℕ}
    (ctx : MultiChainCtx u (q + 2)) (extPos : Fin E → Fin u.length)
    (hext : ∀ e, ctx.IsExtPos (extPos e))
    {α : ActiveSpec Γ q ctx.numChains E} {p₁ p₂ : Fin u.length × Fin u.length} {loB : ℕ}
    (hp₁ : α.RealizesMargin ctx extPos loB p₁) (hp₂ : α.RealizesMargin ctx extPos loB p₂)
    (k : Fin 2) (hnone : α.coordChain k = none) :
    (![p₁.1, p₁.2] : Fin 2 → Fin u.length) k = (![p₂.1, p₂.2] : Fin 2 → Fin u.length) k ∧
    ctx.IsExtPos ((![p₁.1, p₁.2] : Fin 2 → Fin u.length) k) := by
  cases α with
  | extRight c e τ =>
    rcases hp₁ with ⟨_, _, _, _, hp12, _⟩; rcases hp₂ with ⟨_, _, _, _, hp22, _⟩
    fin_cases k
    · simp [ActiveSpec.coordChain] at hnone
    · simp only [hp12, hp22]; exact ⟨rfl, hext e⟩
  | extLeft c e τ =>
    rcases hp₁ with ⟨_, _, _, hp11, _, _⟩; rcases hp₂ with ⟨_, _, _, hp21, _, _⟩
    fin_cases k
    · simp only [hp11, hp21]; exact ⟨rfl, hext e⟩
    · simp [ActiveSpec.coordChain] at hnone
  | rect _ _ _ _ _ | upperTri _ _ _ | lowerTri _ _ _ | diag _ _ | adjUp _ _ _ | adjDown _ _ _ =>
    fin_cases k <;> simp [ActiveSpec.coordChain] at hnone

private theorem ActiveSpec.in_chain_coord {Γ : Type*} {u : List Γ} {q E : ℕ}
    (ctx : MultiChainCtx u (q + 2)) (extPos : Fin E → Fin u.length)
    {α : ActiveSpec Γ q ctx.numChains E} {p : Fin u.length × Fin u.length} {loB : ℕ}
    (hp : α.RealizesMargin ctx extPos loB p) (k : Fin 2) (c : Fin ctx.numChains)
    (hk : α.coordChain k = some c) :
    (ctx.chain c).bdry 0 ≤ ((![p.1, p.2] : Fin 2 → Fin u.length) k).1 ∧
    ((![p.1, p.2] : Fin 2 → Fin u.length) k).1 <
      (ctx.chain c).bdry (Fin.last (ctx.chain c).len) := by
  cases α with
  | rect c₁ c₂ _ _ _ =>
    rcases hp with ⟨i, j, ox, oy, _, _, hp1, hp2, _⟩
    fin_cases k
    · rcases Option.some.inj hk with rfl
      simp only [hp1]; exact ctx.posOf_in_chain c₁ i ox
    · rcases Option.some.inj hk with rfl
      simp only [hp2]; exact ctx.posOf_in_chain c₂ j oy
  | upperTri c₀ _ _ | lowerTri c₀ _ _ | adjUp c₀ _ _ | adjDown c₀ _ _ =>
    rcases hp with ⟨i, j, ox, oy, _, _, _, hp1, hp2, _⟩
    rcases Option.some.inj (by fin_cases k <;> exact hk) with rfl
    fin_cases k
    · simp only [hp1]; exact ctx.posOf_in_chain c₀ i ox
    · simp only [hp2]; exact ctx.posOf_in_chain c₀ j oy
  | diag c₀ _ =>
    rcases hp with ⟨i, ox, oy, _, hp1, hp2, _⟩
    rcases Option.some.inj (by fin_cases k <;> exact hk) with rfl
    fin_cases k
    · simp only [hp1]; exact ctx.posOf_in_chain c₀ i ox
    · simp only [hp2]; exact ctx.posOf_in_chain c₀ i oy
  | extRight c₀ _ _ =>
    rcases hp with ⟨i, ox, _, hp1, _, _⟩
    fin_cases k
    · rcases Option.some.inj hk with rfl
      simp only [hp1]; exact ctx.posOf_in_chain c₀ i ox
    · simp [ActiveSpec.coordChain] at hk
  | extLeft c₀ _ _ =>
    rcases hp with ⟨j, oy, _, _, hp2, _⟩
    fin_cases k
    · simp [ActiveSpec.coordChain] at hk
    · rcases Option.some.inj hk with rfl
      simp only [hp2]; exact ctx.posOf_in_chain c₀ j oy

/-- Extract relative positions of pebbles of `p` landing in chain `c`. -/
private def pairChainPos {Γ : Type*} {u : List Γ} {q E : ℕ}
    (ctx : MultiChainCtx u (q + 2)) {α : ActiveSpec Γ q ctx.numChains E}
    {p : Fin u.length × Fin u.length} {extPos : Fin E → Fin u.length} {loB : ℕ}
    (hp : α.RealizesMargin ctx extPos loB p) (c : Fin ctx.numChains) :
    Fin ((List.finRange 2).filter fun k => decide (α.coordChain k = some c)).length →
      Fin (ctx.chain c).word.length := fun idx =>
  let ps := (List.finRange 2).filter fun k => decide (α.coordChain k = some c)
  let k := ps[idx]
  have hk : α.coordChain k = some c :=
    of_decide_eq_true (List.mem_filter.1 (List.getElem_mem idx.2)).2
  ⟨((![p.1, p.2] : Fin 2 → Fin u.length) k).1 - (ctx.chain c).bdry 0, by
    have hin := α.in_chain_coord ctx extPos hp k c hk
    rw [HomogChain.word_eq_slice, (ctx.chain c).slice_length (Nat.zero_le _) (le_refl _)]
    have h0 : (ctx.chain c).bdry ⟨0, by omega⟩ = (ctx.chain c).bdry 0 := rfl
    have hL : (ctx.chain c).bdry ⟨(ctx.chain c).len, by omega⟩ =
        (ctx.chain c).bdry (Fin.last (ctx.chain c).len) := rfl
    omega⟩

private theorem pairChainPos_eq {Γ : Type*} {u : List Γ} {q E : ℕ}
    (ctx : MultiChainCtx u (q + 2)) {α : ActiveSpec Γ q ctx.numChains E}
    {p : Fin u.length × Fin u.length} {extPos : Fin E → Fin u.length}
    (hp : α.RealizesMargin ctx extPos 2 p) (c : Fin ctx.numChains)
    {L : ℕ} {ps' : List (Fin 2)}
    (hps : ((List.finRange 2).filter fun k => decide (α.coordChain k = some c)) = ps')
    (hLen : ((List.finRange 2).filter fun k => decide (α.coordChain k = some c)).length = L)
    (idx : Fin L) {k : Fin 2} (hk : ps'[idx.1]'(by rw [← hps, hLen]; exact idx.2) = k)
    {i : Fin (ctx.chain c).len} {o : Fin ((ctx.chain c).block i).length}
    (hpk : (![p.1, p.2] : Fin 2 → Fin u.length) k = ctx.posOf c i o) :
    (pairChainPos ctx hp c (idx.cast hLen.symm)).1 =
      ((ctx.chain c).bdry i.castSucc - (ctx.chain c).bdry 0) + o.1 := by
  have hget : ((List.finRange 2).filter fun k =>
      decide (α.coordChain k = some c))[idx.1]'(by rw [hLen]; exact idx.2) = k := by
    have := List.getElem_of_eq hps (by rw [hLen]; exact idx.2); rw [this, hk]
  change ((![p.1, p.2] : Fin 2 → Fin u.length) _).1 - (ctx.chain c).bdry 0 = _
  simp only [Fin.getElem_fin, Fin.val_cast, hget, hpk, MultiChainCtx.posOf_val]
  have := (ctx.chain c).bdry_le (Fin.zero_le i.castSucc); omega

/-- On any chain `c`, two realizations `p₁, p₂` of the SAME `ActiveSpec α` at margin `≥ 2` admit
matched `ChainIntervals` decompositions with interval-wise `q`-round EF strategies and tight
box containment. -/
private theorem ActiveSpec.chain_intervals_match {Γ : Type*} {u : List Γ} {q E : ℕ}
    (ctx : MultiChainCtx u (q + 2)) (extPos : Fin E → Fin u.length)
    (α : ActiveSpec Γ q ctx.numChains E)
    {p₁ p₂ : Fin u.length × Fin u.length}
    (hp₁ : α.RealizesMargin ctx extPos 2 p₁) (hp₂ : α.RealizesMargin ctx extPos 2 p₂)
    (c : Fin ctx.numChains) :
    ∃ (I₁ : ChainIntervals (ctx.chain c) _ (pairChainPos ctx hp₁ c))
      (I₂ : ChainIntervals (ctx.chain c) _ (pairChainPos ctx hp₂ c))
      (hd : I₁.d = I₂.d)
      (hks : ∀ t : Fin I₁.d, I₁.ks t = I₂.ks (t.cast hd)),
      (∀ idx, (I₁.loc idx).1.1 = (I₂.loc idx).1.1 ∧ (I₁.loc idx).2.1 = (I₂.loc idx).2.1) ∧
      (∀ t : Fin I₁.d,
        WordDuplicatorWins q
          ((ctx.chain c).slice (I₁.s t) (I₁.e t + 1)
            (by have := I₁.le t; have := I₁.hi t; omega) (by have := I₁.hi t; omega))
          ((ctx.chain c).slice (I₂.s (t.cast hd)) (I₂.e (t.cast hd) + 1)
            (by have := I₂.le (t.cast hd); have := I₂.hi (t.cast hd); omega)
            (by have := I₂.hi (t.cast hd); omega))
          (I₁.as t) (fun j => I₂.as (t.cast hd) (j.cast (hks t)))) ∧
      (∀ lo hi, α.InChainBox ctx p₁ c lo hi → ∀ t : Fin I₁.d, lo ≤ I₁.s t ∧ I₁.e t ≤ hi) ∧
      (∀ lo hi, α.InChainBox ctx p₂ c lo hi → ∀ t : Fin I₂.d, lo ≤ I₂.s t ∧ I₂.e t ≤ hi) := by
  let ps := (List.finRange 2).filter fun k => decide (α.coordChain k = some c)
  let Goal : Prop :=
    ∃ (I₁ : ChainIntervals (ctx.chain c) _ (pairChainPos ctx hp₁ c))
      (I₂ : ChainIntervals (ctx.chain c) _ (pairChainPos ctx hp₂ c))
      (hd : I₁.d = I₂.d) (hks : ∀ t : Fin I₁.d, I₁.ks t = I₂.ks (t.cast hd)),
      (∀ idx, (I₁.loc idx).1.1 = (I₂.loc idx).1.1 ∧ (I₁.loc idx).2.1 = (I₂.loc idx).2.1) ∧
      (∀ t : Fin I₁.d, WordDuplicatorWins q
        ((ctx.chain c).slice (I₁.s t) (I₁.e t + 1)
          (by have := I₁.le t; have := I₁.hi t; omega) (by have := I₁.hi t; omega))
        ((ctx.chain c).slice (I₂.s (t.cast hd)) (I₂.e (t.cast hd) + 1)
          (by have := I₂.le (t.cast hd); have := I₂.hi (t.cast hd); omega)
          (by have := I₂.hi (t.cast hd); omega))
        (I₁.as t) (fun j => I₂.as (t.cast hd) (j.cast (hks t)))) ∧
      (∀ lo hi, α.InChainBox ctx p₁ c lo hi → ∀ t : Fin I₁.d, lo ≤ I₁.s t ∧ I₁.e t ≤ hi) ∧
      (∀ lo hi, α.InChainBox ctx p₂ c lo hi → ∀ t : Fin I₂.d, lo ≤ I₂.s t ∧ I₂.e t ≤ hi)
  change Goal
  have hempty : α.coordChain 0 ≠ some c → α.coordChain 1 ≠ some c → Goal := fun h0 h1 =>
    have hlen : ps.length = 0 := by
      change (List.filter (fun k => decide (α.coordChain k = some c)) [0, 1]).length = 0
      simp [h0, h1]
    ⟨ChainIntervals.of_zero _ hlen _, ChainIntervals.of_zero _ hlen _, rfl,
      fun t => t.elim0, fun idx => (idx.cast hlen).elim0, fun t => t.elim0,
      fun _ _ _ t => t.elim0, fun _ _ _ t => t.elim0⟩
  have hbox_eq : ∀ {p : Fin u.length} {i : Fin (ctx.chain c).len}
      {o : Fin ((ctx.chain c).block i).length} {lo hi : ℕ},
      p = ctx.posOf c i o →
      (∃ (i' : Fin (ctx.chain c).len) (o' : Fin ((ctx.chain c).block i').length),
        p = ctx.posOf c i' o' ∧ lo ≤ i'.1 ∧ i'.1 ≤ hi) →
      lo ≤ i.1 ∧ i.1 ≤ hi := by
    rintro p i o lo hi rfl ⟨i', o', heq, hlo, hhi⟩
    have := ctx.posOf_block_eq c heq; subst this; exact ⟨hlo, hhi⟩
  have h1blk : ∀ {k₀ : Fin 2} (hps : ps = [k₀])
      {i₁ i₂ : Fin (ctx.chain c).len} {o₁ : Fin ((ctx.chain c).block i₁).length}
      {o₂ : Fin ((ctx.chain c).block i₂).length}
      (hi₁ : InMargin (ctx.chain c) 2 i₁) (hi₂ : InMargin (ctx.chain c) 2 i₂)
      (hp1 : (![p₁.1, p₁.2] : Fin 2 → Fin u.length) k₀ = ctx.posOf c i₁ o₁)
      (hp2 : (![p₂.1, p₂.2] : Fin 2 → Fin u.length) k₀ = ctx.posOf c i₂ o₂)
      (ht : wordRankType q ((ctx.chain c).block i₁) ![o₁] =
        wordRankType q ((ctx.chain c).block i₂) ![o₂])
      (hb1 : ∀ lo hi, α.InChainBox ctx p₁ c lo hi → lo ≤ i₁.1 ∧ i₁.1 ≤ hi)
      (hb2 : ∀ lo hi, α.InChainBox ctx p₂ c lo hi → lo ≤ i₂.1 ∧ i₂.1 ≤ hi), Goal := by
    intro k₀ hps i₁ i₂ o₁ o₂ hi₁ hi₂ hp1 hp2 ht hb1 hb2
    have hlen : ps.length = 1 := by rw [hps]; rfl
    let I₁ := (mkChainInt1 (ctx.chain c) i₁ (by have := hi₁.1; omega)
      (by have := hi₁.2; omega) o₁ (fun idx => pairChainPos ctx hp₁ c (idx.cast hlen.symm))
      (pairChainPos_eq ctx hp₁ c hps hlen 0 rfl hp1)).castK hlen
    let I₂ := (mkChainInt1 (ctx.chain c) i₂ (by have := hi₂.1; omega)
      (by have := hi₂.2; omega) o₂ (fun idx => pairChainPos ctx hp₂ c (idx.cast hlen.symm))
      (pairChainPos_eq ctx hp₂ c hps hlen 0 rfl hp2)).castK hlen
    refine ⟨I₁, I₂, rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun t => ?_,
      fun lo hi hb _ => hb1 lo hi hb, fun lo hi hb _ => hb2 lo hi hb⟩
    have hwf := wordRankType_eq_iff.1 ht
    have h1 : (fun _ : Fin 1 => o₁) = ![o₁] := funext fun j => by fin_cases j; rfl
    have h2 : (fun _ : Fin 1 => o₂) = ![o₂] := funext fun j => by fin_cases j; rfl
    dsimp only [I₁, I₂, ChainIntervals.castK, mkChainInt1]
    rw [h1, h2]; exact hwf
  have h2sep : ∀ (swapped : Bool) (hps : ps = [0, 1])
      {i₁ j₁ i₂ j₂ : Fin (ctx.chain c).len}
      {ox₁ : Fin ((ctx.chain c).block i₁).length} {oy₁ : Fin ((ctx.chain c).block j₁).length}
      {ox₂ : Fin ((ctx.chain c).block i₂).length} {oy₂ : Fin ((ctx.chain c).block j₂).length}
      (hi₁ : InMargin (ctx.chain c) 2 i₁) (hj₁ : InMargin (ctx.chain c) 2 j₁)
      (hij₁ : i₁.1 + 2 ≤ j₁.1) (hi₂ : InMargin (ctx.chain c) 2 i₂)
      (hj₂ : InMargin (ctx.chain c) 2 j₂) (hij₂ : i₂.1 + 2 ≤ j₂.1)
      (hp1a : (if swapped then p₁.2 else p₁.1) = ctx.posOf c i₁ ox₁)
      (hp1b : (if swapped then p₁.1 else p₁.2) = ctx.posOf c j₁ oy₁)
      (hp2a : (if swapped then p₂.2 else p₂.1) = ctx.posOf c i₂ ox₂)
      (hp2b : (if swapped then p₂.1 else p₂.2) = ctx.posOf c j₂ oy₂)
      (htx : wordRankType q ((ctx.chain c).block i₁) ![ox₁] =
        wordRankType q ((ctx.chain c).block i₂) ![ox₂])
      (hty : wordRankType q ((ctx.chain c).block j₁) ![oy₁] =
        wordRankType q ((ctx.chain c).block j₂) ![oy₂])
      (hb1a : ∀ lo hi, α.InChainBox ctx p₁ c lo hi → lo ≤ i₁.1 ∧ i₁.1 ≤ hi)
      (hb1b : ∀ lo hi, α.InChainBox ctx p₁ c lo hi → lo ≤ j₁.1 ∧ j₁.1 ≤ hi)
      (hb2a : ∀ lo hi, α.InChainBox ctx p₂ c lo hi → lo ≤ i₂.1 ∧ i₂.1 ≤ hi)
      (hb2b : ∀ lo hi, α.InChainBox ctx p₂ c lo hi → lo ≤ j₂.1 ∧ j₂.1 ≤ hi), Goal := by
    intro swapped hps i₁ j₁ i₂ j₂ ox₁ oy₁ ox₂ oy₂ hi₁ hj₁ hij₁ hi₂ hj₂ hij₂
      hp1a hp1b hp2a hp2b htx hty hb1a hb1b hb2a hb2b
    have hlen : ps.length = 2 := by rw [hps]; rfl
    have hpos : ∀ {p : Fin u.length × Fin u.length} {i j : Fin (ctx.chain c).len}
        {ox : Fin ((ctx.chain c).block i).length} {oy : Fin ((ctx.chain c).block j).length}
        (hp : α.RealizesMargin ctx extPos 2 p),
        (if swapped then p.2 else p.1) = ctx.posOf c i ox →
        (if swapped then p.1 else p.2) = ctx.posOf c j oy →
        ((pairChainPos ctx hp c ((0 : Fin 2).cast hlen.symm)).1 =
          if swapped then ((ctx.chain c).bdry j.castSucc - (ctx.chain c).bdry 0) + oy.1
          else ((ctx.chain c).bdry i.castSucc - (ctx.chain c).bdry 0) + ox.1) ∧
        ((pairChainPos ctx hp c ((1 : Fin 2).cast hlen.symm)).1 =
          if swapped then ((ctx.chain c).bdry i.castSucc - (ctx.chain c).bdry 0) + ox.1
          else ((ctx.chain c).bdry j.castSucc - (ctx.chain c).bdry 0) + oy.1) := by
      intro p i j ox oy hp ha hb
      cases swapped <;> simp only [Bool.false_eq_true, ↓reduceIte] at ha hb ⊢
      · exact ⟨pairChainPos_eq ctx hp c hps hlen 0 rfl ha,
          pairChainPos_eq ctx hp c hps hlen 1 rfl hb⟩
      · exact ⟨pairChainPos_eq ctx hp c hps hlen 0 rfl hb,
          pairChainPos_eq ctx hp c hps hlen 1 rfl ha⟩
    have h1 := hpos hp₁ hp1a hp1b
    have h2 := hpos hp₂ hp2a hp2b
    let I₁ := (mkChainIntTwo (ctx.chain c) i₁ j₁ (by have := hi₁.1; omega) hij₁
      (by have := hj₁.2; omega) ox₁ oy₁ swapped
      (fun idx => pairChainPos ctx hp₁ c (idx.cast hlen.symm)) h1.1 h1.2).castK hlen
    let I₂ := (mkChainIntTwo (ctx.chain c) i₂ j₂ (by have := hi₂.1; omega) hij₂
      (by have := hj₂.2; omega) ox₂ oy₂ swapped
      (fun idx => pairChainPos ctx hp₂ c (idx.cast hlen.symm)) h2.1 h2.2).castK hlen
    refine ⟨I₁, I₂, rfl, fun t => by fin_cases t <;> rfl, fun idx => ?_, fun t => ?_,
      fun _ _ hb t => by fin_cases t <;> [exact hb1a _ _ hb; exact hb1b _ _ hb],
      fun _ _ hb t => by fin_cases t <;> [exact hb2a _ _ hb; exact hb2b _ _ hb]⟩
    · have hlt : idx.1 < 2 := by have := idx.2; dsimp only [ps] at hlen; omega
      have : idx.1 = 0 ∨ idx.1 = 1 := by omega
      rcases this with h0 | h1
      · have hi : idx = (0 : Fin 2).cast hlen.symm := Fin.ext h0
        subst hi; simp [I₁, I₂, ChainIntervals.castK, mkChainIntTwo]
      · have hi : idx = (1 : Fin 2).cast hlen.symm := Fin.ext h1
        subst hi; simp [I₁, I₂, ChainIntervals.castK, mkChainIntTwo]
    · fin_cases t
      · have hwf := wordRankType_eq_iff.1 htx
        have ha : (fun _ : Fin 1 => ox₁) = ![ox₁] := funext fun j => by fin_cases j; rfl
        have hb : (fun _ : Fin 1 => ox₂) = ![ox₂] := funext fun j => by fin_cases j; rfl
        dsimp only [I₁, I₂, ChainIntervals.castK, mkChainIntTwo, Matrix.cons_val_zero]
        rw [ha, hb]; exact hwf
      · have hwf := wordRankType_eq_iff.1 hty
        have ha : (fun _ : Fin 1 => oy₁) = ![oy₁] := funext fun j => by fin_cases j; rfl
        have hb : (fun _ : Fin 1 => oy₂) = ![oy₂] := funext fun j => by fin_cases j; rfl
        dsimp only [I₁, I₂, ChainIntervals.castK, mkChainIntTwo, Matrix.cons_val_one]
        rw [ha, hb]; exact hwf
  cases α with
  | rect c₁ c₂ hne τ₁ τ₂ =>
    obtain ⟨i₁, j₁, ox₁, oy₁, hi₁, hj₁, hp11, hp12, htx₁, hty₁⟩ := hp₁
    obtain ⟨i₂, j₂, ox₂, oy₂, hi₂, hj₂, hp21, hp22, htx₂, hty₂⟩ := hp₂
    by_cases hc1 : c₁ = c
    · subst c₁
      exact h1blk (k₀ := 0) (by
          change List.filter (fun k => decide (ActiveSpec.coordChain
            (.rect c c₂ hne τ₁ τ₂) k = some c)) [0, 1] = [0]
          simp [ActiveSpec.coordChain, Ne.symm hne])
        hi₁ hi₂ hp11 hp21 (htx₁.trans htx₂.symm)
        (fun _ _ hb => hbox_eq hp11 (hb.1 rfl)) (fun _ _ hb => hbox_eq hp21 (hb.1 rfl))
    · by_cases hc2 : c₂ = c
      · subst c₂
        exact h1blk (k₀ := 1) (by
            change List.filter (fun k => decide (ActiveSpec.coordChain
              (.rect c₁ c hne τ₁ τ₂) k = some c)) [0, 1] = [1]
            simp [ActiveSpec.coordChain, hne])
          hj₁ hj₂ hp12 hp22 (hty₁.trans hty₂.symm)
          (fun _ _ hb => hbox_eq hp12 (hb.2 rfl)) (fun _ _ hb => hbox_eq hp22 (hb.2 rfl))
      · exact hempty (by simp [ActiveSpec.coordChain, hc1]) (by simp [ActiveSpec.coordChain, hc2])
  | upperTri c₀ τ₁ τ₂ =>
    obtain ⟨i₁, j₁, ox₁, oy₁, hi₁, hj₁, hij₁, hp11, hp12, htx₁, hty₁⟩ := hp₁
    obtain ⟨i₂, j₂, ox₂, oy₂, hi₂, hj₂, hij₂, hp21, hp22, htx₂, hty₂⟩ := hp₂
    by_cases hc : c₀ = c
    · subst c₀
      exact h2sep false (by
          change List.filter (fun k => decide (ActiveSpec.coordChain
            (.upperTri c τ₁ τ₂) k = some c)) [0, 1] = [0, 1]
          simp [ActiveSpec.coordChain])
        hi₁ hj₁ hij₁ hi₂ hj₂ hij₂ hp11 hp12 hp21 hp22 (htx₁.trans htx₂.symm) (hty₁.trans hty₂.symm)
        (fun _ _ hb => hbox_eq hp11 (hb.1 rfl)) (fun _ _ hb => hbox_eq hp12 (hb.2 rfl))
        (fun _ _ hb => hbox_eq hp21 (hb.1 rfl)) (fun _ _ hb => hbox_eq hp22 (hb.2 rfl))
    · exact hempty (by simp [ActiveSpec.coordChain, hc]) (by simp [ActiveSpec.coordChain, hc])
  | lowerTri c₀ τ₁ τ₂ =>
    obtain ⟨i₁, j₁, ox₁, oy₁, hi₁, hj₁, hji₁, hp11, hp12, htx₁, hty₁⟩ := hp₁
    obtain ⟨i₂, j₂, ox₂, oy₂, hi₂, hj₂, hji₂, hp21, hp22, htx₂, hty₂⟩ := hp₂
    by_cases hc : c₀ = c
    · subst c₀
      exact h2sep true (by
          change List.filter (fun k => decide (ActiveSpec.coordChain
            (.lowerTri c τ₁ τ₂) k = some c)) [0, 1] = [0, 1]
          simp [ActiveSpec.coordChain])
        hj₁ hi₁ hji₁ hj₂ hi₂ hji₂ hp12 hp11 hp22 hp21 (hty₁.trans hty₂.symm) (htx₁.trans htx₂.symm)
        (fun _ _ hb => hbox_eq hp12 (hb.2 rfl)) (fun _ _ hb => hbox_eq hp11 (hb.1 rfl))
        (fun _ _ hb => hbox_eq hp22 (hb.2 rfl)) (fun _ _ hb => hbox_eq hp21 (hb.1 rfl))
    · exact hempty (by simp [ActiveSpec.coordChain, hc]) (by simp [ActiveSpec.coordChain, hc])
  | diag c₀ τ =>
    have ⟨i₁, ox₁, oy₁, hi₁, hp11, hp12, ht₁⟩ := hp₁
    have ⟨i₂, ox₂, oy₂, hi₂, hp21, hp22, ht₂⟩ := hp₂
    by_cases hc : c₀ = c
    · subst c₀
      have hps : ps = [0, 1] := by
        change List.filter (fun k => decide (ActiveSpec.coordChain
          (.diag c τ) k = some c)) [0, 1] = [0, 1]
        simp [ActiveSpec.coordChain]
      have hlen : ps.length = 2 := by rw [hps]; rfl
      let I₁ := (mkChainIntDiag (ctx.chain c) i₁ (by have := hi₁.1; omega)
        (by have := hi₁.2; omega) ox₁ oy₁
        (fun idx => pairChainPos ctx hp₁ c (idx.cast hlen.symm))
        (pairChainPos_eq ctx hp₁ c hps hlen 0 rfl hp11)
        (pairChainPos_eq ctx hp₁ c hps hlen 1 rfl hp12)).castK hlen
      let I₂ := (mkChainIntDiag (ctx.chain c) i₂ (by have := hi₂.1; omega)
        (by have := hi₂.2; omega) ox₂ oy₂
        (fun idx => pairChainPos ctx hp₂ c (idx.cast hlen.symm))
        (pairChainPos_eq ctx hp₂ c hps hlen 0 rfl hp21)
        (pairChainPos_eq ctx hp₂ c hps hlen 1 rfl hp22)).castK hlen
      refine ⟨I₁, I₂, rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun t => ?_,
        fun _ _ hb _ => hbox_eq hp11 (hb.1 rfl), fun _ _ hb _ => hbox_eq hp21 (hb.1 rfl)⟩
      exact wordRankType_eq_iff.1 (ht₁.trans ht₂.symm)
    · exact hempty (by simp [ActiveSpec.coordChain, hc]) (by simp [ActiveSpec.coordChain, hc])
  | adjUp c₀ τ₁ τ₂ =>
    have ⟨i₁, j₁, ox₁, oy₁, hi₁, hj₁, hij₁, hp11, hp12, htx₁, hty₁⟩ := hp₁
    have ⟨i₂, j₂, ox₂, oy₂, hi₂, hj₂, hij₂, hp21, hp22, htx₂, hty₂⟩ := hp₂
    by_cases hc : c₀ = c
    · subst c₀
      have hps : ps = [0, 1] := by
        change List.filter (fun k => decide (ActiveSpec.coordChain
          (.adjUp c τ₁ τ₂) k = some c)) [0, 1] = [0, 1]
        simp [ActiveSpec.coordChain]
      have hlen : ps.length = 2 := by rw [hps]; rfl
      have hj1_eq : j₁ = ⟨i₁.1 + 1, Nat.lt_of_succ_lt hi₁.2⟩ := Fin.ext hij₁
      have hj2_eq : j₂ = ⟨i₂.1 + 1, Nat.lt_of_succ_lt hi₂.2⟩ := Fin.ext hij₂
      subst hj1_eq hj2_eq
      let I₁ := (mkChainIntAdj (ctx.chain c) i₁ (by have := hi₁.1; omega)
        (by have := hi₁.2; omega) ox₁ oy₁ false
        (fun idx => pairChainPos ctx hp₁ c (idx.cast hlen.symm))
        (pairChainPos_eq ctx hp₁ c hps hlen 0 rfl hp11)
        (pairChainPos_eq ctx hp₁ c hps hlen 1 rfl hp12)).castK hlen
      let I₂ := (mkChainIntAdj (ctx.chain c) i₂ (by have := hi₂.1; omega)
        (by have := hi₂.2; omega) ox₂ oy₂ false
        (fun idx => pairChainPos ctx hp₂ c (idx.cast hlen.symm))
        (pairChainPos_eq ctx hp₂ c hps hlen 0 rfl hp21)
        (pairChainPos_eq ctx hp₂ c hps hlen 1 rfl hp22)).castK hlen
      refine ⟨I₁, I₂, rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun t => ?_,
        fun _ _ hb _ => ⟨(hbox_eq hp11 (hb.1 rfl)).1, (hbox_eq hp12 (hb.2 rfl)).2⟩,
        fun _ _ hb _ => ⟨(hbox_eq hp21 (hb.1 rfl)).1, (hbox_eq hp22 (hb.2 rfl)).2⟩⟩
      have hx := wordRankType_eq_iff.1 (htx₁.trans htx₂.symm)
      have hy := wordRankType_eq_iff.1 (hty₁.trans hty₂.symm)
      have hres := (ctx.chain c).ef_adj_slice (Nat.lt_of_succ_lt hi₁.2)
        (Nat.lt_of_succ_lt hi₂.2) hx hy
      dsimp only [I₁, I₂, ChainIntervals.castK, mkChainIntAdj, Bool.false_eq_true, ↓reduceIte]
      exact hres
    · exact hempty (by simp [ActiveSpec.coordChain, hc]) (by simp [ActiveSpec.coordChain, hc])
  | adjDown c₀ τ₁ τ₂ =>
    have ⟨i₁, j₁, ox₁, oy₁, hi₁, hj₁, hij₁, hp11, hp12, htx₁, hty₁⟩ := hp₁
    have ⟨i₂, j₂, ox₂, oy₂, hi₂, hj₂, hij₂, hp21, hp22, htx₂, hty₂⟩ := hp₂
    by_cases hc : c₀ = c
    · subst c₀
      have hps : ps = [0, 1] := by
        change List.filter (fun k => decide (ActiveSpec.coordChain
          (.adjDown c τ₁ τ₂) k = some c)) [0, 1] = [0, 1]
        simp [ActiveSpec.coordChain]
      have hlen : ps.length = 2 := by rw [hps]; rfl
      have hi1_eq : i₁ = ⟨j₁.1 + 1, Nat.lt_of_succ_lt hj₁.2⟩ := Fin.ext hij₁
      have hi2_eq : i₂ = ⟨j₂.1 + 1, Nat.lt_of_succ_lt hj₂.2⟩ := Fin.ext hij₂
      subst hi1_eq hi2_eq
      let I₁ := (mkChainIntAdj (ctx.chain c) j₁ (by have := hj₁.1; omega)
        (by have := hj₁.2; omega) oy₁ ox₁ true
        (fun idx => pairChainPos ctx hp₁ c (idx.cast hlen.symm))
        (pairChainPos_eq ctx hp₁ c hps hlen 0 rfl hp11)
        (pairChainPos_eq ctx hp₁ c hps hlen 1 rfl hp12)).castK hlen
      let I₂ := (mkChainIntAdj (ctx.chain c) j₂ (by have := hj₂.1; omega)
        (by have := hj₂.2; omega) oy₂ ox₂ true
        (fun idx => pairChainPos ctx hp₂ c (idx.cast hlen.symm))
        (pairChainPos_eq ctx hp₂ c hps hlen 0 rfl hp21)
        (pairChainPos_eq ctx hp₂ c hps hlen 1 rfl hp22)).castK hlen
      refine ⟨I₁, I₂, rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun t => ?_,
        fun _ _ hb _ => ⟨(hbox_eq hp12 (hb.2 rfl)).1, (hbox_eq hp11 (hb.1 rfl)).2⟩,
        fun _ _ hb _ => ⟨(hbox_eq hp22 (hb.2 rfl)).1, (hbox_eq hp21 (hb.1 rfl)).2⟩⟩
      have hy := wordRankType_eq_iff.1 (hty₁.trans hty₂.symm)
      have hx := wordRankType_eq_iff.1 (htx₁.trans htx₂.symm)
      have hswap := wordDuplicatorWins_comp_reindex (![1, 0] : Fin 2 → Fin 2)
        ((ctx.chain c).ef_adj_slice (Nat.lt_of_succ_lt hj₁.2) (Nat.lt_of_succ_lt hj₂.2) hy hx)
      have h1 : (![(ctx.chain c).adjOffL (Nat.lt_of_succ_lt hj₁.2) oy₁,
          (ctx.chain c).adjOffR (Nat.lt_of_succ_lt hj₁.2) ox₁] ∘ ![1, 0]) =
          ![(ctx.chain c).adjOffR (Nat.lt_of_succ_lt hj₁.2) ox₁,
            (ctx.chain c).adjOffL (Nat.lt_of_succ_lt hj₁.2) oy₁] := by
        funext j; fin_cases j <;> rfl
      have h2 : (![(ctx.chain c).adjOffL (Nat.lt_of_succ_lt hj₂.2) oy₂,
          (ctx.chain c).adjOffR (Nat.lt_of_succ_lt hj₂.2) ox₂] ∘ ![1, 0]) =
          ![(ctx.chain c).adjOffR (Nat.lt_of_succ_lt hj₂.2) ox₂,
            (ctx.chain c).adjOffL (Nat.lt_of_succ_lt hj₂.2) oy₂] := by
        funext j; fin_cases j <;> rfl
      rw [h1, h2] at hswap
      dsimp only [I₁, I₂, ChainIntervals.castK, mkChainIntAdj, ↓reduceIte]
      exact hswap
    · exact hempty (by simp [ActiveSpec.coordChain, hc]) (by simp [ActiveSpec.coordChain, hc])
  | extRight c₀ e τ =>
    obtain ⟨i₁, ox₁, hi₁, hp11, _, ht₁⟩ := hp₁
    obtain ⟨i₂, ox₂, hi₂, hp21, _, ht₂⟩ := hp₂
    by_cases hc : c₀ = c
    · subst c₀
      exact h1blk (k₀ := 0) (by
          change List.filter (fun k => decide (ActiveSpec.coordChain
            (.extRight c e τ) k = some c)) [0, 1] = [0]
          simp [ActiveSpec.coordChain])
        hi₁ hi₂ hp11 hp21 (ht₁.trans ht₂.symm)
        (fun _ _ hb => hbox_eq hp11 (hb.1 rfl)) (fun _ _ hb => hbox_eq hp21 (hb.1 rfl))
    · exact hempty (by simp [ActiveSpec.coordChain, hc]) (by simp [ActiveSpec.coordChain])
  | extLeft c₀ e τ =>
    obtain ⟨j₁, oy₁, hj₁, _, hp12, ht₁⟩ := hp₁
    obtain ⟨j₂, oy₂, hj₂, _, hp22, ht₂⟩ := hp₂
    by_cases hc : c₀ = c
    · subst c₀
      exact h1blk (k₀ := 1) (by
          change List.filter (fun k => decide (ActiveSpec.coordChain
            (.extLeft c e τ) k = some c)) [0, 1] = [1]
          simp [ActiveSpec.coordChain])
        hj₁ hj₂ hp12 hp22 (ht₁.trans ht₂.symm)
        (fun _ _ hb => hbox_eq hp12 (hb.2 rfl)) (fun _ _ hb => hbox_eq hp22 (hb.2 rfl))
    · exact hempty (by simp [ActiveSpec.coordChain]) (by simp [ActiveSpec.coordChain, hc])

/-- Any two realizations of the same `ActiveSpec α` at margin `≥ 2` are `q`-round EF equivalent
in `u` together with arbitrary fixed external positions `extra : Fin M → Fin u.length`. -/
theorem ActiveSpec.ef_equiv_with_ext {Γ : Type*} {u : List Γ} {q E M : ℕ}
    (ctx : MultiChainCtx u (q + 2)) (extPos : Fin E → Fin u.length)
    (hext : ∀ e, ctx.IsExtPos (extPos e))
    (extra : Fin M → Fin u.length) (hextra : ∀ m, ctx.IsExtPos (extra m))
    (α : ActiveSpec Γ q ctx.numChains E)
    {p₁ p₂ : Fin u.length × Fin u.length}
    (hp₁ : α.RealizesMargin ctx extPos 2 p₁) (hp₂ : α.RealizesMargin ctx extPos 2 p₂) :
    WordDuplicatorWins q u u
      (Fin.append ![p₁.1, p₁.2] extra) (Fin.append ![p₂.1, p₂.2] extra) := by
  let inCh : Fin (2 + M) → Option (Fin ctx.numChains) :=
    Fin.addCases α.coordChain (fun _ => none)
  refine ctx.ef_equiv (Fin.append ![p₁.1, p₁.2] extra) (Fin.append ![p₂.1, p₂.2] extra)
    inCh ?_ ?_ ?_ ?_
  · intro idx hnone
    refine Fin.addCases (fun k hnone => ?_) (fun m _ => ?_) idx hnone
    · rw [Fin.append_left, Fin.append_left]
      exact α.ext_coord_eq ctx extPos hext hp₁ hp₂ k (by simpa [inCh] using hnone)
    · simp only [Fin.append_right]; exact ⟨trivial, hextra m⟩
  · intro idx c hsome
    refine Fin.addCases (fun k hsome => ?_) (fun _ hsome => ?_) idx hsome
    · rw [Fin.append_left]; exact α.in_chain_coord ctx extPos hp₁ k c (by simpa [inCh] using hsome)
    · simp [inCh] at hsome
  · intro idx c hsome
    refine Fin.addCases (fun k hsome => ?_) (fun _ hsome => ?_) idx hsome
    · rw [Fin.append_left]; exact α.in_chain_coord ctx extPos hp₂ k c (by simpa [inCh] using hsome)
    · simp [inCh] at hsome
  · intro c
    obtain ⟨I₁, I₂, hd, hks, hloc, hwin, _, _⟩ := α.chain_intervals_match ctx extPos hp₁ hp₂ c
    have hch := I₁.ef_equiv (by omega) I₂ hd hks hloc hwin
    let ps2 := (List.finRange 2).filter fun k => decide (α.coordChain k = some c)
    let psFull := (List.finRange (2 + M)).filter fun idx => decide (inCh idx = some c)
    have hps_eq : psFull = ps2.map (Fin.castAdd M) := by
      have hfr : List.finRange (2 + M) =
          (List.finRange 2).map (Fin.castAdd M) ++ (List.finRange M).map (Fin.natAdd 2) := by
        refine List.ext_getElem ?_ fun i hi1 hi2 => ?_
        · simp
        · simp only [List.getElem_finRange]
          by_cases hlt : i < 2
          · rw [List.getElem_append_left (by simp; omega), List.getElem_map,
              List.getElem_finRange]; rfl
          · rw [List.getElem_append_right (by simp; omega), List.getElem_map,
              List.getElem_finRange]
            exact Fin.ext (by simp; omega)
      dsimp only [psFull, ps2]
      rw [hfr, List.filter_append, List.filter_map, List.filter_map]
      have hnil : List.filter ((fun idx => decide (inCh idx = some c)) ∘ Fin.natAdd 2)
          (List.finRange M) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x _; simp [inCh]
      rw [hnil, List.map_nil, List.append_nil]
      rfl
    have hlen : psFull.length = ps2.length := by rw [hps_eq, List.length_map]
    let ρ : Fin psFull.length → Fin ps2.length := fun j => j.cast hlen
    have hre := wordDuplicatorWins_comp_reindex ρ hch
    have hside : ∀ {p : Fin u.length × Fin u.length} (hp : α.RealizesMargin ctx extPos 2 p)
        (j : Fin psFull.length),
        (pairChainPos ctx hp c (ρ j)).1 =
          ((Fin.append ![p.1, p.2] extra) (psFull[j.1]'j.2)).1 - (ctx.chain c).bdry 0 := by
      intro p hp j
      have hget : psFull[j.1]'j.2 = Fin.castAdd M (ps2[j.1]'(by rw [← hlen]; exact j.2)) := by
        have := List.getElem_of_eq hps_eq j.2; simpa [List.getElem_map] using this
      rw [hget, Fin.append_left]; rfl
    convert hre using 1 <;> (funext j; apply Fin.ext; exact (hside _ j).symm)

/-- Membership in `I.dom u` is constant across all realizations of `α` at margin `≥ 2`. -/
theorem ActiveSpec.mem_dom_iff {Γ Ω : Type*} [Finite Γ] [Fintype Ω]
    (I : TwoDimFOInterp Γ Ω) {u : List Γ} {E : ℕ}
    (ctx : MultiChainCtx u (I.qRank + 2)) (extPos : Fin E → Fin u.length)
    (hext : ∀ e, ctx.IsExtPos (extPos e))
    (α : ActiveSpec Γ I.qRank ctx.numChains E)
    {p₁ p₂ : Fin u.length × Fin u.length}
    (hp₁ : α.RealizesMargin ctx extPos 2 p₁) (hp₂ : α.RealizesMargin ctx extPos 2 p₂) :
    p₁ ∈ I.dom u ↔ p₂ ∈ I.dom u := by
  have hef := α.ef_equiv_with_ext ctx extPos hext Fin.elim0 (fun m => m.elim0) hp₁ hp₂
  have h1 : ∀ p : Fin u.length × Fin u.length,
      Fin.append ![p.1, p.2] (Fin.elim0 : Fin 0 → Fin u.length) = ![p.1, p.2] :=
    fun _ => funext fun i => by fin_cases i <;> rfl
  rw [h1 p₁, h1 p₂] at hef; exact I.mem_dom_iff_of_ef (le_refl _) hef

/-- Interval membership `I.inInterval` is constant across all realizations of `α` at margin `≥ 2`
whenever active endpoints `lo, hi` lie outside all chains. -/
theorem ActiveSpec.inInterval_iff {Γ Ω : Type*} [Finite Γ] [Fintype Ω]
    (I : TwoDimFOInterp Γ Ω) {u : List Γ} {E : ℕ}
    (ctx : MultiChainCtx u (I.qRank + 2)) (extPos : Fin E → Fin u.length)
    (hext : ∀ e, ctx.IsExtPos (extPos e))
    (loStrict hiStrict hasLo hasHi : Bool) (lo hi : Fin u.length × Fin u.length)
    (hlo : hasLo = true → ctx.IsExtPos lo.1 ∧ ctx.IsExtPos lo.2)
    (hhi : hasHi = true → ctx.IsExtPos hi.1 ∧ ctx.IsExtPos hi.2)
    (α : ActiveSpec Γ I.qRank ctx.numChains E)
    {p₁ p₂ : Fin u.length × Fin u.length}
    (hp₁ : α.RealizesMargin ctx extPos 2 p₁) (hp₂ : α.RealizesMargin ctx extPos 2 p₂) :
    I.inInterval u loStrict hiStrict hasLo hasHi lo hi p₁ ↔
      I.inInterval u loStrict hiStrict hasLo hasHi lo hi p₂ := by
  refine and_congr (imp_congr_right fun hL => ?_) (imp_congr_right fun hH => ?_)
  · have hlo' := hlo hL
    have hef := α.ef_equiv_with_ext ctx extPos hext ![lo.1, lo.2]
      (fun m => by fin_cases m <;> [exact hlo'.1; exact hlo'.2]) hp₁ hp₂
    have hre := wordDuplicatorWins_comp_reindex (![2, 3, 0, 1] : Fin 4 → Fin 4) hef
    have h1 : ∀ p : Fin u.length × Fin u.length,
        (Fin.append ![p.1, p.2] ![lo.1, lo.2] ∘ ![2, 3, 0, 1]) = ![lo.1, lo.2, p.1, p.2] :=
      fun _ => funext fun i => by fin_cases i <;> rfl
    rw [h1 p₁, h1 p₂] at hre
    cases loStrict <;> [exact I.relLe_iff_of_ef (le_refl _) hre;
      exact I.relLt_iff_of_ef (le_refl _) hre]
  · have hhi' := hhi hH
    have hef := α.ef_equiv_with_ext ctx extPos hext ![hi.1, hi.2]
      (fun m => by fin_cases m <;> [exact hhi'.1; exact hhi'.2]) hp₁ hp₂
    have h1 : ∀ p : Fin u.length × Fin u.length,
        Fin.append ![p.1, p.2] ![hi.1, hi.2] = ![p.1, p.2, hi.1, hi.2] :=
      fun _ => funext fun i => by fin_cases i <;> rfl
    rw [h1 p₁, h1 p₂] at hef
    cases hiStrict <;> [exact I.relLe_iff_of_ef (le_refl _) hef;
      exact I.relLt_iff_of_ef (le_refl _) hef]

/-! ## Unified separated 4-pebble EF glueing for two `ActiveSpec`s -/

private theorem chainIntervals_append_ef {Γ : Type*} {u : List Γ} {q n : ℕ} (hqn : q ≤ n)
    {ch : HomogChain u n} {K₁ K₂ : ℕ}
    {A₁ B₁ : Fin K₁ → Fin ch.word.length} {A₂ B₂ : Fin K₂ → Fin ch.word.length}
    (I₁ : ChainIntervals ch K₁ A₁) (I₂ : ChainIntervals ch K₁ B₁)
    (J₁ : ChainIntervals ch K₂ A₂) (J₂ : ChainIntervals ch K₂ B₂)
    (hsep1 : ∀ t₁ t₂, I₁.e t₁ + 2 ≤ J₁.s t₂) (hsep2 : ∀ t₁ t₂, I₂.e t₁ + 2 ≤ J₂.s t₂)
    (hdI : I₁.d = I₂.d) (hdJ : J₁.d = J₂.d)
    (hksI : ∀ t, I₁.ks t = I₂.ks (t.cast hdI)) (hksJ : ∀ t, J₁.ks t = J₂.ks (t.cast hdJ))
    (hlocI : ∀ p, (I₁.loc p).1.1 = (I₂.loc p).1.1 ∧ (I₁.loc p).2.1 = (I₂.loc p).2.1)
    (hlocJ : ∀ p, (J₁.loc p).1.1 = (J₂.loc p).1.1 ∧ (J₁.loc p).2.1 = (J₂.loc p).2.1)
    (hwinI : ∀ t : Fin I₁.d,
      WordDuplicatorWins q
        (ch.slice (I₁.s t) (I₁.e t + 1) (by have := I₁.le t; have := I₁.hi t; omega)
          (by have := I₁.hi t; omega))
        (ch.slice (I₂.s (t.cast hdI)) (I₂.e (t.cast hdI) + 1)
          (by have := I₂.le (t.cast hdI); have := I₂.hi (t.cast hdI); omega)
          (by have := I₂.hi (t.cast hdI); omega))
        (I₁.as t) (fun j => I₂.as (t.cast hdI) (j.cast (hksI t))))
    (hwinJ : ∀ t : Fin J₁.d,
      WordDuplicatorWins q
        (ch.slice (J₁.s t) (J₁.e t + 1) (by have := J₁.le t; have := J₁.hi t; omega)
          (by have := J₁.hi t; omega))
        (ch.slice (J₂.s (t.cast hdJ)) (J₂.e (t.cast hdJ) + 1)
          (by have := J₂.le (t.cast hdJ); have := J₂.hi (t.cast hdJ); omega)
          (by have := J₂.hi (t.cast hdJ); omega))
        (J₁.as t) (fun j => J₂.as (t.cast hdJ) (j.cast (hksJ t)))) :
    WordDuplicatorWins q ch.word ch.word (Fin.append A₁ A₂) (Fin.append B₁ B₂) := by
  let M₁ := I₁.append J₁ hsep1
  let M₂ := I₂.append J₂ hsep2
  have hd : I₁.d + J₁.d = I₂.d + J₂.d := congrArg₂ (· + ·) hdI hdJ
  have hks : ∀ t : Fin (I₁.d + J₁.d), M₁.ks t = M₂.ks (t.cast hd) := fun t => by
    change Fin.append I₁.ks J₁.ks t = Fin.append I₂.ks J₂.ks (t.cast hd)
    by_cases hlt : t.1 < I₁.d
    · let t₁ : Fin I₁.d := ⟨t.1, hlt⟩
      have h1 : t = Fin.castAdd J₁.d t₁ := Fin.ext rfl
      have h2 : t.cast hd = Fin.castAdd J₂.d (t₁.cast hdI) := Fin.ext rfl
      rw [h2]; conv_lhs => rw [h1]
      rw [Fin.append_left, Fin.append_left]; exact hksI t₁
    · let t₂ : Fin J₁.d := ⟨t.1 - I₁.d, by omega⟩
      have h1 : t = Fin.natAdd I₁.d t₂ := Fin.ext (by simp [t₂]; omega)
      have h2 : t.cast hd = Fin.natAdd I₂.d (t₂.cast hdJ) := Fin.ext (by simp [t₂]; omega)
      rw [h2]; conv_lhs => rw [h1]
      rw [Fin.append_right, Fin.append_right]; exact hksJ t₂
  refine M₁.ef_equiv hqn M₂ hd hks ?_ ?_
  · intro p
    refine Fin.addCases (fun p₁ => ?_) (fun p₂ => ?_) p
    · dsimp only [M₁, M₂, ChainIntervals.append, appendLoc]
      rw [Fin.addCases_left, Fin.addCases_left]
      exact hlocI p₁
    · rcases hlocJ p₂ with ⟨h1, h2⟩
      dsimp only [M₁, M₂, ChainIntervals.append, appendLoc]
      rw [Fin.addCases_right, Fin.addCases_right]
      simp only [Fin.val_natAdd, Fin.val_cast]
      exact ⟨by omega, h2⟩
  · intro t
    change Fin (I₁.d + J₁.d) at t
    by_cases hlt : t.1 < I₁.d
    · let t₁ : Fin I₁.d := ⟨t.1, hlt⟩
      have h1 : t = Fin.castAdd J₁.d t₁ := Fin.ext rfl
      have h2 : t.cast hd = Fin.castAdd J₂.d (t₁.cast hdI) := Fin.ext rfl
      have hsl1 : ch.slice (M₁.s t) (M₁.e t + 1) (by have := M₁.le t; have := M₁.hi t; omega)
          (by have := M₁.hi t; omega) =
          ch.slice (I₁.s t₁) (I₁.e t₁ + 1) (by have := I₁.le t₁; have := I₁.hi t₁; omega)
          (by have := I₁.hi t₁; omega) := by
        simp only [HomogChain.slice_eq, M₁, ChainIntervals.append, h1, Fin.append_left]
      have hsl2 : ch.slice (M₂.s (t.cast hd)) (M₂.e (t.cast hd) + 1)
          (by have := M₂.le (t.cast hd); have := M₂.hi (t.cast hd); omega)
          (by have := M₂.hi (t.cast hd); omega) =
          ch.slice (I₂.s (t₁.cast hdI)) (I₂.e (t₁.cast hdI) + 1)
          (by have := I₂.le (t₁.cast hdI); have := I₂.hi (t₁.cast hdI); omega)
          (by have := I₂.hi (t₁.cast hdI); omega) := by
        simp only [HomogChain.slice_eq, M₂, ChainIntervals.append, h2, Fin.append_left]
      have hkt : M₁.ks t = I₁.ks t₁ := by
        simp only [M₁, ChainIntervals.append, h1, Fin.append_left]
      have ha : (fun j : Fin (M₁.ks t) => (M₁.as t j).cast (congrArg List.length hsl1)) =
          I₁.as t₁ ∘ (fun j => j.cast hkt) := by
        funext j; apply Fin.ext
        simp only [M₁, ChainIntervals.append, hlt, ↓reduceDIte, t₁]
        exact congrArg (fun x => (I₁.as ⟨t.1, hlt⟩ x).1) (Fin.ext rfl)
      have hb : (fun j : Fin (M₁.ks t) =>
          (M₂.as (t.cast hd) (j.cast (hks t))).cast (congrArg List.length hsl2)) =
          (fun j' => I₂.as (t₁.cast hdI) (j'.cast (hksI t₁))) ∘ (fun j => j.cast hkt) := by
        funext j; apply Fin.ext
        have hlt2 : t.1 < I₂.d := by omega
        simp only [M₂, ChainIntervals.append, Fin.val_cast, hlt2, ↓reduceDIte, Function.comp_apply,
          t₁]
        exact congrArg (fun x => (I₂.as ⟨t.1, hlt2⟩ x).1) (Fin.ext rfl)
      have hL := WordDuplicatorWins.of_eq hsl1 q (M₁.as t)
      have hR := WordDuplicatorWins.of_eq hsl2 q (fun j => M₂.as (t.cast hd) (j.cast (hks t)))
      rw [ha] at hL; rw [hb] at hR
      exact (hL.trans (wordDuplicatorWins_comp_reindex _ (hwinI t₁))).trans hR.symm
    · let t₂ : Fin J₁.d := ⟨t.1 - I₁.d, by omega⟩
      have h1 : t = Fin.natAdd I₁.d t₂ := Fin.ext (by simp [t₂]; omega)
      have h2 : t.cast hd = Fin.natAdd I₂.d (t₂.cast hdJ) := Fin.ext (by simp [t₂]; omega)
      have hsl1 : ch.slice (M₁.s t) (M₁.e t + 1) (by have := M₁.le t; have := M₁.hi t; omega)
          (by have := M₁.hi t; omega) =
          ch.slice (J₁.s t₂) (J₁.e t₂ + 1) (by have := J₁.le t₂; have := J₁.hi t₂; omega)
          (by have := J₁.hi t₂; omega) := by
        simp only [HomogChain.slice_eq, M₁, ChainIntervals.append, h1, Fin.append_right]
      have hsl2 : ch.slice (M₂.s (t.cast hd)) (M₂.e (t.cast hd) + 1)
          (by have := M₂.le (t.cast hd); have := M₂.hi (t.cast hd); omega)
          (by have := M₂.hi (t.cast hd); omega) =
          ch.slice (J₂.s (t₂.cast hdJ)) (J₂.e (t₂.cast hdJ) + 1)
          (by have := J₂.le (t₂.cast hdJ); have := J₂.hi (t₂.cast hdJ); omega)
          (by have := J₂.hi (t₂.cast hdJ); omega) := by
        simp only [HomogChain.slice_eq, M₂, ChainIntervals.append, h2, Fin.append_right]
      have hkt : M₁.ks t = J₁.ks t₂ := by
        simp only [M₁, ChainIntervals.append, h1, Fin.append_right]
      have ha : (fun j : Fin (M₁.ks t) => (M₁.as t j).cast (congrArg List.length hsl1)) =
          J₁.as t₂ ∘ (fun j => j.cast hkt) := by
        funext j; apply Fin.ext
        simp only [M₁, ChainIntervals.append, hlt, ↓reduceDIte, t₂]
        exact congrArg (fun x => (J₁.as ⟨t.1 - I₁.d, _⟩ x).1) (Fin.ext rfl)
      have hb : (fun j : Fin (M₁.ks t) =>
          (M₂.as (t.cast hd) (j.cast (hks t))).cast (congrArg List.length hsl2)) =
          (fun j' => J₂.as (t₂.cast hdJ) (j'.cast (hksJ t₂))) ∘ (fun j => j.cast hkt) := by
        funext j; apply Fin.ext
        have hlt2 : ¬ (t.1 < I₂.d) := by omega
        simp only [M₂, ChainIntervals.append, Fin.val_cast, hlt2, ↓reduceDIte, Function.comp_apply]
        have hidx : (⟨t.1 - I₂.d, by omega⟩ : Fin J₂.d) = t₂.cast hdJ :=
          Fin.ext (by simp [t₂]; omega)
        have hdep : ∀ (a b : Fin J₂.d) (h : a = b) (j₁ : Fin (J₂.ks a)) (j₂ : Fin (J₂.ks b)),
            j₁.1 = j₂.1 → (J₂.as a j₁).1 = (J₂.as b j₂).1 := by
          rintro a _ rfl j₁ j₂ hj; rw [Fin.ext hj]
        exact hdep _ _ hidx _ _ rfl
      have hL := WordDuplicatorWins.of_eq hsl1 q (M₁.as t)
      have hR := WordDuplicatorWins.of_eq hsl2 q (fun j => M₂.as (t.cast hd) (j.cast (hks t)))
      rw [ha] at hL; rw [hb] at hR
      exact (hL.trans (wordDuplicatorWins_comp_reindex _ (hwinJ t₂))).trans hR.symm

/-- **Unified Separated 4-Pebble EF Glueing**: if `(p₁, q₁)` and `(p₂, q₂)` realize `(α, β)` at
margin `≥ 2` and on every shared chain `c` their boxes are 2-spaced in the same relative order,
then `![p₁.1, p₁.2, q₁.1, q₁.2]` and `![p₂.1, p₂.2, q₂.1, q₂.2]` are `q`-round EF equivalent. -/
theorem ActiveSpec.ef_equiv_pair_sep {Γ : Type*} {u : List Γ} {q E : ℕ}
    (ctx : MultiChainCtx u (q + 2)) (extPos : Fin E → Fin u.length)
    (hext : ∀ e, ctx.IsExtPos (extPos e))
    {α β : ActiveSpec Γ q ctx.numChains E}
    {p₁ p₂ q₁ q₂ : Fin u.length × Fin u.length}
    (hp₁ : α.RealizesMargin ctx extPos 2 p₁) (hp₂ : α.RealizesMargin ctx extPos 2 p₂)
    (hq₁ : β.RealizesMargin ctx extPos 2 q₁) (hq₂ : β.RealizesMargin ctx extPos 2 q₂)
    (hsep : ∀ c : Fin ctx.numChains, α.usesChain c → β.usesChain c →
      (∃ lo₁ hi₁ lo₂ hi₂ lo₁' hi₁' lo₂' hi₂',
        α.InChainBox ctx p₁ c lo₁ hi₁ ∧ β.InChainBox ctx q₁ c lo₂ hi₂ ∧ hi₁ + 2 ≤ lo₂ ∧
        α.InChainBox ctx p₂ c lo₁' hi₁' ∧ β.InChainBox ctx q₂ c lo₂' hi₂' ∧ hi₁' + 2 ≤ lo₂') ∨
      (∃ lo₁ hi₁ lo₂ hi₂ lo₁' hi₁' lo₂' hi₂',
        α.InChainBox ctx p₁ c lo₁ hi₁ ∧ β.InChainBox ctx q₁ c lo₂ hi₂ ∧ hi₂ + 2 ≤ lo₁ ∧
        α.InChainBox ctx p₂ c lo₁' hi₁' ∧ β.InChainBox ctx q₂ c lo₂' hi₂' ∧ hi₂' + 2 ≤ lo₁')) :
    WordDuplicatorWins q u u ![p₁.1, p₁.2, q₁.1, q₁.2] ![p₂.1, p₂.2, q₂.1, q₂.2] := by
  let inCh : Fin (2 + 2) → Option (Fin ctx.numChains) := Fin.append α.coordChain β.coordChain
  have h4A : (![p₁.1, p₁.2, q₁.1, q₁.2] : Fin 4 → Fin u.length) =
      Fin.append ![p₁.1, p₁.2] ![q₁.1, q₁.2] := by
    funext i; fin_cases i <;> rfl
  have h4B : (![p₂.1, p₂.2, q₂.1, q₂.2] : Fin 4 → Fin u.length) =
      Fin.append ![p₂.1, p₂.2] ![q₂.1, q₂.2] := by
    funext i; fin_cases i <;> rfl
  rw [h4A, h4B]
  refine ctx.ef_equiv _ _ inCh ?_ ?_ ?_ ?_
  · intro idx hnone
    refine Fin.addCases (m := 2) (n := 2) (fun k hnone => ?_) (fun k hnone => ?_) idx hnone
    · rw [Fin.append_left, Fin.append_left]
      exact α.ext_coord_eq ctx extPos hext hp₁ hp₂ k
        (by simp only [inCh, Fin.append_left] at hnone; exact hnone)
    · rw [Fin.append_right, Fin.append_right]
      exact β.ext_coord_eq ctx extPos hext hq₁ hq₂ k
        (by simp only [inCh, Fin.append_right] at hnone; exact hnone)
  · intro idx c hsome
    refine Fin.addCases (m := 2) (n := 2) (fun k hsome => ?_) (fun k hsome => ?_) idx hsome
    · rw [Fin.append_left]
      exact α.in_chain_coord ctx extPos hp₁ k c
        (by simp only [inCh, Fin.append_left] at hsome; exact hsome)
    · rw [Fin.append_right]
      exact β.in_chain_coord ctx extPos hq₁ k c
        (by simp only [inCh, Fin.append_right] at hsome; exact hsome)
  · intro idx c hsome
    refine Fin.addCases (m := 2) (n := 2) (fun k hsome => ?_) (fun k hsome => ?_) idx hsome
    · rw [Fin.append_left]
      exact α.in_chain_coord ctx extPos hp₂ k c
        (by simp only [inCh, Fin.append_left] at hsome; exact hsome)
    · rw [Fin.append_right]
      exact β.in_chain_coord ctx extPos hq₂ k c
        (by simp only [inCh, Fin.append_right] at hsome; exact hsome)
  · intro c
    obtain ⟨I₁, I₂, hdI, hksI, hlocI, hwinI, hboxI₁, hboxI₂⟩ :=
      α.chain_intervals_match ctx extPos hp₁ hp₂ c
    obtain ⟨J₁, J₂, hdJ, hksJ, hlocJ, hwinJ, hboxJ₁, hboxJ₂⟩ :=
      β.chain_intervals_match ctx extPos hq₁ hq₂ c
    let psα := (List.finRange 2).filter fun k => decide (α.coordChain k = some c)
    let psβ := (List.finRange 2).filter fun k => decide (β.coordChain k = some c)
    let psFull := (List.finRange 4).filter fun idx => decide (inCh idx = some c)
    have hps_eq : psFull = psα.map (Fin.castAdd 2) ++ psβ.map (Fin.natAdd 2) := by
      have hfr : List.finRange 4 =
          (List.finRange 2).map (Fin.castAdd 2) ++ (List.finRange 2).map (Fin.natAdd 2) := by
        decide
      dsimp only [psFull, psα, psβ]
      rw [hfr, List.filter_append, List.filter_map, List.filter_map]; rfl
    have hlen : psFull.length = psα.length + psβ.length := by
      rw [hps_eq, List.length_append, List.length_map, List.length_map]
    have hre_side : ∀ {p q : Fin u.length × Fin u.length}
        (hp : α.RealizesMargin ctx extPos 2 p) (hq : β.RealizesMargin ctx extPos 2 q)
        (j : Fin psFull.length),
        (Fin.append (pairChainPos ctx hp c) (pairChainPos ctx hq c) (j.cast hlen)).1 =
          ((Fin.append ![p.1, p.2] ![q.1, q.2]) (psFull[j.1]'j.2)).1 - (ctx.chain c).bdry 0 := by
      intro p q hp hq j
      have hget := List.getElem_of_eq hps_eq j.2
      by_cases hlt : j.1 < psα.length
      · have hj : j.cast hlen = Fin.castAdd psβ.length ⟨j.1, hlt⟩ := Fin.ext rfl
        rw [hj, Fin.append_left]
        have h1 : psFull[j.1]'j.2 = Fin.castAdd 2 (psα[j.1]'hlt) := by
          rw [hget, List.getElem_append_left (by simp [hlt]), List.getElem_map]
        rw [h1, Fin.append_left]; rfl
      · have hlt2 : j.1 - psα.length < psβ.length := by omega
        have hj : j.cast hlen = Fin.natAdd psα.length ⟨j.1 - psα.length, hlt2⟩ :=
          Fin.ext (by simp; omega)
        rw [hj, Fin.append_right]
        have h1 : psFull[j.1]'j.2 = Fin.natAdd 2 (psβ[j.1 - psα.length]'hlt2) := by
          rw [hget, List.getElem_append_right (by simp; omega), List.getElem_map]; simp
        rw [h1, Fin.append_right]; rfl
    suffices happ : WordDuplicatorWins q (ctx.chain c).word (ctx.chain c).word
        (Fin.append (pairChainPos ctx hp₁ c) (pairChainPos ctx hq₁ c))
        (Fin.append (pairChainPos ctx hp₂ c) (pairChainPos ctx hq₂ c)) by
      have hre := wordDuplicatorWins_comp_reindex (fun j : Fin psFull.length => j.cast hlen) happ
      convert hre using 1 <;> (funext j; exact Fin.ext (hre_side _ _ j).symm)
    by_cases huseα : α.usesChain c
    · by_cases huseβ : β.usesChain c
      · rcases hsep c huseα huseβ with
          ⟨lo₁, hi₁, lo₂, hi₂, lo₁', hi₁', lo₂', hi₂', hb1, hb2, hg1, hb1', hb2', hg2⟩ |
          ⟨lo₁, hi₁, lo₂, hi₂, lo₁', hi₁', lo₂', hi₂', hb1, hb2, hg1, hb1', hb2', hg2⟩
        · exact chainIntervals_append_ef (by omega) I₁ I₂ J₁ J₂
            (fun t₁ t₂ => by have := hboxI₁ _ _ hb1 t₁; have := hboxJ₁ _ _ hb2 t₂; omega)
            (fun t₁ t₂ => by have := hboxI₂ _ _ hb1' t₁; have := hboxJ₂ _ _ hb2' t₂; omega)
            hdI hdJ hksI hksJ hlocI hlocJ hwinI hwinJ
        · have hrev := chainIntervals_append_ef (by omega) J₁ J₂ I₁ I₂
            (fun t₁ t₂ => by have := hboxJ₁ _ _ hb2 t₁; have := hboxI₁ _ _ hb1 t₂; omega)
            (fun t₁ t₂ => by have := hboxJ₂ _ _ hb2' t₁; have := hboxI₂ _ _ hb1' t₂; omega)
            hdJ hdI hksJ hksI hlocJ hlocI hwinJ hwinI
          let sw : Fin (psα.length + psβ.length) → Fin (psβ.length + psα.length) :=
            Fin.append (Fin.natAdd psβ.length) (Fin.castAdd psα.length)
          have h1 : Fin.append (pairChainPos ctx hp₁ c) (pairChainPos ctx hq₁ c) =
              Fin.append (pairChainPos ctx hq₁ c) (pairChainPos ctx hp₁ c) ∘ sw := by
            funext i; refine Fin.addCases (fun a => ?_) (fun b => ?_) i
            · simp only [Function.comp_apply, sw, psα, psβ, Fin.append_left, Fin.append_right]
            · simp only [Function.comp_apply, sw, psα, psβ, Fin.append_right, Fin.append_left]
          have h2 : Fin.append (pairChainPos ctx hp₂ c) (pairChainPos ctx hq₂ c) =
              Fin.append (pairChainPos ctx hq₂ c) (pairChainPos ctx hp₂ c) ∘ sw := by
            funext i; refine Fin.addCases (fun a => ?_) (fun b => ?_) i
            · simp only [Function.comp_apply, sw, psα, psβ, Fin.append_left, Fin.append_right]
            · simp only [Function.comp_apply, sw, psα, psβ, Fin.append_right, Fin.append_left]
          rw [h1, h2]; exact wordDuplicatorWins_comp_reindex sw hrev
      · have hJ0 : J₁.d = 0 := by
          by_contra hne
          have hbox0 : β.InChainBox ctx q₁ c 1 0 :=
            ⟨fun h => absurd (Or.inl h) huseβ, fun h => absurd (Or.inr h) huseβ⟩
          have := hboxJ₁ 1 0 hbox0 ⟨0, Nat.pos_of_ne_zero hne⟩
          have := J₁.le ⟨0, Nat.pos_of_ne_zero hne⟩; omega
        exact chainIntervals_append_ef (by omega) I₁ I₂ J₁ J₂
          (fun _ t₂ => by have := t₂.2; omega) (fun _ t₂ => by have := t₂.2; omega)
          hdI hdJ hksI hksJ hlocI hlocJ hwinI hwinJ
    · have hI0 : I₁.d = 0 := by
        by_contra hne
        have hbox0 : α.InChainBox ctx p₁ c 1 0 :=
          ⟨fun h => absurd (Or.inl h) huseα, fun h => absurd (Or.inr h) huseα⟩
        have := hboxI₁ 1 0 hbox0 ⟨0, Nat.pos_of_ne_zero hne⟩
        have := I₁.le ⟨0, Nat.pos_of_ne_zero hne⟩; omega
      exact chainIntervals_append_ef (by omega) I₁ I₂ J₁ J₂
        (fun t₁ _ => by have := t₁.2; omega) (fun t₁ _ => by have := t₁.2; omega)
        hdI hdJ hksI hksJ hlocI hlocJ hwinI hwinJ

end Papers.arxiv_2301_09234
