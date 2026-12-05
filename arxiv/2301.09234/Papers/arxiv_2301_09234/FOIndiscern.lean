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

public import Papers.arxiv_2301_09234.PebbleComb
public import Papers.arxiv_2301_09234.OrderBands
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
# Homogeneous Chain Indiscernibility and Multi-Chain EF Glueing

This module proves the Ehrenfeucht–Fraïssé indiscernibility and multi-chain glueing theorems on
homogeneous idempotent chains produced by Colcombet's Ramseyan split, forming the EF foundation for
Theorem `thm:interp-polyreg` (Bojańczyk–Kiefer–Lhote 2019, `main.tex` Section 5.1).

## Main definitions

* `Papers.arxiv_2301_09234.TwoDimFOInterp.qRank`: maximum quantifier rank of `I.letter c` and
  `I.le`.
* `Papers.arxiv_2301_09234.TwoDimFOInterp.inInterval`: interval membership predicate parameterized
  by `(loStrict, hiStrict, hasLo, hasHi)` and optional endpoints `lo, hi`.
* `Papers.arxiv_2301_09234.DomElem`, `domElemLinearOrder`: domain pairs of `I` equipped with the
  linear order induced by `I.le`.
* `Papers.arxiv_2301_09234.HomogChain`: contiguous chain of nonempty word blocks sharing an
  idempotent class in `(wordCon Γ n).Quotient`.
* `Papers.arxiv_2301_09234.MultiChainCtx`: disjoint left-to-right ordered family of homogeneous
  chains inside a word `u`.

## Main results

* `Papers.arxiv_2301_09234.wordDuplicatorWins_comp_reindex`: pebble reindexing preserves
  `WordDuplicatorWins`.
* `Papers.arxiv_2301_09234.homogChain_of_colcombetFull`: interior `L`-blocks of an `(L+1)`-block
  under `colcombetFull` form a `HomogChain`.
* `Papers.arxiv_2301_09234.HomogChain.ef_equiv_intervals`: single-chain 2-spaced interval EF
  glueing.
* `Papers.arxiv_2301_09234.MultiChainCtx.ef_equiv`: multi-chain EF glueing with arbitrary fixed
  external pebbles.
* `Papers.arxiv_2301_09234.HomogChain.exists_of_rankType1`,
  `Papers.arxiv_2301_09234.HomogChain.exists_pair_of_ref`: 1-pebble and simultaneous 2-pebble
  canonical block representatives.
-/

public section

namespace Papers.arxiv_2301_09234

open FirstOrder FirstOrder.Language Cslib.Logic.WordMSO Cslib.Logic.FO
open scoped FirstOrder

/-! ## Pebble reindexing and `TwoDimFOInterp` EF invariance -/

/-- Reindexing pebbles along any map `ρ : Fin k' → Fin k` preserves `WordDuplicatorWins`. -/
theorem wordDuplicatorWins_comp_reindex {Γ : Type*} :
    ∀ {n k k' : ℕ} {u v : List Γ} {a : Fin k → Fin u.length} {b : Fin k → Fin v.length}
      (ρ : Fin k' → Fin k),
      WordDuplicatorWins n u v a b → WordDuplicatorWins n u v (a ∘ ρ) (b ∘ ρ)
  | 0, _, _, u, v, a, b, ρ, h => by
    rw [WordDuplicatorWins.zero_iff, wordStructure.partialIso_iff] at h ⊢
    exact ⟨fun i j => h.1 (ρ i) (ρ j), fun i => h.2 (ρ i)⟩
  | n + 1, k, k', u, v, a, b, ρ, h => by
    rw [WordDuplicatorWins.succ_iff] at h ⊢
    refine ⟨?_, fun c => ?_, fun d => ?_⟩
    · rw [wordStructure.partialIso_iff] at h ⊢
      exact ⟨fun i j => h.1.1 (ρ i) (ρ j), fun i => h.1.2 (ρ i)⟩
    · obtain ⟨d, hd⟩ := h.2.1 c
      refine ⟨d, ?_⟩
      let ρ' : Fin (k' + 1) → Fin (k + 1) :=
        Fin.lastCases (Fin.last k) (fun i => (ρ i).castSucc)
      have ha' : Fin.snoc (a ∘ ρ) c = (Fin.snoc a c) ∘ ρ' := by
        funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [ρ']
      have hb' : Fin.snoc (b ∘ ρ) d = (Fin.snoc b d) ∘ ρ' := by
        funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [ρ']
      rw [ha', hb']
      exact wordDuplicatorWins_comp_reindex ρ' hd
    · obtain ⟨c, hc⟩ := h.2.2 d
      refine ⟨c, ?_⟩
      let ρ' : Fin (k' + 1) → Fin (k + 1) :=
        Fin.lastCases (Fin.last k) (fun i => (ρ i).castSucc)
      have ha' : Fin.snoc (a ∘ ρ) c = (Fin.snoc a c) ∘ ρ' := by
        funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [ρ']
      have hb' : Fin.snoc (b ∘ ρ) d = (Fin.snoc b d) ∘ ρ' := by
        funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [ρ']
      rw [ha', hb']
      exact wordDuplicatorWins_comp_reindex ρ' hc

/-- Maximum quantifier rank of `I.letter c` (over all `c : Ω`) and `I.le`. -/
noncomputable def TwoDimFOInterp.qRank {Γ Ω : Type*} [Fintype Ω] (I : TwoDimFOInterp Γ Ω) : ℕ :=
  max (Finset.univ.sup fun c => quantifierRank (I.letter c)) (quantifierRank I.le)

/-- Canonical bijection `Fin 2 × Fin 2 ≃ Fin 4`. -/
@[expose] def fin2ProdEquivFin4 : Fin 2 × Fin 2 ≃ Fin 4 where
  toFun
    | (0, 0) => 0
    | (0, 1) => 1
    | (1, 0) => 2
    | (1, 1) => 3
  invFun
    | 0 => (0, 0)
    | 1 => (0, 1)
    | 2 => (1, 0)
    | 3 => (1, 1)
  left_inv := fun ⟨a, b⟩ => by fin_cases a <;> fin_cases b <;> rfl
  right_inv := fun i => by fin_cases i <;> rfl

theorem fin2ProdEquivFin4_zero_zero : fin2ProdEquivFin4 (0, 0) = 0 := rfl
theorem fin2ProdEquivFin4_zero_one : fin2ProdEquivFin4 (0, 1) = 1 := rfl
theorem fin2ProdEquivFin4_one_zero : fin2ProdEquivFin4 (1, 0) = 2 := rfl
theorem fin2ProdEquivFin4_one_one : fin2ProdEquivFin4 (1, 1) = 3 := rfl

/-- `WordDuplicatorWins` at rank `≥ I.qRank` preserves `I.relLetter`. -/
theorem TwoDimFOInterp.relLetter_iff_of_ef {Γ Ω : Type*} [Finite Γ] [Fintype Ω]
    (I : TwoDimFOInterp Γ Ω) {n : ℕ} (hn : I.qRank ≤ n) {u : List Γ}
    {p q : Fin u.length × Fin u.length}
    (hef : WordDuplicatorWins n u u ![p.1, p.2] ![q.1, q.2]) (c : Ω) :
    I.relLetter u c p ↔ I.relLetter u c q := by
  have _ : Finite (Σ l, (wordLanguage Γ).Relations l) := inferInstance
  let _ := wordStructure u
  have hdw := wordDuplicatorWins_iff.1 hef
  have hqr : quantifierRank (I.letter c) ≤ n :=
    le_trans (le_trans (Finset.le_sup (f := fun c => quantifierRank (I.letter c))
      (Finset.mem_univ c)) (le_max_left _ _)) hn
  have hiff := (duplicatorWins_iff_forall_formula.1 hdw) (I.letter c) hqr
  have hp : TwoDimFOInterp.pairAssign p = ![p.1, p.2] := by
    funext i; fin_cases i <;> simp
  have hq : TwoDimFOInterp.pairAssign q = ![q.1, q.2] := by
    funext i; fin_cases i <;> simp
  rw [TwoDimFOInterp.relLetter_iff, TwoDimFOInterp.relLetter_iff, hp, hq,
    wfSat_iff_realize, wfSat_iff_realize]
  exact hiff

/-- `WordDuplicatorWins` at rank `≥ I.qRank` preserves membership in `I.dom u`. -/
theorem TwoDimFOInterp.mem_dom_iff_of_ef {Γ Ω : Type*} [Finite Γ] [Fintype Ω]
    (I : TwoDimFOInterp Γ Ω) {n : ℕ} (hn : I.qRank ≤ n) {u : List Γ}
    {p q : Fin u.length × Fin u.length}
    (hef : WordDuplicatorWins n u u ![p.1, p.2] ![q.1, q.2]) :
    p ∈ I.dom u ↔ q ∈ I.dom u := by
  rw [TwoDimFOInterp.mem_dom_iff, TwoDimFOInterp.mem_dom_iff]
  exact exists_congr fun c => I.relLetter_iff_of_ef hn hef c

/-- `WordDuplicatorWins` at rank `≥ I.qRank` preserves `I.relLe`. -/
theorem TwoDimFOInterp.relLe_iff_of_ef {Γ Ω : Type*} [Finite Γ] [Fintype Ω]
    (I : TwoDimFOInterp Γ Ω) {n : ℕ} (hn : I.qRank ≤ n) {u : List Γ}
    {p₁ p₂ q₁ q₂ : Fin u.length × Fin u.length}
    (hef : WordDuplicatorWins n u u ![p₁.1, p₁.2, p₂.1, p₂.2] ![q₁.1, q₁.2, q₂.1, q₂.2]) :
    I.relLe u p₁ p₂ ↔ I.relLe u q₁ q₂ := by
  have _ : Finite (Σ l, (wordLanguage Γ).Relations l) := inferInstance
  let _ := wordStructure u
  have hdw := wordDuplicatorWins_iff.1 hef
  let φ : (wordLanguage Γ).Formula (Fin 4) := I.le.relabel fin2ProdEquivFin4
  have hqr : quantifierRank φ ≤ n := by
    rw [quantifierRank_formula_relabel]
    exact le_trans (le_max_right _ _) hn
  have hiff := (duplicatorWins_iff_forall_formula.1 hdw) φ hqr
  have hrel : ∀ (a b : Fin u.length × Fin u.length),
      @Formula.Realize _ _ (wordStructure u) _ φ ![a.1, a.2, b.1, b.2] ↔
        I.relLe u a b := by
    intro a b
    rw [TwoDimFOInterp.relLe_iff, wfSat_iff_realize]
    let _ := wordStructure u
    rw [Formula.realize_relabel]
    refine Iff.of_eq (congrArg (FirstOrder.Language.Formula.Realize I.le) ?_)
    funext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [fin2ProdEquivFin4]
  rw [← hrel p₁ p₂, ← hrel q₁ q₂]
  exact hiff

/-- Strict order `p <_I q` induced by `I.le`. -/
@[expose] def TwoDimFOInterp.relLt {Γ Ω : Type*} (I : TwoDimFOInterp Γ Ω) (u : List Γ)
    (p q : Fin u.length × Fin u.length) : Prop :=
  I.relLe u p q ∧ ¬ I.relLe u q p

/-- `WordDuplicatorWins` at rank `≥ I.qRank` preserves `I.relLt`. -/
theorem TwoDimFOInterp.relLt_iff_of_ef {Γ Ω : Type*} [Finite Γ] [Fintype Ω]
    (I : TwoDimFOInterp Γ Ω) {n : ℕ} (hn : I.qRank ≤ n) {u : List Γ}
    {p₁ p₂ q₁ q₂ : Fin u.length × Fin u.length}
    (hef : WordDuplicatorWins n u u ![p₁.1, p₁.2, p₂.1, p₂.2] ![q₁.1, q₁.2, q₂.1, q₂.2]) :
    I.relLt u p₁ p₂ ↔ I.relLt u q₁ q₂ := by
  have hswap : WordDuplicatorWins n u u ![p₂.1, p₂.2, p₁.1, p₁.2] ![q₂.1, q₂.2, q₁.1, q₁.2] := by
    let ρ : Fin 4 → Fin 4 := ![2, 3, 0, 1]
    have h1 : (![p₂.1, p₂.2, p₁.1, p₁.2] : Fin 4 → Fin u.length) =
        (![p₁.1, p₁.2, p₂.1, p₂.2] : Fin 4 → Fin u.length) ∘ ρ := by
      funext i; fin_cases i <;> rfl
    have h2 : (![q₂.1, q₂.2, q₁.1, q₁.2] : Fin 4 → Fin u.length) =
        (![q₁.1, q₁.2, q₂.1, q₂.2] : Fin 4 → Fin u.length) ∘ ρ := by
      funext i; fin_cases i <;> rfl
    rw [h1, h2]
    exact wordDuplicatorWins_comp_reindex ρ hef
  exact and_congr (I.relLe_iff_of_ef hn hef) (not_congr (I.relLe_iff_of_ef hn hswap))

/-- Interval membership predicate on `Fin u.length × Fin u.length` parameterized by boundary flags
`(loStrict, hiStrict, hasLo, hasHi)` and endpoints `lo, hi`. -/
@[expose] def TwoDimFOInterp.inInterval {Γ Ω : Type*} (I : TwoDimFOInterp Γ Ω) (u : List Γ)
    (loStrict hiStrict hasLo hasHi : Bool) (lo hi p : Fin u.length × Fin u.length) : Prop :=
  (hasLo = true → if loStrict then I.relLt u lo p else I.relLe u lo p) ∧
  (hasHi = true → if hiStrict then I.relLt u p hi else I.relLe u p hi)

/-- `WordDuplicatorWins` at rank `≥ I.qRank` with `lo, hi` fixed preserves `inInterval`. -/
theorem TwoDimFOInterp.inInterval_iff_of_ef {Γ Ω : Type*} [Finite Γ] [Fintype Ω]
    (I : TwoDimFOInterp Γ Ω) {n : ℕ} (hn : I.qRank ≤ n) {u : List Γ}
    (loStrict hiStrict hasLo hasHi : Bool) {lo hi p q : Fin u.length × Fin u.length}
    (hef : WordDuplicatorWins n u u
      ![p.1, p.2, lo.1, lo.2, hi.1, hi.2] ![q.1, q.2, lo.1, lo.2, hi.1, hi.2]) :
    I.inInterval u loStrict hiStrict hasLo hasHi lo hi p ↔
      I.inInterval u loStrict hiStrict hasLo hasHi lo hi q := by
  have hlo : WordDuplicatorWins n u u ![lo.1, lo.2, p.1, p.2] ![lo.1, lo.2, q.1, q.2] := by
    let ρ : Fin 4 → Fin 6 := ![2, 3, 0, 1]
    have h1 : (![lo.1, lo.2, p.1, p.2] : Fin 4 → Fin u.length) =
        (![p.1, p.2, lo.1, lo.2, hi.1, hi.2] : Fin 6 → Fin u.length) ∘ ρ := by
      funext i; fin_cases i <;> rfl
    have h2 : (![lo.1, lo.2, q.1, q.2] : Fin 4 → Fin u.length) =
        (![q.1, q.2, lo.1, lo.2, hi.1, hi.2] : Fin 6 → Fin u.length) ∘ ρ := by
      funext i; fin_cases i <;> rfl
    rw [h1, h2]; exact wordDuplicatorWins_comp_reindex ρ hef
  have hhi : WordDuplicatorWins n u u ![p.1, p.2, hi.1, hi.2] ![q.1, q.2, hi.1, hi.2] := by
    let ρ : Fin 4 → Fin 6 := ![0, 1, 4, 5]
    have h1 : (![p.1, p.2, hi.1, hi.2] : Fin 4 → Fin u.length) =
        (![p.1, p.2, lo.1, lo.2, hi.1, hi.2] : Fin 6 → Fin u.length) ∘ ρ := by
      funext i; fin_cases i <;> rfl
    have h2 : (![q.1, q.2, hi.1, hi.2] : Fin 4 → Fin u.length) =
        (![q.1, q.2, lo.1, lo.2, hi.1, hi.2] : Fin 6 → Fin u.length) ∘ ρ := by
      funext i; fin_cases i <;> rfl
    rw [h1, h2]; exact wordDuplicatorWins_comp_reindex ρ hef
  refine and_congr (imp_congr_right fun _ => ?_) (imp_congr_right fun _ => ?_)
  · cases loStrict
    · exact I.relLe_iff_of_ef hn hlo
    · exact I.relLt_iff_of_ef hn hlo
  · cases hiStrict
    · exact I.relLe_iff_of_ef hn hhi
    · exact I.relLt_iff_of_ef hn hhi

/-- Element of `I.dom u` equipped with the linear order induced by `I.le` when `u` is valid. -/
@[ext] structure DomElem {Γ Ω : Type*} (I : TwoDimFOInterp Γ Ω) (u : List Γ) where
  /-- Underlying pair of positions in `u`. -/
  val : Fin u.length × Fin u.length
  /-- Membership proof in `I.dom u`. -/
  mem : val ∈ I.dom u

/-- Linear order on `DomElem I u` whenever `∃ v, I.Represents u v`. -/
@[expose, instance_reducible]
noncomputable def domElemLinearOrder {Γ Ω : Type*} (I : TwoDimFOInterp Γ Ω) {u : List Γ}
    (hvalid : ∃ v, I.Represents u v) : LinearOrder (DomElem I u) :=
  let hrep := (I.exists_represents_iff u).1 hvalid
  { le := fun x y => I.relLe u x.val y.val
    lt := fun x y => I.relLt u x.val y.val
    le_refl := fun x => hrep.2.1 x.val x.mem
    le_trans := fun x y z h1 h2 => hrep.2.2.2.1 x.val x.mem y.val y.mem z.val z.mem h1 h2
    lt_iff_le_not_ge := fun _ _ => Iff.rfl
    le_antisymm := fun x y h1 h2 => DomElem.ext (hrep.2.2.1 x.val x.mem y.val y.mem h1 h2)
    le_total := fun x y => hrep.2.2.2.2 x.val x.mem y.val y.mem
    toDecidableLE := fun _ _ => Classical.dec _ }

/-! ## Homogeneous idempotent chains and Colcombet bridge -/

/-- A contiguous chain of `len` nonempty blocks in `u` all sharing the same idempotent class `idem`
in `(wordCon Γ n).Quotient`. -/
structure HomogChain {Γ : Type*} (u : List Γ) (n : ℕ) where
  /-- Number of blocks in the chain. -/
  len : ℕ
  /-- Strictly increasing boundary offsets `bdry 0 < bdry 1 < ... < bdry len ≤ u.length`. -/
  bdry : Fin (len + 1) → ℕ
  /-- Strict monotonicity of boundaries (every block is nonempty). -/
  bdry_strictMono : StrictMono bdry
  /-- Rightmost boundary lies within `u.length`. -/
  bdry_last_le : bdry (Fin.last len) ≤ u.length
  /-- Common idempotent class in `(wordCon Γ n).Quotient`. -/
  idem : (wordCon Γ n).Quotient
  /-- Idempotence `idem * idem = idem`. -/
  idem_mul : idem * idem = idem
  /-- Every block maps to `idem` in `(wordCon Γ n).Quotient`. -/
  block_mk : ∀ i : Fin len,
    (wordCon Γ n).mk' (FreeMonoid.ofList ((u.drop (bdry i.castSucc)).take
      (bdry i.succ - bdry i.castSucc))) = idem

/-- Subword of `u` spanning blocks `[a, b)` of `ch` (for `a ≤ b ≤ ch.len`). -/
@[expose] def HomogChain.slice {Γ : Type*} {u : List Γ} {n : ℕ} (ch : HomogChain u n)
    (a b : ℕ) (ha : a ≤ ch.len) (hb : b ≤ ch.len) : List Γ :=
  (u.drop (ch.bdry ⟨a, by omega⟩)).take (ch.bdry ⟨b, by omega⟩ - ch.bdry ⟨a, by omega⟩)

theorem HomogChain.slice_eq {Γ : Type*} {u : List Γ} {n : ℕ} (ch : HomogChain u n)
    (a b : ℕ) (ha : a ≤ ch.len) (hb : b ≤ ch.len) :
    ch.slice a b ha hb =
      (u.drop (ch.bdry ⟨a, by omega⟩)).take (ch.bdry ⟨b, by omega⟩ - ch.bdry ⟨a, by omega⟩) := rfl

/-- Single block `i : Fin ch.len` of `ch`. -/
@[expose] def HomogChain.block {Γ : Type*} {u : List Γ} {n : ℕ} (ch : HomogChain u n)
    (i : Fin ch.len) : List Γ :=
  ch.slice i.1 (i.1 + 1) (by omega) (by omega)

theorem HomogChain.block_eq_slice {Γ : Type*} {u : List Γ} {n : ℕ} (ch : HomogChain u n)
    (i : Fin ch.len) : ch.block i = ch.slice i.1 (i.1 + 1) (by omega) (by omega) := rfl

/-- Full word spanned by `ch`. -/
@[expose] def HomogChain.word {Γ : Type*} {u : List Γ} {n : ℕ} (ch : HomogChain u n) : List Γ :=
  ch.slice 0 ch.len (Nat.zero_le _) (le_refl _)

theorem HomogChain.word_eq_slice {Γ : Type*} {u : List Γ} {n : ℕ} (ch : HomogChain u n) :
    ch.word = ch.slice 0 ch.len (Nat.zero_le _) (le_refl _) := rfl

theorem HomogChain.bdry_le {Γ : Type*} {u : List Γ} {n : ℕ} (ch : HomogChain u n)
    {a b : Fin (ch.len + 1)} (hab : a ≤ b) : ch.bdry a ≤ ch.bdry b :=
  ch.bdry_strictMono.monotone hab

theorem HomogChain.bdry_le_length {Γ : Type*} {u : List Γ} {n : ℕ} (ch : HomogChain u n)
    (a : Fin (ch.len + 1)) : ch.bdry a ≤ u.length :=
  le_trans (ch.bdry_le (Fin.le_last a)) ch.bdry_last_le

theorem HomogChain.slice_length {Γ : Type*} {u : List Γ} {n : ℕ} (ch : HomogChain u n)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ ch.len) :
    (ch.slice a b (by omega) hb).length = ch.bdry ⟨b, by omega⟩ - ch.bdry ⟨a, by omega⟩ := by
  unfold HomogChain.slice
  rw [List.length_take, List.length_drop, Nat.min_eq_left]
  have hle := ch.bdry_le_length ⟨b, by omega⟩
  omega

theorem HomogChain.slice_append {Γ : Type*} {u : List Γ} {n : ℕ} (ch : HomogChain u n)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ ch.len) :
    ch.slice a b (by omega) (by omega) ++ ch.slice b c (by omega) hc =
      ch.slice a c (by omega) hc := by
  unfold HomogChain.slice
  have h1 : ch.bdry ⟨a, by omega⟩ ≤ ch.bdry ⟨b, by omega⟩ :=
    ch.bdry_le (Fin.mk_le_mk.2 hab)
  have h2 : ch.bdry ⟨b, by omega⟩ ≤ ch.bdry ⟨c, by omega⟩ :=
    ch.bdry_le (Fin.mk_le_mk.2 hbc)
  have h3 : ch.bdry ⟨c, by omega⟩ ≤ u.length := ch.bdry_le_length ⟨c, by omega⟩
  refine List.ext_getElem ?_ fun i hi1 hi2 => ?_
  · simp only [List.length_append, List.length_take, List.length_drop]
    omega
  · have hlen1 : ((u.drop (ch.bdry ⟨a, by omega⟩)).take
        (ch.bdry ⟨b, by omega⟩ - ch.bdry ⟨a, by omega⟩)).length =
        ch.bdry ⟨b, by omega⟩ - ch.bdry ⟨a, by omega⟩ := by
      rw [List.length_take, List.length_drop, Nat.min_eq_left]; omega
    by_cases hlt : i < ch.bdry ⟨b, by omega⟩ - ch.bdry ⟨a, by omega⟩
    · rw [List.getElem_append_left (by omega), List.getElem_take, List.getElem_drop,
        List.getElem_take, List.getElem_drop]
    · rw [List.getElem_append_right (by omega), List.getElem_take, List.getElem_drop,
        List.getElem_take, List.getElem_drop]
      congr 1; omega

/-- Any nonempty slice `a < b` of `ch` maps to the idempotent `ch.idem` in `(wordCon Γ n)`. -/
theorem HomogChain.slice_mk {Γ : Type*} {u : List Γ} {n : ℕ} (ch : HomogChain u n)
    {a b : ℕ} (hab : a < b) (hb : b ≤ ch.len) :
    (wordCon Γ n).mk' (FreeMonoid.ofList (ch.slice a b (by omega) hb)) = ch.idem := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
  induction d with
  | zero =>
    exact ch.block_mk ⟨a, by omega⟩
  | succ d ih =>
    have hsplit : ch.slice a (a + (d + 1) + 1) (by omega) hb =
        ch.slice a (a + d + 1) (by omega) (by omega) ++
          ch.slice (a + d + 1) (a + (d + 1) + 1) (by omega) hb :=
      (ch.slice_append (a := a) (b := a + d + 1) (c := a + (d + 1) + 1)
        (by omega) (by omega) hb).symm
    rw [hsplit]
    have hcat : FreeMonoid.ofList
        (ch.slice a (a + d + 1) (by omega) (by omega) ++
          ch.slice (a + d + 1) (a + (d + 1) + 1) (by omega) hb) =
        FreeMonoid.ofList (ch.slice a (a + d + 1) (by omega) (by omega)) *
        FreeMonoid.ofList (ch.slice (a + d + 1) (a + (d + 1) + 1) (by omega) hb) := rfl
    have hblk : ch.slice (a + d + 1) (a + (d + 1) + 1) (by omega) hb =
        (u.drop (ch.bdry (⟨a + d + 1, by omega⟩ : Fin ch.len).castSucc)).take
          (ch.bdry (⟨a + d + 1, by omega⟩ : Fin ch.len).succ -
            ch.bdry (⟨a + d + 1, by omega⟩ : Fin ch.len).castSucc) := rfl
    rw [hcat, map_mul, ih (by omega), hblk, ch.block_mk ⟨a + d + 1, by omega⟩, ch.idem_mul]

/-- Any two nonempty slices of `ch` are `n`-round EF equivalent with zero pebbles. -/
theorem HomogChain.slice_ef_elim0 {Γ : Type*} {u : List Γ} {n : ℕ} (ch : HomogChain u n)
    {a₁ b₁ a₂ b₂ : ℕ} (h1 : a₁ < b₁) (hb1 : b₁ ≤ ch.len)
    (h2 : a₂ < b₂) (hb2 : b₂ ≤ ch.len) :
    WordDuplicatorWins n (ch.slice a₁ b₁ (by omega) hb1)
      (ch.slice a₂ b₂ (by omega) hb2) Fin.elim0 Fin.elim0 :=
  wordDuplicatorWins_of_wordCon_mk_eq ((ch.slice_mk h1 hb1).trans (ch.slice_mk h2 hb2).symm)

/-- Convert `evalSlice` under the canonical morphism `Γ → (wordCon Γ n).Quotient` to `mk'`. -/
private theorem evalSlice_wordCon {Γ : Type*} (n : ℕ) (u : List Γ) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ u.length) :
    evalSlice (fun c : Γ => (wordCon Γ n).mk' (FreeMonoid.of c)) u a b =
      (wordCon Γ n).mk' (FreeMonoid.ofList ((u.drop a).take (b - a))) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero =>
    simp [evalSlice_eq]
  | succ d ih =>
    have hlt : a + d < u.length := by omega
    rw [show a + (d + 1) = (a + d) + 1 by omega, evalSlice_succ_right _ u (by omega) hlt,
      ih (by omega) (by omega)]
    let x := u[a + d]
    have htake : (u.drop a).take (a + d + 1 - a) =
        (u.drop a).take (a + d - a) ++ [x] := by
      have hsub : a + d + 1 - a = (a + d - a) + 1 := by omega
      rw [hsub]
      have hlt_d : a + d - a < (u.drop a).length := by rw [List.length_drop]; omega
      rw [list_take_succ_eq (u.drop a) hlt_d, List.getElem_drop]
      simp only [x, show a + (a + d - a) = a + d by omega]
    rw [htake]
    have hcat : FreeMonoid.ofList ((u.drop a).take (a + d - a) ++ [x]) =
        FreeMonoid.ofList ((u.drop a).take (a + d - a)) * FreeMonoid.of x := by
      change FreeMonoid.ofList _ = FreeMonoid.ofList _ * FreeMonoid.ofList [x]
      rfl
    rw [hcat, map_mul]

/-- Any contiguous chain of `m ≥ 2` `L`-blocks bounded on both sides by equal-color cuts `c₀`
with no strictly higher color inside yields a `HomogChain u n`. -/
noncomputable def homogChain_of_colcombetFull {Γ : Type*} (n : ℕ)
    [Fintype (wordCon Γ n).Quotient] (u : List Γ)
    {m : ℕ} (hm : 2 ≤ m)
    (cuts : Fin (m + 1) → Fin u.length)
    (hstrict : StrictMono cuts)
    (hcol : ∀ i : Fin (m + 1),
      colcombetFull (fun c : Γ => (wordCon Γ n).mk' (FreeMonoid.of c)) u (cuts i) =
        colcombetFull (fun c : Γ => (wordCon Γ n).mk' (FreeMonoid.of c)) u (cuts 0))
    (hmax : ∀ t : Fin u.length, cuts 0 < t → t < cuts (Fin.last m) →
      colcombetFull (fun c : Γ => (wordCon Γ n).mk' (FreeMonoid.of c)) u t ≤
        colcombetFull (fun c : Γ => (wordCon Γ n).mk' (FreeMonoid.of c)) u (cuts 0)) :
    HomogChain u n := by
  let h : Γ → (wordCon Γ n).Quotient := fun c => (wordCon Γ n).mk' (FreeMonoid.of c)
  have hstep : ∀ i : Fin (m - 1),
      let a := cuts ⟨i.1, by omega⟩
      let b := cuts ⟨i.1 + 1, by omega⟩
      let c := cuts ⟨i.1 + 2, by omega⟩
      evalSlice h u (a.1 + 1) (b.1 + 1) = evalSlice h u (b.1 + 1) (c.1 + 1) ∧
      evalSlice h u (a.1 + 1) (b.1 + 1) * evalSlice h u (a.1 + 1) (b.1 + 1) =
        evalSlice h u (a.1 + 1) (b.1 + 1) := by
    intro i a b c
    have hab : a < b := hstrict (Fin.mk_lt_mk.2 (by omega))
    have hbc : b < c := hstrict (Fin.mk_lt_mk.2 (by omega))
    have hcol_ab : colcombetFull h u a = colcombetFull h u b :=
      (hcol _).trans (hcol _).symm
    have hcol_bc : colcombetFull h u b = colcombetFull h u c :=
      (hcol _).trans (hcol _).symm
    have hmax_ac : ∀ t : Fin u.length, a < t → t < c →
        colcombetFull h u t ≤ colcombetFull h u a := by
      intro t hat htc
      rw [hcol ⟨i.1, by omega⟩]
      have h0a : cuts 0 ≤ a := hstrict.monotone (Fin.zero_le _)
      have hcm : c ≤ cuts (Fin.last m) := hstrict.monotone (Fin.le_last _)
      exact hmax t (lt_of_le_of_lt h0a hat) (lt_of_lt_of_le htc hcm)
    exact colcombetFull_idempotent h u hab hbc hcol_ab hcol_bc hmax_ac
  let idem := evalSlice h u ((cuts 0).1 + 1) ((cuts ⟨1, by omega⟩).1 + 1)
  have hidem_mul : idem * idem = idem := (hstep ⟨0, by omega⟩).2
  have hall : ∀ i : Fin m,
      evalSlice h u ((cuts i.castSucc).1 + 1) ((cuts i.succ).1 + 1) = idem := by
    intro ⟨i, hi⟩
    induction i with
    | zero => rfl
    | succ i ih =>
      have hprev := ih (by omega)
      have hs := (hstep ⟨i, by omega⟩).1
      exact hs.symm.trans hprev
  refine
    { len := m
      bdry := fun i => (cuts i).1 + 1
      bdry_strictMono := fun i j hij => Nat.succ_lt_succ (hstrict hij)
      bdry_last_le := Nat.succ_le_of_lt (cuts (Fin.last m)).2
      idem := idem
      idem_mul := hidem_mul
      block_mk := fun i => ?_ }
  have hle : (cuts i.castSucc).1 + 1 ≤ (cuts i.succ).1 + 1 :=
    Nat.succ_le_succ (le_of_lt (hstrict (Fin.mk_lt_mk.2 (by simp))))
  have hlen : (cuts i.succ).1 + 1 ≤ u.length := Nat.succ_le_of_lt (cuts i.succ).2
  rw [← evalSlice_wordCon n u hle hlen]
  exact hall i

/-! ## Interval-based single-chain and multi-chain EF glueing -/

private theorem depFn_val_eq_loc {α : Type*} {k : α → ℕ} {L : α → ℕ}
    (f : ∀ a, Fin (k a) → Fin (L a)) {a b : α} (hab : a = b) (j : Fin (k a)) :
    (f a j).1 = (f b (j.cast (congrArg k hab))).1 := by
  subst hab; rfl

private theorem flatten_slices_eq {Γ : Type*} {u : List Γ} {n : ℕ} (ch : HomogChain u n)
    {d : ℕ} (pts : Fin (d + 1) → ℕ) (h0 : pts 0 = 0) (hlast : pts (Fin.last d) = ch.len)
    (hmono : Monotone pts) :
    (List.ofFn fun t : Fin d =>
      ch.slice (pts t.castSucc) (pts t.succ)
        (le_trans (hmono (Fin.le_last _)) (le_of_eq hlast))
        (le_trans (hmono (Fin.le_last _)) (le_of_eq hlast))).flatten = ch.word := by
  have haux : ∀ (r : ℕ) (hr : r ≤ d),
      (List.ofFn fun t : Fin r =>
        ch.slice (pts ⟨t.1, by omega⟩) (pts ⟨t.1 + 1, by omega⟩)
          (le_trans (hmono (Fin.le_last _)) (le_of_eq hlast))
          (le_trans (hmono (Fin.le_last _)) (le_of_eq hlast))).flatten =
        ch.slice 0 (pts ⟨r, by omega⟩) (Nat.zero_le _)
          (le_trans (hmono (Fin.le_last _)) (le_of_eq hlast)) := by
    intro r
    induction r with
    | zero =>
      intro _
      simp only [List.ofFn_zero, List.flatten_nil]
      unfold HomogChain.slice
      have h0' : pts ⟨0, by omega⟩ = 0 := h0
      simp only [h0', Nat.sub_self, List.take_zero]
    | succ r ih =>
      intro hr
      rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      exact ch.slice_append (Nat.zero_le _)
        (hmono (Fin.mk_le_mk.2 (by omega)))
        (le_trans (hmono (Fin.le_last _)) (le_of_eq hlast))
  have hd := haux d (le_refl d)
  have heq : (List.ofFn fun t : Fin d =>
      ch.slice (pts t.castSucc) (pts t.succ)
        (le_trans (hmono (Fin.le_last _)) (le_of_eq hlast))
        (le_trans (hmono (Fin.le_last _)) (le_of_eq hlast))).flatten =
      ch.slice 0 (pts ⟨d, by omega⟩) (Nat.zero_le _)
        (le_trans (hmono (Fin.le_last _)) (le_of_eq hlast)) := hd
  rw [heq]
  unfold HomogChain.word HomogChain.slice
  have hlast' : pts ⟨d, by omega⟩ = ch.len := hlast
  simp only [hlast']

private theorem prefix_sum_slices {Γ : Type*} {u : List Γ} {n : ℕ} (ch : HomogChain u n)
    {d : ℕ} (pts : Fin (d + 1) → ℕ) (h0 : pts 0 = 0) (hlast : pts (Fin.last d) = ch.len)
    (hmono : Monotone pts) (k : Fin d) :
    ((List.finRange k.1).map fun j =>
      (ch.slice (pts ⟨j.1, by omega⟩) (pts ⟨j.1 + 1, by omega⟩)
        (le_trans (hmono (Fin.le_last _)) (le_of_eq hlast))
        (le_trans (hmono (Fin.le_last _)) (le_of_eq hlast))).length).sum =
      ch.bdry ⟨pts ⟨k.1, by omega⟩, by
        have := le_trans (hmono (Fin.le_last ⟨k.1, by omega⟩)) (le_of_eq hlast); omega⟩ -
      ch.bdry ⟨0, by omega⟩ := by
  let f : Fin d → ℕ := fun j =>
    (ch.slice (pts ⟨j.1, by omega⟩) (pts ⟨j.1 + 1, by omega⟩)
      (le_trans (hmono (Fin.le_last _)) (le_of_eq hlast))
      (le_trans (hmono (Fin.le_last _)) (le_of_eq hlast))).length
  rcases k with ⟨k, hk⟩
  induction k with
  | zero =>
    simp only [List.finRange_zero, List.map_nil, List.sum_nil]
    have h0' : pts ⟨0, by omega⟩ = 0 := h0
    simp only [h0', Nat.sub_self]
  | succ k ih =>
    rw [List.finRange_succ_last, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, List.map_map]
    have hprev := ih (by omega)
    have hmap : (List.map ((fun j : Fin (k + 1) => f ⟨j.1, by omega⟩) ∘ Fin.castSucc)
        (List.finRange k)).sum =
        ((List.finRange k).map fun j : Fin k => f ⟨j.1, by omega⟩).sum := rfl
    change (List.map ((fun j : Fin (k + 1) => f ⟨j.1, by omega⟩) ∘ Fin.castSucc)
      (List.finRange k)).sum + f ⟨(Fin.last k).1, by omega⟩ = _
    rw [hmap, hprev]
    have hfk : f ⟨(Fin.last k).1, by omega⟩ =
        ch.bdry ⟨pts ⟨k + 1, by omega⟩, by
          have := le_trans (hmono (Fin.le_last ⟨k + 1, by omega⟩)) (le_of_eq hlast); omega⟩ -
        ch.bdry ⟨pts ⟨k, by omega⟩, by
          have := le_trans (hmono (Fin.le_last ⟨k, by omega⟩)) (le_of_eq hlast); omega⟩ := by
      dsimp only [f, Fin.val_last]
      exact ch.slice_length (hmono (Fin.mk_le_mk.2 (by omega)))
        (le_trans (hmono (Fin.le_last _)) (le_of_eq hlast))
    rw [hfk]
    have hle1 : ch.bdry ⟨0, by omega⟩ ≤ ch.bdry ⟨pts ⟨k, by omega⟩, by
        have := le_trans (hmono (Fin.le_last ⟨k, by omega⟩)) (le_of_eq hlast); omega⟩ :=
      ch.bdry_le (Fin.mk_le_mk.2 (Nat.zero_le _))
    have hle2 : ch.bdry ⟨pts ⟨k, by omega⟩, by
        have := le_trans (hmono (Fin.le_last ⟨k, by omega⟩)) (le_of_eq hlast); omega⟩ ≤
        ch.bdry ⟨pts ⟨k + 1, by omega⟩, by
        have := le_trans (hmono (Fin.le_last ⟨k + 1, by omega⟩)) (le_of_eq hlast); omega⟩ :=
      ch.bdry_le (Fin.mk_le_mk.2 (hmono (Fin.mk_le_mk.2 (by omega))))
    dsimp only at hle1 hle2 ⊢
    omega

/-- **Single-chain interval EF glueing**: given `d` disjoint 2-spaced block intervals `[s₁ t, e₁ t]`
and `[s₂ t, e₂ t]` strictly inside `[1, ch.len - 2]` with matched `q`-round EF strategies on each
pebbled interval, the whole chain `ch.word` is `q`-round EF equivalent on the lifted pebbles. -/
theorem HomogChain.ef_equiv_intervals {Γ : Type*} {u : List Γ} {q n : ℕ} (hqn : q ≤ n)
    (ch : HomogChain u n) (d : ℕ)
    (s₁ e₁ s₂ e₂ : Fin d → ℕ)
    (h1_lo : ∀ t, 1 ≤ s₁ t) (h1_le : ∀ t, s₁ t ≤ e₁ t) (h1_hi : ∀ t, e₁ t + 1 < ch.len)
    (h1_gap : ∀ t (ht : t + 1 < d), e₁ ⟨t, by omega⟩ + 2 ≤ s₁ ⟨t + 1, ht⟩)
    (h2_lo : ∀ t, 1 ≤ s₂ t) (h2_le : ∀ t, s₂ t ≤ e₂ t) (h2_hi : ∀ t, e₂ t + 1 < ch.len)
    (h2_gap : ∀ t (ht : t + 1 < d), e₂ ⟨t, by omega⟩ + 2 ≤ s₂ ⟨t + 1, ht⟩)
    (ks : Fin d → ℕ)
    (as : ∀ t, Fin (ks t) → Fin (ch.slice (s₁ t) (e₁ t + 1)
      (by have := h1_le t; have := h1_hi t; omega) (by have := h1_hi t; omega)).length)
    (bs : ∀ t, Fin (ks t) → Fin (ch.slice (s₂ t) (e₂ t + 1)
      (by have := h2_le t; have := h2_hi t; omega) (by have := h2_hi t; omega)).length)
    (hwin : ∀ t, WordDuplicatorWins q
      (ch.slice (s₁ t) (e₁ t + 1) (by have := h1_le t; have := h1_hi t; omega)
        (by have := h1_hi t; omega))
      (ch.slice (s₂ t) (e₂ t + 1) (by have := h2_le t; have := h2_hi t; omega)
        (by have := h2_hi t; omega))
      (as t) (bs t))
    {K : ℕ} (loc : Fin K → Σ t : Fin d, Fin (ks t))
    (A B : Fin K → Fin ch.word.length)
    (hA : ∀ p, (A p).1 =
      (ch.bdry ⟨s₁ (loc p).1, by have := h1_le (loc p).1; have := h1_hi (loc p).1; omega⟩ -
        ch.bdry ⟨0, by omega⟩) + (as (loc p).1 (loc p).2).1)
    (hB : ∀ p, (B p).1 =
      (ch.bdry ⟨s₂ (loc p).1, by have := h2_le (loc p).1; have := h2_hi (loc p).1; omega⟩ -
        ch.bdry ⟨0, by omega⟩) + (bs (loc p).1 (loc p).2).1) :
    WordDuplicatorWins q ch.word ch.word A B := by
  let pts : (Fin d → ℕ) → (Fin d → ℕ) → Fin (2 * d + 1 + 1) → ℕ := fun s e idx =>
    if h0 : idx.1 = 0 then 0
    else if hlast : idx.1 = 2 * d + 1 then ch.len
    else if hodd : idx.1 % 2 = 1 then s ⟨idx.1 / 2, by have := idx.2; omega⟩
    else e ⟨idx.1 / 2 - 1, by have := idx.2; omega⟩ + 1
  by_cases hd0 : d = 0
  · subst hd0
    have hK : K = 0 := by
      by_contra h
      exact (loc ⟨0, Nat.pos_of_ne_zero h⟩).1.elim0
    subst hK
    have hA0 : A = Fin.elim0 := funext fun x => x.elim0
    have hB0 : B = Fin.elim0 := funext fun x => x.elim0
    rw [hA0, hB0]
    exact WordDuplicatorWins.refl q ch.word Fin.elim0
  · have hm1 : StrictMono (pts s₁ e₁) := by
      refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
      dsimp only [pts]
      by_cases hi0 : i.1 = 0
      · simp only [Fin.val_castSucc, Fin.val_succ, hi0, ↓reduceDIte,
          show ¬ (0 + 1 = 0) by omega, show ¬ (0 + 1 = 2 * d + 1) by omega,
          show (0 + 1) % 2 = 1 by decide]
        have hidx : (⟨(0 + 1) / 2, by omega⟩ : Fin d) = ⟨0, by omega⟩ := Fin.ext rfl
        rw [hidx]
        have := h1_lo ⟨0, by omega⟩; omega
      · by_cases hi_last : i.1 = 2 * d
        · simp only [Fin.val_castSucc, Fin.val_succ, hi_last, show ¬ (2 * d = 0) by omega,
            show ¬ (2 * d = 2 * d + 1) by omega, ↓reduceDIte,
            show ¬ (2 * d % 2 = 1) by omega, show ¬ (2 * d + 1 = 0) by omega]
          have := h1_hi ⟨d - 1, by omega⟩
          have hidx : (⟨2 * d / 2 - 1, by omega⟩ : Fin d) = ⟨d - 1, by omega⟩ :=
            Fin.ext (by simp)
          rw [hidx]; omega
        · by_cases hodd : i.1 % 2 = 1
          · simp only [Fin.val_castSucc, Fin.val_succ, hi0, ↓reduceDIte,
              show ¬ (i.1 = 2 * d + 1) by omega, hodd,
              show ¬ (i.1 + 1 = 0) by omega, show ¬ (i.1 + 1 = 2 * d + 1) by omega,
              show ¬ ((i.1 + 1) % 2 = 1) by omega]
            have hidx : (⟨(i.1 + 1) / 2 - 1, by have := i.2; omega⟩ : Fin d) =
                ⟨i.1 / 2, by have := i.2; omega⟩ := Fin.ext (by simp; omega)
            rw [hidx]
            have := h1_le ⟨i.1 / 2, by have := i.2; omega⟩; omega
          · simp only [Fin.val_castSucc, Fin.val_succ, hi0, ↓reduceDIte,
              show ¬ (i.1 = 2 * d + 1) by omega, hodd,
              show ¬ (i.1 + 1 = 0) by omega, show ¬ (i.1 + 1 = 2 * d + 1) by omega,
              show (i.1 + 1) % 2 = 1 by omega]
            have ht : i.1 / 2 - 1 + 1 < d := by have := i.2; omega
            have h1 := h1_gap (i.1 / 2 - 1) ht
            have hidx2 : (⟨(i.1 + 1) / 2, by have := i.2; omega⟩ : Fin d) =
                ⟨i.1 / 2 - 1 + 1, ht⟩ := Fin.ext (by simp; omega)
            rw [hidx2]; omega
    have hm2 : StrictMono (pts s₂ e₂) := by
      refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
      dsimp only [pts]
      by_cases hi0 : i.1 = 0
      · simp only [Fin.val_castSucc, Fin.val_succ, hi0, ↓reduceDIte,
          show ¬ (0 + 1 = 0) by omega, show ¬ (0 + 1 = 2 * d + 1) by omega,
          show (0 + 1) % 2 = 1 by decide]
        have hidx : (⟨(0 + 1) / 2, by omega⟩ : Fin d) = ⟨0, by omega⟩ := Fin.ext rfl
        rw [hidx]
        have := h2_lo ⟨0, by omega⟩; omega
      · by_cases hi_last : i.1 = 2 * d
        · simp only [Fin.val_castSucc, Fin.val_succ, hi_last, show ¬ (2 * d = 0) by omega,
            show ¬ (2 * d = 2 * d + 1) by omega, ↓reduceDIte,
            show ¬ (2 * d % 2 = 1) by omega, show ¬ (2 * d + 1 = 0) by omega]
          have := h2_hi ⟨d - 1, by omega⟩
          have hidx : (⟨2 * d / 2 - 1, by omega⟩ : Fin d) = ⟨d - 1, by omega⟩ :=
            Fin.ext (by simp)
          rw [hidx]; omega
        · by_cases hodd : i.1 % 2 = 1
          · simp only [Fin.val_castSucc, Fin.val_succ, hi0, ↓reduceDIte,
              show ¬ (i.1 = 2 * d + 1) by omega, hodd,
              show ¬ (i.1 + 1 = 0) by omega, show ¬ (i.1 + 1 = 2 * d + 1) by omega,
              show ¬ ((i.1 + 1) % 2 = 1) by omega]
            have hidx : (⟨(i.1 + 1) / 2 - 1, by have := i.2; omega⟩ : Fin d) =
                ⟨i.1 / 2, by have := i.2; omega⟩ := Fin.ext (by simp; omega)
            rw [hidx]
            have := h2_le ⟨i.1 / 2, by have := i.2; omega⟩; omega
          · simp only [Fin.val_castSucc, Fin.val_succ, hi0, ↓reduceDIte,
              show ¬ (i.1 = 2 * d + 1) by omega, hodd,
              show ¬ (i.1 + 1 = 0) by omega, show ¬ (i.1 + 1 = 2 * d + 1) by omega,
              show (i.1 + 1) % 2 = 1 by omega]
            have ht : i.1 / 2 - 1 + 1 < d := by have := i.2; omega
            have h2 := h2_gap (i.1 / 2 - 1) ht
            have hidx2 : (⟨(i.1 + 1) / 2, by have := i.2; omega⟩ : Fin d) =
                ⟨i.1 / 2 - 1 + 1, ht⟩ := Fin.ext (by simp; omega)
            rw [hidx2]; omega
    have h01 : pts s₁ e₁ 0 = 0 := by simp [pts]
    have hlast1 : pts s₁ e₁ (Fin.last (2 * d + 1)) = ch.len := by simp [pts]
    have h02 : pts s₂ e₂ 0 = 0 := by simp [pts]
    have hlast2 : pts s₂ e₂ (Fin.last (2 * d + 1)) = ch.len := by simp [pts]
    let uF : Fin (2 * d + 1) → List Γ := fun i =>
      ch.slice (pts s₁ e₁ i.castSucc) (pts s₁ e₁ i.succ)
        (le_trans (hm1.monotone (Fin.le_last _)) (le_of_eq hlast1))
        (le_trans (hm1.monotone (Fin.le_last _)) (le_of_eq hlast1))
    let vF : Fin (2 * d + 1) → List Γ := fun i =>
      ch.slice (pts s₂ e₂ i.castSucc) (pts s₂ e₂ i.succ)
        (le_trans (hm2.monotone (Fin.le_last _)) (le_of_eq hlast2))
        (le_trans (hm2.monotone (Fin.le_last _)) (le_of_eq hlast2))
    have hflat1 : (List.ofFn uF).flatten = ch.word :=
      flatten_slices_eq ch (pts s₁ e₁) h01 hlast1 hm1.monotone
    have hflat2 : (List.ofFn vF).flatten = ch.word :=
      flatten_slices_eq ch (pts s₂ e₂) h02 hlast2 hm2.monotone
    have hodd_s1 : ∀ (i : Fin (2 * d + 1)) (hodd : i.1 % 2 = 1),
        pts s₁ e₁ i.castSucc = s₁ ⟨i.1 / 2, by have := i.2; omega⟩ ∧
        pts s₁ e₁ i.succ = e₁ ⟨i.1 / 2, by have := i.2; omega⟩ + 1 := by
      intro i hodd
      have hi2 := i.2
      constructor
      · dsimp only [pts]
        simp only [Fin.val_castSucc, show ¬ (i.1 = 0) by omega,
          show ¬ (i.1 = 2 * d + 1) by omega, ↓reduceDIte, hodd]
      · dsimp only [pts]
        simp only [Fin.val_succ, show ¬ (i.1 + 1 = 0) by omega,
          show ¬ (i.1 + 1 = 2 * d + 1) by omega, ↓reduceDIte,
          show ¬ ((i.1 + 1) % 2 = 1) by omega]
        congr 2; exact Fin.ext (by simp; omega)
    have hodd_s2 : ∀ (i : Fin (2 * d + 1)) (hodd : i.1 % 2 = 1),
        pts s₂ e₂ i.castSucc = s₂ ⟨i.1 / 2, by have := i.2; omega⟩ ∧
        pts s₂ e₂ i.succ = e₂ ⟨i.1 / 2, by have := i.2; omega⟩ + 1 := by
      intro i hodd
      have hi2 := i.2
      constructor
      · dsimp only [pts]
        simp only [Fin.val_castSucc, show ¬ (i.1 = 0) by omega,
          show ¬ (i.1 = 2 * d + 1) by omega, ↓reduceDIte, hodd]
      · dsimp only [pts]
        simp only [Fin.val_succ, show ¬ (i.1 + 1 = 0) by omega,
          show ¬ (i.1 + 1 = 2 * d + 1) by omega, ↓reduceDIte,
          show ¬ ((i.1 + 1) % 2 = 1) by omega]
        congr 2; exact Fin.ext (by simp; omega)
    let ksF : Fin (2 * d + 1) → ℕ := fun i =>
      if hodd : i.1 % 2 = 1 then ks ⟨i.1 / 2, by have := i.2; omega⟩ else 0
    have huF_odd : ∀ (i : Fin (2 * d + 1)) (hodd : i.1 % 2 = 1),
        uF i = ch.slice (s₁ ⟨i.1 / 2, by have := i.2; omega⟩)
          (e₁ ⟨i.1 / 2, by have := i.2; omega⟩ + 1)
          (by have := h1_le ⟨i.1 / 2, by have := i.2; omega⟩
              have := h1_hi ⟨i.1 / 2, by have := i.2; omega⟩; omega)
          (by have := h1_hi ⟨i.1 / 2, by have := i.2; omega⟩; omega) := by
      intro i hodd
      rcases hodd_s1 i hodd with ⟨hs, he⟩
      dsimp only [uF]
      unfold HomogChain.slice
      simp only [hs, he]
    have hvF_odd : ∀ (i : Fin (2 * d + 1)) (hodd : i.1 % 2 = 1),
        vF i = ch.slice (s₂ ⟨i.1 / 2, by have := i.2; omega⟩)
          (e₂ ⟨i.1 / 2, by have := i.2; omega⟩ + 1)
          (by have := h2_le ⟨i.1 / 2, by have := i.2; omega⟩
              have := h2_hi ⟨i.1 / 2, by have := i.2; omega⟩; omega)
          (by have := h2_hi ⟨i.1 / 2, by have := i.2; omega⟩; omega) := by
      intro i hodd
      rcases hodd_s2 i hodd with ⟨hs, he⟩
      dsimp only [vF]
      unfold HomogChain.slice
      simp only [hs, he]
    let asF : ∀ i, Fin (ksF i) → Fin (uF i).length := fun i j =>
      if hodd : i.1 % 2 = 1 then
        (as ⟨i.1 / 2, by have := i.2; omega⟩ (j.cast (by simp [ksF, hodd]))).cast
          (congrArg List.length (huF_odd i hodd).symm)
      else
        (j.cast (by simp [ksF, hodd])).elim0
    let bsF : ∀ i, Fin (ksF i) → Fin (vF i).length := fun i j =>
      if hodd : i.1 % 2 = 1 then
        (bs ⟨i.1 / 2, by have := i.2; omega⟩ (j.cast (by simp [ksF, hodd]))).cast
          (congrArg List.length (hvF_odd i hodd).symm)
      else
        (j.cast (by simp [ksF, hodd])).elim0
    let locF : Fin K → Σ i : Fin (2 * d + 1), Fin (ksF i) := fun p =>
      let idx : Fin (2 * d + 1) := ⟨2 * (loc p).1.1 + 1, by omega⟩
      have hodd : idx.1 % 2 = 1 := by simp [idx]
      have hdiv : (⟨idx.1 / 2, by have := idx.2; omega⟩ : Fin d) = (loc p).1 :=
        Fin.ext (by dsimp only [idx]; omega)
      ⟨idx, (loc p).2.cast (by
        have hks : ksF idx = ks ⟨idx.1 / 2, by have := idx.2; omega⟩ := by simp [ksF, hodd]
        rw [hks, hdiv])⟩
    have hwinF : ∀ i : Fin (2 * d + 1), WordDuplicatorWins q (uF i) (vF i) (asF i) (bsF i) := by
      intro i
      by_cases hodd : i.1 % 2 = 1
      · have hw := hwin ⟨i.1 / 2, by have := i.2; omega⟩
        have h1 := WordDuplicatorWins.of_eq (huF_odd i hodd) q (asF i)
        have h2 := WordDuplicatorWins.of_eq (hvF_odd i hodd) q (bsF i)
        have ha_eq : (fun j : Fin (ksF i) =>
            (asF i j).cast (congrArg List.length (huF_odd i hodd))) =
            as ⟨i.1 / 2, by have := i.2; omega⟩ ∘ (fun j => j.cast (by simp [ksF, hodd])) := by
          funext j; apply Fin.ext; simp [asF, hodd]
        have hb_eq : (fun j : Fin (ksF i) =>
            (bsF i j).cast (congrArg List.length (hvF_odd i hodd))) =
            bs ⟨i.1 / 2, by have := i.2; omega⟩ ∘ (fun j => j.cast (by simp [ksF, hodd])) := by
          funext j; apply Fin.ext; simp [bsF, hodd]
        rw [ha_eq] at h1; rw [hb_eq] at h2
        exact (h1.trans
          (wordDuplicatorWins_comp_reindex (fun j => j.cast (by simp [ksF, hodd])) hw)).trans
          h2.symm
      · have hlt1 : pts s₁ e₁ i.castSucc < pts s₁ e₁ i.succ := hm1 (Fin.mk_lt_mk.2 (by simp))
        have hlt2 : pts s₂ e₂ i.castSucc < pts s₂ e₂ i.succ := hm2 (Fin.mk_lt_mk.2 (by simp))
        have h0 := (ch.slice_ef_elim0 hlt1
          (le_trans (hm1.monotone (Fin.le_last _)) (le_of_eq hlast1))
          hlt2 (le_trans (hm2.monotone (Fin.le_last _)) (le_of_eq hlast2))).mono hqn
        have hk0 : ksF i = 0 := by simp [ksF, hodd]
        have ha0 : asF i = Fin.elim0 ∘ (fun j => j.cast hk0) := by
          funext j; exact (j.cast hk0).elim0
        have hb0 : bsF i = Fin.elim0 ∘ (fun j => j.cast hk0) := by
          funext j; exact (j.cast hk0).elim0
        rw [ha0, hb0]
        exact wordDuplicatorWins_comp_reindex (fun j => j.cast hk0) h0
    have hmain := wordDuplicatorWins_list_append q (2 * d + 1) uF vF ksF asF bsF locF
      (fun p => (A p).cast (congrArg List.length hflat1.symm))
      (fun p => (B p).cast (congrArg List.length hflat2.symm))
      hwinF
      (fun p => by
        simp only [Fin.val_cast]
        rw [hA p]
        have hps := prefix_sum_slices ch (pts s₁ e₁) h01 hlast1 hm1.monotone (locF p).1
        have hodd : (locF p).1.1 % 2 = 1 := by simp [locF]
        have hdiv : (⟨(locF p).1.1 / 2, by have := (locF p).1.2; omega⟩ : Fin d) = (loc p).1 :=
          Fin.ext (by dsimp only [locF]; omega)
        have hpt_eq : pts s₁ e₁ ⟨(locF p).1.1, by have := (locF p).1.2; omega⟩ = s₁ (loc p).1 := by
          have := (hodd_s1 (locF p).1 hodd).1
          rw [hdiv] at this; exact this
        have has_eq : (asF (locF p).1 (locF p).2).1 = (as (loc p).1 (loc p).2).1 := by
          simp only [asF, hodd, ↓reduceDIte, Fin.val_cast]
          exact depFn_val_eq_loc (L := fun t => (ch.slice (s₁ t) (e₁ t + 1) _ _).length)
            as hdiv ((locF p).2.cast (by simp [ksF, hodd]))
        have hsum_eq : ((List.finRange (locF p).1.1).map fun j => (uF ⟨j.1, by omega⟩).length).sum =
            ch.bdry ⟨s₁ (loc p).1, by have := h1_le (loc p).1; have := h1_hi (loc p).1; omega⟩ -
            ch.bdry ⟨0, by omega⟩ := by
          change ((List.finRange (locF p).1.1).map fun j =>
            (ch.slice (pts s₁ e₁ ⟨j.1, by omega⟩)
              (pts s₁ e₁ ⟨j.1 + 1, by omega⟩) _ _).length).sum = _
          rw [hps]
          simp only [hpt_eq]
        rw [hsum_eq, has_eq])
      (fun p => by
        simp only [Fin.val_cast]
        rw [hB p]
        have hps := prefix_sum_slices ch (pts s₂ e₂) h02 hlast2 hm2.monotone (locF p).1
        have hodd : (locF p).1.1 % 2 = 1 := by simp [locF]
        have hdiv : (⟨(locF p).1.1 / 2, by have := (locF p).1.2; omega⟩ : Fin d) = (loc p).1 :=
          Fin.ext (by dsimp only [locF]; omega)
        have hpt_eq : pts s₂ e₂ ⟨(locF p).1.1, by have := (locF p).1.2; omega⟩ = s₂ (loc p).1 := by
          have := (hodd_s2 (locF p).1 hodd).1
          rw [hdiv] at this; exact this
        have hbs_eq : (bsF (locF p).1 (locF p).2).1 = (bs (loc p).1 (loc p).2).1 := by
          simp only [bsF, hodd, ↓reduceDIte, Fin.val_cast]
          exact depFn_val_eq_loc (L := fun t => (ch.slice (s₂ t) (e₂ t + 1) _ _).length)
            bs hdiv ((locF p).2.cast (by simp [ksF, hodd]))
        have hsum_eq : ((List.finRange (locF p).1.1).map fun j => (vF ⟨j.1, by omega⟩).length).sum =
            ch.bdry ⟨s₂ (loc p).1, by have := h2_le (loc p).1; have := h2_hi (loc p).1; omega⟩ -
            ch.bdry ⟨0, by omega⟩ := by
          change ((List.finRange (locF p).1.1).map fun j =>
            (ch.slice (pts s₂ e₂ ⟨j.1, by omega⟩)
              (pts s₂ e₂ ⟨j.1 + 1, by omega⟩) _ _).length).sum = _
          rw [hps]
          simp only [hpt_eq]
        rw [hsum_eq, hbs_eq])
    exact ((WordDuplicatorWins.of_eq hflat1.symm q A).trans hmain).trans
      (WordDuplicatorWins.of_eq hflat2.symm q B).symm

/-- Disjoint left-to-right ordered family of `S` homogeneous chains inside a word `u`. -/
structure MultiChainCtx {Γ : Type*} (u : List Γ) (n : ℕ) where
  /-- Number of active chains. -/
  numChains : ℕ
  /-- The homogeneous chains. -/
  chain : Fin numChains → HomogChain u n
  /-- Adjacent chains are disjoint and ordered left to right. -/
  disjoint_lt : ∀ c₁ c₂ : Fin numChains, c₁ < c₂ →
    (chain c₁).bdry (Fin.last (chain c₁).len) ≤ (chain c₂).bdry 0

/-- Position in `u` corresponding to offset `off` inside block `i` of chain `c`. -/
@[expose] def MultiChainCtx.posOf {Γ : Type*} {u : List Γ} {n : ℕ} (ctx : MultiChainCtx u n)
    (c : Fin ctx.numChains) (i : Fin (ctx.chain c).len)
    (off : Fin ((ctx.chain c).block i).length) : Fin u.length :=
  ⟨(ctx.chain c).bdry i.castSucc + off.1, by
    have h1 := off.2
    have h2 := (ctx.chain c).slice_length (a := i.1) (b := i.1 + 1) (by omega) (by omega)
    have h3 : (ctx.chain c).bdry ⟨i.1 + 1, by omega⟩ ≤ u.length :=
      (ctx.chain c).bdry_le_length i.succ
    change off.1 < ((ctx.chain c).slice i.1 (i.1 + 1) _ _).length at h1
    rw [h2] at h1
    have hlt : (ctx.chain c).bdry ⟨i.1, by omega⟩ ≤ (ctx.chain c).bdry ⟨i.1 + 1, by omega⟩ :=
      (ctx.chain c).bdry_le (Fin.mk_le_mk.2 (by simp))
    change (ctx.chain c).bdry ⟨i.1, by omega⟩ + off.1 < u.length
    omega⟩

theorem MultiChainCtx.posOf_val {Γ : Type*} {u : List Γ} {n : ℕ} (ctx : MultiChainCtx u n)
    (c : Fin ctx.numChains) (i : Fin (ctx.chain c).len)
    (off : Fin ((ctx.chain c).block i).length) :
    (ctx.posOf c i off).1 = (ctx.chain c).bdry i.castSucc + off.1 := rfl

/-- **Multi-chain EF glueing**: given `MultiChainCtx u n`, if for every chain `c` the pebbles
landing in `chain c` have `q`-round EF-equivalent placements in `(chain c).word`, and every
external pebble lands at the exact same position in `u` outside all chains, then `u` is `q`-round
EF equivalent on the full tuple of `K` pebbles. -/
theorem MultiChainCtx.ef_equiv {Γ : Type*} {u : List Γ} {q n : ℕ}
    (ctx : MultiChainCtx u n) {K : ℕ}
    (A B : Fin K → Fin u.length)
    (inChain : Fin K → Option (Fin ctx.numChains))
    (hExt : ∀ p, inChain p = none → A p = B p ∧
      ∀ c : Fin ctx.numChains, (A p).1 < (ctx.chain c).bdry 0 ∨
        (ctx.chain c).bdry (Fin.last (ctx.chain c).len) ≤ (A p).1)
    (hInA : ∀ p c, inChain p = some c →
      (ctx.chain c).bdry 0 ≤ (A p).1 ∧ (A p).1 < (ctx.chain c).bdry (Fin.last (ctx.chain c).len))
    (hInB : ∀ p c, inChain p = some c →
      (ctx.chain c).bdry 0 ≤ (B p).1 ∧ (B p).1 < (ctx.chain c).bdry (Fin.last (ctx.chain c).len))
    (hChainWin : ∀ c : Fin ctx.numChains,
      let ps : List (Fin K) := (List.finRange K).filter fun p => decide (inChain p = some c)
      WordDuplicatorWins q (ctx.chain c).word (ctx.chain c).word
        (fun j : Fin ps.length =>
          have hp := of_decide_eq_true (List.mem_filter.1 (List.getElem_mem j.2)).2
          ⟨(A ps[j]).1 - (ctx.chain c).bdry 0, by
            have := hInA ps[j] c hp
            rw [HomogChain.word, (ctx.chain c).slice_length (Nat.zero_le _) (le_refl _)]
            have h0 : (ctx.chain c).bdry ⟨0, by omega⟩ = (ctx.chain c).bdry 0 := rfl
            have hL : (ctx.chain c).bdry ⟨(ctx.chain c).len, by omega⟩ =
                (ctx.chain c).bdry (Fin.last (ctx.chain c).len) := rfl
            omega⟩)
        (fun j : Fin ps.length =>
          have hp := of_decide_eq_true (List.mem_filter.1 (List.getElem_mem j.2)).2
          ⟨(B ps[j]).1 - (ctx.chain c).bdry 0, by
            have := hInB ps[j] c hp
            rw [HomogChain.word, (ctx.chain c).slice_length (Nat.zero_le _) (le_refl _)]
            have h0 : (ctx.chain c).bdry ⟨0, by omega⟩ = (ctx.chain c).bdry 0 := rfl
            have hL : (ctx.chain c).bdry ⟨(ctx.chain c).len, by omega⟩ =
                (ctx.chain c).bdry (Fin.last (ctx.chain c).len) := rfl
            omega⟩)) :
    WordDuplicatorWins q u u A B := by
  let S := ctx.numChains
  let off : Fin (2 * S + 1 + 1) → ℕ := fun i =>
    if h0 : i.1 = 0 then 0
    else if hlast : i.1 = 2 * S + 1 then u.length
    else if hodd : i.1 % 2 = 1 then (ctx.chain ⟨i.1 / 2, by have := i.2; omega⟩).bdry 0
    else (ctx.chain ⟨i.1 / 2 - 1, by have := i.2; omega⟩).bdry (Fin.last _)
  have hoff_mono : Monotone off := by
    refine Fin.monotone_iff_le_succ.2 fun i => ?_
    dsimp only [off]
    by_cases hi0 : i.1 = 0
    · simp only [Fin.val_castSucc, Fin.val_succ, hi0, ↓reduceDIte]
      exact Nat.zero_le _
    · by_cases hi_last : i.1 = 2 * S
      · simp only [Fin.val_castSucc, Fin.val_succ, hi_last, show ¬ (2 * S = 0) by omega,
          show ¬ (2 * S = 2 * S + 1) by omega, ↓reduceDIte,
          show ¬ (2 * S % 2 = 1) by omega, show ¬ (2 * S + 1 = 0) by omega]
        exact (ctx.chain _).bdry_last_le
      · by_cases hodd : i.1 % 2 = 1
        · simp only [Fin.val_castSucc, Fin.val_succ, hi0, ↓reduceDIte,
            show ¬ (i.1 = 2 * S + 1) by omega, hodd,
            show ¬ (i.1 + 1 = 0) by omega, show ¬ (i.1 + 1 = 2 * S + 1) by omega,
            show ¬ ((i.1 + 1) % 2 = 1) by omega]
          have hidx : (⟨(i.1 + 1) / 2 - 1, by have := i.2; omega⟩ : Fin S) =
              ⟨i.1 / 2, by have := i.2; omega⟩ := Fin.ext (by simp; omega)
          rw [hidx]
          exact (ctx.chain _).bdry_le (Fin.zero_le _)
        · simp only [Fin.val_castSucc, Fin.val_succ, hi0, ↓reduceDIte,
            show ¬ (i.1 = 2 * S + 1) by omega, hodd,
            show ¬ (i.1 + 1 = 0) by omega, show ¬ (i.1 + 1 = 2 * S + 1) by omega,
            show (i.1 + 1) % 2 = 1 by omega]
          exact ctx.disjoint_lt ⟨i.1 / 2 - 1, by have := i.2; omega⟩
            ⟨(i.1 + 1) / 2, by have := i.2; omega⟩ (Fin.mk_lt_mk.2 (by omega))
  have hoff_le : ∀ i, off i ≤ u.length := fun i => by
    have := hoff_mono (Fin.le_last i)
    have hlast : off (Fin.last (2 * S + 1)) = u.length := by simp [off]
    omega
  let seg : Fin (2 * S + 1) → List Γ := fun i =>
    (u.drop (off i.castSucc)).take (off i.succ - off i.castSucc)
  have hseg_len : ∀ i : Fin (2 * S + 1), (seg i).length = off i.succ - off i.castSucc := by
    intro i
    dsimp only [seg]
    rw [List.length_take, List.length_drop, Nat.min_eq_left]
    have := hoff_le i.succ; omega
  have hflat : (List.ofFn seg).flatten = u := by
    have haux : ∀ (r : ℕ) (hr : r ≤ 2 * S + 1),
        (List.ofFn fun i : Fin r =>
          (u.drop (off ⟨i.1, by omega⟩)).take
            (off ⟨i.1 + 1, by omega⟩ - off ⟨i.1, by omega⟩)).flatten =
          u.take (off ⟨r, by omega⟩) := by
      intro r
      induction r with
      | zero =>
        intro _; simp [off]
      | succ r ih =>
        intro hr
        rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega)]
        have h1 : off ⟨r, by omega⟩ ≤ off ⟨r + 1, by omega⟩ :=
          hoff_mono (Fin.mk_le_mk.2 (by omega))
        have h2 : off ⟨r + 1, by omega⟩ ≤ u.length := hoff_le _
        refine List.ext_getElem ?_ fun idx hidx1 hidx2 => ?_
        · simp only [List.length_append, List.length_take, List.length_drop]; omega
        · have hl : (u.take (off ⟨r, by omega⟩)).length = off ⟨r, by omega⟩ := by
            rw [List.length_take, Nat.min_eq_left]; omega
          by_cases hlt : idx < off ⟨r, by omega⟩
          · rw [List.getElem_append_left (by omega), List.getElem_take, List.getElem_take]
          · rw [List.getElem_append_right (by omega), List.getElem_take, List.getElem_drop,
              List.getElem_take]
            congr 1; omega
    have hfull := haux (2 * S + 1) (le_refl _)
    have hlast : off ⟨2 * S + 1, by omega⟩ = u.length := by simp [off]
    rw [hlast, List.take_length] at hfull
    exact hfull
  have hsum : ∀ k : Fin (2 * S + 1),
      ((List.finRange k.1).map fun j => (seg ⟨j.1, by omega⟩).length).sum =
        off ⟨k.1, by omega⟩ := by
    rintro ⟨k, hk⟩
    induction k with
    | zero => simp [off]
    | succ k ih =>
      rw [List.finRange_succ_last, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, List.map_map]
      have hprev := ih (by omega)
      have hmap : (List.map ((fun j : Fin (k + 1) => (seg ⟨j.1, by omega⟩).length) ∘
          Fin.castSucc) (List.finRange k)).sum =
          ((List.finRange k).map fun j : Fin k => (seg ⟨j.1, by omega⟩).length).sum := rfl
      have hlen_k : (seg ⟨(Fin.last k).1, by omega⟩).length =
          off ⟨k + 1, by omega⟩ - off ⟨k, by omega⟩ := hseg_len ⟨k, by omega⟩
      rw [hmap, hprev, hlen_k]
      have hle_k : off ⟨k, by omega⟩ ≤ off ⟨k + 1, by omega⟩ :=
        hoff_mono (Fin.mk_le_mk.2 (show k ≤ k + 1 by omega))
      dsimp only at hle_k ⊢
      omega
  let segOf : Fin K → Fin (2 * S + 1) := fun p =>
    match inChain p with
    | some c => ⟨2 * c.1 + 1, by omega⟩
    | none =>
      let cnt := ((List.finRange S).filter fun c =>
        decide ((ctx.chain c).bdry (Fin.last (ctx.chain c).len) ≤ (A p).1)).length
      ⟨2 * cnt, by
        have hcnt : cnt ≤ S := by
          calc cnt ≤ (List.finRange S).length := List.length_filter_le _ _
            _ = S := List.length_finRange
        omega⟩
  have hsegOf_in : ∀ p : Fin K,
      off (segOf p).castSucc ≤ (A p).1 ∧ (A p).1 < off (segOf p).succ ∧
      off (segOf p).castSucc ≤ (B p).1 ∧ (B p).1 < off (segOf p).succ := by
    intro p
    cases hinc : inChain p with
    | some c =>
      have hA := hInA p c hinc
      have hB := hInB p c hinc
      have h1 : off (segOf p).castSucc = (ctx.chain c).bdry 0 := by
        dsimp only [segOf]; rw [hinc]; dsimp only [off]
        simp only [Fin.val_castSucc, show ¬ (2 * c.1 + 1 = 0) by omega,
          show ¬ (2 * c.1 + 1 = 2 * S + 1) by omega, ↓reduceDIte,
          show (2 * c.1 + 1) % 2 = 1 by omega]
        have hidx : (⟨(2 * c.1 + 1) / 2, by omega⟩ : Fin S) = c := Fin.ext (by dsimp only; omega)
        exact congrArg (fun x : Fin S => (ctx.chain x).bdry 0) hidx
      have h2 : off (segOf p).succ = (ctx.chain c).bdry (Fin.last _) := by
        dsimp only [segOf]; rw [hinc]; dsimp only [off]
        simp only [Fin.val_succ, show ¬ (2 * c.1 + 1 + 1 = 0) by omega,
          show ¬ (2 * c.1 + 1 + 1 = 2 * S + 1) by omega, ↓reduceDIte,
          show ¬ ((2 * c.1 + 1 + 1) % 2 = 1) by omega]
        have hidx : (⟨(2 * c.1 + 1 + 1) / 2 - 1, by omega⟩ : Fin S) = c :=
          Fin.ext (by dsimp only; omega)
        rw [hidx]
      rw [h1, h2]; exact ⟨hA.1, hA.2, hB.1, hB.2⟩
    | none =>
      rcases hExt p hinc with ⟨hAB, hout⟩
      rw [← hAB]
      let P : Fin S → Bool := fun c =>
        decide ((ctx.chain c).bdry (Fin.last (ctx.chain c).len) ≤ (A p).1)
      let cnt := ((List.finRange S).filter P).length
      have hcnt_le : cnt ≤ S := by
        calc cnt ≤ (List.finRange S).length := List.length_filter_le _ _
          _ = S := List.length_finRange
      have hdown : ∀ c₁ c₂ : Fin S, c₁ ≤ c₂ → P c₂ = true → P c₁ = true := by
        intro c₁ c₂ hle hP2
        have h2 := of_decide_eq_true hP2
        refine decide_eq_true (le_trans ?_ h2)
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact le_refl _
        · exact le_trans (ctx.disjoint_lt c₁ c₂ hlt) ((ctx.chain c₂).bdry_le (Fin.zero_le _))
      have hseg_eq : segOf p = ⟨2 * cnt, by omega⟩ := by
        dsimp only [segOf]; rw [hinc]
      have hlo : off (segOf p).castSucc ≤ (A p).1 := by
        rw [hseg_eq]; dsimp only [off]
        by_cases hc0 : cnt = 0
        · simp only [Fin.val_castSucc, hc0, Nat.mul_zero, ↓reduceDIte, Nat.zero_le]
        · simp only [Fin.val_castSucc, show ¬ (2 * cnt = 0) by omega,
            show ¬ (2 * cnt = 2 * S + 1) by omega, ↓reduceDIte,
            show ¬ (2 * cnt % 2 = 1) by omega]
          have hP : P ⟨cnt - 1, by omega⟩ = true := by
            by_contra hnot
            have hfalse : P ⟨cnt - 1, by omega⟩ = false := Bool.eq_false_iff.2 hnot
            have hsub : (List.finRange S).filter P ⊆ (List.finRange S).take (cnt - 1) := by
              intro x hx
              have hxP := (List.mem_filter.1 hx).2
              have hxc : x.1 < cnt - 1 := by
                by_contra hge
                have := hdown ⟨cnt - 1, by omega⟩ x (Fin.mk_le_mk.2 (by omega)) hxP
                rw [hfalse] at this; cases this
              rw [List.mem_iff_getElem]
              refine ⟨x.1, by rw [List.length_take, List.length_finRange]; omega, ?_⟩
              rw [List.getElem_take, List.getElem_finRange]
              exact Fin.ext rfl
            have hnodup : ((List.finRange S).filter P).Nodup :=
              (List.nodup_finRange S).filter P
            have hlen_le : cnt ≤ ((List.finRange S).take (cnt - 1)).length := by
              calc cnt = ((List.finRange S).filter P).toFinset.card :=
                    (List.toFinset_card_of_nodup hnodup).symm
                _ ≤ ((List.finRange S).take (cnt - 1)).toFinset.card :=
                    Finset.card_le_card fun x hx =>
                      List.mem_toFinset.2 (hsub (List.mem_toFinset.1 hx))
                _ ≤ ((List.finRange S).take (cnt - 1)).length := List.toFinset_card_le _
            rw [List.length_take, List.length_finRange, Nat.min_eq_left (by omega)] at hlen_le
            omega
          have hidx : (⟨2 * cnt / 2 - 1, by omega⟩ : Fin S) = ⟨cnt - 1, by omega⟩ :=
            Fin.ext (by simp)
          rw [hidx]
          exact of_decide_eq_true hP
      have hhi : (A p).1 < off (segOf p).succ := by
        rw [hseg_eq]; dsimp only [off]
        by_cases hcS : cnt = S
        · simp only [Fin.val_succ, show 2 * cnt + 1 = 2 * S + 1 by omega, ↓reduceDIte]
          exact (A p).2
        · simp only [Fin.val_succ, show ¬ (2 * cnt + 1 = 0) by omega,
            show ¬ (2 * cnt + 1 = 2 * S + 1) by omega, ↓reduceDIte,
            show (2 * cnt + 1) % 2 = 1 by omega]
          have hidx : (⟨(2 * cnt + 1) / 2, by omega⟩ : Fin S) = ⟨cnt, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [congrArg (fun x : Fin S => (ctx.chain x).bdry 0) hidx]
          have hP : P ⟨cnt, by omega⟩ = false := by
            by_contra hnot
            have htrue : P ⟨cnt, by omega⟩ = true := Bool.eq_true_of_not_eq_false hnot
            have hsub : (List.finRange S).take (cnt + 1) ⊆ (List.finRange S).filter P := by
              intro x hx
              rw [List.mem_filter]
              refine ⟨List.mem_of_mem_take hx, hdown x ⟨cnt, by omega⟩ ?_ htrue⟩
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
              rw [List.getElem_take, List.getElem_finRange]
              have hilt : i < cnt + 1 := by
                have := hi; rw [List.length_take, List.length_finRange] at this; omega
              exact Fin.le_def.2 (by simp; omega)
            have hnodup : ((List.finRange S).take (cnt + 1)).Nodup :=
              (List.nodup_finRange S).take
            have hlen_le : ((List.finRange S).take (cnt + 1)).length ≤ cnt := by
              calc ((List.finRange S).take (cnt + 1)).length
                  = ((List.finRange S).take (cnt + 1)).toFinset.card :=
                    (List.toFinset_card_of_nodup hnodup).symm
                _ ≤ ((List.finRange S).filter P).toFinset.card :=
                    Finset.card_le_card fun x hx =>
                      List.mem_toFinset.2 (hsub (List.mem_toFinset.1 hx))
                _ ≤ cnt := List.toFinset_card_le _
            rw [List.length_take, List.length_finRange, Nat.min_eq_left (by omega)] at hlen_le
            omega
          rcases hout ⟨cnt, by omega⟩ with hlt | hge
          · exact hlt
          · have : P ⟨cnt, by omega⟩ = true := decide_eq_true hge
            rw [hP] at this; cases this
      exact ⟨hlo, hhi, hlo, hhi⟩
  let segPs : Fin (2 * S + 1) → List (Fin K) := fun i =>
    (List.finRange K).filter fun p => decide (segOf p = i)
  let ksS : Fin (2 * S + 1) → ℕ := fun i => (segPs i).length
  let asS : ∀ i, Fin (ksS i) → Fin (seg i).length := fun i j =>
    let p := (segPs i)[j]
    have hsp : segOf p = i := of_decide_eq_true (List.mem_filter.1 (List.getElem_mem j.2)).2
    ⟨(A p).1 - off i.castSucc, by
      have h := hsegOf_in p; rw [hsp] at h; rw [hseg_len i]; omega⟩
  let bsS : ∀ i, Fin (ksS i) → Fin (seg i).length := fun i j =>
    let p := (segPs i)[j]
    have hsp : segOf p = i := of_decide_eq_true (List.mem_filter.1 (List.getElem_mem j.2)).2
    ⟨(B p).1 - off i.castSucc, by
      have h := hsegOf_in p; rw [hsp] at h; rw [hseg_len i]; omega⟩
  let locS : Fin K → Σ i : Fin (2 * S + 1), Fin (ksS i) := fun p =>
    have hmem : p ∈ segPs (segOf p) :=
      List.mem_filter.2 ⟨List.mem_finRange p, decide_eq_true rfl⟩
    ⟨segOf p, ⟨(segPs (segOf p)).idxOf p, List.idxOf_lt_length_iff.2 hmem⟩⟩
  have hwinS : ∀ i : Fin (2 * S + 1), WordDuplicatorWins q (seg i) (seg i) (asS i) (bsS i) := by
    intro i
    by_cases hodd : i.1 % 2 = 1
    · have hi2 := i.2
      let c : Fin S := ⟨i.1 / 2, by omega⟩
      have h1_off : off i.castSucc = (ctx.chain c).bdry 0 := by
        dsimp only [off]
        simp only [Fin.val_castSucc, show ¬ (i.1 = 0) by omega,
          show ¬ (i.1 = 2 * S + 1) by omega, ↓reduceDIte, hodd]
        rfl
      have hseg_eq : seg i = (ctx.chain c).word := by
        have h2 : off i.succ = (ctx.chain c).bdry (Fin.last _) := by
          dsimp only [off]
          simp only [Fin.val_succ, show ¬ (i.1 + 1 = 0) by omega,
            show ¬ (i.1 + 1 = 2 * S + 1) by omega, ↓reduceDIte,
            show ¬ ((i.1 + 1) % 2 = 1) by omega]
          have hidx : (⟨(i.1 + 1) / 2 - 1, by omega⟩ : Fin S) = c :=
            Fin.ext (by dsimp only [c]; omega)
          rw [hidx]
        unfold seg HomogChain.word HomogChain.slice
        rw [h1_off, h2]; rfl
      have hps_eq : segPs i = (List.finRange K).filter fun p => decide (inChain p = some c) := by
        dsimp only [segPs]
        congr 1; funext p
        cases hinc : inChain p with
        | none =>
          have : segOf p ≠ i := by
            intro heq
            have hval := congrArg Fin.val heq
            simp only [segOf, hinc] at hval
            omega
          simp [this]
        | some c' =>
          have hiff : segOf p = i ↔ c' = c := by
            simp only [segOf, hinc, Fin.ext_iff, c]
            omega
          by_cases hcc : c' = c <;> simp [hiff, hcc]
      have hw := hChainWin c
      have h1 := WordDuplicatorWins.of_eq hseg_eq q (asS i)
      have h2 := WordDuplicatorWins.of_eq hseg_eq q (bsS i)
      have ha_eq : (fun j : Fin (ksS i) =>
          (asS i j).cast (congrArg List.length hseg_eq)) =
          (fun j : Fin ((List.finRange K).filter fun p => decide (inChain p = some c)).length =>
            have hp := of_decide_eq_true (List.mem_filter.1 (List.getElem_mem j.2)).2
            (⟨(A ((List.finRange K).filter fun p => decide (inChain p = some c))[j]).1 -
              (ctx.chain c).bdry 0, by
                have hA := hInA _ c hp
                rw [Fin.getElem_fin]
                rw [HomogChain.word, (ctx.chain c).slice_length (Nat.zero_le _) (le_refl _)]
                have h0 : (ctx.chain c).bdry ⟨0, by omega⟩ = (ctx.chain c).bdry 0 := rfl
                have hL : (ctx.chain c).bdry ⟨(ctx.chain c).len, by omega⟩ =
                    (ctx.chain c).bdry (Fin.last (ctx.chain c).len) := rfl
                omega⟩ : Fin (ctx.chain c).word.length)) ∘
            (fun j => j.cast (congrArg List.length hps_eq)) := by
        funext j; apply Fin.ext
        simp only [asS, Fin.val_cast, Function.comp_apply, h1_off]
        have hget : (segPs i)[j.1]'j.2 =
            ((List.finRange K).filter fun p => decide (inChain p = some c))[j.1]'(by
              rw [← hps_eq]; exact j.2) := List.getElem_of_eq hps_eq j.2
        change (A ((segPs i)[j.1]'j.2)).1 - (ctx.chain c).bdry 0 =
          (A (((List.finRange K).filter fun p => decide (inChain p = some c))[j.1]'(by
            rw [← hps_eq]; exact j.2))).1 - (ctx.chain c).bdry 0
        rw [hget]
      have hb_eq : (fun j : Fin (ksS i) =>
          (bsS i j).cast (congrArg List.length hseg_eq)) =
          (fun j : Fin ((List.finRange K).filter fun p => decide (inChain p = some c)).length =>
            have hp := of_decide_eq_true (List.mem_filter.1 (List.getElem_mem j.2)).2
            (⟨(B ((List.finRange K).filter fun p => decide (inChain p = some c))[j]).1 -
              (ctx.chain c).bdry 0, by
                have hB := hInB _ c hp
                rw [Fin.getElem_fin]
                rw [HomogChain.word, (ctx.chain c).slice_length (Nat.zero_le _) (le_refl _)]
                have h0 : (ctx.chain c).bdry ⟨0, by omega⟩ = (ctx.chain c).bdry 0 := rfl
                have hL : (ctx.chain c).bdry ⟨(ctx.chain c).len, by omega⟩ =
                    (ctx.chain c).bdry (Fin.last (ctx.chain c).len) := rfl
                omega⟩ : Fin (ctx.chain c).word.length)) ∘
            (fun j => j.cast (congrArg List.length hps_eq)) := by
        funext j; apply Fin.ext
        simp only [bsS, Fin.val_cast, Function.comp_apply, h1_off]
        have hget : (segPs i)[j.1]'j.2 =
            ((List.finRange K).filter fun p => decide (inChain p = some c))[j.1]'(by
              rw [← hps_eq]; exact j.2) := List.getElem_of_eq hps_eq j.2
        change (B ((segPs i)[j.1]'j.2)).1 - (ctx.chain c).bdry 0 =
          (B (((List.finRange K).filter fun p => decide (inChain p = some c))[j.1]'(by
            rw [← hps_eq]; exact j.2))).1 - (ctx.chain c).bdry 0
        rw [hget]
      rw [ha_eq] at h1; rw [hb_eq] at h2
      exact (h1.trans
        (wordDuplicatorWins_comp_reindex (fun j => j.cast (congrArg List.length hps_eq)) hw)).trans
        h2.symm
    · -- Even segment: every pebble here is external, so `asS i = bsS i`!
      have heq : asS i = bsS i := by
        funext j; apply Fin.ext
        let p := (segPs i)[j]
        have hsp : segOf p = i :=
          of_decide_eq_true (List.mem_filter.1 (List.getElem_mem j.2)).2
        have hnone : inChain p = none := by
          cases hinc : inChain p with
          | none => rfl
          | some c =>
            have hval := congrArg Fin.val hsp
            simp only [segOf, hinc] at hval
            omega
        have hAB := (hExt p hnone).1
        simp only [asS, bsS, p, hAB]
      rw [heq]
      exact WordDuplicatorWins.refl q (seg i) (bsS i)
  have hmain := wordDuplicatorWins_list_append q (2 * S + 1) seg seg ksS asS bsS locS
    (fun p => (A p).cast (congrArg List.length hflat.symm))
    (fun p => (B p).cast (congrArg List.length hflat.symm))
    hwinS
    (fun p => by
      simp only [Fin.val_cast]
      rw [hsum (locS p).1]
      have hmem : p ∈ segPs (segOf p) :=
        List.mem_filter.2 ⟨List.mem_finRange p, decide_eq_true rfl⟩
      have hget : (segPs (segOf p))[(segPs (segOf p)).idxOf p]'(List.idxOf_lt_length_iff.2 hmem) =
          p := List.getElem_idxOf (List.idxOf_lt_length_iff.2 hmem)
      have hin := (hsegOf_in p).1
      change (A p).1 = off (segOf p).castSucc +
        ((A ((segPs (segOf p))[(segPs (segOf p)).idxOf p]'(List.idxOf_lt_length_iff.2 hmem))).1 -
          off (segOf p).castSucc)
      rw [hget]; omega)
    (fun p => by
      simp only [Fin.val_cast]
      rw [hsum (locS p).1]
      have hmem : p ∈ segPs (segOf p) :=
        List.mem_filter.2 ⟨List.mem_finRange p, decide_eq_true rfl⟩
      have hget : (segPs (segOf p))[(segPs (segOf p)).idxOf p]'(List.idxOf_lt_length_iff.2 hmem) =
          p := List.getElem_idxOf (List.idxOf_lt_length_iff.2 hmem)
      have hin := (hsegOf_in p).2.2.1
      change (B p).1 = off (segOf p).castSucc +
        ((B ((segPs (segOf p))[(segPs (segOf p)).idxOf p]'(List.idxOf_lt_length_iff.2 hmem))).1 -
          off (segOf p).castSucc)
      rw [hget]; omega)
  exact ((WordDuplicatorWins.of_eq hflat.symm q A).trans hmain).trans
    (WordDuplicatorWins.of_eq hflat.symm q B).symm

/-! ## Canonical 1-pebble and 2-pebble representatives on a `HomogChain` -/

/-- Any `1`-pebble rank-`q` type realized in some block `i₀` of `ch : HomogChain u (q + 2)` is
realized in every block `i` of `ch`. -/
theorem HomogChain.exists_of_rankType1 {Γ : Type*} {u : List Γ} {q : ℕ}
    (ch : HomogChain u (q + 2)) {i₀ : Fin ch.len}
    {x₀ : Fin (ch.block i₀).length} (i : Fin ch.len) :
    ∃ x : Fin (ch.block i).length,
      WordDuplicatorWins (q + 1) (ch.block i₀) (ch.block i) ![x₀] ![x] := by
  have h0 : WordDuplicatorWins (q + 2) (ch.block i₀) (ch.block i) Fin.elim0 Fin.elim0 :=
    ch.slice_ef_elim0 (by omega) (by omega) (by omega) (by omega)
  obtain ⟨x, hx⟩ := h0.forth x₀
  refine ⟨x, ?_⟩
  have h1 : Fin.snoc (Fin.elim0 : Fin 0 → Fin (ch.block i₀).length) x₀ = ![x₀] := by
    funext j; fin_cases j; rfl
  have h2 : Fin.snoc (Fin.elim0 : Fin 0 → Fin (ch.block i).length) x = ![x] := by
    funext j; fin_cases j; rfl
  rwa [h1, h2] at hx

/-- Simultaneous `2`-pebble representatives `(x, y)` in every block `i` of `ch : HomogChain u (q+2)`
matching a fixed pair `(x₀, y₀)` in block `i₀` up to `q`-round EF equivalence. -/
theorem HomogChain.exists_pair_of_ref {Γ : Type*} {u : List Γ} {q : ℕ}
    (ch : HomogChain u (q + 2)) {i₀ : Fin ch.len}
    (x₀ y₀ : Fin (ch.block i₀).length) (i : Fin ch.len) :
    ∃ xy : Fin (ch.block i).length × Fin (ch.block i).length,
      WordDuplicatorWins q (ch.block i₀) (ch.block i) ![x₀, y₀] ![xy.1, xy.2] := by
  obtain ⟨x, hx⟩ := ch.exists_of_rankType1 (x₀ := x₀) i
  obtain ⟨y, hy⟩ := hx.forth y₀
  refine ⟨(x, y), ?_⟩
  have h1 : Fin.snoc (![x₀] : Fin 1 → Fin (ch.block i₀).length) y₀ = ![x₀, y₀] := by
    funext j; fin_cases j <;> rfl
  have h2 : Fin.snoc (![x] : Fin 1 → Fin (ch.block i).length) y = ![x, y] := by
    funext j; fin_cases j <;> rfl
  rwa [h1, h2] at hy

end Papers.arxiv_2301_09234
