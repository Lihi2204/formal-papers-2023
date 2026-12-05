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

public import Papers.arxiv_2301_09234.FOMono
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# Active Band Trichotomy, Band Ordering, and Convex Window Slice Decomposition

This module builds on `FOMono` to prove the band trichotomy between active types, decompose any
finite set of realizable active types into strictly ordered synchronized bands, and apply
`OrderBands.windowSlice_partition` inside each band to obtain convex gaps and `48`-block-localized
slices.

## Main definitions

* `Papers.arxiv_2301_09234.PrimAt`: primary block-index relation for a realization of `α`.
* `Papers.arxiv_2301_09234.ActiveLt`, `Papers.arxiv_2301_09234.ActiveSync`: strict band
  ordering and `48`-block synchronization between two active types.
* `Papers.arxiv_2301_09234.BandData`: a nonempty synchronized band of active types sharing a
  primary chain and scan direction.
* `Papers.arxiv_2301_09234.bandRealSet`, `bandBlockSet`, `bandStepIndices`, `bandSliceSet`:
  band realization sets, prefix-maximum step indices, and convex slice sets.

## Main results

* `Papers.arxiv_2301_09234.active_band_trichotomy`: any two active types are either strictly
  ordered (`ActiveLt`) or synchronized (`ActiveSync`).
* `Papers.arxiv_2301_09234.exists_band_decomp`: decomposition of any realizable active type set
  into strictly ordered synchronized bands.
* `Papers.arxiv_2301_09234.band_gap_excludes_active`: open gaps between consecutive bands contain
  no interior active realizations.
* `Papers.arxiv_2301_09234.band_slice_partition`: convex ordering and `48`-block primary-chain
  localization on each prefix-maximum step slice of a band.
-/

public section

namespace Papers.arxiv_2301_09234

open FirstOrder FirstOrder.Language Cslib.Logic.WordMSO Cslib.Logic.FO

/-! ## Primary coordinate extraction and disjoint-box inequality -/

/-- If `p` realizes `α` at margin `loB` and `α.coordChain k = some c`, then coordinate `k` of `p`
lands in a block of `c` within margin `loB`. -/
theorem ActiveSpec.realizes_coord_block {Γ : Type*} {u : List Γ} {q E loB : ℕ}
    {ctx : MultiChainCtx u (q + 2)} {extPos : Fin E → Fin u.length}
    {α : ActiveSpec Γ q ctx.numChains E} {p : Fin u.length × Fin u.length}
    (hp : α.RealizesMargin ctx extPos loB p) (k : Fin 2) {c : Fin ctx.numChains}
    (hc : α.coordChain k = some c) :
    ∃ (i : Fin (ctx.chain c).len) (o : Fin ((ctx.chain c).block i).length),
      InMargin (ctx.chain c) loB i ∧ (if k = 1 then p.2 else p.1) = ctx.posOf c i o := by
  cases α with
  | rect c₁ c₂ hne τ₁ τ₂ =>
    rcases hp with ⟨i, j, ox, oy, hi, hj, hp1, hp2, _, _⟩
    fin_cases k
    · rcases Option.some.inj hc with rfl; exact ⟨i, ox, hi, hp1⟩
    · rcases Option.some.inj hc with rfl; exact ⟨j, oy, hj, hp2⟩
  | upperTri c' τ₁ τ₂ =>
    rcases hp with ⟨i, j, ox, oy, hi, hj, _, hp1, hp2, _, _⟩
    fin_cases k
    · rcases Option.some.inj hc with rfl; exact ⟨i, ox, hi, hp1⟩
    · rcases Option.some.inj hc with rfl; exact ⟨j, oy, hj, hp2⟩
  | lowerTri c' τ₁ τ₂ =>
    rcases hp with ⟨i, j, ox, oy, hi, hj, _, hp1, hp2, _, _⟩
    fin_cases k
    · rcases Option.some.inj hc with rfl; exact ⟨i, ox, hi, hp1⟩
    · rcases Option.some.inj hc with rfl; exact ⟨j, oy, hj, hp2⟩
  | diag c' τ =>
    rcases hp with ⟨i, ox, oy, hi, hp1, hp2, _⟩
    fin_cases k
    · rcases Option.some.inj hc with rfl; exact ⟨i, ox, hi, hp1⟩
    · rcases Option.some.inj hc with rfl; exact ⟨i, oy, hi, hp2⟩
  | adjUp c' τ₁ τ₂ =>
    rcases hp with ⟨i, j, ox, oy, hi, hj, _, hp1, hp2, _, _⟩
    fin_cases k
    · rcases Option.some.inj hc with rfl; exact ⟨i, ox, hi, hp1⟩
    · rcases Option.some.inj hc with rfl; exact ⟨j, oy, hj, hp2⟩
  | adjDown c' τ₁ τ₂ =>
    rcases hp with ⟨i, j, ox, oy, hi, hj, _, hp1, hp2, _, _⟩
    fin_cases k
    · rcases Option.some.inj hc with rfl; exact ⟨i, ox, hi, hp1⟩
    · rcases Option.some.inj hc with rfl; exact ⟨j, oy, hj, hp2⟩
  | extRight c' e τ =>
    rcases hp with ⟨i, ox, hi, hp1, _, _⟩
    fin_cases k
    · rcases Option.some.inj hc with rfl; exact ⟨i, ox, hi, hp1⟩
    · cases hc
  | extLeft c' e τ =>
    rcases hp with ⟨j, oy, hj, _, hp2, _⟩
    fin_cases k
    · cases hc
    · rcases Option.some.inj hc with rfl; exact ⟨j, oy, hj, hp2⟩

/-- If `p` realizes `α` and `α.coordChain k = none`, then coordinate `k` of `p` equals an external
position `extPos e`. -/
theorem ActiveSpec.realizes_coord_ext {Γ : Type*} {u : List Γ} {q E loB : ℕ}
    {ctx : MultiChainCtx u (q + 2)} {extPos : Fin E → Fin u.length}
    {α : ActiveSpec Γ q ctx.numChains E} {p : Fin u.length × Fin u.length}
    (hp : α.RealizesMargin ctx extPos loB p) (k : Fin 2)
    (hc : α.coordChain k = none) :
    ∃ e : Fin E, (if k = 1 then p.2 else p.1) = extPos e := by
  cases α with
  | rect _ _ _ _ _ | upperTri _ _ _ | lowerTri _ _ _ | diag _ _ | adjUp _ _ _ | adjDown _ _ _ =>
    fin_cases k <;> cases hc
  | extRight c' e τ =>
    rcases hp with ⟨_, _, _, _, hp2, _⟩
    fin_cases k
    · cases hc
    · exact ⟨e, hp2⟩
  | extLeft c' e τ =>
    rcases hp with ⟨_, _, _, hp1, _, _⟩
    fin_cases k
    · exact ⟨e, hp1⟩
    · cases hc

/-- Primary block index `i` of a pair `p` with respect to `info : α.PrimInfo`. -/
@[expose] def PrimAt {Γ Ω : Type*} [Finite Γ] [Fintype Ω]
    {I : TwoDimFOInterp Γ Ω} {u : List Γ} {E : ℕ}
    {ctx : MultiChainCtx u (I.qRank + 2)} {extPos : Fin E → Fin u.length}
    {α : ActiveSpec Γ I.qRank ctx.numChains E}
    (info : α.PrimInfo I ctx extPos)
    (p : Fin u.length × Fin u.length) (i : Fin (ctx.chain info.chain).len) : Prop :=
  ∃ o : Fin ((ctx.chain info.chain).block i).length,
    (if info.useSecond then p.2 else p.1) = ctx.posOf info.chain i o

/-- Every realization of `α` at margin `loB` has a primary block index in margin `loB`. -/
theorem ActiveSpec.PrimInfo.exists_primAt {Γ Ω : Type*} [Finite Γ] [Fintype Ω]
    {I : TwoDimFOInterp Γ Ω} {u : List Γ} {E loB : ℕ}
    {ctx : MultiChainCtx u (I.qRank + 2)} {extPos : Fin E → Fin u.length}
    {α : ActiveSpec Γ I.qRank ctx.numChains E}
    (info : α.PrimInfo I ctx extPos) {p : Fin u.length × Fin u.length}
    (hp : α.RealizesMargin ctx extPos loB p) :
    ∃ i : Fin (ctx.chain info.chain).len,
      InMargin (ctx.chain info.chain) loB i ∧ PrimAt info p i := by
  have hk := α.realizes_coord_block hp (if info.useSecond then 1 else 0) info.coordChain_eq
  rcases hk with ⟨i, o, hi, hpo⟩
  refine ⟨i, hi, o, ?_⟩
  cases h : info.useSecond <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hpo ⊢
  · exact hpo
  · exact hpo

/-- Uniqueness of the primary block index of `p`. -/
theorem ActiveSpec.PrimInfo.primAt_unique {Γ Ω : Type*} [Finite Γ] [Fintype Ω]
    {I : TwoDimFOInterp Γ Ω} {u : List Γ} {E : ℕ}
    {ctx : MultiChainCtx u (I.qRank + 2)} {extPos : Fin E → Fin u.length}
    {α : ActiveSpec Γ I.qRank ctx.numChains E}
    (info : α.PrimInfo I ctx extPos) {p : Fin u.length × Fin u.length}
    {i₁ i₂ : Fin (ctx.chain info.chain).len}
    (h₁ : PrimAt info p i₁) (h₂ : PrimAt info p i₂) : i₁ = i₂ := by
  rcases h₁ with ⟨o₁, ho₁⟩
  rcases h₂ with ⟨o₂, ho₂⟩
  exact ctx.posOf_block_eq info.chain (ho₁.symm.trans ho₂)

/-- Two realizations with disjoint boxes on a chain used by `α` are unequal. -/
private theorem pair_ne_of_disjoint_box {Γ : Type*} {u : List Γ} {q E : ℕ}
    {ctx : MultiChainCtx u (q + 2)} {extPos : Fin E → Fin u.length}
    (hext : ∀ e, ctx.IsExtPos (extPos e))
    {α β : ActiveSpec Γ q ctx.numChains E}
    {p r : Fin u.length × Fin u.length}
    (_hp : α.RealizesMargin ctx extPos 2 p) (hr : β.RealizesMargin ctx extPos 2 r)
    {c : Fin ctx.numChains} {lo₁ hi₁ lo₂ hi₂ : ℕ}
    (huse : α.usesChain c)
    (hb₁ : α.InChainBox ctx p c lo₁ hi₁) (hb₂ : β.InChainBox ctx r c lo₂ hi₂)
    (hdisj : hi₁ < lo₂ ∨ hi₂ < lo₁) : p ≠ r := by
  intro heq
  subst heq
  have hcoord : ∀ (k : Fin 2), α.coordChain k = some c → False := by
    intro k hk
    have hpi : ∃ (i₁ : Fin (ctx.chain c).len) (o₁ : Fin ((ctx.chain c).block i₁).length),
        (if k = 1 then p.2 else p.1) = ctx.posOf c i₁ o₁ ∧ lo₁ ≤ i₁.1 ∧ i₁.1 ≤ hi₁ := by
      fin_cases k
      · exact hb₁.1 hk
      · exact hb₁.2 hk
    rcases hpi with ⟨i₁, o₁, hp₁, hlo₁, hhi₁⟩
    cases hβ : β.coordChain k with
    | none =>
      rcases β.realizes_coord_ext hr k hβ with ⟨e, he⟩
      exact ctx.posOf_ne_ext (hext e) c i₁ o₁ (hp₁.symm.trans he)
    | some c' =>
      by_cases hcc : c' = c
      · subst hcc
        have hri : ∃ (i₂ : Fin (ctx.chain c').len) (o₂ : Fin ((ctx.chain c').block i₂).length),
            (if k = 1 then p.2 else p.1) = ctx.posOf c' i₂ o₂ ∧ lo₂ ≤ i₂.1 ∧ i₂.1 ≤ hi₂ := by
          fin_cases k
          · exact hb₂.1 hβ
          · exact hb₂.2 hβ
        rcases hri with ⟨i₂, o₂, hp₂, hlo₂, hhi₂⟩
        have hEq := ctx.posOf_block_eq c' (hp₁.symm.trans hp₂)
        subst hEq; omega
      · rcases β.realizes_coord_block hr k hβ with ⟨i₂, o₂, _, hp₂⟩
        exact ctx.posOf_ne_of_ne_chain (Ne.symm hcc) i₁ o₁ i₂ o₂ (hp₁.symm.trans hp₂)
  rcases huse with h0 | h1
  · exact hcoord 0 h0
  · exact hcoord 1 h1

/-- Wrapper around `ActiveSpec.ef_equiv_pair_sep` transferring `I.relLt u` in both directions. -/
private theorem relLt_iff_of_box_sep {Γ Ω : Type*} [Finite Γ] [Fintype Ω]
    (I : TwoDimFOInterp Γ Ω) {u : List Γ} {E : ℕ}
    (ctx : MultiChainCtx u (I.qRank + 2)) (extPos : Fin E → Fin u.length)
    (hext : ∀ e, ctx.IsExtPos (extPos e))
    {α β : ActiveSpec Γ I.qRank ctx.numChains E}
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
    (I.relLt u p₁ q₁ ↔ I.relLt u p₂ q₂) ∧ (I.relLt u q₁ p₁ ↔ I.relLt u q₂ p₂) := by
  have hef := ActiveSpec.ef_equiv_pair_sep ctx extPos hext hp₁ hp₂ hq₁ hq₂ hsep
  have hswap := wordDuplicatorWins_comp_reindex (![2, 3, 0, 1] : Fin 4 → Fin 4) hef
  have h1 : (![p₁.1, p₁.2, q₁.1, q₁.2] ∘ ![2, 3, 0, 1]) = ![q₁.1, q₁.2, p₁.1, p₁.2] := by
    funext k; fin_cases k <;> rfl
  have h2 : (![p₂.1, p₂.2, q₂.1, q₂.2] ∘ ![2, 3, 0, 1]) = ![q₂.1, q₂.2, p₂.1, p₂.2] := by
    funext k; fin_cases k <;> rfl
  rw [h1, h2] at hswap
  exact ⟨I.relLt_iff_of_ef (le_refl _) hef, I.relLt_iff_of_ef (le_refl _) hswap⟩

/-! ## `ActiveLt`, `ActiveSync`, and the Band Trichotomy Theorem -/

/-- Strict band order: every interior (`bandBuf = 52`) realization of `α` precedes every interior
realization of `β` under `I.relLt u`. -/
@[expose] def ActiveLt {Γ Ω : Type*} [Fintype Ω]
    (I : TwoDimFOInterp Γ Ω) {u : List Γ} {E : ℕ}
    (ctx : MultiChainCtx u (I.qRank + 2)) (extPos : Fin E → Fin u.length)
    (α β : ActiveSpec Γ I.qRank ctx.numChains E) : Prop :=
  ∀ p q, α.RealizesMargin ctx extPos bandBuf p → β.RealizesMargin ctx extPos bandBuf q →
    I.relLt u p q

/-- Synchronization of two active types: identical primary chain and direction, with mutual
`bandGap = 48` monotonicity on `[bandBuf, len - bandBuf)`. -/
@[expose] def ActiveSync {Γ Ω : Type*} [Finite Γ] [Fintype Ω]
    (I : TwoDimFOInterp Γ Ω) {u : List Γ} {E : ℕ}
    (ctx : MultiChainCtx u (I.qRank + 2)) (extPos : Fin E → Fin u.length)
    {α β : ActiveSpec Γ I.qRank ctx.numChains E}
    (iα : α.PrimInfo I ctx extPos) (iβ : β.PrimInfo I ctx extPos) : Prop :=
  iα.chain = iβ.chain ∧ iα.desc = iβ.desc ∧
  (∀ {p q : Fin u.length × Fin u.length}
      {i : Fin (ctx.chain iα.chain).len} {j : Fin (ctx.chain iβ.chain).len},
    α.RealizesMargin ctx extPos bandBuf p → β.RealizesMargin ctx extPos bandBuf q →
    PrimAt iα p i → PrimAt iβ q j → i.1 + bandGap ≤ j.1 →
    (if iα.desc then I.relLt u q p else I.relLt u p q)) ∧
  (∀ {p q : Fin u.length × Fin u.length}
      {i : Fin (ctx.chain iα.chain).len} {j : Fin (ctx.chain iβ.chain).len},
    α.RealizesMargin ctx extPos bandBuf p → β.RealizesMargin ctx extPos bandBuf q →
    PrimAt iα p i → PrimAt iβ q j → j.1 + bandGap ≤ i.1 →
    (if iα.desc then I.relLt u p q else I.relLt u q p))

/-- **Active Band Trichotomy**: any two realizable active types `α, β` (with `PrimInfo` and
realizations in `I.dom u`) satisfy either `ActiveLt α β`, `ActiveLt β α`, or `ActiveSync`. -/
theorem active_band_trichotomy {Γ Ω : Type*} [Finite Γ] [Fintype Ω]
    (I : TwoDimFOInterp Γ Ω) {u : List Γ} (hvalid : ∃ v, I.Represents u v) {E : ℕ}
    (ctx : MultiChainCtx u (I.qRank + 2)) (hlen : ∀ c, chainMinLen ≤ (ctx.chain c).len)
    (extPos : Fin E → Fin u.length) (hext : ∀ e, ctx.IsExtPos (extPos e))
    {α β : ActiveSpec Γ I.qRank ctx.numChains E}
    (iα : α.PrimInfo I ctx extPos) (iβ : β.PrimInfo I ctx extPos)
    (hdomα : ∀ p, α.RealizesMargin ctx extPos 2 p → p ∈ I.dom u)
    (hdomβ : ∀ q, β.RealizesMargin ctx extPos 2 q → q ∈ I.dom u) :
    ActiveLt I ctx extPos α β ∨ ActiveLt I ctx extPos β α ∨ ActiveSync I ctx extPos iα iβ := by
  let _ := domElemLinearOrder I hvalid
  let cα := iα.chain
  let cβ := iβ.chain
  have hmα : 256 ≤ (ctx.chain iα.chain).len := chainMinLen_eq ▸ hlen iα.chain
  have hmβ : 256 ≤ (ctx.chain iβ.chain).len := chainMinLen_eq ▸ hlen iβ.chain
  let sP : ∀ c : Fin ctx.numChains, Fin (ctx.chain c).len := fun c =>
    ⟨14, by have := hlen c; rw [chainMinLen_eq] at this; omega⟩
  let sQ : ∀ c : Fin ctx.numChains, Fin (ctx.chain c).len := fun c =>
    ⟨16, by have := hlen c; rw [chainMinLen_eq] at this; omega⟩
  have hsP : ∀ c, 12 ≤ (sP c).1 ∧ (sP c).1 + 12 < (ctx.chain c).len := fun c => by
    have := hlen c; dsimp only [sP]; rw [chainMinLen_eq] at this; omega
  have hsQ : ∀ c, 12 ≤ (sQ c).1 ∧ (sQ c).1 + 12 < (ctx.chain c).len := fun c => by
    have := hlen c; dsimp only [sQ]; rw [chainMinLen_eq] at this; omega
  let tPL : Fin (ctx.chain iα.chain).len := ⟨22, by omega⟩
  let tPR : Fin (ctx.chain iα.chain).len :=
    ⟨(ctx.chain iα.chain).len - 22, by omega⟩
  let tQL : Fin (ctx.chain iβ.chain).len := ⟨30, by omega⟩
  let tQR : Fin (ctx.chain iβ.chain).len :=
    ⟨(ctx.chain iβ.chain).len - 30, by omega⟩
  obtain ⟨pL, opL, hpL_r, hpL_p, hpL_b, hpL_o⟩ :=
    iα.box_witness 12 (by omega) tPL (by dsimp only [tPL]; omega) sP hsP
  obtain ⟨pR, opR, hpR_r, hpR_p, hpR_b, hpR_o⟩ :=
    iα.box_witness 12 (by omega) tPR (by dsimp only [tPR]; omega) sP hsP
  obtain ⟨qL, oqL, hqL_r, hqL_p, hqL_b, hqL_o⟩ :=
    iβ.box_witness 12 (by omega) tQL (by dsimp only [tQL]; omega) sQ hsQ
  obtain ⟨qR, oqR, hqR_r, hqR_p, hqR_b, hqR_o⟩ :=
    iβ.box_witness 12 (by omega) tQR (by dsimp only [tQR]; omega) sQ hsQ
  let pMin : DomElem I u :=
    if iα.desc then ⟨pR, hdomα pR (hpR_r.mono (by omega))⟩
    else ⟨pL, hdomα pL (hpL_r.mono (by omega))⟩
  let pMax : DomElem I u :=
    if iα.desc then ⟨pL, hdomα pL (hpL_r.mono (by omega))⟩
    else ⟨pR, hdomα pR (hpR_r.mono (by omega))⟩
  let qMin : DomElem I u :=
    if iβ.desc then ⟨qR, hdomβ qR (hqR_r.mono (by omega))⟩
    else ⟨qL, hdomβ qL (hqL_r.mono (by omega))⟩
  let qMax : DomElem I u :=
    if iβ.desc then ⟨qL, hdomβ qL (hqL_r.mono (by omega))⟩
    else ⟨qR, hdomβ qR (hqR_r.mono (by omega))⟩
  have hp_bounds : ∀ {p : Fin u.length × Fin u.length}
      (hp : α.RealizesMargin ctx extPos bandBuf p),
      pMin < ⟨p, hdomα p (hp.mono (by rw [bandBuf_eq]; omega))⟩ ∧
      ⟨p, hdomα p (hp.mono (by rw [bandBuf_eq]; omega))⟩ < pMax := by
    intro p hp
    obtain ⟨i, hi, oi, hpi⟩ := iα.exists_primAt hp
    have hL := iα.self_mono hpL_r (hp.mono (by rw [bandBuf_eq]; omega)) hpL_p hpi
      (by have := hi.1; dsimp only [tPL]; rw [bandBuf_eq] at this; omega)
    have hR := iα.self_mono (hp.mono (by rw [bandBuf_eq]; omega)) hpR_r hpi hpR_p
      (by have := hi.2; dsimp only [tPR]; rw [bandBuf_eq] at this; omega)
    cases hd : iα.desc <;> simp only [pMin, pMax, hd, Bool.false_eq_true, ↓reduceIte] at hL hR ⊢
    · exact ⟨hL, hR⟩
    · exact ⟨hR, hL⟩
  have hq_bounds : ∀ {q : Fin u.length × Fin u.length}
      (hq : β.RealizesMargin ctx extPos bandBuf q),
      qMin < ⟨q, hdomβ q (hq.mono (by rw [bandBuf_eq]; omega))⟩ ∧
      ⟨q, hdomβ q (hq.mono (by rw [bandBuf_eq]; omega))⟩ < qMax := by
    intro q hq
    obtain ⟨j, hj, oj, hqj⟩ := iβ.exists_primAt hq
    have hL := iβ.self_mono hqL_r (hq.mono (by rw [bandBuf_eq]; omega)) hqL_p hqj
      (by have := hj.1; dsimp only [tQL]; rw [bandBuf_eq] at this; omega)
    have hR := iβ.self_mono (hq.mono (by rw [bandBuf_eq]; omega)) hqR_r hqj hqR_p
      (by have := hj.2; dsimp only [tQR]; rw [bandBuf_eq] at this; omega)
    cases hd : iβ.desc <;> simp only [qMin, qMax, hd, Bool.false_eq_true, ↓reduceIte] at hL hR ⊢
    · exact ⟨hL, hR⟩
    · exact ⟨hR, hL⟩
  -- Case A: `pMax < qMin`.
  by_cases hA : pMax < qMin
  · left
    intro p q hp hq
    exact lt_trans (lt_trans (hp_bounds hp).2 hA) (hq_bounds hq).1
  -- Case B: `qMax < pMin`.
  by_cases hB : qMax < pMin
  · right; left
    intro q p hq hp
    exact lt_trans (lt_trans (hq_bounds hq).2 hB) (hp_bounds hp).1
  -- Case C: `qMin ≤ pMax` and `pMin ≤ qMax`; since boxes on `cα` are disjoint, both are strict!
  have huseα : α.usesChain cα := by
    have hc := iα.coordChain_eq
    cases h : iα.useSecond <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hc
    · exact Or.inl hc
    · exact Or.inr hc
  have hne_end : ∀ (b₁ b₂ : Bool),
      (if b₁ then pR else pL) ≠ (if b₂ then qR else qL) := by
    intro b₁ b₂
    have hpb : ∃ lo₁ hi₁, α.InChainBox ctx (if b₁ then pR else pL) cα lo₁ hi₁ ∧
        ((lo₁ = 20 ∧ hi₁ = 24) ∨
         (lo₁ = (ctx.chain iα.chain).len - 24 ∧ hi₁ = (ctx.chain iα.chain).len - 20)) := by
      cases b₁
      · exact ⟨20, 24, hpL_b, Or.inl ⟨rfl, rfl⟩⟩
      · have hlo : tPR.1 - 2 = (ctx.chain iα.chain).len - 24 := by
          dsimp only [tPR]; omega
        have hhi : tPR.1 + 2 = (ctx.chain iα.chain).len - 20 := by
          dsimp only [tPR]; omega
        exact ⟨_, _, by rwa [hlo, hhi] at hpR_b, Or.inr ⟨rfl, rfl⟩⟩
    have hpr : α.RealizesMargin ctx extPos 2 (if b₁ then pR else pL) := by
      cases b₁ <;> [exact hpL_r.mono (by omega); exact hpR_r.mono (by omega)]
    have hqr : β.RealizesMargin ctx extPos 2 (if b₂ then qR else qL) := by
      cases b₂ <;> [exact hqL_r.mono (by omega); exact hqR_r.mono (by omega)]
    rcases hpb with ⟨lo₁, hi₁, hpb₁, hcase₁⟩
    by_cases hcc : cα = cβ
    · have hlen_eq : (ctx.chain iα.chain).len = (ctx.chain iβ.chain).len := by
        dsimp only [cα, cβ] at hcc; rw [hcc]
      cases b₂
      · have hqb' : β.InChainBox ctx qL cα (tQL.1 - 2) (tQL.1 + 2) := by rwa [hcc]
        refine pair_ne_of_disjoint_box hext hpr hqr huseα hpb₁ hqb' ?_
        rcases hcase₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          (dsimp only [tQL]; omega)
      · have hqb' : β.InChainBox ctx qR cα (tQR.1 - 2) (tQR.1 + 2) := by rwa [hcc]
        refine pair_ne_of_disjoint_box hext hpr hqr huseα hpb₁ hqb' ?_
        rcases hcase₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          (dsimp only [tQR]; omega)
    · have hqb : β.InChainBox ctx (if b₂ then qR else qL) cα 16 16 := by
        cases b₂ <;> [exact hqL_o cα hcc; exact hqR_o cα hcc]
      refine pair_ne_of_disjoint_box hext hpr hqr huseα hpb₁ hqb ?_
      rcases hcase₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (omega)
  have hqMin_lt_pMax : qMin < pMax := by
    have hle : qMin ≤ pMax := not_lt.1 hA
    have hne : qMin ≠ pMax := fun h => by
      have hv : qMin.val = pMax.val := congrArg DomElem.val h
      cases hd1 : iα.desc <;> cases hd2 : iβ.desc <;>
        simp only [pMax, qMin, hd1, hd2, Bool.false_eq_true, ↓reduceIte] at hv
      · exact hne_end true false hv.symm
      · exact hne_end true true hv.symm
      · exact hne_end false false hv.symm
      · exact hne_end false true hv.symm
    exact lt_of_le_of_ne hle hne
  have hpMin_lt_qMax : pMin < qMax := by
    have hle : pMin ≤ qMax := not_lt.1 hB
    have hne : pMin ≠ qMax := fun h => by
      have hv : pMin.val = qMax.val := congrArg DomElem.val h
      cases hd1 : iα.desc <;> cases hd2 : iβ.desc <;>
        simp only [pMin, qMax, hd1, hd2, Bool.false_eq_true, ↓reduceIte] at hv
      · exact hne_end false true hv
      · exact hne_end false false hv
      · exact hne_end true true hv
      · exact hne_end true false hv
    exact lt_of_le_of_ne hle hne
  -- Subcase C1: `cα ≠ cβ` → all four `(p, q)` endpoint pairs have identical relative box order!
  by_cases hcc : cα = cβ
  swap
  · exfalso
    have hsep_all : ∀ (b₁ b₂ b₁' b₂' : Bool),
        I.relLt u (if b₁ then pR else pL) (if b₂ then qR else qL) ↔
        I.relLt u (if b₁' then pR else pL) (if b₂' then qR else qL) := by
      intro b₁ b₂ b₁' b₂'
      refine (relLt_iff_of_box_sep I ctx extPos hext
        (by cases b₁ <;> [exact hpL_r.mono (by omega); exact hpR_r.mono (by omega)])
        (by cases b₁' <;> [exact hpL_r.mono (by omega); exact hpR_r.mono (by omega)])
        (by cases b₂ <;> [exact hqL_r.mono (by omega); exact hqR_r.mono (by omega)])
        (by cases b₂' <;> [exact hqL_r.mono (by omega); exact hqR_r.mono (by omega)])
        fun c _ _ => ?_).1
      by_cases hc1 : c = cα
      · subst hc1
        right
        have hboxP : ∀ b : Bool, ∃ lo hi,
            α.InChainBox ctx (if b then pR else pL) cα lo hi ∧ 20 ≤ lo := fun b => by
          cases b
          · exact ⟨20, 24, hpL_b, by omega⟩
          · exact ⟨tPR.1 - 2, tPR.1 + 2, hpR_b,
              by dsimp only [tPR]; omega⟩
        rcases hboxP b₁ with ⟨lo₁, hi₁, h1, hlo1⟩
        rcases hboxP b₁' with ⟨lo₁', hi₁', h1', hlo1'⟩
        exact ⟨lo₁, hi₁, 16, 16, lo₁', hi₁', 16, 16, h1,
          by cases b₂ <;> [exact hqL_o cα hcc; exact hqR_o cα hcc], by omega, h1',
          by cases b₂' <;> [exact hqL_o cα hcc; exact hqR_o cα hcc], by omega⟩
      · by_cases hc2 : c = cβ
        · subst hc2
          left
          have hboxQ : ∀ b : Bool, ∃ lo hi,
              β.InChainBox ctx (if b then qR else qL) cβ lo hi ∧ 28 ≤ lo := fun b => by
            cases b
            · exact ⟨28, 32, hqL_b, by omega⟩
            · exact ⟨tQR.1 - 2, tQR.1 + 2, hqR_b,
                by dsimp only [tQR]; omega⟩
          rcases hboxQ b₂ with ⟨lo₂, hi₂, h2, hlo2⟩
          rcases hboxQ b₂' with ⟨lo₂', hi₂', h2', hlo2'⟩
          exact ⟨14, 14, lo₂, hi₂, 14, 14, lo₂', hi₂',
            by cases b₁ <;> [exact hpL_o cβ hc1; exact hpR_o cβ hc1], h2, by omega,
            by cases b₁' <;> [exact hpL_o cβ hc1; exact hpR_o cβ hc1], h2', by omega⟩
        · left
          exact ⟨14, 14, 16, 16, 14, 14, 16, 16,
            by cases b₁ <;> [exact hpL_o c hc1; exact hpR_o c hc1],
            by cases b₂ <;> [exact hqL_o c hc2; exact hqR_o c hc2], by omega,
            by cases b₁' <;> [exact hpL_o c hc1; exact hpR_o c hc1],
            by cases b₂' <;> [exact hqL_o c hc2; exact hqR_o c hc2], by omega⟩
    have hnot : ¬ I.relLt u pMax.val qMin.val := fun hlt => lt_asymm hqMin_lt_pMax hlt
    have hlt : I.relLt u pMin.val qMax.val := hpMin_lt_qMax
    cases hd1 : iα.desc <;> cases hd2 : iβ.desc <;>
      simp only [pMin, pMax, qMin, qMax, hd1, hd2, Bool.false_eq_true, ↓reduceIte] at hnot hlt
    · exact hnot ((hsep_all false true true false).1 hlt)
    · exact hnot ((hsep_all false false true true).1 hlt)
    · exact hnot ((hsep_all true true false false).1 hlt)
    · exact hnot ((hsep_all true false false true).1 hlt)
  -- Now `cα = cβ`! Build a reusable same-chain box-separation helper.
  have hsep_same : ∀ {p₁ p₂ q₁ q₂ : Fin u.length × Fin u.length}
      {tp₁ tp₂ : Fin (ctx.chain iα.chain).len} {tq₁ tq₂ : Fin (ctx.chain iβ.chain).len},
      α.RealizesMargin ctx extPos 2 p₁ → α.RealizesMargin ctx extPos 2 p₂ →
      β.RealizesMargin ctx extPos 2 q₁ → β.RealizesMargin ctx extPos 2 q₂ →
      α.InChainBox ctx p₁ cα (tp₁.1 - 2) (tp₁.1 + 2) →
      (∀ c' ≠ cα, α.InChainBox ctx p₁ c' 14 14) →
      α.InChainBox ctx p₂ cα (tp₂.1 - 2) (tp₂.1 + 2) →
      (∀ c' ≠ cα, α.InChainBox ctx p₂ c' 14 14) →
      β.InChainBox ctx q₁ cβ (tq₁.1 - 2) (tq₁.1 + 2) →
      (∀ c' ≠ cβ, β.InChainBox ctx q₁ c' 16 16) →
      β.InChainBox ctx q₂ cβ (tq₂.1 - 2) (tq₂.1 + 2) →
      (∀ c' ≠ cβ, β.InChainBox ctx q₂ c' 16 16) →
      ((tp₁.1 + 6 ≤ tq₁.1 ∧ tp₂.1 + 6 ≤ tq₂.1) ∨ (tq₁.1 + 6 ≤ tp₁.1 ∧ tq₂.1 + 6 ≤ tp₂.1)) →
      (I.relLt u p₁ q₁ ↔ I.relLt u p₂ q₂) ∧ (I.relLt u q₁ p₁ ↔ I.relLt u q₂ p₂) := by
    intro p₁ p₂ q₁ q₂ tp₁ tp₂ tq₁ tq₂ hp₁ hp₂ hq₁ hq₂ hpb₁ hpo₁ hpb₂ hpo₂ hqb₁ hqo₁ hqb₂ hqo₂ hord
    refine relLt_iff_of_box_sep I ctx extPos hext hp₁ hp₂ hq₁ hq₂ fun c _ _ => ?_
    by_cases hca : c = cα
    · subst hca
      have hqb₁' : β.InChainBox ctx q₁ cα (tq₁.1 - 2) (tq₁.1 + 2) := by rwa [hcc]
      have hqb₂' : β.InChainBox ctx q₂ cα (tq₂.1 - 2) (tq₂.1 + 2) := by rwa [hcc]
      rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        exact ⟨tp₁.1 - 2, tp₁.1 + 2, tq₁.1 - 2, tq₁.1 + 2,
               tp₂.1 - 2, tp₂.1 + 2, tq₂.1 - 2, tq₂.1 + 2,
               hpb₁, hqb₁', by omega, hpb₂, hqb₂', by omega⟩
      · right
        exact ⟨tp₁.1 - 2, tp₁.1 + 2, tq₁.1 - 2, tq₁.1 + 2,
               tp₂.1 - 2, tp₂.1 + 2, tq₂.1 - 2, tq₂.1 + 2,
               hpb₁, hqb₁', by omega, hpb₂, hqb₂', by omega⟩
    · left
      have hcb : c ≠ cβ := fun h => hca (h.trans hcc.symm)
      exact ⟨14, 14, 16, 16, 14, 14, 16, 16, hpo₁ c hca, hqo₁ c hcb, by omega,
        hpo₂ c hca, hqo₂ c hcb, by omega⟩
  -- Subcase C2: `iα.desc ≠ iβ.desc` → 4-cycle contradiction using witnesses at 40, 48, 80, 88.
  by_cases hdd : iα.desc = iβ.desc
  swap
  · exfalso
    let t40 : Fin (ctx.chain iβ.chain).len := ⟨40, by omega⟩
    let t48 : Fin (ctx.chain iα.chain).len := ⟨48, by omega⟩
    let t80 : Fin (ctx.chain iα.chain).len := ⟨80, by omega⟩
    let t88 : Fin (ctx.chain iβ.chain).len := ⟨88, by omega⟩
    obtain ⟨q₁, oq1, hq1_r, hq1_p, hq1_b, hq1_o⟩ := iβ.box_witness 12 (by omega) t40
      (by dsimp only [t40]; omega) sQ hsQ
    obtain ⟨p₁, op1, hp1_r, hp1_p, hp1_b, hp1_o⟩ := iα.box_witness 12 (by omega) t48
      (by dsimp only [t48]; omega) sP hsP
    obtain ⟨p₂, op2, hp2_r, hp2_p, hp2_b, hp2_o⟩ := iα.box_witness 12 (by omega) t80
      (by dsimp only [t80]; omega) sP hsP
    obtain ⟨q₂, oq2, hq2_r, hq2_p, hq2_b, hq2_o⟩ := iβ.box_witness 12 (by omega) t88
      (by dsimp only [t88]; omega) sQ hsQ
    have htr1 := hsep_same (hpL_r.mono (by omega)) (hp2_r.mono (by omega))
      (hqL_r.mono (by omega)) (hq2_r.mono (by omega))
      hpL_b hpL_o hp2_b hp2_o hqL_b hqL_o hq2_b hq2_o
      (Or.inl ⟨by dsimp only [tPL, tQL]; omega, by dsimp only [t80, t88]; omega⟩)
    have htr2 := hsep_same (hpR_r.mono (by omega)) (hp1_r.mono (by omega))
      (hqR_r.mono (by omega)) (hq1_r.mono (by omega))
      hpR_b hpR_o hp1_b hp1_o hqR_b hqR_o hq1_b hq1_o
      (Or.inr ⟨by
          dsimp only [tPR, tQR]
          have hcc' : iα.chain = iβ.chain := hcc
          rw [hcc']; omega,
               by dsimp only [t48, t40]; omega⟩)
    have hpp := iα.self_mono hp1_r hp2_r hp1_p hp2_p (by dsimp only [t48, t80]; omega)
    have hqq := iβ.self_mono hq1_r hq2_r hq1_p hq2_p (by dsimp only [t40, t88]; omega)
    let dp₁ : DomElem I u := ⟨p₁, hdomα p₁ (hp1_r.mono (by omega))⟩
    let dp₂ : DomElem I u := ⟨p₂, hdomα p₂ (hp2_r.mono (by omega))⟩
    let dq₁ : DomElem I u := ⟨q₁, hdomβ q₁ (hq1_r.mono (by omega))⟩
    let dq₂ : DomElem I u := ⟨q₂, hdomβ q₂ (hq2_r.mono (by omega))⟩
    cases hd1 : iα.desc <;> cases hd2 : iβ.desc
    · exact absurd (hd1.trans hd2.symm) hdd
    · simp only [pMin, pMax, qMin, qMax, hd1, hd2, Bool.false_eq_true, ↓reduceIte]
        at hqMin_lt_pMax hpMin_lt_qMax hpp hqq
      have h1 : dq₁ < dp₁ := htr2.2.1 hqMin_lt_pMax
      have h2 : dp₁ < dp₂ := hpp
      have h3 : dp₂ < dq₂ := htr1.1.1 hpMin_lt_qMax
      have h4 : dq₂ < dq₁ := hqq
      exact lt_irrefl dq₁ (lt_trans (lt_trans (lt_trans h1 h2) h3) h4)
    · simp only [pMin, pMax, qMin, qMax, hd1, hd2, Bool.false_eq_true, ↓reduceIte]
        at hqMin_lt_pMax hpMin_lt_qMax hpp hqq
      have h1 : dp₁ < dq₁ := htr2.1.1 hpMin_lt_qMax
      have h2 : dq₁ < dq₂ := hqq
      have h3 : dq₂ < dp₂ := htr1.2.1 hqMin_lt_pMax
      have h4 : dp₂ < dp₁ := hpp
      exact lt_irrefl dp₁ (lt_trans (lt_trans (lt_trans h1 h2) h3) h4)
    · exact absurd (hd1.trans hd2.symm) hdd
  -- Subcase C3: `cα = cβ` and `iα.desc = iβ.desc` → `ActiveSync` in both directions!
  right; right
  refine ⟨hcc, hdd, ?_, ?_⟩
  · intro p q i j hp hq hpi hqj hij
    obtain ⟨oi, hpoi⟩ := hpi
    obtain ⟨oj, hqoj⟩ := hqj
    obtain ⟨i', hi', hpi'⟩ := iα.exists_primAt hp
    have hEqI := iα.primAt_unique ⟨oi, hpoi⟩ hpi'; subst hEqI
    obtain ⟨j', hj', hqj'⟩ := iβ.exists_primAt hq
    have hEqJ := iβ.primAt_unique ⟨oj, hqoj⟩ hqj'; subst hEqJ
    have hi_lo : 52 ≤ i.1 := hi'.1
    have hj_hi : j.1 + 52 < (ctx.chain iβ.chain).len := hj'.2
    have hlen_eq : (ctx.chain iα.chain).len = (ctx.chain iβ.chain).len := by
      dsimp only [cα, cβ] at hcc; rw [hcc]
    let t1 : Fin (ctx.chain iα.chain).len := ⟨i.1 + 20, by rw [bandGap_eq] at hij; omega⟩
    let t2 : Fin (ctx.chain iβ.chain).len := ⟨i.1 + 28, by rw [bandGap_eq] at hij; omega⟩
    obtain ⟨pm, opm, hpm_r, hpm_p, hpm_b, hpm_o⟩ :=
      iα.box_witness 12 (by omega) t1
        (by dsimp only [t1]; rw [bandGap_eq] at hij; omega) sP hsP
    obtain ⟨qm, oqm, hqm_r, hqm_p, hqm_b, hqm_o⟩ :=
      iβ.box_witness 12 (by omega) t2
        (by dsimp only [t2]; rw [bandGap_eq] at hij; omega) sQ hsQ
    have htr := hsep_same (hpL_r.mono (by omega)) (hpm_r.mono (by omega))
      (hqR_r.mono (by omega)) (hqm_r.mono (by omega))
      hpL_b hpL_o hpm_b hpm_o hqR_b hqR_o hqm_b hqm_o
      (Or.inl ⟨by dsimp only [tPL, tQR]; omega,
               by dsimp only [t1, t2]; omega⟩)
    have hp_pm := iα.self_mono (hp.mono (by rw [bandBuf_eq]; omega)) hpm_r hpoi hpm_p
      (by dsimp only [t1]; omega)
    have hqm_q := iβ.self_mono hqm_r (hq.mono (by rw [bandBuf_eq]; omega)) hqm_p hqoj
      (by dsimp only [t2]; rw [bandGap_eq] at hij; omega)
    let dp : DomElem I u := ⟨p, hdomα p (hp.mono (by rw [bandBuf_eq]; omega))⟩
    let dpm : DomElem I u := ⟨pm, hdomα pm (hpm_r.mono (by omega))⟩
    let dqm : DomElem I u := ⟨qm, hdomβ qm (hqm_r.mono (by omega))⟩
    let dq : DomElem I u := ⟨q, hdomβ q (hq.mono (by rw [bandBuf_eq]; omega))⟩
    cases hd : iα.desc
    · have hd2 : iβ.desc = false := hdd.symm.trans hd
      simp only [pMin, qMax, hd, hd2, Bool.false_eq_true, ↓reduceIte] at hpMin_lt_qMax hp_pm hqm_q ⊢
      have h1 : dp < dpm := hp_pm
      have h2 : dpm < dqm := htr.1.1 hpMin_lt_qMax
      have h3 : dqm < dq := hqm_q
      exact lt_trans (lt_trans h1 h2) h3
    · have hd2 : iβ.desc = true := hdd.symm.trans hd
      simp only [pMax, qMin, hd, hd2, ↓reduceIte] at hqMin_lt_pMax hp_pm hqm_q ⊢
      have h1 : dq < dqm := hqm_q
      have h2 : dqm < dpm := htr.2.1 hqMin_lt_pMax
      have h3 : dpm < dp := hp_pm
      exact lt_trans (lt_trans h1 h2) h3
  · intro p q i j hp hq hpi hqj hji
    obtain ⟨oi, hpoi⟩ := hpi
    obtain ⟨oj, hqoj⟩ := hqj
    obtain ⟨i', hi', hpi'⟩ := iα.exists_primAt hp
    have hEqI := iα.primAt_unique ⟨oi, hpoi⟩ hpi'; subst hEqI
    obtain ⟨j', hj', hqj'⟩ := iβ.exists_primAt hq
    have hEqJ := iβ.primAt_unique ⟨oj, hqoj⟩ hqj'; subst hEqJ
    have hj_lo : 52 ≤ j.1 := hj'.1
    have hi_hi : i.1 + 52 < (ctx.chain iα.chain).len := hi'.2
    have hlen_eq : (ctx.chain iα.chain).len = (ctx.chain iβ.chain).len := by
      dsimp only [cα, cβ] at hcc; rw [hcc]
    let t1 : Fin (ctx.chain iβ.chain).len := ⟨j.1 + 20, by rw [bandGap_eq] at hji; omega⟩
    let t2 : Fin (ctx.chain iα.chain).len := ⟨j.1 + 28, by rw [bandGap_eq] at hji; omega⟩
    obtain ⟨qm, oqm, hqm_r, hqm_p, hqm_b, hqm_o⟩ :=
      iβ.box_witness 12 (by omega) t1
        (by dsimp only [t1]; rw [bandGap_eq] at hji; omega) sQ hsQ
    obtain ⟨pm, opm, hpm_r, hpm_p, hpm_b, hpm_o⟩ :=
      iα.box_witness 12 (by omega) t2
        (by dsimp only [t2]; rw [bandGap_eq] at hji; omega) sP hsP
    have htr := hsep_same (hpR_r.mono (by omega)) (hpm_r.mono (by omega))
      (hqL_r.mono (by omega)) (hqm_r.mono (by omega))
      hpR_b hpR_o hpm_b hpm_o hqL_b hqL_o hqm_b hqm_o
      (Or.inr ⟨by dsimp only [tPR, tQL]; omega,
               by dsimp only [t1, t2]; omega⟩)
    have hq_qm := iβ.self_mono (hq.mono (by rw [bandBuf_eq]; omega)) hqm_r hqoj hqm_p
      (by dsimp only [t1]; omega)
    have hpm_p := iα.self_mono hpm_r (hp.mono (by rw [bandBuf_eq]; omega)) hpm_p hpoi
      (by dsimp only [t2]; rw [bandGap_eq] at hji; omega)
    let dp : DomElem I u := ⟨p, hdomα p (hp.mono (by rw [bandBuf_eq]; omega))⟩
    let dpm : DomElem I u := ⟨pm, hdomα pm (hpm_r.mono (by omega))⟩
    let dqm : DomElem I u := ⟨qm, hdomβ qm (hqm_r.mono (by omega))⟩
    let dq : DomElem I u := ⟨q, hdomβ q (hq.mono (by rw [bandBuf_eq]; omega))⟩
    cases hd : iα.desc
    · have hd2 : iβ.desc = false := hdd.symm.trans hd
      simp only [pMax, qMin, hd, hd2, Bool.false_eq_true, ↓reduceIte] at hqMin_lt_pMax hq_qm hpm_p ⊢
      have h1 : dq < dqm := hq_qm
      have h2 : dqm < dpm := htr.2.1 hqMin_lt_pMax
      have h3 : dpm < dp := hpm_p
      exact lt_trans (lt_trans h1 h2) h3
    · have hd2 : iβ.desc = true := hdd.symm.trans hd
      simp only [pMin, qMax, hd, hd2, ↓reduceIte] at hpMin_lt_qMax hq_qm hpm_p ⊢
      have h1 : dp < dpm := hpm_p
      have h2 : dpm < dqm := htr.1.1 hpMin_lt_qMax
      have h3 : dqm < dq := hq_qm
      exact lt_trans (lt_trans h1 h2) h3

/-! ## Strict weak order properties of `ActiveLt` and `ActiveSync` -/

/-- Convenience interior witness for any `α` with `PrimInfo` at any block `t ∈ [54, len - 54)`. -/
private theorem primInfo_int_witness {Γ Ω : Type*} [Finite Γ] [Fintype Ω]
    {I : TwoDimFOInterp Γ Ω} {u : List Γ} {E : ℕ}
    {ctx : MultiChainCtx u (I.qRank + 2)} (hlen : ∀ c, chainMinLen ≤ (ctx.chain c).len)
    {extPos : Fin E → Fin u.length}
    {α : ActiveSpec Γ I.qRank ctx.numChains E}
    (iα : α.PrimInfo I ctx extPos)
    (t : Fin (ctx.chain iα.chain).len) (ht : 54 ≤ t.1 ∧ t.1 + 54 < (ctx.chain iα.chain).len) :
    ∃ p : Fin u.length × Fin u.length,
      α.RealizesMargin ctx extPos bandBuf p ∧ PrimAt iα p t := by
  let s : ∀ c : Fin ctx.numChains, Fin (ctx.chain c).len := fun c =>
    ⟨52, by have := hlen c; rw [chainMinLen_eq] at this; omega⟩
  have hs : ∀ c, bandBuf ≤ (s c).1 ∧ (s c).1 + bandBuf < (ctx.chain c).len := fun c => by
    have := hlen c; dsimp only [s]; rw [chainMinLen_eq] at this; rw [bandBuf_eq]; omega
  obtain ⟨p, ot, hp_r, hp_p, _, _⟩ :=
    iα.box_witness bandBuf (by rw [bandBuf_eq]; omega) t (by rw [bandBuf_eq]; omega) s hs
  exact ⟨p, hp_r, ot, hp_p⟩

theorem ActiveSync.refl {Γ Ω : Type*} [Finite Γ] [Fintype Ω]
    {I : TwoDimFOInterp Γ Ω} {u : List Γ} {E : ℕ}
    {ctx : MultiChainCtx u (I.qRank + 2)} {extPos : Fin E → Fin u.length}
    {α : ActiveSpec Γ I.qRank ctx.numChains E}
    (iα : α.PrimInfo I ctx extPos) :
    ActiveSync I ctx extPos iα iα := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro p q i j hp hq ⟨oi, hpi⟩ ⟨oj, hqj⟩ hij
    exact iα.self_mono (hp.mono (by rw [bandBuf_eq]; omega))
      (hq.mono (by rw [bandBuf_eq]; omega))
      hpi hqj (by rw [bandGap_eq] at hij; omega)
  · intro p q i j hp hq ⟨oi, hpi⟩ ⟨oj, hqj⟩ hji
    exact iα.self_mono (hq.mono (by rw [bandBuf_eq]; omega))
      (hp.mono (by rw [bandBuf_eq]; omega))
      hqj hpi (by rw [bandGap_eq] at hji; omega)

theorem ActiveSync.symm {Γ Ω : Type*} [Finite Γ] [Fintype Ω]
    {I : TwoDimFOInterp Γ Ω} {u : List Γ} {E : ℕ}
    {ctx : MultiChainCtx u (I.qRank + 2)} {extPos : Fin E → Fin u.length}
    {α β : ActiveSpec Γ I.qRank ctx.numChains E}
    {iα : α.PrimInfo I ctx extPos} {iβ : β.PrimInfo I ctx extPos}
    (h : ActiveSync I ctx extPos iα iβ) :
    ActiveSync I ctx extPos iβ iα := by
  rcases h with ⟨hc, hd, h1, h2⟩
  refine ⟨hc.symm, hd.symm, ?_, ?_⟩
  · intro p q i j hp hq hpi hqj hij
    rw [← hd]; exact h2 hq hp hqj hpi hij
  · intro p q i j hp hq hpi hqj hji
    rw [← hd]; exact h1 hq hp hqj hpi hji

theorem ActiveLt.irrefl {Γ Ω : Type*} [Finite Γ] [Fintype Ω]
    {I : TwoDimFOInterp Γ Ω} {u : List Γ} (hvalid : ∃ v, I.Represents u v) {E : ℕ}
    {ctx : MultiChainCtx u (I.qRank + 2)} (hlen : ∀ c, chainMinLen ≤ (ctx.chain c).len)
    {extPos : Fin E → Fin u.length}
    {α : ActiveSpec Γ I.qRank ctx.numChains E}
    (iα : α.PrimInfo I ctx extPos)
    (hdomα : ∀ p, α.RealizesMargin ctx extPos 2 p → p ∈ I.dom u) :
    ¬ ActiveLt I ctx extPos α α := by
  let _ := domElemLinearOrder I hvalid
  have hm := hlen iα.chain
  obtain ⟨p, hp, _⟩ := primInfo_int_witness hlen iα
    ⟨54, by rw [chainMinLen_eq] at *; omega⟩ (by dsimp only; rw [chainMinLen_eq] at *; omega)
  intro hlt
  exact lt_irrefl (⟨p, hdomα p (hp.mono (by rw [bandBuf_eq]; omega))⟩ : DomElem I u)
    (hlt p p hp hp)

theorem ActiveLt.trans {Γ Ω : Type*} [Finite Γ] [Fintype Ω]
    {I : TwoDimFOInterp Γ Ω} {u : List Γ} (hvalid : ∃ v, I.Represents u v) {E : ℕ}
    {ctx : MultiChainCtx u (I.qRank + 2)} (hlen : ∀ c, chainMinLen ≤ (ctx.chain c).len)
    {extPos : Fin E → Fin u.length}
    {α β γ : ActiveSpec Γ I.qRank ctx.numChains E}
    (iβ : β.PrimInfo I ctx extPos)
    (hdomα : ∀ p, α.RealizesMargin ctx extPos 2 p → p ∈ I.dom u)
    (hdomβ : ∀ q, β.RealizesMargin ctx extPos 2 q → q ∈ I.dom u)
    (hdomγ : ∀ r, γ.RealizesMargin ctx extPos 2 r → r ∈ I.dom u)
    (h1 : ActiveLt I ctx extPos α β) (h2 : ActiveLt I ctx extPos β γ) :
    ActiveLt I ctx extPos α γ := by
  let _ := domElemLinearOrder I hvalid
  have hm := hlen iβ.chain
  obtain ⟨q, hq, _⟩ := primInfo_int_witness hlen iβ
    ⟨54, by rw [chainMinLen_eq] at *; omega⟩ (by dsimp only; rw [chainMinLen_eq] at *; omega)
  intro p r hp hr
  exact lt_trans (α := DomElem I u)
    (a := ⟨p, hdomα p (hp.mono (by rw [bandBuf_eq]; omega))⟩)
    (b := ⟨q, hdomβ q (hq.mono (by rw [bandBuf_eq]; omega))⟩)
    (c := ⟨r, hdomγ r (hr.mono (by rw [bandBuf_eq]; omega))⟩)
    (h1 p q hp hq) (h2 q r hq hr)

theorem ActiveSync.not_activeLt {Γ Ω : Type*} [Finite Γ] [Fintype Ω]
    {I : TwoDimFOInterp Γ Ω} {u : List Γ} (hvalid : ∃ v, I.Represents u v) {E : ℕ}
    {ctx : MultiChainCtx u (I.qRank + 2)} (hlen : ∀ c, chainMinLen ≤ (ctx.chain c).len)
    {extPos : Fin E → Fin u.length}
    {α β : ActiveSpec Γ I.qRank ctx.numChains E}
    {iα : α.PrimInfo I ctx extPos} {iβ : β.PrimInfo I ctx extPos}
    (hdomα : ∀ p, α.RealizesMargin ctx extPos 2 p → p ∈ I.dom u)
    (hdomβ : ∀ q, β.RealizesMargin ctx extPos 2 q → q ∈ I.dom u)
    (hsync : ActiveSync I ctx extPos iα iβ) :
    ¬ ActiveLt I ctx extPos α β ∧ ¬ ActiveLt I ctx extPos β α := by
  let _ := domElemLinearOrder I hvalid
  rcases hsync with ⟨hc, hd, h1, h2⟩
  have hmα := hlen iα.chain
  have hmβ := hlen iβ.chain
  obtain ⟨p₁, hp1, hpi1⟩ := primInfo_int_witness hlen iα
    ⟨54, by rw [chainMinLen_eq] at *; omega⟩ (by dsimp only; rw [chainMinLen_eq] at *; omega)
  obtain ⟨q, hq, hqj⟩ := primInfo_int_witness hlen iβ
    ⟨102, by rw [chainMinLen_eq] at *; omega⟩ (by dsimp only; rw [chainMinLen_eq] at *; omega)
  obtain ⟨p₂, hp2, hpi2⟩ := primInfo_int_witness hlen iα
    ⟨150, by rw [chainMinLen_eq] at *; omega⟩ (by dsimp only; rw [chainMinLen_eq] at *; omega)
  have ha := h1 hp1 hq hpi1 hqj (by dsimp only; rw [bandGap_eq])
  have hb := h2 hp2 hq hpi2 hqj (by dsimp only; rw [bandGap_eq])
  let dp₁ : DomElem I u := ⟨p₁, hdomα p₁ (hp1.mono (by rw [bandBuf_eq]; omega))⟩
  let dp₂ : DomElem I u := ⟨p₂, hdomα p₂ (hp2.mono (by rw [bandBuf_eq]; omega))⟩
  let dq : DomElem I u := ⟨q, hdomβ q (hq.mono (by rw [bandBuf_eq]; omega))⟩
  cases hdesc : iα.desc <;> simp only [hdesc, Bool.false_eq_true, ↓reduceIte] at ha hb
  · exact ⟨fun hlt => lt_asymm (a := dq) (b := dp₂) hb (hlt p₂ q hp2 hq),
           fun hlt => lt_asymm (a := dp₁) (b := dq) ha (hlt q p₁ hq hp1)⟩
  · exact ⟨fun hlt => lt_asymm (a := dq) (b := dp₁) ha (hlt p₁ q hp1 hq),
           fun hlt => lt_asymm (a := dp₂) (b := dq) hb (hlt q p₂ hq hp2)⟩

theorem ActiveSync.trans {Γ Ω : Type*} [Finite Γ] [Fintype Ω]
    {I : TwoDimFOInterp Γ Ω} {u : List Γ} (hvalid : ∃ v, I.Represents u v) {E : ℕ}
    {ctx : MultiChainCtx u (I.qRank + 2)} (hlen : ∀ c, chainMinLen ≤ (ctx.chain c).len)
    {extPos : Fin E → Fin u.length} (hext : ∀ e, ctx.IsExtPos (extPos e))
    {α β γ : ActiveSpec Γ I.qRank ctx.numChains E}
    {iα : α.PrimInfo I ctx extPos} {iβ : β.PrimInfo I ctx extPos}
    {iγ : γ.PrimInfo I ctx extPos}
    (hdomα : ∀ p, α.RealizesMargin ctx extPos 2 p → p ∈ I.dom u)
    (hdomβ : ∀ q, β.RealizesMargin ctx extPos 2 q → q ∈ I.dom u)
    (hdomγ : ∀ r, γ.RealizesMargin ctx extPos 2 r → r ∈ I.dom u)
    (h12 : ActiveSync I ctx extPos iα iβ) (h23 : ActiveSync I ctx extPos iβ iγ) :
    ActiveSync I ctx extPos iα iγ := by
  let _ := domElemLinearOrder I hvalid
  rcases h12 with ⟨hc12, hd12, h12a, h12b⟩
  rcases h23 with ⟨hc23, hd23, h23a, h23b⟩
  have hmα := hlen iα.chain
  have hmβ := hlen iβ.chain
  have hmγ := hlen iγ.chain
  obtain ⟨p₁, hp1, hpi1⟩ := primInfo_int_witness hlen iα
    ⟨54, by rw [chainMinLen_eq] at *; omega⟩ (by dsimp only; rw [chainMinLen_eq] at *; omega)
  obtain ⟨p₂, hp2, hpi2⟩ := primInfo_int_witness hlen iα
    ⟨150, by rw [chainMinLen_eq] at *; omega⟩ (by dsimp only; rw [chainMinLen_eq] at *; omega)
  obtain ⟨q, hq, hqj⟩ := primInfo_int_witness hlen iβ
    ⟨102, by rw [chainMinLen_eq] at *; omega⟩ (by dsimp only; rw [chainMinLen_eq] at *; omega)
  obtain ⟨r₁, hr1, hrk1⟩ := primInfo_int_witness hlen iγ
    ⟨54, by rw [chainMinLen_eq] at *; omega⟩ (by dsimp only; rw [chainMinLen_eq] at *; omega)
  obtain ⟨r₂, hr2, hrk2⟩ := primInfo_int_witness hlen iγ
    ⟨150, by rw [chainMinLen_eq] at *; omega⟩ (by dsimp only; rw [chainMinLen_eq] at *; omega)
  have h_p1_q := h12a hp1 hq hpi1 hqj (by dsimp only; rw [bandGap_eq])
  have h_q_r2 := h23a hq hr2 hqj hrk2 (by dsimp only; rw [bandGap_eq])
  have h_r1_q := h23b hq hr1 hqj hrk1 (by dsimp only; rw [bandGap_eq])
  have h_q_p2 := h12b hp2 hq hpi2 hqj (by dsimp only; rw [bandGap_eq])
  let dp₁ : DomElem I u := ⟨p₁, hdomα p₁ (hp1.mono (by rw [bandBuf_eq]; omega))⟩
  let dp₂ : DomElem I u := ⟨p₂, hdomα p₂ (hp2.mono (by rw [bandBuf_eq]; omega))⟩
  let dq : DomElem I u := ⟨q, hdomβ q (hq.mono (by rw [bandBuf_eq]; omega))⟩
  let dr₁ : DomElem I u := ⟨r₁, hdomγ r₁ (hr1.mono (by rw [bandBuf_eq]; omega))⟩
  let dr₂ : DomElem I u := ⟨r₂, hdomγ r₂ (hr2.mono (by rw [bandBuf_eq]; omega))⟩
  have hnot : ¬ ActiveLt I ctx extPos α γ ∧ ¬ ActiveLt I ctx extPos γ α := by
    cases hd : iα.desc
    · have hdβ : iβ.desc = false := hd12.symm.trans hd
      simp only [hd, hdβ, Bool.false_eq_true, ↓reduceIte] at h_p1_q h_q_r2 h_r1_q h_q_p2
      exact ⟨fun hlt => lt_asymm (lt_trans (a := dr₁) (b := dq) (c := dp₂) h_r1_q h_q_p2)
               (hlt p₂ r₁ hp2 hr1),
             fun hlt => lt_asymm (lt_trans (a := dp₁) (b := dq) (c := dr₂) h_p1_q h_q_r2)
               (hlt r₂ p₁ hr2 hp1)⟩
    · have hdβ : iβ.desc = true := hd12.symm.trans hd
      simp only [hd, hdβ, ↓reduceIte] at h_p1_q h_q_r2 h_r1_q h_q_p2
      exact ⟨fun hlt => lt_asymm (lt_trans (a := dr₂) (b := dq) (c := dp₁) h_q_r2 h_p1_q)
               (hlt p₁ r₂ hp1 hr2),
             fun hlt => lt_asymm (lt_trans (a := dp₂) (b := dq) (c := dr₁) h_q_p2 h_r1_q)
               (hlt r₁ p₂ hr1 hp2)⟩
  rcases active_band_trichotomy I hvalid ctx hlen extPos hext iα iγ hdomα hdomγ with h | h | h
  · exact absurd h hnot.1
  · exact absurd h hnot.2
  · exact h

theorem ActiveLt.of_sync_right {Γ Ω : Type*} [Finite Γ] [Fintype Ω]
    {I : TwoDimFOInterp Γ Ω} {u : List Γ} (hvalid : ∃ v, I.Represents u v) {E : ℕ}
    {ctx : MultiChainCtx u (I.qRank + 2)} (hlen : ∀ c, chainMinLen ≤ (ctx.chain c).len)
    {extPos : Fin E → Fin u.length} (hext : ∀ e, ctx.IsExtPos (extPos e))
    {α β γ : ActiveSpec Γ I.qRank ctx.numChains E}
    {iα : α.PrimInfo I ctx extPos} {iβ : β.PrimInfo I ctx extPos}
    {iγ : γ.PrimInfo I ctx extPos}
    (hdomα : ∀ p, α.RealizesMargin ctx extPos 2 p → p ∈ I.dom u)
    (hdomβ : ∀ q, β.RealizesMargin ctx extPos 2 q → q ∈ I.dom u)
    (hdomγ : ∀ r, γ.RealizesMargin ctx extPos 2 r → r ∈ I.dom u)
    (hlt : ActiveLt I ctx extPos α β) (hs : ActiveSync I ctx extPos iβ iγ) :
    ActiveLt I ctx extPos α γ := by
  rcases active_band_trichotomy I hvalid ctx hlen extPos hext iα iγ hdomα hdomγ with h | h | h
  · exact h
  · exact absurd (ActiveLt.trans hvalid hlen iα hdomγ hdomα hdomβ h hlt)
      (hs.not_activeLt hvalid hlen hdomβ hdomγ).2
  · exact absurd hlt (ActiveSync.not_activeLt hvalid hlen hdomα hdomβ
      (h.trans hvalid hlen hext hdomα hdomγ hdomβ hs.symm)).1

theorem ActiveLt.of_sync_left {Γ Ω : Type*} [Finite Γ] [Fintype Ω]
    {I : TwoDimFOInterp Γ Ω} {u : List Γ} (hvalid : ∃ v, I.Represents u v) {E : ℕ}
    {ctx : MultiChainCtx u (I.qRank + 2)} (hlen : ∀ c, chainMinLen ≤ (ctx.chain c).len)
    {extPos : Fin E → Fin u.length} (hext : ∀ e, ctx.IsExtPos (extPos e))
    {α β γ : ActiveSpec Γ I.qRank ctx.numChains E}
    {iα : α.PrimInfo I ctx extPos} {iβ : β.PrimInfo I ctx extPos}
    {iγ : γ.PrimInfo I ctx extPos}
    (hdomα : ∀ p, α.RealizesMargin ctx extPos 2 p → p ∈ I.dom u)
    (hdomβ : ∀ q, β.RealizesMargin ctx extPos 2 q → q ∈ I.dom u)
    (hdomγ : ∀ r, γ.RealizesMargin ctx extPos 2 r → r ∈ I.dom u)
    (hs : ActiveSync I ctx extPos iα iβ) (hlt : ActiveLt I ctx extPos β γ) :
    ActiveLt I ctx extPos α γ := by
  rcases active_band_trichotomy I hvalid ctx hlen extPos hext iα iγ hdomα hdomγ with h | h | h
  · exact h
  · exact absurd (ActiveLt.trans hvalid hlen iγ hdomβ hdomγ hdomα hlt h)
      (hs.not_activeLt hvalid hlen hdomα hdomβ).2
  · exact absurd hlt (ActiveSync.not_activeLt hvalid hlen hdomβ hdomγ
      (hs.symm.trans hvalid hlen hext hdomβ hdomα hdomγ h)).1

/-! ## Band decomposition into strictly ordered synchronized bands -/

/-- A nonempty band of mutually synchronized active types sharing a primary chain and direction. -/
structure BandData {Γ Ω : Type*} [Finite Γ] [Fintype Ω]
    (I : TwoDimFOInterp Γ Ω) {u : List Γ}
    (ctx : MultiChainCtx u (I.qRank + 2)) (E : ℕ) where
  /-- Nonempty finite set of active types in this band. -/
  types : Finset (ActiveSpec Γ I.qRank ctx.numChains E)
  /-- Common primary homogeneous chain. -/
  chain : Fin ctx.numChains
  /-- Common scan direction (`false` = ascending, `true` = descending). -/
  desc : Bool
  /-- Every band contains at least one active type. -/
  nonempty : types.Nonempty

/-- Every nonempty finite set with an irreflexive transitive relation has a minimal element. -/
private theorem exists_minimal_of_strictOrder {α : Type*} {r : α → α → Prop}
    (hirr : ∀ a, ¬ r a a) (htr : ∀ a b c, r a b → r b c → r a c)
    (S : Finset α) (hS : S.Nonempty) :
    ∃ a ∈ S, ∀ b ∈ S, ¬ r b a := by
  classical
  induction hcard : S.card using Nat.strongRecOn generalizing S with
  | ind n ih =>
    rcases hS with ⟨a, ha⟩
    by_cases hmin : ∀ b ∈ S, ¬ r b a
    · exact ⟨a, ha, hmin⟩
    · rcases Classical.not_forall.1 hmin with ⟨b, hmin'⟩
      rcases Classical.not_imp.1 hmin' with ⟨hb, hba⟩
      have hba : r b a := Classical.not_not.1 hba
      let S' := S.filter fun x => r x a
      have hS'sub : S' ⊆ S := Finset.filter_subset _ S
      have hS'ne : S'.Nonempty := ⟨b, Finset.mem_filter.2 ⟨hb, hba⟩⟩
      have ha_not : a ∉ S' := fun h => hirr a (Finset.mem_filter.1 h).2
      have hlt : S'.card < n := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
          ⟨hS'sub, fun heq => ha_not (heq ▸ ha)⟩)
      obtain ⟨m, hmS', hmin'⟩ := ih S'.card hlt S' hS'ne rfl
      refine ⟨m, hS'sub hmS', fun y hy hym => ?_⟩
      have hma : r m a := (Finset.mem_filter.1 hmS').2
      exact hmin' y (Finset.mem_filter.2 ⟨hy, htr y m a hym hma⟩) hym

/-- **Band Decomposition Theorem**: any finite set `Act` of realizable active types (with chosen
`PrimInfo`) partitions into a list of strictly ordered synchronized bands. -/
theorem exists_band_decomp {Γ Ω : Type*} [Finite Γ] [Fintype Ω]
    (I : TwoDimFOInterp Γ Ω) {u : List Γ} (hvalid : ∃ v, I.Represents u v) {E : ℕ}
    (ctx : MultiChainCtx u (I.qRank + 2)) (hlen : ∀ c, chainMinLen ≤ (ctx.chain c).len)
    (extPos : Fin E → Fin u.length) (hext : ∀ e, ctx.IsExtPos (extPos e))
    (Act : Finset (ActiveSpec Γ I.qRank ctx.numChains E))
    (hdom : ∀ α ∈ Act, ∀ p, α.RealizesMargin ctx extPos 2 p → p ∈ I.dom u)
    (info : ∀ α ∈ Act, α.PrimInfo I ctx extPos) :
    ∃ (bands : List (BandData I ctx E)) (hsub : ∀ B ∈ bands, B.types ⊆ Act),
      (∀ α ∈ Act, ∃ B ∈ bands, α ∈ B.types) ∧
      (∀ (m₁ m₂ : Fin bands.length), m₁ < m₂ →
        ∀ α ∈ bands[m₁].types, ∀ β ∈ bands[m₂].types, ActiveLt I ctx extPos α β) ∧
      (∀ (B : BandData I ctx E) (hB : B ∈ bands) (α : ActiveSpec Γ I.qRank ctx.numChains E)
          (hα : α ∈ B.types),
        (info α (hsub B hB hα)).chain = B.chain ∧ (info α (hsub B hB hα)).desc = B.desc) ∧
      (∀ (B : BandData I ctx E) (hB : B ∈ bands)
          (α : ActiveSpec Γ I.qRank ctx.numChains E) (hα : α ∈ B.types)
          (β : ActiveSpec Γ I.qRank ctx.numChains E) (hβ : β ∈ B.types),
        ActiveSync I ctx extPos (info α (hsub B hB hα)) (info β (hsub B hB hβ))) := by
  classical
  suffices hgen : ∀ (n : ℕ) (S : Finset (ActiveSpec Γ I.qRank ctx.numChains E)),
      S.card ≤ n → (hSsub : S ⊆ Act) →
      ∃ (bands : List (BandData I ctx E)) (hsub : ∀ B ∈ bands, B.types ⊆ S),
        (∀ α ∈ S, ∃ B ∈ bands, α ∈ B.types) ∧
        (∀ (m₁ m₂ : Fin bands.length), m₁ < m₂ →
          ∀ α ∈ bands[m₁].types, ∀ β ∈ bands[m₂].types, ActiveLt I ctx extPos α β) ∧
        (∀ (B : BandData I ctx E) (hB : B ∈ bands) (α : ActiveSpec Γ I.qRank ctx.numChains E)
            (hα : α ∈ B.types),
          (info α (hSsub (hsub B hB hα))).chain = B.chain ∧
          (info α (hSsub (hsub B hB hα))).desc = B.desc) ∧
        (∀ (B : BandData I ctx E) (hB : B ∈ bands)
            (α : ActiveSpec Γ I.qRank ctx.numChains E) (hα : α ∈ B.types)
            (β : ActiveSpec Γ I.qRank ctx.numChains E) (hβ : β ∈ B.types),
          ActiveSync I ctx extPos (info α (hSsub (hsub B hB hα)))
            (info β (hSsub (hsub B hB hβ)))) by
    exact hgen Act.card Act (le_refl _) (Finset.Subset.refl _)
  intro n
  induction n with
  | zero =>
    intro S hcard _
    have hS : S = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hcard)
    subst hS
    exact ⟨[], fun _ h => (List.not_mem_nil h).elim, fun _ h => (Finset.notMem_empty _ h).elim,
      fun m₁ => Fin.elim0 m₁, fun _ h => (List.not_mem_nil h).elim,
      fun _ h => (List.not_mem_nil h).elim⟩
  | succ n ih =>
    intro S hcard hSsub
    by_cases hSne : S.Nonempty
    swap
    · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.1 hSne
      subst hSe
      exact ⟨[], fun _ h => (List.not_mem_nil h).elim, fun _ h => (Finset.notMem_empty _ h).elim,
        fun m₁ => Fin.elim0 m₁, fun _ h => (List.not_mem_nil h).elim,
        fun _ h => (List.not_mem_nil h).elim⟩
    -- Pick a minimal element `α₀ ∈ S` under `ActiveLt`.
    let r : { α // α ∈ S } → { α // α ∈ S } → Prop := fun a b => ActiveLt I ctx extPos a.1 b.1
    have hmin_ex := exists_minimal_of_strictOrder (r := r)
      (fun a => ActiveLt.irrefl hvalid hlen (info a.1 (hSsub a.2)) (hdom a.1 (hSsub a.2)))
      (fun a b c => ActiveLt.trans hvalid hlen (info b.1 (hSsub b.2))
        (hdom a.1 (hSsub a.2)) (hdom b.1 (hSsub b.2)) (hdom c.1 (hSsub c.2)))
      S.attach (Finset.Nonempty.attach hSne)
    obtain ⟨⟨α₀, hα₀⟩, _, hmin⟩ := hmin_ex
    let B₀types : Finset (ActiveSpec Γ I.qRank ctx.numChains E) :=
      S.filter fun β => ¬ ActiveLt I ctx extPos α₀ β ∧ ¬ ActiveLt I ctx extPos β α₀
    have hα₀_mem : α₀ ∈ B₀types := Finset.mem_filter.2 ⟨hα₀,
      ActiveLt.irrefl hvalid hlen (info α₀ (hSsub hα₀)) (hdom α₀ (hSsub hα₀)),
      ActiveLt.irrefl hvalid hlen (info α₀ (hSsub hα₀)) (hdom α₀ (hSsub hα₀))⟩
    let B₀ : BandData I ctx E :=
      ⟨B₀types, (info α₀ (hSsub hα₀)).chain, (info α₀ (hSsub hα₀)).desc, ⟨α₀, hα₀_mem⟩⟩
    have hB₀sub : B₀.types ⊆ S := Finset.filter_subset _ S
    have hB₀sync : ∀ β (hβ : β ∈ B₀.types),
        ActiveSync I ctx extPos (info α₀ (hSsub hα₀)) (info β (hSsub (hB₀sub hβ))) := by
      intro β hβ
      rcases (Finset.mem_filter.1 hβ).2 with ⟨h1, h2⟩
      rcases active_band_trichotomy I hvalid ctx hlen extPos hext
          (info α₀ (hSsub hα₀)) (info β (hSsub (hB₀sub hβ)))
          (hdom α₀ (hSsub hα₀)) (hdom β (hSsub (hB₀sub hβ))) with h | h | h
      · exact absurd h h1
      · exact absurd h h2
      · exact h
    let S' := S \ B₀.types
    have hS'sub : S' ⊆ S := Finset.sdiff_subset
    have hS'card : S'.card ≤ n := by
      have hss : S' ⊂ S := Finset.ssubset_iff_subset_ne.2
        ⟨hS'sub, fun heq => (Finset.mem_sdiff.1 (heq ▸ hα₀)).2 hα₀_mem⟩
      have := Finset.card_lt_card hss; omega
    obtain ⟨rest, hsub_r, hcov_r, hord_r, hcd_r, hsync_r⟩ :=
      ih S' hS'card (hS'sub.trans hSsub)
    refine ⟨B₀ :: rest, ?_, ?_, ?_, ?_, ?_⟩
    · intro B hB
      rcases List.mem_cons.1 hB with rfl | hBr
      · exact hB₀sub
      · exact (hsub_r B hBr).trans hS'sub
    · intro α hα
      by_cases h0 : α ∈ B₀.types
      · exact ⟨B₀, List.mem_cons_self, h0⟩
      · obtain ⟨B, hB, hαB⟩ := hcov_r α (Finset.mem_sdiff.2 ⟨hα, h0⟩)
        exact ⟨B, List.mem_cons_of_mem _ hB, hαB⟩
    · intro m₁ m₂ hlt α hα β hβ
      cases m₁ using Fin.cases with
      | zero =>
        cases m₂ using Fin.cases with
        | zero => exact absurd hlt (lt_irrefl _)
        | succ m₂' =>
          have hβS' : β ∈ S' := hsub_r rest[m₂'] (List.getElem_mem _) hβ
          have hβS : β ∈ S := (Finset.mem_sdiff.1 hβS').1
          have hβnot : β ∉ B₀.types := (Finset.mem_sdiff.1 hβS').2
          have hnot_lt : ¬ ActiveLt I ctx extPos β α₀ := hmin ⟨β, hβS⟩ (Finset.mem_attach _ _)
          have hα₀_lt_β : ActiveLt I ctx extPos α₀ β := by
            by_contra hnot
            exact hβnot (Finset.mem_filter.2 ⟨hβS, hnot, hnot_lt⟩)
          exact ActiveLt.of_sync_left hvalid hlen hext (iγ := info β (hSsub hβS))
            (hdom α (hSsub (hB₀sub hα))) (hdom α₀ (hSsub hα₀)) (hdom β (hSsub hβS))
            (hB₀sync α hα).symm hα₀_lt_β
      | succ m₁' =>
        cases m₂ using Fin.cases with
        | zero => exact absurd hlt (by simp)
        | succ m₂' =>
          exact hord_r m₁' m₂' (Fin.succ_lt_succ_iff.1 hlt) α hα β hβ
    · intro B hB α hα
      rcases List.mem_cons.1 hB with rfl | hBr
      · have hs := hB₀sync α hα
        exact ⟨hs.1.symm, hs.2.1.symm⟩
      · exact hcd_r B hBr α hα
    · intro B hB α hα β hβ
      rcases List.mem_cons.1 hB with rfl | hBr
      · exact (hB₀sync α hα).symm.trans hvalid hlen hext
          (hdom α (hSsub (hB₀sub hα))) (hdom α₀ (hSsub hα₀)) (hdom β (hSsub (hB₀sub hβ)))
          (hB₀sync β hβ)
      · exact hsync_r B hBr α hα β hβ

/-! ## Band extremes, gap exclusion, and 48-block convex slice partition -/

/-- Decidable equality on `DomElem I u` (derived from `Fin u.length × Fin u.length`). -/
@[expose, instance_reducible] def domElemDecEq {Γ Ω : Type*} (I : TwoDimFOInterp Γ Ω) (u : List Γ) :
    DecidableEq (DomElem I u) := fun x y =>
  decidable_of_iff (x.val = y.val) ⟨DomElem.ext, congrArg DomElem.val⟩

/-- Fintype structure on `DomElem I u` (via the subtype `{ p // p ∈ I.dom u }`). -/
@[expose, instance_reducible] noncomputable def domElemFintype {Γ Ω : Type*}
    (I : TwoDimFOInterp Γ Ω) (u : List Γ) :
    Fintype (DomElem I u) := by
  classical
  exact Fintype.ofEquiv { p : Fin u.length × Fin u.length // p ∈ I.dom u }
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun d => ⟨d.val, d.mem⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- All domain elements realizing some active type in `B.types` at margin `bandBuf = 52`. -/
@[expose] noncomputable def bandRealSet {Γ Ω : Type*} [Finite Γ] [Fintype Ω]
    (I : TwoDimFOInterp Γ Ω) {u : List Γ} {E : ℕ}
    (ctx : MultiChainCtx u (I.qRank + 2)) (extPos : Fin E → Fin u.length)
    (B : BandData I ctx E) : Finset (DomElem I u) := by
  classical
  let _ := domElemFintype I u
  exact Finset.univ.filter fun x =>
    ∃ α ∈ B.types, α.RealizesMargin ctx extPos bandBuf x.val

/-- Domain elements realizing some `α ∈ B.types` at margin `bandBuf = 52` whose primary coordinate
lies in block `if B.desc then s.rev else s` of `B.chain`. -/
@[expose] noncomputable def bandBlockSet {Γ Ω : Type*} [Finite Γ] [Fintype Ω]
    (I : TwoDimFOInterp Γ Ω) {u : List Γ} {E : ℕ}
    (ctx : MultiChainCtx u (I.qRank + 2)) (extPos : Fin E → Fin u.length)
    (B : BandData I ctx E)
    (infoB : ∀ α ∈ B.types, α.PrimInfo I ctx extPos)
    (hch : ∀ α (hα : α ∈ B.types), (infoB α hα).chain = B.chain)
    (s : Fin (ctx.chain B.chain).len) : Finset (DomElem I u) := by
  classical
  let _ := domElemFintype I u
  let b : Fin (ctx.chain B.chain).len := if B.desc then s.rev else s
  exact Finset.univ.filter fun x =>
    ∃ (α : ActiveSpec Γ I.qRank ctx.numChains E) (hα : α ∈ B.types),
      α.RealizesMargin ctx extPos bandBuf x.val ∧
      PrimAt (infoB α hα) x.val (b.cast (by rw [hch α hα]))

theorem mem_bandRealSet {Γ Ω : Type*} [Finite Γ] [Fintype Ω]
    (I : TwoDimFOInterp Γ Ω) {u : List Γ} {E : ℕ}
    (ctx : MultiChainCtx u (I.qRank + 2)) (extPos : Fin E → Fin u.length)
    (B : BandData I ctx E) (x : DomElem I u) :
    x ∈ bandRealSet I ctx extPos B ↔
      ∃ α ∈ B.types, α.RealizesMargin ctx extPos bandBuf x.val := by
  classical
  let _ := domElemFintype I u
  simp [bandRealSet]

theorem mem_bandBlockSet {Γ Ω : Type*} [Finite Γ] [Fintype Ω]
    (I : TwoDimFOInterp Γ Ω) {u : List Γ} {E : ℕ}
    (ctx : MultiChainCtx u (I.qRank + 2)) (extPos : Fin E → Fin u.length)
    (B : BandData I ctx E)
    (infoB : ∀ α ∈ B.types, α.PrimInfo I ctx extPos)
    (hch : ∀ α (hα : α ∈ B.types), (infoB α hα).chain = B.chain)
    (s : Fin (ctx.chain B.chain).len) (x : DomElem I u) :
    x ∈ bandBlockSet I ctx extPos B infoB hch s ↔
      ∃ (α : ActiveSpec Γ I.qRank ctx.numChains E) (hα : α ∈ B.types),
        α.RealizesMargin ctx extPos bandBuf x.val ∧
        PrimAt (infoB α hα) x.val ((if B.desc then s.rev else s).cast (by rw [hch α hα])) := by
  classical
  let _ := domElemFintype I u
  simp [bandBlockSet]

theorem bandRealSet_nonempty {Γ Ω : Type*} [Finite Γ] [Fintype Ω]
    (I : TwoDimFOInterp Γ Ω) {u : List Γ} {E : ℕ}
    (ctx : MultiChainCtx u (I.qRank + 2)) (hlen : ∀ c, chainMinLen ≤ (ctx.chain c).len)
    (extPos : Fin E → Fin u.length) (B : BandData I ctx E)
    (hdomB : ∀ α ∈ B.types, ∀ p, α.RealizesMargin ctx extPos 2 p → p ∈ I.dom u)
    (infoB : ∀ α ∈ B.types, α.PrimInfo I ctx extPos) :
    (bandRealSet I ctx extPos B).Nonempty := by
  rcases B.nonempty with ⟨α, hα⟩
  have hm := hlen (infoB α hα).chain
  obtain ⟨p, hp, _⟩ := primInfo_int_witness hlen (infoB α hα)
    ⟨54, by rw [chainMinLen_eq] at *; omega⟩ (by dsimp only; rw [chainMinLen_eq] at *; omega)
  exact ⟨⟨p, hdomB α hα p (hp.mono (by rw [bandBuf_eq]; omega))⟩,
    (mem_bandRealSet I ctx extPos B _).2 ⟨α, hα, hp⟩⟩

theorem windowTotal_bandBlockSet {Γ Ω : Type*} [Finite Γ] [Fintype Ω]
    (I : TwoDimFOInterp Γ Ω) {u : List Γ} {E : ℕ}
    [DecidableEq (DomElem I u)]
    (ctx : MultiChainCtx u (I.qRank + 2)) (extPos : Fin E → Fin u.length)
    (B : BandData I ctx E)
    (infoB : ∀ α ∈ B.types, α.PrimInfo I ctx extPos)
    (hch : ∀ α (hα : α ∈ B.types), (infoB α hα).chain = B.chain) :
    windowTotal (bandBlockSet I ctx extPos B infoB hch) = bandRealSet I ctx extPos B := by
  ext x
  simp only [windowTotal_eq, Finset.mem_biUnion, Finset.mem_univ, true_and,
    mem_bandBlockSet, mem_bandRealSet]
  constructor
  · rintro ⟨s, α, hα, hr, _⟩; exact ⟨α, hα, hr⟩
  · rintro ⟨α, hα, hr⟩
    obtain ⟨i, _, hpi⟩ := (infoB α hα).exists_primAt hr
    let b : Fin (ctx.chain B.chain).len := i.cast (by rw [hch α hα])
    let s : Fin (ctx.chain B.chain).len := if B.desc then b.rev else b
    refine ⟨s, α, hα, hr, ?_⟩
    have hsb : (if B.desc then s.rev else s) = b := by
      cases hd : B.desc <;> simp only [s, hd, Bool.false_eq_true, ↓reduceIte, Fin.rev_rev]
    rw [hsb]
    convert hpi using 1
    exact Fin.ext rfl

/-- Separation hypothesis of `OrderBands.windowSlice_partition` for `bandBlockSet` at gap `48`. -/
theorem bandBlockSet_sep {Γ Ω : Type*} [Finite Γ] [Fintype Ω]
    (I : TwoDimFOInterp Γ Ω) {u : List Γ} (hvalid : ∃ v, I.Represents u v) {E : ℕ}
    (ctx : MultiChainCtx u (I.qRank + 2)) (extPos : Fin E → Fin u.length)
    (B : BandData I ctx E)
    (infoB : ∀ α ∈ B.types, α.PrimInfo I ctx extPos)
    (hcd : ∀ α (hα : α ∈ B.types), (infoB α hα).chain = B.chain ∧ (infoB α hα).desc = B.desc)
    (hsync : ∀ α (hα : α ∈ B.types) β (hβ : β ∈ B.types),
      ActiveSync I ctx extPos (infoB α hα) (infoB β hβ)) :
    let _ := domElemLinearOrder I hvalid
    ∀ s s' : Fin (ctx.chain B.chain).len, s.1 + bandGap ≤ s'.1 →
      ∀ x ∈ bandBlockSet I ctx extPos B infoB (fun α hα => (hcd α hα).1) s,
      ∀ y ∈ bandBlockSet I ctx extPos B infoB (fun α hα => (hcd α hα).1) s',
        x < y := by
  intro _ s s' hgap x hx y hy
  rcases (mem_bandBlockSet I ctx extPos B infoB _ s x).1 hx with ⟨α, hα, hxr, hxpi⟩
  rcases (mem_bandBlockSet I ctx extPos B infoB _ s' y).1 hy with ⟨β, hβ, hyr, hypi⟩
  have hs := hsync α hα β hβ
  have hdα : (infoB α hα).desc = B.desc := (hcd α hα).2
  cases hdB : B.desc
  · have h1 := hs.2.2.1 hxr hyr hxpi hypi (by
      simp only [hdB, Bool.false_eq_true, ↓reduceIte, Fin.val_cast]; exact hgap)
    rw [hdα, hdB] at h1
    exact h1
  · have h2 := hs.2.2.2 hxr hyr hxpi hypi (by
      simp only [hdB, ↓reduceIte, Fin.val_cast, Fin.val_rev]
      have := s.2; have := s'.2; omega)
    rw [hdα, hdB] at h2
    exact h2

/-- Minimum of a nonempty band under `domElemLinearOrder`. -/
@[expose] noncomputable def bandMin {Γ Ω : Type*} [Finite Γ] [Fintype Ω]
    (I : TwoDimFOInterp Γ Ω) {u : List Γ} (hvalid : ∃ v, I.Represents u v) {E : ℕ}
    (ctx : MultiChainCtx u (I.qRank + 2)) (extPos : Fin E → Fin u.length)
    (B : BandData I ctx E) (hne : (bandRealSet I ctx extPos B).Nonempty) : DomElem I u :=
  let _ := domElemLinearOrder I hvalid
  (bandRealSet I ctx extPos B).min' hne

/-- Maximum of a nonempty band under `domElemLinearOrder`. -/
@[expose] noncomputable def bandMax {Γ Ω : Type*} [Finite Γ] [Fintype Ω]
    (I : TwoDimFOInterp Γ Ω) {u : List Γ} (hvalid : ∃ v, I.Represents u v) {E : ℕ}
    (ctx : MultiChainCtx u (I.qRank + 2)) (extPos : Fin E → Fin u.length)
    (B : BandData I ctx E) (hne : (bandRealSet I ctx extPos B).Nonempty) : DomElem I u :=
  let _ := domElemLinearOrder I hvalid
  (bandRealSet I ctx extPos B).max' hne

/-- Consecutive bands have strictly separated `[bandMin, bandMax]` ranges, and any element
outside all band ranges realizes no `α ∈ Act` at margin `bandBuf = 52`. -/
theorem band_gap_excludes_active {Γ Ω : Type*} [Finite Γ] [Fintype Ω]
    (I : TwoDimFOInterp Γ Ω) {u : List Γ} (hvalid : ∃ v, I.Represents u v) {E : ℕ}
    (ctx : MultiChainCtx u (I.qRank + 2)) (extPos : Fin E → Fin u.length)
    (Act : Finset (ActiveSpec Γ I.qRank ctx.numChains E))
    (bands : List (BandData I ctx E))
    (hcov : ∀ α ∈ Act, ∃ B ∈ bands, α ∈ B.types)
    (hord : ∀ (m₁ m₂ : Fin bands.length), m₁ < m₂ →
      ∀ α ∈ bands[m₁].types, ∀ β ∈ bands[m₂].types, ActiveLt I ctx extPos α β)
    (hne : ∀ m : Fin bands.length, (bandRealSet I ctx extPos bands[m]).Nonempty) :
    let _ := domElemLinearOrder I hvalid
    (∀ m₁ m₂ : Fin bands.length, m₁ < m₂ →
      bandMax I hvalid ctx extPos bands[m₁] (hne m₁) <
        bandMin I hvalid ctx extPos bands[m₂] (hne m₂)) ∧
    (∀ x : DomElem I u,
      (∀ m : Fin bands.length,
        x < bandMin I hvalid ctx extPos bands[m] (hne m) ∨
        bandMax I hvalid ctx extPos bands[m] (hne m) < x) →
      ∀ α ∈ Act, ¬ α.RealizesMargin ctx extPos bandBuf x.val) := by
  let _ := domElemLinearOrder I hvalid
  refine ⟨?_, ?_⟩
  · intro m₁ m₂ hlt
    have h1 := Finset.max'_mem (bandRealSet I ctx extPos bands[m₁]) (hne m₁)
    have h2 := Finset.min'_mem (bandRealSet I ctx extPos bands[m₂]) (hne m₂)
    rcases (mem_bandRealSet I ctx extPos bands[m₁] _).1 h1 with ⟨α, hα, hr1⟩
    rcases (mem_bandRealSet I ctx extPos bands[m₂] _).1 h2 with ⟨β, hβ, hr2⟩
    exact hord m₁ m₂ hlt α hα β hβ _ _ hr1 hr2
  · intro x hgap α hα hxr
    obtain ⟨B, hB, hαB⟩ := hcov α hα
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hB
    let mf : Fin bands.length := ⟨m, hm⟩
    have hxm : x ∈ bandRealSet I ctx extPos bands[mf] :=
      (mem_bandRealSet I ctx extPos bands[mf] x).2 ⟨α, hαB, hxr⟩
    have hlo : bandMin I hvalid ctx extPos bands[mf] (hne mf) ≤ x := Finset.min'_le _ _ hxm
    have hhi : x ≤ bandMax I hvalid ctx extPos bands[mf] (hne mf) := Finset.le_max' _ _ hxm
    rcases hgap mf with hlt | hgt
    · exact not_lt_of_ge hlo hlt
    · exact not_lt_of_ge hhi hgt

/-- Record-maximum step indices `t : Fin len` for a family `W : Fin len → Finset α`: those `t`
where `W t` achieves a strictly larger element than all earlier `W s` (`s < t`). -/
@[expose] noncomputable def bandStepIndices {m : ℕ} {α : Type*} [LinearOrder α]
    (W : Fin m → Finset α) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun t =>
    ∃ y ∈ W t, ∀ z ∈ (Finset.univ.filter (· < t)).biUnion W, z < y

theorem mem_bandStepIndices {m : ℕ} {α : Type*} [LinearOrder α]
    (W : Fin m → Finset α) (t : Fin m) :
    t ∈ bandStepIndices W ↔
      ∃ y ∈ W t, ∀ z ∈ (Finset.univ.filter (· < t)).biUnion W, z < y := by
  classical
  simp [bandStepIndices]

/-- Convex interval slice `I_conv(t)` between `max(windowPrefix (< t))` (or `min(total)` if empty)
and `max(windowPrefix (≤ t))`, defined for any `x : α` (not just `x ∈ windowTotal W`). -/
@[expose] noncomputable def bandSliceSet {m : ℕ} {α : Type*} [LinearOrder α]
    (W : Fin m → Finset α) (t : Fin m) (x : α) : Prop :=
  (∃ w ∈ windowTotal W, w ≤ x) ∧
  (∀ y ∈ (Finset.univ.filter (· < t)).biUnion W, y < x) ∧
  (∃ y ∈ windowPrefix W t, x ≤ y)

theorem bandSliceSet_iff {m : ℕ} {α : Type*} [LinearOrder α]
    (W : Fin m → Finset α) (t : Fin m) (x : α) :
    bandSliceSet W t x ↔
      (∃ w ∈ windowTotal W, w ≤ x) ∧
      (∀ y ∈ (Finset.univ.filter (· < t)).biUnion W, y < x) ∧
      (∃ y ∈ windowPrefix W t, x ≤ y) := Iff.rfl

/-- **Convex Band Slice Partition**: for any `D`-separated family `W : Fin m → Finset α`, the
convex slices `bandSliceSet W t` over `t ∈ bandStepIndices W`:
1. Partition the entire closed hull `[min(total), max(total)]` of `α` (including non-`W` elements!).
2. Are strictly ordered in `<` as `t` increases.
3. Localize every `x ∈ windowTotal W` falling in `bandSliceSet W t` to `W s` with
   `t ≤ s < t + D`. -/
theorem band_slice_partition {m D : ℕ} {α : Type*} [LinearOrder α] (W : Fin m → Finset α)
    (hsep : ∀ s s' : Fin m, s.1 + D ≤ s'.1 → ∀ x ∈ W s, ∀ y ∈ W s', x < y) :
    (∀ x : α, (∃ w₁ ∈ windowTotal W, w₁ ≤ x) → (∃ w₂ ∈ windowTotal W, x ≤ w₂) →
      ∃! t : Fin m, t ∈ bandStepIndices W ∧ bandSliceSet W t x) ∧
    (∀ t₁ t₂ : Fin m, t₁ < t₂ → ∀ x y : α,
      bandSliceSet W t₁ x → bandSliceSet W t₂ y → x < y) ∧
    (∀ t s : Fin m, ∀ x : α, bandSliceSet W t x → x ∈ W s → t.1 ≤ s.1 ∧ s.1 < t.1 + D) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro x hlo hhi
    have hex : ∃ t : Fin m, ∃ y ∈ windowPrefix W t, x ≤ y := by
      rcases hhi with ⟨w₂, hw₂, hxw₂⟩
      rcases Finset.mem_biUnion.1 hw₂ with ⟨s, _, hws⟩
      exact ⟨s, w₂, Finset.mem_biUnion.2
        ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_refl _⟩, hws⟩, hxw₂⟩
    let S : Finset (Fin m) := Finset.univ.filter fun t => ∃ y ∈ windowPrefix W t, x ≤ y
    have hS : S.Nonempty := by
      rcases hex with ⟨t, ht⟩
      exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩⟩
    let t₀ := S.min' hS
    have ht₀_ex : ∃ y ∈ windowPrefix W t₀, x ≤ y := (Finset.mem_filter.1 (Finset.min'_mem S hS)).2
    have ht₀_gt : ∀ y ∈ (Finset.univ.filter (· < t₀)).biUnion W, y < x := by
      intro y hy
      rcases Finset.mem_biUnion.1 hy with ⟨s, hs, hys⟩
      have hst : s < t₀ := (Finset.mem_filter.1 hs).2
      by_contra hnot
      have hs_in : s ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _,
        ⟨y, Finset.mem_biUnion.2
          ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_refl _⟩, hys⟩, not_lt.1 hnot⟩⟩
      exact absurd (Finset.min'_le S s hs_in) (not_le.2 hst)
    have ht₀_step : t₀ ∈ bandStepIndices W := by
      rcases ht₀_ex with ⟨y, hy, hxy⟩
      rcases Finset.mem_biUnion.1 hy with ⟨s, hs, hys⟩
      have hst : s ≤ t₀ := (Finset.mem_filter.1 hs).2
      have hseq : s = t₀ := by
        by_contra hne
        have hlt : s < t₀ := lt_of_le_of_ne hst hne
        have hyx : y < x := ht₀_gt y (Finset.mem_biUnion.2
          ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩, hys⟩)
        exact absurd (lt_of_le_of_lt hxy hyx) (lt_irrefl x)
      subst hseq
      exact (mem_bandStepIndices W t₀).2 ⟨y, hys,
        fun z hz => lt_of_lt_of_le (ht₀_gt z hz) hxy⟩
    refine ⟨t₀, ⟨ht₀_step, hlo, ht₀_gt, ht₀_ex⟩, fun t ⟨_, _, hgt_t, hex_t⟩ => ?_⟩
    have hle : t₀ ≤ t := Finset.min'_le S t (Finset.mem_filter.2 ⟨Finset.mem_univ _, hex_t⟩)
    refine le_antisymm ?_ hle
    by_contra hnot
    have hlt : t₀ < t := lt_of_not_ge hnot
    rcases ht₀_ex with ⟨y, hy, hxy⟩
    rcases Finset.mem_biUnion.1 hy with ⟨s, hs, hys⟩
    have hyx : y < x := hgt_t y (Finset.mem_biUnion.2
      ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_le_of_lt (Finset.mem_filter.1 hs).2 hlt⟩,
        hys⟩)
    exact absurd (lt_of_le_of_lt hxy hyx) (lt_irrefl x)
  · intro t₁ t₂ hlt x y ⟨_, _, z, hz, hxz⟩ ⟨_, hgt_y, _⟩
    rcases Finset.mem_biUnion.1 hz with ⟨s, hs, hzs⟩
    have hzy : z < y := hgt_y z (Finset.mem_biUnion.2
      ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_le_of_lt (Finset.mem_filter.1 hs).2 hlt⟩,
        hzs⟩)
    exact lt_of_le_of_lt hxz hzy
  · intro t s x ⟨_, hgt, y, hy, hxy⟩ hxs
    have hx_tot : x ∈ windowTotal W :=
      Finset.mem_biUnion.2 ⟨s, Finset.mem_univ _, hxs⟩
    have hx_sl : x ∈ windowSlice W t := (mem_windowSlice W t x).2 ⟨hx_tot, hgt, y, hy, hxy⟩
    exact (windowSlice_partition W hsep).2.2 t s x hx_sl hxs

/-- **Primary-Chain 48-Block Localization**: if `x : DomElem I u` lies in slice `t` of band
`bands[m]` and realizes ANY active type `α ∈ Act` at margin `bandBuf = 52`, then `α ∈ bands[m]`
and its primary block `b` on `bands[m].chain` lies in the `48`-block window starting at `t`
(if `desc = false`) or ending at `t.rev` (if `desc = true`). -/
theorem band_slice_localizes {Γ Ω : Type*} [Finite Γ] [Fintype Ω]
    (I : TwoDimFOInterp Γ Ω) {u : List Γ} (hvalid : ∃ v, I.Represents u v) {E : ℕ}
    (ctx : MultiChainCtx u (I.qRank + 2)) (extPos : Fin E → Fin u.length)
    (Act : Finset (ActiveSpec Γ I.qRank ctx.numChains E))
    (info : ∀ α ∈ Act, α.PrimInfo I ctx extPos)
    (bands : List (BandData I ctx E))
    (hsub : ∀ B ∈ bands, B.types ⊆ Act)
    (hcov : ∀ α ∈ Act, ∃ B ∈ bands, α ∈ B.types)
    (hord : ∀ (m₁ m₂ : Fin bands.length), m₁ < m₂ →
      ∀ α ∈ bands[m₁].types, ∀ β ∈ bands[m₂].types, ActiveLt I ctx extPos α β)
    (hcd : ∀ (B : BandData I ctx E) (hB : B ∈ bands) (α : ActiveSpec Γ I.qRank ctx.numChains E)
        (hα : α ∈ B.types),
      (info α (hsub B hB hα)).chain = B.chain ∧ (info α (hsub B hB hα)).desc = B.desc)
    (hsync : ∀ (B : BandData I ctx E) (hB : B ∈ bands)
        (α : ActiveSpec Γ I.qRank ctx.numChains E) (hα : α ∈ B.types)
        (β : ActiveSpec Γ I.qRank ctx.numChains E) (hβ : β ∈ B.types),
      ActiveSync I ctx extPos (info α (hsub B hB hα)) (info β (hsub B hB hβ)))
    (m : Fin bands.length) (t : Fin (ctx.chain bands[m].chain).len)
    (x : DomElem I u) :
    let _ := domElemLinearOrder I hvalid
    let B := bands[m]
    let hBm : B ∈ bands := List.getElem_mem m.2
    let infoB := fun α (hα : α ∈ B.types) => info α (hsub B hBm hα)
    let W := bandBlockSet I ctx extPos B infoB (fun α hα => (hcd B hBm α hα).1)
    bandSliceSet W t x →
    ∀ (α : ActiveSpec Γ I.qRank ctx.numChains E) (hα : α ∈ Act),
      α.RealizesMargin ctx extPos bandBuf x.val →
      ∃ (hαB : α ∈ B.types) (b : Fin (ctx.chain B.chain).len),
        PrimAt (info α hα) x.val (b.cast (by rw [(hcd B hBm α hαB).1])) ∧
        (if B.desc then b.1 ≤ t.rev.1 ∧ t.rev.1 < b.1 + bandGap
         else t.1 ≤ b.1 ∧ b.1 < t.1 + bandGap) := by
  intro _ B hBm infoB W hsl α hα hxr
  have htot_eq : windowTotal W = bandRealSet I ctx extPos B :=
    windowTotal_bandBlockSet I ctx extPos B infoB (fun γ hγ => (hcd B hBm γ hγ).1)
  -- First show `α ∈ B.types` because `x` lies in `[min(B), max(B)]`.
  have hαB : α ∈ B.types := by
    obtain ⟨B', hB', hαB'⟩ := hcov α hα
    obtain ⟨m', hm', rfl⟩ := List.getElem_of_mem hB'
    let m'f : Fin bands.length := ⟨m', hm'⟩
    rcases lt_trichotomy m'f m with hlt | heq | hgt
    · rcases hsl.1 with ⟨w₁, hw₁, hw1x⟩
      rw [htot_eq] at hw₁
      rcases (mem_bandRealSet I ctx extPos B w₁).1 hw₁ with ⟨γ, hγ, hwr⟩
      have hxlt : x < w₁ := hord m'f m hlt α hαB' γ hγ x.val w₁.val hxr hwr
      exact absurd (lt_of_lt_of_le hxlt hw1x) (lt_irrefl x)
    · subst heq; exact hαB'
    · rcases hsl.2.2 with ⟨w₂, hw₂, hxw2⟩
      have hw₂_tot : w₂ ∈ windowTotal W := by
        rcases Finset.mem_biUnion.1 hw₂ with ⟨s, _, hws⟩
        exact Finset.mem_biUnion.2 ⟨s, Finset.mem_univ _, hws⟩
      rw [htot_eq] at hw₂_tot
      rcases (mem_bandRealSet I ctx extPos B w₂).1 hw₂_tot with ⟨γ, hγ, hwr⟩
      have hwlt : w₂ < x := hord m m'f hgt γ hγ α hαB' w₂.val x.val hwr hxr
      exact absurd (lt_of_le_of_lt hxw2 hwlt) (lt_irrefl x)
  obtain ⟨i, _, hpi⟩ := (info α hα).exists_primAt hxr
  let b : Fin (ctx.chain B.chain).len := i.cast (by rw [(hcd B hBm α hαB).1])
  let s : Fin (ctx.chain B.chain).len := if B.desc then b.rev else b
  have hxs : x ∈ W s := by
    refine (mem_bandBlockSet I ctx extPos B infoB _ s x).2 ⟨α, hαB, hxr, ?_⟩
    have hsb : (if B.desc then s.rev else s) = b := by
      cases hd : B.desc <;> simp only [s, hd, Bool.false_eq_true, ↓reduceIte, Fin.rev_rev]
    rw [hsb]
    convert hpi using 1
    exact Fin.ext rfl
  have hsep := bandBlockSet_sep I hvalid ctx extPos B infoB
    (fun γ hγ => hcd B hBm γ hγ) (fun γ hγ δ hδ => hsync B hBm γ hγ δ hδ)
  have hloc := (band_slice_partition W hsep).2.2 t s x hsl hxs
  refine ⟨hαB, b, by convert hpi using 1; exact Fin.ext rfl, ?_⟩
  cases hd : B.desc <;> simp only [s, hd, Bool.false_eq_true, ↓reduceIte] at hloc ⊢
  · exact hloc
  · simp only [Fin.val_rev] at hloc ⊢
    dsimp only [B] at hloc ⊢
    have := b.2; have := t.2; dsimp only [B] at *; omega

end Papers.arxiv_2301_09234
