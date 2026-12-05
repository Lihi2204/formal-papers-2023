module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Layth Al-Hellawi, Rachael Alvir, Barbara F.
   Csima, Xinyue Xie, "Effectiveness of Walker's Cancellation Theorem", arXiv:2309.01844,
   https://arxiv.org/abs/2309.01844. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01844.NumberedGroups
public import Papers.arxiv_2309_01844.WalkerAlgebra
import all Papers.arxiv_2309_01844.NumberedGroups
import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import PaperLib.Computability.EffectiveAlgebra.Basic
import PaperLib.Computability.Primrec.Arithmetic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.QuotientRing
import TauCeti.Computability.Primrec.Bitwise

/-!
# Computable Finite Cyclic Cancellation and Direct-Sum Peeling Combinators

Computable inverse and subgroup-pushforward combinators on numbered abelian groups $\mathcal{G}_e$,
direct-sum list-tail decomposition predicates and computable head/tail peeling subgroup indices,
and effective direct-sum peeling infrastructure for Layth Al-Hellawi, Rachael Alvir, Barbara F.
Csima, and Xinyue Xie, *"Effectiveness of Walker's Cancellation Theorem"* (`arXiv:2309.01844`,
`Draft2.tex`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2309_01844.invIsoIndex`, `Papers.arxiv_2309_01844.IsGroupIsoIndex.symm`,
  `Papers.arxiv_2309_01844.evalCode_invIsoIndex`: computable inverse of a subgroup isomorphism
  index.
- `Papers.arxiv_2309_01844.mapSubgroupIndex`,
  `Papers.arxiv_2309_01844.isCompSubgroupIndex_mapSubgroupIndex`,
  `Papers.arxiv_2309_01844.compSubgroup_mapSubgroupIndex`: pushforward of a computable subgroup
  along a computable isomorphism index.
- `Papers.arxiv_2309_01844.directSumTail`, `Papers.arxiv_2309_01844.IsInternalListTail`,
  `Papers.arxiv_2309_01844.isInternalListTail_of_isInternal_append`,
  `Papers.arxiv_2309_01844.IsInternalListTail.cons_split`,
  `Papers.arxiv_2309_01844.IsInternalListTail.map_equiv`: direct-sum list-tail decomposition
  and transport.
- `Papers.arxiv_2309_01844.peelHeadSubgroupIndex`,
  `Papers.arxiv_2309_01844.peelTailSubgroupIndex`,
  `Papers.arxiv_2309_01844.isCompSubgroupIndex_peelHead`,
  `Papers.arxiv_2309_01844.isCompSubgroupIndex_peelTail`: computable head/tail peeling indices.

## Source correspondence

- Effective finite common-complement cancellation and iterative summand peeling:
  `Draft2.tex`, lines 126 and 415–426 (`arXiv:2309.01844`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_01844

open Encodable Denumerable

open scoped DirectSum

/-! ### Partial recursive conditional combinator and isomorphism inversion -/

private theorem partrec_cond {α σ : Type*} [Primcodable α] [Primcodable σ]
    {c : α → Bool} {f g : α →. σ} (hc : Computable c) (hf : Partrec f) (hg : Partrec g) :
    Partrec (fun a ↦ if c a then f a else g a) :=
  (Partrec.cond hc hf hg).of_eq fun a ↦ by cases c a <;> rfl

private def invIsoStep (p : (ℕ × ℕ × ℕ × ℕ) × ℕ) (n : ℕ) : Option ℕ :=
  let y := n.unpair.1
  let s := n.unpair.2
  if decide (Nat.Partrec.Code.evaln s
        (ofNat Nat.Partrec.Code (groupDomIdx p.1.1)) y = some 1) &&
      decide (Nat.Partrec.Code.evaln s (ofNat Nat.Partrec.Code p.1.2.1) y = some 1) &&
      decide (Nat.Partrec.Code.evaln s (ofNat Nat.Partrec.Code p.1.2.2.1) p.2 = some 1) &&
      decide (Nat.Partrec.Code.evaln s (ofNat Nat.Partrec.Code p.1.2.2.2) y = some p.2) then
    some y
  else none

private theorem primrec₂_invIsoStep : Primrec₂ invIsoStep := by
  let Q := ((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ
  let py : Q → ℕ := fun q ↦ q.2.unpair.1
  let ps : Q → ℕ := fun q ↦ q.2.unpair.2
  let pe : Q → ℕ := fun q ↦ q.1.1.1
  let pg : Q → ℕ := fun q ↦ q.1.1.2.1
  let ph : Q → ℕ := fun q ↦ q.1.1.2.2.1
  let pidx : Q → ℕ := fun q ↦ q.1.1.2.2.2
  let px : Q → ℕ := fun q ↦ q.1.2
  have hy : Primrec py := Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
  have hs : Primrec ps := Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
  have he : Primrec pe := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hg : Primrec pg := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hh : Primrec ph :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  have hidx : Primrec pidx :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  have hx : Primrec px := Primrec.snd.comp Primrec.fst
  have hev {c z : Q → ℕ} (hc : Primrec c) (hz : Primrec z) :
      Primrec (fun q ↦ Nat.Partrec.Code.evaln (ps q) (ofNat Nat.Partrec.Code (c q)) (z q)) :=
    Nat.Partrec.Code.primrec_evaln.comp
      ((hs.pair ((Primrec.ofNat Nat.Partrec.Code).comp hc)).pair hz)
  have hEq {f g : Q → Option ℕ} (hf : Primrec f) (hg' : Primrec g) :
      Primrec (fun q ↦ decide (f q = g q)) :=
    (Primrec.eq.comp hf hg').decide
  have hc1 := hEq (hev (primrec_groupDomIdx.comp he) hy) (Primrec.const (some 1))
  have hc2 := hEq (hev hg hy) (Primrec.const (some 1))
  have hc3 := hEq (hev hh hx) (Primrec.const (some 1))
  have hc4 := hEq (hev hidx hy) (Primrec.option_some.comp hx)
  have hcond := Primrec.and.comp (Primrec.and.comp (Primrec.and.comp hc1 hc2) hc3) hc4
  exact (Primrec.cond hcond (Primrec.option_some.comp hy) (Primrec.const none)).to₂.of_eq
    fun p n ↦ by simp [invIsoStep, py, ps, pe, pg, ph, pidx, px]

private def invIsoPart (p : ℕ × ℕ × ℕ × ℕ) (x : ℕ) : Part ℕ :=
  Nat.rfindOpt (invIsoStep (p, x))

private theorem partrec₂_invIsoPart : Partrec₂ invIsoPart :=
  Partrec.rfindOpt primrec₂_invIsoStep.to_comp

private theorem invIsoIndexSpec :
    ∃ idx : ℕ × ℕ × ℕ × ℕ → ℕ, Computable idx ∧
      ∀ a x, evalCode (idx a) x = invIsoPart a x :=
  exists_computable_index_of_partrec₂ partrec₂_invIsoPart

/-- Given group index `e`, subgroup indices `g, h`, and an isomorphism index `idx : G → H`,
computes an index for the inverse isomorphism `H → G`. -/
noncomputable def invIsoIndex (e g h idx : ℕ) : ℕ :=
  invIsoIndexSpec.choose (e, g, h, idx)

/-- `invIsoIndex` is computable in `(e, g, h, idx)`. -/
theorem computable_invIsoIndex :
    Computable (fun p : ℕ × ℕ × ℕ × ℕ ↦ invIsoIndex p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  invIsoIndexSpec.choose_spec.1

private theorem evalCode_invIsoIndex_raw (e g h idx x : ℕ) :
    evalCode (invIsoIndex e g h idx) x = invIsoPart (e, g, h, idx) x :=
  invIsoIndexSpec.choose_spec.2 (e, g, h, idx) x

attribute [local irreducible] invIsoPart invIsoIndex

private theorem evaln_of_evalCode {c x y : ℕ} (h : evalCode c x = Part.some y) :
    ∃ s, y ∈ Nat.Partrec.Code.evaln s (ofNat Nat.Partrec.Code c) x :=
  Nat.Partrec.Code.evaln_complete.mp (Part.eq_some_iff.mp (by rw [evalCode_def] at h; exact h))

/-- If `idx` computes `φ : compSubgroup he hg ≃+ compSubgroup he hh`, then
`invIsoIndex e g h idx` evaluates on every `y ∈ compSubgroup he hh` to `(φ.symm y).1.val`. -/
theorem evalCode_invIsoIndex {e g h idx : ℕ} {he : IsCompAbelianGroupIndex e}
    {hg : IsCompSubgroupIndex he g} {hh : IsCompSubgroupIndex he h}
    (φ : compSubgroup he hg ≃+ compSubgroup he hh)
    (hφ : ∀ x : compSubgroup he hg, evalCode idx x.1.val = Part.some (φ x).1.val)
    (y : compSubgroup he hh) :
    evalCode (invIsoIndex e g h idx) y.1.val = Part.some (φ.symm y).1.val := by
  rw [evalCode_invIsoIndex_raw, invIsoPart]
  set z := φ.symm y
  have hz_dom : evalCode (groupDomIdx e) z.1.val = Part.some 1 :=
    (mem_compSet_iff).mp z.1.property
  have hz_g : evalCode g z.1.val = Part.some 1 :=
    (mem_compSet_iff).mp ((mem_compSubgroup_iff _).mp z.2)
  have hy_h : evalCode h y.1.val = Part.some 1 :=
    (mem_compSet_iff).mp ((mem_compSubgroup_iff _).mp y.2)
  have hz_idx : evalCode idx z.1.val = Part.some y.1.val := by simpa [z] using hφ z
  obtain ⟨s₁, hs₁⟩ := evaln_of_evalCode hz_dom
  obtain ⟨s₂, hs₂⟩ := evaln_of_evalCode hz_g
  obtain ⟨s₃, hs₃⟩ := evaln_of_evalCode hy_h
  obtain ⟨s₄, hs₄⟩ := evaln_of_evalCode hz_idx
  let s := max (max s₁ s₂) (max s₃ s₄)
  have hs₁' := Nat.Partrec.Code.evaln_mono (k₂ := s) (by omega) hs₁
  have hs₂' := Nat.Partrec.Code.evaln_mono (k₂ := s) (by omega) hs₂
  have hs₃' := Nat.Partrec.Code.evaln_mono (k₂ := s) (by omega) hs₃
  have hs₄' := Nat.Partrec.Code.evaln_mono (k₂ := s) (by omega) hs₄
  have hstep_z : invIsoStep ((e, g, h, idx), y.1.val) (Nat.pair z.1.val s) = some z.1.val := by
    dsimp [invIsoStep]
    simp [Option.mem_def.mp hs₁', Option.mem_def.mp hs₂', Option.mem_def.mp hs₃',
      Option.mem_def.mp hs₄']
  have hdom : (Nat.rfindOpt (invIsoStep ((e, g, h, idx), y.1.val))).Dom :=
    Nat.rfindOpt_dom.mpr ⟨Nat.pair z.1.val s, z.1.val, hstep_z⟩
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec (Part.get_mem hdom)
  dsimp [invIsoStep] at hn
  split_ifs at hn with hcond
  · simp only [Option.mem_def, Option.some.injEq] at hn
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    have hg_eval : evalCode g n.unpair.1 = Part.some 1 := by
      rw [evalCode_def]; exact Part.eq_some_iff.mpr (Nat.Partrec.Code.evaln_sound hcond.1.1.2)
    have hidx_eval : evalCode idx n.unpair.1 = Part.some y.1.val := by
      rw [evalCode_def]; exact Part.eq_some_iff.mpr (Nat.Partrec.Code.evaln_sound hcond.2)
    have hw_mem : n.unpair.1 ∈ compSet g := (mem_compSet_iff).mpr hg_eval
    let w : compSubgroup he hg := ⟨⟨n.unpair.1, hg.subset_dom hw_mem⟩,
      (mem_compSubgroup_iff _).mpr hw_mem⟩
    have hφw : φ w = y := Subtype.ext (CompGroup.ext
      (Part.some_injective ((hφ w).symm.trans hidx_eval)))
    have hwz : w = z := (φ.eq_symm_apply.mpr hφw).trans rfl
    have hval_eq : (Nat.rfindOpt (invIsoStep ((e, g, h, idx), y.1.val))).get hdom = z.1.val := by
      rw [← hn]; exact congrArg (fun t : compSubgroup he hg ↦ t.1.val) hwz
    exact Part.eq_some_iff.mpr (hval_eq ▸ Part.get_mem hdom)
  · simp at hn

attribute [local irreducible] invIsoStep

/-- Inversion of computable subgroup isomorphism indices: `invIsoIndex e g h idx` computes
`H ≃+ G` whenever `idx` computes `G ≃+ H`. -/
theorem IsGroupIsoIndex.symm {e g h idx : ℕ} {he : IsCompAbelianGroupIndex e}
    {hg : IsCompSubgroupIndex he g} {hh : IsCompSubgroupIndex he h}
    (hidx : IsGroupIsoIndex he hg hh idx) :
    IsGroupIsoIndex he hh hg (invIsoIndex e g h idx) := by
  rw [isGroupIsoIndex_def] at hidx ⊢
  rcases hidx with ⟨φ, hφ⟩
  exact ⟨φ.symm, fun y ↦ evalCode_invIsoIndex φ hφ y⟩

/-! ### Computable subgroup pushforward -/

private noncomputable def mapSubgroupCoreTrue (q : ℕ × ℕ × ℕ) (x : ℕ) : Part ℕ :=
  (evalCode q.2.1 x).bind fun y ↦ (evalCompSetBool q.2.2 y).map fun b ↦ if b then 1 else 0

private noncomputable def mapSubgroupCore (q : ℕ × ℕ × ℕ) (x : ℕ) : Part ℕ :=
  (evalCompSetBool q.1 x).bind fun b ↦ if b then mapSubgroupCoreTrue q x else Part.some 0

private noncomputable def mapSubgroupFun (p : ℕ × ℕ × ℕ × ℕ × ℕ) (x : ℕ) : Part ℕ :=
  mapSubgroupCore (p.2.2.1, invIsoIndex p.1 p.2.1 p.2.2.1 p.2.2.2.1, p.2.2.2.2) x

private theorem computable₂_boolToNat {α : Type*} [Primcodable α] :
    Computable₂ (fun (_ : α) (b : Bool) ↦ if b then 1 else 0) :=
  ((Computable.cond (f := fun _ : α × Bool ↦ 1) (g := fun _ : α × Bool ↦ 0)
    Computable.snd (Computable.const 1) (Computable.const 0)).of_eq
      (g := fun p : α × Bool ↦ if p.2 then 1 else 0)
      fun p ↦ by cases p.2 <;> rfl).to₂

private theorem partrec₂_mapSubgroupCoreTrue : Partrec₂ mapSubgroupCoreTrue := by
  let Q := (ℕ × ℕ × ℕ) × ℕ
  have hinv : Computable (fun r : Q ↦ r.1.2.1) :=
    (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).to_comp
  have hk : Computable (fun r : Q ↦ r.1.2.2) :=
    (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).to_comp
  have hev : Partrec (fun r : Q ↦ evalCode r.1.2.1 r.2) :=
    partrec₂_evalCode.comp hinv Computable.snd
  have hk1 : Computable (fun r : Q × ℕ ↦ r.1.1.2.2) := hk.comp Computable.fst
  have hmem : Partrec₂ (fun (r : Q) (y : ℕ) ↦
      (evalCompSetBool r.1.2.2 y).map fun b ↦ if b then 1 else 0) :=
    (partrec₂_evalCompSetBool.comp hk1 Computable.snd).map computable₂_boolToNat
  exact (hev.bind hmem).to₂

private theorem partrec₂_mapSubgroupCore : Partrec₂ mapSubgroupCore := by
  let Q := (ℕ × ℕ × ℕ) × ℕ
  have hh' : Computable (fun r : Q ↦ r.1.1) := Computable.fst.comp Computable.fst
  have hb1 : Partrec (fun r : Q ↦ evalCompSetBool r.1.1 r.2) :=
    partrec₂_evalCompSetBool.comp hh' Computable.snd
  have htrue : Partrec (fun r : Q × Bool ↦ mapSubgroupCoreTrue r.1.1 r.1.2) :=
    partrec₂_mapSubgroupCoreTrue.comp (Computable.fst.comp Computable.fst)
      (Computable.snd.comp Computable.fst)
  have hbranch : Partrec (fun r : Q × Bool ↦
      if r.2 then mapSubgroupCoreTrue r.1.1 r.1.2 else Part.some 0) :=
    partrec_cond Computable.snd htrue (Computable.partrec (Computable.const 0))
  exact (hb1.bind hbranch.to₂).to₂

private theorem computable_mapSubgroupArg :
    Computable (fun p : ℕ × ℕ × ℕ × ℕ × ℕ ↦
      (p.2.2.1, invIsoIndex p.1 p.2.1 p.2.2.1 p.2.2.2.1, p.2.2.2.2)) := by
  have h3 : Computable (fun p : ℕ × ℕ × ℕ × ℕ × ℕ ↦ p.2.2.1) :=
    (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).to_comp
  have h5 : Computable (fun p : ℕ × ℕ × ℕ × ℕ × ℕ ↦ p.2.2.2.2) :=
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).to_comp
  have htup : Computable (fun p : ℕ × ℕ × ℕ × ℕ × ℕ ↦ (p.1, p.2.1, p.2.2.1, p.2.2.2.1)) :=
    (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))).to_comp
  have hinv : Computable (fun p : ℕ × ℕ × ℕ × ℕ × ℕ ↦
      invIsoIndex p.1 p.2.1 p.2.2.1 p.2.2.2.1) :=
    (computable_invIsoIndex.comp htup).of_eq fun _ ↦ rfl
  exact (h3.pair (hinv.pair h5)).of_eq fun _ ↦ rfl

private theorem partrec₂_mapSubgroupFun : Partrec₂ mapSubgroupFun :=
  (partrec₂_mapSubgroupCore.comp (computable_mapSubgroupArg.comp Computable.fst)
    Computable.snd).to₂

private theorem mapSubgroupIndexSpec :
    ∃ idx : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ, Computable idx ∧
      ∀ a x, evalCode (idx a) x = mapSubgroupFun a x :=
  exists_computable_index_of_partrec₂ partrec₂_mapSubgroupFun

/-- Given group index `e`, subgroup indices `g', h'`, an isomorphism index `idx : G' → H'`, and
a subgroup index `k`, returns the computable-set index of `φ '' (K ∩ G') ≤ H'`. -/
noncomputable def mapSubgroupIndex (e g' h' idx k : ℕ) : ℕ :=
  mapSubgroupIndexSpec.choose (e, g', h', idx, k)

/-- `mapSubgroupIndex` is computable in `(e, g', h', idx, k)`. -/
theorem computable_mapSubgroupIndex :
    Computable (fun p : ℕ × ℕ × ℕ × ℕ × ℕ ↦
      mapSubgroupIndex p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) :=
  mapSubgroupIndexSpec.choose_spec.1

private theorem evalCode_mapSubgroupIndex_raw (e g' h' idx k x : ℕ) :
    evalCode (mapSubgroupIndex e g' h' idx k) x = mapSubgroupFun (e, g', h', idx, k) x :=
  mapSubgroupIndexSpec.choose_spec.2 (e, g', h', idx, k) x

attribute [local irreducible] mapSubgroupCoreTrue mapSubgroupCore mapSubgroupFun mapSubgroupIndex

private theorem evalCode_mapSubgroupIndex_mem_pos {e g' h' idx k : ℕ}
    {he : IsCompAbelianGroupIndex e} {hg' : IsCompSubgroupIndex he g'}
    {hh' : IsCompSubgroupIndex he h'} (hk : IsCompSubgroupIndex he k)
    (φ : compSubgroup he hg' ≃+ compSubgroup he hh')
    (hφ : ∀ x : compSubgroup he hg', evalCode idx x.1.val = Part.some (φ x).1.val)
    {x : ℕ} (hx : x ∈ compSet h')
    (hxk : (φ.symm ⟨⟨x, hh'.subset_dom hx⟩, (mem_compSubgroup_iff _).mpr hx⟩).1.val ∈ compSet k) :
    evalCode (mapSubgroupIndex e g' h' idx k) x = Part.some 1 := by
  rw [evalCode_mapSubgroupIndex_raw, mapSubgroupFun, mapSubgroupCore]
  obtain ⟨b₁, hb₁, hb₁_iff⟩ := hh'.isCompSetIndex.evalCompSetBool_eq (x := x)
  rw [hb₁, Part.bind_some, hb₁_iff.mpr hx, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  rw [mapSubgroupCoreTrue]
  dsimp only
  let xH : compSubgroup he hh' := ⟨⟨x, hh'.subset_dom hx⟩, (mem_compSubgroup_iff _).mpr hx⟩
  rw [evalCode_invIsoIndex φ hφ xH, Part.bind_some]
  obtain ⟨b₂, hb₂, hb₂_iff⟩ := hk.isCompSetIndex.evalCompSetBool_eq (x := (φ.symm xH).1.val)
  rw [hb₂, Part.map_some, hb₂_iff.mpr hxk]
  rfl

private theorem evalCode_mapSubgroupIndex_mem_neg {e g' h' idx k : ℕ}
    {he : IsCompAbelianGroupIndex e} {hg' : IsCompSubgroupIndex he g'}
    {hh' : IsCompSubgroupIndex he h'} (hk : IsCompSubgroupIndex he k)
    (φ : compSubgroup he hg' ≃+ compSubgroup he hh')
    (hφ : ∀ x : compSubgroup he hg', evalCode idx x.1.val = Part.some (φ x).1.val)
    {x : ℕ} (hx : x ∈ compSet h')
    (hxk : (φ.symm ⟨⟨x, hh'.subset_dom hx⟩, (mem_compSubgroup_iff _).mpr hx⟩).1.val ∉ compSet k) :
    evalCode (mapSubgroupIndex e g' h' idx k) x = Part.some 0 := by
  rw [evalCode_mapSubgroupIndex_raw, mapSubgroupFun, mapSubgroupCore]
  obtain ⟨b₁, hb₁, hb₁_iff⟩ := hh'.isCompSetIndex.evalCompSetBool_eq (x := x)
  rw [hb₁, Part.bind_some, hb₁_iff.mpr hx, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  rw [mapSubgroupCoreTrue]
  dsimp only
  let xH : compSubgroup he hh' := ⟨⟨x, hh'.subset_dom hx⟩, (mem_compSubgroup_iff _).mpr hx⟩
  rw [evalCode_invIsoIndex φ hφ xH, Part.bind_some]
  obtain ⟨b₂, hb₂, hb₂_iff⟩ := hk.isCompSetIndex.evalCompSetBool_eq (x := (φ.symm xH).1.val)
  have hb₂f : b₂ = false := Bool.eq_false_iff.mpr fun h ↦ hxk (hb₂_iff.mp h)
  rw [hb₂, Part.map_some, hb₂f]
  rfl

private theorem evalCode_mapSubgroupIndex_not_mem {e g' h' idx k : ℕ}
    {he : IsCompAbelianGroupIndex e} {hh' : IsCompSubgroupIndex he h'}
    {x : ℕ} (hx : x ∉ compSet h') :
    evalCode (mapSubgroupIndex e g' h' idx k) x = Part.some 0 := by
  rw [evalCode_mapSubgroupIndex_raw, mapSubgroupFun, mapSubgroupCore]
  obtain ⟨b₁, hb₁, hb₁_iff⟩ := hh'.isCompSetIndex.evalCompSetBool_eq (x := x)
  have hb₁f : b₁ = false := Bool.eq_false_iff.mpr fun h ↦ hx (hb₁_iff.mp h)
  simp [hb₁, hb₁f]

private theorem mapSubgroupIndex_char {e g' h' idx k : ℕ}
    {he : IsCompAbelianGroupIndex e} {hg' : IsCompSubgroupIndex he g'}
    {hh' : IsCompSubgroupIndex he h'} (hk : IsCompSubgroupIndex he k)
    (φ : compSubgroup he hg' ≃+ compSubgroup he hh')
    (hφ : ∀ x : compSubgroup he hg', evalCode idx x.1.val = Part.some (φ x).1.val) :
    let S : AddSubgroup (CompGroup he) :=
      ((compSubgroup he hk).comap (compSubgroup he hg').subtype).map
        ((compSubgroup he hh').subtype.comp φ.toAddMonoidHom)
    (∀ x : CompGroup he,
      (x ∈ S → evalCode (mapSubgroupIndex e g' h' idx k) x.val = Part.some 1) ∧
      (x ∉ S → evalCode (mapSubgroupIndex e g' h' idx k) x.val = Part.some 0)) := by
  intro S x
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hx' : ((compSubgroup he hh').subtype (φ z)).val ∈ compSet h' :=
      (mem_compSubgroup_iff _).mp (φ z).2
    have hsub : (⟨⟨((compSubgroup he hh').subtype (φ z)).val, hh'.subset_dom hx'⟩,
        (mem_compSubgroup_iff _).mpr hx'⟩ : compSubgroup he hh') = φ z :=
      Subtype.ext (CompGroup.ext rfl)
    have hsymm : φ.symm ⟨⟨((compSubgroup he hh').subtype (φ z)).val, hh'.subset_dom hx'⟩,
        (mem_compSubgroup_iff _).mpr hx'⟩ = z := by
      rw [hsub, φ.symm_apply_apply]
    have hzk : (φ.symm ⟨⟨((compSubgroup he hh').subtype (φ z)).val, hh'.subset_dom hx'⟩,
        (mem_compSubgroup_iff _).mpr hx'⟩).1.val ∈ compSet k := by
      rw [hsymm]
      exact (mem_compSubgroup_iff _).mp hz
    exact evalCode_mapSubgroupIndex_mem_pos hk φ hφ hx' hzk
  · intro hxS
    by_cases hxh' : x.val ∈ compSet h'
    · have hxk : (φ.symm ⟨⟨x.val, hh'.subset_dom hxh'⟩,
          (mem_compSubgroup_iff _).mpr hxh'⟩).1.val ∉ compSet k := by
        intro hmem
        let xH : compSubgroup he hh' := ⟨x, (mem_compSubgroup_iff _).mpr hxh'⟩
        exact hxS ⟨φ.symm xH, (mem_compSubgroup_iff _).mpr hmem, by simp [xH]⟩
      exact evalCode_mapSubgroupIndex_mem_neg hk φ hφ hxh' hxk
    · exact evalCode_mapSubgroupIndex_not_mem (hh' := hh') hxh'

/-- `mapSubgroupIndex e g' h' idx k` is a valid `IsCompSubgroupIndex he` whenever `idx` computes
an isomorphism `G' ≃+ H'` and `k` is a computable subgroup index. -/
theorem isCompSubgroupIndex_mapSubgroupIndex {e g' h' idx k : ℕ}
    (he : IsCompAbelianGroupIndex e) (hg' : IsCompSubgroupIndex he g')
    (hh' : IsCompSubgroupIndex he h') (hk : IsCompSubgroupIndex he k)
    (hidx : IsGroupIsoIndex he hg' hh' idx) :
    IsCompSubgroupIndex he (mapSubgroupIndex e g' h' idx k) := by
  rw [isGroupIsoIndex_def] at hidx
  rcases hidx with ⟨φ, hφ⟩
  let S : AddSubgroup (CompGroup he) :=
    ((compSubgroup he hk).comap (compSubgroup he hg').subtype).map
      ((compSubgroup he hh').subtype.comp φ.toAddMonoidHom)
  have hchar := mapSubgroupIndex_char hk φ hφ
  refine ⟨isCompSetIndex_iff.mpr fun x ↦ ?_, fun x hx ↦ ?_, ⟨S, fun x ↦ ?_⟩⟩
  · by_cases hxh' : x ∈ compSet h'
    · let xH : compSubgroup he hh' := ⟨⟨x, hh'.subset_dom hxh'⟩, (mem_compSubgroup_iff _).mpr hxh'⟩
      by_cases hxk : (φ.symm xH).1.val ∈ compSet k
      · exact Or.inl (evalCode_mapSubgroupIndex_mem_pos hk φ hφ hxh' hxk)
      · exact Or.inr (evalCode_mapSubgroupIndex_mem_neg hk φ hφ hxh' hxk)
    · exact Or.inr (evalCode_mapSubgroupIndex_not_mem (hh' := hh') hxh')
  · by_cases hxh' : x ∈ compSet h'
    · exact hh'.subset_dom hxh'
    · rw [mem_compSet_iff, evalCode_mapSubgroupIndex_not_mem (hh' := hh') hxh'] at hx
      exact absurd (Part.some_injective hx) (by decide)
  · rw [mem_compSet_iff]
    refine ⟨fun hx ↦ (hchar x).1 hx, fun hev ↦ ?_⟩
    by_contra hxS
    rw [(hchar x).2 hxS] at hev
    exact absurd (Part.some_injective hev) (by decide)

/-- Exact subgroup equality for `mapSubgroupIndex`: the pushed subgroup equals the image of
`K ∩ G'` under `φ : G' ≃+ H'` inside `CompGroup he`. -/
theorem compSubgroup_mapSubgroupIndex {e g' h' idx k : ℕ}
    (he : IsCompAbelianGroupIndex e) (hg' : IsCompSubgroupIndex he g')
    (hh' : IsCompSubgroupIndex he h') (hk : IsCompSubgroupIndex he k)
    (φ : compSubgroup he hg' ≃+ compSubgroup he hh')
    (hφ : ∀ x : compSubgroup he hg', evalCode idx x.1.val = Part.some (φ x).1.val) :
    compSubgroup he (isCompSubgroupIndex_mapSubgroupIndex (idx := idx) he hg' hh' hk
        (by rw [isGroupIsoIndex_def]; exact ⟨φ, hφ⟩)) =
      ((compSubgroup he hk).comap (compSubgroup he hg').subtype).map
        ((compSubgroup he hh').subtype.comp φ.toAddMonoidHom) := by
  ext x
  have hchar := mapSubgroupIndex_char hk φ hφ x
  rw [mem_compSubgroup_iff, mem_compSet_iff]
  refine ⟨fun hev ↦ ?_, fun hxS ↦ hchar.1 hxS⟩
  by_contra hxS
  rw [hchar.2 hxS] at hev
  exact absurd (Part.some_injective hev) (by decide)

/-! ### Direct-sum list-tail predicate and splitting lemmas -/

/-- The subgroup generated by a list of cyclic generators `cs` together with a tail subgroup `G`,
defined by `cs.foldr (fun c S ↦ AddSubgroup.zmultiples c ⊔ S) G`. -/
def directSumTail {E : Type*} [AddCommGroup E] (cs : List E) (G : AddSubgroup E) :
    AddSubgroup E :=
  cs.foldr (fun c S ↦ AddSubgroup.zmultiples c ⊔ S) G

theorem directSumTail_def {E : Type*} [AddCommGroup E] (cs : List E) (G : AddSubgroup E) :
    directSumTail cs G = cs.foldr (fun c S ↦ AddSubgroup.zmultiples c ⊔ S) G := by rfl

@[simp]
theorem directSumTail_nil {E : Type*} [AddCommGroup E] (G : AddSubgroup E) :
    directSumTail [] G = G := by rfl

@[simp]
theorem directSumTail_cons {E : Type*} [AddCommGroup E] (c : E) (cs : List E)
    (G : AddSubgroup E) :
    directSumTail (c :: cs) G = AddSubgroup.zmultiples c ⊔ directSumTail cs G := by rfl

/-- `IsInternalListTail cs G K` holds when `K` is the internal direct sum of the cyclic subgroups
`⟨cs[0]⟩, ..., ⟨cs[m-1]⟩` and the tail subgroup `G`. -/
def IsInternalListTail {E : Type*} [AddCommGroup E] (cs : List E) (G K : AddSubgroup E) :
    Prop :=
  DirectSum.IsInternal (Fin.snoc (α := fun _ ↦ AddSubgroup K)
    (fun i : Fin cs.length ↦ (AddSubgroup.zmultiples cs[i]).comap K.subtype)
    (G.comap K.subtype)) ∧ (∀ c ∈ cs, c ∈ K) ∧ G ≤ K

theorem isInternalListTail_def {E : Type*} [AddCommGroup E] (cs : List E)
    (G K : AddSubgroup E) :
    IsInternalListTail cs G K =
      (DirectSum.IsInternal (Fin.snoc (α := fun _ ↦ AddSubgroup K)
        (fun i : Fin cs.length ↦ (AddSubgroup.zmultiples cs[i]).comap K.subtype)
        (G.comap K.subtype)) ∧ (∀ c ∈ cs, c ∈ K) ∧ G ≤ K) := by rfl

private theorem coeAddMonoidHom_fin_eq_sum {M : Type*} [AddCommGroup M] {n : ℕ}
    (S : Fin n → AddSubgroup M) (x : ⨁ i, S i) :
    DirectSum.coeAddMonoidHom S x = ∑ i, (x i : M) := by
  conv_lhs => rw [← DirectSum.sum_univ_of x, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ DirectSum.coeAddMonoidHom_of S i (x i)

private theorem directSumTail_eq_iSup_snoc {E : Type*} [AddCommGroup E] (cs : List E)
    (G : AddSubgroup E) :
    directSumTail cs G =
      ⨆ j : Fin (cs.length + 1),
        Fin.snoc (α := fun _ ↦ AddSubgroup E)
          (fun i : Fin cs.length ↦ AddSubgroup.zmultiples cs[i]) G j := by
  induction cs with
  | nil =>
    simp only [directSumTail_nil, List.length_nil]
    apply le_antisymm
    · exact le_iSup (fun j : Fin 1 ↦ Fin.snoc (α := fun _ ↦ AddSubgroup E)
        (fun i : Fin 0 ↦ AddSubgroup.zmultiples ([][i])) G j) 0
    · exact iSup_le fun j ↦ by fin_cases j; exact le_of_eq (Fin.snoc_last _ _)
  | cons c cs ih =>
    rw [directSumTail_cons, ih]
    apply le_antisymm
    · refine sup_le ?_ (iSup_le fun j ↦ ?_)
      · exact le_iSup (fun j : Fin (cs.length + 2) ↦ Fin.snoc (α := fun _ ↦ AddSubgroup E)
          (fun i : Fin (c :: cs).length ↦ AddSubgroup.zmultiples (c :: cs)[i]) G j) 0
      · refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · rw [Fin.snoc_last]
          have hle := le_iSup (fun j' : Fin ((c :: cs).length + 1) ↦
            Fin.snoc (α := fun _ ↦ AddSubgroup E)
              (fun i : Fin (c :: cs).length ↦ AddSubgroup.zmultiples (c :: cs)[i]) G j')
            (Fin.last (c :: cs).length)
          rwa [Fin.snoc_last] at hle
        · refine le_of_eq_of_le ?_ (le_iSup (fun j' : Fin (cs.length + 2) ↦
            Fin.snoc (α := fun _ ↦ AddSubgroup E)
              (fun i : Fin (c :: cs).length ↦ AddSubgroup.zmultiples (c :: cs)[i]) G j')
            i.succ.castSucc)
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl
    · refine iSup_le fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j
      · rw [Fin.snoc_last]
        have hle := le_iSup (fun j' : Fin (cs.length + 1) ↦ Fin.snoc (α := fun _ ↦ AddSubgroup E)
          (fun i : Fin cs.length ↦ AddSubgroup.zmultiples cs[i]) G j') (Fin.last cs.length)
        rw [Fin.snoc_last] at hle; exact le_sup_of_le_right hle
      · refine Fin.cases (by simp) (fun i' ↦ ?_) i
        rw [Fin.snoc_castSucc]; change AddSubgroup.zmultiples cs[i'] ≤ _
        have hle := le_iSup (fun j' : Fin (cs.length + 1) ↦
          Fin.snoc (α := fun _ ↦ AddSubgroup E)
            (fun i : Fin cs.length ↦ AddSubgroup.zmultiples cs[i]) G j') i'.castSucc
        rw [Fin.snoc_castSucc] at hle; exact le_sup_of_le_right hle

private theorem isInternal_fin_map_equiv {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {m n : ℕ} (hmn : m = n) (e : M ≃+ N) {S : Fin m → AddSubgroup M} {T : Fin n → AddSubgroup N}
    (hST : ∀ i : Fin m, (S i).map e.toAddMonoidHom = T (Fin.cast hmn i))
    (hS : DirectSum.IsInternal S) : DirectSum.IsInternal T := by
  subst hmn
  refine ⟨(injective_iff_map_eq_zero _).mpr fun y hy ↦ ?_, fun b ↦ ?_⟩
  · have hy_sum : ∑ i, (y i : N) = 0 := (coeAddMonoidHom_fin_eq_sum T y).symm.trans hy
    have hmem : ∀ i, e.symm (y i : N) ∈ S i := fun i ↦ by
      have h1 : (y i : N) ∈ (S i).map e.toAddMonoidHom := by rw [hST i]; exact (y i).2
      rcases h1 with ⟨x, hx, hxy⟩; simpa [← hxy] using hx
    let x : ⨁ i, S i :=
      DirectSum.mk (fun i : Fin m ↦ ↥(S i)) Finset.univ fun i ↦ ⟨e.symm (y i : N), hmem i⟩
    have hxi_val (i : Fin m) : (x i : M) = e.symm (y i : N) := by
      dsimp [x]; rw [DirectSum.mk_apply_of_mem (Finset.mem_univ i)]
    have hx0 : DirectSum.coeAddMonoidHom S x = 0 := by
      rw [coeAddMonoidHom_fin_eq_sum]
      have hsum : ∑ i, (x i : M) = e.symm (∑ i, (y i : N)) := by
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ hxi_val i
      rw [hsum, hy_sum, map_zero]
    have hxe : x = 0 := hS.injective hx0
    apply DirectSum.ext; intro i
    have hxi : (x i : M) = 0 := congrArg Subtype.val (congrArg (fun d : ⨁ i, S i ↦ d i) hxe)
    rw [hxi_val i] at hxi
    exact Subtype.ext (e.symm.injective (by simpa using hxi))
  · obtain ⟨x, hx⟩ := hS.surjective (e.symm b)
    have hx_sum : ∑ i, (x i : M) = e.symm b := (coeAddMonoidHom_fin_eq_sum S x).symm.trans hx
    let y : ⨁ i, T i := DirectSum.mk (fun i : Fin m ↦ ↥(T i)) Finset.univ fun i ↦
      ⟨e (x i : M), hST i ▸ ⟨(x i : M), (x i).2, rfl⟩⟩
    have hyi_val (i : Fin m) : (y i : N) = e (x i : M) := by
      dsimp [y]; rw [DirectSum.mk_apply_of_mem (Finset.mem_univ i)]
    refine ⟨y, ?_⟩
    rw [coeAddMonoidHom_fin_eq_sum]
    have hsum : ∑ i, (y i : N) = e (∑ i, (x i : M)) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ hyi_val i
    rw [hsum, hx_sum, e.apply_symm_apply]

private theorem isInternal_of_directSum_compl {E : Type*} [AddCommGroup E]
    {A G : AddSubgroup E} (hAG : IsCompl A G) (csA : List A)
    (hInt : DirectSum.IsInternal (fun i : Fin csA.length ↦ AddSubgroup.zmultiples csA[i])) :
    DirectSum.IsInternal (Fin.snoc (α := fun _ ↦ AddSubgroup E)
      (fun i : Fin csA.length ↦ AddSubgroup.zmultiples (csA[i] : E)) G) := by
  let F : Fin (csA.length + 1) → AddSubgroup E := Fin.snoc (α := fun _ ↦ AddSubgroup E)
    (fun i : Fin csA.length ↦ AddSubgroup.zmultiples (csA[i] : E)) G
  refine ⟨(injective_iff_map_eq_zero _).mpr fun y hy ↦ ?_, fun e ↦ ?_⟩
  · have hsum : ∑ j, (y j : E) = 0 := (coeAddMonoidHom_fin_eq_sum F y).symm.trans hy
    rw [Fin.sum_univ_castSucc] at hsum
    have hy_zmult : ∀ i : Fin csA.length,
        (y i.castSucc : E) ∈ AddSubgroup.zmultiples (csA[i] : E) := fun i ↦ by
      simpa only [F, Fin.snoc_castSucc] using (y i.castSucc).2
    have hmemA : ∀ i : Fin csA.length, (y i.castSucc : E) ∈ A := fun i ↦ by
      rcases AddSubgroup.mem_zmultiples_iff.mp (hy_zmult i) with ⟨z, hz⟩
      rw [← hz]; exact A.zsmul_mem (csA[i]).2 z
    have hsumA : ∑ i : Fin csA.length, (y i.castSucc : E) ∈ A :=
      AddSubgroup.sum_mem A fun i _ ↦ hmemA i
    have hlastG : (y (Fin.last csA.length) : E) ∈ G := by
      simpa only [F, Fin.snoc_last] using (y (Fin.last csA.length)).2
    have hlast0 : (y (Fin.last csA.length) : E) = 0 := by
      have heq : (y (Fin.last csA.length) : E) = -(∑ i : Fin csA.length, (y i.castSucc : E)) :=
        eq_neg_of_add_eq_zero_right hsum
      exact AddSubgroup.mem_bot.mp (hAG.disjoint.le_bot ⟨heq ▸ A.neg_mem hsumA, hlastG⟩)
    have hsumA0 : ∑ i : Fin csA.length, (y i.castSucc : E) = 0 := by simpa [hlast0] using hsum
    let x : ⨁ i : Fin csA.length, AddSubgroup.zmultiples csA[i] :=
      DirectSum.mk (fun i : Fin csA.length ↦ ↥(AddSubgroup.zmultiples csA[i])) Finset.univ
        fun i ↦
        ⟨⟨(y i.1.castSucc : E), hmemA i.1⟩, by
          rcases AddSubgroup.mem_zmultiples_iff.mp (hy_zmult i.1) with ⟨z, hz⟩
          exact ⟨z, Subtype.ext hz⟩⟩
    have hxi_val (i : Fin csA.length) : (x i : A).1 = (y i.castSucc : E) := by
      dsimp [x]; rw [DirectSum.mk_apply_of_mem (Finset.mem_univ i)]
    have hx0 : DirectSum.coeAddMonoidHom (fun i ↦ AddSubgroup.zmultiples csA[i]) x = 0 := by
      rw [coeAddMonoidHom_fin_eq_sum]; refine Subtype.ext ?_
      change A.subtype (∑ i : Fin csA.length, (x i : A)) = (0 : A).1
      rw [map_sum, ZeroMemClass.coe_zero, ← hsumA0]
      exact Finset.sum_congr rfl fun i _ ↦ hxi_val i
    have hxe : x = 0 := hInt.injective hx0
    apply DirectSum.ext; intro j
    refine Fin.lastCases (Subtype.ext (by simpa using hlast0)) (fun i ↦ Subtype.ext ?_) j
    have hxi : (x i : A).1 = 0 :=
      congrArg (fun z : AddSubgroup.zmultiples csA[i] ↦ z.1.1)
        (congrArg (fun d : ⨁ i, AddSubgroup.zmultiples csA[i] ↦ d i) hxe)
    rw [hxi_val i] at hxi; exact hxi
  · have he : e ∈ A ⊔ G := by rw [hAG.codisjoint.eq_top]; trivial
    rcases AddSubgroup.mem_sup.mp he with ⟨a, ha, g, hg, hag⟩
    obtain ⟨x, hx⟩ := hInt.surjective ⟨a, ha⟩
    have hx_sum : ∑ i : Fin csA.length, (x i : A).1 = a := by
      simpa using congrArg Subtype.val ((coeAddMonoidHom_fin_eq_sum _ x).symm.trans hx)
    have hmemF (i : Fin csA.length) : (x i : A).1 ∈ F i.castSucc := by
      dsimp [F]; rw [Fin.snoc_castSucc]
      rcases AddSubgroup.mem_zmultiples_iff.mp (x i).2 with ⟨z, hz⟩
      exact ⟨z, congrArg Subtype.val hz⟩
    have hgF : g ∈ F (Fin.last csA.length) := by dsimp [F]; rw [Fin.snoc_last]; exact hg
    let y : ⨁ j, F j :=
      (∑ i : Fin csA.length, DirectSum.of (fun j ↦ ↥(F j)) i.castSucc ⟨(x i : A).1, hmemF i⟩) +
      DirectSum.of (fun j ↦ ↥(F j)) (Fin.last csA.length) ⟨g, hgF⟩
    refine ⟨y, ?_⟩
    change DirectSum.coeAddMonoidHom F y = e
    dsimp [y]; rw [map_add, map_sum]; simp only [DirectSum.coeAddMonoidHom_of]; rw [hx_sum, hag]

/-- Converts an internal direct-sum decomposition of `A` along `Fin.append af a` and a
complement `IsCompl A G` in `E` into `IsInternalListTail (List.ofFn af ++ List.ofFn a) G ⊤`. -/
theorem isInternalListTail_of_isInternal_append {E : Type*} [AddCommGroup E]
    {A G : AddSubgroup E} (hAG : IsCompl A G) {k r : ℕ} (af : Fin k → A) (a : Fin r → A)
    (hInt : DirectSum.IsInternal
      (fun idx : Fin (k + r) ↦ AddSubgroup.zmultiples (Fin.append af a idx))) :
    IsInternalListTail
      (List.ofFn (fun i ↦ (af i : E)) ++ List.ofFn (fun j ↦ (a j : E))) G ⊤ := by
  let csA : List A := List.ofFn af ++ List.ofFn a
  have hlen : csA.length = k + r := by simp [csA]
  have hcsA_get : ∀ i : Fin csA.length, csA[i] = Fin.append af a (Fin.cast hlen i) := fun i ↦ by
    dsimp [csA]
    rcases lt_or_ge i.1 k with hik | hki
    · rw [List.getElem_append_left (by simpa using hik), List.getElem_ofFn]
      have hcast : Fin.cast hlen i = Fin.castAdd r ⟨i.1, hik⟩ := Fin.ext rfl
      rw [hcast, Fin.append_left]
    · rw [List.getElem_append_right (by simpa using hki), List.getElem_ofFn]
      have hcast : Fin.cast hlen i = Fin.natAdd k ⟨i.1 - k, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [hcast, Fin.append_right]
      exact congrArg a (Fin.ext (by simp))
  have hIntList : DirectSum.IsInternal (fun i : Fin csA.length ↦ AddSubgroup.zmultiples csA[i]) :=
    isInternal_fin_map_equiv hlen.symm (AddEquiv.refl A)
      (fun i ↦ by
        have heq := hcsA_get (Fin.cast hlen.symm i)
        have hcast : Fin.cast hlen (Fin.cast hlen.symm i) = i := Fin.ext rfl
        rw [hcast] at heq; ext x; simp [heq])
      hInt
  have hbase := isInternal_of_directSum_compl hAG csA hIntList
  let csE : List E := List.ofFn (fun i ↦ (af i : E)) ++ List.ofFn (fun j ↦ (a j : E))
  have hcsE : csE = csA.map Subtype.val := by
    simp [csE, csA, List.map_append, List.map_ofFn, Function.comp_def]
  have hlenE : csA.length + 1 = csE.length + 1 := by simp [hcsE]
  rw [isInternalListTail_def]
  refine ⟨isInternal_fin_map_equiv hlenE AddSubgroup.topEquiv.symm (fun j ↦ ?_) hbase,
    fun _ _ ↦ trivial, le_top⟩
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · rw [Fin.cast_last, Fin.snoc_last]
    change G.map AddSubgroup.topEquiv.symm.toAddMonoidHom =
      Fin.snoc (α := fun _ ↦ AddSubgroup (⊤ : AddSubgroup E))
        (fun i : Fin csE.length ↦ (AddSubgroup.zmultiples csE[i]).comap (⊤ : AddSubgroup E).subtype)
        (G.comap (⊤ : AddSubgroup E).subtype) (Fin.last csE.length)
    rw [Fin.snoc_last]; ext ⟨y, hy⟩
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hyG ↦ ⟨y, hyG, Subtype.ext rfl⟩⟩
    have hval : x = y := congrArg Subtype.val hxy
    change y ∈ G; rwa [← hval]
  · rw [Fin.cast_castSucc, Fin.snoc_castSucc]
    change (AddSubgroup.zmultiples (csA[i.1] : E)).map AddSubgroup.topEquiv.symm.toAddMonoidHom =
      Fin.snoc (α := fun _ ↦ AddSubgroup (⊤ : AddSubgroup E))
        (fun i : Fin csE.length ↦ (AddSubgroup.zmultiples csE[i]).comap (⊤ : AddSubgroup E).subtype)
        (G.comap (⊤ : AddSubgroup E).subtype) (Fin.cast (Nat.succ.inj hlenE) i).castSucc
    rw [Fin.snoc_castSucc]
    have hget : csE[i.1]'(by simp [hcsE]) = (csA[i.1] : E) := by simp [hcsE]
    ext ⟨y, hy⟩
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hyz ↦ ?_⟩
    · have hval : x = y := congrArg Subtype.val hxy
      change y ∈ AddSubgroup.zmultiples csE[i.1]
      rw [hget, ← hval]; exact hx
    · change y ∈ AddSubgroup.zmultiples csE[i.1] at hyz
      rw [hget] at hyz; exact ⟨y, hyz, Subtype.ext rfl⟩

/-- Peels the head cyclic summand `⟨c⟩` from `IsInternalListTail (c :: cs) G ⊤`, producing
`IsCompl ⟨c⟩ (directSumTail cs G)` and `IsInternalListTail cs G (directSumTail cs G)`. -/
theorem IsInternalListTail.cons_split {E : Type*} [AddCommGroup E] {c : E} {cs : List E}
    {G : AddSubgroup E} (h : IsInternalListTail (c :: cs) G ⊤) :
    IsCompl (AddSubgroup.zmultiples c) (directSumTail cs G) ∧
      IsInternalListTail cs G (directSumTail cs G) := by
  rw [isInternalListTail_def] at h
  let F : Fin (cs.length + 2) → AddSubgroup E := Fin.snoc (α := fun _ ↦ AddSubgroup E)
    (fun i : Fin (c :: cs).length ↦ AddSubgroup.zmultiples (c :: cs)[i]) G
  have hF_int : DirectSum.IsInternal F :=
    isInternal_fin_map_equiv rfl AddSubgroup.topEquiv (fun i ↦ by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> ext y <;>
        simp [F, AddSubgroup.mem_addSubgroupOf]) h.1
  let Ftail : Fin (cs.length + 1) → AddSubgroup E := Fin.snoc (α := fun _ ↦ AddSubgroup E)
    (fun i : Fin cs.length ↦ AddSubgroup.zmultiples cs[i]) G
  have hF_succ (j : Fin (cs.length + 1)) : F j.succ = Ftail j := by
    refine Fin.lastCases (by simp [F, Ftail]) (fun i ↦ ?_) j
    dsimp [F, Ftail]; rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl
  have htail_eq : directSumTail cs G = ⨆ j : Fin (cs.length + 1), Ftail j :=
    directSumTail_eq_iSup_snoc cs G
  have hrange_tail : (DirectSum.coeAddMonoidHom Ftail).range = directSumTail cs G := by
    rw [htail_eq]; apply le_antisymm
    · rintro _ ⟨xtail, rfl⟩; rw [coeAddMonoidHom_fin_eq_sum]
      exact AddSubgroup.sum_mem _ fun j _ ↦ AddSubgroup.mem_iSup_of_mem j (xtail j).2
    · refine iSup_le fun j x hx ↦ ⟨DirectSum.of (fun k ↦ ↥(Ftail k)) j ⟨x, hx⟩, by simp⟩
  have hF0 : F 0 = AddSubgroup.zmultiples c := by simp [F]
  have hcompl : IsCompl (AddSubgroup.zmultiples c) (directSumTail cs G) := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    refine ⟨le_antisymm (fun z hz ↦ ?_) bot_le, eq_top_iff.mpr fun e _ ↦ ?_⟩
    · obtain ⟨xtail, hxtail⟩ := show z ∈ (DirectSum.coeAddMonoidHom Ftail).range from
        hrange_tail ▸ hz.2
      have hxtail_sum : ∑ j, (xtail j : E) = z :=
        (coeAddMonoidHom_fin_eq_sum _ xtail).symm.trans hxtail
      have hmem0 : z ∈ F (0 : Fin (cs.length + 2)) := by rw [hF0]; exact hz.1
      have hmem_succ (j : Fin (cs.length + 1)) : (xtail j : E) ∈ F j.succ := by
        rw [hF_succ j]; exact (xtail j).2
      let y₀ : ⨁ i, F i :=
        DirectSum.of (fun k ↦ ↥(F k)) (0 : Fin (cs.length + 2)) ⟨z, hmem0⟩
      let ytail : ⨁ i, F i := ∑ j : Fin (cs.length + 1),
        DirectSum.of (fun k ↦ ↥(F k)) j.succ ⟨(xtail j : E), hmem_succ j⟩
      have heq : DirectSum.coeAddMonoidHom F y₀ = DirectSum.coeAddMonoidHom F ytail := by
        simp [y₀, ytail, map_sum, DirectSum.coeAddMonoidHom_of, hxtail_sum]
      have h0 := congrArg (fun d : ⨁ i, F i ↦ (d 0 : E)) (hF_int.injective heq)
      let eval0 : (⨁ k, F k) →+ E := AddMonoidHom.mk' (fun d ↦ (d 0 : E)) fun _ _ ↦ rfl
      have hy_tail0 : (ytail 0 : E) = 0 := by
        change eval0 ytail = 0; dsimp [ytail]; rw [map_sum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        change (DirectSum.of (fun k ↦ ↥(F k)) j.succ ⟨(xtail j : E), hmem_succ j⟩ 0 : E) = 0
        rw [DirectSum.of_eq_of_ne j.succ 0 _ (Fin.succ_ne_zero j).symm]; rfl
      simpa [y₀, hy_tail0] using h0
    · obtain ⟨y, hy⟩ := hF_int.surjective e
      have hsum : (y 0 : E) + ∑ j : Fin (cs.length + 1), (y j.succ : E) = e := by
        rw [← Fin.sum_univ_succ (fun i : Fin (cs.length + 2) ↦ (y i : E))]
        exact (coeAddMonoidHom_fin_eq_sum F y).symm.trans hy
      have hy_succ (j : Fin (cs.length + 1)) : (y j.succ : E) ∈ Ftail j := by
        rw [← hF_succ j]; exact (y j.succ).2
      let xtail : ⨁ j, Ftail j := DirectSum.mk (fun j ↦ ↥(Ftail j)) Finset.univ fun j ↦
        ⟨(y j.1.succ : E), hy_succ j.1⟩
      have hxtail : DirectSum.coeAddMonoidHom Ftail xtail ∈ directSumTail cs G :=
        hrange_tail ▸ ⟨xtail, rfl⟩
      have hxtail_val : DirectSum.coeAddMonoidHom Ftail xtail =
          ∑ j : Fin (cs.length + 1), (y j.succ : E) := by
        rw [coeAddMonoidHom_fin_eq_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [xtail]; rw [DirectSum.mk_apply_of_mem (Finset.mem_univ j)]
      rw [← hsum, ← hxtail_val]
      exact AddSubgroup.add_mem_sup (hF0 ▸ (y 0).2) hxtail
  let T := directSumTail cs G
  let Ssub : Fin (cs.length + 1) → AddSubgroup T := Fin.snoc (α := fun _ ↦ AddSubgroup T)
    (fun i : Fin cs.length ↦ (AddSubgroup.zmultiples cs[i]).comap T.subtype) (G.comap T.subtype)
  have hSsub_eq : ∀ j, Ssub j = (Ftail j).comap T.subtype := fun j ↦
    Fin.lastCases (by simp [Ssub, Ftail]) (fun i ↦ by simp [Ssub, Ftail]) j
  rw [isInternalListTail_def]
  refine ⟨hcompl, ⟨?_, ?_, ?_⟩⟩
  · refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, fun t ↦ ?_⟩
    · have hsum0 : ∑ j, (x j : T).1 = 0 := by
        have h1 := congrArg T.subtype ((coeAddMonoidHom_fin_eq_sum Ssub x).symm.trans hx)
        rwa [map_sum, map_zero] at h1
      have hmemF (j : Fin (cs.length + 1)) : (x j : T).1 ∈ F j.succ := by
        rw [hF_succ j]
        have hxj := (x j).2
        change (x j : T) ∈ Ssub j at hxj
        rwa [hSsub_eq j] at hxj
      let y : ⨁ i, F i := ∑ j : Fin (cs.length + 1),
        DirectSum.of (fun k ↦ ↥(F k)) j.succ ⟨(x j : T).1, hmemF j⟩
      have hy0 : DirectSum.coeAddMonoidHom F y = 0 := by
        change DirectSum.coeAddMonoidHom F
          (∑ j : Fin (cs.length + 1), DirectSum.of (fun k ↦ ↥(F k)) j.succ ⟨(x j : T).1, hmemF j⟩)
          = 0
        rw [map_sum]; simp only [DirectSum.coeAddMonoidHom_of]; exact hsum0
      have hye : y = 0 := hF_int.injective hy0
      apply DirectSum.ext; intro j
      have hyj : (y j.succ : E) = 0 :=
        congrArg Subtype.val (congrArg (fun d : ⨁ i, F i ↦ d j.succ) hye)
      let evalj : (⨁ i, F i) →+ E := AddMonoidHom.mk' (fun d ↦ (d j.succ : E)) fun _ _ ↦ rfl
      have hj_val : (y j.succ : E) = (x j : T).1 := by
        change evalj y = (x j : T).1; dsimp [y]; rw [map_sum, Finset.sum_eq_single j]
        · change ((DirectSum.of (fun k ↦ ↥(F k)) j.succ ⟨(x j : T).1, hmemF j⟩ j.succ :
            F j.succ) : E) = _
          rw [DirectSum.of_eq_same]; rfl
        · intro k _ hkj
          have hne : j.succ ≠ k.succ := fun h ↦ hkj (Fin.succ_injective _ h).symm
          change (DirectSum.of (fun m ↦ ↥(F m)) k.succ ⟨(x k : T).1, hmemF k⟩ j.succ : E) = 0
          rw [DirectSum.of_eq_of_ne k.succ j.succ _ hne]; rfl
        · intro hk; exact (hk (Finset.mem_univ j)).elim
      exact Subtype.ext (Subtype.ext (hj_val.symm.trans hyj))
    · have hxtail_mem : (t : E) ∈ (DirectSum.coeAddMonoidHom Ftail).range := by
        rw [hrange_tail]; exact t.2
      obtain ⟨xtail, hxtail⟩ := hxtail_mem
      have hFtail_le : ∀ j, Ftail j ≤ T := fun j ↦ by
        dsimp [T]; rw [htail_eq]; exact le_iSup Ftail j
      have hmemS (j : Fin (cs.length + 1)) :
          (⟨(xtail j : E), hFtail_le j (xtail j).2⟩ : T) ∈ Ssub j := by
        rw [hSsub_eq j]; exact (xtail j).2
      let x : ⨁ j, Ssub j := DirectSum.mk (fun j ↦ ↥(Ssub j)) Finset.univ fun j ↦
        ⟨⟨(xtail j.1 : E), hFtail_le j.1 (xtail j.1).2⟩, hmemS j.1⟩
      have hxj_val (j : Fin (cs.length + 1)) : (x j : T).1 = (xtail j : E) := by
        dsimp [x]; rw [DirectSum.mk_apply_of_mem (Finset.mem_univ j)]
      refine ⟨x, Subtype.ext ?_⟩
      change T.subtype (DirectSum.coeAddMonoidHom Ssub x) = t.1
      rw [coeAddMonoidHom_fin_eq_sum, map_sum]
      calc ∑ j, (x j : T).1 = ∑ j, (xtail j : E) :=
            Finset.sum_congr rfl fun j _ ↦ hxj_val j
        _ = DirectSum.coeAddMonoidHom Ftail xtail := (coeAddMonoidHom_fin_eq_sum Ftail xtail).symm
        _ = t.1 := hxtail
  · intro d hd; rw [htail_eq]; rcases List.mem_iff_getElem.mp hd with ⟨i, hi, rfl⟩
    let idx : Fin cs.length := ⟨i, hi⟩
    have hmem : cs[i] ∈ Ftail idx.castSucc := by
      dsimp only [Ftail]; rw [Fin.snoc_castSucc]; exact AddSubgroup.mem_zmultiples _
    exact le_iSup Ftail idx.castSucc hmem
  · rw [htail_eq]; have hle := le_iSup Ftail (Fin.last cs.length)
    dsimp [Ftail] at hle; rwa [Fin.snoc_last] at hle

/-- Transports `IsInternalListTail cs G K` along an additive equivalence `φ : K ≃+ H'`. -/
theorem IsInternalListTail.map_equiv {E E' : Type*} [AddCommGroup E] [AddCommGroup E']
    {cs : List E} {G K : AddSubgroup E} (h : IsInternalListTail cs G K)
    {H' : AddSubgroup E'} (φ : K ≃+ H') {cs' : List E'} (hcs' : cs'.length = cs.length)
    (hmap : ∀ (i : ℕ) (hi : i < cs.length),
      cs'[i]'(hcs' ▸ hi) = (φ ⟨cs[i], by
        rw [isInternalListTail_def] at h
        exact h.2.1 cs[i] (List.getElem_mem hi)⟩ : E')) :
    IsInternalListTail cs' ((G.comap K.subtype).map (H'.subtype.comp φ.toAddMonoidHom)) H' := by
  rw [isInternalListTail_def] at h
  let S₁ := Fin.snoc (α := fun _ ↦ AddSubgroup K)
    (fun i : Fin cs.length ↦ (AddSubgroup.zmultiples cs[i]).comap K.subtype)
    (G.comap K.subtype)
  let G' := (G.comap K.subtype).map (H'.subtype.comp φ.toAddMonoidHom)
  let S₂ := Fin.snoc (α := fun _ ↦ AddSubgroup H')
    (fun i : Fin cs'.length ↦ (AddSubgroup.zmultiples cs'[i]).comap H'.subtype)
    (G'.comap H'.subtype)
  have hlen : cs.length + 1 = cs'.length + 1 := congrArg (· + 1) hcs'.symm
  have hS_map : ∀ j : Fin (cs.length + 1),
      (S₁ j).map φ.toAddMonoidHom = S₂ (Fin.cast hlen j) := by
    intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · ext y
      simp only [S₁, S₂, Fin.cast_last, Fin.snoc_last, AddSubgroup.mem_map, AddSubgroup.mem_comap,
        G', AddSubgroup.subtype_apply]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, hxy ▸ rfl⟩,
        fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, Subtype.ext hxy⟩⟩
    · ext y
      simp only [S₁, S₂, Fin.cast_castSucc, Fin.snoc_castSucc, AddSubgroup.mem_map,
        AddSubgroup.mem_comap, AddSubgroup.mem_zmultiples_iff, AddSubgroup.subtype_apply]
      constructor
      · rintro ⟨x, ⟨z, hz⟩, rfl⟩
        refine ⟨z, ?_⟩
        have hci := hmap i.1 i.2
        change z • cs'[i.1] = (φ x : E')
        rw [hci]
        have hzK : z • (⟨cs[i.1], h.2.1 cs[i.1] (List.getElem_mem i.2)⟩ : K) = x :=
          Subtype.ext hz
        simp [← hzK]
      · rintro ⟨z, hz⟩
        refine ⟨z • ⟨cs[i.1], h.2.1 cs[i.1] (List.getElem_mem i.2)⟩, ⟨z, rfl⟩, Subtype.ext ?_⟩
        have hci' : cs'[Fin.cast hcs'.symm i] =
            (φ ⟨cs[i.1], h.2.1 cs[i.1] (List.getElem_mem i.2)⟩ : E') :=
          hmap i.1 i.2
        have h1 := congrArg Subtype.val
          (map_zsmul φ.toAddMonoidHom z ⟨cs[i.1], h.2.1 cs[i.1] (List.getElem_mem i.2)⟩)
        rw [← hz, hci']; exact h1
  rw [isInternalListTail_def]
  refine ⟨isInternal_fin_map_equiv hlen φ hS_map h.1, ?_, ?_⟩
  · intro c' hc'
    rcases List.mem_iff_getElem.mp hc' with ⟨i, hi, rfl⟩
    rw [hmap i (hcs' ▸ hi)]
    exact (φ _).2
  · rintro _ ⟨x, hx, rfl⟩
    exact (φ x).2

/-! ### Computable head/tail peeling subgroup indices -/

private def evalLinCombPrefix (e : ℕ) (zs : List ℤ) (cs : List ℕ) : ℕ → Part ℕ
  | 0 => Part.some (groupZeroCode e)
  | k + 1 =>
    (evalLinCombPrefix e zs cs k).bind fun acc ↦
      match zs[k]?.bind (fun z ↦ cs[k]?.map fun c ↦ (z, c)) with
      | none => Part.some acc
      | some (z, c) =>
        (evalGroupZSMul e z c).bind fun term ↦ evalGroupAdd e acc term

private def linCombOptPair (q : (ℕ × List ℤ × List ℕ) × (ℕ × ℕ)) : Option (ℤ × ℕ) :=
  q.1.2.1[q.2.1]?.bind fun z ↦ q.1.2.2[q.2.1]?.map fun c ↦ (z, c)

private theorem computable_linCombOptPair : Computable linCombOptPair := by
  let Q := (ℕ × List ℤ × List ℕ) × (ℕ × ℕ)
  have hzs : Computable (fun q : Q ↦ q.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hcs : Computable (fun q : Q ↦ q.1.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have hk : Computable (fun q : Q ↦ q.2.1) := Computable.fst.comp Computable.snd
  have hzOpt : Computable (fun q : Q ↦ q.1.2.1[q.2.1]?) := Computable.list_getElem?.comp hzs hk
  have hcOpt : Computable (fun r : Q × ℤ ↦ r.1.1.2.2[r.1.2.1]?) :=
    Computable.list_getElem?.comp (hcs.comp Computable.fst) (hk.comp Computable.fst)
  have hpair : Computable₂ (fun (r : Q × ℤ) (c : ℕ) ↦ (r.2, c)) :=
    (Computable.snd.comp Computable.fst).pair Computable.snd |>.to₂
  exact Computable.option_bind hzOpt (Computable.option_map hcOpt hpair).to₂

private def linCombOptStep (e acc : ℕ) (zc : ℤ × ℕ) : Part ℕ :=
  (evalGroupZSMul e zc.1 zc.2).bind fun term ↦ evalGroupAdd e acc term

private theorem partrec_linCombOptStep :
    Partrec (fun r : (ℕ × ℕ) × (ℤ × ℕ) ↦ linCombOptStep r.1.1 r.1.2 r.2) := by
  have hz : Partrec (fun r : (ℕ × ℕ) × (ℤ × ℕ) ↦ evalGroupZSMul r.1.1 r.2.1 r.2.2) :=
    partrec_evalGroupZSMul.comp
      ((Computable.fst.comp Computable.fst).pair
        ((Computable.fst.comp Computable.snd).pair (Computable.snd.comp Computable.snd)))
  have hadd : Partrec₂ (fun (r : (ℕ × ℕ) × (ℤ × ℕ)) (term : ℕ) ↦
      evalGroupAdd r.1.1 r.1.2 term) :=
    (partrec_evalGroupAdd.comp
      ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
        ((Computable.snd.comp (Computable.fst.comp Computable.fst)).pair
          Computable.snd))).to₂
  exact hz.bind hadd

private def linCombStep (q : (ℕ × List ℤ × List ℕ) × (ℕ × ℕ)) : Part ℕ :=
  Option.casesOn (linCombOptPair q) (Part.some q.2.2) fun zc ↦
    linCombOptStep q.1.1 q.2.2 zc

private theorem partrec_linCombStep : Partrec linCombStep := by
  let Q := (ℕ × List ℤ × List ℕ) × (ℕ × ℕ)
  have h1 : Computable (fun p : Q × (ℤ × ℕ) ↦ p.1.1.1) :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have h2 : Computable (fun p : Q × (ℤ × ℕ) ↦ p.1.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have hsome : Partrec₂ (fun (q : Q) (zc : ℤ × ℕ) ↦ linCombOptStep q.1.1 q.2.2 zc) :=
    (partrec_linCombOptStep.comp ((h1.pair h2).pair Computable.snd)).to₂
  exact Partrec.optionCasesOn_right computable_linCombOptPair
    (Computable.snd.comp Computable.snd) hsome

private theorem partrec_evalLinCombPrefix :
    Partrec (fun p : ℕ × List ℤ × List ℕ ↦ evalLinCombPrefix p.1 p.2.1 p.2.2 p.2.2.length) := by
  let P := ℕ × List ℤ × List ℕ
  have hbase : Computable (fun p : P ↦ groupZeroCode p.1) :=
    primrec_groupZeroCode.to_comp.comp Computable.fst
  have hrec := Partrec.nat_rec (Computable.list_length.comp (Computable.snd.comp Computable.snd))
    (Computable.partrec hbase) partrec_linCombStep.to₂
  refine hrec.of_eq fun ⟨e, zs, cs⟩ ↦ ?_
  suffices ∀ k : ℕ, Nat.rec (Part.some (groupZeroCode e))
      (fun y IH ↦ IH.bind fun i ↦ linCombStep ((e, zs, cs), (y, i))) k =
      evalLinCombPrefix e zs cs k from this cs.length
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only; rw [ih]; congr 1; funext acc
    dsimp only [linCombStep, linCombOptPair, linCombOptStep]
    cases zs[k]?.bind (fun z ↦ cs[k]?.map fun c ↦ (z, c)) <;> rfl

private theorem list_sum_ofFn {M : Type*} [AddCommMonoid M] :
    ∀ {n : ℕ} (f : Fin n → M), (List.ofFn f).sum = ∑ i : Fin n, f i
  | 0, f => by simp
  | n + 1, f => by
    rw [List.ofFn_succ, List.sum_cons, list_sum_ofFn (fun i : Fin n ↦ f i.succ),
      Fin.sum_univ_succ]

private theorem evalLinCombPrefix_val {e : ℕ} (he : IsCompAbelianGroupIndex e)
    (zs : List ℤ) (cs : List (CompGroup he)) {k : ℕ} (hk : k ≤ cs.length)
    (hz : k ≤ zs.length) :
    evalLinCombPrefix e zs (cs.map CompGroup.val) k =
      Part.some ((List.ofFn fun i : Fin k ↦
        zs[i.1]'(Nat.lt_of_lt_of_le i.2 hz) • cs[i.1]'(Nat.lt_of_lt_of_le i.2 hk)).sum).val := by
  induction k with
  | zero => simp [evalLinCombPrefix]
  | succ k ih =>
    have hk' : k ≤ cs.length := Nat.le_of_succ_le hk
    have hz' : k ≤ zs.length := Nat.le_of_succ_le hz
    rw [evalLinCombPrefix, ih hk' hz', Part.bind_some]
    have hzk : zs[k]? = some zs[k] := List.getElem?_eq_getElem hz
    have hck : (cs.map CompGroup.val)[k]? = some cs[k].val := by
      rw [List.getElem?_map, List.getElem?_eq_getElem hk]; rfl
    rw [hzk, hck]
    simp only [Option.bind_some, Option.map_some, evalGroupZSMul_val, Part.bind_some,
      evalGroupAdd_val]
    congr 2
    rw [list_sum_ofFn, list_sum_ofFn, Fin.sum_univ_castSucc]
    rfl

private def peelZsOpt (len n : ℕ) : Option (List ℤ) :=
  (decode (α := List ℤ) n).bind fun zs ↦ if zs.length == len then some zs else none

private theorem computable₂_peelZsOpt : Computable₂ peelZsOpt := by
  have hlenEq : Primrec (fun p : (ℕ × ℕ) × List ℤ ↦ p.2.length == p.1.1) :=
    Primrec.beq.comp (Primrec.list_length.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)
  have hbranch : Primrec₂ (fun (p : ℕ × ℕ) (zs : List ℤ) ↦
      if zs.length == p.1 then some zs else none) :=
    ((Primrec.cond hlenEq (Primrec.option_some.comp Primrec.snd) (Primrec.const none)).of_eq
      (g := fun p : (ℕ × ℕ) × List ℤ ↦ if p.2.length == p.1.1 then some p.2 else none)
      fun p ↦ by cases p.2.length == p.1.1 <;> rfl).to₂
  exact (Primrec.option_bind (Primrec.decode.comp Primrec.snd) hbranch).to_comp

private def peelSubAndMem (egx : ℕ × ℕ × ℕ) (s : ℕ) : Part Bool :=
  (evalGroupSub egx.1 egx.2.2 s).bind fun diff ↦ evalCompSetBool egx.2.1 diff

private theorem partrec₂_peelSubAndMem : Partrec₂ peelSubAndMem := by
  let R := (ℕ × ℕ × ℕ) × ℕ
  have heg : Computable (fun r : R ↦ r.1) := Computable.fst
  have he : Computable (fun r : R ↦ r.1.1) := (Primrec.fst.comp Primrec.fst).to_comp
  have hgx : Computable (fun r : R ↦ r.1.2) := (Primrec.snd.comp Primrec.fst).to_comp
  have hg : Computable (fun r : R ↦ r.1.2.1) :=
    (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).to_comp
  have hx : Computable (fun r : R ↦ r.1.2.2) :=
    (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).to_comp
  have hsub : Partrec (fun r : R ↦ evalGroupSub r.1.1 r.1.2.2 r.2) :=
    partrec_evalGroupSub.comp (he.pair (hx.pair Computable.snd))
  have hg1 : Computable (fun p : R × ℕ ↦ p.1.1.2.1) := hg.comp Computable.fst
  have hmem : Partrec₂ (fun (p : R) (diff : ℕ) ↦ evalCompSetBool p.1.2.1 diff) :=
    (partrec₂_evalCompSetBool.comp hg1 Computable.snd).to₂
  exact (hsub.bind hmem).to₂

private def peelZsCheck (q : (ℕ × ℕ × List ℕ) × ℕ) (zs : List ℤ) : Part Bool :=
  (evalLinCombPrefix q.1.1 zs q.1.2.2 q.1.2.2.length).bind fun s ↦
    peelSubAndMem (q.1.1, q.1.2.1, q.2) s

private theorem partrec₂_peelZsCheck : Partrec₂ peelZsCheck := by
  let P := ((ℕ × ℕ × List ℕ) × ℕ) × List ℤ
  have he : Computable (fun p : P ↦ p.1.1.1) :=
    (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).to_comp
  have hg : Computable (fun p : P ↦ p.1.1.2.1) :=
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).to_comp
  have hcs : Computable (fun p : P ↦ p.1.1.2.2) :=
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).to_comp
  have hx : Computable (fun p : P ↦ p.1.2) := (Primrec.snd.comp Primrec.fst).to_comp
  have hcomb : Partrec (fun p : P ↦
      evalLinCombPrefix p.1.1.1 p.2 p.1.1.2.2 p.1.1.2.2.length) :=
    (partrec_evalLinCombPrefix.comp (he.pair (Computable.snd.pair hcs))).of_eq
      (g := fun p : P ↦ evalLinCombPrefix p.1.1.1 p.2 p.1.1.2.2 p.1.1.2.2.length)
      fun _ ↦ rfl
  have heg : Computable (fun p : P ↦ (p.1.1.1, p.1.1.2.1, p.1.2)) :=
    (he.pair (hg.pair hx)).of_eq (g := fun p : P ↦ (p.1.1.1, p.1.1.2.1, p.1.2)) fun _ ↦ rfl
  have hsm : Partrec₂ (fun (p : P) (s : ℕ) ↦
      peelSubAndMem (p.1.1.1, p.1.1.2.1, p.1.2) s) :=
    (Partrec₂.comp partrec₂_peelSubAndMem (heg.comp Computable.fst) Computable.snd).to₂.of_eq
      (g := fun r : P × ℕ ↦ peelSubAndMem (r.1.1.1.1, r.1.1.1.2.1, r.1.1.2) r.2)
      fun _ ↦ rfl
  exact (hcomb.bind hsm).to₂.of_eq (g := fun p : P ↦ peelZsCheck p.1 p.2) fun _ ↦ rfl

private def peelZsTest (q : (ℕ × ℕ × List ℕ) × ℕ) (n : ℕ) : Part Bool :=
  match decode (α := List ℤ) n with
  | none => Part.some false
  | some zs =>
    if zs.length == q.1.2.2.length then peelZsCheck q zs
    else Part.some false

private theorem partrec₂_peelZsTest : Partrec₂ peelZsTest := by
  have hcs : Computable (fun r : ((ℕ × ℕ × List ℕ) × ℕ) × ℕ ↦ r.1.1.2.2) :=
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).to_comp
  have hopt : Computable (fun r : ((ℕ × ℕ × List ℕ) × ℕ) × ℕ ↦
      peelZsOpt r.1.1.2.2.length r.2) :=
    Computable₂.comp computable₂_peelZsOpt (Computable.list_length.comp hcs) Computable.snd
  have hchk : Partrec₂ (fun (r : ((ℕ × ℕ × List ℕ) × ℕ) × ℕ) (zs : List ℤ) ↦
      peelZsCheck r.1 zs) :=
    (Partrec₂.comp partrec₂_peelZsCheck (Primrec.fst.comp Primrec.fst).to_comp
      Computable.snd).to₂
  refine (Partrec.optionCasesOn_right hopt (Computable.const false) hchk).to₂.of_eq fun ⟨q, n⟩ ↦ ?_
  dsimp only [peelZsTest, peelZsOpt, peelZsCheck]
  cases decode (α := List ℤ) n with
  | none => rfl
  | some zs => by_cases hlen : zs.length = q.1.2.2.length <;> simp [hlen]

private def peelFirstZSMul (e g : ℕ) (cs : List ℕ) (x : ℕ) : Part ℕ :=
  (Nat.rfind (peelZsTest ((e, g, cs), x))).bind fun n ↦
    ((decode (α := List ℤ) n : Part (List ℤ))).bind fun zs ↦
      evalGroupZSMul e (zs.headD 0) (cs.headD 0)

private theorem partrec₂_peelFirstZSMul :
    Partrec₂ (fun (p : ℕ × ℕ × List ℕ) (x : ℕ) ↦ peelFirstZSMul p.1 p.2.1 p.2.2 x) := by
  let Q := (ℕ × ℕ × List ℕ) × ℕ
  let R := (Q × ℕ) × List ℤ
  have hr : Partrec (fun q : Q ↦ Nat.rfind (peelZsTest q)) :=
    Partrec.rfind partrec₂_peelZsTest
  have hdec : Partrec₂ (fun (_ : Q) (n : ℕ) ↦ (decode (α := List ℤ) n : Part (List ℤ))) :=
    (Computable.ofOption (Primrec.decode.comp Primrec.snd).to_comp).to₂
  have he : Computable (fun r : R ↦ r.1.1.1.1) :=
    (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).to_comp
  have hcs : Computable (fun r : R ↦ r.1.1.1.2.2) :=
    (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).to_comp
  have hheadZ : Computable (fun r : R ↦ r.2.headD 0) :=
    (Computable.option_getD (Primrec.list_head?.to_comp.comp Computable.snd)
      (Computable.const (0 : ℤ))).of_eq (g := fun r : R ↦ r.2.headD 0)
      fun r ↦ by simp [List.headD_eq_head?_getD]
  have hheadC : Computable (fun r : R ↦ r.1.1.1.2.2.headD 0) :=
    (Computable.option_getD (Primrec.list_head?.to_comp.comp hcs)
      (Computable.const 0)).of_eq (g := fun r : R ↦ r.1.1.1.2.2.headD 0)
      fun r ↦ by simp [List.headD_eq_head?_getD]
  have hzsmul : Partrec (fun r : R ↦
      evalGroupZSMul r.1.1.1.1 (r.2.headD 0) (r.1.1.1.2.2.headD 0)) :=
    (partrec_evalGroupZSMul.comp (he.pair (hheadZ.pair hheadC))).of_eq
      (g := fun r : R ↦ evalGroupZSMul r.1.1.1.1 (r.2.headD 0) (r.1.1.1.2.2.headD 0))
      fun _ ↦ rfl
  exact (hr.bind (hdec.bind hzsmul.to₂).to₂).to₂

private def peelHeadFun (p : ℕ × ℕ × List ℕ) (x : ℕ) : Part ℕ :=
  (evalCompSetBool (groupDomIdx p.1) x).bind fun b ↦
    if b then (peelFirstZSMul p.1 p.2.1 p.2.2 x).map fun u ↦ if u == x then 1 else 0
    else Part.some 0

private def peelTailFun (p : ℕ × ℕ × List ℕ) (x : ℕ) : Part ℕ :=
  (evalCompSetBool (groupDomIdx p.1) x).bind fun b ↦
    if b then
      (peelFirstZSMul p.1 p.2.1 p.2.2 x).map fun u ↦ if u == groupZeroCode p.1 then 1 else 0
    else Part.some 0

private theorem partrec₂_peelBranch {tgt : (ℕ × ℕ × List ℕ) × ℕ → ℕ}
    (htgt : Computable tgt) :
    Partrec₂ (fun (p : ℕ × ℕ × List ℕ) (x : ℕ) ↦
      (evalCompSetBool (groupDomIdx p.1) x).bind fun b ↦
        if b then (peelFirstZSMul p.1 p.2.1 p.2.2 x).map fun u ↦
          if u == tgt (p, x) then 1 else 0
        else Part.some 0) := by
  let Q := (ℕ × ℕ × List ℕ) × ℕ
  let R := Q × Bool
  let S := R × ℕ
  have he : Computable (fun q : Q ↦ q.1.1) := (Primrec.fst.comp Primrec.fst).to_comp
  have hb : Partrec (fun q : Q ↦ evalCompSetBool (groupDomIdx q.1.1) q.2) :=
    (partrec₂_evalCompSetBool.comp (primrec_groupDomIdx.to_comp.comp he)
      Computable.snd).of_eq (g := fun q : Q ↦ evalCompSetBool (groupDomIdx q.1.1) q.2)
      fun _ ↦ rfl
  have hp : Computable (fun r : R ↦ r.1.1) := (Primrec.fst.comp Primrec.fst).to_comp
  have hx : Computable (fun r : R ↦ r.1.2) := (Primrec.snd.comp Primrec.fst).to_comp
  have hpeel : Partrec (fun r : R ↦ peelFirstZSMul r.1.1.1 r.1.1.2.1 r.1.1.2.2 r.1.2) :=
    (partrec₂_peelFirstZSMul.comp hp hx).of_eq
      (g := fun r : R ↦ peelFirstZSMul r.1.1.1 r.1.1.2.1 r.1.1.2.2 r.1.2) fun _ ↦ rfl
  have htgt' : Computable (fun s : S ↦ tgt s.1.1) :=
    htgt.comp (Primrec.fst.comp Primrec.fst).to_comp
  have hbeq : Computable (fun s : S ↦ s.2 == tgt s.1.1) :=
    Computable₂.comp Primrec.beq.to_comp Computable.snd htgt'
  have hmap : Computable₂ (fun (r : R) (u : ℕ) ↦ if u == tgt r.1 then 1 else 0) :=
    (Computable.cond (f := fun _ : S ↦ 1) (g := fun _ : S ↦ 0) hbeq
      (Computable.const 1) (Computable.const 0)).of_eq
      (g := fun s : S ↦ if s.2 == tgt s.1.1 then 1 else 0)
      (fun s ↦ by cases s.2 == tgt s.1.1 <;> rfl) |>.to₂
  have htrue : Partrec (fun r : R ↦
      (peelFirstZSMul r.1.1.1 r.1.1.2.1 r.1.1.2.2 r.1.2).map fun u ↦
        if u == tgt r.1 then 1 else 0) :=
    hpeel.map hmap
  exact (hb.bind (partrec_cond Computable.snd htrue
    (Computable.partrec (Computable.const 0))).to₂).to₂.of_eq
    (g := fun q : Q ↦ (evalCompSetBool (groupDomIdx q.1.1) q.2).bind fun b ↦
      if b then (peelFirstZSMul q.1.1 q.1.2.1 q.1.2.2 q.2).map fun u ↦
        if u == tgt q then 1 else 0
      else Part.some 0) fun _ ↦ rfl

private theorem partrec₂_peelHeadFun : Partrec₂ peelHeadFun :=
  partrec₂_peelBranch Computable.snd

private theorem partrec₂_peelTailFun : Partrec₂ peelTailFun := by
  have htgt : Computable (fun q : (ℕ × ℕ × List ℕ) × ℕ ↦ groupZeroCode q.1.1) :=
    primrec_groupZeroCode.to_comp.comp (Primrec.fst.comp Primrec.fst).to_comp
  exact (partrec₂_peelBranch htgt).of_eq (g := Function.uncurry peelTailFun)
    fun ⟨_, _⟩ ↦ rfl

private theorem peelHeadSubgroupIndexSpec :
    ∃ idx : ℕ × ℕ × List ℕ → ℕ, Computable idx ∧
      ∀ a x, evalCode (idx a) x = peelHeadFun a x :=
  exists_computable_index_of_partrec₂ partrec₂_peelHeadFun

private theorem peelTailSubgroupIndexSpec :
    ∃ idx : ℕ × ℕ × List ℕ → ℕ, Computable idx ∧
      ∀ a x, evalCode (idx a) x = peelTailFun a x :=
  exists_computable_index_of_partrec₂ partrec₂_peelTailFun

/-- Computes the subgroup index of `⟨c⟩` inside `CompGroup he` when `cs = c :: cs'` and
`E = ⟨c⟩ ⊕ (⨁ cs' ⊕ G)`. -/
noncomputable def peelHeadSubgroupIndex (e g : ℕ) (cs : List ℕ) : ℕ :=
  peelHeadSubgroupIndexSpec.choose (e, g, cs)

/-- Computes the subgroup index of `directSumTail cs' G` inside `CompGroup he` when
`cs = c :: cs'` and `E = ⟨c⟩ ⊕ (⨁ cs' ⊕ G)`. -/
noncomputable def peelTailSubgroupIndex (e g : ℕ) (cs : List ℕ) : ℕ :=
  peelTailSubgroupIndexSpec.choose (e, g, cs)

/-- `peelHeadSubgroupIndex` is computable in `(e, g, cs)`. -/
theorem computable_peelHeadSubgroupIndex :
    Computable (fun p : ℕ × ℕ × List ℕ ↦ peelHeadSubgroupIndex p.1 p.2.1 p.2.2) :=
  peelHeadSubgroupIndexSpec.choose_spec.1

/-- `peelTailSubgroupIndex` is computable in `(e, g, cs)`. -/
theorem computable_peelTailSubgroupIndex :
    Computable (fun p : ℕ × ℕ × List ℕ ↦ peelTailSubgroupIndex p.1 p.2.1 p.2.2) :=
  peelTailSubgroupIndexSpec.choose_spec.1

private theorem evalCode_peelHeadSubgroupIndex_raw (e g : ℕ) (cs : List ℕ) (x : ℕ) :
    evalCode (peelHeadSubgroupIndex e g cs) x = peelHeadFun (e, g, cs) x :=
  peelHeadSubgroupIndexSpec.choose_spec.2 (e, g, cs) x

private theorem evalCode_peelTailSubgroupIndex_raw (e g : ℕ) (cs : List ℕ) (x : ℕ) :
    evalCode (peelTailSubgroupIndex e g cs) x = peelTailFun (e, g, cs) x :=
  peelTailSubgroupIndexSpec.choose_spec.2 (e, g, cs) x

attribute [local irreducible] evalLinCombPrefix linCombOptPair peelSubAndMem peelZsCheck
  peelZsTest peelFirstZSMul peelHeadFun peelTailFun peelHeadSubgroupIndex peelTailSubgroupIndex

private theorem peelFirstZSMul_spec {e g : ℕ} (he : IsCompAbelianGroupIndex e)
    (hg : IsCompSubgroupIndex he g) {c : CompGroup he} {cs' : List (CompGroup he)}
    (hInt : IsInternalListTail (c :: cs') (compSubgroup he hg) ⊤) (x : CompGroup he) :
    ∃ z₀ : ℤ, peelFirstZSMul e g ((c :: cs').map CompGroup.val) x.val = Part.some (z₀ • c).val ∧
      x - z₀ • c ∈ directSumTail cs' (compSubgroup he hg) := by
  let cs := c :: cs'
  let G := compSubgroup he hg
  have hsplit := hInt.cons_split
  have hmem_top : x ∈ AddSubgroup.zmultiples c ⊔ directSumTail cs' G := by
    rw [hsplit.1.codisjoint.eq_top]; trivial
  rcases AddSubgroup.mem_sup.mp hmem_top with ⟨u, hu, y, hy, huy⟩
  rcases AddSubgroup.mem_zmultiples_iff.mp hu with ⟨w₀, rfl⟩
  let Ftail := Fin.snoc (α := fun _ ↦ AddSubgroup (CompGroup he))
    (fun i : Fin cs'.length ↦ AddSubgroup.zmultiples cs'[i]) G
  have hy_mem : y ∈ ⨆ j : Fin (cs'.length + 1), Ftail j := by
    rwa [← directSumTail_eq_iSup_snoc]
  have hle : ∀ j, Ftail j ≤ (DirectSum.coeAddMonoidHom Ftail).range :=
    fun j z hz ↦ ⟨DirectSum.of (fun k ↦ ↥(Ftail k)) j ⟨z, hz⟩, by simp⟩
  rcases iSup_le hle hy_mem with ⟨yt, hyt⟩
  have hyt_sum : ∑ j : Fin (cs'.length + 1), (yt j : CompGroup he) = y :=
    (coeAddMonoidHom_fin_eq_sum _ yt).symm.trans hyt
  rw [Fin.sum_univ_castSucc] at hyt_sum
  have hws : ∀ i : Fin cs'.length, ∃ z : ℤ, z • cs'[i] = (yt i.castSucc : CompGroup he) :=
    fun i ↦ AddSubgroup.mem_zmultiples_iff.mp
      (by simpa only [Ftail, Fin.snoc_castSucc] using (yt i.castSucc).2)
  let zs_wit : List ℤ := w₀ :: List.ofFn fun i : Fin cs'.length ↦ (hws i).choose
  have hzs_len : zs_wit.length = cs.length := by simp [zs_wit, cs]
  have hsum_eq : (List.ofFn fun i : Fin cs.length ↦
      zs_wit[i.1]'(by rw [hzs_len]; exact i.2) • cs[i.1]).sum +
      (yt (Fin.last cs'.length) : CompGroup he) = x := by
    change (List.ofFn fun i : Fin (cs'.length + 1) ↦
        zs_wit[i.1]'(by rw [hzs_len]; exact i.2) • cs[i.1]).sum +
        (yt (Fin.last cs'.length) : CompGroup he) = x
    rw [list_sum_ofFn, Fin.sum_univ_succ]
    have hrest : ∑ i : Fin cs'.length,
        zs_wit[i.succ.1]'(by rw [hzs_len]; exact i.succ.2) • cs[i.succ.1] =
        ∑ i : Fin cs'.length, (yt i.castSucc : CompGroup he) :=
      Finset.sum_congr rfl fun i _ ↦ by
        dsimp [zs_wit, cs]; simp only [List.getElem_ofFn, Fin.eta]
        exact (hws i).choose_spec
    have hhead : zs_wit[0]'(by rw [hzs_len]; simp [cs]) • cs[0]'(by simp [cs]) = w₀ • c := rfl
    simp only [Fin.val_zero]
    rw [hhead, hrest, add_assoc, hyt_sum, huy]
  have hdiff_G : x - (List.ofFn fun i : Fin cs.length ↦
      zs_wit[i.1]'(by rw [hzs_len]; exact i.2) • cs[i.1]).sum ∈ G := by
    have heq : x - (List.ofFn fun i : Fin cs.length ↦
        zs_wit[i.1]'(by rw [hzs_len]; exact i.2) • cs[i.1]).sum =
        (yt (Fin.last cs'.length) : CompGroup he) := by rw [← hsum_eq]; abel
    rw [heq]; simpa only [Ftail, Fin.snoc_last] using (yt (Fin.last cs'.length)).2
  have htest_wit : true ∈ peelZsTest ((e, g, cs.map CompGroup.val), x.val) (encode zs_wit) := by
    rw [← Part.eq_some_iff, peelZsTest, encodek]; dsimp only
    have hlenb : (zs_wit.length == (cs.map CompGroup.val).length) = true := by simp [hzs_len]
    rw [hlenb, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, peelZsCheck]; dsimp only
    rw [List.length_map, evalLinCombPrefix_val he zs_wit cs le_rfl (by omega), Part.bind_some,
      peelSubAndMem]
    dsimp only; rw [evalGroupSub_val, Part.bind_some]
    obtain ⟨b, hb, hb_iff⟩ := hg.isCompSetIndex.evalCompSetBool_eq
    rw [hb, hb_iff.mpr ((mem_compSubgroup_iff _).mp hdiff_G)]
  have htest_dom : ∀ m : ℕ, (peelZsTest ((e, g, cs.map CompGroup.val), x.val) m).Dom := by
    intro m; rw [peelZsTest]
    cases decode (α := List ℤ) m with
    | none => simp
    | some zs =>
      dsimp only
      by_cases hlen : zs.length = (cs.map CompGroup.val).length
      · have hlenb : (zs.length == (cs.map CompGroup.val).length) = true := by simp [hlen]
        rw [hlenb, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, peelZsCheck]; dsimp only
        rw [List.length_map, evalLinCombPrefix_val he zs cs le_rfl (by simpa using hlen.symm.le),
          Part.bind_some, peelSubAndMem]
        dsimp only; rw [evalGroupSub_val, Part.bind_some]
        obtain ⟨b, hb, _⟩ := hg.isCompSetIndex.evalCompSetBool_eq
        rw [hb]; trivial
      · have hlenb : (zs.length == (cs.map CompGroup.val).length) = false :=
          Bool.eq_false_iff.mpr fun h ↦ hlen (beq_iff_eq.mp h)
        rw [hlenb, ite_eq_right_iff.mpr fun h ↦ absurd h Bool.false_ne_true]; trivial
  have hrfind_dom : (Nat.rfind (peelZsTest ((e, g, cs.map CompGroup.val), x.val))).Dom :=
    Nat.rfind_dom.mpr ⟨encode zs_wit, htest_wit, fun {_} _ ↦ htest_dom _⟩
  let n₀ := (Nat.rfind (peelZsTest ((e, g, cs.map CompGroup.val), x.val))).get hrfind_dom
  have hn₀_spec : true ∈ peelZsTest ((e, g, cs.map CompGroup.val), x.val) n₀ :=
    Nat.rfind_spec (Part.get_mem hrfind_dom)
  rw [peelZsTest] at hn₀_spec
  cases hdec : decode (α := List ℤ) n₀ with
  | none => rw [hdec] at hn₀_spec; simp at hn₀_spec
  | some zs₀ =>
    rw [hdec] at hn₀_spec; dsimp only at hn₀_spec
    by_cases hlen0 : zs₀.length = (cs.map CompGroup.val).length
    · have hlenb : (zs₀.length == (cs.map CompGroup.val).length) = true := by simp [hlen0]
      rw [hlenb, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, peelZsCheck] at hn₀_spec
      dsimp only at hn₀_spec
      rw [List.length_map, evalLinCombPrefix_val he zs₀ cs le_rfl (by simpa using hlen0.symm.le),
        Part.bind_some, peelSubAndMem] at hn₀_spec
      dsimp only at hn₀_spec; rw [evalGroupSub_val, Part.bind_some] at hn₀_spec
      obtain ⟨b, hb, hb_iff⟩ := hg.isCompSetIndex.evalCompSetBool_eq
      rw [hb, ← Part.eq_some_iff] at hn₀_spec
      have hdiff_mem : x - (List.ofFn fun i : Fin cs.length ↦
          zs₀[i.1]'(by simp only [List.length_map] at hlen0; omega) • cs[i.1]).sum ∈ G :=
        (mem_compSubgroup_iff _).mpr (hb_iff.mp (Part.some_injective hn₀_spec))
      have hzs₀_ne : 0 < zs₀.length := by simp [cs] at hlen0; omega
      let z₀ := zs₀.headD 0
      have hz₀_eq : z₀ = zs₀[0] := by
        cases zs₀ with
        | nil => simp at hzs₀_ne
        | cons _ _ => rfl
      have htail_mem : x - z₀ • c ∈ directSumTail cs' G := by
        have hsum_split : (List.ofFn fun i : Fin cs.length ↦
            zs₀[i.1]'(by simp only [List.length_map] at hlen0; omega) • cs[i.1]).sum =
            z₀ • c + (List.ofFn fun i : Fin cs'.length ↦
              zs₀[i.1 + 1]'(by
                simp only [List.length_map, cs, List.length_cons] at hlen0; omega) •
                cs'[i.1]).sum := by
          change (List.ofFn fun i : Fin (cs'.length + 1) ↦
              zs₀[i.1]'(by simp only [List.length_map, cs, List.length_cons] at hlen0; omega) •
                cs[i.1]).sum = _
          rw [list_sum_ofFn, Fin.sum_univ_succ, list_sum_ofFn]; simp [hz₀_eq, cs]
        have hsub_eq : x - z₀ • c =
            (List.ofFn fun i : Fin cs'.length ↦
              zs₀[i.1 + 1]'(by
                simp only [List.length_map, cs, List.length_cons] at hlen0; omega) •
                cs'[i.1]).sum +
              (x - (List.ofFn fun i : Fin cs.length ↦
                zs₀[i.1]'(by simp only [List.length_map] at hlen0; omega) • cs[i.1]).sum) := by
          rw [hsum_split]; abel
        rw [hsub_eq]
        refine (directSumTail cs' G).add_mem ?_ (hsplit.2.2.2 hdiff_mem)
        rw [list_sum_ofFn]
        exact AddSubgroup.sum_mem _ fun i _ ↦ (directSumTail cs' G).zsmul_mem
          (hsplit.2.2.1 cs'[i.1] (List.getElem_mem i.2)) _
      refine ⟨z₀, ?_, htail_mem⟩
      rw [peelFirstZSMul, Part.eq_some_iff.mpr (Part.get_mem hrfind_dom), Part.bind_some, hdec]
      simp only [Part.coe_some, Part.bind_some]
      change evalGroupZSMul e z₀ c.val = Part.some (z₀ • c).val
      exact evalGroupZSMul_val he z₀ c
    · have hlenb : (zs₀.length == (cs.map CompGroup.val).length) = false :=
        Bool.eq_false_iff.mpr fun h ↦ hlen0 (beq_iff_eq.mp h)
      rw [hlenb] at hn₀_spec; simp at hn₀_spec

private theorem isCompSubgroupIndex_of_char {e idx : ℕ} (he : IsCompAbelianGroupIndex e)
    (S : AddSubgroup (CompGroup he))
    (hdom : ∀ x : CompGroup he,
      (x ∈ S → evalCode idx x.val = Part.some 1) ∧
      (x ∉ S → evalCode idx x.val = Part.some 0))
    (hoff : ∀ x : ℕ, x ∉ compSet (groupDomIdx e) → evalCode idx x = Part.some 0) :
    IsCompSubgroupIndex he idx := by
  refine ⟨isCompSetIndex_iff.mpr fun x ↦ ?_, fun x hx ↦ ?_, ⟨S, fun x ↦ ?_⟩⟩
  · by_cases hxdom : x ∈ compSet (groupDomIdx e)
    · by_cases hxs : (⟨x, hxdom⟩ : CompGroup he) ∈ S
      · exact Or.inl ((hdom ⟨x, hxdom⟩).1 hxs)
      · exact Or.inr ((hdom ⟨x, hxdom⟩).2 hxs)
    · exact Or.inr (hoff x hxdom)
  · by_contra hxdom
    rw [mem_compSet_iff, hoff x hxdom] at hx
    exact absurd (Part.some_injective hx) (by decide)
  · rw [mem_compSet_iff]
    refine ⟨fun hxs ↦ (hdom x).1 hxs, fun hev ↦ ?_⟩
    by_contra hxs
    rw [(hdom x).2 hxs] at hev
    exact absurd (Part.some_injective hev) (by decide)

private theorem compSubgroup_eq_of_char {e idx : ℕ} (he : IsCompAbelianGroupIndex e)
    (S : AddSubgroup (CompGroup he)) (hidx : IsCompSubgroupIndex he idx)
    (hdom : ∀ x : CompGroup he,
      (x ∈ S → evalCode idx x.val = Part.some 1) ∧
      (x ∉ S → evalCode idx x.val = Part.some 0)) :
    compSubgroup he hidx = S := by
  ext x
  rw [mem_compSubgroup_iff, mem_compSet_iff]
  refine ⟨fun hev ↦ ?_, fun hxs ↦ (hdom x).1 hxs⟩
  by_contra hxs
  rw [(hdom x).2 hxs] at hev
  exact absurd (Part.some_injective hev) (by decide)

private theorem peelFun_dom_eval {e g : ℕ} (he : IsCompAbelianGroupIndex e)
    (hg : IsCompSubgroupIndex he g) {c : CompGroup he} {cs' : List (CompGroup he)}
    (hInt : IsInternalListTail (c :: cs') (compSubgroup he hg) ⊤) (x : CompGroup he)
    (p : ℕ → Bool) :
    ∃ z₀ : ℤ,
      ((evalCompSetBool (groupDomIdx e) x.val).bind fun b ↦
        if b then (peelFirstZSMul e g ((c :: cs').map CompGroup.val) x.val).map
          fun u ↦ if p u then 1 else 0
        else Part.some 0) =
      Part.some (if p (z₀ • c).val then 1 else 0) ∧
      x - z₀ • c ∈ directSumTail cs' (compSubgroup he hg) := by
  obtain ⟨b, hb, hb_iff⟩ := he.dom_isCompSetIndex.evalCompSetBool_eq (x := x.val)
  obtain ⟨z₀, hz₀, htail⟩ := peelFirstZSMul_spec he hg hInt x
  refine ⟨z₀, ?_, htail⟩
  rw [hb, Part.bind_some, hb_iff.mpr x.property, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    hz₀, Part.map_some]

private theorem peelFun_off_dom {e : ℕ} (he : IsCompAbelianGroupIndex e)
    {x : ℕ} (hdom : x ∉ compSet (groupDomIdx e)) (p : Part ℕ) :
    ((evalCompSetBool (groupDomIdx e) x).bind fun b ↦ if b then p else Part.some 0) =
      Part.some 0 := by
  obtain ⟨b, hb, hb_iff⟩ := he.dom_isCompSetIndex.evalCompSetBool_eq (x := x)
  have hbf : b = false := Bool.eq_false_iff.mpr fun h ↦ hdom (hb_iff.mp h)
  simp [hb, hbf]

private theorem peelHead_char {e g : ℕ} (he : IsCompAbelianGroupIndex e)
    (hg : IsCompSubgroupIndex he g) {c : CompGroup he} {cs' : List (CompGroup he)}
    (hInt : IsInternalListTail (c :: cs') (compSubgroup he hg) ⊤) (x : CompGroup he) :
    (x ∈ AddSubgroup.zmultiples c →
      evalCode (peelHeadSubgroupIndex e g ((c :: cs').map CompGroup.val)) x.val = Part.some 1) ∧
    (x ∉ AddSubgroup.zmultiples c →
      evalCode (peelHeadSubgroupIndex e g ((c :: cs').map CompGroup.val)) x.val = Part.some 0) := by
  rw [evalCode_peelHeadSubgroupIndex_raw, peelHeadFun]
  dsimp only
  obtain ⟨z₀, hev, htail⟩ := peelFun_dom_eval he hg hInt x (fun u ↦ u == x.val)
  have hx_iff : (z₀ • c).val = x.val ↔ x ∈ AddSubgroup.zmultiples c := by
    rw [← CompGroup.ext_iff]
    refine ⟨fun h ↦ h ▸ AddSubgroup.zsmul_mem_zmultiples c z₀, fun hx ↦ ?_⟩
    have h0 : x - z₀ • c = 0 := AddSubgroup.mem_bot.mp
      (hInt.cons_split.1.disjoint.le_bot ⟨(AddSubgroup.zmultiples c).sub_mem hx
        (AddSubgroup.zsmul_mem_zmultiples c z₀), htail⟩)
    exact (sub_eq_zero.mp h0).symm
  rw [hev]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · simp [hx_iff.mpr hx]
  · have hne : (z₀ • c).val ≠ x.val := fun h ↦ hx (hx_iff.mp h)
    simp [hne]

private theorem peelTail_char {e g : ℕ} (he : IsCompAbelianGroupIndex e)
    (hg : IsCompSubgroupIndex he g) {c : CompGroup he} {cs' : List (CompGroup he)}
    (hInt : IsInternalListTail (c :: cs') (compSubgroup he hg) ⊤) (x : CompGroup he) :
    (x ∈ directSumTail cs' (compSubgroup he hg) →
      evalCode (peelTailSubgroupIndex e g ((c :: cs').map CompGroup.val)) x.val = Part.some 1) ∧
    (x ∉ directSumTail cs' (compSubgroup he hg) →
      evalCode (peelTailSubgroupIndex e g ((c :: cs').map CompGroup.val)) x.val = Part.some 0) := by
  rw [evalCode_peelTailSubgroupIndex_raw, peelTailFun]
  dsimp only
  obtain ⟨z₀, hev, htail⟩ := peelFun_dom_eval he hg hInt x (fun u ↦ u == groupZeroCode e)
  have hx_iff : (z₀ • c).val = groupZeroCode e ↔
      x ∈ directSumTail cs' (compSubgroup he hg) := by
    rw [← CompGroup.zero_val he, ← CompGroup.ext_iff]
    refine ⟨fun h ↦ (by rw [h, sub_zero] : x = x - z₀ • c) ▸ htail, fun hx ↦ ?_⟩
    have hsub : x - (x - z₀ • c) ∈ directSumTail cs' (compSubgroup he hg) :=
      (directSumTail cs' (compSubgroup he hg)).sub_mem hx htail
    rw [sub_sub_cancel] at hsub
    exact AddSubgroup.mem_bot.mp
      (hInt.cons_split.1.disjoint.le_bot ⟨AddSubgroup.zsmul_mem_zmultiples c z₀, hsub⟩)
  rw [hev]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · simp [hx_iff.mpr hx]
  · have hne : (z₀ • c).val ≠ groupZeroCode e := fun h ↦ hx (hx_iff.mp h)
    simp [hne]

/-- `peelHeadSubgroupIndex` is a valid computable subgroup index whose subgroup is `⟨c⟩`. -/
theorem isCompSubgroupIndex_peelHead {e g : ℕ} (he : IsCompAbelianGroupIndex e)
    (hg : IsCompSubgroupIndex he g) {c : CompGroup he} {cs' : List (CompGroup he)}
    (hInt : IsInternalListTail (c :: cs') (compSubgroup he hg) ⊤) :
    IsCompSubgroupIndex he (peelHeadSubgroupIndex e g ((c :: cs').map CompGroup.val)) :=
  isCompSubgroupIndex_of_char he (AddSubgroup.zmultiples c)
    (peelHead_char he hg hInt) fun x hx ↦ by
      rw [evalCode_peelHeadSubgroupIndex_raw, peelHeadFun]
      dsimp only
      exact peelFun_off_dom he hx _

/-- The subgroup represented by `peelHeadSubgroupIndex` is `AddSubgroup.zmultiples c`. -/
@[simp]
theorem compSubgroup_peelHead {e g : ℕ} (he : IsCompAbelianGroupIndex e)
    (hg : IsCompSubgroupIndex he g) {c : CompGroup he} {cs' : List (CompGroup he)}
    (hInt : IsInternalListTail (c :: cs') (compSubgroup he hg) ⊤) :
    compSubgroup he (isCompSubgroupIndex_peelHead he hg hInt) = AddSubgroup.zmultiples c :=
  compSubgroup_eq_of_char he (AddSubgroup.zmultiples c)
    (isCompSubgroupIndex_peelHead he hg hInt) (peelHead_char he hg hInt)

/-- `peelTailSubgroupIndex` is a valid computable subgroup index whose subgroup is
`directSumTail cs' (compSubgroup he hg)`. -/
theorem isCompSubgroupIndex_peelTail {e g : ℕ} (he : IsCompAbelianGroupIndex e)
    (hg : IsCompSubgroupIndex he g) {c : CompGroup he} {cs' : List (CompGroup he)}
    (hInt : IsInternalListTail (c :: cs') (compSubgroup he hg) ⊤) :
    IsCompSubgroupIndex he (peelTailSubgroupIndex e g ((c :: cs').map CompGroup.val)) :=
  isCompSubgroupIndex_of_char he (directSumTail cs' (compSubgroup he hg))
    (peelTail_char he hg hInt) fun x hx ↦ by
      rw [evalCode_peelTailSubgroupIndex_raw, peelTailFun]
      dsimp only
      exact peelFun_off_dom he hx _

/-- The subgroup represented by `peelTailSubgroupIndex` is `directSumTail cs' (compSubgroup he hg)`.
-/
@[simp]
theorem compSubgroup_peelTail {e g : ℕ} (he : IsCompAbelianGroupIndex e)
    (hg : IsCompSubgroupIndex he g) {c : CompGroup he} {cs' : List (CompGroup he)}
    (hInt : IsInternalListTail (c :: cs') (compSubgroup he hg) ⊤) :
    compSubgroup he (isCompSubgroupIndex_peelTail he hg hInt) =
      directSumTail cs' (compSubgroup he hg) :=
  compSubgroup_eq_of_char he (directSumTail cs' (compSubgroup he hg))
    (isCompSubgroupIndex_peelTail he hg hInt) (peelTail_char he hg hInt)

end Papers.arxiv_2309_01844
