module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Rauzy, "Multi-representation
   associated to the numbering of a subbasis and formal inclusion relations", arXiv:2311.15861,
   https://arxiv.org/abs/2311.15861, DOI: https://doi.org/10.46298/lmcs-21(3:29)2025. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Halting.Completeness
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2311_15861.RepEquivalence

import Mathlib.Computability.PartrecCode
import TauCeti.Computability.Primrec.List
import TauCeti.Computability.RE

/-!
# Point-Representation Separation Under Lacombe/Nogina Equivalence and Metric Ball Bases

This module completes Section 7.2 of Emmanuel Rauzy, *Multi-representation associated to the
numbering of a subbasis and formal inclusion relations* (`arXiv:2311.15861`, Logical Methods in
Computer Science 21(3):29, 2025), proved under standard Lean axioms.

## Main declarations

- `lacombeBoolSubbasis₁`, `lacombeBoolSubbasis₂`,
  `exists_lacombeEquiv_noginaEquiv_not_isRepEquiv`: proof that Lacombe-equivalent (and
  Nogina-equivalent) numbered bases on `Bool` can yield non-equivalent point representations
  `rhoMax`, `rhoStrong (· = ·)`, and `rhoSubStrong (· = ·)` and fail `IsRepEquiv` (`NoteRPZ.tex`
  L1520–1525).
- `metricRadBallSubbasis`, `metricRadBallStrongLt`, `isBasis_metricRadBallSubbasis`,
  `isStrongInclusion_metricRadBallStrongLt`, `hasStrongNhdsBases_metricRadBallStrongLt`,
  `isStrongNhdsBasis_metricRadBallStrongLt_iff`,
  `isUniformlyRepCoarser_metricRadBallSubbasis_iff`, `isRepCoarser_metricRadBallSubbasis_iff`,
  and the concrete non-vacuity comparison on `ℝ` (`isUniformlyRepEquiv_realInv_realPow2`):
  characterizations of `IsUniformlyRepEquiv`, `IsRepEquiv`, and `ComputablyEquiv` of `rhoStrong`
  for dense-center / positive-radius ball bases in any metric space (`NoteRPZ.tex` Example 7.12,
  L1690–1717).

## Source correspondence

- `NoteRPZ.tex` Section 7.2 (`L1520–1525`) and Example 7.12 (`L1690–1717`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2311_15861

open Weihrauch Computability
open scoped Topology

private theorem list_getD_eq_getElem {α : Type*} {l : List α} {i : ℕ} (hi : i < l.length) (a : α) :
    l.getD i a = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

private theorem setAt_eq_of_eq {X : Type*} (S : NumberedSubbasis X) {n m : ℕ} (h : n = m)
    (hn : n ∈ S.dom) (hm : m ∈ S.dom) : S.setAt n hn = S.setAt m hm := by
  subst h; rfl

private theorem numbering_eval_eq_of_eq {α : Type*} (ν : Numbering α) {i j : ℕ} (h : i = j)
    (hi : i ∈ ν.dom) (hj : j ∈ ν.dom) : ν.eval i hi = ν.eval j hj := by
  subst h; rfl

private theorem isType2Computable_const_of_head {g : ℕ → ℕ} (hg : Computable g) :
    IsType2Computable (fun s : ℕ → ℕ ↦ Part.some (fun _ : ℕ ↦ g (s 0))) := by
  let req : List ℕ → ℕ → ℕ := fun _ _ ↦ 1
  let out : List ℕ → ℕ → ℕ := fun w _ ↦ g (w.getD 0 0)
  have hreq_comp : Computable₂ req := Computable₂.mk (Computable.const 1)
  have hout_comp : Computable₂ out :=
    Computable₂.mk <| hg.comp ((Primrec.list_getD (0 : ℕ)).to_comp.comp
      Computable.fst (Computable.const 0))
  refine IsType2Computable.of_req_out hreq_comp hout_comp (fun _ _ _ _ _ ↦ rfl)
    (fun u v _ huv hlen ↦ ?_) (fun s _ ↦ ⟨1, le_rfl, ?_⟩)
  · dsimp only [out]
    have h0u : 0 < u.length := hlen
    have h0v : 0 < v.length := lt_of_lt_of_le h0u huv.length_le
    rw [list_getD_eq_getElem h0v 0, list_getD_eq_getElem h0u 0, huv.getElem h0u]
  · dsimp only [out]
    rw [getD_prefixWord s (Nat.zero_lt_succ 0) 0]

/-! ## Section 7.2 (L1520–1525): Lacombe/Nogina equivalence vs. point representations -/

/-- Total numbered basis on `Bool` assigning `{true}` to `0` and `{false}` to all `n > 0`. -/
def lacombeBoolSubbasis₁ : NumberedSubbasis Bool :=
  NumberedSubbasis.ofTotal fun n ↦ if n = 0 then ({true} : Set Bool) else {false}

private def lacombeBoolPFun₂ : ℕ →. Set Bool := fun n ↦
  if n % 2 = 1 then Part.some ({false} : Set Bool)
  else if n = 0 then Part.some ({true} : Set Bool)
  else ⟨n / 2 - 1 ∉ Nat.Partrec.diagonalHaltingSet, fun _ ↦ ({true} : Set Bool)⟩

/-- Partial numbered basis on `Bool` assigning `{false}` to odd indices, `{true}` to `0`, and
`{true}` to `2 * (k + 1)` whenever `k ∉ Nat.Partrec.diagonalHaltingSet`. -/
def lacombeBoolSubbasis₂ : NumberedSubbasis Bool :=
  NumberedSubbasis.ofPFun lacombeBoolPFun₂

@[simp]
theorem dom_lacombeBoolSubbasis₁ : lacombeBoolSubbasis₁.dom = Set.univ :=
  NumberedSubbasis.dom_ofTotal _

theorem mem_dom_lacombeBoolSubbasis₁ (n : ℕ) : n ∈ lacombeBoolSubbasis₁.dom := by
  rw [dom_lacombeBoolSubbasis₁]
  trivial

@[simp]
theorem setAt_lacombeBoolSubbasis₁ (n : ℕ) (hn : n ∈ lacombeBoolSubbasis₁.dom) :
    lacombeBoolSubbasis₁.setAt n hn = if n = 0 then ({true} : Set Bool) else {false} :=
  NumberedSubbasis.setAt_ofTotal _ n hn

@[simp, grind =]
theorem mem_dom_lacombeBoolSubbasis₂_iff {n : ℕ} :
    n ∈ lacombeBoolSubbasis₂.dom ↔
      n % 2 = 1 ∨ n = 0 ∨ n / 2 - 1 ∉ Nat.Partrec.diagonalHaltingSet := by
  have hdom : lacombeBoolSubbasis₂.dom = lacombeBoolPFun₂.Dom :=
    NumberedSubbasis.dom_ofPFun lacombeBoolPFun₂
  rw [hdom]
  change (lacombeBoolPFun₂ n).Dom ↔ _
  dsimp only [lacombeBoolPFun₂]
  by_cases hodd : n % 2 = 1
  · simp [hodd]
  · by_cases h0 : n = 0
    · simp [h0]
    · simp [hodd, h0]

theorem setAt_lacombeBoolSubbasis₂_of_mod_two_eq_one {n : ℕ} (hn : n ∈ lacombeBoolSubbasis₂.dom)
    (hodd : n % 2 = 1) :
    lacombeBoolSubbasis₂.setAt n hn = ({false} : Set Bool) := by
  have hmem : lacombeBoolSubbasis₂.setAt n hn ∈ lacombeBoolSubbasis₂.eval n :=
    (lacombeBoolSubbasis₂.mem_eval_iff).mpr ⟨hn, rfl⟩
  have heval : lacombeBoolSubbasis₂.eval n = lacombeBoolPFun₂ n :=
    congrFun (NumberedSubbasis.eval_ofPFun lacombeBoolPFun₂) n
  rw [heval] at hmem
  dsimp only [lacombeBoolPFun₂] at hmem
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hodd h), Part.mem_some_iff] at hmem
  exact hmem

theorem setAt_lacombeBoolSubbasis₂_of_mod_two_ne_one {n : ℕ} (hn : n ∈ lacombeBoolSubbasis₂.dom)
    (heven : n % 2 ≠ 1) :
    lacombeBoolSubbasis₂.setAt n hn = ({true} : Set Bool) := by
  have hmem : lacombeBoolSubbasis₂.setAt n hn ∈ lacombeBoolSubbasis₂.eval n :=
    (lacombeBoolSubbasis₂.mem_eval_iff).mpr ⟨hn, rfl⟩
  have heval : lacombeBoolSubbasis₂.eval n = lacombeBoolPFun₂ n :=
    congrFun (NumberedSubbasis.eval_ofPFun lacombeBoolPFun₂) n
  rw [heval] at hmem
  dsimp only [lacombeBoolPFun₂] at hmem
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heven)] at hmem
  split_ifs at hmem
  · exact Part.mem_some_iff.mp hmem
  · rw [Part.mem_mk_iff] at hmem
    exact hmem.2.symm

theorem sets_lacombeBoolSubbasis₁_eq :
    lacombeBoolSubbasis₁.sets = {({true} : Set Bool), {false}} := by
  ext U
  rw [lacombeBoolSubbasis₁.mem_sets_iff_exists_dom]
  refine ⟨fun ⟨n, hn, hU⟩ ↦ ?_, ?_⟩
  · subst hU
    rw [setAt_lacombeBoolSubbasis₁]
    split_ifs <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, mem_dom_lacombeBoolSubbasis₁ 0, by simp⟩
    · exact ⟨1, mem_dom_lacombeBoolSubbasis₁ 1, by simp⟩

theorem sets_lacombeBoolSubbasis₂_eq :
    lacombeBoolSubbasis₂.sets = {({true} : Set Bool), {false}} := by
  ext U
  rw [lacombeBoolSubbasis₂.mem_sets_iff_exists_dom]
  refine ⟨fun ⟨n, hn, hU⟩ ↦ ?_, ?_⟩
  · subst hU
    by_cases hodd : n % 2 = 1
    · rw [setAt_lacombeBoolSubbasis₂_of_mod_two_eq_one hn hodd]; simp
    · rw [setAt_lacombeBoolSubbasis₂_of_mod_two_ne_one hn hodd]; simp
  · rintro (rfl | rfl)
    · have h0 : (0 : ℕ) ∈ lacombeBoolSubbasis₂.dom := mem_dom_lacombeBoolSubbasis₂_iff.mpr
        (Or.inr (Or.inl rfl))
      exact ⟨0, h0, setAt_lacombeBoolSubbasis₂_of_mod_two_ne_one h0 (by decide)⟩
    · have h1 : (1 : ℕ) ∈ lacombeBoolSubbasis₂.dom := mem_dom_lacombeBoolSubbasis₂_iff.mpr
        (Or.inl rfl)
      exact ⟨1, h1, setAt_lacombeBoolSubbasis₂_of_mod_two_eq_one h1 (by decide)⟩

private theorem generateFrom_bool_singletons_eq_bot :
    TopologicalSpace.generateFrom ({({true} : Set Bool), {false}}) = ⊥ := by
  rw [eq_bot_iff]
  intro U _
  let _ : TopologicalSpace Bool := TopologicalSpace.generateFrom {({true} : Set Bool), {false}}
  have h1 : IsOpen ({true} : Set Bool) := TopologicalSpace.isOpen_generateFrom_of_mem (by simp)
  have h2 : IsOpen ({false} : Set Bool) := TopologicalSpace.isOpen_generateFrom_of_mem (by simp)
  by_cases ht : true ∈ U <;> by_cases hf : false ∈ U
  · have heq : U = Set.univ := by ext x; cases x <;> simp [ht, hf]
    rw [heq]; exact isOpen_univ
  · have heq : U = ({true} : Set Bool) := by ext x; cases x <;> simp [ht, hf]
    rw [heq]; exact h1
  · have heq : U = ({false} : Set Bool) := by ext x; cases x <;> simp [ht, hf]
    rw [heq]; exact h2
  · have heq : U = ∅ := by ext x; cases x <;> simp [ht, hf]
    rw [heq]; exact isOpen_empty

theorem generatedTopology_lacombeBoolSubbasis₁_eq :
    lacombeBoolSubbasis₁.generatedTopology = ⊥ := by
  rw [NumberedSubbasis.generatedTopology_def, sets_lacombeBoolSubbasis₁_eq]
  exact generateFrom_bool_singletons_eq_bot

theorem generatedTopology_lacombeBoolSubbasis₂_eq :
    lacombeBoolSubbasis₂.generatedTopology = ⊥ := by
  rw [NumberedSubbasis.generatedTopology_def, sets_lacombeBoolSubbasis₂_eq]
  exact generateFrom_bool_singletons_eq_bot

theorem isBasis_lacombeBoolSubbasis₁ : lacombeBoolSubbasis₁.IsBasis := by
  rw [NumberedSubbasis.isBasis_iff, generatedTopology_lacombeBoolSubbasis₁_eq]
  let _ : TopologicalSpace Bool := ⊥
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    (fun U _ ↦ isOpen_discrete U) (fun x U hx _ ↦ ?_)
  cases x
  · exact ⟨{false}, by rw [sets_lacombeBoolSubbasis₁_eq]; simp, rfl,
      fun y hy ↦ by simp only [Set.mem_singleton_iff] at hy; exact hy ▸ hx⟩
  · exact ⟨{true}, by rw [sets_lacombeBoolSubbasis₁_eq]; simp, rfl,
      fun y hy ↦ by simp only [Set.mem_singleton_iff] at hy; exact hy ▸ hx⟩

theorem isBasis_lacombeBoolSubbasis₂ : lacombeBoolSubbasis₂.IsBasis := by
  rw [NumberedSubbasis.isBasis_iff, generatedTopology_lacombeBoolSubbasis₂_eq]
  let _ : TopologicalSpace Bool := ⊥
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    (fun U _ ↦ isOpen_discrete U) (fun x U hx _ ↦ ?_)
  cases x
  · exact ⟨{false}, by rw [sets_lacombeBoolSubbasis₂_eq]; simp, rfl,
      fun y hy ↦ by simp only [Set.mem_singleton_iff] at hy; exact hy ▸ hx⟩
  · exact ⟨{true}, by rw [sets_lacombeBoolSubbasis₂_eq]; simp, rfl,
      fun y hy ↦ by simp only [Set.mem_singleton_iff] at hy; exact hy ▸ hx⟩

theorem coversUniv_lacombeBoolSubbasis₁ : lacombeBoolSubbasis₁.CoversUniv :=
  isBasis_lacombeBoolSubbasis₁.coversUniv

theorem coversUniv_lacombeBoolSubbasis₂ : lacombeBoolSubbasis₂.CoversUniv :=
  isBasis_lacombeBoolSubbasis₂.coversUniv

/-- `lacombeBoolSubbasis₁` and `lacombeBoolSubbasis₂` are Lacombe equivalent. -/
theorem lacombeEquiv_lacombeBoolSubbases :
    LacombeEquiv lacombeBoolSubbasis₁ lacombeBoolSubbasis₂ := by
  have hconst_eval : ∀ v n : ℕ,
      (Denumerable.ofNat Nat.Partrec.Code (Encodable.encode (Nat.Partrec.Code.const v))).eval n =
        Part.some v := fun v n ↦ by rw [Denumerable.ofNat_encode, Nat.Partrec.Code.eval_const]
  rw [lacombeEquiv_iff]
  refine ⟨?_, ?_⟩
  · rw [lacombeCoarser_iff]
    let g : ℕ → ℕ := fun a ↦ if a = 0 then 0 else 1
    have hg : Computable g :=
      (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0))
        (Primrec.const 0) (Primrec.const 1)).to_comp
    refine ⟨fun a ↦ Part.some (Encodable.encode (Nat.Partrec.Code.const (g a))),
      (Computable.encode.comp (Nat.Partrec.Code.primrec_const.to_comp.comp hg)).partrec,
      fun a ha ↦ ?_⟩
    let e := Encodable.encode (Nat.Partrec.Code.const (g a))
    have he : ∀ n : ℕ, 2 ≤ n → ((Denumerable.ofNat Nat.Partrec.Code e).eval n).Dom :=
      fun n _ ↦ by rw [hconst_eval (g a) n]; trivial
    have hget : ∀ (n : ℕ) (hn : 2 ≤ n),
        ((Denumerable.ofNat Nat.Partrec.Code e).eval n).get (he n hn) = g a :=
      fun n hn ↦ Part.mem_unique (Part.get_mem (he n hn)) (hconst_eval (g a) n ▸ Part.mem_some _)
    have hdom : ∀ (n : ℕ) (hn : 2 ≤ n),
        ((Denumerable.ofNat Nat.Partrec.Code e).eval n).get (he n hn) ∈
          lacombeBoolSubbasis₂.dom := fun n hn ↦ by
      rw [hget n hn, mem_dom_lacombeBoolSubbasis₂_iff]
      dsimp only [g]
      split_ifs <;> simp
    refine ⟨e, Part.mem_some e, he, hdom, ?_⟩
    rw [setAt_lacombeBoolSubbasis₁]
    ext x
    simp only [Set.mem_iUnion, Subtype.exists]
    by_cases ha0 : a = 0
    · have hg0 : g a = 0 := by simp [g, ha0]
      refine ⟨fun hx ↦ ⟨2, le_rfl, ?_⟩, fun ⟨n, hn, hx⟩ ↦ ?_⟩
      · have h0 : ((Denumerable.ofNat Nat.Partrec.Code e).eval 2).get (he 2 le_rfl) = 0 := by
          rw [hget 2 le_rfl, hg0]
        rw [setAt_eq_of_eq lacombeBoolSubbasis₂ h0 _ (mem_dom_lacombeBoolSubbasis₂_iff.mpr
            (Or.inr (Or.inl rfl))),
          setAt_lacombeBoolSubbasis₂_of_mod_two_ne_one _ (by decide)]
        simpa [ha0] using hx
      · have hn0 : ((Denumerable.ofNat Nat.Partrec.Code e).eval n).get (he n hn) = 0 := by
          rw [hget n hn, hg0]
        rw [setAt_eq_of_eq lacombeBoolSubbasis₂ hn0 _ (mem_dom_lacombeBoolSubbasis₂_iff.mpr
            (Or.inr (Or.inl rfl))),
          setAt_lacombeBoolSubbasis₂_of_mod_two_ne_one _ (by decide)] at hx
        simpa [ha0] using hx
    · have hg1 : g a = 1 := by simp [g, ha0]
      refine ⟨fun hx ↦ ⟨2, le_rfl, ?_⟩, fun ⟨n, hn, hx⟩ ↦ ?_⟩
      · have h1 : ((Denumerable.ofNat Nat.Partrec.Code e).eval 2).get (he 2 le_rfl) = 1 := by
          rw [hget 2 le_rfl, hg1]
        rw [setAt_eq_of_eq lacombeBoolSubbasis₂ h1 _ (mem_dom_lacombeBoolSubbasis₂_iff.mpr
            (Or.inl rfl)),
          setAt_lacombeBoolSubbasis₂_of_mod_two_eq_one _ (by decide)]
        simpa [ha0] using hx
      · have hn1 : ((Denumerable.ofNat Nat.Partrec.Code e).eval n).get (he n hn) = 1 := by
          rw [hget n hn, hg1]
        rw [setAt_eq_of_eq lacombeBoolSubbasis₂ hn1 _ (mem_dom_lacombeBoolSubbasis₂_iff.mpr
            (Or.inl rfl)),
          setAt_lacombeBoolSubbasis₂_of_mod_two_eq_one _ (by decide)] at hx
        simpa [ha0] using hx
  · rw [lacombeCoarser_iff]
    let g : ℕ → ℕ := fun a ↦ a % 2
    have hg : Computable g := (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)).to_comp
    refine ⟨fun a ↦ Part.some (Encodable.encode (Nat.Partrec.Code.const (g a))),
      (Computable.encode.comp (Nat.Partrec.Code.primrec_const.to_comp.comp hg)).partrec,
      fun a ha ↦ ?_⟩
    let e := Encodable.encode (Nat.Partrec.Code.const (g a))
    have he : ∀ n : ℕ, 2 ≤ n → ((Denumerable.ofNat Nat.Partrec.Code e).eval n).Dom :=
      fun n _ ↦ by rw [hconst_eval (g a) n]; trivial
    have hget : ∀ (n : ℕ) (hn : 2 ≤ n),
        ((Denumerable.ofNat Nat.Partrec.Code e).eval n).get (he n hn) = g a :=
      fun n hn ↦ Part.mem_unique (Part.get_mem (he n hn)) (hconst_eval (g a) n ▸ Part.mem_some _)
    refine ⟨e, Part.mem_some e, he, fun n hn ↦ mem_dom_lacombeBoolSubbasis₁ _, ?_⟩
    ext x
    simp only [Set.mem_iUnion, Subtype.exists, setAt_lacombeBoolSubbasis₁]
    by_cases hodd : a % 2 = 1
    · rw [setAt_lacombeBoolSubbasis₂_of_mod_two_eq_one ha hodd]
      refine ⟨fun hx ↦ ⟨2, le_rfl, ?_⟩, fun ⟨n, hn, hx⟩ ↦ ?_⟩
      · rw [hget 2 le_rfl]; simpa [g, hodd] using hx
      · rw [hget n hn] at hx; simpa [g, hodd] using hx
    · rw [setAt_lacombeBoolSubbasis₂_of_mod_two_ne_one ha hodd]
      have h0 : g a = 0 := by dsimp only [g]; omega
      refine ⟨fun hx ↦ ⟨2, le_rfl, ?_⟩, fun ⟨n, hn, hx⟩ ↦ ?_⟩
      · rw [hget 2 le_rfl, h0]; simpa using hx
      · rw [hget n hn, h0] at hx; simpa using hx

/-- `lacombeBoolSubbasis₁` and `lacombeBoolSubbasis₂` are Nogina equivalent relative to any
multi-representation `ρ` of `Bool`. -/
theorem noginaEquiv_lacombeBoolSubbases (ρ : MultiRepresentation Bool) :
    NoginaEquiv ρ lacombeBoolSubbasis₁ lacombeBoolSubbasis₂ := by
  rw [noginaEquiv_iff]
  refine ⟨?_, ?_⟩
  · rw [noginaCoarser_iff]
    let g : ℕ → ℕ := fun a ↦ if a = 0 then 0 else 1
    have hg : Computable g :=
      (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0))
        (Primrec.const 0) (Primrec.const 1)).to_comp
    refine ⟨_, isType2Computable_const_of_head hg, fun b₁ hb₁ p x _ hxb₁ ↦ ?_⟩
    have hq0 : g (prependTag b₁ p 0) = g b₁ := by rw [prependTag_zero]
    rw [setAt_lacombeBoolSubbasis₁] at hxb₁
    by_cases hb0 : b₁ = 0
    · have h0 : g (prependTag b₁ p 0) = 0 := by rw [hq0]; simp [g, hb0]
      have h0dom : (0 : ℕ) ∈ lacombeBoolSubbasis₂.dom :=
        mem_dom_lacombeBoolSubbasis₂_iff.mpr (Or.inr (Or.inl rfl))
      have hd2 : (fun _ : ℕ ↦ g (prependTag b₁ p 0)) 0 ∈ lacombeBoolSubbasis₂.dom := by
        dsimp only; rw [h0]; exact h0dom
      have hset : lacombeBoolSubbasis₂.setAt ((fun _ : ℕ ↦ g (prependTag b₁ p 0)) 0) hd2 =
          ({true} : Set Bool) :=
        (setAt_eq_of_eq lacombeBoolSubbasis₂ h0 hd2 h0dom).trans
          (setAt_lacombeBoolSubbasis₂_of_mod_two_ne_one h0dom (by decide))
      refine ⟨_, Part.mem_some _, hd2, ?_, ?_⟩
      · rw [hset]; simpa [hb0] using hxb₁
      · rw [hset, setAt_lacombeBoolSubbasis₁]; simp [hb0]
    · have h1 : g (prependTag b₁ p 0) = 1 := by rw [hq0]; simp [g, hb0]
      have h1dom : (1 : ℕ) ∈ lacombeBoolSubbasis₂.dom :=
        mem_dom_lacombeBoolSubbasis₂_iff.mpr (Or.inl rfl)
      have hd2 : (fun _ : ℕ ↦ g (prependTag b₁ p 0)) 0 ∈ lacombeBoolSubbasis₂.dom := by
        dsimp only; rw [h1]; exact h1dom
      have hset : lacombeBoolSubbasis₂.setAt ((fun _ : ℕ ↦ g (prependTag b₁ p 0)) 0) hd2 =
          ({false} : Set Bool) :=
        (setAt_eq_of_eq lacombeBoolSubbasis₂ h1 hd2 h1dom).trans
          (setAt_lacombeBoolSubbasis₂_of_mod_two_eq_one h1dom (by decide))
      refine ⟨_, Part.mem_some _, hd2, ?_, ?_⟩
      · rw [hset]; simpa [hb0] using hxb₁
      · rw [hset, setAt_lacombeBoolSubbasis₁]; simp [hb0]
  · rw [noginaCoarser_iff]
    let g : ℕ → ℕ := fun a ↦ a % 2
    have hg : Computable g := (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)).to_comp
    refine ⟨_, isType2Computable_const_of_head hg, fun b₂ hb₂ p x _ hxb₂ ↦ ?_⟩
    have hq0 : g (prependTag b₂ p 0) = b₂ % 2 := by
      rw [prependTag_zero]
    refine ⟨_, Part.mem_some _, mem_dom_lacombeBoolSubbasis₁ _, ?_, ?_⟩
    · rw [setAt_lacombeBoolSubbasis₁, hq0]
      by_cases hodd : b₂ % 2 = 1
      · rw [setAt_lacombeBoolSubbasis₂_of_mod_two_eq_one hb₂ hodd] at hxb₂
        simpa [hodd] using hxb₂
      · rw [setAt_lacombeBoolSubbasis₂_of_mod_two_ne_one hb₂ hodd] at hxb₂
        have h0 : b₂ % 2 = 0 := by omega
        simpa [h0] using hxb₂
    · rw [setAt_lacombeBoolSubbasis₁, hq0]
      by_cases hodd : b₂ % 2 = 1
      · rw [setAt_lacombeBoolSubbasis₂_of_mod_two_eq_one hb₂ hodd]
        simp [hodd]
      · rw [setAt_lacombeBoolSubbasis₂_of_mod_two_ne_one hb₂ hodd]
        have h0 : b₂ % 2 = 0 := by omega
        simp [h0]

/-- `true` is `rhoMax`-computable with respect to `lacombeBoolSubbasis₁`. -/
theorem isComputablePoint_rhoMax_lacombeBoolSubbasis₁_true :
    (lacombeBoolSubbasis₁.rhoMax coversUniv_lacombeBoolSubbasis₁).IsComputablePoint true := by
  rw [MultiRepresentation.isComputablePoint_iff]
  refine ⟨fun _ ↦ 0, Computable.const 0, ?_⟩
  rw [lacombeBoolSubbasis₁.mem_rhoMax_iff]
  ext n
  refine ⟨?_, ?_⟩
  · rintro ⟨_, rfl⟩; exact ⟨mem_dom_lacombeBoolSubbasis₁ 0, by simp⟩
  · rintro ⟨hn, hx⟩
    rw [setAt_lacombeBoolSubbasis₁] at hx
    by_cases hn0 : n = 0
    · exact ⟨0, hn0.symm⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn0), Set.mem_singleton_iff] at hx
      exact absurd hx (by decide)

/-- `true` is NOT `rhoMax`-computable with respect to `lacombeBoolSubbasis₂`. -/
theorem not_isComputablePoint_rhoMax_lacombeBoolSubbasis₂_true :
    ¬ (lacombeBoolSubbasis₂.rhoMax coversUniv_lacombeBoolSubbasis₂).IsComputablePoint true := by
  intro hcomp
  obtain ⟨f, hf_comp, hxf⟩ := (MultiRepresentation.isComputablePoint_iff _).mp hcomp
  rw [lacombeBoolSubbasis₂.mem_rhoMax_iff] at hxf
  have hiff : ∀ k : ℕ, (∃ i : ℕ, f i = 2 * (k + 1)) ↔
      k ∉ Nat.Partrec.diagonalHaltingSet := fun k ↦ by
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hkK ↦ ?_⟩
    · have hmem : 2 * (k + 1) ∈ Set.range f := ⟨i, hi⟩
      rw [hxf] at hmem
      obtain ⟨hdom, _⟩ := hmem
      rw [mem_dom_lacombeBoolSubbasis₂_iff] at hdom
      rcases hdom with hodd | h0 | hk
      · omega
      · omega
      · have hdiv : (2 * (k + 1)) / 2 - 1 = k := by omega
        rwa [hdiv] at hk
    · have hdom : 2 * (k + 1) ∈ lacombeBoolSubbasis₂.dom := by
        rw [mem_dom_lacombeBoolSubbasis₂_iff]
        right; right
        have hdiv : (2 * (k + 1)) / 2 - 1 = k := by omega
        rwa [hdiv]
      have hx : true ∈ lacombeBoolSubbasis₂.setAt (2 * (k + 1)) hdom := by
        rw [setAt_lacombeBoolSubbasis₂_of_mod_two_ne_one hdom (by omega)]
        exact Set.mem_singleton true
      have hmem : 2 * (k + 1) ∈ {n | ∃ hn : n ∈ lacombeBoolSubbasis₂.dom,
          true ∈ lacombeBoolSubbasis₂.setAt n hn} := ⟨hdom, hx⟩
      rw [← hxf] at hmem
      exact hmem
  have hdec : ComputablePred fun p : ℕ × ℕ ↦ f p.2 = 2 * (p.1 + 1) :=
    Computable.computablePred
      (Primrec.eq.decide.to_comp.comp (hf_comp.comp Computable.snd)
        (Primrec.nat_mul.to_comp.comp (Computable.const 2)
          (Computable.succ.comp Computable.fst)))
  have hnot_re : REPred fun k : ℕ ↦ k ∉ Nat.Partrec.diagonalHaltingSet :=
    REPred.of_eq (ComputablePred.rePred_exists hdec) fun k ↦ hiff k
  exact Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.not_rePred_not hnot_re

/-- Lacombe-equivalent (and Nogina-equivalent) bases on `Bool` can fail to yield computably
equivalent `rhoMax` representations, `rhoStrong (· = ·)` representations, `rhoSubStrong (· = ·)`
representations, or `IsRepEquiv` (`NoteRPZ.tex` L1520–1525). -/
theorem exists_lacombeEquiv_noginaEquiv_not_isRepEquiv :
    ∃ (X : Type) (S₁ S₂ : NumberedSubbasis X) (hcov₁ : S₁.CoversUniv) (hcov₂ : S₂.CoversUniv),
      S₁.IsBasis ∧
      S₂.IsBasis ∧
      S₁.generatedTopology = S₂.generatedTopology ∧
      LacombeEquiv S₁ S₂ ∧
      (∀ ρ : MultiRepresentation X, NoginaEquiv ρ S₁ S₂) ∧
      ¬ ComputablyEquiv (S₁.rhoMax hcov₁) (S₂.rhoMax hcov₂) ∧
      ¬ ComputablyEquiv
          (S₁.rhoStrong (fun a b ↦ a = b) hcov₁
            (S₁.hasStrongNhdsBases_of_isReflexiveOn S₁.eq_isReflexiveOn))
          (S₂.rhoStrong (fun a b ↦ a = b) hcov₂
            (S₂.hasStrongNhdsBases_of_isReflexiveOn S₂.eq_isReflexiveOn)) ∧
      ¬ ComputablyEquiv
          (S₁.rhoSubStrong (fun a b ↦ a = b)
            (S₁.inducedBasis.hasStrongNhdsBases_of_isReflexiveOn S₁.inducedBasis.eq_isReflexiveOn))
          (S₂.rhoSubStrong (fun a b ↦ a = b)
            (S₂.inducedBasis.hasStrongNhdsBases_of_isReflexiveOn
              S₂.inducedBasis.eq_isReflexiveOn)) ∧
      ¬ IsRepEquiv S₁ (fun a b ↦ a = b) S₂ (fun a b ↦ a = b) := by
  have hnot_max :
      ¬ ComputablyEquiv
          (lacombeBoolSubbasis₁.rhoMax coversUniv_lacombeBoolSubbasis₁)
          (lacombeBoolSubbasis₂.rhoMax coversUniv_lacombeBoolSubbasis₂) := fun heqv ↦
    not_isComputablePoint_rhoMax_lacombeBoolSubbasis₂_true
      ((computablyEquiv_iff.mp heqv).1.isComputablePoint
        isComputablePoint_rhoMax_lacombeBoolSubbasis₁_true)
  have hnot_strong :
      ¬ ComputablyEquiv
          (lacombeBoolSubbasis₁.rhoStrong (fun a b ↦ a = b) coversUniv_lacombeBoolSubbasis₁
            (lacombeBoolSubbasis₁.hasStrongNhdsBases_of_isReflexiveOn
              lacombeBoolSubbasis₁.eq_isReflexiveOn))
          (lacombeBoolSubbasis₂.rhoStrong (fun a b ↦ a = b) coversUniv_lacombeBoolSubbasis₂
            (lacombeBoolSubbasis₂.hasStrongNhdsBases_of_isReflexiveOn
              lacombeBoolSubbasis₂.eq_isReflexiveOn)) := by
    rw [lacombeBoolSubbasis₁.rhoStrong_eq_eq_rhoMax coversUniv_lacombeBoolSubbasis₁,
      lacombeBoolSubbasis₂.rhoStrong_eq_eq_rhoMax coversUniv_lacombeBoolSubbasis₂]
    exact hnot_max
  have hnot_sub :
      ¬ ComputablyEquiv
          (lacombeBoolSubbasis₁.rhoSubStrong (fun a b ↦ a = b)
            (lacombeBoolSubbasis₁.inducedBasis.hasStrongNhdsBases_of_isReflexiveOn
              lacombeBoolSubbasis₁.inducedBasis.eq_isReflexiveOn))
          (lacombeBoolSubbasis₂.rhoSubStrong (fun a b ↦ a = b)
            (lacombeBoolSubbasis₂.inducedBasis.hasStrongNhdsBases_of_isReflexiveOn
              lacombeBoolSubbasis₂.inducedBasis.eq_isReflexiveOn)) := fun heqv ↦
    hnot_max (((lacombeBoolSubbasis₁.rhoSubStrong_eq_computablyEquiv_rhoMax
      coversUniv_lacombeBoolSubbasis₁).symm.trans heqv).trans
      (lacombeBoolSubbasis₂.rhoSubStrong_eq_computablyEquiv_rhoMax
        coversUniv_lacombeBoolSubbasis₂))
  have hnot_rep :
      ¬ IsRepEquiv lacombeBoolSubbasis₁ (fun a b ↦ a = b)
          lacombeBoolSubbasis₂ (fun a b ↦ a = b) := by
    rwa [← computablyEquiv_rhoStrong_iff_isRepEquiv coversUniv_lacombeBoolSubbasis₁
      coversUniv_lacombeBoolSubbasis₂
      (lacombeBoolSubbasis₁.hasStrongNhdsBases_of_isReflexiveOn
        lacombeBoolSubbasis₁.eq_isReflexiveOn)
      (lacombeBoolSubbasis₂.hasStrongNhdsBases_of_isReflexiveOn
        lacombeBoolSubbasis₂.eq_isReflexiveOn)]
  exact ⟨Bool, lacombeBoolSubbasis₁, lacombeBoolSubbasis₂, coversUniv_lacombeBoolSubbasis₁,
    coversUniv_lacombeBoolSubbasis₂, isBasis_lacombeBoolSubbasis₁, isBasis_lacombeBoolSubbasis₂,
    generatedTopology_lacombeBoolSubbasis₁_eq.trans generatedTopology_lacombeBoolSubbasis₂_eq.symm,
    lacombeEquiv_lacombeBoolSubbases, noginaEquiv_lacombeBoolSubbases,
    hnot_max, hnot_strong, hnot_sub, hnot_rep⟩

/-! ## Section 7.2 (Example 7.12, L1690–1717): Metric open-ball bases -/

section MetricRadBall

variable {X : Type*} [MetricSpace X] {A : Set X} {T : Set ℝ}

private def metricRadBallPFun (ν : Numbering A) (c : Numbering T) : ℕ →. Set X := fun k ↦
  ⟨k.unpair.1 ∈ ν.dom ∧ k.unpair.2 ∈ c.dom,
    fun hk ↦ Metric.ball (ν.eval k.unpair.1 hk.1).1 (c.eval k.unpair.2 hk.2).1⟩

/-- Numbered subbasis `β(⟨n, m⟩) = B(ν(n), c(m))` associated to a dense-subset numbering `ν`
and a positive-radius numbering `c` (`NoteRPZ.tex` Example 7.12). -/
def metricRadBallSubbasis (ν : Numbering A) (c : Numbering T) : NumberedSubbasis X :=
  NumberedSubbasis.ofPFun (metricRadBallPFun ν c)

@[simp, grind =]
theorem mem_dom_metricRadBallSubbasis_iff (ν : Numbering A) (c : Numbering T) {k : ℕ} :
    k ∈ (metricRadBallSubbasis ν c).dom ↔ k.unpair.1 ∈ ν.dom ∧ k.unpair.2 ∈ c.dom := by
  have hdom : (metricRadBallSubbasis ν c).dom = (metricRadBallPFun ν c).Dom :=
    NumberedSubbasis.dom_ofPFun (metricRadBallPFun ν c)
  rw [hdom]
  rfl

theorem pair_mem_dom_metricRadBallSubbasis_iff (ν : Numbering A) (c : Numbering T) {n m : ℕ} :
    Nat.pair n m ∈ (metricRadBallSubbasis ν c).dom ↔ n ∈ ν.dom ∧ m ∈ c.dom := by
  simp only [mem_dom_metricRadBallSubbasis_iff, Nat.unpair_pair]

/-- Center `ν(k.unpair.1)` of the ball indexed by `k ∈ (metricRadBallSubbasis ν c).dom`. -/
def metricRadBallCenter (ν : Numbering A) (c : Numbering T) (k : ℕ)
    (hk : k ∈ (metricRadBallSubbasis ν c).dom) : X :=
  (ν.eval k.unpair.1 ((mem_dom_metricRadBallSubbasis_iff ν c).mp hk).1).1

theorem metricRadBallCenter_def (ν : Numbering A) (c : Numbering T) (k : ℕ)
    (hk : k ∈ (metricRadBallSubbasis ν c).dom) :
    metricRadBallCenter ν c k hk =
      (ν.eval k.unpair.1 ((mem_dom_metricRadBallSubbasis_iff ν c).mp hk).1).1 := by rfl

/-- Radius `c(k.unpair.2)` of the ball indexed by `k ∈ (metricRadBallSubbasis ν c).dom`. -/
def metricRadBallRadius (ν : Numbering A) (c : Numbering T) (k : ℕ)
    (hk : k ∈ (metricRadBallSubbasis ν c).dom) : ℝ :=
  (c.eval k.unpair.2 ((mem_dom_metricRadBallSubbasis_iff ν c).mp hk).2).1

theorem metricRadBallRadius_def (ν : Numbering A) (c : Numbering T) (k : ℕ)
    (hk : k ∈ (metricRadBallSubbasis ν c).dom) :
    metricRadBallRadius ν c k hk =
      (c.eval k.unpair.2 ((mem_dom_metricRadBallSubbasis_iff ν c).mp hk).2).1 := by rfl

theorem metricRadBallRadius_pos {ν : Numbering A} {c : Numbering T}
    (hT_pos : ∀ r ∈ T, (0 : ℝ) < r) {k : ℕ} (hk : k ∈ (metricRadBallSubbasis ν c).dom) :
    0 < metricRadBallRadius ν c k hk :=
  hT_pos _ (c.eval _ ((mem_dom_metricRadBallSubbasis_iff ν c).mp hk).2).2

theorem setAt_metricRadBallSubbasis (ν : Numbering A) (c : Numbering T) (k : ℕ)
    (hk : k ∈ (metricRadBallSubbasis ν c).dom) :
    (metricRadBallSubbasis ν c).setAt k hk =
      Metric.ball (metricRadBallCenter ν c k hk) (metricRadBallRadius ν c k hk) :=
  NumberedSubbasis.setAt_ofPFun (metricRadBallPFun ν c) k hk

private theorem metricRadBallCenter_pair {ν : Numbering A} {c : Numbering T} {n m : ℕ}
    (hk : Nat.pair n m ∈ (metricRadBallSubbasis ν c).dom) (hn : n ∈ ν.dom) :
    metricRadBallCenter ν c (Nat.pair n m) hk = (ν.eval n hn).1 :=
  congrArg Subtype.val
    (numbering_eval_eq_of_eq ν (congrArg Prod.fst (Nat.unpair_pair n m)) _ hn)

private theorem metricRadBallRadius_pair {ν : Numbering A} {c : Numbering T} {n m : ℕ}
    (hk : Nat.pair n m ∈ (metricRadBallSubbasis ν c).dom) (hm : m ∈ c.dom) :
    metricRadBallRadius ν c (Nat.pair n m) hk = (c.eval m hm).1 :=
  congrArg Subtype.val
    (numbering_eval_eq_of_eq c (congrArg Prod.snd (Nat.unpair_pair n m)) _ hm)

private theorem exists_ball_near (hA : Dense A) (ν : Numbering A)
    (hT_pos : ∀ r ∈ T, (0 : ℝ) < r) (hT_zero : ∀ ε : ℝ, 0 < ε → ∃ r ∈ T, r < ε)
    (c : Numbering T) (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∃ hk : k ∈ (metricRadBallSubbasis ν c).dom,
      x ∈ (metricRadBallSubbasis ν c).setAt k hk ∧ metricRadBallRadius ν c k hk < ε := by
  obtain ⟨r, hrT, hrε⟩ := hT_zero ε hε
  have hr_pos : 0 < r := hT_pos r hrT
  obtain ⟨y, hyA, hxy⟩ := Metric.mem_closure_iff.mp (hA x) r hr_pos
  obtain ⟨n, hn, hny⟩ := ν.exists_eval_eq ⟨y, hyA⟩
  obtain ⟨m, hm, hmr⟩ := c.exists_eval_eq ⟨r, hrT⟩
  let k := Nat.pair n m
  have hk : k ∈ (metricRadBallSubbasis ν c).dom :=
    (pair_mem_dom_metricRadBallSubbasis_iff ν c).mpr ⟨hn, hm⟩
  have hc_eq : metricRadBallCenter ν c k hk = y := by
    dsimp only [metricRadBallCenter, k]
    exact (congrArg Subtype.val
      (numbering_eval_eq_of_eq ν (congrArg Prod.fst (Nat.unpair_pair n m)) _ hn)).trans
      (congrArg Subtype.val hny)
  have hr_eq : metricRadBallRadius ν c k hk = r :=
    (metricRadBallRadius_pair hk hm).trans (congrArg Subtype.val hmr)
  refine ⟨k, hk, ?_, by rwa [hr_eq]⟩
  rw [setAt_metricRadBallSubbasis, hc_eq, hr_eq, Metric.mem_ball]
  exact hxy

/-- When `A` is dense in `X` and `T ⊆ (0, ∞)` has `0` as an accumulation point, the balls
`B(ν(n), c(m))` form a topological basis for `X` (`NoteRPZ.tex` Example 7.12, L1691–1699). -/
theorem isTopologicalBasis_metricRadBallSubbasis (hA : Dense A) (ν : Numbering A)
    (hT_pos : ∀ r ∈ T, (0 : ℝ) < r) (hT_zero : ∀ ε : ℝ, 0 < ε → ∃ r ∈ T, r < ε)
    (c : Numbering T) :
    TopologicalSpace.IsTopologicalBasis (metricRadBallSubbasis ν c).sets := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    (fun U hU ↦ ?_) (fun x U hx hU ↦ ?_)
  · obtain ⟨k, hk, rfl⟩ := (metricRadBallSubbasis ν c).mem_sets_iff_exists_dom.mp hU
    rw [setAt_metricRadBallSubbasis]
    exact Metric.isOpen_ball
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
    obtain ⟨k, hk, hxk, hrad⟩ := exists_ball_near hA ν hT_pos hT_zero c x (half_pos hε)
    refine ⟨(metricRadBallSubbasis ν c).setAt k hk,
      (metricRadBallSubbasis ν c).setAt_mem_sets hk, hxk, fun z hz ↦ ?_⟩
    rw [setAt_metricRadBallSubbasis, Metric.mem_ball] at hxk hz
    refine hball (Metric.mem_ball.mpr ?_)
    linarith [dist_triangle z (metricRadBallCenter ν c k hk) x,
      dist_comm x (metricRadBallCenter ν c k hk)]

/-- The topology generated by `metricRadBallSubbasis ν c` is the ambient metric topology on `X`. -/
theorem generatedTopology_metricRadBallSubbasis_eq (hA : Dense A) (ν : Numbering A)
    (hT_pos : ∀ r ∈ T, (0 : ℝ) < r) (hT_zero : ∀ ε : ℝ, 0 < ε → ∃ r ∈ T, r < ε)
    (c : Numbering T) :
    (metricRadBallSubbasis ν c).generatedTopology = (inferInstance : TopologicalSpace X) := by
  rw [NumberedSubbasis.generatedTopology_def]
  exact (isTopologicalBasis_metricRadBallSubbasis hA ν hT_pos hT_zero c).eq_generateFrom.symm

/-- `metricRadBallSubbasis ν c` is a numbered topological basis for `X`. -/
theorem isBasis_metricRadBallSubbasis (hA : Dense A) (ν : Numbering A)
    (hT_pos : ∀ r ∈ T, (0 : ℝ) < r) (hT_zero : ∀ ε : ℝ, 0 < ε → ∃ r ∈ T, r < ε)
    (c : Numbering T) :
    (metricRadBallSubbasis ν c).IsBasis := by
  rw [NumberedSubbasis.isBasis_iff,
    generatedTopology_metricRadBallSubbasis_eq hA ν hT_pos hT_zero c]
  exact isTopologicalBasis_metricRadBallSubbasis hA ν hT_pos hT_zero c

/-- `metricRadBallSubbasis ν c` covers `X`. -/
theorem coversUniv_metricRadBallSubbasis (hA : Dense A) (ν : Numbering A)
    (hT_pos : ∀ r ∈ T, (0 : ℝ) < r) (hT_zero : ∀ ε : ℝ, 0 < ε → ∃ r ∈ T, r < ε)
    (c : Numbering T) :
    (metricRadBallSubbasis ν c).CoversUniv :=
  (isBasis_metricRadBallSubbasis hA ν hT_pos hT_zero c).coversUniv

/-- Strict metric strong inclusion on `metricRadBallSubbasis ν c`:
`k₁ ≺ k₂ ↔ dist c₁ c₂ + r₁ < r₂`. -/
def metricRadBallStrongLt (ν : Numbering A) (c : Numbering T) (k₁ k₂ : ℕ) : Prop :=
  ∃ h₁ : k₁ ∈ (metricRadBallSubbasis ν c).dom,
    ∃ h₂ : k₂ ∈ (metricRadBallSubbasis ν c).dom,
      dist (metricRadBallCenter ν c k₁ h₁) (metricRadBallCenter ν c k₂ h₂) +
        metricRadBallRadius ν c k₁ h₁ < metricRadBallRadius ν c k₂ h₂

theorem metricRadBallStrongLt_def (ν : Numbering A) (c : Numbering T) (k₁ k₂ : ℕ) :
    metricRadBallStrongLt ν c k₁ k₂ =
      ∃ h₁ : k₁ ∈ (metricRadBallSubbasis ν c).dom,
        ∃ h₂ : k₂ ∈ (metricRadBallSubbasis ν c).dom,
          dist (metricRadBallCenter ν c k₁ h₁) (metricRadBallCenter ν c k₂ h₂) +
            metricRadBallRadius ν c k₁ h₁ < metricRadBallRadius ν c k₂ h₂ := by rfl

@[grind =]
theorem metricRadBallStrongLt_iff (ν : Numbering A) (c : Numbering T) {k₁ k₂ : ℕ} :
    metricRadBallStrongLt ν c k₁ k₂ ↔
      ∃ h₁ : k₁ ∈ (metricRadBallSubbasis ν c).dom,
        ∃ h₂ : k₂ ∈ (metricRadBallSubbasis ν c).dom,
          dist (metricRadBallCenter ν c k₁ h₁) (metricRadBallCenter ν c k₂ h₂) +
            metricRadBallRadius ν c k₁ h₁ < metricRadBallRadius ν c k₂ h₂ := Iff.rfl

theorem metricRadBallStrongLt_iff_of_dom (ν : Numbering A) (c : Numbering T) {k₁ k₂ : ℕ}
    (h₁ : k₁ ∈ (metricRadBallSubbasis ν c).dom)
    (h₂ : k₂ ∈ (metricRadBallSubbasis ν c).dom) :
    metricRadBallStrongLt ν c k₁ k₂ ↔
      dist (metricRadBallCenter ν c k₁ h₁) (metricRadBallCenter ν c k₂ h₂) +
        metricRadBallRadius ν c k₁ h₁ < metricRadBallRadius ν c k₂ h₂ :=
  ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨h₁, h₂, h⟩⟩

/-- `metricRadBallStrongLt ν c` is a strong inclusion relation for `metricRadBallSubbasis ν c`. -/
theorem isStrongInclusion_metricRadBallStrongLt (ν : Numbering A) (c : Numbering T) :
    (metricRadBallSubbasis ν c).IsStrongInclusion (metricRadBallStrongLt ν c) := by
  rw [NumberedSubbasis.isStrongInclusion_iff]
  refine ⟨fun k₁ k₂ k₃ h₁ h₂ h₃ h₁₂ h₂₃ ↦ ?_, fun k₁ k₂ h₁ h₂ h₁₂ x hx ↦ ?_⟩
  · rw [metricRadBallStrongLt_iff_of_dom ν c h₁ h₂] at h₁₂
    rw [metricRadBallStrongLt_iff_of_dom ν c h₂ h₃] at h₂₃
    rw [metricRadBallStrongLt_iff_of_dom ν c h₁ h₃]
    linarith [dist_triangle (metricRadBallCenter ν c k₁ h₁)
      (metricRadBallCenter ν c k₂ h₂) (metricRadBallCenter ν c k₃ h₃)]
  · rw [metricRadBallStrongLt_iff_of_dom ν c h₁ h₂] at h₁₂
    rw [setAt_metricRadBallSubbasis, Metric.mem_ball] at hx ⊢
    linarith [dist_triangle x (metricRadBallCenter ν c k₁ h₁) (metricRadBallCenter ν c k₂ h₂)]

/-- `metricRadBallStrongLt ν c` satisfies Spreen's strong basis property on
`metricRadBallSubbasis ν c`. -/
theorem isStrongBasis_metricRadBallStrongLt (hA : Dense A) (ν : Numbering A)
    (hT_pos : ∀ r ∈ T, (0 : ℝ) < r) (hT_zero : ∀ ε : ℝ, 0 < ε → ∃ r ∈ T, r < ε)
    (c : Numbering T) :
    (metricRadBallSubbasis ν c).IsStrongBasis (metricRadBallStrongLt ν c) := by
  rw [NumberedSubbasis.isStrongBasis_iff]
  intro k₁ k₂ h₁ h₂ x hx
  rw [Set.mem_inter_iff, setAt_metricRadBallSubbasis, setAt_metricRadBallSubbasis,
    Metric.mem_ball, Metric.mem_ball] at hx
  let δ := min (metricRadBallRadius ν c k₁ h₁ - dist x (metricRadBallCenter ν c k₁ h₁))
    (metricRadBallRadius ν c k₂ h₂ - dist x (metricRadBallCenter ν c k₂ h₂))
  have hδ : 0 < δ := lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
  obtain ⟨k, hk, hxk, hrad⟩ := exists_ball_near hA ν hT_pos hT_zero c x (half_pos hδ)
  have hxk_lt : dist x (metricRadBallCenter ν c k hk) < metricRadBallRadius ν c k hk := by
    rwa [setAt_metricRadBallSubbasis, Metric.mem_ball] at hxk
  refine ⟨k, hk, hxk, ?_, ?_⟩
  · rw [metricRadBallStrongLt_iff_of_dom ν c hk h₁]
    have hδ₁ : δ ≤ metricRadBallRadius ν c k₁ h₁ - dist x (metricRadBallCenter ν c k₁ h₁) :=
      min_le_left _ _
    linarith [dist_triangle (metricRadBallCenter ν c k hk) x (metricRadBallCenter ν c k₁ h₁),
      dist_comm (metricRadBallCenter ν c k hk) x]
  · rw [metricRadBallStrongLt_iff_of_dom ν c hk h₂]
    have hδ₂ : δ ≤ metricRadBallRadius ν c k₂ h₂ - dist x (metricRadBallCenter ν c k₂ h₂) :=
      min_le_right _ _
    linarith [dist_triangle (metricRadBallCenter ν c k hk) x (metricRadBallCenter ν c k₂ h₂),
      dist_comm (metricRadBallCenter ν c k hk) x]

/-- Every point of `X` has a strong neighborhood basis in `metricRadBallSubbasis ν c` under
`metricRadBallStrongLt ν c`. -/
theorem hasStrongNhdsBases_metricRadBallStrongLt (hA : Dense A) (ν : Numbering A)
    (hT_pos : ∀ r ∈ T, (0 : ℝ) < r) (hT_zero : ∀ ε : ℝ, 0 < ε → ∃ r ∈ T, r < ε)
    (c : Numbering T) :
    (metricRadBallSubbasis ν c).HasStrongNhdsBases (metricRadBallStrongLt ν c) :=
  (metricRadBallSubbasis ν c).hasStrongNhdsBases_of_isStrongBasis
    (isStrongBasis_metricRadBallStrongLt hA ν hT_pos hT_zero c)

/-- A family `B : Set ℕ` of indices forms a `metricRadBallStrongLt`-strong neighborhood basis of
`x` iff every `b ∈ B` indexes a ball containing `x` and `B` contains balls of arbitrarily small
radii. -/
theorem isStrongNhdsBasis_metricRadBallStrongLt_iff (hA : Dense A) (ν : Numbering A)
    (hT_pos : ∀ r ∈ T, (0 : ℝ) < r) (hT_zero : ∀ ε : ℝ, 0 < ε → ∃ r ∈ T, r < ε)
    (c : Numbering T) (x : X) (B : Set ℕ) :
    (metricRadBallSubbasis ν c).IsStrongNhdsBasis (metricRadBallStrongLt ν c) x B ↔
      ∃ hB : B ⊆ (metricRadBallSubbasis ν c).dom,
        (∀ (b : ℕ) (hb : b ∈ B), x ∈ (metricRadBallSubbasis ν c).setAt b (hB hb)) ∧
        (∀ ε : ℝ, 0 < ε → ∃ (b : ℕ) (hb : b ∈ B), metricRadBallRadius ν c b (hB hb) < ε) := by
  rw [(metricRadBallSubbasis ν c).isStrongNhdsBasis_iff]
  refine ⟨fun ⟨⟨hdom, hmem⟩, href⟩ ↦ ⟨hdom, hmem, fun ε hε ↦ ?_⟩,
    fun ⟨hdom, hmem, hsmall⟩ ↦ ⟨⟨hdom, hmem⟩, fun b₁ hb₁ hxb₁ ↦ ?_⟩⟩
  · obtain ⟨b₁, hb₁, hxb₁, hrad₁⟩ := exists_ball_near hA ν hT_pos hT_zero c x hε
    obtain ⟨b₂, hb₂, hlt⟩ := href b₁ hb₁ hxb₁
    obtain ⟨hb₂', _, hdist⟩ := (metricRadBallStrongLt_iff ν c).mp hlt
    have hnonneg : 0 ≤ dist (metricRadBallCenter ν c b₂ hb₂') (metricRadBallCenter ν c b₁ hb₁) :=
      dist_nonneg
    exact ⟨b₂, hb₂, by linarith⟩
  · rw [setAt_metricRadBallSubbasis, Metric.mem_ball] at hxb₁
    let ε := (metricRadBallRadius ν c b₁ hb₁ - dist x (metricRadBallCenter ν c b₁ hb₁)) / 2
    have hε : 0 < ε := half_pos (sub_pos.mpr hxb₁)
    obtain ⟨b₂, hb₂, hrad₂⟩ := hsmall ε hε
    have hxb₂ := hmem b₂ hb₂
    rw [setAt_metricRadBallSubbasis, Metric.mem_ball, dist_comm] at hxb₂
    have htri := dist_triangle (metricRadBallCenter ν c b₂ (hdom hb₂)) x
      (metricRadBallCenter ν c b₁ hb₁)
    refine ⟨b₂, hb₂, (metricRadBallStrongLt_iff_of_dom ν c (hdom hb₂) hb₁).mpr ?_⟩
    dsimp only [ε] at hrad₂
    linarith

end MetricRadBall

section MetricEquivTwo

variable {X : Type*} [MetricSpace X] {A₁ A₂ : Set X} {T₁ T₂ : Set ℝ}

private theorem list_min_margin {A : Set X} {T : Set ℝ}
    {ν : Numbering A} {c : Numbering T} (x : X) :
    ∀ (u : List ℕ) (hu : ∀ b ∈ u, b ∈ (metricRadBallSubbasis ν c).dom),
      u ≠ [] → (∀ (b : ℕ) (hb : b ∈ u), x ∈ (metricRadBallSubbasis ν c).setAt b (hu b hb)) →
      ∃ m : ℝ, 0 < m ∧ ∀ (b : ℕ) (hb : b ∈ u),
        m ≤ metricRadBallRadius ν c b (hu b hb) - dist x (metricRadBallCenter ν c b (hu b hb)) := by
  intro u
  induction u with
  | nil => intro _ hne _; exact absurd rfl hne
  | cons a l ih =>
    intro hu _ hmem
    have hxa : x ∈ (metricRadBallSubbasis ν c).setAt a (hu a List.mem_cons_self) :=
      hmem a List.mem_cons_self
    rw [setAt_metricRadBallSubbasis, Metric.mem_ball] at hxa
    have hma : 0 < metricRadBallRadius ν c a (hu a List.mem_cons_self) -
        dist x (metricRadBallCenter ν c a (hu a List.mem_cons_self)) := sub_pos.mpr hxa
    cases l with
    | nil =>
      refine ⟨_, hma, fun b hb ↦ ?_⟩
      rw [List.mem_singleton] at hb
      subst hb; exact le_rfl
    | cons a' l' =>
      let l := a' :: l'
      have hul : ∀ b ∈ l, b ∈ (metricRadBallSubbasis ν c).dom :=
        fun b hb ↦ hu b (List.mem_cons_of_mem a hb)
      have hmeml : ∀ (b : ℕ) (hb : b ∈ l), x ∈ (metricRadBallSubbasis ν c).setAt b (hul b hb) :=
        fun b hb ↦ hmem b (List.mem_cons_of_mem a hb)
      obtain ⟨m, hm_pos, hm_le⟩ := ih hul (List.cons_ne_nil a' l') hmeml
      refine ⟨min (metricRadBallRadius ν c a (hu a List.mem_cons_self) -
          dist x (metricRadBallCenter ν c a (hu a List.mem_cons_self))) m,
        lt_min hma hm_pos, fun b hb ↦ ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hm_le b hb')

/-- **Example 7.12 (`IsUniformlyRepCoarser`, `NoteRPZ.tex` L1701–1710)**: For two dense-ball
numbered bases `S₁ = metricRadBallSubbasis ν₁ c₁` and `S₂ = metricRadBallSubbasis ν₂ c₂` of
`(X, d)`, `(S₁, ≺₁)` is uniformly representation coarser than `(S₂, ≺₂)` iff there is a partial
computable `f : List ℕ →. List ℕ` producing oversets of finite intersections such that whenever a
finite intersection `listInter S₂ u` meets `B(x, δ)` and has a ball of radius `< δ`, `f u` outputs a
ball of radius `< ε`. -/
theorem isUniformlyRepCoarser_metricRadBallSubbasis_iff
    (hA₁ : Dense A₁) (ν₁ : Numbering A₁) (hT₁_pos : ∀ r ∈ T₁, (0 : ℝ) < r)
    (hT₁_zero : ∀ ε : ℝ, 0 < ε → ∃ r ∈ T₁, r < ε) (c₁ : Numbering T₁)
    (hA₂ : Dense A₂) (ν₂ : Numbering A₂) (hT₂_pos : ∀ r ∈ T₂, (0 : ℝ) < r)
    (hT₂_zero : ∀ ε : ℝ, 0 < ε → ∃ r ∈ T₂, r < ε) (c₂ : Numbering T₂) :
    IsUniformlyRepCoarser (metricRadBallSubbasis ν₁ c₁) (metricRadBallStrongLt ν₁ c₁)
        (metricRadBallSubbasis ν₂ c₂) (metricRadBallStrongLt ν₂ c₂) ↔
      ∃ f : List ℕ →. List ℕ, Partrec f ∧
        (∀ (u : List ℕ) (hu : ∀ b ∈ u, b ∈ (metricRadBallSubbasis ν₂ c₂).dom),
          (listInter (metricRadBallSubbasis ν₂ c₂) u hu).Nonempty →
          ∃ v ∈ f u, ∃ hv : ∀ d ∈ v, d ∈ (metricRadBallSubbasis ν₁ c₁).dom,
            listInter (metricRadBallSubbasis ν₂ c₂) u hu ⊆
              listInter (metricRadBallSubbasis ν₁ c₁) v hv) ∧
        (∀ (x : X) (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ (u : List ℕ) (hu : ∀ b ∈ u, b ∈ (metricRadBallSubbasis ν₂ c₂).dom),
            (listInter (metricRadBallSubbasis ν₂ c₂) u hu ∩ Metric.ball x δ).Nonempty →
            (∃ b ∈ u, ∃ hb : b ∈ (metricRadBallSubbasis ν₂ c₂).dom,
              metricRadBallRadius ν₂ c₂ b hb < δ) →
            ∃ v ∈ f u, ∃ d ∈ v, ∃ hd : d ∈ (metricRadBallSubbasis ν₁ c₁).dom,
              metricRadBallRadius ν₁ c₁ d hd < ε) := by
  let S₁ := metricRadBallSubbasis ν₁ c₁
  let S₂ := metricRadBallSubbasis ν₂ c₂
  let r₁ := metricRadBallStrongLt ν₁ c₁
  let r₂ := metricRadBallStrongLt ν₂ c₂
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨f, hf_part, hf_sub, hf_unif⟩ := isUniformlyRepCoarser_iff.mp h
    refine ⟨f, hf_part, hf_sub, fun x ε hε ↦ ?_⟩
    obtain ⟨d, hd, hxd, hrad_d⟩ := exists_ball_near hA₁ ν₁ hT₁_pos hT₁_zero c₁ x hε
    obtain ⟨u, hu, hxu, hu_ref⟩ := hf_unif x d hd hxd
    by_cases hu_nil : u = []
    · subst hu_nil
      refine ⟨1, zero_lt_one, fun u' hu' ⟨y, hy_inter, _⟩ _ ↦ ?_⟩
      obtain ⟨v, hfv, hrel⟩ := hu_ref u' hu' ⟨y, hy_inter⟩
        (listStrongRel_iff.mpr fun _ hb ↦ absurd hb List.not_mem_nil)
      obtain ⟨d', hd'_v, hd'd⟩ := listStrongRel_singleton_right.mp hrel
      obtain ⟨hd', _, hdist⟩ := (metricRadBallStrongLt_iff ν₁ c₁).mp hd'd
      have hnonneg : 0 ≤ dist (metricRadBallCenter ν₁ c₁ d' hd')
          (metricRadBallCenter ν₁ c₁ d hd) := dist_nonneg
      exact ⟨v, hfv, d', hd'_v, hd', by linarith⟩
    · have hxu' : ∀ (b : ℕ) (hb : b ∈ u), x ∈ S₂.setAt b (hu b hb) := mem_listInter_iff.mp hxu
      obtain ⟨m, hm_pos, hm_le⟩ := list_min_margin x u hu hu_nil hxu'
      refine ⟨m / 4, by positivity, fun u' hu' ⟨y, hy_inter, hy_ball⟩ ⟨b', hb'u', hb', hrad'⟩ ↦ ?_⟩
      have hy_b' : y ∈ S₂.setAt b' hb' := (mem_listInter_iff.mp hy_inter) b' hb'u'
      rw [setAt_metricRadBallSubbasis, Metric.mem_ball] at hy_b'
      rw [Metric.mem_ball] at hy_ball
      have hrel : ListStrongRel r₂ u' u := listStrongRel_iff.mpr fun b hb ↦ by
        refine ⟨b', hb'u', (metricRadBallStrongLt_iff_of_dom ν₂ c₂ hb' (hu b hb)).mpr ?_⟩
        have hmb := hm_le b hb
        have htri := dist_triangle (metricRadBallCenter ν₂ c₂ b' hb') y
          (metricRadBallCenter ν₂ c₂ b (hu b hb))
        have htri2 := dist_triangle y x (metricRadBallCenter ν₂ c₂ b (hu b hb))
        rw [dist_comm (metricRadBallCenter ν₂ c₂ b' hb') y] at htri
        linarith
      obtain ⟨v, hfv, hrel'⟩ := hu_ref u' hu' ⟨y, hy_inter⟩ hrel
      obtain ⟨d', hd'_v, hd'd⟩ := listStrongRel_singleton_right.mp hrel'
      obtain ⟨hd', _, hdist⟩ := (metricRadBallStrongLt_iff ν₁ c₁).mp hd'd
      have hnonneg : 0 ≤ dist (metricRadBallCenter ν₁ c₁ d' hd')
          (metricRadBallCenter ν₁ c₁ d hd) := dist_nonneg
      exact ⟨v, hfv, d', hd'_v, hd', by linarith⟩
  · obtain ⟨f, hf_part, hf_sub, hf_rad⟩ := h
    refine isUniformlyRepCoarser_iff.mpr ⟨f, hf_part, hf_sub, fun x d hd hxd ↦ ?_⟩
    rw [setAt_metricRadBallSubbasis, Metric.mem_ball] at hxd
    let ε := (metricRadBallRadius ν₁ c₁ d hd - dist x (metricRadBallCenter ν₁ c₁ d hd)) / 4
    have hε : 0 < ε := by dsimp only [ε]; linarith
    obtain ⟨δ, hδ, hrad⟩ := hf_rad x ε hε
    let δ' := min δ ε
    have hδ' : 0 < δ' := lt_min hδ hε
    obtain ⟨b₀, hb₀, hxb₀, hrad_b₀⟩ := exists_ball_near hA₂ ν₂ hT₂_pos hT₂_zero c₂ x (half_pos hδ')
    have hxb₀' : dist x (metricRadBallCenter ν₂ c₂ b₀ hb₀) < metricRadBallRadius ν₂ c₂ b₀ hb₀ := by
      rwa [setAt_metricRadBallSubbasis, Metric.mem_ball] at hxb₀
    have hu_dom : ∀ b ∈ ([b₀] : List ℕ), b ∈ S₂.dom := fun _ hb ↦ List.mem_singleton.mp hb ▸ hb₀
    refine ⟨[b₀], hu_dom, mem_listInter_iff.mpr fun b hb ↦ ?_, fun u' hu' ⟨y, hy_inter⟩ hrel ↦ ?_⟩
    · have hb_eq : b = b₀ := List.mem_singleton.mp hb
      subst hb_eq; exact hxb₀
    · obtain ⟨b', hb'u', hrb'⟩ := listStrongRel_singleton_right.mp hrel
      obtain ⟨hb', _, hdist_b'⟩ := (metricRadBallStrongLt_iff ν₂ c₂).mp hrb'
      have hy_b' :
          dist y (metricRadBallCenter ν₂ c₂ b' hb') < metricRadBallRadius ν₂ c₂ b' hb' := by
        have hm := (mem_listInter_iff.mp hy_inter) b' hb'u'
        rwa [setAt_metricRadBallSubbasis, Metric.mem_ball] at hm
      have hy_ball : y ∈ Metric.ball x δ := by
        rw [Metric.mem_ball]
        have htri1 := dist_triangle y (metricRadBallCenter ν₂ c₂ b' hb')
          (metricRadBallCenter ν₂ c₂ b₀ hb₀)
        have htri2 := dist_triangle y (metricRadBallCenter ν₂ c₂ b₀ hb₀) x
        have hδ'_le : δ' ≤ δ := min_le_left _ _
        linarith [dist_comm x (metricRadBallCenter ν₂ c₂ b₀ hb₀)]
      have hrad_b' : metricRadBallRadius ν₂ c₂ b' hb' < δ := by
        have hnonneg : 0 ≤ dist (metricRadBallCenter ν₂ c₂ b' hb')
            (metricRadBallCenter ν₂ c₂ b₀ hb₀) := dist_nonneg
        have hδ'_le : δ' ≤ δ := min_le_left _ _
        linarith
      obtain ⟨v, hfv, d', hd'_v, hd', hrad_d'⟩ :=
        hrad u' hu' ⟨y, hy_inter, hy_ball⟩ ⟨b', hb'u', hb', hrad_b'⟩
      obtain ⟨v₁, hfv₁, hv₁, hv₁_sub⟩ := hf_sub u' hu' ⟨y, hy_inter⟩
      rcases Part.mem_unique hfv hfv₁ with rfl
      have hy_d' : dist y (metricRadBallCenter ν₁ c₁ d' (hv₁ d' hd'_v)) <
          metricRadBallRadius ν₁ c₁ d' (hv₁ d' hd'_v) := by
        have hm := (mem_listInter_iff.mp (hv₁_sub hy_inter)) d' hd'_v
        rwa [setAt_metricRadBallSubbasis, Metric.mem_ball] at hm
      have hy_x : dist y x < ε := by
        have htri1 := dist_triangle y (metricRadBallCenter ν₂ c₂ b' hb')
          (metricRadBallCenter ν₂ c₂ b₀ hb₀)
        have htri2 := dist_triangle y (metricRadBallCenter ν₂ c₂ b₀ hb₀) x
        have hδ'_le : δ' ≤ ε := min_le_right _ _
        linarith [dist_comm x (metricRadBallCenter ν₂ c₂ b₀ hb₀)]
      refine ⟨v, hfv, listStrongRel_singleton_right.mpr
        ⟨d', hd'_v, (metricRadBallStrongLt_iff_of_dom ν₁ c₁ hd' hd).mpr ?_⟩⟩
      have hc_eq : metricRadBallCenter ν₁ c₁ d' (hv₁ d' hd'_v) =
          metricRadBallCenter ν₁ c₁ d' hd' := rfl
      have hr_eq : metricRadBallRadius ν₁ c₁ d' (hv₁ d' hd'_v) =
          metricRadBallRadius ν₁ c₁ d' hd' := rfl
      rw [hc_eq, hr_eq] at hy_d'
      have htri1 := dist_triangle (metricRadBallCenter ν₁ c₁ d' hd') y
        (metricRadBallCenter ν₁ c₁ d hd)
      have htri2 := dist_triangle y x (metricRadBallCenter ν₁ c₁ d hd)
      rw [dist_comm (metricRadBallCenter ν₁ c₁ d' hd') y] at htri1
      dsimp only [ε] at hrad_d' hy_x
      linarith

/-- **Example 7.12 (`IsUniformlyRepEquiv`, `NoteRPZ.tex` L1701–1710)**. -/
theorem isUniformlyRepEquiv_metricRadBallSubbasis_iff
    (hA₁ : Dense A₁) (ν₁ : Numbering A₁) (hT₁_pos : ∀ r ∈ T₁, (0 : ℝ) < r)
    (hT₁_zero : ∀ ε : ℝ, 0 < ε → ∃ r ∈ T₁, r < ε) (c₁ : Numbering T₁)
    (hA₂ : Dense A₂) (ν₂ : Numbering A₂) (hT₂_pos : ∀ r ∈ T₂, (0 : ℝ) < r)
    (hT₂_zero : ∀ ε : ℝ, 0 < ε → ∃ r ∈ T₂, r < ε) (c₂ : Numbering T₂) :
    IsUniformlyRepEquiv (metricRadBallSubbasis ν₁ c₁) (metricRadBallStrongLt ν₁ c₁)
        (metricRadBallSubbasis ν₂ c₂) (metricRadBallStrongLt ν₂ c₂) ↔
      (∃ f : List ℕ →. List ℕ, Partrec f ∧
        (∀ (u : List ℕ) (hu : ∀ b ∈ u, b ∈ (metricRadBallSubbasis ν₂ c₂).dom),
          (listInter (metricRadBallSubbasis ν₂ c₂) u hu).Nonempty →
          ∃ v ∈ f u, ∃ hv : ∀ d ∈ v, d ∈ (metricRadBallSubbasis ν₁ c₁).dom,
            listInter (metricRadBallSubbasis ν₂ c₂) u hu ⊆
              listInter (metricRadBallSubbasis ν₁ c₁) v hv) ∧
        (∀ (x : X) (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ (u : List ℕ) (hu : ∀ b ∈ u, b ∈ (metricRadBallSubbasis ν₂ c₂).dom),
            (listInter (metricRadBallSubbasis ν₂ c₂) u hu ∩ Metric.ball x δ).Nonempty →
            (∃ b ∈ u, ∃ hb : b ∈ (metricRadBallSubbasis ν₂ c₂).dom,
              metricRadBallRadius ν₂ c₂ b hb < δ) →
            ∃ v ∈ f u, ∃ d ∈ v, ∃ hd : d ∈ (metricRadBallSubbasis ν₁ c₁).dom,
              metricRadBallRadius ν₁ c₁ d hd < ε)) ∧
      (∃ g : List ℕ →. List ℕ, Partrec g ∧
        (∀ (u : List ℕ) (hu : ∀ b ∈ u, b ∈ (metricRadBallSubbasis ν₁ c₁).dom),
          (listInter (metricRadBallSubbasis ν₁ c₁) u hu).Nonempty →
          ∃ v ∈ g u, ∃ hv : ∀ d ∈ v, d ∈ (metricRadBallSubbasis ν₂ c₂).dom,
            listInter (metricRadBallSubbasis ν₁ c₁) u hu ⊆
              listInter (metricRadBallSubbasis ν₂ c₂) v hv) ∧
        (∀ (x : X) (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ (u : List ℕ) (hu : ∀ b ∈ u, b ∈ (metricRadBallSubbasis ν₁ c₁).dom),
            (listInter (metricRadBallSubbasis ν₁ c₁) u hu ∩ Metric.ball x δ).Nonempty →
            (∃ b ∈ u, ∃ hb : b ∈ (metricRadBallSubbasis ν₁ c₁).dom,
              metricRadBallRadius ν₁ c₁ b hb < δ) →
            ∃ v ∈ g u, ∃ d ∈ v, ∃ hd : d ∈ (metricRadBallSubbasis ν₂ c₂).dom,
              metricRadBallRadius ν₂ c₂ d hd < ε)) := by
  rw [isUniformlyRepEquiv_iff,
    isUniformlyRepCoarser_metricRadBallSubbasis_iff hA₁ ν₁ hT₁_pos hT₁_zero c₁
      hA₂ ν₂ hT₂_pos hT₂_zero c₂,
    isUniformlyRepCoarser_metricRadBallSubbasis_iff hA₂ ν₂ hT₂_pos hT₂_zero c₂
      hA₁ ν₁ hT₁_pos hT₁_zero c₁]

/-- **Example 7.12 (`IsRepCoarser`, `NoteRPZ.tex` L1711–1716)**: `(S₁, ≺₁)` is representation
coarser than `(S₂, ≺₂)` iff there is a partial computable `f : List ℕ →. List ℕ` producing oversets
of finite intersections such that along every sequence `(bᵢ)` of `S₂`-balls containing `x` of
arbitrarily small radii, `f (b₀, ..., bₙ₋₁)` eventually contains a ball of radius `< ε`. -/
theorem isRepCoarser_metricRadBallSubbasis_iff
    (hA₁ : Dense A₁) (ν₁ : Numbering A₁) (hT₁_pos : ∀ r ∈ T₁, (0 : ℝ) < r)
    (hT₁_zero : ∀ ε : ℝ, 0 < ε → ∃ r ∈ T₁, r < ε) (c₁ : Numbering T₁)
    (hA₂ : Dense A₂) (ν₂ : Numbering A₂) (hT₂_pos : ∀ r ∈ T₂, (0 : ℝ) < r)
    (hT₂_zero : ∀ ε : ℝ, 0 < ε → ∃ r ∈ T₂, r < ε) (c₂ : Numbering T₂) :
    IsRepCoarser (metricRadBallSubbasis ν₁ c₁) (metricRadBallStrongLt ν₁ c₁)
        (metricRadBallSubbasis ν₂ c₂) (metricRadBallStrongLt ν₂ c₂) ↔
      ∃ f : List ℕ →. List ℕ, Partrec f ∧
        (∀ (u : List ℕ) (hu : ∀ b ∈ u, b ∈ (metricRadBallSubbasis ν₂ c₂).dom),
          (listInter (metricRadBallSubbasis ν₂ c₂) u hu).Nonempty →
          ∃ v ∈ f u, ∃ hv : ∀ d ∈ v, d ∈ (metricRadBallSubbasis ν₁ c₁).dom,
            listInter (metricRadBallSubbasis ν₂ c₂) u hu ⊆
              listInter (metricRadBallSubbasis ν₁ c₁) v hv) ∧
        (∀ (x : X) (b : ℕ → ℕ) (hb_dom : ∀ i : ℕ, b i ∈ (metricRadBallSubbasis ν₂ c₂).dom),
          (∀ i : ℕ, x ∈ (metricRadBallSubbasis ν₂ c₂).setAt (b i) (hb_dom i)) →
          (∀ ε : ℝ, 0 < ε → ∃ i : ℕ, metricRadBallRadius ν₂ c₂ (b i) (hb_dom i) < ε) →
          ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ n ≥ k,
            ∃ v ∈ f (prefixWord b n), ∃ d ∈ v, ∃ hd : d ∈ (metricRadBallSubbasis ν₁ c₁).dom,
              metricRadBallRadius ν₁ c₁ d hd < ε) := by
  let S₁ := metricRadBallSubbasis ν₁ c₁
  let S₂ := metricRadBallSubbasis ν₂ c₂
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨f, hf_part, hf_sub, hf_nhds⟩ := isRepCoarser_iff.mp h
    refine ⟨f, hf_part, hf_sub, fun x b hb_dom hxb hsmall ε hε ↦ ?_⟩
    obtain ⟨d, hd, hxd, hrad_d⟩ := exists_ball_near hA₁ ν₁ hT₁_pos hT₁_zero c₁ x hε
    have hb_nhds : S₂.IsStrongNhdsBasis (metricRadBallStrongLt ν₂ c₂) x (Set.range b) := by
      rw [isStrongNhdsBasis_metricRadBallStrongLt_iff hA₂ ν₂ hT₂_pos hT₂_zero c₂ x (Set.range b)]
      refine ⟨?_, ?_, ?_⟩
      · rintro _ ⟨i, rfl⟩; exact hb_dom i
      · rintro _ ⟨i, rfl⟩; exact hxb i
      · intro ε' hε'
        obtain ⟨i, hi⟩ := hsmall ε' hε'
        exact ⟨b i, ⟨i, rfl⟩, hi⟩
    obtain ⟨k, hk⟩ := hf_nhds x d hd hxd b hb_nhds
    refine ⟨k, fun n hn ↦ ?_⟩
    obtain ⟨v, hfv, hrel⟩ := hk n hn
    obtain ⟨d', hd'_v, hd'd⟩ := listStrongRel_singleton_right.mp hrel
    obtain ⟨hd', _, hdist⟩ := (metricRadBallStrongLt_iff ν₁ c₁).mp hd'd
    have hnonneg : 0 ≤ dist (metricRadBallCenter ν₁ c₁ d' hd')
        (metricRadBallCenter ν₁ c₁ d hd) := dist_nonneg
    exact ⟨v, hfv, d', hd'_v, hd', by linarith⟩
  · obtain ⟨f, hf_part, hf_sub, hf_seq⟩ := h
    refine isRepCoarser_iff.mpr ⟨f, hf_part, hf_sub, fun x d hd hxd b hb_nhds ↦ ?_⟩
    rw [isStrongNhdsBasis_metricRadBallStrongLt_iff hA₂ ν₂ hT₂_pos hT₂_zero c₂ x (Set.range b)]
      at hb_nhds
    obtain ⟨hB_dom, hB_mem, hB_small⟩ := hb_nhds
    have hb_dom : ∀ i : ℕ, b i ∈ S₂.dom := fun i ↦ hB_dom (Set.mem_range_self i)
    have hxb : ∀ i : ℕ, x ∈ S₂.setAt (b i) (hb_dom i) := fun i ↦ hB_mem (b i) (Set.mem_range_self i)
    have hsmall : ∀ ε' : ℝ, 0 < ε' → ∃ i : ℕ, metricRadBallRadius ν₂ c₂ (b i) (hb_dom i) < ε' :=
      fun ε' hε' ↦ by
        obtain ⟨b', ⟨i, rfl⟩, hrad'⟩ := hB_small ε' hε'
        exact ⟨i, hrad'⟩
    rw [setAt_metricRadBallSubbasis, Metric.mem_ball] at hxd
    let ε := (metricRadBallRadius ν₁ c₁ d hd - dist x (metricRadBallCenter ν₁ c₁ d hd)) / 2
    have hε : 0 < ε := half_pos (sub_pos.mpr hxd)
    obtain ⟨k, hk⟩ := hf_seq x b hb_dom hxb hsmall ε hε
    refine ⟨k, fun n hn ↦ ?_⟩
    obtain ⟨v, hfv, d', hd'_v, hd', hrad_d'⟩ := hk n hn
    have hu_dom : ∀ a ∈ prefixWord b n, a ∈ S₂.dom := fun a ha ↦ by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      rw [getElem_prefixWord b n j hj]
      exact hb_dom j
    have hx_inter : x ∈ listInter S₂ (prefixWord b n) hu_dom := mem_listInter_iff.mpr fun a ha ↦ by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      exact setAt_eq_of_eq S₂ (getElem_prefixWord b n j hj).symm _ _ ▸ hxb j
    obtain ⟨v₁, hfv₁, hv₁, hv₁_sub⟩ := hf_sub (prefixWord b n) hu_dom ⟨x, hx_inter⟩
    rcases Part.mem_unique hfv hfv₁ with rfl
    have hx_d' : dist x (metricRadBallCenter ν₁ c₁ d' hd') < metricRadBallRadius ν₁ c₁ d' hd' := by
      have hm := (mem_listInter_iff.mp (hv₁_sub hx_inter)) d' hd'_v
      rwa [setAt_metricRadBallSubbasis, Metric.mem_ball] at hm
    refine ⟨v, hfv, listStrongRel_singleton_right.mpr
      ⟨d', hd'_v, (metricRadBallStrongLt_iff_of_dom ν₁ c₁ hd' hd).mpr ?_⟩⟩
    have htri := dist_triangle (metricRadBallCenter ν₁ c₁ d' hd') x
      (metricRadBallCenter ν₁ c₁ d hd)
    rw [dist_comm (metricRadBallCenter ν₁ c₁ d' hd') x] at htri
    dsimp only [ε] at hrad_d'
    linarith

/-- **Example 7.12 (`IsRepEquiv` and `ComputablyEquiv` of `rhoStrong`,
`NoteRPZ.tex` L1711–1716)**. -/
theorem computablyEquiv_rhoStrong_metricRadBallSubbasis_iff
    (hA₁ : Dense A₁) (ν₁ : Numbering A₁) (hT₁_pos : ∀ r ∈ T₁, (0 : ℝ) < r)
    (hT₁_zero : ∀ ε : ℝ, 0 < ε → ∃ r ∈ T₁, r < ε) (c₁ : Numbering T₁)
    (hA₂ : Dense A₂) (ν₂ : Numbering A₂) (hT₂_pos : ∀ r ∈ T₂, (0 : ℝ) < r)
    (hT₂_zero : ∀ ε : ℝ, 0 < ε → ∃ r ∈ T₂, r < ε) (c₂ : Numbering T₂) :
    ComputablyEquiv
        ((metricRadBallSubbasis ν₁ c₁).rhoStrong (metricRadBallStrongLt ν₁ c₁)
          (coversUniv_metricRadBallSubbasis hA₁ ν₁ hT₁_pos hT₁_zero c₁)
          (hasStrongNhdsBases_metricRadBallStrongLt hA₁ ν₁ hT₁_pos hT₁_zero c₁))
        ((metricRadBallSubbasis ν₂ c₂).rhoStrong (metricRadBallStrongLt ν₂ c₂)
          (coversUniv_metricRadBallSubbasis hA₂ ν₂ hT₂_pos hT₂_zero c₂)
          (hasStrongNhdsBases_metricRadBallStrongLt hA₂ ν₂ hT₂_pos hT₂_zero c₂)) ↔
      (∃ f : List ℕ →. List ℕ, Partrec f ∧
        (∀ (u : List ℕ) (hu : ∀ b ∈ u, b ∈ (metricRadBallSubbasis ν₂ c₂).dom),
          (listInter (metricRadBallSubbasis ν₂ c₂) u hu).Nonempty →
          ∃ v ∈ f u, ∃ hv : ∀ d ∈ v, d ∈ (metricRadBallSubbasis ν₁ c₁).dom,
            listInter (metricRadBallSubbasis ν₂ c₂) u hu ⊆
              listInter (metricRadBallSubbasis ν₁ c₁) v hv) ∧
        (∀ (x : X) (b : ℕ → ℕ) (hb_dom : ∀ i : ℕ, b i ∈ (metricRadBallSubbasis ν₂ c₂).dom),
          (∀ i : ℕ, x ∈ (metricRadBallSubbasis ν₂ c₂).setAt (b i) (hb_dom i)) →
          (∀ ε : ℝ, 0 < ε → ∃ i : ℕ, metricRadBallRadius ν₂ c₂ (b i) (hb_dom i) < ε) →
          ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ n ≥ k,
            ∃ v ∈ f (prefixWord b n), ∃ d ∈ v, ∃ hd : d ∈ (metricRadBallSubbasis ν₁ c₁).dom,
              metricRadBallRadius ν₁ c₁ d hd < ε)) ∧
      (∃ g : List ℕ →. List ℕ, Partrec g ∧
        (∀ (u : List ℕ) (hu : ∀ b ∈ u, b ∈ (metricRadBallSubbasis ν₁ c₁).dom),
          (listInter (metricRadBallSubbasis ν₁ c₁) u hu).Nonempty →
          ∃ v ∈ g u, ∃ hv : ∀ d ∈ v, d ∈ (metricRadBallSubbasis ν₂ c₂).dom,
            listInter (metricRadBallSubbasis ν₁ c₁) u hu ⊆
              listInter (metricRadBallSubbasis ν₂ c₂) v hv) ∧
        (∀ (x : X) (b : ℕ → ℕ) (hb_dom : ∀ i : ℕ, b i ∈ (metricRadBallSubbasis ν₁ c₁).dom),
          (∀ i : ℕ, x ∈ (metricRadBallSubbasis ν₁ c₁).setAt (b i) (hb_dom i)) →
          (∀ ε : ℝ, 0 < ε → ∃ i : ℕ, metricRadBallRadius ν₁ c₁ (b i) (hb_dom i) < ε) →
          ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ n ≥ k,
            ∃ v ∈ g (prefixWord b n), ∃ d ∈ v, ∃ hd : d ∈ (metricRadBallSubbasis ν₂ c₂).dom,
              metricRadBallRadius ν₂ c₂ d hd < ε)) := by
  rw [computablyEquiv_rhoStrong_iff_isRepEquiv, isRepEquiv_iff,
    isRepCoarser_metricRadBallSubbasis_iff hA₁ ν₁ hT₁_pos hT₁_zero c₁
      hA₂ ν₂ hT₂_pos hT₂_zero c₂,
    isRepCoarser_metricRadBallSubbasis_iff hA₂ ν₂ hT₂_pos hT₂_zero c₂
      hA₁ ν₁ hT₁_pos hT₁_zero c₁]

end MetricEquivTwo

/-! ## Non-vacuity witness on `ℝ` for Example 7.12 (`ℚ` centers, `1/(m+1)` vs. `2^(-m)` radii) -/

/-- Total numbering of `ℚ ⊆ ℝ` via `Denumerable ℚ`. -/
def realRatDenseNumbering : Numbering (Set.range ((↑) : ℚ → ℝ)) where
  toPFun n := Part.some ⟨(Denumerable.ofNat ℚ n : ℝ), Set.mem_range_self _⟩
  surjective := by
    rintro ⟨_, q, rfl⟩
    refine ⟨@Encodable.encode ℚ Rat.instDenumerable.toEncodable q,
      Part.mem_some_iff.mpr (Subtype.ext ?_)⟩
    dsimp only
    rw [Denumerable.ofNat_encode]

private theorem mem_dom_realRat (n : ℕ) : n ∈ realRatDenseNumbering.dom :=
  realRatDenseNumbering.mem_dom_iff.mpr trivial

private theorem eval_realRat (n : ℕ) (hn : n ∈ realRatDenseNumbering.dom) :
    (realRatDenseNumbering.eval n hn).1 = (Denumerable.ofNat ℚ n : ℝ) :=
  congrArg Subtype.val (Part.mem_some_iff.mp (realRatDenseNumbering.eval_mem hn))

/-- Positive radius set `{1 / (m + 1) | m : ℕ} ⊆ ℝ`. -/
noncomputable def invSuccRadSet : Set ℝ := Set.range fun m : ℕ ↦ 1 / ((m : ℝ) + 1)

/-- Total numbering of `invSuccRadSet`. -/
noncomputable def invSuccRadNumbering : Numbering invSuccRadSet where
  toPFun m := Part.some ⟨1 / ((m : ℝ) + 1), Set.mem_range_self m⟩
  surjective := by
    rintro ⟨_, m, rfl⟩
    exact ⟨m, Part.mem_some _⟩

private theorem mem_dom_invSucc (n : ℕ) : n ∈ invSuccRadNumbering.dom :=
  invSuccRadNumbering.mem_dom_iff.mpr trivial

private theorem eval_invSucc (m : ℕ) (hm : m ∈ invSuccRadNumbering.dom) :
    (invSuccRadNumbering.eval m hm).1 = 1 / ((m : ℝ) + 1) :=
  congrArg Subtype.val (Part.mem_some_iff.mp (invSuccRadNumbering.eval_mem hm))

theorem invSuccRadSet_pos : ∀ r ∈ invSuccRadSet, (0 : ℝ) < r := by
  rintro _ ⟨m, rfl⟩; positivity

theorem invSuccRadSet_zero : ∀ ε : ℝ, 0 < ε → ∃ r ∈ invSuccRadSet, r < ε := by
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  exact ⟨1 / ((m : ℝ) + 1), Set.mem_range_self m, hm⟩

/-- Positive radius set `{2 ^ (-m) | m : ℕ} ⊆ ℝ`. -/
noncomputable def pow2NegRadSet : Set ℝ := Set.range fun m : ℕ ↦ (2 : ℝ) ^ (-(m : ℤ))

/-- Total numbering of `pow2NegRadSet`. -/
noncomputable def pow2NegRadNumbering : Numbering pow2NegRadSet where
  toPFun m := Part.some ⟨(2 : ℝ) ^ (-(m : ℤ)), Set.mem_range_self m⟩
  surjective := by
    rintro ⟨_, m, rfl⟩
    exact ⟨m, Part.mem_some _⟩

private theorem mem_dom_pow2Neg (n : ℕ) : n ∈ pow2NegRadNumbering.dom :=
  pow2NegRadNumbering.mem_dom_iff.mpr trivial

private theorem eval_pow2Neg (m : ℕ) (hm : m ∈ pow2NegRadNumbering.dom) :
    (pow2NegRadNumbering.eval m hm).1 = (2 : ℝ) ^ (-(m : ℤ)) :=
  congrArg Subtype.val (Part.mem_some_iff.mp (pow2NegRadNumbering.eval_mem hm))

theorem pow2NegRadSet_pos : ∀ r ∈ pow2NegRadSet, (0 : ℝ) < r := by
  rintro _ ⟨m, rfl⟩
  exact zpow_pos (by norm_num : (0 : ℝ) < 2) _

theorem pow2NegRadSet_zero : ∀ ε : ℝ, 0 < ε → ∃ r ∈ pow2NegRadSet, r < ε := by
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  refine ⟨(2 : ℝ) ^ (-(m : ℤ)), Set.mem_range_self m, ?_⟩
  have hle : (2 : ℝ) ^ (-(m : ℤ)) ≤ 1 / ((m : ℝ) + 1) := by
    rw [zpow_neg, zpow_natCast, one_div]
    refine inv_anti₀ (by positivity) ?_
    norm_cast
    exact Nat.lt_two_pow_self
  exact hle.trans_lt hm

private def pow2Nat : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 * pow2Nat k

private theorem pow2Nat_eq (k : ℕ) : pow2Nat k = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow2Nat, ih, pow_succ']

private theorem computable_pow2Nat : Computable pow2Nat := by
  have hstep : Computable₂ fun (_ : ℕ) (p : ℕ × ℕ) ↦ 2 * p.2 :=
    Computable₂.mk <| Primrec.nat_mul.to_comp.comp
      (Computable.const 2) (Computable.snd.comp Computable.snd)
  have hrec : Computable fun k : ℕ ↦
      Nat.rec (motive := fun _ ↦ ℕ) (1 : ℕ) (fun _ ih ↦ 2 * ih) k :=
    Computable.nat_rec Computable.id (Computable.const 1) hstep
  refine hrec.of_eq fun k ↦ ?_
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [pow2Nat]
    change 2 * Nat.rec (motive := fun _ ↦ ℕ) (1 : ℕ) (fun _ ih ↦ 2 * ih) k = 2 * pow2Nat k
    exact congrArg (2 * ·) ih

private def log2Aux (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if pow2Nat (k + 1) ≤ m + 1 then k + 1 else log2Aux m k

private theorem log2Aux_bounds (m N : ℕ) :
    2 ^ (log2Aux m N) ≤ m + 1 ∧ (m + 1 < 2 ^ (N + 1) → m + 1 < 2 ^ (log2Aux m N + 1)) := by
  induction N with
  | zero =>
    dsimp only [log2Aux]
    exact ⟨by simp, fun h ↦ h⟩
  | succ k ih =>
    dsimp only [log2Aux]
    rw [pow2Nat_eq]
    by_cases hle : 2 ^ (k + 1) ≤ m + 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]
      exact ⟨hle, fun h ↦ h⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hle)]
      have hlt : m + 1 < 2 ^ (k + 1) := not_le.mp hle
      exact ⟨ih.1, fun _ ↦ ih.2 hlt⟩

private def approxLog2 (m : ℕ) : ℕ := log2Aux m (m + 1)

private theorem approxLog2_spec (m : ℕ) :
    2 ^ approxLog2 m ≤ m + 1 ∧ m + 1 < 2 ^ (approxLog2 m + 1) := by
  have hb := log2Aux_bounds m (m + 1)
  have hlt : m + 1 < 2 ^ ((m + 1) + 1) :=
    lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _))
  exact ⟨hb.1, hb.2 hlt⟩

private theorem computable_approxLog2 : Computable approxLog2 := by
  have hstep : Computable₂ fun (m : ℕ) (p : ℕ × ℕ) ↦
      if pow2Nat (p.1 + 1) ≤ m + 1 then p.1 + 1 else p.2 := by
    have hpow : Computable fun q : ℕ × (ℕ × ℕ) ↦ pow2Nat (q.2.1 + 1) :=
      computable_pow2Nat.comp (Computable.succ.comp (Computable.fst.comp Computable.snd))
    have hm1 : Computable fun q : ℕ × (ℕ × ℕ) ↦ q.1 + 1 :=
      Computable.succ.comp Computable.fst
    have hcond : Computable fun q : ℕ × (ℕ × ℕ) ↦ decide (pow2Nat (q.2.1 + 1) ≤ q.1 + 1) :=
      (Primrec.nat_le.decide.to_comp.comp hpow hm1).of_eq fun _ ↦ rfl
    have htrue : Computable fun q : ℕ × (ℕ × ℕ) ↦ q.2.1 + 1 :=
      Computable.succ.comp (Computable.fst.comp Computable.snd)
    have hfalse : Computable fun q : ℕ × (ℕ × ℕ) ↦ q.2.2 :=
      Computable.snd.comp Computable.snd
    exact Computable₂.mk <| (Computable.cond hcond htrue hfalse).of_eq fun q ↦ by
      by_cases h : pow2Nat (q.2.1 + 1) ≤ q.1 + 1 <;> simp [h]
  have hrec : Computable fun m : ℕ ↦
      Nat.rec (motive := fun _ ↦ ℕ) 0
        (fun k ih ↦ if pow2Nat (k + 1) ≤ m + 1 then k + 1 else ih) (m + 1) :=
    Computable.nat_rec Computable.succ (Computable.const 0) hstep
  refine hrec.of_eq fun m ↦ ?_
  dsimp only [approxLog2]
  have haux : ∀ N : ℕ,
      Nat.rec (motive := fun _ ↦ ℕ) 0
        (fun k ih ↦ if pow2Nat (k + 1) ≤ m + 1 then k + 1 else ih) N = log2Aux m N := by
    intro N
    induction N with
    | zero => rfl
    | succ k ih =>
      dsimp only [log2Aux]
      rw [ih]
  exact haux (m + 1)

/-- Non-vacuity witness on `ℝ` for Example 7.12: dense rational centers with `1/(m+1)` radii and
with `2^(-m)` radii satisfy `IsUniformlyRepEquiv`, `IsRepEquiv`, and `ComputablyEquiv` of
`rhoStrong`. -/
theorem isUniformlyRepEquiv_realInv_realPow2 :
    let S₁ := metricRadBallSubbasis realRatDenseNumbering invSuccRadNumbering
    let r₁ := metricRadBallStrongLt realRatDenseNumbering invSuccRadNumbering
    let S₂ := metricRadBallSubbasis realRatDenseNumbering pow2NegRadNumbering
    let r₂ := metricRadBallStrongLt realRatDenseNumbering pow2NegRadNumbering
    IsUniformlyRepEquiv S₁ r₁ S₂ r₂ ∧ IsRepEquiv S₁ r₁ S₂ r₂ ∧
      ComputablyEquiv
        (S₁.rhoStrong r₁
          (coversUniv_metricRadBallSubbasis Rat.denseRange_cast realRatDenseNumbering
            invSuccRadSet_pos invSuccRadSet_zero invSuccRadNumbering)
          (hasStrongNhdsBases_metricRadBallStrongLt Rat.denseRange_cast realRatDenseNumbering
            invSuccRadSet_pos invSuccRadSet_zero invSuccRadNumbering))
        (S₂.rhoStrong r₂
          (coversUniv_metricRadBallSubbasis Rat.denseRange_cast realRatDenseNumbering
            pow2NegRadSet_pos pow2NegRadSet_zero pow2NegRadNumbering)
          (hasStrongNhdsBases_metricRadBallStrongLt Rat.denseRange_cast realRatDenseNumbering
            pow2NegRadSet_pos pow2NegRadSet_zero pow2NegRadNumbering)) := by
  let S₁ := metricRadBallSubbasis realRatDenseNumbering invSuccRadNumbering
  let r₁ := metricRadBallStrongLt realRatDenseNumbering invSuccRadNumbering
  let S₂ := metricRadBallSubbasis realRatDenseNumbering pow2NegRadNumbering
  let r₂ := metricRadBallStrongLt realRatDenseNumbering pow2NegRadNumbering
  have h₁₂ : IsUniformlyRepCoarser S₁ r₁ S₂ r₂ := by
    let mapIdx : ℕ → ℕ := fun k ↦ Nat.pair k.unpair.1 (pow2Nat k.unpair.2 - 1)
    have hmap_comp : Computable mapIdx :=
      Primrec₂.natPair.to_comp.comp (Computable.fst.comp Computable.unpair)
        (Computable.pred.comp (computable_pow2Nat.comp (Computable.snd.comp Computable.unpair)))
    let f : List ℕ →. List ℕ := fun u ↦ Part.some (u.map mapIdx)
    have hf_part : Partrec f :=
      (Computable.list_map Computable.id (hmap_comp.comp Computable.snd).to₂).partrec
    refine (isUniformlyRepCoarser_metricRadBallSubbasis_iff Rat.denseRange_cast
      realRatDenseNumbering invSuccRadSet_pos invSuccRadSet_zero invSuccRadNumbering
      Rat.denseRange_cast realRatDenseNumbering pow2NegRadSet_pos pow2NegRadSet_zero
      pow2NegRadNumbering).mpr ⟨f, hf_part, fun u hu _ ↦ ?_, fun x ε hε ↦ ?_⟩
    · have hv_dom : ∀ d ∈ u.map mapIdx, d ∈ S₁.dom := fun d hd ↦ by
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hd
        exact (pair_mem_dom_metricRadBallSubbasis_iff _ _).mpr
          ⟨mem_dom_realRat _, mem_dom_invSucc _⟩
      refine ⟨u.map mapIdx, Part.mem_some _, hv_dom, fun y hy ↦ mem_listInter_iff.mpr fun d hd ↦ ?_⟩
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hd
      have hyb := (mem_listInter_iff.mp hy) b hb
      rw [setAt_metricRadBallSubbasis, Metric.mem_ball] at hyb
      rw [setAt_metricRadBallSubbasis, Metric.mem_ball]
      have hpos : 1 ≤ pow2Nat b.unpair.2 := by rw [pow2Nat_eq]; exact Nat.one_le_two_pow
      have hc : metricRadBallCenter realRatDenseNumbering invSuccRadNumbering (mapIdx b)
          (hv_dom _ hd) = metricRadBallCenter realRatDenseNumbering pow2NegRadNumbering b
          (hu b hb) := by
        dsimp only [metricRadBallCenter, mapIdx]
        rw [eval_realRat, eval_realRat, Nat.unpair_pair]
      have hr : metricRadBallRadius realRatDenseNumbering invSuccRadNumbering (mapIdx b)
          (hv_dom _ hd) = metricRadBallRadius realRatDenseNumbering pow2NegRadNumbering b
          (hu b hb) := by
        dsimp only [metricRadBallRadius, mapIdx]
        rw [eval_invSucc, eval_pow2Neg, Nat.unpair_pair, zpow_neg, zpow_natCast, one_div]
        congr 1
        have heq : (pow2Nat b.unpair.2 - 1) + 1 = 2 ^ b.unpair.2 :=
          (Nat.sub_add_cancel hpos).trans (pow2Nat_eq b.unpair.2)
        calc (((pow2Nat b.unpair.2 - 1 : ℕ) : ℝ) + 1)
            = ((pow2Nat b.unpair.2 - 1 + 1 : ℕ) : ℝ) := by norm_cast
          _ = ((2 ^ b.unpair.2 : ℕ) : ℝ) := by exact_mod_cast heq
          _ = (2 : ℝ) ^ b.unpair.2 := by push_cast; rfl
      rwa [hc, hr]
    · refine ⟨ε, hε, fun u hu _ ⟨b, hbu, hb, hrad⟩ ↦ ?_⟩
      have hd1 : mapIdx b ∈ S₁.dom := (pair_mem_dom_metricRadBallSubbasis_iff _ _).mpr
        ⟨mem_dom_realRat _, mem_dom_invSucc _⟩
      have hpos : 1 ≤ pow2Nat b.unpair.2 := by rw [pow2Nat_eq]; exact Nat.one_le_two_pow
      have hr : metricRadBallRadius realRatDenseNumbering invSuccRadNumbering (mapIdx b) hd1 =
          metricRadBallRadius realRatDenseNumbering pow2NegRadNumbering b hb := by
        dsimp only [metricRadBallRadius, mapIdx]
        rw [eval_invSucc, eval_pow2Neg, Nat.unpair_pair, zpow_neg, zpow_natCast, one_div]
        congr 1
        have heq : (pow2Nat b.unpair.2 - 1) + 1 = 2 ^ b.unpair.2 :=
          (Nat.sub_add_cancel hpos).trans (pow2Nat_eq b.unpair.2)
        calc (((pow2Nat b.unpair.2 - 1 : ℕ) : ℝ) + 1)
            = ((pow2Nat b.unpair.2 - 1 + 1 : ℕ) : ℝ) := by norm_cast
          _ = ((2 ^ b.unpair.2 : ℕ) : ℝ) := by exact_mod_cast heq
          _ = (2 : ℝ) ^ b.unpair.2 := by push_cast; rfl
      exact ⟨u.map mapIdx, Part.mem_some _, mapIdx b, List.mem_map_of_mem hbu, hd1, hr ▸ hrad⟩
  have h₂₁ : IsUniformlyRepCoarser S₂ r₂ S₁ r₁ := by
    let mapIdx : ℕ → ℕ := fun k ↦ Nat.pair k.unpair.1 (approxLog2 k.unpair.2)
    have hmap_comp : Computable mapIdx :=
      Primrec₂.natPair.to_comp.comp (Computable.fst.comp Computable.unpair)
        (computable_approxLog2.comp (Computable.snd.comp Computable.unpair))
    let g : List ℕ →. List ℕ := fun u ↦ Part.some (u.map mapIdx)
    have hg_part : Partrec g :=
      (Computable.list_map Computable.id (hmap_comp.comp Computable.snd).to₂).partrec
    refine (isUniformlyRepCoarser_metricRadBallSubbasis_iff Rat.denseRange_cast
      realRatDenseNumbering pow2NegRadSet_pos pow2NegRadSet_zero pow2NegRadNumbering
      Rat.denseRange_cast realRatDenseNumbering invSuccRadSet_pos invSuccRadSet_zero
      invSuccRadNumbering).mpr ⟨g, hg_part, fun u hu _ ↦ ?_, fun x ε hε ↦ ?_⟩
    · have hv_dom : ∀ d ∈ u.map mapIdx, d ∈ S₂.dom := fun d hd ↦ by
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hd
        exact (pair_mem_dom_metricRadBallSubbasis_iff _ _).mpr
          ⟨mem_dom_realRat _, mem_dom_pow2Neg _⟩
      refine ⟨u.map mapIdx, Part.mem_some _, hv_dom, fun y hy ↦ mem_listInter_iff.mpr fun d hd ↦ ?_⟩
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hd
      have hyb := (mem_listInter_iff.mp hy) b hb
      rw [setAt_metricRadBallSubbasis, Metric.mem_ball] at hyb
      rw [setAt_metricRadBallSubbasis, Metric.mem_ball]
      have hc : metricRadBallCenter realRatDenseNumbering pow2NegRadNumbering (mapIdx b)
          (hv_dom _ hd) = metricRadBallCenter realRatDenseNumbering invSuccRadNumbering b
          (hu b hb) := by
        dsimp only [metricRadBallCenter, mapIdx]
        rw [eval_realRat, eval_realRat, Nat.unpair_pair]
      have hle : metricRadBallRadius realRatDenseNumbering invSuccRadNumbering b (hu b hb) ≤
          metricRadBallRadius realRatDenseNumbering pow2NegRadNumbering (mapIdx b)
            (hv_dom _ hd) := by
        dsimp only [metricRadBallRadius, mapIdx]
        rw [eval_invSucc, eval_pow2Neg, Nat.unpair_pair, zpow_neg, zpow_natCast, one_div]
        refine inv_anti₀ (by positivity) ?_
        norm_cast
        exact (approxLog2_spec b.unpair.2).1
      rw [hc]
      exact hyb.trans_le hle
    · refine ⟨ε / 2, half_pos hε, fun u hu _ ⟨b, hbu, hb, hrad⟩ ↦ ?_⟩
      have hd2 : mapIdx b ∈ S₂.dom := (pair_mem_dom_metricRadBallSubbasis_iff _ _).mpr
        ⟨mem_dom_realRat _, mem_dom_pow2Neg _⟩
      have hlt : metricRadBallRadius realRatDenseNumbering pow2NegRadNumbering (mapIdx b) hd2 <
          2 * metricRadBallRadius realRatDenseNumbering invSuccRadNumbering b hb := by
        dsimp only [metricRadBallRadius, mapIdx]
        rw [eval_pow2Neg, eval_invSucc, Nat.unpair_pair, zpow_neg, zpow_natCast, one_div]
        have hpow_gt : (b.unpair.2 : ℝ) + 1 < 2 ^ (approxLog2 b.unpair.2 + 1) := by
          norm_cast
          exact (approxLog2_spec b.unpair.2).2
        have hpos_pow : (0 : ℝ) < (2 : ℝ) ^ approxLog2 b.unpair.2 := by positivity
        have hpos_m : (0 : ℝ) < (b.unpair.2 : ℝ) + 1 := by positivity
        rw [pow_succ] at hpow_gt
        rw [inv_lt_comm₀ hpos_pow (by positivity)]
        calc ((2 * ((b.unpair.2 : ℝ) + 1)⁻¹)⁻¹) = ((b.unpair.2 : ℝ) + 1) / 2 := by
              field_simp
          _ < (2 : ℝ) ^ approxLog2 b.unpair.2 := by linarith
      exact ⟨u.map mapIdx, Part.mem_some _, mapIdx b, List.mem_map_of_mem hbu, hd2, by linarith⟩
  have hunif : IsUniformlyRepEquiv S₁ r₁ S₂ r₂ := isUniformlyRepEquiv_iff.mpr ⟨h₁₂, h₂₁⟩
  have hrep : IsRepEquiv S₁ r₁ S₂ r₂ := hunif.isRepEquiv
  refine ⟨hunif, hrep, (computablyEquiv_rhoStrong_iff_isRepEquiv
    (coversUniv_metricRadBallSubbasis Rat.denseRange_cast realRatDenseNumbering
      invSuccRadSet_pos invSuccRadSet_zero invSuccRadNumbering)
    (coversUniv_metricRadBallSubbasis Rat.denseRange_cast realRatDenseNumbering
      pow2NegRadSet_pos pow2NegRadSet_zero pow2NegRadNumbering)
    (hasStrongNhdsBases_metricRadBallStrongLt Rat.denseRange_cast realRatDenseNumbering
      invSuccRadSet_pos invSuccRadSet_zero invSuccRadNumbering)
    (hasStrongNhdsBases_metricRadBallStrongLt Rat.denseRange_cast realRatDenseNumbering
      pow2NegRadSet_pos pow2NegRadSet_zero pow2NegRadNumbering)).mpr hrep⟩

end Papers.arxiv_2311_15861
