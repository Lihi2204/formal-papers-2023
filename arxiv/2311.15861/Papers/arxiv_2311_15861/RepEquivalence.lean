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

public import Mathlib.Computability.PartrecCode
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2311_15861.BasisEquivalence

import Mathlib.Logic.Equiv.List
import TauCeti.Computability.Primrec.Bitwise
import TauCeti.Computability.Primrec.FiniteSet
import TauCeti.Computability.Primrec.List
import TauCeti.Computability.RE

/-!
# Extremal Strong Inclusions, Nogina Equivalence, and Representation-Equivalence

This module formalizes extremal strong inclusion relations, Remark 2.8, Nogina equivalence,
representation coarseness and equivalence, uniform representation equivalence, Lemma 7.9,
Lemma 7.10, and Open Problem 7.11 from Emmanuel Rauzy, *Multi-representation associated to the
numbering of a subbasis and formal inclusion relations* (`arXiv:2311.15861`, Logical Methods in
Computer Science 21(3):29, 2025), proved under standard Lean axioms.

## Main declarations

- Extremal strong inclusion relations (`NoteRPZ.tex` Section 1, L361–370):
  `NumberedSubbasis.setInclusionRel`, `NumberedSubbasis.setInclusionRel_coarsest`,
  `eq_finest_isReflexiveOn`, `NumberedSubbasis.rhoStrong_eq_eq_rhoMax`,
  `NumberedSubbasis.rhoSubStrong_eq_computablyEquiv_rhoMax`, and
  `NumberedSubbasis.rhoSubStrong_setInclusionRel_computablyEquiv_rhoMin`.
- Induced strong inclusion counterexamples (`NoteRPZ.tex` Section 2.4, Remark 2.8, L667–686):
  `remark28Subbasis`, `not_inducedStrongInclusion_setInclusionRel_eq_induced_setInclusionRel`, and
  `not_exists_isStrongInclusion_inducedStrongInclusion_eq_induced_setInclusionRel`.
- Nogina coarseness and equivalence (`NoteRPZ.tex` Section 7.2, Definition 7.6, L1504–1514):
  `NoginaCoarser`, `NoginaEquiv`, `NoginaCoarser.generatedTopology_le`,
  `noginaEquiv_self_totalize`.
- Representation and uniform representation coarseness and equivalence (`NoteRPZ.tex` Section 7.2,
  Definitions 7.7–7.8, Lemmas 7.9–7.10, L1533–1675):
  `ListStrongRel`, `listInter`, `IsRepCoarser`, `IsRepEquiv`, `IsUniformlyRepCoarser`,
  `IsUniformlyRepEquiv`, `IsUniformlyRepCoarser.isRepCoarser`, `IsRepCoarser.generatedTopology_le`,
  `computablyTranslates_rhoStrong_iff_isRepCoarser`, and
  `computablyEquiv_rhoStrong_iff_isRepEquiv`.
- Open Problem 7.11 (`NoteRPZ.tex` L1684–1688): `OpenProblem_RepEquivNotUniform`.

## Source correspondence

- `NoteRPZ.tex` Section 1 (L361–370), Section 2.4 (Remark 2.8, L667–686), and Section 7.2
  (L1499–1688; Lacombe-non-equivalent counterexample and Example 7.12 in `MetricEquivalence.lean`).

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

private theorem exists_code_of_partrec_den {α β : Type*} [Denumerable α] [Primcodable β]
    {f : α →. β} (hf : Partrec f) :
    ∃ c : Nat.Partrec.Code, ∀ (a : α) (b : β),
      b ∈ f a ↔ Encodable.encode b ∈ c.eval (Encodable.encode a) := by
  have hnat : Nat.Partrec (fun n : ℕ ↦ (f (Denumerable.ofNat α n)).map Encodable.encode) :=
    Partrec.nat_iff.mp ((hf.comp (Computable.ofNat α)).map
      (Computable.encode.comp Computable.snd).to₂)
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hnat
  refine ⟨c, fun a b ↦ ?_⟩
  rw [hc]
  dsimp only
  rw [Denumerable.ofNat_encode, Part.mem_map_iff]
  exact ⟨fun h ↦ ⟨b, h, rfl⟩, fun ⟨b', hb', heq⟩ ↦ Encodable.encode_injective heq ▸ hb'⟩

private theorem equivBitIndices_symm_singleton (b : ℕ) :
    Finset.equivBitIndices.symm {b} = 2 ^ b := by
  rw [Equiv.symm_apply_eq, Finset.equivBitIndices_apply, Nat.bitIndices_two_pow]
  simp

private theorem mem_dom_inducedBasis_singleton {X : Type*} {S : NumberedSubbasis X} {b : ℕ}
    (hb : b ∈ S.dom) : 2 ^ b ∈ S.inducedBasis.dom := by
  rw [S.mem_dom_inducedBasis_iff, Finset.equivBitIndices_apply, Nat.bitIndices_two_pow]
  intro k hk
  simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_singleton] at hk
  exact hk ▸ hb

private theorem setAt_inducedBasis_two_pow {X : Type*} (S : NumberedSubbasis X) {b : ℕ}
    (hb : b ∈ S.dom) :
    S.inducedBasis.setAt (2 ^ b) (mem_dom_inducedBasis_singleton hb) = S.setAt b hb := by
  ext x
  rw [S.setAt_inducedBasis_eq, Set.mem_iInter]
  refine ⟨fun hx ↦ setAt_eq_of_eq S rfl _ hb ▸
      hx ⟨b, by rw [Finset.equivBitIndices_apply, Nat.bitIndices_two_pow]; simp⟩,
    fun hx ⟨k, hk⟩ ↦ ?_⟩
  rw [Finset.equivBitIndices_apply, Nat.bitIndices_two_pow] at hk
  have hkb : k = b := by simpa using hk
  subst hkb; exact hx

/-! ## Section 1 (L361–370): Extremal strong inclusion relations (`⊆` and `=`) -/

namespace NumberedSubbasis

variable {X : Type*}

/-- The actual set-inclusion strong relation on `S.dom`: `b₁ ⊆̊ b₂ ↔ β(b₁) ⊆ β(b₂)`. -/
def setInclusionRel (S : NumberedSubbasis X) (b₁ b₂ : ℕ) : Prop :=
  ∃ h₁ : b₁ ∈ S.dom, ∃ h₂ : b₂ ∈ S.dom, S.setAt b₁ h₁ ⊆ S.setAt b₂ h₂

theorem setInclusionRel_def (S : NumberedSubbasis X) (b₁ b₂ : ℕ) :
    S.setInclusionRel b₁ b₂ =
      ∃ h₁ : b₁ ∈ S.dom, ∃ h₂ : b₂ ∈ S.dom, S.setAt b₁ h₁ ⊆ S.setAt b₂ h₂ := by rfl

@[simp, grind =]
theorem setInclusionRel_iff (S : NumberedSubbasis X) {b₁ b₂ : ℕ} :
    S.setInclusionRel b₁ b₂ ↔
      ∃ h₁ : b₁ ∈ S.dom, ∃ h₂ : b₂ ∈ S.dom, S.setAt b₁ h₁ ⊆ S.setAt b₂ h₂ := Iff.rfl

/-- `S.setInclusionRel` is a strong inclusion relation for `S`. -/
theorem isStrongInclusion_setInclusionRel (S : NumberedSubbasis X) :
    S.IsStrongInclusion S.setInclusionRel := by
  rw [S.isStrongInclusion_iff]
  exact ⟨fun _ _ _ ha _ hc ⟨_, _, h₁₂⟩ ⟨_, _, h₂₃⟩ ↦ ⟨ha, hc, h₁₂.trans h₂₃⟩,
    fun _ _ _ _ ⟨_, _, h⟩ ↦ h⟩

/-- `S.setInclusionRel` is reflexive on `S.dom`. -/
theorem isReflexiveOn_setInclusionRel (S : NumberedSubbasis X) :
    IsReflexiveOn S.dom S.setInclusionRel := by
  rw [isReflexiveOn_iff]
  exact fun b hb ↦ ⟨hb, hb, Set.Subset.rfl⟩

/-- `S.setInclusionRel` is the coarsest strong inclusion relation for `S`. -/
theorem setInclusionRel_coarsest (S : NumberedSubbasis X) {r : ℕ → ℕ → Prop}
    (hr : S.IsStrongInclusion r) ⦃a b : ℕ⦄ (ha : a ∈ S.dom) (hb : b ∈ S.dom) (hrab : r a b) :
    S.setInclusionRel a b :=
  ⟨ha, hb, (S.isStrongInclusion_iff.mp hr).2 ha hb hrab⟩

/-- Equality on `ℕ` is a strong inclusion relation for `S`. -/
theorem eq_isStrongInclusion (S : NumberedSubbasis X) :
    S.IsStrongInclusion (fun a b : ℕ ↦ a = b) := by
  rw [S.isStrongInclusion_iff]
  exact ⟨fun _ _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂, fun _ _ _ _ h ↦ h ▸ Set.Subset.rfl⟩

/-- Equality is reflexive on `S.dom`. -/
theorem eq_isReflexiveOn (S : NumberedSubbasis X) :
    IsReflexiveOn S.dom (fun a b : ℕ ↦ a = b) := by
  rw [isReflexiveOn_iff]
  exact fun _ _ ↦ rfl

/-- Equality is the finest reflexive relation on `S.dom`. -/
theorem eq_finest_isReflexiveOn (S : NumberedSubbasis X) {r : ℕ → ℕ → Prop}
    (hrefl : IsReflexiveOn S.dom r) ⦃a b : ℕ⦄ (ha : a ∈ S.dom) (_ : b ∈ S.dom) (hab : a = b) :
    r a b :=
  hab ▸ (isReflexiveOn_iff.mp hrefl) a ha

/-- When `r` is equality, `S.rhoStrong (· = ·)` coincides extensionally with `S.rhoMax`. -/
theorem rhoStrong_eq_eq_rhoMax (S : NumberedSubbasis X) (hcov : S.CoversUniv) :
    S.rhoStrong (fun a b ↦ a = b) hcov
      (S.hasStrongNhdsBases_of_isReflexiveOn S.eq_isReflexiveOn) = S.rhoMax hcov := by
  refine MultiRepresentation.ext fun f x ↦ ?_
  rw [mem_rhoStrong_iff, isStrongNhdsBasis_iff, mem_rhoMax_iff]
  refine ⟨fun ⟨⟨hdom, hmem⟩, href⟩ ↦ Set.Subset.antisymm ?_ ?_, fun hrange ↦ ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact ⟨hdom (Set.mem_range_self k), hmem _ (Set.mem_range_self k)⟩
  · intro n ⟨hn, hxn⟩
    obtain ⟨b, hb, rfl⟩ := href n hn hxn
    exact hb
  · refine ⟨⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩, fun b₁ hb₁ hxb₁ ↦ ⟨b₁, ?_, rfl⟩⟩
    · rw [hrange] at hn; exact hn.choose
    · have hn' : n ∈ {m : ℕ | ∃ hm : m ∈ S.dom, x ∈ S.setAt m hm} := hrange ▸ hn
      exact setAt_eq_of_eq S rfl hn'.choose _ ▸ hn'.choose_spec
    · rw [hrange]; exact ⟨hb₁, hxb₁⟩

/-- `S.rhoSubStrong (· = ·)` on the induced basis is computably equivalent to `S.rhoMax`. -/
theorem rhoSubStrong_eq_computablyEquiv_rhoMax (S : NumberedSubbasis X) (hcov : S.CoversUniv) :
    ComputablyEquiv
      (S.rhoSubStrong (fun a b ↦ a = b)
        (S.inducedBasis.hasStrongNhdsBases_of_isReflexiveOn S.inducedBasis.eq_isReflexiveOn))
      (S.rhoMax hcov) := by
  refine computablyEquiv_iff.mpr ⟨?_, ?_⟩
  · let step : List ℕ → ℕ → Option ℕ := fun w k ↦
      if k < w.length then
        if (w.getD k 0).bitIndices.length = 1 then (w.getD k 0).bitIndices[0]?
        else (w.find? fun a ↦ decide (a.bitIndices.length = 1)).bind fun a ↦ a.bitIndices[0]?
      else none
    have hlen1 : Primrec fun m : ℕ ↦ decide (m.bitIndices.length = 1) :=
      Primrec.eq.decide.comp (Primrec.list_length.comp Primrec.nat_bitIndices) (Primrec.const 1)
    have hcomp_step : Computable₂ step := by
      have hcond1 : PrimrecPred fun p : List ℕ × ℕ ↦ p.2 < p.1.length :=
        Primrec.nat_lt.comp Primrec.snd (Primrec.list_length.comp Primrec.fst)
      have hcond2 : PrimrecPred fun p : List ℕ × ℕ ↦ (p.1.getD p.2 0).bitIndices.length = 1 :=
        Primrec.eq.comp (Primrec.list_length.comp (Primrec.nat_bitIndices.comp
          ((Primrec.list_getD 0).comp Primrec.fst Primrec.snd))) (Primrec.const 1)
      have hget0 : Primrec fun p : List ℕ × ℕ ↦ (p.1.getD p.2 0).bitIndices[0]? :=
        Primrec.list_getElem?.comp (Primrec.nat_bitIndices.comp
          ((Primrec.list_getD 0).comp Primrec.fst Primrec.snd)) (Primrec.const 0)
      have hfind : Primrec fun w : List ℕ ↦ w.find? (fun a ↦ decide (a.bitIndices.length = 1)) :=
        Primrec.list_find? Primrec.id (hlen1.comp Primrec.snd).to₂
      have hfb : Primrec fun w : List ℕ ↦
          (w.find? fun a ↦ decide (a.bitIndices.length = 1)).bind fun a ↦ a.bitIndices[0]? :=
        Primrec.option_bind hfind
          (Primrec.list_getElem?.comp (Primrec.nat_bitIndices.comp Primrec.snd) (Primrec.const 0))
      exact (Primrec.ite hcond1 (Primrec.ite hcond2 hget0 (hfb.comp Primrec.fst))
        (Primrec.const none)).to_comp.to₂
    have hcons_step : IsPrefixConsistent step := by
      rw [isPrefixConsistent_iff]
      intro u v huv k b hb
      dsimp only [step] at hb ⊢
      split_ifs at hb with hlen h1
      · have hv_len : k < v.length := lt_of_lt_of_le hlen huv.length_le
        have hget : v.getD k 0 = u.getD k 0 := by
          rw [list_getD_eq_getElem hv_len 0, list_getD_eq_getElem hlen 0, huv.getElem hlen]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hv_len h),
          ite_eq_left_iff.mpr (fun h ↦ absurd (hget ▸ h1) h), hget]
        exact hb
      · have hv_len : k < v.length := lt_of_lt_of_le hlen huv.length_le
        have hget : v.getD k 0 = u.getD k 0 := by
          rw [list_getD_eq_getElem hv_len 0, list_getD_eq_getElem hlen 0, huv.getElem hlen]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hv_len h),
          ite_eq_right_iff.mpr (fun h ↦ absurd (hget ▸ h) h1)]
        obtain ⟨t, rfl⟩ := huv
        rw [List.find?_append]
        cases hf : u.find? (fun a ↦ decide (a.bitIndices.length = 1)) with
        | none => rw [hf] at hb; simp at hb
        | some a => rw [hf] at hb; simpa using hb
    refine computablyTranslates_iff_subset.mpr ⟨evalWordMachine (wordMachineOfStep step),
      isType2Computable_iff.mpr ⟨wordMachineOfStep step, computable_wordMachineOfStep hcomp_step,
        hcons_step.isPrefixMonotone_wordMachineOfStep, rfl⟩, fun g hg ↦ ?_⟩
    obtain ⟨x₀, hx₀⟩ := (S.rhoSubStrong (fun a b ↦ a = b) _).mem_dom_iff.mp hg
    rw [rhoSubStrong_def, S.inducedBasis.rhoStrong_eq_eq_rhoMax S.coversUniv_inducedBasis,
      S.inducedBasis.mem_rhoMax_iff] at hx₀
    obtain ⟨b₀, hb₀, hxb₀⟩ := S.coversUniv_iff.mp hcov x₀
    have hm₀_mem : 2 ^ b₀ ∈ Set.range g := by
      rw [hx₀]; exact ⟨mem_dom_inducedBasis_singleton hb₀, setAt_inducedBasis_two_pow S hb₀ ▸ hxb₀⟩
    obtain ⟨k₀, hk₀⟩ := hm₀_mem
    have hbit_k₀ : (g k₀).bitIndices.length = 1 := by
      rw [hk₀, Nat.bitIndices_two_pow]; rfl
    have hstep_ex : ∀ k : ℕ, ∃ n : ℕ, ∃ b : ℕ, step (prefixWord g n) k = some b := fun k ↦ by
      let n := max (k + 1) (k₀ + 1)
      have hkn : k < (prefixWord g n).length := by
        rw [length_prefixWord]; exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
      have hgetk : (prefixWord g n).getD k 0 = g k :=
        getD_prefixWord g (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)) 0
      by_cases hk1 : (g k).bitIndices.length = 1
      · obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hk1
        refine ⟨n, b, ?_⟩
        dsimp only [step]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkn h), hgetk,
          ite_eq_left_iff.mpr (fun h ↦ absurd hk1 h), hb]
        rfl
      · let w := prefixWord g n
        have hk₀_lt : k₀ < n := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
        have hw_lt : k₀ < w.length := by simpa [w, length_prefixWord] using hk₀_lt
        have hw_k₀ : w[k₀] = g k₀ := by simp [w]
        have hex_w : ∃ a ∈ w, decide (a.bitIndices.length = 1) = true :=
          ⟨g k₀, hw_k₀ ▸ List.getElem_mem hw_lt, decide_eq_true hbit_k₀⟩
        obtain ⟨a, ha_find⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex_w)
        have ha_len1 : a.bitIndices.length = 1 :=
          of_decide_eq_true
            (List.find?_some (p := fun x : ℕ ↦ decide (x.bitIndices.length = 1)) ha_find)
        obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp ha_len1
        refine ⟨n, b, ?_⟩
        dsimp only [step]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkn h), hgetk,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hk1)]
        exact Option.bind_eq_some_iff.mpr ⟨a, ha_find, by simp [hb]⟩
    let q : ℕ → ℕ := fun k ↦ (hstep_ex k).choose_spec.choose
    have hq_step : ∀ k : ℕ, ∃ n : ℕ, step (prefixWord g n) k = some (q k) :=
      fun k ↦ ⟨(hstep_ex k).choose, (hstep_ex k).choose_spec.choose_spec⟩
    have hstep_single : ∀ {n k b : ℕ}, step (prefixWord g n) k = some b →
        ∃ j : ℕ, (g j).bitIndices = [b] := fun {n k b} hst ↦ by
      dsimp only [step] at hst
      split_ifs at hst with hkn hk1
      · rw [getD_prefixWord g (by simpa using hkn) 0] at hst hk1
        obtain ⟨b', hb'⟩ := List.length_eq_one_iff.mp hk1
        have hbb : b' = b := Option.some.inj (by simpa [hb'] using hst)
        exact ⟨k, hbb ▸ hb'⟩
      · obtain ⟨a, ha_find, ha0⟩ := Option.bind_eq_some_iff.mp hst
        have ha_mem := List.mem_of_find?_eq_some ha_find
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha_mem
        have ha_len1 : (prefixWord g n)[j].bitIndices.length = 1 :=
          of_decide_eq_true
            (List.find?_some (p := fun x : ℕ ↦ decide (x.bitIndices.length = 1)) ha_find)
        rw [getElem_prefixWord] at ha0 ha_len1
        obtain ⟨b', hb'⟩ := List.length_eq_one_iff.mp ha_len1
        have hbb : b' = b := Option.some.inj (by simpa [hb'] using ha0)
        exact ⟨j, hbb ▸ hb'⟩
    refine ⟨q, hcons_step.mem_evalWordMachine_wordMachineOfStep_iff.mpr hq_step, fun x hx ↦ ?_⟩
    rw [rhoSubStrong_def, S.inducedBasis.rhoStrong_eq_eq_rhoMax S.coversUniv_inducedBasis,
      S.inducedBasis.mem_rhoMax_iff] at hx
    rw [S.mem_rhoMax_iff]
    ext b
    refine ⟨fun ⟨k, hqk⟩ ↦ ?_, fun ⟨hb, hxb⟩ ↦ ?_⟩
    · obtain ⟨n, hn⟩ := hq_step k
      obtain ⟨j, hj⟩ := hstep_single (hqk ▸ hn)
      have hj_mem : g j ∈ {m : ℕ | ∃ hm : m ∈ S.inducedBasis.dom, x ∈ S.inducedBasis.setAt m hm} :=
        hx ▸ Set.mem_range_self j
      obtain ⟨hgm_dom, hxgm⟩ := hj_mem
      have hb_bit : b ∈ Finset.equivBitIndices (g j) := by
        rw [Finset.equivBitIndices_apply, hj]; simp
      have hb_dom : b ∈ S.dom := S.mem_dom_inducedBasis_iff.mp hgm_dom b hb_bit
      rw [S.setAt_inducedBasis_eq, Set.mem_iInter] at hxgm
      exact ⟨hb_dom, setAt_eq_of_eq S rfl _ hb_dom ▸ hxgm ⟨b, hb_bit⟩⟩
    · have hm_mem : 2 ^ b ∈ Set.range g := by
        rw [hx]; exact ⟨mem_dom_inducedBasis_singleton hb, setAt_inducedBasis_two_pow S hb ▸ hxb⟩
      obtain ⟨k, hk⟩ := hm_mem
      have hstep_k : step (prefixWord g (k + 1)) k = some b := by
        dsimp only [step]
        have hlen : k < (prefixWord g (k + 1)).length := by simp
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlen h),
          getD_prefixWord g (Nat.lt_succ_self k) 0, hk, Nat.bitIndices_two_pow]
        rfl
      obtain ⟨n, hn⟩ := hq_step k
      have h1 := isPrefixConsistent_iff.mp hcons_step
        (prefixWord_isPrefix_iff.mpr (le_max_left (k + 1) n)) hstep_k
      have h2 := isPrefixConsistent_iff.mp hcons_step
        (prefixWord_isPrefix_iff.mpr (le_max_right (k + 1) n)) hn
      exact ⟨k, Option.some.inj (h2.symm.trans h1)⟩
  · exact S.rhoMax_computablyTranslates_rhoSubStrong (fun a b ↦ a = b) hcov
      (S.inducedBasis.hasStrongNhdsBases_of_isReflexiveOn S.inducedBasis.eq_isReflexiveOn)

/-- When `r` is set inclusion on `S.inducedBasis`, `S.rhoSubStrong` is computably equivalent to
`S.rhoMin`. -/
theorem rhoSubStrong_setInclusionRel_computablyEquiv_rhoMin (S : NumberedSubbasis X)
    (hcov : S.CoversUniv) :
    ComputablyEquiv
      (S.rhoSubStrong S.inducedBasis.setInclusionRel
        (S.inducedBasis.hasStrongNhdsBases_of_isReflexiveOn
          S.inducedBasis.isReflexiveOn_setInclusionRel))
      (S.rhoMin hcov) := by
  classical
  refine computablyEquiv_iff.mpr ⟨S.rhoSubStrong_computablyTranslates_rhoMin
    S.inducedBasis.isStrongInclusion_setInclusionRel hcov _, ?_⟩
  let G : (ℕ → ℕ) → (ℕ → ℕ) :=
    fun f k ↦ Finset.equivBitIndices.symm ((Finset.equivBitIndices k).image f)
  let out : List ℕ → ℕ → ℕ := fun w k ↦
    Finset.equivBitIndices.symm (k.bitIndices.map fun i ↦ w.getD i 0).toFinset
  have hout_comp : Computable₂ out :=
    (Primrec.equivBitIndices_symm_toFinset.comp
      (Primrec.list_map (Primrec.nat_bitIndices.comp Primrec.snd)
        (((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂))).to_comp.to₂
  have hbit_lt : ∀ {k i : ℕ}, i ∈ k.bitIndices → i < k := fun {k i} hi ↦
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.two_pow_le_of_mem_bitIndices hi)
  have hcomp : IsType2Computable (fun f : ℕ → ℕ ↦ Part.some (G f)) :=
    IsType2Computable.of_req_out Primrec₂.right.to_comp hout_comp (fun _ _ _ _ _ ↦ rfl)
      (fun u v k huv hlen ↦ by
        dsimp only [out]; congr 2
        refine List.map_congr_left fun i hi ↦ ?_
        have hiu : i < u.length := lt_of_lt_of_le (hbit_lt hi) hlen
        have hiv : i < v.length := lt_of_lt_of_le hiu huv.length_le
        rw [list_getD_eq_getElem hiv 0, list_getD_eq_getElem hiu 0, huv.getElem hiu])
      (fun f k ↦ ⟨k, le_rfl, by
        dsimp only [out, G]
        congr 1; ext m
        simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, Finset.equivBitIndices_apply]
        exact ⟨fun ⟨i, hi, him⟩ ↦ ⟨i, hi, getD_prefixWord f (hbit_lt hi) 0 ▸ him⟩,
          fun ⟨i, hi, him⟩ ↦ ⟨i, hi, (getD_prefixWord f (hbit_lt hi) 0).symm ▸ him⟩⟩⟩)
  refine computablyTranslates_iff_subset.mpr
    ⟨_, hcomp, fun f _ ↦ ⟨G f, Part.mem_some _, fun x hx ↦ ?_⟩⟩
  obtain ⟨hfall, hfsub⟩ := (S.mem_rhoMin_iff hcov).mp hx
  rw [mem_rhoSubStrong_iff, S.inducedBasis.isStrongNhdsBasis_iff]
  have hbits : ∀ k, Finset.equivBitIndices (G f k) = (Finset.equivBitIndices k).image f := fun k ↦
    Finset.equivBitIndices.apply_symm_apply _
  have hdom : Set.range (G f) ⊆ S.inducedBasis.dom := by
    rintro _ ⟨k, rfl⟩
    rw [S.mem_dom_inducedBasis_iff, hbits]
    intro b hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
    exact (hfall i).choose
  refine ⟨⟨hdom, ?_⟩, fun m₁ hm₁ hxm₁ ↦ ?_⟩
  · rintro _ ⟨k, rfl⟩
    rw [S.setAt_inducedBasis_eq, Set.mem_iInter]
    rintro ⟨b, hb⟩
    rw [hbits] at hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
    exact setAt_eq_of_eq S rfl (hfall i).choose _ ▸ (hfall i).choose_spec
  · rw [S.setAt_inducedBasis_eq, Set.mem_iInter] at hxm₁
    have hexL : ∀ b : {b // b ∈ Finset.equivBitIndices m₁},
        ∃ L : List ℕ, ∃ hL : ∀ i ∈ L, f i ∈ S.dom,
          (⋂ i : {i // i ∈ L}, S.setAt (f i.1) (hL i.1 i.2)) ⊆
            S.setAt b.1 (S.mem_dom_inducedBasis_iff.mp hm₁ b.1 b.2) := fun b ↦
      hfsub (S.setAt b.1 (S.mem_dom_inducedBasis_iff.mp hm₁ b.1 b.2))
        (S.setAt_mem_sets _) (hxm₁ b)
    let s : Finset ℕ := (Finset.equivBitIndices m₁).attach.biUnion fun b ↦ (hexL b).choose.toFinset
    let k₀ := Finset.equivBitIndices.symm s
    refine ⟨G f k₀, Set.mem_range_self k₀,
      hdom (Set.mem_range_self k₀), hm₁, fun y hy ↦ ?_⟩
    rw [S.setAt_inducedBasis_eq, Set.mem_iInter] at hy ⊢
    rintro ⟨b, hb⟩
    refine (hexL ⟨b, hb⟩).choose_spec.choose_spec (Set.mem_iInter.mpr fun ⟨i, hi⟩ ↦ ?_)
    have hfi_bit : f i ∈ Finset.equivBitIndices (G f k₀) := by
      rw [hbits, Finset.equivBitIndices.apply_symm_apply]
      refine Finset.mem_image_of_mem f (Finset.mem_biUnion.mpr ⟨⟨b, hb⟩, Finset.mem_attach _ _, ?_⟩)
      simpa using hi
    exact setAt_eq_of_eq S rfl _ _ ▸ hy ⟨f i, hfi_bit⟩

end NumberedSubbasis

/-! ## Section 2.4 (Remark 2.8, L667–686): Induced strong inclusions vs. set inclusion -/

/-- Three-point subbasis witnessing both assertions of Remark 2.8 (`NoteRPZ.tex` L667–686). -/
def remark28Subbasis : NumberedSubbasis (Fin 3) :=
  NumberedSubbasis.ofTotal fun n ↦
    if n = 0 then ({0, 1} : Set (Fin 3)) else if n = 1 then ({1, 2} : Set (Fin 3)) else {1}

/-- The induced strong inclusion of set inclusion on `remark28Subbasis` strictly differs from
set inclusion on `remark28Subbasis.inducedBasis`. -/
theorem not_inducedStrongInclusion_setInclusionRel_eq_induced_setInclusionRel :
    let m₁ := Finset.equivBitIndices.symm {0, 1}
    let m₂ := Finset.equivBitIndices.symm {2}
    remark28Subbasis.inducedBasis.setInclusionRel m₁ m₂ ∧
      ¬ remark28Subbasis.inducedStrongInclusion remark28Subbasis.setInclusionRel m₁ m₂ := by
  let m₁ := Finset.equivBitIndices.symm {0, 1}
  let m₂ := Finset.equivBitIndices.symm {2}
  have hm₁ : m₁ ∈ remark28Subbasis.inducedBasis.dom := by simp [remark28Subbasis]
  have hm₂ : m₂ ∈ remark28Subbasis.inducedBasis.dom := by simp [remark28Subbasis]
  refine ⟨⟨hm₁, hm₂, fun x hx ↦ ?_⟩, fun h ↦ ?_⟩
  · rw [remark28Subbasis.setAt_inducedBasis_eq, Set.mem_iInter] at hx ⊢
    rintro ⟨k, hk⟩
    rw [Finset.equivBitIndices.apply_symm_apply, Finset.mem_singleton] at hk
    subst hk
    have h0 := hx ⟨0, by rw [Finset.equivBitIndices.apply_symm_apply]; simp⟩
    have h1 := hx ⟨1, by rw [Finset.equivBitIndices.apply_symm_apply]; simp⟩
    simp only [remark28Subbasis, NumberedSubbasis.setAt_ofTotal] at h0 h1 ⊢
    fin_cases x <;> simp_all
  · rw [NumberedSubbasis.inducedStrongInclusion_iff] at h
    obtain ⟨p, hp, hrp2⟩ := h 2 (by rw [Finset.equivBitIndices.apply_symm_apply]; simp)
    obtain ⟨_, _, hsub⟩ := hrp2
    rw [Finset.equivBitIndices.apply_symm_apply] at hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · have h0 : (0 : Fin 3) ∈ remark28Subbasis.setAt 2 (by simp [remark28Subbasis]) :=
        hsub (by simp [remark28Subbasis])
      simp [remark28Subbasis] at h0
    · rw [Finset.mem_singleton] at hp'; subst hp'
      have h2 : (2 : Fin 3) ∈ remark28Subbasis.setAt 2 (by simp [remark28Subbasis]) :=
        hsub (by simp [remark28Subbasis])
      simp [remark28Subbasis] at h2

/-- Set inclusion on `remark28Subbasis.inducedBasis` is not induced by any strong inclusion
relation on `remark28Subbasis` (`NoteRPZ.tex` Remark 2.8, L679–681). -/
theorem not_exists_isStrongInclusion_inducedStrongInclusion_eq_induced_setInclusionRel :
    ¬ ∃ r : ℕ → ℕ → Prop, remark28Subbasis.IsStrongInclusion r ∧
      remark28Subbasis.inducedStrongInclusion r =
        remark28Subbasis.inducedBasis.setInclusionRel := by
  rintro ⟨r, hr, heq⟩
  have hinc := not_inducedStrongInclusion_setInclusionRel_eq_induced_setInclusionRel.1
  rw [← heq, NumberedSubbasis.inducedStrongInclusion_iff] at hinc
  obtain ⟨p, hp, hrp2⟩ := hinc 2 (by rw [Finset.equivBitIndices.apply_symm_apply]; simp)
  rw [Finset.equivBitIndices.apply_symm_apply] at hp
  have hsub := (remark28Subbasis.isStrongInclusion_iff.mp hr).2
    (by simp [remark28Subbasis] : p ∈ remark28Subbasis.dom)
    (by simp [remark28Subbasis]) hrp2
  rcases Finset.mem_insert.mp hp with rfl | hp'
  · have h0 : (0 : Fin 3) ∈ remark28Subbasis.setAt 2 (by simp [remark28Subbasis]) :=
      hsub (by simp [remark28Subbasis])
    simp [remark28Subbasis] at h0
  · rw [Finset.mem_singleton] at hp'; subst hp'
    have h2 : (2 : Fin 3) ∈ remark28Subbasis.setAt 2 (by simp [remark28Subbasis]) :=
      hsub (by simp [remark28Subbasis])
    simp [remark28Subbasis] at h2

/-! ## Section 7.2: Nogina equivalence (Definition 7.6, L1504–1514) -/

/-- Nogina coarseness relative to a multi-representation `ρ` (`NoteRPZ.tex` Definition 7.6):
a Type-2 computable operator maps `(b₁, x)` (`prependTag b₁ p` for `b₁ ∈ S₁.dom`, `x ∈ ρ p`,
`x ∈ S₁.setAt b₁ _`) to a `β₂`-name `q` with `q 0 ∈ S₂.dom` and
`x ∈ S₂.setAt (q 0) _ ⊆ S₁.setAt b₁ _`. -/
def NoginaCoarser {X : Type*} (ρ : MultiRepresentation X) (S₁ S₂ : NumberedSubbasis X) : Prop :=
  ∃ F : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable F ∧
    ∀ (b₁ : ℕ) (hb₁ : b₁ ∈ S₁.dom) (p : ℕ → ℕ) (x : X),
      x ∈ ρ p → x ∈ S₁.setAt b₁ hb₁ →
        ∃ q ∈ F (prependTag b₁ p), ∃ hb₂ : q 0 ∈ S₂.dom,
          x ∈ S₂.setAt (q 0) hb₂ ∧ S₂.setAt (q 0) hb₂ ⊆ S₁.setAt b₁ hb₁

theorem noginaCoarser_def {X : Type*} (ρ : MultiRepresentation X) (S₁ S₂ : NumberedSubbasis X) :
    NoginaCoarser ρ S₁ S₂ =
      ∃ F : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable F ∧
        ∀ (b₁ : ℕ) (hb₁ : b₁ ∈ S₁.dom) (p : ℕ → ℕ) (x : X),
          x ∈ ρ p → x ∈ S₁.setAt b₁ hb₁ →
            ∃ q ∈ F (prependTag b₁ p), ∃ hb₂ : q 0 ∈ S₂.dom,
              x ∈ S₂.setAt (q 0) hb₂ ∧ S₂.setAt (q 0) hb₂ ⊆ S₁.setAt b₁ hb₁ := by rfl

@[grind =]
theorem noginaCoarser_iff {X : Type*} {ρ : MultiRepresentation X} {S₁ S₂ : NumberedSubbasis X} :
    NoginaCoarser ρ S₁ S₂ ↔
      ∃ F : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable F ∧
        ∀ (b₁ : ℕ) (hb₁ : b₁ ∈ S₁.dom) (p : ℕ → ℕ) (x : X),
          x ∈ ρ p → x ∈ S₁.setAt b₁ hb₁ →
            ∃ q ∈ F (prependTag b₁ p), ∃ hb₂ : q 0 ∈ S₂.dom,
              x ∈ S₂.setAt (q 0) hb₂ ∧ S₂.setAt (q 0) hb₂ ⊆ S₁.setAt b₁ hb₁ := Iff.rfl

/-- Nogina equivalence relative to `ρ` (`NoteRPZ.tex` Definition 7.6). -/
def NoginaEquiv {X : Type*} (ρ : MultiRepresentation X) (S₁ S₂ : NumberedSubbasis X) : Prop :=
  NoginaCoarser ρ S₁ S₂ ∧ NoginaCoarser ρ S₂ S₁

theorem noginaEquiv_def {X : Type*} (ρ : MultiRepresentation X) (S₁ S₂ : NumberedSubbasis X) :
    NoginaEquiv ρ S₁ S₂ = (NoginaCoarser ρ S₁ S₂ ∧ NoginaCoarser ρ S₂ S₁) := by rfl

@[grind =]
theorem noginaEquiv_iff {X : Type*} {ρ : MultiRepresentation X} {S₁ S₂ : NumberedSubbasis X} :
    NoginaEquiv ρ S₁ S₂ ↔ NoginaCoarser ρ S₁ S₂ ∧ NoginaCoarser ρ S₂ S₁ := Iff.rfl

/-- Reflexivity of `NoginaCoarser`. -/
@[refl]
theorem NoginaCoarser.refl {X : Type*} (ρ : MultiRepresentation X) (S : NumberedSubbasis X) :
    NoginaCoarser ρ S S := by
  refine ⟨PFun.id (ℕ → ℕ), IsType2Computable.id, fun b₁ hb₁ p x _ hxb₁ ↦ ?_⟩
  have h0 : prependTag b₁ p 0 = b₁ := prependTag_zero b₁ p
  refine ⟨prependTag b₁ p, Part.mem_some _, h0.symm ▸ hb₁, ?_, ?_⟩
  · exact setAt_eq_of_eq S h0 _ hb₁ ▸ hxb₁
  · exact (setAt_eq_of_eq S h0 _ hb₁).subset

/-- Transitivity of `NoginaCoarser`. -/
theorem NoginaCoarser.trans {X : Type*} {ρ : MultiRepresentation X} {S₁ S₂ S₃ : NumberedSubbasis X}
    (h₁₂ : NoginaCoarser ρ S₁ S₂) (h₂₃ : NoginaCoarser ρ S₂ S₃) :
    NoginaCoarser ρ S₁ S₃ := by
  obtain ⟨F₁₂, hF₁₂_comp, hF₁₂⟩ := h₁₂
  obtain ⟨F₂₃, hF₂₃_comp, hF₂₃⟩ := h₂₃
  obtain ⟨φ₁, hφ₁_comp, hφ₁_mono, rfl⟩ := isType2Computable_iff.mp hF₁₂_comp
  let φ_bridge : List ℕ → List ℕ := fun w ↦
    Option.casesOn (φ₁ w)[0]? [] fun b₂ ↦
      Option.casesOn w[0]? [] fun _ ↦ b₂ :: w.tail
  have hbridge_comp : Computable φ_bridge :=
    Computable.option_casesOn (Computable.list_getElem?.comp hφ₁_comp (Computable.const 0))
      (Computable.const [])
      (Computable.option_casesOn
        (Computable.list_getElem?.comp Computable.fst (Computable.const 0))
        (Computable.const [])
        (Computable.list_cons.comp (Computable.snd.comp Computable.fst)
          (Primrec.list_tail.to_comp.comp (Computable.fst.comp Computable.fst))).to₂).to₂
  have hbridge_mono : IsPrefixMonotone φ_bridge := by
    rw [isPrefixMonotone_iff]
    intro u v huv
    dsimp only [φ_bridge]
    cases hφu : (φ₁ u)[0]? with
    | none => simp
    | some b₂ =>
      have hφv : (φ₁ v)[0]? = some b₂ := hφ₁_mono.getElem?_eq_some huv hφu
      cases hu0 : u[0]? with
      | none => simp
      | some a =>
        have hulen : 0 < u.length := (List.getElem?_eq_some_iff.mp hu0).1
        have hv0 : v[0]? = some a := by
          rw [List.prefix_iff_getElem?.mp huv 0 hulen, ← List.getElem?_eq_getElem hulen, hu0]
        rw [hφv, hv0]
        dsimp only
        cases u with
        | nil => simp at hu0
        | cons a' u' =>
          cases v with
          | nil => simp at hv0
          | cons b' v' =>
            obtain ⟨rfl, huv'⟩ := List.cons_prefix_cons.mp huv
            exact List.cons_prefix_cons.mpr ⟨rfl, huv'⟩
  let F_comp : (ℕ → ℕ) →. (ℕ → ℕ) :=
    fun s ↦ (evalWordMachine φ_bridge s).bind F₂₃
  have hF_comp : IsType2Computable F_comp :=
    hF₂₃_comp.comp (isType2Computable_iff.mpr ⟨φ_bridge, hbridge_comp, hbridge_mono, rfl⟩)
  refine ⟨F_comp, hF_comp, fun b₁ hb₁ p x hxp hxb₁ ↦ ?_⟩
  obtain ⟨q₁, hq₁, hb₂, hxb₂, hsub₁₂⟩ := hF₁₂ b₁ hb₁ p x hxp hxb₁
  have hbridge_mem : prependTag (q₁ 0) p ∈ evalWordMachine φ_bridge (prependTag b₁ p) := by
    rw [hbridge_mono.mem_evalWordMachine_iff]
    obtain ⟨hlen₁, hcyl₁⟩ := hφ₁_mono.mem_evalWordMachine_iff.mp hq₁
    obtain ⟨n₀, hn₀⟩ := hlen₁ 0
    have hq0 : (φ₁ (prefixWord (prependTag b₁ p) n₀))[0]? = some (q₁ 0) :=
      List.getElem?_eq_getElem hn₀ ▸
        congrArg some (PiNat.mem_wordCylinder_iff.mp (hcyl₁ n₀) 0 hn₀).symm
    have hphi_ge : ∀ {n : ℕ}, n₀ ≤ n →
        (φ₁ (prefixWord (prependTag b₁ p) n))[0]? = some (q₁ 0) := fun hn ↦
      hφ₁_mono.getElem?_eq_some (prefixWord_isPrefix_iff.mpr hn) hq0
    have hpfx : ∀ {n : ℕ}, 1 ≤ n →
        prefixWord (prependTag b₁ p) n = b₁ :: prefixWord p (n - 1) := fun {n} hn ↦ by
      refine List.ext_getElem (by simp; omega) fun i hi _ ↦ ?_
      rw [getElem_prefixWord]
      cases i with
      | zero => exact prependTag_zero b₁ p
      | succ i =>
        rw [List.getElem_cons_succ, getElem_prefixWord, prependTag_succ]
    have hphi_eq : ∀ {n : ℕ}, n₀ ≤ n → 1 ≤ n →
        φ_bridge (prefixWord (prependTag b₁ p) n) =
          q₁ 0 :: prefixWord p (n - 1) := fun hn₁ hn₂ ↦ by
      dsimp only [φ_bridge]
      rw [hphi_ge hn₁, hpfx hn₂]
      rfl
    refine ⟨fun k ↦ ⟨max n₀ (k + 1), by
      rw [hphi_eq (le_max_left _ _) (le_trans (by omega) (le_max_right _ _))]
      simp only [List.length_cons, length_prefixWord]
      omega⟩, fun n ↦ ?_⟩
    rw [PiNat.mem_wordCylinder_iff]
    intro k hk
    have hcases : (φ₁ (prefixWord (prependTag b₁ p) n))[0]? = none ∨
        (φ₁ (prefixWord (prependTag b₁ p) n))[0]? = some (q₁ 0) := by
      cases hφn : (φ₁ (prefixWord (prependTag b₁ p) n))[0]? with
      | none => exact Or.inl rfl
      | some b₂' =>
        right
        have h1 := hφ₁_mono.getElem?_eq_some
          (prefixWord_isPrefix_iff.mpr (le_max_right n₀ n)) hφn
        have h2 := hphi_ge (le_max_left n₀ n)
        rw [Option.some.inj (h1.symm.trans h2)]
    rcases hcases with hnone | hsome
    · exfalso
      dsimp only [φ_bridge] at hk
      rw [hnone] at hk
      simp at hk
    · by_cases hn_pos : 1 ≤ n
      · have hbridge_eq : φ_bridge (prefixWord (prependTag b₁ p) n) =
            q₁ 0 :: prefixWord p (n - 1) := by
          dsimp only [φ_bridge]
          rw [hsome, hpfx hn_pos]
          rfl
        simp only [hbridge_eq] at hk ⊢
        cases k with
        | zero => simp [prependTag_zero]
        | succ k =>
          simp only [List.getElem_cons_succ, List.length_cons,
            Nat.add_lt_add_iff_right, length_prefixWord] at hk ⊢
          rw [getElem_prefixWord, prependTag_succ]
      · exfalso
        have hn0 : n = 0 := by omega
        subst hn0
        have hlen0 : (prefixWord (prependTag b₁ p) 0)[0]? = none :=
          List.getElem?_eq_none (by simp)
        dsimp only [φ_bridge] at hk
        rw [hsome, hlen0] at hk
        simp at hk
  obtain ⟨r, hr_mem, hb₃, hxb₃, hsub₂₃⟩ := hF₂₃ (q₁ 0) hb₂ p x hxp hxb₂
  exact ⟨r, Part.mem_bind hbridge_mem hr_mem, hb₃, hxb₃, hsub₂₃.trans hsub₁₂⟩

/-- Reflexivity of `NoginaEquiv`. -/
@[refl]
theorem NoginaEquiv.refl {X : Type*} (ρ : MultiRepresentation X) (S : NumberedSubbasis X) :
    NoginaEquiv ρ S S := ⟨NoginaCoarser.refl ρ S, NoginaCoarser.refl ρ S⟩

/-- Symmetry of `NoginaEquiv`. -/
@[symm]
theorem NoginaEquiv.symm {X : Type*} {ρ : MultiRepresentation X} {S₁ S₂ : NumberedSubbasis X}
    (h : NoginaEquiv ρ S₁ S₂) : NoginaEquiv ρ S₂ S₁ := ⟨h.2, h.1⟩

/-- Transitivity of `NoginaEquiv`. -/
theorem NoginaEquiv.trans {X : Type*} {ρ : MultiRepresentation X} {S₁ S₂ S₃ : NumberedSubbasis X}
    (h₁₂ : NoginaEquiv ρ S₁ S₂) (h₂₃ : NoginaEquiv ρ S₂ S₃) : NoginaEquiv ρ S₁ S₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.trans h₁₂.2⟩

/-- Nogina coarseness implies classical topological coarseness (`S₂.generatedTopology ≤
S₁.generatedTopology`). -/
theorem NoginaCoarser.generatedTopology_le {X : Type*} {ρ : MultiRepresentation X}
    {S₁ S₂ : NumberedSubbasis X} (h : NoginaCoarser ρ S₁ S₂) :
    S₂.generatedTopology ≤ S₁.generatedTopology := by
  obtain ⟨F, _, hF⟩ := h
  rw [S₁.generatedTopology_def]
  refine le_generateFrom fun U hU ↦ ?_
  obtain ⟨b₁, hb₁, rfl⟩ := S₁.mem_sets_iff_exists_dom.mp hU
  let _ : TopologicalSpace X := S₂.generatedTopology
  refine isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_
  obtain ⟨p, hxp⟩ := ρ.exists_mem x
  obtain ⟨q, _, hb₂, hxb₂, hsub⟩ := hF b₁ hb₁ p x hxp hx
  exact ⟨S₂.setAt (q 0) hb₂, hsub, S₂.isOpen_setAt_generatedTopology hb₂, hxb₂⟩

/-- Nogina-equivalent numbered subbases generate the exact same topology. -/
theorem NoginaEquiv.generatedTopology_eq {X : Type*} {ρ : MultiRepresentation X}
    {S₁ S₂ : NumberedSubbasis X} (h : NoginaEquiv ρ S₁ S₂) :
    S₁.generatedTopology = S₂.generatedTopology :=
  le_antisymm h.2.generatedTopology_le h.1.generatedTopology_le

/-- Non-vacuity witness: any subbasis `S` and its empty-set totalization `S.totalize` are
Nogina-equivalent relative to any multi-representation `ρ`. -/
theorem noginaEquiv_self_totalize {X : Type*} (ρ : MultiRepresentation X)
    (S : NumberedSubbasis X) : NoginaEquiv ρ S S.totalize := by
  refine ⟨⟨PFun.id (ℕ → ℕ), IsType2Computable.id, fun b₁ hb₁ p x _ hxb₁ ↦ ?_⟩,
    ⟨PFun.id (ℕ → ℕ), IsType2Computable.id, fun b₁ hb₁ p x _ hxb₁ ↦ ?_⟩⟩
  · have ht : prependTag b₁ p 0 ∈ S.totalize.dom := S.dom_totalize.symm ▸ trivial
    have hset : S.totalize.setAt (prependTag b₁ p 0) ht = S.setAt b₁ hb₁ := by
      have h0 : prependTag b₁ p 0 = b₁ := prependTag_zero b₁ p
      have hbt : b₁ ∈ S.totalize.dom := S.dom_totalize.symm ▸ trivial
      exact (setAt_eq_of_eq S.totalize h0 ht hbt).trans (S.setAt_totalize_of_mem hb₁ hbt)
    exact ⟨prependTag b₁ p, Part.mem_some _, ht, hset ▸ hxb₁, hset.subset⟩
  · have hb₁_dom : b₁ ∈ S.dom := by
      by_contra hnot
      rw [S.setAt_totalize_of_notMem hnot hb₁] at hxb₁
      exact hxb₁
    have h0 : prependTag b₁ p 0 = b₁ := prependTag_zero b₁ p
    have ht : prependTag b₁ p 0 ∈ S.dom := h0.symm ▸ hb₁_dom
    have hset : S.setAt (prependTag b₁ p 0) ht = S.totalize.setAt b₁ hb₁ :=
      (setAt_eq_of_eq S h0 ht hb₁_dom).trans (S.setAt_totalize_of_mem hb₁_dom hb₁).symm
    exact ⟨prependTag b₁ p, Part.mem_some _, ht, hset ▸ hxb₁, hset.subset⟩

/-! ## Section 7.2: Representation-equivalent subbases (Defs 7.7–7.8, Lems 7.9–7.10) -/

/-- Extension of a binary relation `r` on `ℕ` to finite lists (`NoteRPZ.tex` L1536–1538):
`l₁ ⊆̊ l₂ ↔ ∀ b' ∈ l₂, ∃ b ∈ l₁, r b b'`. -/
def ListStrongRel (r : ℕ → ℕ → Prop) (l₁ l₂ : List ℕ) : Prop :=
  ∀ b' ∈ l₂, ∃ b ∈ l₁, r b b'

theorem listStrongRel_def (r : ℕ → ℕ → Prop) (l₁ l₂ : List ℕ) :
    ListStrongRel r l₁ l₂ = ∀ b' ∈ l₂, ∃ b ∈ l₁, r b b' := by rfl

@[grind =]
theorem listStrongRel_iff {r : ℕ → ℕ → Prop} {l₁ l₂ : List ℕ} :
    ListStrongRel r l₁ l₂ ↔ ∀ b' ∈ l₂, ∃ b ∈ l₁, r b b' := Iff.rfl

@[simp]
theorem listStrongRel_singleton_right {r : ℕ → ℕ → Prop} {l : List ℕ} {d : ℕ} :
    ListStrongRel r l [d] ↔ ∃ b ∈ l, r b d := by
  simp [ListStrongRel]

/-- Finite intersection `β(b₁) ∩ ... ∩ β(bₙ)` of sets indexed by a list `l` in `S.dom`;
the empty list evaluates to `Set.univ` (`NoteRPZ.tex` L1551–1552). -/
def listInter {X : Type*} (S : NumberedSubbasis X) (l : List ℕ)
    (hl : ∀ b ∈ l, b ∈ S.dom) : Set X :=
  ⋂ b : {b : ℕ // b ∈ l}, S.setAt b.1 (hl b.1 b.2)

theorem listInter_def {X : Type*} (S : NumberedSubbasis X) (l : List ℕ)
    (hl : ∀ b ∈ l, b ∈ S.dom) :
    listInter S l hl = ⋂ b : {b : ℕ // b ∈ l}, S.setAt b.1 (hl b.1 b.2) := by rfl

@[simp, grind =]
theorem mem_listInter_iff {X : Type*} {S : NumberedSubbasis X} {l : List ℕ}
    {hl : ∀ b ∈ l, b ∈ S.dom} {x : X} :
    x ∈ listInter S l hl ↔ ∀ (b : ℕ) (hb : b ∈ l), x ∈ S.setAt b (hl b hb) := by
  simp only [listInter, Set.mem_iInter, Subtype.forall]

@[simp]
theorem listInter_nil {X : Type*} (S : NumberedSubbasis X) (h0 : ∀ b ∈ ([] : List ℕ), b ∈ S.dom) :
    listInter S [] h0 = Set.univ := by
  ext x; simp

theorem isOpen_listInter_generatedTopology {X : Type*} (S : NumberedSubbasis X) (l : List ℕ)
    (hl : ∀ b ∈ l, b ∈ S.dom) :
    @IsOpen X S.generatedTopology (listInter S l hl) := by
  let _ : TopologicalSpace X := S.generatedTopology
  exact isOpen_iInter_of_finite fun b ↦ S.isOpen_setAt_generatedTopology (hl b.1 b.2)

/-- Representation coarseness (`NoteRPZ.tex` Definition 7.7, L1540–1560): `(S₁, r₁)` is
representation coarser than `(S₂, r₂)` via a computable partial map `f : List ℕ →. List ℕ` defined
on all nonempty-intersection lists in `S₂.dom*`, producing oversets in `S₁.dom*` and preserving
strong neighborhood bases. -/
def IsRepCoarser {X : Type*} (S₁ : NumberedSubbasis X) (r₁ : ℕ → ℕ → Prop)
    (S₂ : NumberedSubbasis X) (r₂ : ℕ → ℕ → Prop) : Prop :=
  ∃ f : List ℕ →. List ℕ, Partrec f ∧
    (∀ (u : List ℕ) (hu : ∀ b ∈ u, b ∈ S₂.dom), (listInter S₂ u hu).Nonempty →
      ∃ v ∈ f u, ∃ hv : ∀ d ∈ v, d ∈ S₁.dom, listInter S₂ u hu ⊆ listInter S₁ v hv) ∧
    (∀ (x : X) (d : ℕ) (hd : d ∈ S₁.dom), x ∈ S₁.setAt d hd →
      ∀ b : ℕ → ℕ, S₂.IsStrongNhdsBasis r₂ x (Set.range b) →
        ∃ k : ℕ, ∀ n ≥ k, ∃ v ∈ f (prefixWord b n), ListStrongRel r₁ v [d])

theorem isRepCoarser_def {X : Type*} (S₁ : NumberedSubbasis X) (r₁ : ℕ → ℕ → Prop)
    (S₂ : NumberedSubbasis X) (r₂ : ℕ → ℕ → Prop) :
    IsRepCoarser S₁ r₁ S₂ r₂ =
      ∃ f : List ℕ →. List ℕ, Partrec f ∧
        (∀ (u : List ℕ) (hu : ∀ b ∈ u, b ∈ S₂.dom), (listInter S₂ u hu).Nonempty →
          ∃ v ∈ f u, ∃ hv : ∀ d ∈ v, d ∈ S₁.dom, listInter S₂ u hu ⊆ listInter S₁ v hv) ∧
        (∀ (x : X) (d : ℕ) (hd : d ∈ S₁.dom), x ∈ S₁.setAt d hd →
          ∀ b : ℕ → ℕ, S₂.IsStrongNhdsBasis r₂ x (Set.range b) →
            ∃ k : ℕ, ∀ n ≥ k, ∃ v ∈ f (prefixWord b n), ListStrongRel r₁ v [d]) := by rfl

@[grind =]
theorem isRepCoarser_iff {X : Type*} {S₁ : NumberedSubbasis X} {r₁ : ℕ → ℕ → Prop}
    {S₂ : NumberedSubbasis X} {r₂ : ℕ → ℕ → Prop} :
    IsRepCoarser S₁ r₁ S₂ r₂ ↔
      ∃ f : List ℕ →. List ℕ, Partrec f ∧
        (∀ (u : List ℕ) (hu : ∀ b ∈ u, b ∈ S₂.dom), (listInter S₂ u hu).Nonempty →
          ∃ v ∈ f u, ∃ hv : ∀ d ∈ v, d ∈ S₁.dom, listInter S₂ u hu ⊆ listInter S₁ v hv) ∧
        (∀ (x : X) (d : ℕ) (hd : d ∈ S₁.dom), x ∈ S₁.setAt d hd →
          ∀ b : ℕ → ℕ, S₂.IsStrongNhdsBasis r₂ x (Set.range b) →
            ∃ k : ℕ, ∀ n ≥ k, ∃ v ∈ f (prefixWord b n), ListStrongRel r₁ v [d]) := Iff.rfl

/-- Representation equivalence (`NoteRPZ.tex` Definition 7.7, L1561–1564). -/
def IsRepEquiv {X : Type*} (S₁ : NumberedSubbasis X) (r₁ : ℕ → ℕ → Prop)
    (S₂ : NumberedSubbasis X) (r₂ : ℕ → ℕ → Prop) : Prop :=
  IsRepCoarser S₁ r₁ S₂ r₂ ∧ IsRepCoarser S₂ r₂ S₁ r₁

theorem isRepEquiv_def {X : Type*} (S₁ : NumberedSubbasis X) (r₁ : ℕ → ℕ → Prop)
    (S₂ : NumberedSubbasis X) (r₂ : ℕ → ℕ → Prop) :
    IsRepEquiv S₁ r₁ S₂ r₂ = (IsRepCoarser S₁ r₁ S₂ r₂ ∧ IsRepCoarser S₂ r₂ S₁ r₁) := by rfl

@[grind =]
theorem isRepEquiv_iff {X : Type*} {S₁ : NumberedSubbasis X} {r₁ : ℕ → ℕ → Prop}
    {S₂ : NumberedSubbasis X} {r₂ : ℕ → ℕ → Prop} :
    IsRepEquiv S₁ r₁ S₂ r₂ ↔ IsRepCoarser S₁ r₁ S₂ r₂ ∧ IsRepCoarser S₂ r₂ S₁ r₁ := Iff.rfl

/-- Uniform representation coarseness (`NoteRPZ.tex` Definition 7.8, L1573–1592). -/
def IsUniformlyRepCoarser {X : Type*} (S₁ : NumberedSubbasis X) (r₁ : ℕ → ℕ → Prop)
    (S₂ : NumberedSubbasis X) (r₂ : ℕ → ℕ → Prop) : Prop :=
  ∃ f : List ℕ →. List ℕ, Partrec f ∧
    (∀ (u : List ℕ) (hu : ∀ b ∈ u, b ∈ S₂.dom), (listInter S₂ u hu).Nonempty →
      ∃ v ∈ f u, ∃ hv : ∀ d ∈ v, d ∈ S₁.dom, listInter S₂ u hu ⊆ listInter S₁ v hv) ∧
    (∀ (x : X) (d : ℕ) (hd : d ∈ S₁.dom), x ∈ S₁.setAt d hd →
      ∃ (u : List ℕ) (hu : ∀ b ∈ u, b ∈ S₂.dom), x ∈ listInter S₂ u hu ∧
        ∀ (u' : List ℕ) (hu' : ∀ b ∈ u', b ∈ S₂.dom), (listInter S₂ u' hu').Nonempty →
          ListStrongRel r₂ u' u → ∃ v ∈ f u', ListStrongRel r₁ v [d])

theorem isUniformlyRepCoarser_def {X : Type*} (S₁ : NumberedSubbasis X) (r₁ : ℕ → ℕ → Prop)
    (S₂ : NumberedSubbasis X) (r₂ : ℕ → ℕ → Prop) :
    IsUniformlyRepCoarser S₁ r₁ S₂ r₂ =
      ∃ f : List ℕ →. List ℕ, Partrec f ∧
        (∀ (u : List ℕ) (hu : ∀ b ∈ u, b ∈ S₂.dom), (listInter S₂ u hu).Nonempty →
          ∃ v ∈ f u, ∃ hv : ∀ d ∈ v, d ∈ S₁.dom, listInter S₂ u hu ⊆ listInter S₁ v hv) ∧
        (∀ (x : X) (d : ℕ) (hd : d ∈ S₁.dom), x ∈ S₁.setAt d hd →
          ∃ (u : List ℕ) (hu : ∀ b ∈ u, b ∈ S₂.dom), x ∈ listInter S₂ u hu ∧
            ∀ (u' : List ℕ) (hu' : ∀ b ∈ u', b ∈ S₂.dom), (listInter S₂ u' hu').Nonempty →
              ListStrongRel r₂ u' u → ∃ v ∈ f u', ListStrongRel r₁ v [d]) := by rfl

@[grind =]
theorem isUniformlyRepCoarser_iff {X : Type*} {S₁ : NumberedSubbasis X} {r₁ : ℕ → ℕ → Prop}
    {S₂ : NumberedSubbasis X} {r₂ : ℕ → ℕ → Prop} :
    IsUniformlyRepCoarser S₁ r₁ S₂ r₂ ↔
      ∃ f : List ℕ →. List ℕ, Partrec f ∧
        (∀ (u : List ℕ) (hu : ∀ b ∈ u, b ∈ S₂.dom), (listInter S₂ u hu).Nonempty →
          ∃ v ∈ f u, ∃ hv : ∀ d ∈ v, d ∈ S₁.dom, listInter S₂ u hu ⊆ listInter S₁ v hv) ∧
        (∀ (x : X) (d : ℕ) (hd : d ∈ S₁.dom), x ∈ S₁.setAt d hd →
          ∃ (u : List ℕ) (hu : ∀ b ∈ u, b ∈ S₂.dom), x ∈ listInter S₂ u hu ∧
            ∀ (u' : List ℕ) (hu' : ∀ b ∈ u', b ∈ S₂.dom), (listInter S₂ u' hu').Nonempty →
              ListStrongRel r₂ u' u → ∃ v ∈ f u', ListStrongRel r₁ v [d]) := Iff.rfl

/-- Uniform representation equivalence (`NoteRPZ.tex` Definition 7.8, L1593–1597). -/
def IsUniformlyRepEquiv {X : Type*} (S₁ : NumberedSubbasis X) (r₁ : ℕ → ℕ → Prop)
    (S₂ : NumberedSubbasis X) (r₂ : ℕ → ℕ → Prop) : Prop :=
  IsUniformlyRepCoarser S₁ r₁ S₂ r₂ ∧ IsUniformlyRepCoarser S₂ r₂ S₁ r₁

theorem isUniformlyRepEquiv_def {X : Type*} (S₁ : NumberedSubbasis X) (r₁ : ℕ → ℕ → Prop)
    (S₂ : NumberedSubbasis X) (r₂ : ℕ → ℕ → Prop) :
    IsUniformlyRepEquiv S₁ r₁ S₂ r₂ =
      (IsUniformlyRepCoarser S₁ r₁ S₂ r₂ ∧ IsUniformlyRepCoarser S₂ r₂ S₁ r₁) := by rfl

@[grind =]
theorem isUniformlyRepEquiv_iff {X : Type*} {S₁ : NumberedSubbasis X} {r₁ : ℕ → ℕ → Prop}
    {S₂ : NumberedSubbasis X} {r₂ : ℕ → ℕ → Prop} :
    IsUniformlyRepEquiv S₁ r₁ S₂ r₂ ↔
      IsUniformlyRepCoarser S₁ r₁ S₂ r₂ ∧ IsUniformlyRepCoarser S₂ r₂ S₁ r₁ := Iff.rfl

/-- **Lemma 7.9** (`NoteRPZ.tex` L1601–1608): uniform representation coarseness implies
representation coarseness. -/
theorem IsUniformlyRepCoarser.isRepCoarser {X : Type*} {S₁ : NumberedSubbasis X}
    {r₁ : ℕ → ℕ → Prop} {S₂ : NumberedSubbasis X} {r₂ : ℕ → ℕ → Prop}
    (h : IsUniformlyRepCoarser S₁ r₁ S₂ r₂) : IsRepCoarser S₁ r₁ S₂ r₂ := by
  obtain ⟨f, hf_part, hf_sub, hf_unif⟩ := h
  refine ⟨f, hf_part, hf_sub, fun x d hd hxd b hb_nhds ↦ ?_⟩
  obtain ⟨⟨hb_dom, hb_mem⟩, hb_ref⟩ := S₂.isStrongNhdsBasis_iff.mp hb_nhds
  obtain ⟨u, hu, hxu, hu_ref⟩ := hf_unif x d hd hxd
  have hprefix_k : ∀ l : List ℕ, (∀ i ∈ l, ∃ j : ℕ, r₂ (b j) i) →
      ∃ k : ℕ, ∀ i ∈ l, ∃ j < k, r₂ (b j) i := fun l ↦ by
    induction l with
    | nil => intro _; exact ⟨0, fun _ hi ↦ absurd hi (List.not_mem_nil)⟩
    | cons a l ih =>
      intro hall
      obtain ⟨j₀, hj₀⟩ := hall a List.mem_cons_self
      obtain ⟨k₁, hk₁⟩ := ih fun i hi ↦ hall i (List.mem_cons_of_mem a hi)
      refine ⟨max (j₀ + 1) k₁, fun i hi ↦ ?_⟩
      rcases List.mem_cons.mp hi with rfl | hi'
      · exact ⟨j₀, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _), hj₀⟩
      · obtain ⟨j, hj_lt, hjr⟩ := hk₁ i hi'
        exact ⟨j, lt_of_lt_of_le hj_lt (le_max_right _ _), hjr⟩
  obtain ⟨k, hk⟩ := hprefix_k u fun i hi ↦ by
    obtain ⟨b', ⟨j, rfl⟩, hjr⟩ := hb_ref i (hu i hi) ((mem_listInter_iff.mp hxu) i hi)
    exact ⟨j, hjr⟩
  refine ⟨k, fun n hn ↦ ?_⟩
  have hpref_dom : ∀ c ∈ prefixWord b n, c ∈ S₂.dom := fun c hc ↦ by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    rw [getElem_prefixWord b n j hj]
    exact hb_dom (Set.mem_range_self j)
  have hx_pref : x ∈ listInter S₂ (prefixWord b n) hpref_dom :=
    mem_listInter_iff.mpr fun c hc ↦ by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
      exact setAt_eq_of_eq S₂ (getElem_prefixWord b n j hj).symm _ _ ▸
        hb_mem (b j) (Set.mem_range_self j)
  have hrel : ListStrongRel r₂ (prefixWord b n) u := fun i hi ↦ by
    obtain ⟨j, hj_lt, hjr⟩ := hk i hi
    have hjn : j < (prefixWord b n).length := by
      rw [length_prefixWord]; exact lt_of_lt_of_le hj_lt hn
    refine ⟨b j, ?_, hjr⟩
    rw [← getElem_prefixWord b n j hjn]
    exact List.getElem_mem hjn
  exact hu_ref (prefixWord b n) hpref_dom ⟨x, hx_pref⟩ hrel

/-- **Lemma 7.9 (equivalence)** (`NoteRPZ.tex` L1606–1608): uniform representation equivalence
implies representation equivalence. -/
theorem IsUniformlyRepEquiv.isRepEquiv {X : Type*} {S₁ : NumberedSubbasis X} {r₁ : ℕ → ℕ → Prop}
    {S₂ : NumberedSubbasis X} {r₂ : ℕ → ℕ → Prop}
    (h : IsUniformlyRepEquiv S₁ r₁ S₂ r₂) : IsRepEquiv S₁ r₁ S₂ r₂ :=
  ⟨h.1.isRepCoarser, h.2.isRepCoarser⟩

/-- Reflexivity of `IsUniformlyRepCoarser` for any subbasis and relation. -/
theorem IsUniformlyRepCoarser.refl {X : Type*} (S : NumberedSubbasis X) (r : ℕ → ℕ → Prop) :
    IsUniformlyRepCoarser S r S r := by
  refine ⟨Part.some, Computable.id.partrec, fun u hu _ ↦ ⟨u, Part.mem_some u, hu, Set.Subset.rfl⟩,
    fun x d hd hxd ↦ ⟨[d], fun _ h ↦ List.mem_singleton.mp h ▸ hd, ?_, ?_⟩⟩
  · exact mem_listInter_iff.mpr fun _ h ↦ by
      have heq := List.mem_singleton.mp h; subst heq; exact hxd
  · intro u' _ _ hu'
    obtain ⟨b', hb', hrb'⟩ := listStrongRel_singleton_right.mp hu'
    exact ⟨u', Part.mem_some u', listStrongRel_singleton_right.mpr ⟨b', hb', hrb'⟩⟩

/-- Reflexivity of `IsRepCoarser` for any subbasis and relation. -/
theorem IsRepCoarser.refl {X : Type*} (S : NumberedSubbasis X) (r : ℕ → ℕ → Prop) :
    IsRepCoarser S r S r := by
  refine ⟨Part.some, Computable.id.partrec, fun u hu _ ↦ ⟨u, Part.mem_some u, hu, Set.Subset.rfl⟩,
    fun x d hd hxd b hb_nhds ↦ ?_⟩
  obtain ⟨b', ⟨j, rfl⟩, hjr⟩ := (S.isStrongNhdsBasis_iff.mp hb_nhds).2 d hd hxd
  refine ⟨j + 1, fun n hn ↦ ⟨prefixWord b n, Part.mem_some _, listStrongRel_singleton_right.mpr ?_⟩⟩
  have hjn : j < (prefixWord b n).length := by rw [length_prefixWord]; omega
  refine ⟨b j, ?_, hjr⟩
  rw [← getElem_prefixWord b n j hjn]
  exact List.getElem_mem hjn

/-- Reflexivity of `IsRepEquiv`. -/
theorem IsRepEquiv.refl {X : Type*} (S : NumberedSubbasis X) (r : ℕ → ℕ → Prop) :
    IsRepEquiv S r S r := ⟨IsRepCoarser.refl S r, IsRepCoarser.refl S r⟩

/-- Symmetry of `IsRepEquiv`. -/
@[symm]
theorem IsRepEquiv.symm {X : Type*} {S₁ : NumberedSubbasis X} {r₁ : ℕ → ℕ → Prop}
    {S₂ : NumberedSubbasis X} {r₂ : ℕ → ℕ → Prop} (h : IsRepEquiv S₁ r₁ S₂ r₂) :
    IsRepEquiv S₂ r₂ S₁ r₁ := ⟨h.2, h.1⟩

/-- Symmetry of `IsUniformlyRepEquiv`. -/
@[symm]
theorem IsUniformlyRepEquiv.symm {X : Type*} {S₁ : NumberedSubbasis X} {r₁ : ℕ → ℕ → Prop}
    {S₂ : NumberedSubbasis X} {r₂ : ℕ → ℕ → Prop} (h : IsUniformlyRepEquiv S₁ r₁ S₂ r₂) :
    IsUniformlyRepEquiv S₂ r₂ S₁ r₁ := ⟨h.2, h.1⟩

private theorem exists_stream_strongNhdsBasis {X : Type*} {S : NumberedSubbasis X}
    {r : ℕ → ℕ → Prop} (hcov : S.CoversUniv) (hstrong : S.HasStrongNhdsBases r) (x : X) :
    ∃ b : ℕ → ℕ, S.IsStrongNhdsBasis r x (Set.range b) := by
  obtain ⟨f, hf⟩ := (S.rhoStrong r hcov hstrong).exists_mem x
  exact ⟨f, (S.mem_rhoStrong_iff r hcov hstrong).mp hf⟩

/-- Topological coarseness (`NoteRPZ.tex` L1610–1614): if `(S₁, r₁)` is representation coarser
than `(S₂, r₂)`, then `S₂.generatedTopology ≤ S₁.generatedTopology`. -/
theorem IsRepCoarser.generatedTopology_le {X : Type*} {S₁ : NumberedSubbasis X} {r₁ : ℕ → ℕ → Prop}
    {S₂ : NumberedSubbasis X} {r₂ : ℕ → ℕ → Prop} (h : IsRepCoarser S₁ r₁ S₂ r₂)
    (hr₁ : S₁.IsStrongInclusion r₁) (hcov₂ : S₂.CoversUniv)
    (hstrong₂ : S₂.HasStrongNhdsBases r₂) :
    S₂.generatedTopology ≤ S₁.generatedTopology := by
  obtain ⟨f, _, hf_sub, hf_nhds⟩ := h
  rw [S₁.generatedTopology_def]
  refine le_generateFrom fun U hU ↦ ?_
  obtain ⟨d, hd, rfl⟩ := S₁.mem_sets_iff_exists_dom.mp hU
  let _ : TopologicalSpace X := S₂.generatedTopology
  refine isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_
  obtain ⟨b, hb_nhds⟩ := exists_stream_strongNhdsBasis hcov₂ hstrong₂ x
  obtain ⟨k, hk⟩ := hf_nhds x d hd hx b hb_nhds
  let u := prefixWord b k
  have hu_dom : ∀ c ∈ u, c ∈ S₂.dom := fun c hc ↦ by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    have hget : u[j] = b j := by simp [u]
    rw [hget]
    exact (S₂.isStrongNhdsBasis_iff.mp hb_nhds).1.1 (Set.mem_range_self j)
  have hxu : x ∈ listInter S₂ u hu_dom := mem_listInter_iff.mpr fun c hc ↦ by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    have hget : u[j] = b j := by simp [u]
    exact setAt_eq_of_eq S₂ hget.symm _ _ ▸
      (S₂.isStrongNhdsBasis_iff.mp hb_nhds).1.2 (b j) (Set.mem_range_self j)
  obtain ⟨v, hfv, hv_dom, hv_sub⟩ := hf_sub u hu_dom ⟨x, hxu⟩
  obtain ⟨v', hfv', hrel'⟩ := hk k le_rfl
  obtain ⟨d', hd'_v', hrd'⟩ := listStrongRel_singleton_right.mp hrel'
  rcases Part.mem_unique hfv hfv' with rfl
  refine ⟨listInter S₂ u hu_dom, fun y hy ↦ ?_,
    isOpen_listInter_generatedTopology S₂ u hu_dom, hxu⟩
  exact (S₁.isStrongInclusion_iff.mp hr₁).2 (hv_dom d' hd'_v') hd hrd'
    ((mem_listInter_iff.mp (hv_sub hy)) d' hd'_v')

/-- Representation-equivalent subbases generate the exact same topology. -/
theorem IsRepEquiv.generatedTopology_eq {X : Type*} {S₁ : NumberedSubbasis X} {r₁ : ℕ → ℕ → Prop}
    {S₂ : NumberedSubbasis X} {r₂ : ℕ → ℕ → Prop} (h : IsRepEquiv S₁ r₁ S₂ r₂)
    (hr₁ : S₁.IsStrongInclusion r₁) (hr₂ : S₂.IsStrongInclusion r₂)
    (hcov₁ : S₁.CoversUniv) (hcov₂ : S₂.CoversUniv)
    (hstrong₁ : S₁.HasStrongNhdsBases r₁) (hstrong₂ : S₂.HasStrongNhdsBases r₂) :
    S₁.generatedTopology = S₂.generatedTopology :=
  le_antisymm (h.2.generatedTopology_le hr₂ hcov₁ hstrong₁)
    (h.1.generatedTopology_le hr₁ hcov₂ hstrong₂)

private theorem prependWord_mem_rhoStrong {X : Type*} {S : NumberedSubbasis X} {r : ℕ → ℕ → Prop}
    (hcov : S.CoversUniv) (hstrong : S.HasStrongNhdsBases r) {u : List ℕ}
    (hu : ∀ b ∈ u, b ∈ S.dom) {x : X} (hx : x ∈ listInter S u hu) {g₀ : ℕ → ℕ}
    (hg₀ : x ∈ S.rhoStrong r hcov hstrong g₀) :
    x ∈ S.rhoStrong r hcov hstrong (PiNat.prependWord u g₀) := by
  rw [S.mem_rhoStrong_iff, S.isStrongNhdsBasis_iff] at hg₀ ⊢
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨k, rfl⟩
    by_cases hk : k < u.length
    · rw [PiNat.prependWord_apply_of_lt hk]; exact hu _ (List.getElem_mem hk)
    · rw [← Nat.add_sub_cancel' (not_lt.mp hk), PiNat.prependWord_apply_length_add]
      exact hg₀.1.1 (Set.mem_range_self _)
  · rintro _ ⟨k, rfl⟩
    by_cases hk : k < u.length
    · have hget : PiNat.prependWord u g₀ k = u[k] := PiNat.prependWord_apply_of_lt hk
      exact setAt_eq_of_eq S hget _ (hu _ (List.getElem_mem hk)) ▸
        (mem_listInter_iff.mp hx) u[k] (List.getElem_mem hk)
    · have hget : PiNat.prependWord u g₀ k = g₀ (k - u.length) := by
        rw [← Nat.add_sub_cancel' (not_lt.mp hk), PiNat.prependWord_apply_length_add]
        simp
      exact setAt_eq_of_eq S hget _ (hg₀.1.1 (Set.mem_range_self _)) ▸
        hg₀.1.2 (g₀ (k - u.length)) (Set.mem_range_self _)
  · intro b₁ hb₁ hxb₁
    obtain ⟨_, ⟨k, rfl⟩, hrb⟩ := hg₀.2 b₁ hb₁ hxb₁
    exact ⟨g₀ k, ⟨u.length + k, PiNat.prependWord_apply_length_add u g₀ k⟩, hrb⟩

private theorem list_prefix_flatten {α : Type*} {l₁ l₂ : List (List α)} (h : l₁ <+: l₂) :
    l₁.flatten <+: l₂.flatten := by
  obtain ⟨t, rfl⟩ := h
  rw [List.flatten_append]
  exact List.prefix_append _ _

private theorem mem_list_flatten_of_mem {α : Type*} {L : List (List α)} {l : List α} {a : α}
    (hl : l ∈ L) (ha : a ∈ l) : a ∈ L.flatten :=
  List.mem_flatten.mpr ⟨l, hl, ha⟩

private theorem mem_of_mem_flatten {α : Type*} {L : List (List α)} {a : α}
    (ha : a ∈ L.flatten) : ∃ l ∈ L, a ∈ l :=
  List.mem_flatten.mp ha

/-- **Lemma 7.10** (`NoteRPZ.tex` L1618–1675): `ρ_{β₂}^{⊆̊₂} ≤ ρ_{β₁}^{⊆̊₁}` if and only if
`(S₁, r₁)` is representation coarser than `(S₂, r₂)`. -/
theorem computablyTranslates_rhoStrong_iff_isRepCoarser {X : Type*} {S₁ S₂ : NumberedSubbasis X}
    {r₁ r₂ : ℕ → ℕ → Prop} (hcov₁ : S₁.CoversUniv) (hcov₂ : S₂.CoversUniv)
    (hstrong₁ : S₁.HasStrongNhdsBases r₁) (hstrong₂ : S₂.HasStrongNhdsBases r₂) :
    ComputablyTranslates (S₂.rhoStrong r₂ hcov₂ hstrong₂) (S₁.rhoStrong r₁ hcov₁ hstrong₁) ↔
      IsRepCoarser S₁ r₁ S₂ r₂ := by
  constructor
  · intro htrans
    obtain ⟨F, hF_comp, hF_sub⟩ := computablyTranslates_iff_subset.mp htrans
    obtain ⟨φ, hφ_comp, hφ_mono, rfl⟩ := isType2Computable_iff.mp hF_comp
    refine ⟨fun u ↦ Part.some (φ u), hφ_comp.partrec, fun u hu hne ↦ ?_, fun x d hd hxd b hb ↦ ?_⟩
    · have hdom_u : ∀ x ∈ listInter S₂ u hu, ∀ a ∈ φ u, a ∈ S₁.dom := fun x hx a ha ↦ by
        obtain ⟨g₀, hg₀⟩ := (S₂.rhoStrong r₂ hcov₂ hstrong₂).exists_mem x
        let g := PiNat.prependWord u g₀
        have hxg : x ∈ S₂.rhoStrong r₂ hcov₂ hstrong₂ g :=
          prependWord_mem_rhoStrong hcov₂ hstrong₂ hu hx hg₀
        obtain ⟨q, hq_eval, hq_sub⟩ :=
          hF_sub g ((S₂.rhoStrong r₂ hcov₂ hstrong₂).mem_dom_iff.mpr ⟨x, hxg⟩)
        have hxq := hq_sub hxg
        rw [S₁.mem_rhoStrong_iff, S₁.isStrongNhdsBasis_iff] at hxq
        have hcyl := (hφ_mono.mem_evalWordMachine_iff.mp hq_eval).2 u.length
        have hpfx : prefixWord g u.length = u := List.ext_getElem (by simp) fun i hi _ ↦ by
          rw [getElem_prefixWord]
          exact PiNat.prependWord_apply_of_lt (by simpa using hi)
        rw [hpfx] at hcyl
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
        have hqi := PiNat.mem_wordCylinder_iff.mp hcyl i hi
        rw [← hqi]
        exact hxq.1.1 (Set.mem_range_self i)
      obtain ⟨x₀, hx₀⟩ := hne
      have hv_dom := hdom_u x₀ hx₀
      refine ⟨φ u, Part.mem_some _, hv_dom, fun y hy ↦ ?_⟩
      obtain ⟨g₀, hg₀⟩ := (S₂.rhoStrong r₂ hcov₂ hstrong₂).exists_mem y
      let g := PiNat.prependWord u g₀
      have hyg : y ∈ S₂.rhoStrong r₂ hcov₂ hstrong₂ g :=
        prependWord_mem_rhoStrong hcov₂ hstrong₂ hu hy hg₀
      obtain ⟨q, hq_eval, hq_sub⟩ :=
        hF_sub g ((S₂.rhoStrong r₂ hcov₂ hstrong₂).mem_dom_iff.mpr ⟨y, hyg⟩)
      have hyq := hq_sub hyg
      rw [S₁.mem_rhoStrong_iff, S₁.isStrongNhdsBasis_iff] at hyq
      have hcyl := (hφ_mono.mem_evalWordMachine_iff.mp hq_eval).2 u.length
      have hpfx : prefixWord g u.length = u := List.ext_getElem (by simp) fun i hi _ ↦ by
        rw [getElem_prefixWord]
        exact PiNat.prependWord_apply_of_lt (by simpa using hi)
      rw [hpfx] at hcyl
      rw [mem_listInter_iff]
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      have hqi := PiNat.mem_wordCylinder_iff.mp hcyl i hi
      exact setAt_eq_of_eq S₁ hqi.symm (hv_dom _ ha) _ ▸ hyq.1.2 (q i) (Set.mem_range_self i)
    · have hxb : x ∈ S₂.rhoStrong r₂ hcov₂ hstrong₂ b := by
        rwa [S₂.mem_rhoStrong_iff]
      obtain ⟨q, hq_eval, hq_sub⟩ :=
        hF_sub b ((S₂.rhoStrong r₂ hcov₂ hstrong₂).mem_dom_iff.mpr ⟨x, hxb⟩)
      have hxq := hq_sub hxb
      rw [S₁.mem_rhoStrong_iff, S₁.isStrongNhdsBasis_iff] at hxq
      obtain ⟨d', ⟨j₀, rfl⟩, hrd'⟩ := hxq.2 d hd hxd
      obtain ⟨hlen, hcyl⟩ := hφ_mono.mem_evalWordMachine_iff.mp hq_eval
      obtain ⟨k, hk⟩ := hlen j₀
      refine ⟨k, fun n hn ↦ ⟨φ (prefixWord b n), Part.mem_some _, ?_⟩⟩
      have hkn : j₀ < (φ (prefixWord b n)).length :=
        lt_of_lt_of_le hk (hφ_mono.monotone_length_prefixWord b hn)
      have hq_j₀ : (φ (prefixWord b n))[j₀] = q j₀ :=
        (PiNat.mem_wordCylinder_iff.mp (hcyl n) j₀ hkn).symm
      exact listStrongRel_singleton_right.mpr
        ⟨q j₀, hq_j₀ ▸ List.getElem_mem hkn, hrd'⟩
  · rintro ⟨f, hf_part, hf_sub, hf_nhds⟩
    obtain ⟨cf, hcf⟩ := exists_code_of_partrec_den hf_part
    let outAt : List ℕ → ℕ → Option (List ℕ) := fun (w : List ℕ) (n : ℕ) ↦
      (Nat.Partrec.Code.evaln w.length cf (Encodable.encode (w.take n))).map
        (Denumerable.ofNat (List ℕ))
    let stopIdx : List ℕ → ℕ := fun w ↦
      (List.range w.length).findIdx fun n ↦ !(outAt w n).isSome
    let φ : List ℕ → List ℕ := fun w ↦
      ((List.range (stopIdx w)).map fun n ↦ (outAt w n).getD []).flatten
    have houtAt_comp : Computable₂ outAt := by
      have hevaln : Computable₂ (fun (w : List ℕ) (n : ℕ) ↦
          Nat.Partrec.Code.evaln w.length cf (Encodable.encode (w.take n))) :=
        Computable₂.mk <| Nat.Partrec.Code.primrec_evaln.to_comp.comp
          (((Computable.list_length.comp Computable.fst).pair (Computable.const cf)).pair
            (Computable.encode.comp
              (Primrec.list_take.to_comp.comp Computable.snd Computable.fst)))
      exact Computable₂.mk <| Computable.option_map (Computable₂.comp hevaln Computable.fst
        Computable.snd) ((Computable.ofNat (List ℕ)).comp Computable.snd).to₂
    have hstop_comp : Computable stopIdx := by
      have hbools : Computable fun w : List ℕ ↦
          (List.range w.length).map fun n ↦ !(outAt w n).isSome :=
        Computable.list_map (Primrec.list_range.to_comp.comp Computable.list_length)
          (Computable₂.mk <| Primrec.not.to_comp.comp
            (Primrec.option_isSome.to_comp.comp
              (Computable₂.comp houtAt_comp Computable.fst Computable.snd)))
      have hfind : Primrec fun bs : List Bool ↦ bs.findIdx id :=
        Primrec.list_findIdx Primrec.id Primrec.snd.to₂
      refine (hfind.to_comp.comp hbools).of_eq fun w ↦ ?_
      dsimp only [stopIdx]
      induction List.range w.length with
      | nil => rfl
      | cons a l ih =>
        simp only [List.map_cons, List.findIdx_cons, id_eq]
        cases !(outAt w a).isSome <;> simp
    have hφ_comp : Computable φ :=
      Primrec.list_flatten.to_comp.comp
        (Computable.list_map (Primrec.list_range.to_comp.comp hstop_comp)
          (Computable₂.mk <| Primrec.option_getD.to_comp.comp
            (Computable₂.comp houtAt_comp Computable.fst Computable.snd) (Computable.const [])))
    have hstop_le : ∀ w : List ℕ, stopIdx w ≤ w.length := fun w ↦
      (List.findIdx_le_length (xs := List.range w.length)).trans_eq List.length_range
    have houtAt_lt_stop : ∀ {w : List ℕ} {n : ℕ}, n < stopIdx w → (outAt w n).isSome = true :=
      fun {w n} hn ↦ by simpa using List.not_of_lt_findIdx hn
    have houtAt_take_eq : ∀ {u v : List ℕ} {n : ℕ}, u <+: v → n ≤ u.length →
        outAt u n = outAt v n ∨ outAt u n = none := fun {u v n} huv hnu ↦ by
      have htake : v.take n = u.take n := by
        obtain ⟨t, rfl⟩ := huv; exact List.take_append_of_le_length hnu
      cases hu : Nat.Partrec.Code.evaln u.length cf (Encodable.encode (u.take n)) with
      | none => right; simp [outAt, hu]
      | some e =>
        left
        have hv : Nat.Partrec.Code.evaln v.length cf (Encodable.encode (u.take n)) = some e :=
          Option.mem_def.mp (Nat.Partrec.Code.evaln_mono huv.length_le hu)
        simp [outAt, hu, htake, hv]
    have hφ_mono : IsPrefixMonotone φ := by
      rw [isPrefixMonotone_iff]
      intro u v huv
      have hstop_uv : stopIdx u ≤ stopIdx v := by
        by_contra hlt; push Not at hlt
        have hlt_u : stopIdx v < (List.range u.length).length :=
          lt_of_lt_of_le hlt (by simpa using hstop_le u)
        have hlt_v : stopIdx v < (List.range v.length).length :=
          lt_of_lt_of_le hlt_u (by simpa using huv.length_le)
        have hf_v := List.findIdx_getElem (w := hlt_v)
        simp only [List.getElem_range, Bool.not_eq_true'] at hf_v
        have hsome_u := houtAt_lt_stop hlt
        have hle_u : stopIdx v ≤ u.length := le_of_lt (lt_of_lt_of_le hlt (hstop_le u))
        rcases houtAt_take_eq huv hle_u with heq | hnone
        · rw [heq, hf_v] at hsome_u; cases hsome_u
        · rw [hnone] at hsome_u; cases hsome_u
      have hrange : List.range (stopIdx v) =
          List.range (stopIdx u) ++
            List.map (stopIdx u + ·) (List.range (stopIdx v - stopIdx u)) := by
        rw [← Nat.add_sub_cancel' hstop_uv, List.range_add]
        simp
      have hmap_pref :
          ((List.range (stopIdx u)).map fun n ↦ (outAt u n).getD []) <+:
            ((List.range (stopIdx v)).map fun n ↦ (outAt v n).getD []) := by
        rw [hrange, List.map_append]
        have hcongr :
            ((List.range (stopIdx u)).map fun n ↦ (outAt u n).getD []) =
              ((List.range (stopIdx u)).map fun n ↦ (outAt v n).getD []) := by
          refine List.map_congr_left fun n hn ↦ ?_
          have hn_stop := List.mem_range.mp hn
          have hn_u : n ≤ u.length := le_of_lt (lt_of_lt_of_le hn_stop (hstop_le u))
          rcases houtAt_take_eq huv hn_u with heq | hnone
          · rw [heq]
          · have hs := houtAt_lt_stop hn_stop
            rw [hnone] at hs; cases hs
        rw [hcongr]
        exact List.prefix_append _ _
      exact list_prefix_flatten hmap_pref
    refine computablyTranslates_iff_subset.mpr ⟨evalWordMachine φ,
      isType2Computable_iff.mpr ⟨φ, hφ_comp, hφ_mono, rfl⟩, fun g hg ↦ ?_⟩
    obtain ⟨x₀, hx₀⟩ := (S₂.rhoStrong r₂ hcov₂ hstrong₂).mem_dom_iff.mp hg
    have hg_dom : ∀ n : ℕ, ∀ b ∈ prefixWord g n, b ∈ S₂.dom := fun n b hb ↦ by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
      rw [getElem_prefixWord g n j hj]
      exact (S₂.isStrongNhdsBasis_iff.mp ((S₂.mem_rhoStrong_iff r₂ hcov₂ hstrong₂).mp hx₀)).1.1
        (Set.mem_range_self j)
    have hx₀_inter : ∀ n : ℕ, x₀ ∈ listInter S₂ (prefixWord g n) (hg_dom n) := fun n ↦
      mem_listInter_iff.mpr fun b hb ↦ by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
        exact setAt_eq_of_eq S₂ (getElem_prefixWord g n j hj).symm _ _ ▸
          (S₂.isStrongNhdsBasis_iff.mp ((S₂.mem_rhoStrong_iff r₂ hcov₂ hstrong₂).mp hx₀)).1.2
            (g j) (Set.mem_range_self j)
    have hf_all : ∀ n : ℕ, ∃ v ∈ f (prefixWord g n),
        ∃ hv : ∀ d ∈ v, d ∈ S₁.dom,
          listInter S₂ (prefixWord g n) (hg_dom n) ⊆ listInter S₁ v hv := fun n ↦
      hf_sub (prefixWord g n) (hg_dom n) ⟨x₀, hx₀_inter n⟩
    let v_seq : ℕ → List ℕ := fun n ↦ (hf_all n).choose
    have hv_mem : ∀ n : ℕ, v_seq n ∈ f (prefixWord g n) := fun n ↦ (hf_all n).choose_spec.1
    have hv_dom : ∀ n : ℕ, ∀ d ∈ v_seq n, d ∈ S₁.dom := fun n ↦
      (hf_all n).choose_spec.2.choose
    have hv_sub : ∀ n : ℕ, listInter S₂ (prefixWord g n) (hg_dom n) ⊆
        listInter S₁ (v_seq n) (hv_dom n) := fun n ↦
      (hf_all n).choose_spec.2.choose_spec
    have hevaln_step : ∀ j : ℕ, ∃ t : ℕ,
        Nat.Partrec.Code.evaln t cf (Encodable.encode (prefixWord g j)) =
          some (Encodable.encode (v_seq j)) := fun j ↦
      Nat.Partrec.Code.evaln_complete.mp ((hcf (prefixWord g j) (v_seq j)).mp (hv_mem j))
    have hbatch_stop : ∀ n : ℕ, ∃ M : ℕ, n ≤ M ∧ n ≤ stopIdx (prefixWord g M) ∧
        ∀ j < n, outAt (prefixWord g M) j = some (v_seq j) := by
      intro n
      have hmax : ∃ T : ℕ, ∀ j < n, ∃ t ≤ T,
          Nat.Partrec.Code.evaln t cf (Encodable.encode (prefixWord g j)) =
            some (Encodable.encode (v_seq j)) := by
        induction n with
        | zero => exact ⟨0, fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
        | succ m ih =>
          obtain ⟨T₁, hT₁⟩ := ih
          obtain ⟨t₂, ht₂⟩ := hevaln_step m
          refine ⟨max T₁ t₂, fun j hj ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · obtain ⟨t, ht_le, ht_eq⟩ := hT₁ j hlt
            exact ⟨t, le_trans ht_le (le_max_left _ _), ht_eq⟩
          · exact ⟨t₂, le_max_right _ _, ht₂⟩
      obtain ⟨T, hT⟩ := hmax
      let M := max n T
      have hout_j : ∀ j < n, outAt (prefixWord g M) j = some (v_seq j) := fun j hj ↦ by
        obtain ⟨t, ht_le, ht_eq⟩ := hT j hj
        have hjM : j ≤ M := le_trans (le_of_lt hj) (le_max_left _ _)
        have htake : (prefixWord g M).take j = prefixWord g j :=
          List.ext_getElem (by simp [hjM]) fun i hi _ ↦ by
            simp only [List.getElem_take, getElem_prefixWord]
        have hev : Nat.Partrec.Code.evaln M cf (Encodable.encode (prefixWord g j)) =
            some (Encodable.encode (v_seq j)) :=
          Option.mem_def.mp (Nat.Partrec.Code.evaln_mono (le_trans ht_le (le_max_right _ _)) ht_eq)
        simp [outAt, length_prefixWord, htake, hev]
      refine ⟨M, le_max_left _ _, ?_, hout_j⟩
      by_contra hlt; push Not at hlt
      have hlt_M : stopIdx (prefixWord g M) < (List.range (prefixWord g M).length).length := by
        rw [List.length_range, length_prefixWord]
        exact lt_of_lt_of_le hlt (le_max_left n T)
      have hf_M := List.findIdx_getElem (w := hlt_M)
      simp only [List.getElem_range, Bool.not_eq_true'] at hf_M
      rw [hout_j _ hlt] at hf_M
      simp at hf_M
    have hphi_sub_v : ∀ M j : ℕ, j < M → ∀ w : List ℕ, outAt (prefixWord g M) j = some w →
        w = v_seq j := fun M j hjM w hw ↦ by
      dsimp only [outAt] at hw
      obtain ⟨e, he, hdec⟩ := Option.map_eq_some_iff.mp hw
      have htake : (prefixWord g M).take j = prefixWord g j :=
        List.ext_getElem (by simp [le_of_lt hjM]) fun i hi _ ↦ by
          simp only [List.getElem_take, getElem_prefixWord]
      rw [htake] at he
      have hmem : Denumerable.ofNat (List ℕ) e ∈ f (prefixWord g j) := by
        rw [hcf, Denumerable.encode_ofNat]
        exact Nat.Partrec.Code.evaln_sound he
      exact hdec ▸ Part.mem_unique hmem (hv_mem j)
    obtain ⟨d₀, hd₀, hx₀d₀⟩ := S₁.coversUniv_iff.mp hcov₁ x₀
    obtain ⟨k₀, hk₀⟩ := hf_nhds x₀ d₀ hd₀ hx₀d₀ g ((S₂.mem_rhoStrong_iff r₂ hcov₂ hstrong₂).mp hx₀)
    have hlen_grow : ∀ K : ℕ, ∃ M : ℕ, K < (φ (prefixWord g M)).length := fun K ↦ by
      let n := k₀ + K + 1
      obtain ⟨M, hnM, hstopM, houtM⟩ := hbatch_stop n
      have hrange : List.range (stopIdx (prefixWord g M)) =
          List.range n ++ List.map (n + ·) (List.range (stopIdx (prefixWord g M) - n)) := by
        rw [← Nat.add_sub_cancel' hstopM, List.range_add]
        simp
      have hpref :
          ((List.range n).map fun j ↦ v_seq j).flatten <+: φ (prefixWord g M) := by
        dsimp only [φ]
        refine list_prefix_flatten ?_
        rw [hrange, List.map_append]
        have hcongr :
            ((List.range n).map fun j ↦ v_seq j) =
              ((List.range n).map fun j ↦ (outAt (prefixWord g M) j).getD []) := by
          refine List.map_congr_left fun j hj ↦ ?_
          rw [houtM j (List.mem_range.mp hj), Option.getD_some]
        rw [hcongr]
        exact List.prefix_append _ _
      have hlen_v : K + 1 ≤ ((List.range n).map fun j ↦ v_seq j).flatten.length := by
        have hsub : ∀ m : ℕ, m ≤ ((List.range (k₀ + m)).map fun j ↦ v_seq j).flatten.length := by
          intro m
          induction m with
          | zero => exact Nat.zero_le _
          | succ m ih =>
            rw [show k₀ + (m + 1) = (k₀ + m) + 1 by omega, List.range_succ, List.map_append,
              List.flatten_append, List.length_append, List.map_singleton, List.flatten_singleton]
            obtain ⟨v', hv', hrel'⟩ := hk₀ (k₀ + m) (by omega)
            obtain ⟨d', hd'_v', _⟩ := listStrongRel_singleton_right.mp hrel'
            have heq : v' = v_seq (k₀ + m) := Part.mem_unique hv' (hv_mem (k₀ + m))
            have hne : 0 < (v_seq (k₀ + m)).length :=
              List.length_pos_of_mem (heq ▸ hd'_v')
            omega
        exact (hsub (K + 1)).trans_eq (by simp [n, Nat.add_assoc])
      exact ⟨M, lt_of_lt_of_le (Nat.lt_succ_self K) (hlen_v.trans hpref.length_le)⟩
    have hdom_g : (evalWordMachine φ g).Dom := hφ_mono.evalWordMachine_dom_iff.mpr hlen_grow
    let q := (evalWordMachine φ g).get hdom_g
    have hq_eval : q ∈ evalWordMachine φ g := Part.get_mem hdom_g
    refine ⟨q, hq_eval, fun x hx ↦ ?_⟩
    have hxq_dom : ∀ i : ℕ, ∃ j : ℕ, q i ∈ v_seq j := fun i ↦ by
      obtain ⟨M, hM⟩ := hlen_grow i
      have hcyl := (hφ_mono.mem_evalWordMachine_iff.mp hq_eval).2 M
      have hqi_mem : q i ∈ φ (prefixWord g M) := by
        rw [PiNat.mem_wordCylinder_iff.mp hcyl i hM]
        exact List.getElem_mem hM
      obtain ⟨l, hl_map, hqi_l⟩ := mem_of_mem_flatten hqi_mem
      obtain ⟨j, hj_range, rfl⟩ := List.mem_map.mp hl_map
      have hj_stop := List.mem_range.mp hj_range
      have hj_M : j < M := by
        have hlen := hstop_le (prefixWord g M)
        rw [length_prefixWord] at hlen
        exact lt_of_lt_of_le hj_stop hlen
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (houtAt_lt_stop hj_stop)
      have hweq := hphi_sub_v M j hj_M w hw
      rw [hw, Option.getD_some, hweq] at hqi_l
      exact ⟨j, hqi_l⟩
    have hq_range_of_v : ∀ n : ℕ, ∀ d ∈ v_seq n, d ∈ Set.range q := fun n d hd ↦ by
      obtain ⟨M, hnM, hstopM, houtM⟩ := hbatch_stop (n + 1)
      have hn_stop : n < stopIdx (prefixWord g M) := hstopM
      have hd_phi : d ∈ φ (prefixWord g M) := by
        dsimp only [φ]
        refine mem_list_flatten_of_mem
          (List.mem_map.mpr ⟨n, List.mem_range.mpr hn_stop, ?_⟩) hd
        rw [houtM n (Nat.lt_succ_self n), Option.getD_some]
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd_phi
      have hcyl := (hφ_mono.mem_evalWordMachine_iff.mp hq_eval).2 M
      exact ⟨i, PiNat.mem_wordCylinder_iff.mp hcyl i hi⟩
    rw [S₁.mem_rhoStrong_iff, S₁.isStrongNhdsBasis_iff]
    have hgx_inter : ∀ n : ℕ, x ∈ listInter S₂ (prefixWord g n) (hg_dom n) := fun n ↦
      mem_listInter_iff.mpr fun b hb ↦ by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
        exact setAt_eq_of_eq S₂ (getElem_prefixWord g n j hj).symm _ _ ▸
          (S₂.isStrongNhdsBasis_iff.mp ((S₂.mem_rhoStrong_iff r₂ hcov₂ hstrong₂).mp hx)).1.2
            (g j) (Set.mem_range_self j)
    have hq_dom' : Set.range q ⊆ S₁.dom := by
      rintro _ ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := hxq_dom i
      exact hv_dom j (q i) hj
    refine ⟨⟨hq_dom', ?_⟩, fun d hd hxd ↦ ?_⟩
    · rintro _ ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := hxq_dom i
      exact setAt_eq_of_eq S₁ rfl (hv_dom j (q i) hj) (hq_dom' (Set.mem_range_self i)) ▸
        (mem_listInter_iff.mp (hv_sub j (hgx_inter j))) (q i) hj
    · obtain ⟨k, hk⟩ := hf_nhds x d hd hxd g ((S₂.mem_rhoStrong_iff r₂ hcov₂ hstrong₂).mp hx)
      obtain ⟨v', hv', hrel'⟩ := hk k le_rfl
      obtain ⟨d', hd'_v', hrd'⟩ := listStrongRel_singleton_right.mp hrel'
      have heq : v' = v_seq k := Part.mem_unique hv' (hv_mem k)
      exact ⟨d', hq_range_of_v k d' (heq ▸ hd'_v'), hrd'⟩

/-- **Lemma 7.10 (equivalence)** (`NoteRPZ.tex` L1624–1626): `ρ_{β₂}^{⊆̊₂} ≡ ρ_{β₁}^{⊆̊₁}` iff
`(S₁, r₁)` and `(S₂, r₂)` are representation-equivalent. -/
theorem computablyEquiv_rhoStrong_iff_isRepEquiv {X : Type*} {S₁ S₂ : NumberedSubbasis X}
    {r₁ r₂ : ℕ → ℕ → Prop} (hcov₁ : S₁.CoversUniv) (hcov₂ : S₂.CoversUniv)
    (hstrong₁ : S₁.HasStrongNhdsBases r₁) (hstrong₂ : S₂.HasStrongNhdsBases r₂) :
    ComputablyEquiv (S₁.rhoStrong r₁ hcov₁ hstrong₁) (S₂.rhoStrong r₂ hcov₂ hstrong₂) ↔
      IsRepEquiv S₁ r₁ S₂ r₂ := by
  rw [computablyEquiv_iff, isRepEquiv_iff, and_comm,
    computablyTranslates_rhoStrong_iff_isRepCoarser hcov₂ hcov₁ hstrong₂ hstrong₁,
    computablyTranslates_rhoStrong_iff_isRepCoarser hcov₁ hcov₂ hstrong₁ hstrong₂]

/-- Subbasis-level version of Lemma 7.10 for `rhoSubStrong` on induced finite-intersection bases:
`ComputablyTranslates (S₂.rhoSubStrong r₂ _) (S₁.rhoSubStrong r₁ _)` iff
`IsRepCoarser S₁.inducedBasis r₁ S₂.inducedBasis r₂`. -/
theorem computablyTranslates_rhoSubStrong_iff_isRepCoarser {X : Type*} {S₁ S₂ : NumberedSubbasis X}
    {r₁ r₂ : ℕ → ℕ → Prop} (hstrong₁ : S₁.inducedBasis.HasStrongNhdsBases r₁)
    (hstrong₂ : S₂.inducedBasis.HasStrongNhdsBases r₂) :
    ComputablyTranslates (S₂.rhoSubStrong r₂ hstrong₂) (S₁.rhoSubStrong r₁ hstrong₁) ↔
      IsRepCoarser S₁.inducedBasis r₁ S₂.inducedBasis r₂ := by
  rw [NumberedSubbasis.rhoSubStrong_def, NumberedSubbasis.rhoSubStrong_def]
  exact computablyTranslates_rhoStrong_iff_isRepCoarser S₁.coversUniv_inducedBasis
    S₂.coversUniv_inducedBasis hstrong₁ hstrong₂

/-- Equivalence version of Lemma 7.10 for `rhoSubStrong` on induced bases. -/
theorem computablyEquiv_rhoSubStrong_iff_isRepEquiv {X : Type*} {S₁ S₂ : NumberedSubbasis X}
    {r₁ r₂ : ℕ → ℕ → Prop} (hstrong₁ : S₁.inducedBasis.HasStrongNhdsBases r₁)
    (hstrong₂ : S₂.inducedBasis.HasStrongNhdsBases r₂) :
    ComputablyEquiv (S₁.rhoSubStrong r₁ hstrong₁) (S₂.rhoSubStrong r₂ hstrong₂) ↔
      IsRepEquiv S₁.inducedBasis r₁ S₂.inducedBasis r₂ := by
  rw [NumberedSubbasis.rhoSubStrong_def, NumberedSubbasis.rhoSubStrong_def]
  exact computablyEquiv_rhoStrong_iff_isRepEquiv S₁.coversUniv_inducedBasis
    S₂.coversUniv_inducedBasis hstrong₁ hstrong₂

/-- Transitivity of `IsRepCoarser` when the three subbases satisfy covering and strong neighborhood
basis conditions. -/
theorem IsRepCoarser.trans {X : Type*} {S₁ S₂ S₃ : NumberedSubbasis X} {r₁ r₂ r₃ : ℕ → ℕ → Prop}
    (hcov₁ : S₁.CoversUniv) (hcov₂ : S₂.CoversUniv) (hcov₃ : S₃.CoversUniv)
    (hstrong₁ : S₁.HasStrongNhdsBases r₁) (hstrong₂ : S₂.HasStrongNhdsBases r₂)
    (hstrong₃ : S₃.HasStrongNhdsBases r₃)
    (h₁₂ : IsRepCoarser S₁ r₁ S₂ r₂) (h₂₃ : IsRepCoarser S₂ r₂ S₃ r₃) :
    IsRepCoarser S₁ r₁ S₃ r₃ := by
  have ht₂₃ :=
    (computablyTranslates_rhoStrong_iff_isRepCoarser hcov₂ hcov₃ hstrong₂ hstrong₃).mpr h₂₃
  have ht₁₂ :=
    (computablyTranslates_rhoStrong_iff_isRepCoarser hcov₁ hcov₂ hstrong₁ hstrong₂).mpr h₁₂
  exact (computablyTranslates_rhoStrong_iff_isRepCoarser hcov₁ hcov₃ hstrong₁ hstrong₃).mp
    (ht₂₃.trans ht₁₂)

/-- Transitivity of `IsRepEquiv` under covering and strong neighborhood basis hypotheses. -/
theorem IsRepEquiv.trans {X : Type*} {S₁ S₂ S₃ : NumberedSubbasis X} {r₁ r₂ r₃ : ℕ → ℕ → Prop}
    (hcov₁ : S₁.CoversUniv) (hcov₂ : S₂.CoversUniv) (hcov₃ : S₃.CoversUniv)
    (hstrong₁ : S₁.HasStrongNhdsBases r₁) (hstrong₂ : S₂.HasStrongNhdsBases r₂)
    (hstrong₃ : S₃.HasStrongNhdsBases r₃)
    (h₁₂ : IsRepEquiv S₁ r₁ S₂ r₂) (h₂₃ : IsRepEquiv S₂ r₂ S₃ r₃) :
    IsRepEquiv S₁ r₁ S₃ r₃ :=
  ⟨h₁₂.1.trans hcov₁ hcov₂ hcov₃ hstrong₁ hstrong₂ hstrong₃ h₂₃.1,
    h₂₃.2.trans hcov₃ hcov₂ hcov₁ hstrong₃ hstrong₂ hstrong₁ h₁₂.2⟩

/-- **Open Problem 7.11** (`NoteRPZ.tex` L1684–1688): Can two subbases equipped with strong
inclusion relations be representation-equivalent without being uniformly representation-equivalent?
-/
def OpenProblem_RepEquivNotUniform : Prop :=
  ∃ (X : Type) (S₁ S₂ : NumberedSubbasis X) (r₁ r₂ : ℕ → ℕ → Prop),
    S₁.CoversUniv ∧ S₂.CoversUniv ∧
      S₁.IsStrongInclusion r₁ ∧ S₂.IsStrongInclusion r₂ ∧
      S₁.HasStrongNhdsBases r₁ ∧ S₂.HasStrongNhdsBases r₂ ∧
      IsRepEquiv S₁ r₁ S₂ r₂ ∧ ¬ IsUniformlyRepEquiv S₁ r₁ S₂ r₂

theorem openProblem_RepEquivNotUniform_def :
    OpenProblem_RepEquivNotUniform =
      ∃ (X : Type) (S₁ S₂ : NumberedSubbasis X) (r₁ r₂ : ℕ → ℕ → Prop),
        S₁.CoversUniv ∧ S₂.CoversUniv ∧
          S₁.IsStrongInclusion r₁ ∧ S₂.IsStrongInclusion r₂ ∧
          S₁.HasStrongNhdsBases r₁ ∧ S₂.HasStrongNhdsBases r₂ ∧
          IsRepEquiv S₁ r₁ S₂ r₂ ∧ ¬ IsUniformlyRepEquiv S₁ r₁ S₂ r₂ := by rfl

@[grind =]
theorem openProblem_RepEquivNotUniform_iff :
    OpenProblem_RepEquivNotUniform ↔
      ∃ (X : Type) (S₁ S₂ : NumberedSubbasis X) (r₁ r₂ : ℕ → ℕ → Prop),
        S₁.CoversUniv ∧ S₂.CoversUniv ∧
          S₁.IsStrongInclusion r₁ ∧ S₂.IsStrongInclusion r₂ ∧
          S₁.HasStrongNhdsBases r₁ ∧ S₂.HasStrongNhdsBases r₂ ∧
          IsRepEquiv S₁ r₁ S₂ r₂ ∧ ¬ IsUniformlyRepEquiv S₁ r₁ S₂ r₂ := Iff.rfl

end Papers.arxiv_2311_15861


