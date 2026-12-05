module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liye Guo, Cynthia Kop, "Higher-Order LCTRSs
   and Their Termination", arXiv:2307.13519, https://arxiv.org/abs/2307.13519. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_13519.Horpo

import Mathlib.Data.List.Perm.Basic

/-!
# Calculation Compatibility and Normal-Form Descent for HORPO

This module proves Property 4 (`(→_∅ ; ≻_⊤) ⊆ ≻_⊤`, `main.tex:488`) together with bidirectional
left compatibility under `↓_∅`, the structural characterization `s ≽_⊤ t ↔ s ↓_∅ t ∨ s ≻_⊤ t`,
right absorption of calculation steps `s ≻_⊤ t ∧ t →_∅ t' → s ≻_⊤ t'`, and descent to unique
`→_∅`-normal forms `calcNf`.

## Main results

- `calcStep_comp_horpoStrict_top`: `(→_∅ ; ≻_⊤) ⊆ ≻_⊤` (`main.tex:488`).
- `calcJoinable_horpoStrict_top_left`: `s ↓_∅ s' ∧ s' ≻_⊤ t → s ≻_⊤ t`.
- `horpoWeak_top_iff`: `s ≽_⊤ t ↔ s ↓_∅ t ∨ s ≻_⊤ t`.
- `horpoStrict_top_of_calcStep_right`: `s ≻_⊤ t ∧ t →_∅ t' → s ≻_⊤ t'`.
- `horpoStrict_top_calcNf`: `s ≻_⊤ t → calcNf I s ≻_⊤ calcNf I t`.
-/

public section

namespace Papers.arxiv_2307_13519

universe u v

/-- Extract `IsGroundTheory` for `s` and `t` when `s.vars ∪ t.vars ⊆ Var(⊤)`. -/
private theorem groundTheory_pair_of_sub_top {sig : Signature.{u}} {s t : Term sig}
    (hs : s.IsTheory) (ht : t.IsTheory)
    (hvars : s.vars ∪ t.vars ⊆ (LogicalConstraint.top sig).term.vars) :
    s.IsGroundTheory ∧ t.IsGroundTheory := by
  rw [LogicalConstraint.vars_top, Set.subset_empty_iff, Set.union_empty_iff] at hvars
  exact ⟨⟨hs, (Term.isGround_iff s).mpr hvars.1⟩, ⟨ht, (Term.isGround_iff t).mpr hvars.2⟩⟩

/-- Helper: a calculation step from a non-theory application `s₀ s₁` occurs in `s₀` or `s₁`. -/
private theorem calcStep_app_cases {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {s₀ s₁ u : Term sig} {B : Ty sig.BaseSort} (hs : s₀.ty = .arr s₁.ty B)
    (hnt : ¬ (s₀.app s₁ hs).IsTheory) (hstep : CalcStep I (s₀.app s₁ hs) u) :
    (∃ (s₀' : Term sig) (h0' : s₀'.ty = .arr s₁.ty B), CalcStep I s₀ s₀' ∧ u = s₀'.app s₁ h0') ∨
    (∃ (s₁' : Term sig) (h1' : s₀.ty = .arr s₁'.ty B), CalcStep I s₁ s₁' ∧ u = s₀.app s₁' h1') := by
  generalize heq : s₀.app s₁ hs = a at hstep
  cases hstep with
  | rule hρ _ => exact hρ.elim
  | calcRoot hc =>
    rw [← heq] at hc
    exact (hnt hc.lhs_isGroundTheory.is_theory).elim
  | @appLeft a₀ a₀' a₁ B' h₀ h₀' hst =>
    have hp : s₀.pre.app s₁.pre = a₀.pre.app a₁.pre := by
      simpa only [Term.pre_app] using congrArg Term.pre heq
    injection hp with hp0 hp1
    obtain rfl : s₀ = a₀ := Term.ext hp0
    obtain rfl : s₁ = a₁ := Term.ext hp1
    have hB : B = B' := by have := hs.symm.trans h₀; injection this
    subst hB
    exact Or.inl ⟨a₀', h₀', hst, rfl⟩
  | @appRight a₀ a₁ a₁' B' h₁ h₁' hst =>
    have hp : s₀.pre.app s₁.pre = a₀.pre.app a₁.pre := by
      simpa only [Term.pre_app] using congrArg Term.pre heq
    injection hp with hp0 hp1
    obtain rfl : s₀ = a₀ := Term.ext hp0
    obtain rfl : s₁ = a₁ := Term.ext hp1
    have hB : B = B' := by have := hs.symm.trans h₁; injection this
    subst hB
    exact Or.inr ⟨a₁', h₁', hst, rfl⟩

/-- Symmetric helper: if `u →_∅ s₀ s₁` and `s₀ s₁` is not a theory term, then `u` is an
application reducing in its left or right subterm. -/
private theorem calcStep_to_app_cases {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {s₀ s₁ u : Term sig} {B : Ty sig.BaseSort} (hs : s₀.ty = .arr s₁.ty B)
    (hnt : ¬ (s₀.app s₁ hs).IsTheory) (hstep : CalcStep I u (s₀.app s₁ hs)) :
    (∃ (u₀ : Term sig) (h0 : u₀.ty = .arr s₁.ty B), CalcStep I u₀ s₀ ∧ u = u₀.app s₁ h0) ∨
    (∃ (u₁ : Term sig) (h1 : s₀.ty = .arr u₁.ty B), CalcStep I u₁ s₁ ∧ u = s₀.app u₁ h1) := by
  generalize heq : s₀.app s₁ hs = b at hstep
  cases hstep with
  | rule hρ _ => exact hρ.elim
  | calcRoot hc =>
    rw [← heq] at hc
    exact (hnt hc.rhs_isValue.isGroundTheory.is_theory).elim
  | @appLeft a₀ a₀' a₁ B' h₀ h₀' hst =>
    have hp : s₀.pre.app s₁.pre = a₀'.pre.app a₁.pre := by
      simpa only [Term.pre_app] using congrArg Term.pre heq
    injection hp with hp0 hp1
    obtain rfl : s₀ = a₀' := Term.ext hp0
    obtain rfl : s₁ = a₁ := Term.ext hp1
    have hB : B = B' := by have := hs.symm.trans h₀'; injection this
    subst hB
    exact Or.inl ⟨a₀, h₀, hst, rfl⟩
  | @appRight a₀ a₁ a₁' B' h₁ h₁' hst =>
    have hp : s₀.pre.app s₁.pre = a₀.pre.app a₁'.pre := by
      simpa only [Term.pre_app] using congrArg Term.pre heq
    injection hp with hp0 hp1
    obtain rfl : s₀ = a₀ := Term.ext hp0
    obtain rfl : s₁ = a₁' := Term.ext hp1
    have hB : B = B' := by have := hs.symm.trans h₁'; injection this
    subst hB
    exact Or.inr ⟨a₁, h₁, hst, rfl⟩

/-- Replace a single occurrence of `a` by `b` in both sides of a `List.Perm`. -/
private theorem perm_set_both {α : Type*} {l₁ l₂ : List α} {i j : ℕ}
    (hi : i < l₁.length) (hj : j < l₂.length) (hp : l₁.Perm l₂) (heq : l₁[i] = l₂[j]) (b : α) :
    (l₁.set i b).Perm (l₂.set j b) := by
  have h1 : l₁.Perm (l₁[i] :: (l₁.take i ++ l₁.drop (i + 1))) := by
    have hs : l₁ = l₁.take i ++ l₁[i] :: l₁.drop (i + 1) := by
      have := List.take_append_drop i l₁
      rw [List.drop_eq_getElem_cons hi] at this
      exact this.symm
    conv_lhs => rw [hs]
    exact List.perm_middle
  have h2 : l₂.Perm (l₁[i] :: (l₂.take j ++ l₂.drop (j + 1))) := by
    have hs : l₂ = l₂.take j ++ l₁[i] :: l₂.drop (j + 1) := by
      have := List.take_append_drop j l₂
      rw [List.drop_eq_getElem_cons hj, ← heq] at this
      exact this.symm
    conv_lhs => rw [hs]
    exact List.perm_middle
  have hrest : (l₁.take i ++ l₁.drop (i + 1)).Perm (l₂.take j ++ l₂.drop (j + 1)) :=
    (List.perm_cons l₁[i]).mp ((h1.symm.trans hp).trans h2)
  have h1' : (l₁.set i b).Perm (b :: (l₁.take i ++ l₁.drop (i + 1))) := by
    rw [List.set_eq_take_cons_drop _ hi]
    exact List.perm_middle
  have h2' : (l₂.set j b).Perm (b :: (l₂.take j ++ l₂.drop (j + 1))) := by
    rw [List.set_eq_take_cons_drop _ hj]
    exact List.perm_middle
  exact (h1'.trans (hrest.cons b)).trans h2'.symm

/-- Replace a single element `l₁[idx]` by `l₂[idx]` in a `Perm` witness for `l₁.take k`. -/
private theorem perm_replace_of_mem_take {α : Type*} {l₁ l₂ : List α} {k idx : ℕ}
    (hlen : l₁.length = l₂.length) (hi : idx < l₁.length)
    (hrest : ∀ j (hj : j < l₁.length), j ≠ idx → l₁[j] = l₂[j]'(hlen ▸ hj))
    {xs ys : List α} (hp : (l₁.take k).Perm (xs ++ ys)) :
    (idx < k →
      (∃ (m : Fin xs.length),
        xs[m.1] = l₁[idx] ∧
        (l₂.take k).Perm (xs.set m.1 (l₂[idx]'(hlen ▸ hi)) ++ ys)) ∨
      (∃ (m : Fin ys.length),
        ys[m.1] = l₁[idx] ∧
        (l₂.take k).Perm (xs ++ ys.set m.1 (l₂[idx]'(hlen ▸ hi))))) ∧
    (k ≤ idx → l₁.take k = l₂.take k) := by
  constructor
  · intro hik
    have hlen_t : (l₁.take k).length = (l₂.take k).length := by
      simp only [List.length_take, hlen]
    have hik1 : idx < (l₁.take k).length := by rw [List.length_take]; omega
    have hset : (l₁.take k).set idx (l₂[idx]'(hlen ▸ hi)) = l₂.take k := by
      apply List.ext_getElem
      · rw [List.length_set, hlen_t]
      · intro j hj1 hj2
        by_cases hj : j = idx
        · subst hj
          rw [List.getElem_set_self, List.getElem_take]
        · rw [List.getElem_set_ne (Ne.symm hj), List.getElem_take, List.getElem_take]
          exact hrest j (by rw [List.length_take] at hj2; omega) hj
    have hmem : l₁[idx] ∈ xs ++ ys :=
      hp.subset (by
        have : (l₁.take k)[idx]'hik1 = l₁[idx] := List.getElem_take
        rw [← this]
        exact List.getElem_mem hik1)
    rw [List.mem_append] at hmem
    rcases hmem with hmx | hmy
    · obtain ⟨m, hm, hxm⟩ := List.getElem_of_mem hmx
      refine Or.inl ⟨⟨m, hm⟩, hxm, ?_⟩
      rw [← hset]
      have hm_app : m < (xs ++ ys).length := by rw [List.length_append]; omega
      have hpm := perm_set_both hik1 hm_app hp
        (by rw [List.getElem_take, List.getElem_append_left hm, hxm]) (l₂[idx]'(hlen ▸ hi))
      rwa [List.set_append_left _ _ hm] at hpm
    · obtain ⟨m, hm, hym⟩ := List.getElem_of_mem hmy
      refine Or.inr ⟨⟨m, hm⟩, hym, ?_⟩
      rw [← hset]
      have hge : xs.length ≤ xs.length + m := Nat.le_add_right _ _
      have hm_app : xs.length + m < (xs ++ ys).length := by rw [List.length_append]; omega
      have hpm := perm_set_both hik1 hm_app hp
        (by simp only [List.getElem_take, List.getElem_append_right hge,
          Nat.add_sub_cancel_left, hym])
        (l₂[idx]'(hlen ▸ hi))
      rwa [List.set_append_right _ _ hge, Nat.add_sub_cancel_left] at hpm
  · intro hki
    apply List.ext_getElem
    · simp only [List.length_take, hlen]
    · intro j hj1 hj2
      rw [List.getElem_take, List.getElem_take]
      have hj_lt : j < l₁.length := by rw [List.length_take] at hj1; omega
      have hj_k : j < k := by rw [List.length_take] at hj1; omega
      exact hrest j hj_lt (by omega)

/-- Forward left compatibility: `s →_∅ s'` and `HorpoRel P .top k s t` imply
`HorpoRel P .top k s' t`. -/
theorem horpoRel_top_of_calcStep_left_fwd {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {P : HorpoParams I} {k : HorpoKind} {s t : Term sig} (h : HorpoRel P (.top sig) k s t) :
    ∀ {s' : Term sig}, CalcStep I s s' → HorpoRel P (.top sig) k s' t := by
  induction h with
  | @weakTheory s t srt hs_th ht_th hs_ty ht_ty hvars hent =>
    intro s' hstep
    obtain ⟨hgts, hgtt⟩ := groundTheory_pair_of_sub_top hs_th ht_th hvars
    have hgts' : s'.IsGroundTheory := (calcStep_isGroundTheory_iff hstep).mp hgts
    have hs'_ty : s'.ty = .sort srt.1 := (rewriteStep_ty_eq hstep).symm.trans hs_ty
    have hvars' : s'.vars ∪ t.vars ⊆ (LogicalConstraint.top sig).term.vars := by
      rw [← calcStep_vars_eq hstep]; exact hvars
    have hge := (P.entails_top_mkGeConstraint_iff srt s t hs_th ht_th hs_ty ht_ty hvars
      hgts hgtt).mp hent
    rw [calcStep_evalSort_eq hstep srt hgts hgts' hs_ty hs'_ty] at hge
    exact .weakTheory srt hgts'.is_theory ht_th hs'_ty ht_ty hvars'
      ((P.entails_top_mkGeConstraint_iff srt s' t hgts'.is_theory ht_th hs'_ty ht_ty hvars'
        hgts' hgtt).mpr hge)
  | weakOfStrict _ ih => intro s' hstep; exact .weakOfStrict (ih hstep)
  | weakCalcJoin hj =>
    intro s' hstep
    exact .weakCalcJoin ((calcJoinable_equivalence I).trans
      ((calcJoinable_equivalence I).symm ⟨s', .single hstep, .refl⟩) hj)
  | @weakApp s₀ s₁ t₀ t₁ Bs Bt hs ht hnt h0 h1 ih0 ih1 =>
    intro s' hstep
    rcases calcStep_app_cases hs hnt hstep with
      ⟨s₀', h0', hst0, rfl⟩ | ⟨s₁', h1', hst1, rfl⟩
    · exact .weakApp h0' ht (fun hth ↦ hnt ((calcStep_isTheory_iff hstep).mpr hth)) (ih0 hst0) h1
    · exact .weakApp h1' ht (fun hth ↦ hnt ((calcStep_isTheory_iff hstep).mpr hth)) h0 (ih1 hst1)
  | @strictTheory s t srt hs_th ht_th hs_ty ht_ty hvars hent =>
    intro s' hstep
    obtain ⟨hgts, hgtt⟩ := groundTheory_pair_of_sub_top hs_th ht_th hvars
    have hgts' : s'.IsGroundTheory := (calcStep_isGroundTheory_iff hstep).mp hgts
    have hs'_ty : s'.ty = .sort srt.1 := (rewriteStep_ty_eq hstep).symm.trans hs_ty
    have hvars' : s'.vars ∪ t.vars ⊆ (LogicalConstraint.top sig).term.vars := by
      rw [← calcStep_vars_eq hstep]; exact hvars
    have hgt := (P.entails_top_mkGtConstraint_iff srt s t hs_th ht_th hs_ty ht_ty hvars
      hgts hgtt).mp hent
    rw [calcStep_evalSort_eq hstep srt hgts hgts' hs_ty hs'_ty] at hgt
    exact .strictTheory srt hgts'.is_theory ht_th hs'_ty ht_ty hvars'
      ((P.entails_top_mkGtConstraint_iff srt s' t hgts'.is_theory ht_th hs'_ty ht_ty hvars'
        hgts' hgtt).mpr hgt)
  | strictOfUntyped hty _ ih =>
    intro s' hstep
    exact .strictOfUntyped ((rewriteStep_ty_eq hstep).symm.trans hty) (ih hstep)
  | @strictFunArgs s t f hnt hhs hht hlen hweak i hstrict ihw ihs =>
    intro s' hstep
    obtain ⟨hhd, hlen_ss', idx, hidx, hstep_idx, hrest⟩ := calcStep_spine_of_not_theory hstep hnt
    have hnt' : ¬ s'.IsTheory := fun hth ↦ hnt ((calcStep_isTheory_iff hstep).mpr hth)
    refine .strictFunArgs f hnt' (hhd.symm.trans hhs) hht (hlen_ss'.symm.trans hlen) ?_
      ⟨i.1, hlen_ss' ▸ i.2⟩ ?_
    · intro j
      have hj : j.1 < s.spineArgs.length := by rw [hlen_ss']; exact j.2
      by_cases hj_idx : j.1 = idx
      · have hstep' : CalcStep I s.spineArgs[j.1] (s'.spineArgs[j.1]'j.2) := by
          simpa only [hj_idx] using hstep_idx
        exact ihw ⟨j.1, hj⟩ hstep'
      · rw [← hrest j.1 hj hj_idx]
        exact hweak ⟨j.1, hj⟩
    · by_cases hi_idx : i.1 = idx
      · have hstep' : CalcStep I s.spineArgs[i.1] (s'.spineArgs[i.1]'(hlen_ss' ▸ i.2)) := by
          simpa only [hi_idx] using hstep_idx
        exact ihs hstep'
      · rw [← hrest i.1 i.2 hi_idx]
        exact hstrict
  | @strictVarArgs s t x hnt hhs hht hlen hweak i hstrict ihw ihs =>
    intro s' hstep
    obtain ⟨hhd, hlen_ss', idx, hidx, hstep_idx, hrest⟩ := calcStep_spine_of_not_theory hstep hnt
    have hnt' : ¬ s'.IsTheory := fun hth ↦ hnt ((calcStep_isTheory_iff hstep).mpr hth)
    refine .strictVarArgs x hnt' (hhd.symm.trans hhs) hht (hlen_ss'.symm.trans hlen) ?_
      ⟨i.1, hlen_ss' ▸ i.2⟩ ?_
    · intro j
      have hj : j.1 < s.spineArgs.length := by rw [hlen_ss']; exact j.2
      by_cases hj_idx : j.1 = idx
      · have hstep' : CalcStep I s.spineArgs[j.1] (s'.spineArgs[j.1]'j.2) := by
          simpa only [hj_idx] using hstep_idx
        exact ihw ⟨j.1, hj⟩ hstep'
      · rw [← hrest j.1 hj hj_idx]
        exact hweak ⟨j.1, hj⟩
    · by_cases hi_idx : i.1 = idx
      · have hstep' : CalcStep I s.spineArgs[i.1] (s'.spineArgs[i.1]'(hlen_ss' ▸ i.2)) := by
          simpa only [hi_idx] using hstep_idx
        exact ihs hstep'
      · rw [← hrest i.1 i.2 hi_idx]
        exact hstrict
  | @untypedArg s t f hnt hhs i hwi ih =>
    intro s' hstep
    obtain ⟨hhd, hlen_ss', idx, hidx, hstep_idx, hrest⟩ := calcStep_spine_of_not_theory hstep hnt
    have hnt' : ¬ s'.IsTheory := fun hth ↦ hnt ((calcStep_isTheory_iff hstep).mpr hth)
    refine .untypedArg f hnt' (hhd.symm.trans hhs) ⟨i.1, hlen_ss' ▸ i.2⟩ ?_
    by_cases hi_idx : i.1 = idx
    · have hstep' : CalcStep I s.spineArgs[i.1] (s'.spineArgs[i.1]'(hlen_ss' ▸ i.2)) := by
        simpa only [hi_idx] using hstep_idx
      exact ih hstep'
    · rw [← hrest i.1 i.2 hi_idx]
      exact hwi
  | @untypedApp s t₀ t₁ B f hnt hhs ht _ _ ih0 ih1 =>
    intro s' hstep
    obtain ⟨hhd, _, _, _, _, _⟩ := calcStep_spine_of_not_theory hstep hnt
    have hnt' : ¬ s'.IsTheory := fun hth ↦ hnt ((calcStep_isTheory_iff hstep).mpr hth)
    exact .untypedApp f hnt' (hhd.symm.trans hhs) ht (ih0 hstep) (ih1 hstep)
  | @untypedPrec s t f g hnt hhs hht hfg _ ih =>
    intro s' hstep
    obtain ⟨hhd, _, _, _, _, _⟩ := calcStep_spine_of_not_theory hstep hnt
    have hnt' : ¬ s'.IsTheory := fun hth ↦ hnt ((calcStep_isTheory_iff hstep).mpr hth)
    exact .untypedPrec f g hnt' (hhd.symm.trans hhs) hht hfg (fun j ↦ ih j hstep)
  | @untypedLex s t f hnt hhs hht hstat i hi hstrict hweak _ ihs ihw iha =>
    intro s' hstep
    obtain ⟨hhd, hlen_ss', idx, hidx, hstep_idx, hrest⟩ := calcStep_spine_of_not_theory hstep hnt
    have hnt' : ¬ s'.IsTheory := fun hth ↦ hnt ((calcStep_isTheory_iff hstep).mpr hth)
    have hi' : i < min s'.spineArgs.length t.spineArgs.length := hlen_ss' ▸ hi
    have his : i < s.spineArgs.length := lt_of_lt_of_le hi (min_le_left _ _)
    refine .untypedLex f hnt' (hhd.symm.trans hhs) hht hstat i hi' ?_ ?_ (fun j ↦ iha j hstep)
    · by_cases hi_idx : i = idx
      · have hstep' : CalcStep I s.spineArgs[i] (s'.spineArgs[i]'(hlen_ss' ▸ his)) := by
          simpa only [hi_idx] using hstep_idx
        exact ihs hstep'
      · rw [← hrest i his hi_idx]
        exact hstrict
    · intro j
      by_cases hj_idx : j.1 = idx
      · have hstep' : CalcStep I (s.spineArgs[j.1]'(lt_trans j.2 his))
            (s'.spineArgs[j.1]'(hlen_ss' ▸ lt_trans j.2 his)) := by
          simpa only [hj_idx] using hstep_idx
        exact ihw j hstep'
      · rw [← hrest j.1 (lt_trans j.2 his) hj_idx]
        exact hweak j
  | @untypedMul s t f k hk hnt hhs hht hstat hkn xs ys xs' ys' hps hpt hys hlen hweak pick
      hstrict _ ihw ihs iha =>
    intro s' hstep
    obtain ⟨hhd, hlen_ss', idx, hidx, hstep_idx, hrest⟩ := calcStep_spine_of_not_theory hstep hnt
    have hnt' : ¬ s'.IsTheory := fun hth ↦ hnt ((calcStep_isTheory_iff hstep).mpr hth)
    have hrep := perm_replace_of_mem_take (k := k) hlen_ss' hidx hrest hps
    by_cases hik : idx < k
    · rcases hrep.1 hik with ⟨m, hxm, hperm'⟩ | ⟨m, hym, hperm'⟩
      · refine .untypedMul f k hk hnt' (hhd.symm.trans hhs) hht hstat hkn
          (xs.set m.1 (s'.spineArgs[idx]'(hlen_ss' ▸ hidx))) ys xs' ys'
          hperm' hpt hys (by rw [List.length_set]; exact hlen) ?_ pick hstrict
          (fun j ↦ iha j hstep)
        intro j
        have hj : j.1 < xs.length := by simpa only [List.length_set] using j.2
        by_cases hjm : j.1 = m.1
        · have hset_eq : (xs.set m.1 (s'.spineArgs[idx]'(hlen_ss' ▸ hidx)))[j.1] =
              s'.spineArgs[idx]'(hlen_ss' ▸ hidx) := by
            simp only [hjm, List.getElem_set_self]
          rw [hset_eq]
          have hstep' : CalcStep I xs[j.1] (s'.spineArgs[idx]'(hlen_ss' ▸ hidx)) := by
            have hxj : xs[j.1] = s.spineArgs[idx] :=
              (show xs[j.1] = xs[m.1] by congr 1).trans hxm
            rw [hxj]; exact hstep_idx
          exact ihw ⟨j.1, hj⟩ hstep'
        · rw [List.getElem_set_ne (Ne.symm hjm)]
          exact hweak ⟨j.1, hj⟩
      · have hys' : ys.set m.1 (s'.spineArgs[idx]'(hlen_ss' ▸ hidx)) ≠ [] := by
          intro h0
          have hlen0 := congrArg List.length h0
          rw [List.length_set, List.length_nil] at hlen0
          exact hys (List.eq_nil_of_length_eq_zero hlen0)
        refine .untypedMul f k hk hnt' (hhd.symm.trans hhs) hht hstat hkn
          xs (ys.set m.1 (s'.spineArgs[idx]'(hlen_ss' ▸ hidx))) xs' ys'
          hperm' hpt hys' hlen hweak
          (fun j ↦ ⟨(pick j).1, by rw [List.length_set]; exact (pick j).2⟩) ?_
          (fun j ↦ iha j hstep)
        intro j
        by_cases hjm : (pick j).1 = m.1
        · have hset_eq : (ys.set m.1 (s'.spineArgs[idx]'(hlen_ss' ▸ hidx)))[(pick j).1] =
              s'.spineArgs[idx]'(hlen_ss' ▸ hidx) := by
            simp only [hjm, List.getElem_set_self]
          rw [hset_eq]
          have hstep' : CalcStep I ys[(pick j).1] (s'.spineArgs[idx]'(hlen_ss' ▸ hidx)) := by
            have hyp : ys[(pick j).1] = s.spineArgs[idx] :=
              (show ys[(pick j).1] = ys[m.1] by congr 1).trans hym
            rw [hyp]; exact hstep_idx
          exact ihs j hstep'
        · rw [List.getElem_set_ne (Ne.symm hjm)]
          exact hstrict j
    · have htk := hrep.2 (Nat.le_of_not_lt hik)
      exact .untypedMul f k hk hnt' (hhd.symm.trans hhs) hht hstat hkn
        xs ys xs' ys' (htk ▸ hps) hpt hys hlen hweak pick hstrict (fun j ↦ iha j hstep)
  | @untypedVal s t f hnt hhs hv =>
    intro s' hstep
    obtain ⟨hhd, _, _, _, _, _⟩ := calcStep_spine_of_not_theory hstep hnt
    have hnt' : ¬ s'.IsTheory := fun hth ↦ hnt ((calcStep_isTheory_iff hstep).mpr hth)
    exact .untypedVal f hnt' (hhd.symm.trans hhs) hv
  | @untypedVar s f x hnt hhs hx =>
    rw [LogicalConstraint.vars_top] at hx
    exact hx.elim

/-- Backward left compatibility (Property 4): `s →_∅ s'` and `HorpoRel P .top k s' t` imply
`HorpoRel P .top k s t`. -/
theorem horpoRel_top_of_calcStep_left_bwd {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {P : HorpoParams I} {k : HorpoKind} {s' t : Term sig} (h : HorpoRel P (.top sig) k s' t) :
    ∀ {s : Term sig}, CalcStep I s s' → HorpoRel P (.top sig) k s t := by
  induction h with
  | @weakTheory s' t srt hs_th ht_th hs_ty ht_ty hvars hent =>
    intro s hstep
    obtain ⟨hgts', hgtt⟩ := groundTheory_pair_of_sub_top hs_th ht_th hvars
    have hgts : s.IsGroundTheory := (calcStep_isGroundTheory_iff hstep).mpr hgts'
    have hs_ty' : s.ty = .sort srt.1 := (rewriteStep_ty_eq hstep).trans hs_ty
    have hvars' : s.vars ∪ t.vars ⊆ (LogicalConstraint.top sig).term.vars := by
      rw [calcStep_vars_eq hstep]; exact hvars
    have hge := (P.entails_top_mkGeConstraint_iff srt s' t hs_th ht_th hs_ty ht_ty hvars
      hgts' hgtt).mp hent
    rw [← calcStep_evalSort_eq hstep srt hgts hgts' hs_ty' hs_ty] at hge
    exact .weakTheory srt hgts.is_theory ht_th hs_ty' ht_ty hvars'
      ((P.entails_top_mkGeConstraint_iff srt s t hgts.is_theory ht_th hs_ty' ht_ty hvars'
        hgts hgtt).mpr hge)
  | weakOfStrict _ ih => intro s hstep; exact .weakOfStrict (ih hstep)
  | weakCalcJoin hj =>
    intro s hstep
    exact .weakCalcJoin ((calcJoinable_equivalence I).trans ⟨_, .single hstep, .refl⟩ hj)
  | @weakApp s₀ s₁ t₀ t₁ Bs Bt hs ht hnt h0 h1 ih0 ih1 =>
    intro s hstep
    rcases calcStep_to_app_cases hs hnt hstep with
      ⟨u₀, h0', hst0, rfl⟩ | ⟨u₁, h1', hst1, rfl⟩
    · exact .weakApp h0' ht (fun hth ↦ hnt ((calcStep_isTheory_iff hstep).mp hth)) (ih0 hst0) h1
    · exact .weakApp h1' ht (fun hth ↦ hnt ((calcStep_isTheory_iff hstep).mp hth)) h0 (ih1 hst1)
  | @strictTheory s' t srt hs_th ht_th hs_ty ht_ty hvars hent =>
    intro s hstep
    obtain ⟨hgts', hgtt⟩ := groundTheory_pair_of_sub_top hs_th ht_th hvars
    have hgts : s.IsGroundTheory := (calcStep_isGroundTheory_iff hstep).mpr hgts'
    have hs_ty' : s.ty = .sort srt.1 := (rewriteStep_ty_eq hstep).trans hs_ty
    have hvars' : s.vars ∪ t.vars ⊆ (LogicalConstraint.top sig).term.vars := by
      rw [calcStep_vars_eq hstep]; exact hvars
    have hgt := (P.entails_top_mkGtConstraint_iff srt s' t hs_th ht_th hs_ty ht_ty hvars
      hgts' hgtt).mp hent
    rw [← calcStep_evalSort_eq hstep srt hgts hgts' hs_ty' hs_ty] at hgt
    exact .strictTheory srt hgts.is_theory ht_th hs_ty' ht_ty hvars'
      ((P.entails_top_mkGtConstraint_iff srt s t hgts.is_theory ht_th hs_ty' ht_ty hvars'
        hgts hgtt).mpr hgt)
  | strictOfUntyped hty _ ih =>
    intro s hstep
    exact .strictOfUntyped ((rewriteStep_ty_eq hstep).trans hty) (ih hstep)
  | @strictFunArgs s' t f hnt' hhs hht hlen hweak i hstrict ihw ihs =>
    intro s hstep
    have hnt : ¬ s.IsTheory := fun hth ↦ hnt' ((calcStep_isTheory_iff hstep).mp hth)
    obtain ⟨hhd, hlen_ss', idx, hidx, hstep_idx, hrest⟩ := calcStep_spine_of_not_theory hstep hnt
    refine .strictFunArgs f hnt (hhd.trans hhs) hht (hlen_ss'.trans hlen) ?_
      ⟨i.1, hlen_ss'.symm ▸ i.2⟩ ?_
    · intro j
      have hj' : j.1 < s'.spineArgs.length := by rw [← hlen_ss']; exact j.2
      by_cases hj_idx : j.1 = idx
      · have hstep' : CalcStep I s.spineArgs[j.1] (s'.spineArgs[j.1]'hj') := by
          simpa only [hj_idx] using hstep_idx
        exact ihw ⟨j.1, hj'⟩ hstep'
      · rw [hrest j.1 j.2 hj_idx]
        exact hweak ⟨j.1, hj'⟩
    · by_cases hi_idx : i.1 = idx
      · have hstep' : CalcStep I (s.spineArgs[i.1]'(hlen_ss'.symm ▸ i.2)) s'.spineArgs[i.1] := by
          simpa only [hi_idx] using hstep_idx
        exact ihs hstep'
      · rw [hrest i.1 (hlen_ss'.symm ▸ i.2) hi_idx]
        exact hstrict
  | @strictVarArgs s' t x hnt' hhs hht hlen hweak i hstrict ihw ihs =>
    intro s hstep
    have hnt : ¬ s.IsTheory := fun hth ↦ hnt' ((calcStep_isTheory_iff hstep).mp hth)
    obtain ⟨hhd, hlen_ss', idx, hidx, hstep_idx, hrest⟩ := calcStep_spine_of_not_theory hstep hnt
    refine .strictVarArgs x hnt (hhd.trans hhs) hht (hlen_ss'.trans hlen) ?_
      ⟨i.1, hlen_ss'.symm ▸ i.2⟩ ?_
    · intro j
      have hj' : j.1 < s'.spineArgs.length := by rw [← hlen_ss']; exact j.2
      by_cases hj_idx : j.1 = idx
      · have hstep' : CalcStep I s.spineArgs[j.1] (s'.spineArgs[j.1]'hj') := by
          simpa only [hj_idx] using hstep_idx
        exact ihw ⟨j.1, hj'⟩ hstep'
      · rw [hrest j.1 j.2 hj_idx]
        exact hweak ⟨j.1, hj'⟩
    · by_cases hi_idx : i.1 = idx
      · have hstep' : CalcStep I (s.spineArgs[i.1]'(hlen_ss'.symm ▸ i.2)) s'.spineArgs[i.1] := by
          simpa only [hi_idx] using hstep_idx
        exact ihs hstep'
      · rw [hrest i.1 (hlen_ss'.symm ▸ i.2) hi_idx]
        exact hstrict
  | @untypedArg s' t f hnt' hhs i hwi ih =>
    intro s hstep
    have hnt : ¬ s.IsTheory := fun hth ↦ hnt' ((calcStep_isTheory_iff hstep).mp hth)
    obtain ⟨hhd, hlen_ss', idx, hidx, hstep_idx, hrest⟩ := calcStep_spine_of_not_theory hstep hnt
    refine .untypedArg f hnt (hhd.trans hhs) ⟨i.1, hlen_ss'.symm ▸ i.2⟩ ?_
    by_cases hi_idx : i.1 = idx
    · have hstep' : CalcStep I (s.spineArgs[i.1]'(hlen_ss'.symm ▸ i.2)) s'.spineArgs[i.1] := by
        simpa only [hi_idx] using hstep_idx
      exact ih hstep'
    · rw [hrest i.1 (hlen_ss'.symm ▸ i.2) hi_idx]
      exact hwi
  | @untypedApp s' t₀ t₁ B f hnt' hhs ht _ _ ih0 ih1 =>
    intro s hstep
    have hnt : ¬ s.IsTheory := fun hth ↦ hnt' ((calcStep_isTheory_iff hstep).mp hth)
    obtain ⟨hhd, _, _, _, _, _⟩ := calcStep_spine_of_not_theory hstep hnt
    exact .untypedApp f hnt (hhd.trans hhs) ht (ih0 hstep) (ih1 hstep)
  | @untypedPrec s' t f g hnt' hhs hht hfg _ ih =>
    intro s hstep
    have hnt : ¬ s.IsTheory := fun hth ↦ hnt' ((calcStep_isTheory_iff hstep).mp hth)
    obtain ⟨hhd, _, _, _, _, _⟩ := calcStep_spine_of_not_theory hstep hnt
    exact .untypedPrec f g hnt (hhd.trans hhs) hht hfg (fun j ↦ ih j hstep)
  | @untypedLex s' t f hnt' hhs hht hstat i hi hstrict hweak _ ihs ihw iha =>
    intro s hstep
    have hnt : ¬ s.IsTheory := fun hth ↦ hnt' ((calcStep_isTheory_iff hstep).mp hth)
    obtain ⟨hhd, hlen_ss', idx, hidx, hstep_idx, hrest⟩ := calcStep_spine_of_not_theory hstep hnt
    have hi' : i < min s.spineArgs.length t.spineArgs.length := hlen_ss'.symm ▸ hi
    have his : i < s.spineArgs.length := lt_of_lt_of_le hi' (min_le_left _ _)
    refine .untypedLex f hnt (hhd.trans hhs) hht hstat i hi' ?_ ?_ (fun j ↦ iha j hstep)
    · by_cases hi_idx : i = idx
      · have hstep' : CalcStep I s.spineArgs[i] (s'.spineArgs[i]'(hlen_ss' ▸ his)) := by
          simpa only [hi_idx] using hstep_idx
        exact ihs hstep'
      · rw [hrest i his hi_idx]
        exact hstrict
    · intro j
      by_cases hj_idx : j.1 = idx
      · have hstep' : CalcStep I (s.spineArgs[j.1]'(lt_trans j.2 his))
            (s'.spineArgs[j.1]'(hlen_ss' ▸ lt_trans j.2 his)) := by
          simpa only [hj_idx] using hstep_idx
        exact ihw j hstep'
      · rw [hrest j.1 (lt_trans j.2 his) hj_idx]
        exact hweak j
  | @untypedMul s' t f k hk hnt' hhs hht hstat hkn xs ys xs' ys' hps hpt hys hlen hweak pick
      hstrict _ ihw ihs iha =>
    intro s hstep
    have hnt : ¬ s.IsTheory := fun hth ↦ hnt' ((calcStep_isTheory_iff hstep).mp hth)
    obtain ⟨hhd, hlen_ss', idx, hidx, hstep_idx, hrest⟩ := calcStep_spine_of_not_theory hstep hnt
    have hrest_sym : ∀ j (hj : j < s'.spineArgs.length), j ≠ idx →
        s'.spineArgs[j] = s.spineArgs[j]'(hlen_ss'.symm ▸ hj) := fun j hj hne ↦
      (hrest j (hlen_ss'.symm ▸ hj) hne).symm
    have hrep := perm_replace_of_mem_take (k := k) hlen_ss'.symm (hlen_ss' ▸ hidx) hrest_sym hps
    by_cases hik : idx < k
    · rcases hrep.1 hik with ⟨m, hxm, hperm'⟩ | ⟨m, hym, hperm'⟩
      · refine .untypedMul f k hk hnt (hhd.trans hhs) hht hstat hkn
          (xs.set m.1 s.spineArgs[idx]) ys xs' ys'
          hperm' hpt hys (by rw [List.length_set]; exact hlen) ?_ pick hstrict
          (fun j ↦ iha j hstep)
        intro j
        have hj : j.1 < xs.length := by simpa only [List.length_set] using j.2
        by_cases hjm : j.1 = m.1
        · have hset_eq : (xs.set m.1 s.spineArgs[idx])[j.1] = s.spineArgs[idx] := by
            simp only [hjm, List.getElem_set_self]
          rw [hset_eq]
          have hstep' : CalcStep I s.spineArgs[idx] xs[j.1] := by
            have hxj : xs[j.1] = s'.spineArgs[idx]'(hlen_ss' ▸ hidx) :=
              (show xs[j.1] = xs[m.1] by congr 1).trans hxm
            rw [hxj]; exact hstep_idx
          exact ihw ⟨j.1, hj⟩ hstep'
        · rw [List.getElem_set_ne (Ne.symm hjm)]
          exact hweak ⟨j.1, hj⟩
      · have hys' : ys.set m.1 s.spineArgs[idx] ≠ [] := by
          intro h0
          have hlen0 := congrArg List.length h0
          rw [List.length_set, List.length_nil] at hlen0
          exact hys (List.eq_nil_of_length_eq_zero hlen0)
        refine .untypedMul f k hk hnt (hhd.trans hhs) hht hstat hkn
          xs (ys.set m.1 s.spineArgs[idx]) xs' ys'
          hperm' hpt hys' hlen hweak
          (fun j ↦ ⟨(pick j).1, by rw [List.length_set]; exact (pick j).2⟩) ?_
          (fun j ↦ iha j hstep)
        intro j
        by_cases hjm : (pick j).1 = m.1
        · have hset_eq : (ys.set m.1 s.spineArgs[idx])[(pick j).1] = s.spineArgs[idx] := by
            simp only [hjm, List.getElem_set_self]
          rw [hset_eq]
          have hstep' : CalcStep I s.spineArgs[idx] ys[(pick j).1] := by
            have hyp : ys[(pick j).1] = s'.spineArgs[idx]'(hlen_ss' ▸ hidx) :=
              (show ys[(pick j).1] = ys[m.1] by congr 1).trans hym
            rw [hyp]; exact hstep_idx
          exact ihs j hstep'
        · rw [List.getElem_set_ne (Ne.symm hjm)]
          exact hstrict j
    · have htk := hrep.2 (Nat.le_of_not_lt hik)
      exact .untypedMul f k hk hnt (hhd.trans hhs) hht hstat hkn
        xs ys xs' ys' (htk ▸ hps) hpt hys hlen hweak pick hstrict (fun j ↦ iha j hstep)
  | @untypedVal s' t f hnt' hhs hv =>
    intro s hstep
    have hnt : ¬ s.IsTheory := fun hth ↦ hnt' ((calcStep_isTheory_iff hstep).mp hth)
    obtain ⟨hhd, _, _, _, _, _⟩ := calcStep_spine_of_not_theory hstep hnt
    exact .untypedVal f hnt (hhd.trans hhs) hv
  | @untypedVar s' f x hnt' hhs hx =>
    rw [LogicalConstraint.vars_top] at hx
    exact hx.elim

/-- Property 4 (`main.tex:488`): `(→_∅ ; ≻_⊤) ⊆ ≻_⊤`. -/
theorem calcStep_comp_horpoStrict_top {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    (P : HorpoParams I) :
    Relation.Comp (CalcStep I) (HorpoStrict P (.top sig)) ≤ HorpoStrict P (.top sig) := by
  rintro s t ⟨s', hstep, hst⟩
  exact horpoRel_top_of_calcStep_left_bwd hst hstep

/-- Left compatibility of `≻_⊤` with `↓_∅`: if `s ↓_∅ s'` and `s' ≻_⊤ t`, then `s ≻_⊤ t`. -/
theorem calcJoinable_horpoStrict_top_left {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {P : HorpoParams I} {s s' t : Term sig} (hj : CalcJoinable I s s')
    (h : HorpoStrict P (.top sig) s' t) : HorpoStrict P (.top sig) s t := by
  rcases hj with ⟨r, hsr, hs'r⟩
  have h1 : HorpoStrict P (.top sig) r t := by
    clear hsr
    induction hs'r with
    | refl => exact h
    | tail _ hstep ih => exact horpoRel_top_of_calcStep_left_fwd ih hstep
  induction hsr using Relation.ReflTransGen.head_induction_on with
  | refl => exact h1
  | head hstep _ ih => exact horpoRel_top_of_calcStep_left_bwd ih hstep

/-! ### Structural Characterization of `≽_⊤` and Right Calculation Compatibility -/

/-- No arrow-typed theory term can be related by `≻_⊤`. -/
theorem not_horpoStrict_top_of_theory_arr {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {P : HorpoParams I} {s t : Term sig} {A B : Ty sig.BaseSort}
    (hth : s.IsTheory) (hty : s.ty = .arr A B) : ¬ HorpoStrict P (.top sig) s t := by
  intro h
  cases h with
  | strictTheory _ _ _ hs _ _ _ => rw [hty] at hs; cases hs
  | strictOfUntyped _ hu => exact (horpoUntyped_lhs_spec hu).1 hth
  | strictFunArgs _ hnt _ _ _ _ _ _ => exact hnt hth
  | strictVarArgs _ hnt _ _ _ _ _ _ => exact hnt hth

/-- Structural characterization of `HorpoWeak P .top`: `s ≽_⊤ t ↔ s ↓_∅ t ∨ s ≻_⊤ t`. -/
theorem horpoWeak_top_iff {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {P : HorpoParams I} {s t : Term sig} :
    HorpoWeak P (.top sig) s t ↔ CalcJoinable I s t ∨ HorpoStrict P (.top sig) s t := by
  constructor
  · intro h
    change HorpoRel P (.top sig) .weak s t at h
    generalize hk : HorpoKind.weak = kind at h
    induction h with
    | @weakTheory s t srt hs_th ht_th hs_ty ht_ty hvars hent =>
      obtain ⟨hgts, hgtt⟩ := groundTheory_pair_of_sub_top hs_th ht_th hvars
      have hge := (P.entails_top_mkGeConstraint_iff srt s t hs_th ht_th hs_ty ht_ty hvars
        hgts hgtt).mp hent
      rcases (P.geRel_iff srt _ _).mp hge with heq | hgt
      · exact Or.inl (calcJoinable_of_evalSort_eq hgts hgtt srt hs_ty ht_ty heq)
      · exact Or.inr (.strictTheory srt hs_th ht_th hs_ty ht_ty hvars
          ((P.entails_top_mkGtConstraint_iff srt s t hs_th ht_th hs_ty ht_ty hvars
            hgts hgtt).mpr hgt))
    | weakOfStrict hst _ => exact Or.inr hst
    | weakCalcJoin hj => exact Or.inl hj
    | @weakApp s₀ s₁ t₀ t₁ Bs Bt hs ht hnt h0 h1 ih0 ih1 =>
      have hBs : Bs = Bt := by
        have h0_ty := horpoWeak_ty_eq h0
        rw [hs, ht] at h0_ty
        injection h0_ty
      subst hBs
      rcases ih0 rfl with hj0 | hst0
      · rcases ih1 rfl with hj1 | hst1
        · exact Or.inl (calcJoinable_app hs ht hj0 hj1)
        · obtain ⟨hhd, hlen0, hargs0⟩ := calcJoinable_spine_of_arr hs hj0
          have hlen : (s₀.app s₁ hs).spineArgs.length = (t₀.app t₁ ht).spineArgs.length := by
            simp only [Term.spineArgs_app, List.length_append, List.length_singleton, hlen0]
          have hweak : ∀ j : Fin (s₀.app s₁ hs).spineArgs.length,
              HorpoWeak P (.top sig) (s₀.app s₁ hs).spineArgs[j.1]
                ((t₀.app t₁ ht).spineArgs[j.1]'(hlen ▸ j.2)) := by
            intro j
            have hj : j.1 < s₀.spineArgs.length + 1 := by
              simpa only [Term.spineArgs_app, List.length_append, List.length_singleton] using j.2
            by_cases hlt : j.1 < s₀.spineArgs.length
            · have hlt' : j.1 < t₀.spineArgs.length := hlen0 ▸ hlt
              simp only [Term.spineArgs_app, List.getElem_append_left hlt,
                List.getElem_append_left hlt']
              exact .weakCalcJoin (hargs0 j.1 hlt)
            · have hjeq : j.1 = s₀.spineArgs.length := by omega
              simp only [Term.spineArgs_app]
              rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
              have hz1 : j.1 - s₀.spineArgs.length = 0 := by omega
              have hz2 : j.1 - t₀.spineArgs.length = 0 := by omega
              simp only [hz1, hz2, List.getElem_singleton]
              exact .weakOfStrict hst1
          have hi : s₀.spineArgs.length < (s₀.app s₁ hs).spineArgs.length := by
            simp only [Term.spineArgs_app, List.length_append, List.length_singleton]; omega
          have hstrict : HorpoStrict P (.top sig) (s₀.app s₁ hs).spineArgs[s₀.spineArgs.length]
              ((t₀.app t₁ ht).spineArgs[s₀.spineArgs.length]'(hlen ▸ hi)) := by
            simp only [Term.spineArgs_app]
            rw [List.getElem_append_right (le_refl _), List.getElem_append_right (by omega)]
            have hz1 : s₀.spineArgs.length - s₀.spineArgs.length = 0 := Nat.sub_self _
            have hz2 : s₀.spineArgs.length - t₀.spineArgs.length = 0 := by omega
            simp only [hz1, hz2, List.getElem_singleton]
            exact hst1
          cases hhd0 : s₀.spineHead with
          | inl f =>
            exact Or.inr (.strictFunArgs f hnt (by rw [Term.spineHead_app, hhd0])
              (by rw [Term.spineHead_app, ← hhd, hhd0]) hlen hweak
              ⟨s₀.spineArgs.length, hi⟩ hstrict)
          | inr x =>
            exact Or.inr (.strictVarArgs x hnt (by rw [Term.spineHead_app, hhd0])
              (by rw [Term.spineHead_app, ← hhd, hhd0]) hlen hweak
              ⟨s₀.spineArgs.length, hi⟩ hstrict)
      · refine Or.inr ?_
        cases hst0 with
        | strictTheory _ _ _ hs_s _ _ _ => rw [hs] at hs_s; cases hs_s
        | strictOfUntyped _ hu =>
          obtain ⟨_, f, hhs0⟩ := horpoUntyped_lhs_spec hu
          refine .strictOfUntyped (by simp only [Term.ty_app]) ?_
          refine .untypedApp f hnt (by rw [Term.spineHead_app, hhs0]) ht
            (horpoUntyped_app_left hs hu) ?_
          refine .untypedArg f hnt (by rw [Term.spineHead_app, hhs0])
            ⟨s₀.spineArgs.length, by
              rw [Term.spineArgs_app, List.length_append, List.length_singleton]; omega⟩ ?_
          simp only [Term.spineArgs_app, List.getElem_append_right (le_refl _), Nat.sub_self,
            List.getElem_singleton]
          exact h1
        | strictFunArgs f _ hhs0 hht0 hlen0 hweak0 i hstrict0 =>
          have hi' : i.1 < t₀.spineArgs.length := hlen0 ▸ i.2
          refine .strictFunArgs f hnt (by rw [Term.spineHead_app, hhs0])
            (by rw [Term.spineHead_app, hht0])
            (by simp only [Term.spineArgs_app, List.length_append, List.length_singleton, hlen0]) ?_
            ⟨i.1, by rw [Term.spineArgs_app, List.length_append, List.length_singleton]; omega⟩ ?_
          · intro j
            have hj : j.1 < s₀.spineArgs.length + 1 := by
              simpa only [Term.spineArgs_app, List.length_append, List.length_singleton] using j.2
            by_cases hlt : j.1 < s₀.spineArgs.length
            · have hlt' : j.1 < t₀.spineArgs.length := hlen0 ▸ hlt
              simp only [Term.spineArgs_app, List.getElem_append_left hlt,
                List.getElem_append_left hlt']
              exact hweak0 ⟨j.1, hlt⟩
            · have hjeq : j.1 = s₀.spineArgs.length := by omega
              simp only [Term.spineArgs_app]
              rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
              have hz1 : j.1 - s₀.spineArgs.length = 0 := by omega
              have hz2 : j.1 - t₀.spineArgs.length = 0 := by omega
              simp only [hz1, hz2, List.getElem_singleton]
              exact h1
          · simp only [Term.spineArgs_app, List.getElem_append_left i.2,
              List.getElem_append_left hi']
            exact hstrict0
        | strictVarArgs x _ hhs0 hht0 hlen0 hweak0 i hstrict0 =>
          have hi' : i.1 < t₀.spineArgs.length := hlen0 ▸ i.2
          refine .strictVarArgs x hnt (by rw [Term.spineHead_app, hhs0])
            (by rw [Term.spineHead_app, hht0])
            (by simp only [Term.spineArgs_app, List.length_append, List.length_singleton, hlen0]) ?_
            ⟨i.1, by rw [Term.spineArgs_app, List.length_append, List.length_singleton]; omega⟩ ?_
          · intro j
            have hj : j.1 < s₀.spineArgs.length + 1 := by
              simpa only [Term.spineArgs_app, List.length_append, List.length_singleton] using j.2
            by_cases hlt : j.1 < s₀.spineArgs.length
            · have hlt' : j.1 < t₀.spineArgs.length := hlen0 ▸ hlt
              simp only [Term.spineArgs_app, List.getElem_append_left hlt,
                List.getElem_append_left hlt']
              exact hweak0 ⟨j.1, hlt⟩
            · have hjeq : j.1 = s₀.spineArgs.length := by omega
              simp only [Term.spineArgs_app]
              rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
              have hz1 : j.1 - s₀.spineArgs.length = 0 := by omega
              have hz2 : j.1 - t₀.spineArgs.length = 0 := by omega
              simp only [hz1, hz2, List.getElem_singleton]
              exact h1
          · simp only [Term.spineArgs_app, List.getElem_append_left i.2,
              List.getElem_append_left hi']
            exact hstrict0
    | strictTheory _ _ _ _ _ _ _ => cases hk
    | strictOfUntyped _ _ _ => cases hk
    | strictFunArgs _ _ _ _ _ _ _ _ _ _ => cases hk
    | strictVarArgs _ _ _ _ _ _ _ _ _ _ => cases hk
    | untypedArg _ _ _ _ _ _ => cases hk
    | untypedApp _ _ _ _ _ _ _ _ => cases hk
    | untypedPrec _ _ _ _ _ _ _ _ => cases hk
    | untypedLex _ _ _ _ _ _ _ _ _ _ _ _ _ => cases hk
    | untypedMul _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => cases hk
    | untypedVal _ _ _ _ => cases hk
    | untypedVar _ _ _ _ _ => cases hk
  · rintro (hj | hst)
    · exact .weakCalcJoin hj
    · exact .weakOfStrict hst

/-- Right absorption of a calculation step into `HorpoRel P .top`:
if `HorpoRel P .top k s t` and `t →_∅ t'`, then `HorpoRel P .top k s t'`. -/
theorem horpoRel_top_of_calcStep_right {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {P : HorpoParams I} {k : HorpoKind} {s t : Term sig} (h : HorpoRel P (.top sig) k s t) :
    ∀ {t' : Term sig}, CalcStep I t t' → HorpoRel P (.top sig) k s t' := by
  induction h with
  | @weakTheory s t srt hs_th ht_th hs_ty ht_ty hvars hent =>
    intro t' hstep
    obtain ⟨hgts, hgtt⟩ := groundTheory_pair_of_sub_top hs_th ht_th hvars
    have hgtt' : t'.IsGroundTheory := (calcStep_isGroundTheory_iff hstep).mp hgtt
    have ht'_ty : t'.ty = .sort srt.1 := (rewriteStep_ty_eq hstep).symm.trans ht_ty
    have hvars' : s.vars ∪ t'.vars ⊆ (LogicalConstraint.top sig).term.vars := by
      rw [← calcStep_vars_eq hstep]; exact hvars
    have hge := (P.entails_top_mkGeConstraint_iff srt s t hs_th ht_th hs_ty ht_ty hvars
      hgts hgtt).mp hent
    rw [calcStep_evalSort_eq hstep srt hgtt hgtt' ht_ty ht'_ty] at hge
    exact .weakTheory srt hs_th hgtt'.is_theory hs_ty ht'_ty hvars'
      ((P.entails_top_mkGeConstraint_iff srt s t' hs_th hgtt'.is_theory hs_ty ht'_ty hvars'
        hgts hgtt').mpr hge)
  | weakOfStrict _ ih => intro t' hstep; exact .weakOfStrict (ih hstep)
  | weakCalcJoin hj =>
    intro t' hstep
    exact .weakCalcJoin ((calcJoinable_equivalence I).trans hj ⟨t', .single hstep, .refl⟩)
  | @weakApp s₀ s₁ t₀ t₁ Bs Bt hs ht hnt h0 h1 ih0 ih1 =>
    intro t' hstep
    by_cases hroot : IsCalcRoot I (t₀.app t₁ ht) t'
    · have hgt_t := hroot.lhs_isGroundTheory
      have hv' := hroot.rhs_isValue
      have hty_eq : (s₀.app s₁ hs).ty = t'.ty := by
        have h0_ty := horpoWeak_ty_eq h0
        rw [hs, ht] at h0_ty
        injection h0_ty with _ hB
        exact (Term.ty_app _ _ _).trans (hB.trans ((Term.ty_app _ _ _).symm.trans
          (rewriteStep_ty_eq hstep)))
      cases hhd : (s₀.app s₁ hs).spineHead with
      | inl f => exact .weakOfStrict (.strictOfUntyped hty_eq (.untypedVal f hnt hhd hv'))
      | inr x =>
        exfalso
        have hhs0 : s₀.spineHead = .inr x := by simpa only [Term.spineHead_app] using hhd
        have ht0_hd : t₀.spineHead = .inr x := by
          rcases horpoWeak_top_iff.mp h0 with hj0 | hst0
          · exact (calcJoinable_spine_of_arr hs hj0).1.symm.trans hhs0
          · cases hst0 with
            | strictTheory _ _ _ hts _ _ _ => rw [hs] at hts; cases hts
            | strictOfUntyped _ hu =>
              obtain ⟨_, f, hf⟩ := horpoUntyped_lhs_spec hu
              rw [hhs0] at hf; cases hf
            | strictFunArgs _ _ hf _ _ _ _ _ => rw [hhs0] at hf; cases hf
            | strictVarArgs y _ hy hty' _ _ _ _ =>
              rw [hhs0] at hy; injection hy with hxy; subst hxy; exact hty'
        have hx_t : x ∈ (t₀.app t₁ ht).vars :=
          Term.mem_vars_of_spineHead_var (by rw [Term.spineHead_app, ht0_hd])
        rw [(Term.isGround_iff _).mp hgt_t.is_ground] at hx_t
        exact hx_t
    · generalize heq : t₀.app t₁ ht = a at hstep hroot
      cases hstep with
      | rule hρ _ => exact hρ.elim
      | calcRoot hc => exact (hroot hc).elim
      | @appLeft a₀ a₀' a₁ B' h₀ h₀' hst =>
        have hp : t₀.pre.app t₁.pre = a₀.pre.app a₁.pre := by
          simpa only [Term.pre_app] using congrArg Term.pre heq
        injection hp with hp0 hp1
        obtain rfl : t₀ = a₀ := Term.ext hp0
        obtain rfl : t₁ = a₁ := Term.ext hp1
        exact .weakApp hs h₀' hnt (ih0 hst) h1
      | @appRight a₀ a₁ a₁' B' h₁ h₁' hst =>
        have hp : t₀.pre.app t₁.pre = a₀.pre.app a₁.pre := by
          simpa only [Term.pre_app] using congrArg Term.pre heq
        injection hp with hp0 hp1
        obtain rfl : t₀ = a₀ := Term.ext hp0
        obtain rfl : t₁ = a₁ := Term.ext hp1
        exact .weakApp hs h₁' hnt h0 (ih1 hst)
  | @strictTheory s t srt hs_th ht_th hs_ty ht_ty hvars hent =>
    intro t' hstep
    obtain ⟨hgts, hgtt⟩ := groundTheory_pair_of_sub_top hs_th ht_th hvars
    have hgtt' : t'.IsGroundTheory := (calcStep_isGroundTheory_iff hstep).mp hgtt
    have ht'_ty : t'.ty = .sort srt.1 := (rewriteStep_ty_eq hstep).symm.trans ht_ty
    have hvars' : s.vars ∪ t'.vars ⊆ (LogicalConstraint.top sig).term.vars := by
      rw [← calcStep_vars_eq hstep]; exact hvars
    have hgt := (P.entails_top_mkGtConstraint_iff srt s t hs_th ht_th hs_ty ht_ty hvars
      hgts hgtt).mp hent
    rw [calcStep_evalSort_eq hstep srt hgtt hgtt' ht_ty ht'_ty] at hgt
    exact .strictTheory srt hs_th hgtt'.is_theory hs_ty ht'_ty hvars'
      ((P.entails_top_mkGtConstraint_iff srt s t' hs_th hgtt'.is_theory hs_ty ht'_ty hvars'
        hgts hgtt').mpr hgt)
  | strictOfUntyped hty _ ih =>
    intro t' hstep
    exact .strictOfUntyped (hty.trans (rewriteStep_ty_eq hstep)) (ih hstep)
  | @strictFunArgs s t f hnt hhs hht hlen hweak i hstrict ihw ihs =>
    intro t' hstep
    by_cases hroot : IsCalcRoot I t t'
    · have hv' := hroot.rhs_isValue
      have hty : s.ty = t'.ty :=
        (Term.ty_eq_of_spineHead_eq_of_length_eq (hhs.trans hht.symm) hlen).trans
          (rewriteStep_ty_eq hstep)
      exact .strictOfUntyped hty (.untypedVal f hnt hhs hv')
    · obtain ⟨hhd, hlen_tt', idx, hidx, hstep_idx, hrest⟩ :=
        calcStep_spine_of_not_root hstep hroot
      refine .strictFunArgs f hnt hhs (hhd.symm.trans hht) (hlen.trans hlen_tt') ?_ i ?_
      · intro j
        by_cases hj_idx : j.1 = idx
        · have hstep' : CalcStep I (t.spineArgs[j.1]'(hlen ▸ j.2))
              (t'.spineArgs[j.1]'((hlen.trans hlen_tt') ▸ j.2)) := by
            simpa only [hj_idx] using hstep_idx
          exact ihw j hstep'
        · rw [← hrest j.1 (hlen ▸ j.2) hj_idx]
          exact hweak j
      · by_cases hi_idx : i.1 = idx
        · have hstep' : CalcStep I (t.spineArgs[i.1]'(hlen ▸ i.2))
              (t'.spineArgs[i.1]'((hlen.trans hlen_tt') ▸ i.2)) := by
            simpa only [hi_idx] using hstep_idx
          exact ihs hstep'
        · rw [← hrest i.1 (hlen ▸ i.2) hi_idx]
          exact hstrict
  | @strictVarArgs s t x hnt hhs hht hlen hweak i hstrict ihw ihs =>
    intro t' hstep
    have hnot : ¬ IsCalcRoot I t t' := fun hroot ↦ hroot.not_var_head hht
    obtain ⟨hhd, hlen_tt', idx, hidx, hstep_idx, hrest⟩ :=
      calcStep_spine_of_not_root hstep hnot
    refine .strictVarArgs x hnt hhs (hhd.symm.trans hht) (hlen.trans hlen_tt') ?_ i ?_
    · intro j
      by_cases hj_idx : j.1 = idx
      · have hstep' : CalcStep I (t.spineArgs[j.1]'(hlen ▸ j.2))
            (t'.spineArgs[j.1]'((hlen.trans hlen_tt') ▸ j.2)) := by
          simpa only [hj_idx] using hstep_idx
        exact ihw j hstep'
      · rw [← hrest j.1 (hlen ▸ j.2) hj_idx]
        exact hweak j
    · by_cases hi_idx : i.1 = idx
      · have hstep' : CalcStep I (t.spineArgs[i.1]'(hlen ▸ i.2))
            (t'.spineArgs[i.1]'((hlen.trans hlen_tt') ▸ i.2)) := by
          simpa only [hi_idx] using hstep_idx
        exact ihs hstep'
      · rw [← hrest i.1 (hlen ▸ i.2) hi_idx]
        exact hstrict
  | @untypedArg s t f hnt hhs i _ ih =>
    intro t' hstep
    exact .untypedArg f hnt hhs i (ih hstep)
  | @untypedApp s t₀ t₁ B f hnt hhs ht h0 h1 ih0 ih1 =>
    intro t' hstep
    by_cases hroot : IsCalcRoot I (t₀.app t₁ ht) t'
    · exact .untypedVal f hnt hhs hroot.rhs_isValue
    · generalize heq : t₀.app t₁ ht = a at hstep hroot
      cases hstep with
      | rule hρ _ => exact hρ.elim
      | calcRoot hc => exact (hroot hc).elim
      | @appLeft a₀ a₀' a₁ B' h₀ h₀' hst =>
        have hp : t₀.pre.app t₁.pre = a₀.pre.app a₁.pre := by
          simpa only [Term.pre_app] using congrArg Term.pre heq
        injection hp with hp0 hp1
        obtain rfl : t₀ = a₀ := Term.ext hp0
        obtain rfl : t₁ = a₁ := Term.ext hp1
        exact .untypedApp f hnt hhs h₀' (ih0 hst) h1
      | @appRight a₀ a₁ a₁' B' h₁ h₁' hst =>
        have hp : t₀.pre.app t₁.pre = a₀.pre.app a₁.pre := by
          simpa only [Term.pre_app] using congrArg Term.pre heq
        injection hp with hp0 hp1
        obtain rfl : t₀ = a₀ := Term.ext hp0
        obtain rfl : t₁ = a₁ := Term.ext hp1
        exact .untypedApp f hnt hhs h₁' h0 (ih1 hst)
  | @untypedPrec s t f g hnt hhs hht hfg hargs ih =>
    intro t' hstep
    by_cases hroot : IsCalcRoot I t t'
    · exact .untypedVal f hnt hhs hroot.rhs_isValue
    · obtain ⟨hhd, hlen_tt', idx, hidx, hstep_idx, hrest⟩ :=
        calcStep_spine_of_not_root hstep hroot
      refine .untypedPrec f g hnt hhs (hhd.symm.trans hht) hfg ?_
      intro j
      have hj : j.1 < t.spineArgs.length := by rw [hlen_tt']; exact j.2
      by_cases hj_idx : j.1 = idx
      · have hstep' : CalcStep I t.spineArgs[j.1] (t'.spineArgs[j.1]'j.2) := by
          simpa only [hj_idx] using hstep_idx
        exact ih ⟨j.1, hj⟩ hstep'
      · rw [← hrest j.1 hj hj_idx]
        exact hargs ⟨j.1, hj⟩
  | @untypedLex s t f hnt hhs hht hstat i hi hstrict hweak hargs ihs ihw iha =>
    intro t' hstep
    by_cases hroot : IsCalcRoot I t t'
    · exact .untypedVal f hnt hhs hroot.rhs_isValue
    · obtain ⟨hhd, hlen_tt', idx, hidx, hstep_idx, hrest⟩ :=
        calcStep_spine_of_not_root hstep hroot
      have hi' : i < min s.spineArgs.length t'.spineArgs.length := hlen_tt' ▸ hi
      have hit : i < t.spineArgs.length := lt_of_lt_of_le hi (min_le_right _ _)
      refine .untypedLex f hnt hhs (hhd.symm.trans hht) hstat i hi' ?_ ?_ ?_
      · by_cases hi_idx : i = idx
        · have hstep' : CalcStep I t.spineArgs[i] (t'.spineArgs[i]'(hlen_tt' ▸ hit)) := by
            simpa only [hi_idx] using hstep_idx
          exact ihs hstep'
        · rw [← hrest i hit hi_idx]
          exact hstrict
      · intro j
        by_cases hj_idx : j.1 = idx
        · have hstep' : CalcStep I (t.spineArgs[j.1]'(lt_trans j.2 hit))
              (t'.spineArgs[j.1]'(hlen_tt' ▸ lt_trans j.2 hit)) := by
            simpa only [hj_idx] using hstep_idx
          exact ihw j hstep'
        · rw [← hrest j.1 (lt_trans j.2 hit) hj_idx]
          exact hweak j
      · intro j
        have hj : j.1 < t.spineArgs.length := by rw [hlen_tt']; exact j.2
        by_cases hj_idx : j.1 = idx
        · have hstep' : CalcStep I t.spineArgs[j.1] (t'.spineArgs[j.1]'j.2) := by
            simpa only [hj_idx] using hstep_idx
          exact iha ⟨j.1, hj⟩ hstep'
        · rw [← hrest j.1 hj hj_idx]
          exact hargs ⟨j.1, hj⟩
  | @untypedMul s t f k hk hnt hhs hht hstat hkn xs ys xs' ys' hps hpt hys hlen hweak pick
      hstrict hargs ihw ihs iha =>
    intro t' hstep
    by_cases hroot : IsCalcRoot I t t'
    · exact .untypedVal f hnt hhs hroot.rhs_isValue
    · obtain ⟨hhd, hlen_tt', idx, hidx, hstep_idx, hrest⟩ :=
        calcStep_spine_of_not_root hstep hroot
      have hargs' : ∀ j : Fin t'.spineArgs.length,
          HorpoUntyped P (.top sig) s t'.spineArgs[j.1] := by
        intro j
        have hj : j.1 < t.spineArgs.length := by rw [hlen_tt']; exact j.2
        by_cases hj_idx : j.1 = idx
        · have hstep' : CalcStep I t.spineArgs[j.1] (t'.spineArgs[j.1]'j.2) := by
            simpa only [hj_idx] using hstep_idx
          exact iha ⟨j.1, hj⟩ hstep'
        · rw [← hrest j.1 hj hj_idx]
          exact hargs ⟨j.1, hj⟩
      have hrep := perm_replace_of_mem_take (k := k) hlen_tt' hidx hrest hpt
      by_cases hik : idx < k
      · rcases hrep.1 hik with ⟨m, hxm, hperm'⟩ | ⟨m, hym, hperm'⟩
        · refine .untypedMul f k hk hnt hhs (hhd.symm.trans hht) hstat (hlen_tt' ▸ hkn)
            xs ys (xs'.set m.1 (t'.spineArgs[idx]'(hlen_tt' ▸ hidx))) ys'
            hps hperm' hys (by rw [List.length_set]; exact hlen) ?_ pick hstrict hargs'
          intro j
          by_cases hjm : j.1 = m.1
          · have hset_eq : (xs'.set m.1 (t'.spineArgs[idx]'(hlen_tt' ▸ hidx)))[j.1]'(by
                rw [List.length_set]; exact hlen ▸ j.2) =
                t'.spineArgs[idx]'(hlen_tt' ▸ hidx) := by
              simp only [hjm, List.getElem_set_self]
            rw [hset_eq]
            have hstep' : CalcStep I (xs'[j.1]'(hlen ▸ j.2))
                (t'.spineArgs[idx]'(hlen_tt' ▸ hidx)) := by
              have hxj : xs'[j.1]'(hlen ▸ j.2) = t.spineArgs[idx] :=
                (show xs'[j.1]'(hlen ▸ j.2) = xs'[m.1] by congr 1).trans hxm
              rw [hxj]; exact hstep_idx
            exact ihw j hstep'
          · rw [List.getElem_set_ne (Ne.symm hjm)]
            exact hweak j
        · refine .untypedMul f k hk hnt hhs (hhd.symm.trans hht) hstat (hlen_tt' ▸ hkn)
            xs ys xs' (ys'.set m.1 (t'.spineArgs[idx]'(hlen_tt' ▸ hidx)))
            hps hperm' hys hlen hweak
            (fun j ↦ pick ⟨j.1, by simpa only [List.length_set] using j.2⟩) ?_ hargs'
          intro j
          have hj : j.1 < ys'.length := by simpa only [List.length_set] using j.2
          by_cases hjm : j.1 = m.1
          · have hset_eq : (ys'.set m.1 (t'.spineArgs[idx]'(hlen_tt' ▸ hidx)))[j.1] =
                t'.spineArgs[idx]'(hlen_tt' ▸ hidx) := by
              simp only [hjm, List.getElem_set_self]
            rw [hset_eq]
            have hstep' : CalcStep I ys'[j.1] (t'.spineArgs[idx]'(hlen_tt' ▸ hidx)) := by
              have hyj : ys'[j.1] = t.spineArgs[idx] :=
                (show ys'[j.1] = ys'[m.1] by congr 1).trans hym
              rw [hyj]; exact hstep_idx
            exact ihs ⟨j.1, hj⟩ hstep'
          · rw [List.getElem_set_ne (Ne.symm hjm)]
            exact hstrict ⟨j.1, hj⟩
      · have htk := hrep.2 (Nat.le_of_not_lt hik)
        exact .untypedMul f k hk hnt hhs (hhd.symm.trans hht) hstat (hlen_tt' ▸ hkn)
          xs ys xs' ys' hps (htk ▸ hpt) hys hlen hweak pick hstrict hargs'
  | @untypedVal s t f hnt hhs hv =>
    intro t' hstep
    exact (not_calcStep_of_isValue hv hstep).elim
  | @untypedVar s f x hnt hhs hx =>
    rw [LogicalConstraint.vars_top] at hx
    exact hx.elim

/-- Right absorption of a single calculation step into `HorpoStrict P .top`. -/
theorem horpoStrict_top_of_calcStep_right {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {P : HorpoParams I} {s t t' : Term sig} (h : HorpoStrict P (.top sig) s t)
    (hstep : CalcStep I t t') : HorpoStrict P (.top sig) s t' :=
  horpoRel_top_of_calcStep_right h hstep

/-- Right absorption of `ReflTransGen (CalcStep I)` into `HorpoStrict P .top`. -/
theorem horpoStrict_top_of_calcSteps_right {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {P : HorpoParams I} {s t t' : Term sig} (h : HorpoStrict P (.top sig) s t)
    (hsteps : Relation.ReflTransGen (CalcStep I) t t') : HorpoStrict P (.top sig) s t' := by
  induction hsteps with
  | refl => exact h
  | tail _ hstep ih => exact horpoStrict_top_of_calcStep_right ih hstep

/-- `HorpoStrict P .top` descends to unique `→_∅`-normal forms:
`s ≻_⊤ t → calcNf I s ≻_⊤ calcNf I t`. -/
theorem horpoStrict_top_calcNf {sig : Signature.{u}} {I : Interpretation.{u, v} sig}
    {P : HorpoParams I} {s t : Term sig} (h : HorpoStrict P (.top sig) s t) :
    HorpoStrict P (.top sig) (calcNf I s) (calcNf I t) := by
  have h1 : HorpoStrict P (.top sig) (calcNf I s) t :=
    calcJoinable_horpoStrict_top_left ⟨calcNf I s, .refl, calcSteps_to_calcNf I s⟩ h
  exact horpoStrict_top_of_calcSteps_right h1 (calcSteps_to_calcNf I t)

end Papers.arxiv_2307_13519
