module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Barcelo, Alexander Kozachinskiy,
   Anthony Widjaja Lin, Vladimir Podolskii, "Logical Languages Accepted by Transformer Encoders
   with Hard Attention", arXiv:2310.03817, https://arxiv.org/abs/2310.03817. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03817.Defs
public import Papers.arxiv_2310_03817.WilkeBlocks

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith

/-!
# Wilke's Theorem: Aperiodic Finite Semigroups to Pure-Future LTL

This module proves unconditionally under standard Lean axioms Wilke's (1999) algebraic theorem
converting any language over a finite alphabet recognized by a finite aperiodic semigroup into a
pure-future linear temporal logic (`LTLMon` with no unary numerical predicates) formula:

- `wilke_aperiodic_ltl`: every fiber `{w ≠ [] | evalSemigroup h w hw = target}` of a morphism
  `h : α → S` into a finite aperiodic semigroup `S` is definable by a pure `LTLMon α` formula.
- `wilke_aperiodic_monoid`: universe-polymorphic wrapper for finite aperiodic monoids.

This theorem is reused in both `Kamp.lean` (Proposition 2: `FO(Mon) = LTL(Mon)`) and
`UHATExpressivity.lean` (Corollary 1: `Regular ∩ AC^0 ⊆ UHAT`).

All declarations live inside `namespace Papers.arxiv_2310_03817`.
-/

public section

namespace Papers.arxiv_2310_03817

/-- Lift a pure `LTLMon S'` formula to `LTLMon α` evaluated at long-block start positions, given
pure formulas `blockEq m'` recognizing each `m' : S'` at a long-block start. -/
private def liftBlock {α S' : Type*} (a : α) (blockEq : S' → LTLMon α) : LTLMon S' → LTLMon α
  | .letter m' => blockEq m'
  | .numPred Θ => .numPred Θ
  | .bot => .bot
  | .not φ => .not (liftBlock a blockEq φ)
  | .or φ ψ => .or (liftBlock a blockEq φ) (liftBlock a blockEq ψ)
  | .next φ =>
      .untilOp (.not (isPreStart a)) (lAnd (isPreStart a) (.next (liftBlock a blockEq φ)))
  | .untilOp φ ψ =>
      .or (liftBlock a blockEq ψ)
        (lAnd (liftBlock a blockEq φ)
          (.untilOp (lImp (isPreStart a) (.next (liftBlock a blockEq φ)))
            (lAnd (isPreStart a) (.next (liftBlock a blockEq ψ)))))

private theorem isPure_liftBlock {α S' : Type*} (a : α) {blockEq : S' → LTLMon α}
    (hbe : ∀ m', (blockEq m').IsPure) {φ : LTLMon S'} (hp : φ.IsPure) :
    (liftBlock a blockEq φ).IsPure := by
  induction φ with
  | letter m' => exact hbe m'
  | numPred _ => exact hp
  | bot => trivial
  | not _ ih => exact ih hp
  | or _ _ ih₁ ih₂ => exact ⟨ih₁ hp.1, ih₂ hp.2⟩
  | next _ ih => exact ⟨isPure_isPreStart a, isPure_lAnd (isPure_isPreStart a) (ih hp)⟩
  | untilOp _ _ ih₁ ih₂ =>
    exact ⟨ih₂ hp.2, isPure_lAnd (ih₁ hp.1)
      ⟨isPure_lImp (isPure_isPreStart a) (ih₁ hp.1),
       isPure_lAnd (isPure_isPreStart a) (ih₂ hp.2)⟩⟩

private theorem sat_liftBlock {α S' : Type*} [DecidableEq α] (a : α) {blockEq : S' → LTLMon α}
    (w : List α) (hw : w ≠ []) (valOf : Fin w.length → S')
    (hbe : ∀ i : Fin w.length, i ∈ longStarts a w → ∀ m' : S',
      LTLMon.Sat w hw i (blockEq m') ↔ valOf i = m')
    (hls : longStarts a w ≠ []) :
    ∀ (φ : LTLMon S'), φ.IsPure →
      ∀ (t : Fin (longStarts a w).length),
        LTLMon.Sat w hw ((longStarts a w)[t]) (liftBlock a blockEq φ) ↔
          LTLMon.Sat ((longStarts a w).map valOf) (by simp [hls]) ⟨t.val, by simp⟩ φ := by
  set ls := longStarts a w
  have hpw : List.Pairwise (· < ·) ls := pairwise_lt_longStarts a w
  have hpre_iff : ∀ k : Fin w.length,
      LTLMon.Sat w hw k (isPreStart a) ↔
        ∃ hk1 : k.val + 1 < w.length, (⟨k.val + 1, hk1⟩ : Fin w.length) ∈ ls := by
    intro k
    rw [sat_isPreStart]
    constructor
    · rintro ⟨hkne, hk1, hka, hk2⟩
      exact ⟨hk1, (mem_longStarts a).mpr ⟨hka, fun _ ↦ by simpa using hkne, hk2⟩⟩
    · rintro ⟨hk1, hmem⟩
      obtain ⟨hka, hprev, hk2⟩ := (mem_longStarts a).mp hmem
      exact ⟨by simpa using hprev (Nat.zero_lt_succ k.val), hk1, hka, hk2⟩
  change ∀ (φ : LTLMon S'), φ.IsPure →
    ∀ (t : Fin ls.length),
      LTLMon.Sat w hw (ls[t]) (liftBlock a blockEq φ) ↔
        LTLMon.Sat (ls.map valOf) (by simp [hls]) ⟨t.val, by simp⟩ φ
  intro φ hp
  induction φ with
  | letter m' =>
    intro t
    simp only [liftBlock, LTLMon.sat_letter]
    have hget : (ls.map valOf)[(⟨t.val, by simp⟩ : Fin (ls.map valOf).length)] = valOf (ls[t]) := by
      simp
    rw [hget]
    exact hbe (ls[t]) (List.getElem_mem t.isLt) m'
  | numPred _ => exact False.elim hp
  | bot => intros; simp [liftBlock]
  | not φ ih => intro t; simp only [liftBlock, LTLMon.sat_not, ih hp t]
  | or φ ψ ih₁ ih₂ => intro t; simp only [liftBlock, LTLMon.sat_or, ih₁ hp.1 t, ih₂ hp.2 t]
  | next φ ih =>
    intro t
    simp only [liftBlock, LTLMon.sat_untilOp, sat_lAnd, LTLMon.sat_not, LTLMon.sat_next,
      List.length_map]
    constructor
    · rintro ⟨k, htk, ⟨hkpre, hk1, hksat⟩, hbef⟩
      obtain ⟨hk1', hmem⟩ := (hpre_iff k).mp hkpre
      obtain ⟨t', ht', hget'⟩ := List.mem_iff_getElem.mp hmem
      have htk' : (ls[t]).val ≤ k.val := htk
      have ht_lt : t.val < t' := by
        by_contra hle
        rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hgt
        · have heq : (ls[t]).val = k.val + 1 := by simpa using congrArg Fin.val hget'
          omega
        · have hlt := List.pairwise_iff_getElem.mp hpw t' t.val ht' t.isLt hgt
          rw [hget'] at hlt
          have hlt' : k.val + 1 < (ls[t]).val := hlt
          omega
      have ht'_eq : t' = t.val + 1 := by
        by_contra hne
        have ht1 : t.val + 1 < ls.length := by omega
        have hlt1 := List.pairwise_iff_getElem.mp hpw t.val (t.val + 1) t.isLt ht1 (by omega)
        have hlt2 := List.pairwise_iff_getElem.mp hpw (t.val + 1) t' ht1 ht' (by omega)
        rw [hget'] at hlt2
        have hlt1' : (ls[t]).val < (ls[t.val + 1]'ht1).val := hlt1
        have hlt2' : (ls[t.val + 1]'ht1).val < k.val + 1 := hlt2
        have hl1 : (ls[t.val + 1]'ht1).val < w.length := (ls[t.val + 1]'ht1).isLt
        let k' : Fin w.length := ⟨(ls[t.val + 1]'ht1).val - 1, by omega⟩
        have hk'1 : k'.val + 1 < w.length := by dsimp [k']; omega
        have hk'pre : LTLMon.Sat w hw k' (isPreStart a) :=
          (hpre_iff k').mpr ⟨hk'1, by
            convert List.getElem_mem ht1 using 1; ext; dsimp [k']; omega⟩
        exact hbef k' (Fin.le_def.mpr (by dsimp [k']; omega))
          (Fin.lt_def.mpr (by dsimp [k']; omega)) hk'pre
      have ht1 : t.val + 1 < ls.length := by omega
      refine ⟨ht1, (ih hp ⟨t.val + 1, ht1⟩).mp ?_⟩
      have hget1 : ls[(⟨t.val + 1, ht1⟩ : Fin ls.length)] = ⟨k.val + 1, hk1⟩ := by
        ext; simpa [ht'_eq] using congrArg Fin.val hget'
      rw [hget1]
      exact hksat
    · rintro ⟨ht1, hsat⟩
      have hlt := List.pairwise_iff_getElem.mp hpw t.val (t.val + 1) t.isLt ht1 (by omega)
      have hlt' : (ls[t]).val < (ls[t.val + 1]'ht1).val := hlt
      have hl1 : (ls[t.val + 1]'ht1).val < w.length := (ls[t.val + 1]'ht1).isLt
      let k : Fin w.length := ⟨(ls[t.val + 1]'ht1).val - 1, by omega⟩
      have hk1 : k.val + 1 < w.length := by dsimp [k]; omega
      have hkeq : (⟨k.val + 1, hk1⟩ : Fin w.length) = ls[t.val + 1]'ht1 := by
        ext; dsimp [k]; omega
      refine ⟨k, Fin.le_def.mpr (by dsimp [k]; omega),
        ⟨(hpre_iff k).mpr ⟨hk1, hkeq ▸ List.getElem_mem ht1⟩, hk1,
          by rw [hkeq]; exact (ih hp ⟨t.val + 1, ht1⟩).mpr hsat⟩, fun m htm hmk hmpre ↦ ?_⟩
      obtain ⟨hm1, hmem⟩ := (hpre_iff m).mp hmpre
      obtain ⟨t', ht', hget'⟩ := List.mem_iff_getElem.mp hmem
      have htm' : (ls[t]).val ≤ m.val := htm
      have hmk' : m.val < k.val := hmk
      have hlt1 : ls[t] < ls[t']'ht' := by
        rw [hget']; exact Fin.lt_def.mpr (Nat.lt_succ_of_le htm')
      have hlt2 : ls[t']'ht' < ls[t.val + 1]'ht1 := by
        rw [hget']; exact Fin.lt_def.mpr (by dsimp [k] at hmk' ⊢; omega)
      have ht_lt : t.val < t' := by
        by_contra hle
        rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hgt
        · exact lt_irrefl _ hlt1
        · exact lt_asymm hlt1 (List.pairwise_iff_getElem.mp hpw t' t.val ht' t.isLt hgt)
      have ht'_lt : t' < t.val + 1 := by
        by_contra hle
        rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hgt
        · exact lt_irrefl _ hlt2
        · exact lt_asymm hlt2 (List.pairwise_iff_getElem.mp hpw (t.val + 1) t' ht1 ht' hgt)
      omega
  | untilOp φ ψ ih₁ ih₂ =>
    intro t
    simp only [liftBlock, LTLMon.sat_or, sat_lAnd, LTLMon.sat_untilOp, sat_lImp, LTLMon.sat_next]
    constructor
    · rintro (hpsi0 | ⟨hphi0, k, htk, ⟨hkpre, hk1, hksat⟩, hmid⟩)
      · exact ⟨⟨t.val, by simp⟩, le_rfl, (ih₂ hp.2 t).mp hpsi0,
          fun m htm hmt ↦ absurd (lt_of_le_of_lt htm hmt) (lt_irrefl _)⟩
      · obtain ⟨hk1', hmem⟩ := (hpre_iff k).mp hkpre
        obtain ⟨t', ht', hget'⟩ := List.mem_iff_getElem.mp hmem
        have htk' : (ls[t]).val ≤ k.val := htk
        have ht_lt : t.val < t' := by
          by_contra hle
          rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hgt
          · have heq : (ls[t]).val = k.val + 1 := by simpa using congrArg Fin.val hget'
            omega
          · have hlt := List.pairwise_iff_getElem.mp hpw t' t.val ht' t.isLt hgt
            rw [hget'] at hlt
            have hlt' : k.val + 1 < (ls[t]).val := hlt
            omega
        have hget1 : ls[(⟨t', ht'⟩ : Fin ls.length)] = ⟨k.val + 1, hk1⟩ := by
          ext; simpa using congrArg Fin.val hget'
        refine ⟨⟨t', by rw [List.length_map]; exact ht'⟩, Fin.le_def.mpr (by dsimp; omega),
          (ih₂ hp.2 ⟨t', ht'⟩).mp (by rw [hget1]; exact hksat), fun m htm hmt' ↦ ?_⟩
        rcases eq_or_lt_of_le htm with hmeq | htm_lt
        · have hmv : m = ⟨t.val, by simp⟩ := by ext; exact (congrArg Fin.val hmeq).symm
          rw [hmv]
          exact (ih₁ hp.1 t).mp hphi0
        · have hm_lt : m.val < ls.length := by simpa using m.isLt
          have hlt1 := List.pairwise_iff_getElem.mp hpw t.val m.val t.isLt hm_lt htm_lt
          have hlt2 := List.pairwise_iff_getElem.mp hpw m.val t' hm_lt ht' hmt'
          rw [hget'] at hlt2
          have hlt1' : (ls[t]).val < (ls[m.val]'hm_lt).val := hlt1
          have hlt2' : (ls[m.val]'hm_lt).val < k.val + 1 := hlt2
          have hlm : (ls[m.val]'hm_lt).val < w.length := (ls[m.val]'hm_lt).isLt
          let k' : Fin w.length := ⟨(ls[m.val]'hm_lt).val - 1, by omega⟩
          have hk'1 : k'.val + 1 < w.length := by dsimp [k']; omega
          have hk'eq : (⟨k'.val + 1, hk'1⟩ : Fin w.length) = ls[m.val]'hm_lt := by
            ext; dsimp [k']; omega
          have hk'pre : LTLMon.Sat w hw k' (isPreStart a) :=
            (hpre_iff k').mpr ⟨hk'1, hk'eq ▸ List.getElem_mem hm_lt⟩
          obtain ⟨hk'1', hsat'⟩ := hmid k'
            (Fin.le_def.mpr (by dsimp [k']; omega)) (Fin.lt_def.mpr (by dsimp [k']; omega)) hk'pre
          exact (ih₁ hp.1 ⟨m.val, hm_lt⟩).mp (by
            have : (⟨k'.val + 1, hk'1'⟩ : Fin w.length) = ls[m.val]'hm_lt := by
              ext; exact congrArg Fin.val hk'eq
            rw [this] at hsat'
            exact hsat')
    · rintro ⟨m, htm, hmsat, hall⟩
      rcases eq_or_lt_of_le htm with hmeq | htm_lt
      · left
        have hmv : m = ⟨t.val, by simp⟩ := by ext; exact (congrArg Fin.val hmeq).symm
        rw [hmv] at hmsat
        exact (ih₂ hp.2 t).mpr hmsat
      · right
        have hm_lt : m.val < ls.length := by simpa using m.isLt
        have hlt := List.pairwise_iff_getElem.mp hpw t.val m.val t.isLt hm_lt htm_lt
        have hlt' : (ls[t]).val < (ls[m.val]'hm_lt).val := hlt
        have hlm : (ls[m.val]'hm_lt).val < w.length := (ls[m.val]'hm_lt).isLt
        let k : Fin w.length := ⟨(ls[m.val]'hm_lt).val - 1, by omega⟩
        have hk1 : k.val + 1 < w.length := by dsimp [k]; omega
        have hkeq : (⟨k.val + 1, hk1⟩ : Fin w.length) = ls[m.val]'hm_lt := by
          ext; dsimp [k]; omega
        refine ⟨(ih₁ hp.1 t).mpr (hall ⟨t.val, by simp⟩ le_rfl htm_lt), k,
          Fin.le_def.mpr (by dsimp [k]; omega),
          ⟨(hpre_iff k).mpr ⟨hk1, hkeq ▸ List.getElem_mem hm_lt⟩, hk1,
            by rw [hkeq]; exact (ih₂ hp.2 ⟨m.val, hm_lt⟩).mpr hmsat⟩,
          fun k' htk' hk'k hk'pre ↦ ?_⟩
        obtain ⟨hk'1, hmem⟩ := (hpre_iff k').mp hk'pre
        obtain ⟨t', ht', hget'⟩ := List.mem_iff_getElem.mp hmem
        have htk'' : (ls[t]).val ≤ k'.val := htk'
        have hk'k' : k'.val < k.val := hk'k
        have hlt1 : ls[t] < ls[t']'ht' := by
          rw [hget']; exact Fin.lt_def.mpr (Nat.lt_succ_of_le htk'')
        have hlt2 : ls[t']'ht' < ls[m.val]'hm_lt := by
          rw [hget']; exact Fin.lt_def.mpr (by dsimp [k] at hk'k' ⊢; omega)
        have ht_lt : t.val < t' := by
          by_contra hle
          rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hgt
          · exact lt_irrefl _ hlt1
          · exact lt_asymm hlt1 (List.pairwise_iff_getElem.mp hpw t' t.val ht' t.isLt hgt)
        have ht'_lt : t' < m.val := by
          by_contra hle
          rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hgt
          · exact lt_irrefl _ hlt2
          · exact lt_asymm hlt2 (List.pairwise_iff_getElem.mp hpw m.val t' hm_lt ht' hgt)
        refine ⟨hk'1, ?_⟩
        rw [← hget']
        exact (ih₁ hp.1 ⟨t', ht'⟩).mpr
          (hall ⟨t', by rw [List.length_map]; exact ht'⟩
            (Fin.le_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega)))

/-- If `s * ·` is surjective on a finite aperiodic semigroup `S`, then `s` is a left identity. -/
private theorem left_id_of_surjective_aperiodic {S : Type*} [Finite S] [Semigroup S]
    (hS : IsAperiodicSemigroup S) {s : S} (hsurj : Function.Surjective (s * ·)) :
    ∀ x : S, s * x = x := by
  obtain ⟨ω, hω⟩ := isAperiodicSemigroup_iff.mp hS
  have hinj : Function.Injective (s * ·) := Finite.injective_iff_surjective.mpr hsurj
  have hiter : ∀ (k : ℕ) (x : S), (s * ·)^[k + 1] x = spow s k * x := by
    intro k
    induction k with
    | zero => intro x; simp [spow_zero]
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', ih x, ← mul_assoc, mul_spow]
  intro x
  have heq : (s * ·)^[ω + 1] (s * x) = (s * ·)^[ω + 1] x := by
    rw [← Function.iterate_succ_apply (s * ·) (ω + 1) x, hiter (ω + 1) x, hiter ω x, hω s]
  exact hinj.iterate (ω + 1) heq

/-- Evaluation formula when `h a` is a left identity in `S`. -/
private theorem evalSemigroup_left_id {α S : Type*} [DecidableEq α] [Semigroup S]
    (h : α → S) (a : α) (hlid : ∀ x : S, h a * x = x) :
    ∀ (w : List α) (hw : w ≠ []),
      (filterNeA a w = [] → evalSemigroup h w hw = h a) ∧
      (∀ hw' : filterNeA a w ≠ [],
        (w.getLast hw ≠ a →
          evalSemigroup h w hw = evalSemigroup (h ∘ Subtype.val) (filterNeA a w) hw') ∧
        (w.getLast hw = a →
          evalSemigroup h w hw = evalSemigroup (h ∘ Subtype.val) (filterNeA a w) hw' * h a)) := by
  intro w
  induction w with
  | nil => intro hw; exact absurd rfl hw
  | cons x xs ih =>
    intro hw
    cases xs with
    | nil =>
      by_cases hx : x = a
      · subst x
        have hfn : filterNeA a [a] = [] := by rw [filterNeA_cons_eq, filterNeA_nil]
        exact ⟨fun _ ↦ evalSemigroup_singleton h a, fun hw' ↦ absurd hfn hw'⟩
      · have hfn : filterNeA a [x] = [⟨x, hx⟩] := by rw [filterNeA_cons_ne a hx, filterNeA_nil]
        refine ⟨fun hnil ↦ ?_, fun hw' ↦ ⟨fun _ ↦ ?_, fun hlast ↦ ?_⟩⟩
        · rw [hfn] at hnil; cases hnil
        · rw [evalSemigroup_congr (h ∘ Subtype.val) hfn hw' (List.cons_ne_nil _ _),
            evalSemigroup_singleton, evalSemigroup_singleton]
          rfl
        · simp only [List.getLast_singleton] at hlast; exact absurd hlast hx
    | cons y ys =>
      have hys : y :: ys ≠ [] := List.cons_ne_nil _ _
      obtain ⟨ih_nil, ih_ne⟩ := ih hys
      by_cases hx : x = a
      · subst x
        have hfn : filterNeA a (a :: y :: ys) = filterNeA a (y :: ys) :=
          filterNeA_cons_eq a (y :: ys)
        have hev : evalSemigroup h (a :: y :: ys) hw = evalSemigroup h (y :: ys) hys := by
          rw [evalSemigroup_cons h a hys, hlid]
        have hlast : (a :: y :: ys).getLast hw = (y :: ys).getLast hys := List.getLast_cons hys
        rw [hev, hlast]
        refine ⟨fun hnil ↦ ih_nil (hfn ▸ hnil), fun hw' ↦ ?_⟩
        have hw'' : filterNeA a (y :: ys) ≠ [] := hfn ▸ hw'
        rw [evalSemigroup_congr (h ∘ Subtype.val) hfn hw' hw'']
        exact ih_ne hw''
      · have hfn : filterNeA a (x :: y :: ys) = ⟨x, hx⟩ :: filterNeA a (y :: ys) :=
          filterNeA_cons_ne a hx (y :: ys)
        have hlast : (x :: y :: ys).getLast hw = (y :: ys).getLast hys := List.getLast_cons hys
        refine ⟨fun hnil ↦ ?_, fun hw' ↦ ?_⟩
        · rw [hfn] at hnil; cases hnil
        · rw [evalSemigroup_cons h x hys, hlast]
          by_cases hynil : filterNeA a (y :: ys) = []
          · have hall : ∀ z ∈ y :: ys, z = a := (filterNeA_eq_nil_iff a _).mp hynil
            have hylast : (y :: ys).getLast hys = a := hall _ (List.getLast_mem hys)
            have hsingle : filterNeA a (x :: y :: ys) = [⟨x, hx⟩] := by rw [hfn, hynil]
            have h1 : evalSemigroup (h ∘ Subtype.val) (filterNeA a (x :: y :: ys)) hw' = h x := by
              rw [evalSemigroup_congr (h ∘ Subtype.val) hsingle hw' (List.cons_ne_nil _ _),
                evalSemigroup_singleton]
              rfl
            rw [ih_nil hynil, h1]
            exact ⟨fun hne ↦ absurd hylast hne, fun _ ↦ rfl⟩
          · have h1 : evalSemigroup (h ∘ Subtype.val) (filterNeA a (x :: y :: ys)) hw' =
                h x * evalSemigroup (h ∘ Subtype.val) (filterNeA a (y :: ys)) hynil := by
              rw [evalSemigroup_congr (h ∘ Subtype.val) hfn hw' (List.cons_ne_nil _ _),
                evalSemigroup_cons (h ∘ Subtype.val) ⟨x, hx⟩ hynil]; rfl
            rw [h1]
            obtain ⟨h_ne, h_eq⟩ := ih_ne hynil
            exact ⟨fun hne ↦ by rw [h_ne hne], fun heq ↦ by rw [h_eq heq, mul_assoc]⟩

/-- **Wilke's Theorem (1999)**: for every finite aperiodic semigroup `S`, finite alphabet `α`,
homomorphism `h : α → S`, and target element `target : S`, there exists a pure-future `LTLMon α`
formula defining `{w ≠ [] | evalSemigroup h w hw = target}`. -/
theorem wilke_aperiodic_ltl {S α : Type} [Finite S] [Semigroup S] [Finite α]
    (hS : IsAperiodicSemigroup S) (h : α → S) (target : S) :
    ∃ φ : LTLMon α, φ.IsPure ∧
      ∀ (w : List α) (hw : w ≠ []),
        LTLMon.Sat w hw ⟨0, List.length_pos_of_ne_nil hw⟩ φ ↔ evalSemigroup h w hw = target := by
  let _ : Fintype S := Fintype.ofFinite S
  let _ : DecidableEq S := Classical.decEq S
  let _ : Fintype α := Fintype.ofFinite α
  let _ : DecidableEq α := Classical.decEq α
  suffices hmain : ∀ m : ℕ, ∀ {S : Type} [Fintype S] [DecidableEq S] [Semigroup S],
      Fintype.card S = m → IsAperiodicSemigroup S →
      ∀ n : ℕ, ∀ {α : Type} [Fintype α] [DecidableEq α],
        Fintype.card α = n →
        ∀ (h : α → S) (target : S),
          ∃ φ : LTLMon α, φ.IsPure ∧
            ∀ (w : List α) (hw : w ≠ []),
              LTLMon.Sat w hw ⟨0, List.length_pos_of_ne_nil hw⟩ φ ↔
                evalSemigroup h w hw = target by
    exact hmain (Fintype.card S) rfl hS (Fintype.card α) rfl h target
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ihS =>
    intro S _ _ _ hcardS hS n
    induction n with
    | zero =>
      intro α _ _ hcardα h target
      refine ⟨.bot, trivial, fun w hw ↦ ?_⟩
      cases w with
      | nil => exact absurd rfl hw
      | cons a _ =>
        have : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
        omega
    | succ n ihα =>
      intro α _ _ hcardα h target
      have hαpos : 0 < Fintype.card α := by omega
      obtain ⟨a⟩ := Fintype.card_pos_iff.mp hαpos
      let Γ := {x : α // x ≠ a}
      have hcardΓ : Fintype.card Γ = n := by
        have h1 : Fintype.card Γ = Fintype.card α - 1 := by
          simp [Γ, Fintype.card_subtype_compl]
        omega
      let hΓ : Γ → S := h ∘ Subtype.val
      have hIH_Γ : ∀ t : S, ∃ ψ : LTLMon Γ, ψ.IsPure ∧
          ∀ (u : List Γ) (hu : u ≠ []),
            LTLMon.Sat u hu ⟨0, List.length_pos_of_ne_nil hu⟩ ψ ↔ evalSemigroup hΓ u hu = t :=
        fun t ↦ ihα hcardΓ hΓ t
      choose ψΓ hψΓ_pure hψΓ_sat using hIH_Γ
      by_cases hsurj : Function.Surjective (fun x : S ↦ h a * x)
      · -- Case 1: `h a` is a left identity in `S`
        have hlid : ∀ x : S, h a * x = x := left_id_of_surjective_aperiodic hS hsurj
        let firstΓ (θ : LTLMon Γ) : LTLMon α :=
          .untilOp (.letter a) (lAnd (.not (.letter a)) (skipA a θ))
        have hfirstΓ_pure : ∀ t, (firstΓ (ψΓ t)).IsPure := fun t ↦
          ⟨trivial, isPure_lAnd trivial (isPure_skipA a (hψΓ_pure t))⟩
        have hfirstΓ_sat : ∀ (w : List α) (hw : w ≠ []) (t : S),
            LTLMon.Sat w hw ⟨0, List.length_pos_of_ne_nil hw⟩ (firstΓ (ψΓ t)) ↔
              ∃ hw' : filterNeA a w ≠ [], evalSemigroup hΓ (filterNeA a w) hw' = t := by
          intro w hw t
          simp only [firstΓ, LTLMon.sat_untilOp, sat_lAnd, LTLMon.sat_not, LTLMon.sat_letter]
          constructor
          · rintro ⟨j, _, ⟨hjne, hjsat⟩, hbef⟩
            have hw' : filterNeA a w ≠ [] := fun hnil ↦
              hjne ((filterNeA_eq_nil_iff a w).mp hnil w[j] (List.getElem_mem j.isLt))
            have hcnt0 : countNeABefore a w j.val = 0 :=
              (countNeABefore_eq_of_all_a a (Nat.zero_le j.val) fun k hk _ hkj ↦
                hbef ⟨k, hk⟩ (Fin.le_def.mpr (Nat.zero_le _)) (Fin.lt_def.mpr hkj)).trans
                (countNeABefore_zero a w)
            have hsat := (sat_skipA a (hψΓ_pure t) w hw hw' j hjne).mp hjsat
            refine ⟨hw', (hψΓ_sat t (filterNeA a w) hw').mp ?_⟩
            convert hsat using 1
            exact Fin.ext hcnt0.symm
          · rintro ⟨hw', hev⟩
            obtain ⟨j, hjne, hjc⟩ := exists_pos_of_countNeABefore a (List.length_pos_of_ne_nil hw')
            refine ⟨j, Fin.le_def.mpr (Nat.zero_le _),
              ⟨hjne, (sat_skipA a (hψΓ_pure t) w hw hw' j hjne).mpr ?_⟩,
              fun k _ hkj ↦ ?_⟩
            · convert (hψΓ_sat t (filterNeA a w) hw').mpr hev using 1
              exact Fin.ext hjc
            · by_contra hkne
              have hlt := countNeABefore_strictMono a hkj hkne
              omega
        let φAllA : LTLMon α := if h a = target then LTLMon.always (.letter a) else .bot
        let φEndNe : LTLMon α :=
          lAnd (LTLMon.eventually (lAnd (.not (.letter a)) LTLMon.isLast)) (firstΓ (ψΓ target))
        let φEndEq : LTLMon α :=
          lAnd (LTLMon.eventually (lAnd (.letter a) LTLMon.isLast))
            (LTLMon.bigOr ((Finset.univ.filter fun t : S ↦ t * h a = target).toList.map
              fun t ↦ firstΓ (ψΓ t)))
        refine ⟨.or φAllA (.or φEndNe φEndEq), ?_, fun w hw ↦ ?_⟩
        · refine ⟨by dsimp [φAllA]; split_ifs <;> [exact LTLMon.isPure_always trivial; trivial],
            isPure_lAnd (LTLMon.isPure_eventually (isPure_lAnd trivial LTLMon.isPure_isLast))
              (hfirstΓ_pure target),
            isPure_lAnd (LTLMon.isPure_eventually (isPure_lAnd trivial LTLMon.isPure_isLast))
              (LTLMon.isPure_bigOr fun θ hθ ↦ ?_)⟩
          obtain ⟨t, _, rfl⟩ := List.mem_map.mp hθ
          exact hfirstΓ_pure t
        · obtain ⟨hev_nil, hev_ne⟩ := evalSemigroup_left_id h a hlid w hw
          have hlast_iff : ∀ P : LTLMon α,
              LTLMon.Sat w hw ⟨0, List.length_pos_of_ne_nil hw⟩
                (LTLMon.eventually (lAnd P LTLMon.isLast)) ↔
              LTLMon.Sat w hw ⟨w.length - 1, by have := List.length_pos_of_ne_nil hw; omega⟩ P := by
            intro P
            simp only [LTLMon.sat_eventually, sat_lAnd, LTLMon.sat_isLast]
            constructor
            · rintro ⟨j, _, hjP, hjlast⟩
              have hj : j = ⟨w.length - 1, by have := List.length_pos_of_ne_nil hw; omega⟩ := by
                ext; dsimp; omega
              rwa [← hj]
            · intro hP
              exact ⟨⟨w.length - 1, by have := List.length_pos_of_ne_nil hw; omega⟩,
                Fin.le_def.mpr (Nat.zero_le _), hP,
                by dsimp; have := List.length_pos_of_ne_nil hw; omega⟩
          have hgetLast :
              w[(⟨w.length - 1, by have := List.length_pos_of_ne_nil hw; omega⟩ : Fin w.length)] =
                w.getLast hw := (List.getLast_eq_getElem hw).symm
          have hallA_iff :
              LTLMon.Sat w hw ⟨0, List.length_pos_of_ne_nil hw⟩ (LTLMon.always (.letter a)) ↔
              filterNeA a w = [] := by
            rw [LTLMon.sat_always, filterNeA_eq_nil_iff]
            constructor
            · intro hall x hx
              obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
              exact (LTLMon.sat_letter w hw ⟨k, hk⟩ a).mp
                (hall ⟨k, hk⟩ (Fin.le_def.mpr (Nat.zero_le _)))
            · intro hall j _
              exact (LTLMon.sat_letter w hw j a).mpr (hall w[j] (List.getElem_mem j.isLt))
          simp only [LTLMon.sat_or]
          by_cases hnil : filterNeA a w = []
          · have hlastA : w.getLast hw = a :=
              (filterNeA_eq_nil_iff a w).mp hnil _ (List.getLast_mem hw)
            rw [hev_nil hnil]
            have h1 : ¬ LTLMon.Sat w hw ⟨0, List.length_pos_of_ne_nil hw⟩ φEndNe := by
              simp only [φEndNe, sat_lAnd, hlast_iff, LTLMon.sat_not, LTLMon.sat_letter,
                hgetLast, hlastA, not_true_eq_false, false_and, not_false_eq_true]
            have h2 : ¬ LTLMon.Sat w hw ⟨0, List.length_pos_of_ne_nil hw⟩ φEndEq := by
              simp only [φEndEq, sat_lAnd, LTLMon.sat_bigOr, List.mem_map,
                exists_exists_and_eq_and, hfirstΓ_sat, hnil, ne_eq, not_true_eq_false,
                IsEmpty.exists_iff, and_false, exists_false, not_false_eq_true]
            simp only [h1, h2, or_false, φAllA]
            split_ifs with hha
            · simp [hallA_iff, hnil, hha]
            · simp [hha]
          · have h0 : ¬ LTLMon.Sat w hw ⟨0, List.length_pos_of_ne_nil hw⟩ φAllA := by
              dsimp only [φAllA]
              split_ifs
              · simp [hallA_iff, hnil]
              · simp
            simp only [h0, false_or]
            by_cases hlast : w.getLast hw = a
            · have h1 : ¬ LTLMon.Sat w hw ⟨0, List.length_pos_of_ne_nil hw⟩ φEndNe := by
                simp [φEndNe, hlast_iff, hgetLast, hlast]
              simp only [h1, false_or, φEndEq, sat_lAnd, hlast_iff, LTLMon.sat_letter,
                hgetLast, hlast, true_and, LTLMon.sat_bigOr, List.mem_map,
                exists_exists_and_eq_and, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
                true_and, hfirstΓ_sat]
              rw [(hev_ne hnil).2 hlast]
              constructor
              · rintro ⟨t, ht, _, rfl⟩; exact ht
              · intro heq; exact ⟨evalSemigroup hΓ (filterNeA a w) hnil, heq, hnil, rfl⟩
            · have h2 : ¬ LTLMon.Sat w hw ⟨0, List.length_pos_of_ne_nil hw⟩ φEndEq := by
                simp [φEndEq, hlast_iff, hgetLast, hlast]
              simp only [h2, or_false, φEndNe, sat_lAnd, hlast_iff, LTLMon.sat_not,
                LTLMon.sat_letter, hgetLast, hlast, not_false_eq_true, true_and, hfirstΓ_sat]
              rw [(hev_ne hnil).1 hlast]
              exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hnil, h⟩⟩
      · -- Case 2: `S' := RightIdeal S (h a)` has strictly smaller cardinality `< m`
        let S' := RightIdeal S (h a)
        let eS' : S' ≃ {y : S // ∃ x : S, h a * x = y} :=
          { toFun := fun y ↦ ⟨y.val, y.mem⟩
            invFun := fun y ↦ ⟨y.1, y.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        let _ : Fintype S' := Fintype.ofEquiv _ eS'.symm
        let _ : DecidableEq S' := Classical.decEq S'
        have hcardS' : Fintype.card S' < m := by
          rw [← hcardS, Fintype.card_congr eS']
          have hnotAll : ∃ y₀ : S, ¬ (∃ x : S, h a * x = y₀) := by
            unfold Function.Surjective at hsurj
            push Not at hsurj
            obtain ⟨y₀, hy₀⟩ := hsurj
            exact ⟨y₀, fun ⟨x, hx⟩ ↦ hy₀ x hx⟩
          obtain ⟨y₀, hy₀⟩ := hnotAll
          have hlt := Finset.card_lt_card
            (show (Finset.univ.filter fun y : S ↦ ∃ x : S, h a * x = y) ⊂ Finset.univ from
              Finset.ssubset_iff_of_subset (Finset.filter_subset _ _) |>.mpr
                ⟨y₀, Finset.mem_univ y₀, by simp [hy₀]⟩)
          simpa [Fintype.card_subtype] using hlt
        obtain ⟨ω, hω⟩ := isAperiodicSemigroup_iff.mp hS
        have hS'_aper : IsAperiodicSemigroup S' :=
          isAperiodicSemigroup_iff.mpr
            ⟨ω, fun y ↦ RightIdeal.ext (by rw [RightIdeal.spow_val, RightIdeal.spow_val, hω y.val])⟩
        have hIH_S' : ∀ m' : S', ∃ Φ : LTLMon S', Φ.IsPure ∧
            ∀ (bs : List S') (hbs : bs ≠ []),
              LTLMon.Sat bs hbs ⟨0, List.length_pos_of_ne_nil hbs⟩ Φ ↔
                evalSemigroup id bs hbs = m' :=
          fun m' ↦ ihS (Fintype.card S') hcardS' rfl hS'_aper (Fintype.card S') rfl id m'
        choose ΦS' hΦS'_pure hΦS'_sat using hIH_S'
        let blockEq (m' : S') : LTLMon α :=
          let pairsNone : List (LTLMon α) :=
            ((List.range (ω + 1)).filter fun r ↦ decide (1 ≤ r ∧ spow (h a) (r - 1) = m'.val)).map
              (fun r ↦ lAnd (hasExactA a r) (LTLMon.always (.letter a))) ++
            (if spow (h a) ω = m'.val
             then [lAnd (hasAtLeastA a (ω + 1)) (LTLMon.always (.letter a))]
             else [])
          let pairsSome : List (LTLMon α) :=
            ((List.range (ω + 1)).flatMap fun r ↦
              (Finset.univ.toList.filter fun g : S ↦
                decide (1 ≤ r ∧ spow (h a) (r - 1) * g = m'.val)).map fun g ↦
                  lAnd (hasExactA a r)
                    (.untilOp (.letter a) (lAnd (.not (.letter a)) (relBeforeA a (ψΓ g))))) ++
            ((Finset.univ.toList.filter fun g : S ↦
                decide (spow (h a) ω * g = m'.val)).map fun g ↦
              lAnd (hasAtLeastA a (ω + 1))
                (.untilOp (.letter a) (lAnd (.not (.letter a)) (relBeforeA a (ψΓ g)))))
          LTLMon.bigOr (pairsNone ++ pairsSome)
        have hblockEq_pure : ∀ m' : S', (blockEq m').IsPure := by
          intro m'
          refine LTLMon.isPure_bigOr fun θ hθ ↦ ?_
          simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter] at hθ
          rcases hθ with (⟨r, _, rfl⟩ | h2) | (⟨r, _, g, _, rfl⟩ | ⟨g, _, rfl⟩)
          · exact isPure_lAnd (isPure_hasExactA a r) (LTLMon.isPure_always trivial)
          · split_ifs at h2
            · simp only [List.mem_singleton] at h2
              subst h2
              exact isPure_lAnd (isPure_hasAtLeastA a (ω + 1)) (LTLMon.isPure_always trivial)
            · simp at h2
          · exact isPure_lAnd (isPure_hasExactA a r)
              ⟨trivial, isPure_lAnd trivial (isPure_relBeforeA a (hψΓ_pure g))⟩
          · exact isPure_lAnd (isPure_hasAtLeastA a (ω + 1))
              ⟨trivial, isPure_lAnd trivial (isPure_relBeforeA a (hψΓ_pure g))⟩
        have hblockEq_sat : ∀ (w : List α) (hw : w ≠ []) (i : Fin w.length),
            i ∈ longStarts a w → ∀ m' : S',
              LTLMon.Sat w hw i (blockEq m') ↔ blockVal a h w i = m' := by
          intro w hw i hi m'
          rw [RightIdeal.ext_iff, blockVal_val_of_mem a h hi, (hblockEq_pure m').sat_drop w hw i]
          set v := w.drop i.val
          have hv : v ≠ [] := by simp [v, List.drop_eq_nil_iff]
          change LTLMon.Sat v hv ⟨0, List.length_pos_of_ne_nil hv⟩ (blockEq m') ↔ _
          have hia : w[i] = a := ((mem_longStarts a).mp hi).1
          have hi1 : i.val + 1 < w.length := ((mem_longStarts a).mp hi).2.2
          set r := countLeadA a v
          set u := prefixBeforeA a (w.drop (i.val + r))
          have hu_eq : u = prefixBeforeA a (v.drop r) := by simp [u, v, List.drop_drop]
          obtain ⟨hr1, hev_nil, hev_ne⟩ := evalSemigroup_blockSlice_eq a h hia hi1
          change 1 ≤ r at hr1
          change u = [] →
            evalSemigroup h (blockSlice a w i.val) (blockSlice_ne_nil a hia hi1) =
              spow (h a) (r - 1) at hev_nil
          change ∀ hu : u ≠ [],
            evalSemigroup h (blockSlice a w i.val) (blockSlice_ne_nil a hia hi1) =
              spow (h a) (r - 1) * evalSemigroup (h ∘ Subtype.val) u hu at hev_ne
          have hsat_congr_α : ∀ {l₁ l₂ : List α} (hl : l₁ = l₂) (h1 : l₁ ≠ []) (h2 : l₂ ≠ [])
              (θ : LTLMon α),
              LTLMon.Sat l₁ h1 ⟨0, List.length_pos_of_ne_nil h1⟩ θ ↔
                LTLMon.Sat l₂ h2 ⟨0, List.length_pos_of_ne_nil h2⟩ θ := by
            rintro l₁ _ rfl _ _ _; rfl
          have hsat_congr_Γ : ∀ {l₁ l₂ : List Γ} (hl : l₁ = l₂) (h1 : l₁ ≠ []) (h2 : l₂ ≠ [])
              (θ : LTLMon Γ),
              LTLMon.Sat l₁ h1 ⟨0, List.length_pos_of_ne_nil h1⟩ θ ↔
                LTLMon.Sat l₂ h2 ⟨0, List.length_pos_of_ne_nil h2⟩ θ := by
            rintro l₁ _ rfl _ _ _; rfl
          have hallA_iff :
              LTLMon.Sat v hv ⟨0, List.length_pos_of_ne_nil hv⟩ (LTLMon.always (.letter a)) ↔
              u = [] := by
            rw [LTLMon.sat_always]
            constructor
            · intro hall
              have hreq : r = v.length :=
                (countLeadA_eq_length_iff a v).mpr fun x hx ↦ by
                  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
                  exact (LTLMon.sat_letter v hv ⟨k, hk⟩ a).mp
                    (hall ⟨k, hk⟩ (Fin.le_def.mpr (Nat.zero_le _)))
              rw [hu_eq, List.drop_eq_nil_iff.mpr (le_of_eq hreq.symm), prefixBeforeA_nil]
            · intro hu0 j _
              have hreq : r = v.length := by
                by_contra hne
                have hlt : r < v.length := lt_of_le_of_ne (countLeadA_le_length a v) hne
                have hne0 := drop_countLeadA_head_ne a hlt
                have hne' : v[r]'hlt ≠ a := by simpa [List.getElem_drop] using hne0
                rw [hu_eq, List.drop_eq_getElem_cons hlt, prefixBeforeA_cons_ne a hne'] at hu0
                cases hu0
              exact (LTLMon.sat_letter v hv j a).mpr
                ((countLeadA_eq_length_iff a v).mp hreq v[j] (List.getElem_mem j.isLt))
          have hunt_iff : ∀ g : S,
              LTLMon.Sat v hv ⟨0, List.length_pos_of_ne_nil hv⟩
                (.untilOp (.letter a) (lAnd (.not (.letter a)) (relBeforeA a (ψΓ g)))) ↔
              ∃ hu : u ≠ [], evalSemigroup hΓ u hu = g := by
            intro g
            simp only [LTLMon.sat_untilOp, sat_lAnd, LTLMon.sat_not, LTLMon.sat_letter]
            constructor
            · rintro ⟨j, _, ⟨hjne, hjsat⟩, hbef⟩
              have hj_eq : j.val = r := by
                have h1 : r ≤ j.val := by
                  by_contra hlt
                  have hlt' : j.val < r := not_le.mp hlt
                  have h1t := take_countLeadA a v
                  have hidx : j.val < (v.take r).length := by rw [h1t, List.length_replicate]; omega
                  have hget : (v.take r)[j.val]'hidx = a := by
                    have hrep : (List.replicate r a)[j.val]'(by
                        rw [List.length_replicate]; exact hlt') = a :=
                      List.getElem_replicate _
                    have hcongr : ∀ {l₁ l₂ : List α} (hl : l₁ = l₂) (i : ℕ)
                        (h1 : i < l₁.length) (h2 : i < l₂.length), l₁[i]'h1 = l₂[i]'h2 := by
                      rintro l₁ _ rfl _ _ _; rfl
                    exact (hcongr h1t j.val hidx (by
                      rw [List.length_replicate]; exact hlt')).trans hrep
                  rw [List.getElem_take] at hget
                  exact hjne hget
                have h2 : j.val ≤ r := by
                  by_contra hgt
                  have hlt : r < j.val := not_le.mp hgt
                  have hne0 := drop_countLeadA_head_ne a (by have := j.isLt; omega : r < v.length)
                  have ha := hbef ⟨r, by have := j.isLt; omega⟩
                    (Fin.le_def.mpr (Nat.zero_le _)) (Fin.lt_def.mpr hlt)
                  exact hne0 (by simpa [List.getElem_drop] using ha)
                omega
              have hdrop_ne : v.drop r ≠ [] := by
                have := j.isLt; simp [List.drop_eq_nil_iff]; omega
              have hu_ne : u ≠ [] := by
                have hne' : v[r]'(by have := j.isLt; omega) ≠ a := by simpa [hj_eq] using hjne
                rw [hu_eq, List.drop_eq_getElem_cons (by have := j.isLt; omega : r < v.length),
                  prefixBeforeA_cons_ne a hne']
                exact List.cons_ne_nil _ _
              have hdrop_sat : LTLMon.Sat (v.drop r) hdrop_ne
                  ⟨0, List.length_pos_of_ne_nil hdrop_ne⟩ (relBeforeA a (ψΓ g)) := by
                have hs := ((isPure_relBeforeA a (hψΓ_pure g)).sat_drop v hv j).mp hjsat
                exact (hsat_congr_α (congrArg v.drop hj_eq) _ hdrop_ne _).mp hs
              have hu_sat := (sat_relBeforeA a (hψΓ_pure g) (v.drop r) hdrop_ne
                (hu_eq ▸ hu_ne) ⟨0, by rw [← hu_eq]; exact List.length_pos_of_ne_nil hu_ne⟩).mp
                hdrop_sat
              exact ⟨hu_ne, (hψΓ_sat g u hu_ne).mp ((hsat_congr_Γ hu_eq.symm _ hu_ne _).mp hu_sat)⟩
            · rintro ⟨hu, hevg⟩
              have hr_lt : r < v.length := by
                by_contra hge
                rw [hu_eq, List.drop_eq_nil_iff.mpr (not_lt.mp hge), prefixBeforeA_nil] at hu
                exact hu rfl
              have hdrop_ne : v.drop r ≠ [] := by simp [List.drop_eq_nil_iff]; omega
              have hne_r : v[r]'hr_lt ≠ a := by
                simpa [List.getElem_drop] using drop_countLeadA_head_ne a hr_lt
              have hu_sat : LTLMon.Sat (prefixBeforeA a (v.drop r)) (hu_eq ▸ hu)
                  ⟨0, List.length_pos_of_ne_nil (hu_eq ▸ hu)⟩ (ψΓ g) :=
                (hsat_congr_Γ hu_eq hu (hu_eq ▸ hu) _).mp ((hψΓ_sat g u hu).mpr hevg)
              have hdrop_sat := (sat_relBeforeA a (hψΓ_pure g) (v.drop r) hdrop_ne
                (hu_eq ▸ hu) ⟨0, List.length_pos_of_ne_nil (hu_eq ▸ hu)⟩).mpr hu_sat
              have hjsat : LTLMon.Sat v hv ⟨r, hr_lt⟩ (relBeforeA a (ψΓ g)) :=
                ((isPure_relBeforeA a (hψΓ_pure g)).sat_drop v hv ⟨r, hr_lt⟩).mpr hdrop_sat
              refine ⟨⟨r, hr_lt⟩, Fin.le_def.mpr (Nat.zero_le _), ⟨hne_r, hjsat⟩, fun k _ hkr ↦ ?_⟩
              have h1 := take_countLeadA a v
              have hidx : k.val < (v.take r).length := by rw [h1, List.length_replicate]; exact hkr
              have hget : (v.take r)[k.val]'hidx = a := by
                have hrep : (List.replicate r a)[k.val]'(by
                    rw [List.length_replicate]; exact Fin.lt_def.mp hkr) = a :=
                  List.getElem_replicate _
                have hcongr : ∀ {l₁ l₂ : List α} (hl : l₁ = l₂) (i : ℕ)
                    (h1 : i < l₁.length) (h2 : i < l₂.length), l₁[i]'h1 = l₂[i]'h2 := by
                  rintro l₁ _ rfl _ _ _; rfl
                exact (hcongr h1 k.val hidx (by
                  rw [List.length_replicate]; exact Fin.lt_def.mp hkr)).trans hrep
              simpa [List.getElem_take] using hget
          simp only [blockEq, LTLMon.sat_bigOr, List.mem_append, List.mem_map, List.mem_flatMap,
            List.mem_filter, List.mem_range, Finset.mem_toList, Finset.mem_univ, true_and,
            decide_eq_true_eq]
          constructor
          · rintro ⟨θ, (⟨r', ⟨hr'lt, hr'1, hsp⟩, rfl⟩ | h2) |
                (⟨r', hr'lt, g, ⟨hr'1, hsp⟩, rfl⟩ | ⟨g, hsp, rfl⟩), hθ⟩
            · simp only [sat_lAnd, sat_hasExactA, hallA_iff] at hθ
              have hr_eq : r = r' := hθ.1
              rw [hev_nil hθ.2, hr_eq, hsp]
            · split_ifs at h2 with hsp
              · simp only [List.mem_singleton] at h2
                subst h2
                simp only [sat_lAnd, sat_hasAtLeastA, hallA_iff] at hθ
                have hge : ω ≤ r - 1 := by have : ω + 1 ≤ r := hθ.1; omega
                rw [hev_nil hθ.2, spow_eq_of_ge hω (h a) hge, hsp]
              · simp at h2
            · simp only [sat_lAnd, sat_hasExactA, hunt_iff] at hθ
              obtain ⟨hu, hevg⟩ := hθ.2
              have hr_eq : r = r' := hθ.1
              rw [hev_ne hu, hevg, hr_eq, hsp]
            · simp only [sat_lAnd, sat_hasAtLeastA, hunt_iff] at hθ
              obtain ⟨hu, hevg⟩ := hθ.2
              have hge : ω ≤ r - 1 := by have : ω + 1 ≤ r := hθ.1; omega
              rw [hev_ne hu, spow_eq_of_ge hω (h a) hge, hevg, hsp]
          · intro hval
            by_cases hu0 : u = []
            · rw [hev_nil hu0] at hval
              by_cases hrle : r ≤ ω
              · refine ⟨lAnd (hasExactA a r) (LTLMon.always (.letter a)),
                  Or.inl (Or.inl ⟨r, ⟨by omega, hr1, hval⟩, rfl⟩), ?_⟩
                simp only [sat_lAnd, sat_hasExactA, hallA_iff]
                exact ⟨rfl, hu0⟩
              · have hge : ω ≤ r - 1 := by omega
                have hsp : spow (h a) ω = m'.val := by
                  rw [← hval]; exact (spow_eq_of_ge hω (h a) hge).symm
                refine ⟨lAnd (hasAtLeastA a (ω + 1)) (LTLMon.always (.letter a)),
                  Or.inl (Or.inr (by simp [hsp])), ?_⟩
                simp only [sat_lAnd, sat_hasAtLeastA, hallA_iff]
                exact ⟨by change ω + 1 ≤ r; omega, hu0⟩
            · rw [hev_ne hu0] at hval
              set g := evalSemigroup hΓ u hu0
              by_cases hrle : r ≤ ω
              · refine ⟨lAnd (hasExactA a r)
                    (.untilOp (.letter a) (lAnd (.not (.letter a)) (relBeforeA a (ψΓ g)))),
                  Or.inr (Or.inl ⟨r, by omega, g, ⟨hr1, hval⟩, rfl⟩), ?_⟩
                simp only [sat_lAnd, sat_hasExactA, hunt_iff]
                exact ⟨rfl, hu0, rfl⟩
              · have hge : ω ≤ r - 1 := by omega
                have hsp : spow (h a) ω * g = m'.val := by
                  rw [← hval, spow_eq_of_ge hω (h a) hge]
                refine ⟨lAnd (hasAtLeastA a (ω + 1))
                    (.untilOp (.letter a) (lAnd (.not (.letter a)) (relBeforeA a (ψΓ g)))),
                  Or.inr (Or.inr ⟨g, hsp, rfl⟩), ?_⟩
                simp only [sat_lAnd, sat_hasAtLeastA, hunt_iff]
                exact ⟨by change ω + 1 ≤ r; omega, hu0, rfl⟩
        let endsNeAA : LTLMon α :=
          LTLMon.eventually (lAnd (.not (.letter a)) (.next (lAnd (.letter a) LTLMon.isLast)))
        let tailEq (t' : S) : LTLMon α :=
          .or (if h a = t' then lAnd (.letter a) LTLMon.isLast else .bot)
            (lAnd (lAnd (.letter a) (.next lTop))
              (.or (lAnd (.not endsNeAA)
                    (LTLMon.bigOr ((Finset.univ.filter fun m' : S' ↦ m'.val = t').toList.map
                      fun m' ↦ liftBlock a blockEq (ΦS' m'))))
                   (lAnd endsNeAA
                    (LTLMon.bigOr ((Finset.univ.filter fun m' : S' ↦ m'.val * h a = t').toList.map
                      fun m' ↦ liftBlock a blockEq (ΦS' m'))))))
        have htailEq_pure : ∀ t' : S, (tailEq t').IsPure := by
          intro t'
          refine ⟨by split_ifs <;> [exact isPure_lAnd trivial LTLMon.isPure_isLast; trivial],
            isPure_lAnd (isPure_lAnd trivial (isPure_lTop (α := α)))
              ⟨isPure_lAnd (LTLMon.isPure_eventually
                  (isPure_lAnd trivial (isPure_lAnd trivial LTLMon.isPure_isLast)))
                (LTLMon.isPure_bigOr fun θ hθ ↦ by
                  obtain ⟨m', _, rfl⟩ := List.mem_map.mp hθ
                  exact isPure_liftBlock a hblockEq_pure (hΦS'_pure m')),
               isPure_lAnd (LTLMon.isPure_eventually
                  (isPure_lAnd trivial (isPure_lAnd trivial LTLMon.isPure_isLast)))
                (LTLMon.isPure_bigOr fun θ hθ ↦ by
                  obtain ⟨m', _, rfl⟩ := List.mem_map.mp hθ
                  exact isPure_liftBlock a hblockEq_pure (hΦS'_pure m'))⟩⟩
        have htailEq_sat : ∀ (v : List α) (hv : v ≠ [])
            (hv0 : v[0]'(List.length_pos_of_ne_nil hv) = a) (t' : S),
            LTLMon.Sat v hv ⟨0, List.length_pos_of_ne_nil hv⟩ (tailEq t') ↔
              evalSemigroup h v hv = t' := by
          intro v hv hv0 t'
          have hend_iff :
              LTLMon.Sat v hv ⟨0, List.length_pos_of_ne_nil hv⟩ endsNeAA ↔
                ∃ hk : v.length - 2 < v.length,
                  v[v.length - 2]'hk ≠ a ∧
                  v[v.length - 1]'(by have := List.length_pos_of_ne_nil hv; omega) = a := by
            simp only [endsNeAA, LTLMon.sat_eventually, sat_lAnd, LTLMon.sat_not,
              LTLMon.sat_letter, LTLMon.sat_next, LTLMon.sat_isLast]
            constructor
            · rintro ⟨j, _, hjne, hj1, hja, hj2⟩
              have hjv : j.val = v.length - 2 := by omega
              refine ⟨by omega, by simpa [hjv] using hjne, ?_⟩
              have : j.val + 1 = v.length - 1 := by omega
              simpa [this] using hja
            · rintro ⟨hk, hne, ha⟩
              have hv2 : 2 ≤ v.length := by
                by_contra hlt
                have h1 : v.length = 1 := by have := List.length_pos_of_ne_nil hv; omega
                have h0 : v[0]'(by omega) ≠ a := by
                  have hcongr : ∀ {i j : ℕ} (hij : i = j) (hi : i < v.length) (hj : j < v.length),
                      v[i]'hi = v[j]'hj := by rintro i _ rfl _ _; rfl
                  exact (hcongr (by omega : 0 = v.length - 2) (by omega) hk) ▸ hne
                exact h0 hv0
              refine ⟨⟨v.length - 2, hk⟩, Fin.le_def.mpr (Nat.zero_le _), hne, by dsimp; omega,
                ?_, by dsimp; omega⟩
              simpa [show v.length - 2 + 1 = v.length - 1 by omega] using ha
          by_cases hv1 : v.length = 1
          · cases v with
            | nil => exact absurd rfl hv
            | cons x xs =>
              cases xs with
              | nil =>
                have hx : x = a := hv0
                subst x
                have hno : ¬ ∃ h : 0 + 1 < ([a] : List α).length,
                    LTLMon.Sat [a] hv ⟨0 + 1, h⟩ lTop := fun ⟨h, _⟩ ↦ by simp at h
                simp only [tailEq, LTLMon.sat_or, sat_lAnd, LTLMon.sat_next, hno, and_false,
                  false_and, or_false]
                split_ifs with hha
                · simp only [sat_lAnd, LTLMon.sat_letter, LTLMon.sat_isLast,
                    evalSemigroup_singleton, hha]
                  exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨rfl, rfl⟩⟩
                · simp only [LTLMon.sat_bot, evalSemigroup_singleton]
                  exact ⟨False.elim, fun hc ↦ hha hc⟩
              | cons _ _ => simp at hv1
          · have hv2 : 2 ≤ v.length := by have := List.length_pos_of_ne_nil hv; omega
            obtain ⟨hls, hev_end, hev_noend⟩ := longBlocks_evalSemigroup a h hv hv2 hv0
            have h0_lt : 0 < (longStarts a v).length := List.length_pos_of_ne_nil hls
            have hls0 : (longStarts a v)[0]'h0_lt = ⟨0, by omega⟩ := by
              have h0mem : (⟨0, by omega⟩ : Fin v.length) ∈ longStarts a v :=
                (mem_longStarts a).mpr ⟨hv0, fun h0 ↦ absurd h0 (Nat.lt_irrefl 0), by dsimp; omega⟩
              obtain ⟨t, ht, hget⟩ := List.mem_iff_getElem.mp h0mem
              cases t with
              | zero => exact hget
              | succ t' =>
                have hlt := List.pairwise_iff_getElem.mp (pairwise_lt_longStarts a v) 0 (t' + 1)
                  h0_lt ht (Nat.zero_lt_succ t')
                rw [hget] at hlt
                exact absurd hlt (Nat.not_lt_zero _)
            have hlift_sat : ∀ m' : S',
                LTLMon.Sat v hv ⟨0, by omega⟩ (liftBlock a blockEq (ΦS' m')) ↔
                  evalSemigroup id ((longStarts a v).map (blockVal a h v))
                    (by simp [hls]) = m' := by
              intro m'
              have h1 := sat_liftBlock a v hv (blockVal a h v) (hblockEq_sat v hv) hls
                (ΦS' m') (hΦS'_pure m') ⟨0, h0_lt⟩
              have hls0' : (longStarts a v)[(⟨0, h0_lt⟩ : Fin (longStarts a v).length)] =
                  ⟨0, by omega⟩ := hls0
              rw [hls0'] at h1
              exact h1.trans (hΦS'_sat m' _ _)
            have hnotLast : ¬ LTLMon.Sat v hv ⟨0, by omega⟩ LTLMon.isLast := by
              rw [LTLMon.sat_isLast]; dsimp; omega
            have h0false : ¬ LTLMon.Sat v hv ⟨0, by omega⟩
                (if h a = t' then lAnd (.letter a) LTLMon.isLast else .bot) := by
              split_ifs <;> simp [hnotLast]
            have hv0' : v[(⟨0, List.length_pos_of_ne_nil hv⟩ : Fin v.length)] = a := hv0
            simp only [tailEq, LTLMon.sat_or, h0false, false_or, sat_lAnd, LTLMon.sat_letter,
              hv0', true_and, LTLMon.sat_next, sat_lTop, show ∃ _ : 0 + 1 < v.length, True from
                ⟨by omega, trivial⟩,
              LTLMon.sat_not, hend_iff, LTLMon.sat_bigOr, List.mem_map, exists_exists_and_eq_and,
              Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, hlift_sat]
            by_cases hend : ∃ hk : v.length - 2 < v.length,
                v[v.length - 2]'hk ≠ a ∧ v[v.length - 1]'(by omega) = a
            · simp only [hend, not_true_eq_false, false_and, true_and, false_or]
              rw [hev_end hend]
              constructor
              · rintro ⟨m', hm', rfl⟩; exact hm'
              · intro heq
                exact ⟨evalSemigroup id ((longStarts a v).map (blockVal a h v)) (by simp [hls]),
                  heq, rfl⟩
            · simp only [hend, not_false_eq_true, true_and, false_and, or_false]
              rw [hev_noend hend]
              constructor
              · rintro ⟨m', hm', rfl⟩; exact hm'
              · intro heq
                exact ⟨evalSemigroup id ((longStarts a v).map (blockVal a h v)) (by simp [hls]),
                  heq, rfl⟩
        let φNoA : LTLMon α := lAnd (LTLMon.always (.not (.letter a))) (relBeforeA a (ψΓ target))
        let φStartA : LTLMon α := lAnd (.letter a) (tailEq target)
        let φSplit : LTLMon α :=
          LTLMon.bigOr ((Finset.univ.toList.flatMap fun g₀ : S ↦
            (Finset.univ.toList.filter fun t' : S ↦ decide (g₀ * t' = target)).map fun t' ↦
              lAnd (.not (.letter a))
                (lAnd (relBeforeA a (ψΓ g₀))
                  (.untilOp (.not (.letter a)) (lAnd (.letter a) (tailEq t'))))))
        refine ⟨.or φNoA (.or φStartA φSplit), ?_, fun w hw ↦ ?_⟩
        · refine ⟨isPure_lAnd (LTLMon.isPure_always trivial)
              (isPure_relBeforeA a (hψΓ_pure target)),
            isPure_lAnd trivial (htailEq_pure target), LTLMon.isPure_bigOr fun θ hθ ↦ ?_⟩
          simp only [List.mem_flatMap, List.mem_map] at hθ
          obtain ⟨g₀, _, t', _, rfl⟩ := hθ
          exact isPure_lAnd trivial (isPure_lAnd (isPure_relBeforeA a (hψΓ_pure g₀))
            ⟨trivial, isPure_lAnd trivial (htailEq_pure t')⟩)
        · have hsat_congr_α : ∀ {l₁ l₂ : List α} (hl : l₁ = l₂) (h1 : l₁ ≠ []) (h2 : l₂ ≠ [])
              (θ : LTLMon α),
              LTLMon.Sat l₁ h1 ⟨0, List.length_pos_of_ne_nil h1⟩ θ ↔
                LTLMon.Sat l₂ h2 ⟨0, List.length_pos_of_ne_nil h2⟩ θ := by
            rintro l₁ _ rfl _ _ _; rfl
          have hnoA_iff :
              LTLMon.Sat w hw ⟨0, List.length_pos_of_ne_nil hw⟩ (LTLMon.always (.not (.letter a))) ↔
              (prefixBeforeA a w).length = w.length := by
            rw [LTLMon.sat_always]
            constructor
            · intro hall
              by_contra hne
              have hlt := lt_of_le_of_ne (prefixBeforeA_length_le a w) hne
              have hnot := hall ⟨(prefixBeforeA a w).length, hlt⟩ (Fin.le_def.mpr (Nat.zero_le _))
              rw [LTLMon.sat_not, LTLMon.sat_letter] at hnot
              exact hnot (prefixBeforeA_end a hlt)
            · intro heq j _
              obtain ⟨_, _, hne⟩ := prefixBeforeA_getElem a (lt_of_lt_of_eq j.isLt heq.symm)
              rw [LTLMon.sat_not, LTLMon.sat_letter]
              exact hne
          have hfirstA_iff : ∀ t' : S,
              LTLMon.Sat w hw ⟨0, List.length_pos_of_ne_nil hw⟩
                (.untilOp (.not (.letter a)) (lAnd (.letter a) (tailEq t'))) ↔
              ∃ hlt : (prefixBeforeA a w).length < w.length,
                evalSemigroup h (w.drop (prefixBeforeA a w).length)
                  (by simp [List.drop_eq_nil_iff]; omega) = t' := by
            intro t'
            simp only [LTLMon.sat_untilOp, sat_lAnd, LTLMon.sat_not, LTLMon.sat_letter]
            constructor
            · rintro ⟨j, _, ⟨hja, hjsat⟩, hbef⟩
              have hj_eq : j.val = (prefixBeforeA a w).length := by
                have h1 : (prefixBeforeA a w).length ≤ j.val := by
                  by_contra hlt
                  obtain ⟨_, _, hne⟩ := prefixBeforeA_getElem a (not_le.mp hlt)
                  exact hne hja
                have h2 : j.val ≤ (prefixBeforeA a w).length := by
                  by_contra hgt
                  have hlt : (prefixBeforeA a w).length < j.val := not_le.mp hgt
                  exact hbef ⟨(prefixBeforeA a w).length, lt_trans hlt j.isLt⟩
                    (Fin.le_def.mpr (Nat.zero_le _)) (Fin.lt_def.mpr hlt)
                    (prefixBeforeA_end a (lt_trans hlt j.isLt))
                omega
              have hlt : (prefixBeforeA a w).length < w.length := hj_eq ▸ j.isLt
              refine ⟨hlt, ?_⟩
              have hdrop := ((htailEq_pure t').sat_drop w hw j).mp hjsat
              have hdrop' : LTLMon.Sat (w.drop (prefixBeforeA a w).length)
                  (by simp [List.drop_eq_nil_iff]; omega) ⟨0, by simp; omega⟩ (tailEq t') :=
                (hsat_congr_α (congrArg w.drop hj_eq) _ _ _).mp hdrop
              have hv0 : (w.drop (prefixBeforeA a w).length)[0]'(by simp; omega) = a := by
                simpa [List.getElem_drop] using prefixBeforeA_end a hlt
              exact (htailEq_sat _ _ hv0 t').mp hdrop'
            · rintro ⟨hlt, hev⟩
              have hv0 : (w.drop (prefixBeforeA a w).length)[0]'(by simp; omega) = a := by
                simpa [List.getElem_drop] using prefixBeforeA_end a hlt
              have hdrop := (htailEq_sat _ _ hv0 t').mpr hev
              have hjsat :=
                ((htailEq_pure t').sat_drop w hw ⟨(prefixBeforeA a w).length, hlt⟩).mpr hdrop
              refine ⟨⟨(prefixBeforeA a w).length, hlt⟩, Fin.le_def.mpr (Nat.zero_le _),
                ⟨prefixBeforeA_end a hlt, hjsat⟩, fun k _ hk ↦ ?_⟩
              obtain ⟨_, _, hne⟩ := prefixBeforeA_getElem a hk
              exact hne
          simp only [LTLMon.sat_or]
          by_cases hw0 : w[0]'(List.length_pos_of_ne_nil hw) = a
          · have hw0' : w[(⟨0, List.length_pos_of_ne_nil hw⟩ : Fin w.length)] = a := hw0
            have hno : ¬ LTLMon.Sat w hw ⟨0, List.length_pos_of_ne_nil hw⟩ φNoA := by
              simp only [φNoA, sat_lAnd, LTLMon.sat_always, LTLMon.sat_not, LTLMon.sat_letter,
                not_and]
              intro hall
              exact absurd hw0' (hall ⟨0, List.length_pos_of_ne_nil hw⟩ le_rfl)
            have hsp : ¬ LTLMon.Sat w hw ⟨0, List.length_pos_of_ne_nil hw⟩ φSplit := by
              simp only [φSplit, LTLMon.sat_bigOr, List.mem_flatMap, List.mem_map, not_exists,
                not_and]
              rintro θ ⟨g₀, _, t', _, rfl⟩
              simp [hw0']
            simp only [hno, hsp, false_or, or_false, φStartA, sat_lAnd, LTLMon.sat_letter,
              hw0', true_and]
            exact htailEq_sat w hw hw0 target
          · have hw0' : w[(⟨0, List.length_pos_of_ne_nil hw⟩ : Fin w.length)] ≠ a := hw0
            have hst : ¬ LTLMon.Sat w hw ⟨0, List.length_pos_of_ne_nil hw⟩ φStartA := by
              simp [φStartA, hw0]
            have hpne : prefixBeforeA a w ≠ [] := by
              cases w with
              | nil => exact absurd rfl hw
              | cons x xs =>
                have hx : x ≠ a := hw0
                rw [prefixBeforeA_cons_ne a hx]
                exact List.cons_ne_nil _ _
            have hrel_iff : ∀ g : S,
                LTLMon.Sat w hw ⟨0, List.length_pos_of_ne_nil hw⟩ (relBeforeA a (ψΓ g)) ↔
                  evalSemigroup hΓ (prefixBeforeA a w) hpne = g := fun g ↦
              (sat_relBeforeA a (hψΓ_pure g) w hw hpne ⟨0, List.length_pos_of_ne_nil hpne⟩).trans
                (hψΓ_sat g (prefixBeforeA a w) hpne)
            by_cases hlen : (prefixBeforeA a w).length = w.length
            · have hsp : ¬ LTLMon.Sat w hw ⟨0, List.length_pos_of_ne_nil hw⟩ φSplit := by
                simp only [φSplit, LTLMon.sat_bigOr, List.mem_flatMap, List.mem_map, not_exists,
                  not_and]
                rintro θ ⟨g₀, _, t', _, rfl⟩
                simp [hfirstA_iff, hlen]
              simp only [hst, hsp, or_false, φNoA, sat_lAnd, hnoA_iff, hlen,
                true_and, hrel_iff]
              have hmap : (prefixBeforeA a w).map Subtype.val = w := by
                rw [prefixBeforeA_eq_take, hlen, List.take_length]
              have heq : evalSemigroup hΓ (prefixBeforeA a w) hpne = evalSemigroup h w hw := by
                rw [← evalSemigroup_map h Subtype.val hpne]
                exact evalSemigroup_congr h hmap _ _
              rw [heq]
            · have hlt : (prefixBeforeA a w).length < w.length :=
                lt_of_le_of_ne (prefixBeforeA_length_le a w) hlen
              have hno : ¬ LTLMon.Sat w hw ⟨0, List.length_pos_of_ne_nil hw⟩ φNoA := by
                simp [φNoA, hnoA_iff, hlen]
              simp only [hno, hst, false_or, φSplit, LTLMon.sat_bigOr, List.mem_flatMap,
                List.mem_map, List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and,
                decide_eq_true_eq]
              have hsplit_w : w = (prefixBeforeA a w).map Subtype.val ++
                  w.drop (prefixBeforeA a w).length := by
                rw [prefixBeforeA_eq_take, List.take_append_drop]
              have hdrop_ne : w.drop (prefixBeforeA a w).length ≠ [] := by
                simp [List.drop_eq_nil_iff]; omega
              have hmap_ne : (prefixBeforeA a w).map Subtype.val ≠ [] :=
                fun hm ↦ hpne (List.map_eq_nil_iff.mp hm)
              have hev_split : evalSemigroup h w hw =
                  evalSemigroup hΓ (prefixBeforeA a w) hpne *
                    evalSemigroup h (w.drop (prefixBeforeA a w).length) hdrop_ne := by
                rw [evalSemigroup_congr h hsplit_w _ (List.append_ne_nil_of_left_ne_nil hmap_ne _),
                  evalSemigroup_append h hmap_ne hdrop_ne, evalSemigroup_map h Subtype.val hpne]
              rw [hev_split]
              constructor
              · rintro ⟨_, ⟨g₀, t', hmul, rfl⟩, hsat⟩
                simp only [sat_lAnd, LTLMon.sat_not, LTLMon.sat_letter, hrel_iff,
                  hfirstA_iff] at hsat
                obtain ⟨_, hg₀, _, ht'⟩ := hsat
                rw [hg₀, ht', hmul]
              · intro heq
                refine ⟨_, ⟨evalSemigroup hΓ (prefixBeforeA a w) hpne,
                  evalSemigroup h (w.drop (prefixBeforeA a w).length) hdrop_ne, heq, rfl⟩, ?_⟩
                simp only [sat_lAnd, LTLMon.sat_not, LTLMon.sat_letter, hrel_iff, hfirstA_iff]
                exact ⟨hw0', trivial, hlt, trivial⟩

/-- Universe-polymorphic wrapper for Wilke's Theorem on finite semigroups/monoids. -/
theorem wilke_aperiodic_monoid {M α : Type*} [Finite M] [Semigroup M] [Finite α]
    (hM : IsAperiodicSemigroup M) (h : α → M) (target : M) :
    ∃ φ : LTLMon α, φ.IsPure ∧
      ∀ (w : List α) (hw : w ≠ []),
        LTLMon.Sat w hw ⟨0, List.length_pos_of_ne_nil hw⟩ φ ↔ evalSemigroup h w hw = target := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  let _ : Fintype α := Fintype.ofFinite α
  let eM : M ≃ Fin (Fintype.card M) := Fintype.equivFin M
  let eα : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let S := Fin (Fintype.card M)
  let _ : Semigroup S :=
    { mul := fun x y ↦ eM (eM.symm x * eM.symm y)
      mul_assoc := fun x y z ↦ by
        change eM (eM.symm (eM (eM.symm x * eM.symm y)) * eM.symm z) =
          eM (eM.symm x * eM.symm (eM (eM.symm y * eM.symm z)))
        rw [eM.symm_apply_apply, eM.symm_apply_apply, mul_assoc] }
  have hspow : ∀ (k : ℕ) (x : S), spow x k = eM (spow (eM.symm x) k) := by
    intro k
    induction k with
    | zero => intro x; simp [spow_zero]
    | succ k ih =>
      intro x
      rw [spow_succ, ih x]
      change eM (eM.symm (eM (spow (eM.symm x) k)) * eM.symm x) = _
      rw [eM.symm_apply_apply, ← spow_succ]
  have hS : IsAperiodicSemigroup S := by
    obtain ⟨ω, hω⟩ := isAperiodicSemigroup_iff.mp hM
    exact isAperiodicSemigroup_iff.mpr ⟨ω, fun x ↦ by
      rw [hspow (ω + 1) x, hspow ω x, hω (eM.symm x)]⟩
  let h' : Fin (Fintype.card α) → S := fun i ↦ eM (h (eα.symm i))
  obtain ⟨φ', hφ'_pure, hφ'_sat⟩ := wilke_aperiodic_ltl hS h' (eM target)
  refine ⟨φ'.mapLetters eα.symm, LTLMon.isPure_mapLetters eα.symm hφ'_pure, fun w hw ↦ ?_⟩
  have hev : evalSemigroup h' (w.map eα) (by simp [hw]) = eM (evalSemigroup h w hw) := by
    induction w with
    | nil => exact absurd rfl hw
    | cons a ws ih =>
      cases ws with
      | nil => simp [h', evalSemigroup_singleton]
      | cons b bs =>
        have hbs : b :: bs ≠ [] := List.cons_ne_nil _ _
        rw [evalSemigroup_congr h' (List.map_cons (f := eα)) _ (List.cons_ne_nil _ _),
          evalSemigroup_cons h' (eα a) (by simp), evalSemigroup_cons h a hbs, ih hbs]
        change eM (eM.symm (eM (h (eα.symm (eα a)))) *
          eM.symm (eM (evalSemigroup h (b :: bs) hbs))) = _
        simp
  have hsat := LTLMon.sat_mapLetters eα.symm (w.map eα) (by simp [hw])
    ⟨0, by simp [List.length_pos_of_ne_nil hw]⟩ φ'
  have hmap_id : (w.map eα).map eα.symm = w := by simp
  have hcongr : ∀ {u v : List α} (huv : u = v) (hu : u ≠ []) (hv : v ≠ []) (ψ : LTLMon α),
      LTLMon.Sat u hu ⟨0, List.length_pos_of_ne_nil hu⟩ ψ ↔
        LTLMon.Sat v hv ⟨0, List.length_pos_of_ne_nil hv⟩ ψ := by
    rintro u _ rfl _ _ _; rfl
  have hsat_w : LTLMon.Sat w hw ⟨0, List.length_pos_of_ne_nil hw⟩ (φ'.mapLetters eα.symm) ↔
      LTLMon.Sat (w.map eα) (by simp [hw]) ⟨0, by simp [List.length_pos_of_ne_nil hw]⟩ φ' :=
    (hcongr hmap_id.symm hw _ _).trans hsat
  rw [hsat_w, hφ'_sat (w.map eα) (by simp [hw]), hev, eM.apply_eq_iff_eq]

end Papers.arxiv_2310_03817
