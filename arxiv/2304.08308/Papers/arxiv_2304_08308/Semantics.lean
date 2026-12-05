module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilian Heisinger, Irfansha Shaik,
   Martina Seidl, Jaco van de Pol, "Search-Space Pruning with Int-Splits for Faster QBF
   Solving", arXiv:2304.08308, https://arxiv.org/abs/2304.08308. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08308.Defs

import CslibFrontier.Logics.Propositional.QBF.Assignment
import CslibFrontier.Logics.Propositional.QBF.Blocks
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Semantics, Counting, and Examples for QBFs with Int-Splits (`arXiv:2304.08308`, Sections 2–3)

This module proves the semantic properties, exact accounted/unaccounted expansion counts,
equivalence with `Cslib.Logic.PL.QBF`, Assumption 1 (Correctness of Int-Splits) theory, and all
worked examples from Sections 2 and 3 of Heisinger, Shaik, Seidl, and van de Pol
(`arXiv:2304.08308`).

## Main results

* `Papers.arxiv_2304_08308.binaryValue_ofFn_eq_sum`: Big-endian weighted sum formula
  `⟨(t₁, …, tₙ)⟩ = ∑_{i=0}^{n-1} 2^(n-1-i) · t_i` (`main.tex:274-276`).
* `Papers.arxiv_2304_08308.msbEquivFin`: Bijection `BitString n ≃ Fin (2 ^ n)` induced by
  MSB-first `binaryValue`.
* `Papers.arxiv_2304_08308.AnnotatedQuantifier.aeCount_lt`, `aeCount_gt`, `aeCount_eqSet`:
  Exact closed-form AE/UE counts for every constraint form (`main.tex:286-290, 372-380`).
* `Papers.arxiv_2304_08308.PCNF.eval_eq_one_iff_toQBF` and
  `Papers.arxiv_2304_08308.IntSplitQBF.eval_stripConstraints_eq_one_iff_toQBF`: Exact bridges
  between `{0, 1}` substitution semantics `ν` and `Cslib.Logic.PL.QBF.eval` (`main.tex:232-245,
  306-334`).
* `Papers.arxiv_2304_08308.IntSplitQBF.eval_ofPCNF`: Exact semantic embedding of standard PCNF
  into QBFs with int-splits (`main.tex:295-298`).
* `Papers.arxiv_2304_08308.IntSplitQBF.correctIntSplits_of_unaccounted_irrelevant`,
  `exists_incorrect_ex_intSplit`, and `exists_incorrect_all_intSplit`: Monotonicity, sufficient
  irrelevance condition, and semantic-change witnesses for Assumption 1 (`main.tex:336-350`).
* Concrete verifications of the Section 2 example (`φ₁` true, `φ₂` false, `main.tex:246-251`),
  Section 3 integer representation (`⟨(1, 0)⟩ = 2`, `main.tex:277-279`), syntax example
  (`main.tex:303-304`), and Figure 1 expansion counts (`9` accounted, `7` pruned out of `16`,
  `main.tex:355-360, 403-469`).
-/

public section

namespace Papers.arxiv_2304_08308

open Cslib
open Cslib.Logic.PL
open Cslib.BitString

/-! ### Bit-Vector Integer Representation (`main.tex:274-279`) -/

/-- Big-endian weighted sum formula for bit-vector integer values:
`⟨(t₁, …, tₙ)⟩ = 2^{n-1} · t₁ + … + 2^0 · tₙ` (`main.tex:274-276`). -/
theorem binaryValue_ofFn_eq_sum :
    ∀ {n : ℕ} (t : BitString n),
      binaryValue (List.ofFn t) = ∑ i : Fin n, 2 ^ (n - 1 - i.val) * (t i).toNat
  | 0, _ => by
      simp [binaryValue]
  | n + 1, t => by
      rw [List.ofFn_succ', List.concat_eq_append, binaryValue_snoc,
        binaryValue_ofFn_eq_sum (fun i : Fin n ↦ t i.castSucc)]
      rw [Fin.sum_univ_castSucc, Finset.mul_sum]
      simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : i.val < n := i.isLt
      have hexp : n - i.val = (n - 1 - i.val) + 1 := by omega
      simp only [Fin.val_castSucc]
      rw [hexp, pow_succ']
      ring

/-- Worked example from Section 3 (`main.tex:277-279`): `⟨(1, 0)⟩ = 2`. -/
theorem example_bitvec_val_10 : binaryValue [true, false] = 2 := by
  decide

private theorem msbEquivFin_bijective (n : ℕ) :
    Function.Bijective (fun t : BitString n ↦ (⟨binaryValue (List.ofFn t), by
      have h := binaryValue_lt_two_pow (List.ofFn t)
      simpa [List.length_ofFn] using h⟩ : Fin (2 ^ n))) := by
  refine ⟨?_, ?_⟩
  · intro t₁ t₂ h
    have hv : binaryValue (List.ofFn t₁) = binaryValue (List.ofFn t₂) :=
      congrArg Fin.val h
    have hlist : List.ofFn t₁ = List.ofFn t₂ :=
      binaryValue_injective_of_length_eq (by simp) hv
    exact List.ofFn_injective hlist
  · intro ⟨k, hk⟩
    obtain ⟨t, ht⟩ := exists_binaryValue_eq hk
    exact ⟨t, Fin.ext ht⟩

/-- The MSB-first bijection `BitString n ≃ Fin (2 ^ n)` sending a bit-vector `t` to `⟨t⟩`. -/
noncomputable def msbEquivFin (n : ℕ) : BitString n ≃ Fin (2 ^ n) :=
  Equiv.ofBijective _ (msbEquivFin_bijective n)

/-- The underlying natural number of `msbEquivFin n t` is `binaryValue (List.ofFn t)`. -/
@[simp]
theorem val_msbEquivFin {n : ℕ} (t : BitString n) :
    (msbEquivFin n t : ℕ) = binaryValue (List.ofFn t) := by
  rw [msbEquivFin, Equiv.ofBijective_apply]

/-! ### Exact AE and UE Counting Formulas (`main.tex:286-290, 372-380, 526-531`) -/

namespace AnnotatedQuantifier

variable {V : Type*}

/-- Exact number of accounted expansions for `< v`: `s = min(v, 2 ^ |x⃗|)`. -/
theorem aeCount_lt (Q : Quantifier) (xs : List V) (v : ℕ+) :
    (AnnotatedQuantifier.mk Q xs (.lt v)).aeCount = min (v : ℕ) (2 ^ xs.length) := by
  rw [aeCount_eq_card]
  have hcard :
      (AnnotatedQuantifier.mk Q xs (.lt v)).accountedBitVectors.card =
        (Finset.univ.filter (fun k : Fin (2 ^ xs.length) ↦ (k : ℕ) < (v : ℕ))).card := by
    refine Finset.card_bij (fun b _ ↦ msbEquivFin xs.length b) ?_ ?_ ?_
    · intro b hb
      rw [mem_accountedBitVectors] at hb
      simp only [IntSplitConstraint.sat_lt, decide_eq_true_eq] at hb
      simp [hb]
    · intro b₁ _ b₂ _ h
      exact (msbEquivFin xs.length).injective h
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨(msbEquivFin xs.length).symm k, ?_, Equiv.apply_symm_apply _ k⟩
      rw [mem_accountedBitVectors]
      simp only [IntSplitConstraint.sat_lt, decide_eq_true_eq]
      have heq : binaryValue (List.ofFn ((msbEquivFin xs.length).symm k)) = (k : ℕ) := by
        have h := congrArg Fin.val (Equiv.apply_symm_apply (msbEquivFin xs.length) k)
        rw [val_msbEquivFin] at h
        exact h
      rw [heq]
      exact hk
  rw [hcard]
  have hrange :
      (Finset.univ.filter (fun k : Fin (2 ^ xs.length) ↦ (k : ℕ) < (v : ℕ))).card =
        (Finset.range (min (v : ℕ) (2 ^ xs.length))).card := by
    refine Finset.card_bij (fun k _ ↦ (k : ℕ)) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp [Finset.mem_range, hk, k.isLt]
    · intro k₁ _ k₂ _ h
      exact Fin.ext h
    · intro m hm
      simp only [Finset.mem_range, lt_min_iff] at hm
      exact ⟨⟨m, hm.2⟩, by simp [hm.1], rfl⟩
  rw [hrange, Finset.card_range]

/-- Exact number of unaccounted expansions for `< v`: `u = 2 ^ |x⃗| - min(v, 2 ^ |x⃗|)`. -/
theorem ueCount_lt (Q : Quantifier) (xs : List V) (v : ℕ+) :
    (AnnotatedQuantifier.mk Q xs (.lt v)).ueCount =
      2 ^ xs.length - min (v : ℕ) (2 ^ xs.length) := by
  rw [ueCount_eq_sub, aeCount_lt]

/-- Every `< v` constraint (`v ∈ ℕ+`) has at least one accounted expansion (`s > 0`). -/
theorem aeCount_pos_lt (Q : Quantifier) (xs : List V) (v : ℕ+) :
    0 < (AnnotatedQuantifier.mk Q xs (.lt v)).aeCount := by
  rw [aeCount_lt]
  exact lt_min v.pos (Nat.two_pow_pos _)

/-- Exact number of accounted expansions for `> v`: `s = 2 ^ |x⃗| - min(v + 1, 2 ^ |x⃗|)`. -/
theorem aeCount_gt (Q : Quantifier) (xs : List V) (v : ℕ+) :
    (AnnotatedQuantifier.mk Q xs (.gt v)).aeCount =
      2 ^ xs.length - min ((v : ℕ) + 1) (2 ^ xs.length) := by
  have hcomp :
      (AnnotatedQuantifier.mk Q xs (.gt v)).unaccountedBitVectors =
        (AnnotatedQuantifier.mk Q xs (.lt (v + 1))).accountedBitVectors := by
    ext b
    rw [mem_unaccountedBitVectors, mem_accountedBitVectors]
    simp only [IntSplitConstraint.sat_gt, IntSplitConstraint.sat_lt, decide_eq_false_iff_not,
      decide_eq_true_eq]
    simp only [PNat.add_coe, PNat.val_ofNat]
    omega
  have hue :
      (AnnotatedQuantifier.mk Q xs (.gt v)).ueCount = min ((v : ℕ) + 1) (2 ^ xs.length) := by
    rw [ueCount_eq_card, hcomp, ← aeCount_eq_card, aeCount_lt]
    simp
  have hsum : (AnnotatedQuantifier.mk Q xs (.gt v)).aeCount +
      (AnnotatedQuantifier.mk Q xs (.gt v)).ueCount = 2 ^ xs.length :=
    (AnnotatedQuantifier.mk Q xs (.gt v)).aeCount_add_ueCount
  omega

/-- Exact number of unaccounted expansions for `> v`: `u = min(v + 1, 2 ^ |x⃗|)`. -/
theorem ueCount_gt (Q : Quantifier) (xs : List V) (v : ℕ+) :
    (AnnotatedQuantifier.mk Q xs (.gt v)).ueCount = min ((v : ℕ) + 1) (2 ^ xs.length) := by
  have hsum : (AnnotatedQuantifier.mk Q xs (.gt v)).aeCount +
      (AnnotatedQuantifier.mk Q xs (.gt v)).ueCount = 2 ^ xs.length :=
    (AnnotatedQuantifier.mk Q xs (.gt v)).aeCount_add_ueCount
  have hae := aeCount_gt Q xs v
  have hle : min ((v : ℕ) + 1) (2 ^ xs.length) ≤ 2 ^ xs.length := min_le_right _ _
  omega

/-- A `> v` constraint has `s > 0` iff `v + 1 < 2 ^ |x⃗|`. -/
theorem aeCount_pos_gt_iff (Q : Quantifier) (xs : List V) (v : ℕ+) :
    0 < (AnnotatedQuantifier.mk Q xs (.gt v)).aeCount ↔ (v : ℕ) + 1 < 2 ^ xs.length := by
  rw [aeCount_gt]
  omega

/-- Exact number of accounted expansions for `= S`: the number of bit-vectors in `S` of length
`|x⃗|`. -/
theorem aeCount_eqSet (Q : Quantifier) (xs : List V) (S : Finset (List Bool)) :
    (AnnotatedQuantifier.mk Q xs (.eqSet S)).aeCount =
      (S.filter (fun bs ↦ bs.length = xs.length)).card := by
  rw [aeCount_eq_card]
  refine Finset.card_bij (fun b _ ↦ List.ofFn b) ?_ ?_ ?_
  · intro b hb
    rw [mem_accountedBitVectors] at hb
    simp only [IntSplitConstraint.sat_eqSet, decide_eq_true_eq] at hb
    simp [hb]
  · intro b₁ _ b₂ _ h
    exact List.ofFn_injective h
  · intro bs hbs
    simp only [Finset.mem_filter] at hbs
    refine ⟨fun i : Fin xs.length ↦ bs[i.val]'(by omega), ?_, ?_⟩
    · rw [mem_accountedBitVectors]
      simp only [IntSplitConstraint.sat_eqSet, decide_eq_true_eq]
      have hlist : List.ofFn (fun i : Fin xs.length ↦ bs[i.val]'(by omega)) = bs := by
        apply List.ext_getElem
        · simp [hbs.2]
        · intro i h₁ h₂
          simp
      rw [hlist]
      exact hbs.1
    · apply List.ext_getElem
      · simp [hbs.2]
      · intro i h₁ h₂
        simp

end AnnotatedQuantifier

/-! ### Helper Lemmas on `CNF.applyAssignList` -/

private theorem applyAssignList_of_notMem {V : Type*} [DecidableEq V]
    {assign : List (Literal V)} {v : V} (hv : v ∉ assign.map Prod.fst) (σ : V → Bool) :
    CNF.applyAssignList assign σ v = σ v := by
  induction assign with
  | nil => simp
  | cons l ls ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at hv
      rw [CNF.applyAssignList_cons, Function.update_of_ne hv.1, ih hv.2]

private theorem applyAssignList_zip_eq_updates {V : Type*} [DecidableEq V]
    {vs : List V} (hnd : vs.Nodup) {bs : List Bool} (hlen : bs.length = vs.length)
    (σ : V → Bool) :
    CNF.applyAssignList (vs.zip bs) σ = QBF.updates σ vs bs := by
  ext v
  by_cases hv : v ∈ vs
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    have hzip : (vs[i], bs[i]'(by omega)) ∈ vs.zip bs := by
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp [hlen, hi], by simp⟩
    have hfst : ((vs.zip bs).map Prod.fst).Nodup := by
      rwa [List.map_fst_zip (by omega)]
    have h1 : CNF.applyAssignList (vs.zip bs) σ vs[i] = bs[i]'(by omega) :=
      CNF.applyAssignList_eq_of_nodup hfst σ hzip
    have h2 : QBF.updates σ vs bs vs[i] = bs[i]'(by omega) := by
      have hmap := QBF.map_updates (σ := σ) hnd hlen
      have hget := congrArg (fun l ↦ l[i]?) hmap
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem (by omega : i < bs.length), Option.map_some,
        Option.some.injEq] at hget
      exact hget
    rw [h1, h2]
  · have hnot : v ∉ (vs.zip bs).map Prod.fst := by
      rwa [List.map_fst_zip (by omega)]
    rw [applyAssignList_of_notMem hnot, QBF.updates_of_notMem hv]

/-! ### PCNF Semantics and Bridge to `Cslib.Logic.PL.QBF` (`main.tex:232-251`) -/

namespace PCNF

variable {V : Type*} [DecidableEq V]

/-- Free variables of `toQBFPrefix qs ψ` are those of `ψ` minus the variables bound by `qs`. -/
theorem freeVars_toQBFPrefix (qs : List (Quantifier × V)) (ψ : QBF V) :
    (toQBFPrefix qs ψ).freeVars = ψ.freeVars \ (qs.map Prod.snd).toFinset := by
  induction qs with
  | nil => simp
  | cons hd rest ih =>
      rcases hd with ⟨q, x⟩
      cases q <;>
        · simp only [toQBFPrefix_cons_all, toQBFPrefix_cons_ex, QBF.freeVars_all, QBF.freeVars_ex,
            ih, List.map_cons, List.toFinset_cons]
          ext v
          simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, not_or]
          tauto

/-- A closed PCNF formula embeds to a closed `Cslib.Logic.PL.QBF` formula. -/
theorem closed_toQBF {Φ : PCNF V} (hΦ : Φ.Closed) : Φ.toQBF.Closed := by
  rw [closed_iff] at hΦ
  rw [QBF.Closed, toQBF_mk, freeVars_toQBFPrefix]
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  simp only [Finset.mem_sdiff, QBF.mem_freeVars_ofCNF, List.mem_toFinset] at hv
  exact hv.2 (by simpa [boundVars_eq] using hΦ v hv.1)

/-- Semantic congruence of `PCNF.evalPrefix` under CNF equivalence. -/
theorem evalPrefix_congr {qs : List (Quantifier × V)} {φ₁ φ₂ : CNF V}
    (h : ∀ σ : V → Bool, φ₁.eval σ = φ₂.eval σ) :
    evalPrefix qs φ₁ = evalPrefix qs φ₂ := by
  induction qs generalizing φ₁ φ₂ with
  | nil => simp [h]
  | cons hd rest ih =>
      rcases hd with ⟨q, x⟩
      have hstep : ∀ b : Bool, ∀ σ : V → Bool,
          (φ₁.restrict x b).eval σ = (φ₂.restrict x b).eval σ := by
        intro b σ
        rw [CNF.eval_restrict, CNF.eval_restrict, h]
      cases q with
      | all =>
          simp only [evalPrefix_cons_all]
          rw [ih (hstep false), ih (hstep true)]
      | ex =>
          simp only [evalPrefix_cons_ex]
          rw [ih (hstep false), ih (hstep true)]

private theorem evalPrefix_eq_one_iff_qbf_aux (qs : List (Quantifier × V)) :
    (qs.map Prod.snd).Nodup → ∀ (ψ φ : CNF V) (σ : V → Bool),
      (∀ τ : V → Bool, ψ.eval τ = φ.eval (fun v ↦ if v ∈ qs.map Prod.snd then τ v else σ v)) →
      (evalPrefix qs ψ = 1 ↔ (toQBFPrefix qs (QBF.ofCNF φ)).eval σ = true) := by
  induction qs with
  | nil =>
      intro _ ψ φ σ hinv
      simp only [evalPrefix_nil, toQBFPrefix_nil, QBF.eval_ofCNF]
      have h0 := hinv (fun _ ↦ false)
      simp only [List.map_nil, List.not_mem_nil, ↓reduceIte] at h0
      rw [h0]
      cases φ.eval σ <;> simp
  | cons hd rest ih =>
      intro hnd ψ φ σ hinv
      rcases hd with ⟨q, x⟩
      simp only [List.map_cons, List.nodup_cons] at hnd
      have hstep : ∀ b : Bool,
          evalPrefix rest (ψ.restrict x b) = 1 ↔
            (toQBFPrefix rest (QBF.ofCNF φ)).eval (Function.update σ x b) = true := by
        intro b
        refine ih hnd.2 (ψ.restrict x b) φ (Function.update σ x b) ?_
        intro τ
        rw [CNF.eval_restrict, hinv]
        congr 1
        ext v
        by_cases hvx : v = x
        · subst hvx
          simp [hnd.1]
        · by_cases hvr : v ∈ rest.map Prod.snd <;> simp [hvx, hvr]
      cases q with
      | all =>
          simp only [evalPrefix_cons_all, toQBFPrefix_cons_all, QBF.eval_all, Bool.and_eq_true,
            mul_eq_one, hstep false, hstep true]
      | ex =>
          simp only [evalPrefix_cons_ex, toQBFPrefix_cons_ex, QBF.eval_ex, Bool.or_eq_true]
          have h0 := evalPrefix_eq_zero_or_one rest (ψ.restrict x false)
          have h1 := evalPrefix_eq_zero_or_one rest (ψ.restrict x true)
          rw [← hstep false, ← hstep true]
          rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> simp [h0, h1]

/-- For a closed PCNF formula with distinct quantified variables, the `{0, 1}` substitution
semantics `PCNF.eval` matches `Cslib.Logic.PL.QBF.eval` under every assignment `σ`
(`main.tex:232-245`). -/
theorem eval_eq_one_iff_toQBF {Φ : PCNF V} (hnd : Φ.boundVars.Nodup) (hclosed : Φ.Closed)
    (σ : V → Bool) :
    Φ.eval = 1 ↔ Φ.toQBF.eval σ = true := by
  rw [closed_iff] at hclosed
  rw [eval_eq_evalPrefix, toQBF_mk]
  refine evalPrefix_eq_one_iff_qbf_aux Φ.qprefix (by simpa [boundVars_eq] using hnd)
    Φ.matrix Φ.matrix σ ?_
  intro τ
  refine CNF.eval_congr fun v hv ↦ ?_
  have hmem : v ∈ Φ.qprefix.map Prod.snd := by simpa [boundVars_eq] using hclosed v hv
  simp [hmem]

end PCNF

/-! ### `IntSplitQBF` Semantic Characterizations & Bridge to `Cslib.Logic.PL.QBF` -/

namespace IntSplitQBF

variable {V : Type*} [DecidableEq V]

/-- `IntSplitQBF.evalPrefix` always returns `0` or `1` (`main.tex:308-333`). -/
theorem evalPrefix_eq_zero_or_one (qs : List (AnnotatedQuantifier V)) (φ : CNF V) :
    evalPrefix qs φ = 0 ∨ evalPrefix qs φ = 1 := by
  induction qs generalizing φ with
  | nil =>
      simp only [evalPrefix_nil]
      split_ifs <;> simp
  | cons q rest ih =>
      rcases q with ⟨quant, xs, c⟩
      cases quant with
      | ex =>
          simp only [evalPrefix_cons_ex]
          split_ifs <;> simp
      | all =>
          simp only [evalPrefix_cons_all]
          by_cases h : ∀ b ∈ (AnnotatedQuantifier.mk .all xs c).accountedBitVectors,
              evalPrefix rest (φ.restrictList (xs.zip (List.ofFn b))) = 1
          · right
            exact Finset.prod_eq_one h
          · left
            push Not at h
            obtain ⟨b, hb, hne⟩ := h
            have h0 : evalPrefix rest (φ.restrictList (xs.zip (List.ofFn b))) = 0 := by
              rcases ih (φ.restrictList (xs.zip (List.ofFn b))) with hzero | hone
              · exact hzero
              · exact absurd hone hne
            exact Finset.prod_eq_zero hb h0

/-- `IntSplitQBF.evalPrefix` is at most `1`. -/
theorem evalPrefix_le_one (qs : List (AnnotatedQuantifier V)) (φ : CNF V) :
    evalPrefix qs φ ≤ 1 := by
  rcases evalPrefix_eq_zero_or_one qs φ with h | h <;> omega

/-- `IntSplitQBF.eval` always returns `0` or `1`. -/
theorem eval_eq_zero_or_one (Φ : IntSplitQBF V) : Φ.eval = 0 ∨ Φ.eval = 1 := by
  rw [eval_eq_evalPrefix]
  exact evalPrefix_eq_zero_or_one Φ.qprefix Φ.matrix

/-- Existential step characterization: `ν(∃ x⃗_c Q. φ) = 1` iff some accounted bit-vector
assignment `b ∈ accounted(x⃗_c)` satisfies `ν(Q. φ_{x⃗ ← b}) = 1` (`main.tex:313-329`). -/
theorem evalPrefix_cons_ex_eq_one_iff (xs : List V) (c : IntSplitConstraint)
    (rest : List (AnnotatedQuantifier V)) (φ : CNF V) :
    evalPrefix (⟨.ex, xs, c⟩ :: rest) φ = 1 ↔
      ∃ b ∈ (AnnotatedQuantifier.mk .ex xs c).accountedBitVectors,
        evalPrefix rest (φ.restrictList (xs.zip (List.ofFn b))) = 1 := by
  rw [evalPrefix_cons_ex]
  constructor
  · intro h
    have hge : 1 ≤ ∑ b ∈ (AnnotatedQuantifier.mk .ex xs c).accountedBitVectors,
        evalPrefix rest (φ.restrictList (xs.zip (List.ofFn b))) := by
      by_contra hlt
      simp [hlt] at h
    have hne : ∑ b ∈ (AnnotatedQuantifier.mk .ex xs c).accountedBitVectors,
        evalPrefix rest (φ.restrictList (xs.zip (List.ofFn b))) ≠ 0 := by omega
    obtain ⟨b, hb, hpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    refine ⟨b, hb, ?_⟩
    rcases evalPrefix_eq_zero_or_one rest (φ.restrictList (xs.zip (List.ofFn b))) with h0 | h1
    · exact absurd h0 hpos
    · exact h1
  · rintro ⟨b, hb, h1⟩
    have hle : 1 ≤ ∑ b' ∈ (AnnotatedQuantifier.mk .ex xs c).accountedBitVectors,
        evalPrefix rest (φ.restrictList (xs.zip (List.ofFn b'))) := by
      calc
        1 = evalPrefix rest (φ.restrictList (xs.zip (List.ofFn b))) := h1.symm
        _ ≤ ∑ b' ∈ (AnnotatedQuantifier.mk .ex xs c).accountedBitVectors,
              evalPrefix rest (φ.restrictList (xs.zip (List.ofFn b'))) :=
          Finset.single_le_sum
            (f := fun b' ↦ evalPrefix rest (φ.restrictList (xs.zip (List.ofFn b'))))
            (fun _ _ ↦ Nat.zero_le _) hb
    simp [hle]

/-- Universal step characterization: `ν(∀ x⃗_c Q. φ) = 1` iff every accounted bit-vector
assignment `b ∈ accounted(x⃗_c)` satisfies `ν(Q. φ_{x⃗ ← b}) = 1` (`main.tex:316-332`). -/
theorem evalPrefix_cons_all_eq_one_iff (xs : List V) (c : IntSplitConstraint)
    (rest : List (AnnotatedQuantifier V)) (φ : CNF V) :
    evalPrefix (⟨.all, xs, c⟩ :: rest) φ = 1 ↔
      ∀ b ∈ (AnnotatedQuantifier.mk .all xs c).accountedBitVectors,
        evalPrefix rest (φ.restrictList (xs.zip (List.ofFn b))) = 1 := by
  rw [evalPrefix_cons_all]
  constructor
  · intro h b hb
    by_contra hne
    have h0 : evalPrefix rest (φ.restrictList (xs.zip (List.ofFn b))) = 0 := by
      rcases evalPrefix_eq_zero_or_one rest (φ.restrictList (xs.zip (List.ofFn b))) with hz | ho
      · exact hz
      · exact absurd ho hne
    have hprod : ∏ b' ∈ (AnnotatedQuantifier.mk .all xs c).accountedBitVectors,
        evalPrefix rest (φ.restrictList (xs.zip (List.ofFn b'))) = 0 :=
      Finset.prod_eq_zero hb h0
    omega
  · intro h
    exact Finset.prod_eq_one h

/-- Two `{0, 1}`-valued prefix evaluations are equal iff their `= 1` predicates agree. -/
theorem evalPrefix_eq_of_iff {qs₁ qs₂ : List (AnnotatedQuantifier V)} {φ₁ φ₂ : CNF V}
    (h : evalPrefix qs₁ φ₁ = 1 ↔ evalPrefix qs₂ φ₂ = 1) :
    evalPrefix qs₁ φ₁ = evalPrefix qs₂ φ₂ := by
  rcases evalPrefix_eq_zero_or_one qs₁ φ₁ with h₁ | h₁ <;>
    rcases evalPrefix_eq_zero_or_one qs₂ φ₂ with h₂ | h₂
  · rw [h₁, h₂]
  · exact absurd (h.mpr h₂) (by omega)
  · exact absurd (h.mp h₁) (by omega)
  · rw [h₁, h₂]

/-- Semantic congruence of `IntSplitQBF.evalPrefix` under CNF equivalence. -/
theorem evalPrefix_congr_matrix {qs : List (AnnotatedQuantifier V)} {φ₁ φ₂ : CNF V}
    (h : ∀ σ : V → Bool, φ₁.eval σ = φ₂.eval σ) :
    evalPrefix qs φ₁ = evalPrefix qs φ₂ := by
  induction qs generalizing φ₁ φ₂ with
  | nil => simp [h]
  | cons q rest ih =>
      rcases q with ⟨quant, xs, c⟩
      have hstep : ∀ b : BitString xs.length,
          evalPrefix rest (φ₁.restrictList (xs.zip (List.ofFn b))) =
            evalPrefix rest (φ₂.restrictList (xs.zip (List.ofFn b))) := by
        intro b
        refine ih fun σ ↦ ?_
        rw [CNF.eval_restrictList, CNF.eval_restrictList, h]
      cases quant with
      | ex =>
          simp only [evalPrefix_cons_ex]
          have hsum :
              ∑ b ∈ (AnnotatedQuantifier.mk .ex xs c).accountedBitVectors,
                evalPrefix rest (φ₁.restrictList (xs.zip (List.ofFn b))) =
              ∑ b ∈ (AnnotatedQuantifier.mk .ex xs c).accountedBitVectors,
                evalPrefix rest (φ₂.restrictList (xs.zip (List.ofFn b))) :=
            Finset.sum_congr rfl fun b _ ↦ hstep b
          rw [hsum]
      | all =>
          simp only [evalPrefix_cons_all]
          exact Finset.prod_congr rfl fun b _ ↦ hstep b

/-- Embedding a standard PCNF QBF via size-1 unrestricted bit-vector quantifiers preserves the
exact `{0, 1}` semantics `ν` (`main.tex:295-298`). -/
theorem eval_ofPCNF (Φ : PCNF V) : (ofPCNF Φ).eval = Φ.eval := by
  rcases Φ with ⟨qs, φ⟩
  rw [eval_eq_evalPrefix, PCNF.eval_eq_evalPrefix, qprefix_ofPCNF, matrix_ofPCNF]
  induction qs generalizing φ with
  | nil => simp
  | cons hd rest ih =>
      rcases hd with ⟨quant, x⟩
      have hb0 : ∀ (b : BitString 1), List.ofFn b = [b 0] := fun b ↦ by
        simp [List.ofFn_succ]
      have hrestrict : ∀ (b : BitString 1),
          φ.restrictList ([x].zip (List.ofFn b)) = φ.restrict x (b 0) := fun b ↦ by
        rw [hb0, List.zip_cons_cons, List.zip_nil_left, CNF.restrictList_cons,
          CNF.restrictList_nil]
      cases quant with
      | all =>
          simp only [List.map_cons, PCNF.evalPrefix_cons_all]
          have hiff :
              evalPrefix (⟨.all, [x], .top⟩ :: rest.map (fun p ↦ ⟨p.1, [p.2], .top⟩)) φ = 1 ↔
              PCNF.evalPrefix rest (φ.restrict x false) *
                PCNF.evalPrefix rest (φ.restrict x true) = 1 := by
            rw [evalPrefix_cons_all_eq_one_iff, mul_eq_one]
            constructor
            · intro h
              have hf := h (fun _ ↦ false) (by simp)
              have ht := h (fun _ ↦ true) (by simp)
              rw [hrestrict, ih] at hf ht
              exact ⟨hf, ht⟩
            · rintro ⟨hf, ht⟩ b _
              rw [hrestrict, ih]
              cases b 0 <;> simp [hf, ht]
          have h01l := evalPrefix_eq_zero_or_one
            (⟨.all, [x], .top⟩ :: rest.map (fun p ↦ ⟨p.1, [p.2], .top⟩)) φ
          have h01f := PCNF.evalPrefix_eq_zero_or_one rest (φ.restrict x false)
          have h01t := PCNF.evalPrefix_eq_zero_or_one rest (φ.restrict x true)
          rcases h01l with hl | hl <;> rcases h01f with hf | hf <;> rcases h01t with ht | ht <;>
            simp [hl, hf, ht] at hiff ⊢
      | ex =>
          simp only [List.map_cons, PCNF.evalPrefix_cons_ex]
          have h01f := PCNF.evalPrefix_eq_zero_or_one rest (φ.restrict x false)
          have h01t := PCNF.evalPrefix_eq_zero_or_one rest (φ.restrict x true)
          have hiff :
              evalPrefix (⟨.ex, [x], .top⟩ :: rest.map (fun p ↦ ⟨p.1, [p.2], .top⟩)) φ = 1 ↔
              (if 1 ≤ PCNF.evalPrefix rest (φ.restrict x false) +
                  PCNF.evalPrefix rest (φ.restrict x true)
              then 1 else 0) = 1 := by
            rw [evalPrefix_cons_ex_eq_one_iff]
            constructor
            · rintro ⟨b, _, hb⟩
              rw [hrestrict, ih] at hb
              cases hbv : b 0 <;> rw [hbv] at hb <;> simp [hb]
            · intro h
              have hge : 1 ≤ PCNF.evalPrefix rest (φ.restrict x false) +
                  PCNF.evalPrefix rest (φ.restrict x true) := by
                by_contra hlt
                simp [hlt] at h
              rcases h01f with hf | hf <;> rcases h01t with ht | ht
              · omega
              · refine ⟨fun _ ↦ true, by simp, ?_⟩
                rw [hrestrict, ih]
                exact ht
              · refine ⟨fun _ ↦ false, by simp, ?_⟩
                rw [hrestrict, ih]
                exact hf
              · refine ⟨fun _ ↦ false, by simp, ?_⟩
                rw [hrestrict, ih]
                exact hf
          rcases evalPrefix_eq_zero_or_one
              (⟨.ex, [x], .top⟩ :: rest.map (fun p ↦ ⟨p.1, [p.2], .top⟩)) φ with hl | hl
          · by_cases hr : 1 ≤ PCNF.evalPrefix rest (φ.restrict x false) +
                PCNF.evalPrefix rest (φ.restrict x true)
            · exfalso
              have := hiff.mpr (by simp [hr])
              omega
            · simp [hl, hr]
          · by_cases hr : 1 ≤ PCNF.evalPrefix rest (φ.restrict x false) +
                PCNF.evalPrefix rest (φ.restrict x true)
            · simp [hl, hr]
            · exfalso
              have := hiff.mp hl
              simp [hr] at this

/-- Free variables of `toQBFPrefix qs ψ` are those of `ψ` minus the variables bound by `qs`. -/
theorem freeVars_toQBFPrefix (qs : List (AnnotatedQuantifier V)) (ψ : QBF V) :
    (toQBFPrefix qs ψ).freeVars = ψ.freeVars \ (qs.flatMap AnnotatedQuantifier.vars).toFinset := by
  induction qs with
  | nil => simp
  | cons q rest ih =>
      rcases q with ⟨quant, xs, c⟩
      cases quant <;>
        · simp only [toQBFPrefix_cons_all, toQBFPrefix_cons_ex, QBF.freeVars_alls,
            QBF.freeVars_exs, ih, List.flatMap_cons, List.toFinset_append]
          ext v
          simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
          tauto

/-- Every well-formed `IntSplitQBF` embeds to a closed `Cslib.Logic.PL.QBF`. -/
theorem closed_toQBF {Φ : IntSplitQBF V} (hΦ : Φ.WellFormed) : Φ.toQBF.Closed := by
  rw [wellFormed_iff] at hΦ
  rcases hΦ with ⟨_, _, hclosed⟩
  rw [QBF.Closed, toQBF_eq, freeVars_toQBFPrefix]
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  simp only [Finset.mem_sdiff, QBF.mem_freeVars_ofCNF, List.mem_toFinset] at hv
  exact hv.2 (by simpa [boundVars_eq] using hclosed v hv.1)

private theorem evalPrefix_strip_eq_one_iff_qbf_aux (qs : List (AnnotatedQuantifier V)) :
    (qs.flatMap AnnotatedQuantifier.vars).Nodup → ∀ (ψ φ : CNF V) (σ : V → Bool),
      (∀ τ : V → Bool,
        ψ.eval τ = φ.eval (fun v ↦ if v ∈ qs.flatMap AnnotatedQuantifier.vars then τ v else σ v)) →
      (evalPrefix (qs.map AnnotatedQuantifier.stripConstraint) ψ = 1 ↔
        (toQBFPrefix qs (QBF.ofCNF φ)).eval σ = true) := by
  induction qs with
  | nil =>
      intro _ ψ φ σ hinv
      simp only [List.map_nil, evalPrefix_nil, toQBFPrefix_nil, QBF.eval_ofCNF]
      have h0 := hinv (fun _ ↦ false)
      simp only [List.flatMap_nil, List.not_mem_nil, ↓reduceIte] at h0
      rw [h0]
      cases φ.eval σ <;> simp
  | cons q rest ih =>
      intro hnd ψ φ σ hinv
      rcases q with ⟨quant, xs, c⟩
      simp only [List.flatMap_cons, List.nodup_append] at hnd
      rcases hnd with ⟨hndxs, hndrest, hdisj⟩
      have hstep : ∀ (b : BitString xs.length),
          evalPrefix (rest.map AnnotatedQuantifier.stripConstraint)
            (ψ.restrictList (xs.zip (List.ofFn b))) = 1 ↔
          (toQBFPrefix rest (QBF.ofCNF φ)).eval (QBF.updates σ xs (List.ofFn b)) = true := by
        intro b
        have hlen : (List.ofFn b).length = xs.length := List.length_ofFn
        have hupd : CNF.applyAssignList (xs.zip (List.ofFn b)) σ =
            QBF.updates σ xs (List.ofFn b) :=
          applyAssignList_zip_eq_updates hndxs hlen σ
        rw [← hupd]
        refine ih hndrest (ψ.restrictList (xs.zip (List.ofFn b))) φ
          (CNF.applyAssignList (xs.zip (List.ofFn b)) σ) ?_
        intro τ
        rw [CNF.eval_restrictList, hinv]
        congr 1
        ext v
        by_cases hvx : v ∈ xs
        · have hvnot : v ∉ rest.flatMap AnnotatedQuantifier.vars :=
            fun hmem ↦ hdisj v hvx v hmem rfl
          simp only [List.flatMap_cons, List.mem_append, hvx, true_or, ↓reduceIte, hvnot]
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvx
          have hzip : (xs[i], (List.ofFn b)[i]'(by omega)) ∈ xs.zip (List.ofFn b) := by
            rw [List.mem_iff_getElem]
            exact ⟨i, by simp [hlen, hi], by simp⟩
          have hfst : ((xs.zip (List.ofFn b)).map Prod.fst).Nodup := by
            rwa [List.map_fst_zip (by omega)]
          rw [CNF.applyAssignList_eq_of_nodup hfst τ hzip,
            CNF.applyAssignList_eq_of_nodup hfst σ hzip]
        · have hnotfst : v ∉ (xs.zip (List.ofFn b)).map Prod.fst := by
            rwa [List.map_fst_zip (by omega)]
          simp only [List.flatMap_cons, List.mem_append, hvx, false_or]
          by_cases hvr : v ∈ rest.flatMap AnnotatedQuantifier.vars
          · simp only [hvr, ↓reduceIte]
            exact applyAssignList_of_notMem hnotfst τ
          · simp only [hvr, ↓reduceIte]
            exact (applyAssignList_of_notMem hnotfst σ).symm
      cases quant with
      | ex =>
          simp only [List.map_cons, AnnotatedQuantifier.stripConstraint_mk, toQBFPrefix_cons_ex]
          rw [evalPrefix_cons_ex_eq_one_iff, QBF.eval_exs_iff_word]
          constructor
          · rintro ⟨b, _, hb⟩
            exact ⟨List.ofFn b, List.length_ofFn, (hstep b).mp hb⟩
          · rintro ⟨w, hlen, hw⟩
            refine ⟨fun i : Fin xs.length ↦ w[i.val]'(by omega), by simp, ?_⟩
            have hw' : List.ofFn (fun i : Fin xs.length ↦ w[i.val]'(by omega)) = w := by
              apply List.ext_getElem
              · simp [hlen]
              · intro i h₁ h₂
                simp
            rw [hstep, hw']
            exact hw
      | all =>
          simp only [List.map_cons, AnnotatedQuantifier.stripConstraint_mk, toQBFPrefix_cons_all]
          rw [evalPrefix_cons_all_eq_one_iff, QBF.eval_alls_iff_word]
          constructor
          · intro h w hlen
            have hw' : List.ofFn (fun i : Fin xs.length ↦ w[i.val]'(by omega)) = w := by
              apply List.ext_getElem
              · simp [hlen]
              · intro i h₁ h₂
                simp
            rw [← hw']
            exact (hstep (fun i : Fin xs.length ↦ w[i.val]'(by omega))).mp
              (h (fun i : Fin xs.length ↦ w[i.val]'(by omega)) (by simp))
          · intro h b _
            exact (hstep b).mpr (h (List.ofFn b) List.length_ofFn)

/-- For any well-formed `IntSplitQBF`, stripping all int-split constraints yields the exact same
truth value as `Cslib.Logic.PL.QBF.eval` on the underlying PCNF QBF under every assignment `σ`
(`main.tex:306-350`). -/
theorem eval_stripConstraints_eq_one_iff_toQBF {Φ : IntSplitQBF V} (hΦ : Φ.WellFormed)
    (σ : V → Bool) :
    Φ.stripConstraints.eval = 1 ↔ Φ.toQBF.eval σ = true := by
  rw [wellFormed_iff] at hΦ
  rcases hΦ with ⟨_, hnd, hclosed⟩
  rw [eval_eq_evalPrefix, qprefix_stripConstraints, matrix_stripConstraints, toQBF_eq]
  refine evalPrefix_strip_eq_one_iff_qbf_aux Φ.qprefix
    (by simpa [boundVars_eq] using hnd) Φ.matrix Φ.matrix σ ?_
  intro τ
  refine CNF.eval_congr fun v hv ↦ ?_
  have hmem : v ∈ Φ.qprefix.flatMap AnnotatedQuantifier.vars := by
    simpa [boundVars_eq] using hclosed v hv
  simp [hmem]

/-- Under Assumption 1 (`CorrectIntSplits`), a well-formed QBF with int-splits evaluates to `1`
iff its underlying `Cslib.Logic.PL.QBF` evaluates to `true` (`main.tex:343-350`). -/
theorem eval_eq_one_iff_toQBF_of_correct {Φ : IntSplitQBF V} (hΦ : Φ.WellFormed)
    (hcorr : Φ.CorrectIntSplits) (σ : V → Bool) :
    Φ.eval = 1 ↔ Φ.toQBF.eval σ = true := by
  rw [correctIntSplits_iff] at hcorr
  rw [hcorr]
  exact eval_stripConstraints_eq_one_iff_toQBF hΦ σ

/-! ### Assumption 1 (Correctness of Int-Splits): Monotonicity, Criteria & Witnesses -/

/-- Stripping all constraints trivially satisfies Assumption 1 (`CorrectIntSplits`). -/
theorem correctIntSplits_stripConstraints (Φ : IntSplitQBF V) :
    Φ.stripConstraints.CorrectIntSplits := by
  rw [correctIntSplits_iff]
  have hidem : Φ.stripConstraints.stripConstraints = Φ.stripConstraints := by
    ext : 1
    · simp
    · simp
  rw [hidem]

/-- Every standard PCNF QBF embedded via `ofPCNF` satisfies Assumption 1 (`CorrectIntSplits`). -/
theorem correctIntSplits_ofPCNF (Φ : PCNF V) : (ofPCNF Φ).CorrectIntSplits := by
  rw [correctIntSplits_iff]
  have hstrip : (ofPCNF Φ).stripConstraints = ofPCNF Φ := by
    ext : 1
    · simp
    · simp
  rw [hstrip]

/-- Restricting an existential quantifier can only decrease or preserve the truth value `ν`. -/
theorem evalPrefix_cons_ex_le_top (xs : List V) (c : IntSplitConstraint)
    (rest : List (AnnotatedQuantifier V)) (φ : CNF V) :
    evalPrefix (⟨.ex, xs, c⟩ :: rest) φ ≤ evalPrefix (⟨.ex, xs, .top⟩ :: rest) φ := by
  rcases evalPrefix_eq_zero_or_one (⟨.ex, xs, c⟩ :: rest) φ with h0 | h1
  · omega
  · rw [h1]
    have h1' : evalPrefix (⟨.ex, xs, .top⟩ :: rest) φ = 1 := by
      rw [evalPrefix_cons_ex_eq_one_iff] at h1 ⊢
      rcases h1 with ⟨b, _, hb⟩
      exact ⟨b, by simp, hb⟩
    omega

/-- Restricting a universal quantifier can only increase or preserve the truth value `ν`. -/
theorem evalPrefix_cons_all_top_le (xs : List V) (c : IntSplitConstraint)
    (rest : List (AnnotatedQuantifier V)) (φ : CNF V) :
    evalPrefix (⟨.all, xs, .top⟩ :: rest) φ ≤ evalPrefix (⟨.all, xs, c⟩ :: rest) φ := by
  rcases evalPrefix_eq_zero_or_one (⟨.all, xs, .top⟩ :: rest) φ with h0 | h1
  · omega
  · rw [h1]
    have h1' : evalPrefix (⟨.all, xs, c⟩ :: rest) φ = 1 := by
      rw [evalPrefix_cons_all_eq_one_iff] at h1 ⊢
      intro b _
      exact h1 b (by simp)
    omega

/-- Inductive irrelevance criterion: at each quantifier `Q(x⃗)_c`, every unaccounted assignment
makes the unconstrained inner QBF evaluate to `0` (for `∃`) or `1` (for `∀`), and the criterion
holds recursively on all accounted assignments (`main.tex:337-340, 824-829`). -/
def UnaccountedIrrelevant : List (AnnotatedQuantifier V) → CNF V → Prop
  | [], _ => True
  | q :: rest, φ =>
      (match q.quant with
      | .ex =>
          ∀ b ∈ q.unaccountedBitVectors,
            evalPrefix (rest.map AnnotatedQuantifier.stripConstraint)
              (φ.restrictList (q.vars.zip (List.ofFn b))) = 0
      | .all =>
          ∀ b ∈ q.unaccountedBitVectors,
            evalPrefix (rest.map AnnotatedQuantifier.stripConstraint)
              (φ.restrictList (q.vars.zip (List.ofFn b))) = 1) ∧
      ∀ b ∈ q.accountedBitVectors,
        UnaccountedIrrelevant rest (φ.restrictList (q.vars.zip (List.ofFn b)))

/-- Sufficient condition for Assumption 1 (`CorrectIntSplits`): if every unaccounted expansion
cannot affect the quantifier outcome (false under `∃`, true under `∀`), then the int-splits
preserve the unconstrained QBF semantics (`main.tex:337-350, 824-829`). -/
theorem correctIntSplits_of_unaccounted_irrelevant (qs : List (AnnotatedQuantifier V))
    (φ : CNF V) (hirr : UnaccountedIrrelevant qs φ) :
    (IntSplitQBF.mk qs φ).CorrectIntSplits := by
  rw [correctIntSplits_iff, eval_eq_evalPrefix, eval_eq_evalPrefix, qprefix_stripConstraints,
    matrix_stripConstraints]
  induction qs generalizing φ with
  | nil => simp
  | cons q rest ih =>
      rcases q with ⟨quant, xs, c⟩
      rcases hirr with ⟨hunacc, hacc⟩
      dsimp only at hunacc hacc
      apply evalPrefix_eq_of_iff
      cases quant with
      | ex =>
          simp only [List.map_cons, AnnotatedQuantifier.stripConstraint_mk]
          rw [evalPrefix_cons_ex_eq_one_iff, evalPrefix_cons_ex_eq_one_iff]
          constructor
          · rintro ⟨b, hb, hval⟩
            refine ⟨b, by simp, ?_⟩
            rw [← ih _ (hacc b hb)]
            exact hval
          · rintro ⟨b, _, hval⟩
            by_cases hb : b ∈ (AnnotatedQuantifier.mk .ex xs c).accountedBitVectors
            · refine ⟨b, hb, ?_⟩
              rw [ih _ (hacc b hb)]
              exact hval
            · exfalso
              have hbu : b ∈ (AnnotatedQuantifier.mk .ex xs c).unaccountedBitVectors := by
                rw [AnnotatedQuantifier.mem_accountedBitVectors] at hb
                rw [AnnotatedQuantifier.mem_unaccountedBitVectors]
                cases hsat : c.sat (List.ofFn b) <;> simp [hsat] at hb ⊢
              have h0 := hunacc b hbu
              omega
      | all =>
          simp only [List.map_cons, AnnotatedQuantifier.stripConstraint_mk]
          rw [evalPrefix_cons_all_eq_one_iff, evalPrefix_cons_all_eq_one_iff]
          constructor
          · intro h b _
            by_cases hb : b ∈ (AnnotatedQuantifier.mk .all xs c).accountedBitVectors
            · rw [← ih _ (hacc b hb)]
              exact h b hb
            · have hbu : b ∈ (AnnotatedQuantifier.mk .all xs c).unaccountedBitVectors := by
                rw [AnnotatedQuantifier.mem_accountedBitVectors] at hb
                rw [AnnotatedQuantifier.mem_unaccountedBitVectors]
                cases hsat : c.sat (List.ofFn b) <;> simp [hsat] at hb ⊢
              exact hunacc b hbu
          · intro h b hb
            rw [ih _ (hacc b hb)]
            exact h b (by simp)

/-- Witness demonstrating that an incorrect existential int-split can change QBF semantics from
true (`1`) to false (`0`) (`main.tex:336-337`). Specifically, `∃(x₀, x₁)_{<3}. (x₀ ∧ x₁)` is
false (`0`), while the unconstrained formula `∃(x₀, x₁)_⊤. (x₀ ∧ x₁)` is true (`1`). -/
theorem exists_incorrect_ex_intSplit :
    ∃ Φ : IntSplitQBF ℕ,
      Φ.WellFormed ∧ Φ.NonemptyAccounted ∧ Φ.eval = 0 ∧ Φ.stripConstraints.eval = 1 ∧
        ¬ Φ.CorrectIntSplits := by
  let q : AnnotatedQuantifier ℕ := ⟨.ex, [0, 1], .lt 3⟩
  let φ : CNF ℕ := [[(0, true)], [(1, true)]]
  let Φ : IntSplitQBF ℕ := ⟨[q], φ⟩
  have hwf : Φ.WellFormed := by
    rw [wellFormed_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro q' hq'
      simp only [Φ, List.mem_singleton] at hq'
      subst hq'
      simp [q]
    · simp [Φ, boundVars_eq, q]
    · intro v hv
      simp only [Φ, φ, boundVars_eq, q, CNF.mem_vars, List.mem_cons, List.not_mem_nil, or_false]
        at hv ⊢
      rcases hv with ⟨c, rfl | rfl, b, hb⟩ <;> simp at hb <;> simp [hb.1]
  have hne : Φ.NonemptyAccounted := by
    rw [nonemptyAccounted_iff]
    intro q' hq'
    simp only [Φ, List.mem_singleton] at hq'
    subst hq'
    exact AnnotatedQuantifier.aeCount_pos_lt .ex [0, 1] 3
  have heval0 : Φ.eval = 0 := by
    rcases eval_eq_zero_or_one Φ with h0 | h1
    · exact h0
    · exfalso
      rw [eval_eq_evalPrefix] at h1
      simp only [Φ, q] at h1
      rw [evalPrefix_cons_ex_eq_one_iff] at h1
      rcases h1 with ⟨b, hb, hval⟩
      rw [AnnotatedQuantifier.mem_accountedBitVectors] at hb
      simp only [IntSplitConstraint.sat_lt, decide_eq_true_eq] at hb
      simp only [PNat.val_ofNat] at hb
      simp only [evalPrefix_nil, ite_eq_left_iff, zero_ne_one, imp_false,
        Bool.not_eq_true] at hval
      have htrue : (φ.restrictList ([0, 1].zip (List.ofFn b))).eval (fun _ ↦ false) = true := by
        cases hc : (φ.restrictList ([0, 1].zip (List.ofFn b))).eval (fun _ ↦ false)
        · exact absurd hc hval
        · rfl
      rw [CNF.eval_restrictList] at htrue
      simp only [φ, CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true,
        Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk, beq_iff_eq] at htrue
      have hfst : (([0, 1].zip (List.ofFn b)).map Prod.fst).Nodup := by
        rw [List.map_fst_zip (by simp)]
        decide
      have h0eq : b 0 = true := by
        have hmem : (0, b 0) ∈ [0, 1].zip (List.ofFn b) := by simp [List.ofFn_succ]
        have := CNF.applyAssignList_eq_of_nodup hfst (fun _ ↦ false) hmem
        simpa [this] using htrue.1
      have h1eq : b 1 = true := by
        have hmem : (1, b 1) ∈ [0, 1].zip (List.ofFn b) := by simp [List.ofFn_succ]
        have := CNF.applyAssignList_eq_of_nodup hfst (fun _ ↦ false) hmem
        simpa [this] using htrue.2
      have hlist : List.ofFn b = [true, true] := by
        simp [List.ofFn_succ, h0eq, h1eq]
      rw [hlist] at hb
      have hv3 : binaryValue [true, true] = 3 := by decide
      omega
  have hstrip1 : Φ.stripConstraints.eval = 1 := by
    rw [eval_stripConstraints_eq_one_iff_toQBF hwf (fun _ ↦ true)]
    simp only [Φ, q, φ, toQBF_eq, toQBFPrefix_cons_ex, toQBFPrefix_nil, QBF.eval_exs_eq_true_iff]
    exact ⟨fun _ ↦ true, fun _ _ ↦ rfl, by decide⟩
  exact ⟨Φ, hwf, hne, heval0, hstrip1, by rw [correctIntSplits_iff]; omega⟩

/-- Witness demonstrating that an incorrect universal int-split can change QBF semantics from
false (`0`) to true (`1`) (`main.tex:336-337`). Specifically, `∀(x₀, x₁)_{<3}. (¬x₀ ∨ ¬x₁)` is
true (`1`), while the unconstrained formula `∀(x₀, x₁)_⊤. (¬x₀ ∨ ¬x₁)` is false (`0`). -/
theorem exists_incorrect_all_intSplit :
    ∃ Φ : IntSplitQBF ℕ,
      Φ.WellFormed ∧ Φ.NonemptyAccounted ∧ Φ.eval = 1 ∧ Φ.stripConstraints.eval = 0 ∧
        ¬ Φ.CorrectIntSplits := by
  let q : AnnotatedQuantifier ℕ := ⟨.all, [0, 1], .lt 3⟩
  let φ : CNF ℕ := [[(0, false), (1, false)]]
  let Φ : IntSplitQBF ℕ := ⟨[q], φ⟩
  have hwf : Φ.WellFormed := by
    rw [wellFormed_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro q' hq'
      simp only [Φ, List.mem_singleton] at hq'
      subst hq'
      simp [q]
    · simp [Φ, boundVars_eq, q]
    · intro v hv
      simp only [Φ, φ, boundVars_eq, q, CNF.mem_vars, List.mem_cons, List.not_mem_nil, or_false]
        at hv ⊢
      rcases hv with ⟨c, rfl, b, hb⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
      rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  have hne : Φ.NonemptyAccounted := by
    rw [nonemptyAccounted_iff]
    intro q' hq'
    simp only [Φ, List.mem_singleton] at hq'
    subst hq'
    exact AnnotatedQuantifier.aeCount_pos_lt .all [0, 1] 3
  have heval1 : Φ.eval = 1 := by
    rw [eval_eq_evalPrefix]
    simp only [Φ, q]
    rw [evalPrefix_cons_all_eq_one_iff]
    intro b hb
    rw [AnnotatedQuantifier.mem_accountedBitVectors] at hb
    simp only [IntSplitConstraint.sat_lt, decide_eq_true_eq] at hb
    simp only [PNat.val_ofNat] at hb
    rw [evalPrefix_nil]
    have htrue : (φ.restrictList ([0, 1].zip (List.ofFn b))).eval (fun _ ↦ false) = true := by
      rw [CNF.eval_restrictList]
      simp only [φ, CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_cons, Clause.eval_nil,
        Bool.or_false, Literal.eval_mk, Bool.or_eq_true, beq_iff_eq]
      have hfst : (([0, 1].zip (List.ofFn b)).map Prod.fst).Nodup := by
        rw [List.map_fst_zip (by simp)]
        decide
      have hmem0 : (0, b 0) ∈ [0, 1].zip (List.ofFn b) := by simp [List.ofFn_succ]
      have hmem1 : (1, b 1) ∈ [0, 1].zip (List.ofFn b) := by simp [List.ofFn_succ]
      have h0eq : CNF.applyAssignList ([0, 1].zip (List.ofFn b)) (fun _ ↦ false) 0 = b 0 :=
        CNF.applyAssignList_eq_of_nodup hfst (fun _ ↦ false) hmem0
      have h1eq : CNF.applyAssignList ([0, 1].zip (List.ofFn b)) (fun _ ↦ false) 1 = b 1 :=
        CNF.applyAssignList_eq_of_nodup hfst (fun _ ↦ false) hmem1
      rw [h0eq, h1eq]
      cases h0 : b 0 <;> cases h1 : b 1
      · left; rfl
      · left; rfl
      · right; rfl
      · exfalso
        have hlist : List.ofFn b = [true, true] := by simp [List.ofFn_succ, h0, h1]
        rw [hlist] at hb
        have hv3 : binaryValue [true, true] = 3 := by decide
        omega
    rw [htrue]
    rfl
  have hstrip0 : Φ.stripConstraints.eval = 0 := by
    rcases eval_eq_zero_or_one Φ.stripConstraints with h0 | h1
    · exact h0
    · exfalso
      rw [eval_stripConstraints_eq_one_iff_toQBF hwf (fun _ ↦ true)] at h1
      simp only [Φ, q, φ, toQBF_eq, toQBFPrefix_cons_all, toQBFPrefix_nil,
        QBF.eval_alls_eq_true_iff] at h1
      have hbad := h1 (fun _ ↦ true) (fun _ _ ↦ rfl)
      simp [QBF.eval_ofCNF] at hbad
  exact ⟨Φ, hwf, hne, heval1, hstrip0, by rw [correctIntSplits_iff]; omega⟩

end IntSplitQBF

/-! ### Worked Examples from Sections 2 and 3 (`main.tex:246-251, 303-304, 355-374, 403-469`) -/

/-- Section 2 example `φ₁ = ∀x ∃y. ((x ∨ y) ∧ (¬x ∨ ¬y))` (`main.tex:246-248`), with variable
`0` for `x` and `1` for `y`. -/
def exampleSec2Phi1 : PCNF ℕ :=
  ⟨[(.all, 0), (.ex, 1)], [[(0, true), (1, true)], [(0, false), (1, false)]]⟩

/-- Section 2 example `φ₂ = ∃y ∀x. ((x ∨ y) ∧ (¬x ∨ ¬y))` (`main.tex:249-250`). -/
def exampleSec2Phi2 : PCNF ℕ :=
  ⟨[(.ex, 1), (.all, 0)], [[(0, true), (1, true)], [(0, false), (1, false)]]⟩

/-- `φ₁ = ∀x ∃y. ((x ∨ y) ∧ (¬x ∨ ¬y))` is closed and evaluates to `1` (true)
(`main.tex:246-248`). -/
theorem exampleSec2Phi1_eval : exampleSec2Phi1.Closed ∧ exampleSec2Phi1.eval = 1 := by
  refine ⟨?_, ?_⟩
  · rw [PCNF.closed_iff]
    intro v hv
    simp only [exampleSec2Phi1, PCNF.boundVars_eq, CNF.mem_vars, List.mem_cons, List.not_mem_nil,
      or_false] at hv ⊢
    rcases hv with ⟨c, rfl | rfl, b, hb⟩ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb <;>
      rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  · simp only [exampleSec2Phi1, PCNF.eval_eq_evalPrefix, PCNF.evalPrefix_cons_all,
      PCNF.evalPrefix_cons_ex, PCNF.evalPrefix_nil]
    decide

/-- `φ₂ = ∃y ∀x. ((x ∨ y) ∧ (¬x ∨ ¬y))` is closed and evaluates to `0` (false)
(`main.tex:249-250`). -/
theorem exampleSec2Phi2_eval : exampleSec2Phi2.Closed ∧ exampleSec2Phi2.eval = 0 := by
  refine ⟨?_, ?_⟩
  · rw [PCNF.closed_iff]
    intro v hv
    simp only [exampleSec2Phi2, PCNF.boundVars_eq, CNF.mem_vars, List.mem_cons, List.not_mem_nil,
      or_false] at hv ⊢
    rcases hv with ⟨c, rfl | rfl, b, hb⟩ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb <;>
      rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  · simp only [exampleSec2Phi2, PCNF.eval_eq_evalPrefix, PCNF.evalPrefix_cons_all,
      PCNF.evalPrefix_cons_ex, PCNF.evalPrefix_nil]
    decide

/-- Section 3 syntax example prefix
`∃(x₁,x₂)_{<3} ∃(y₁,y₂,y₃)_{={101,111}} ∀(z₁,z₂)_{>2} ∀a ∃b` (`main.tex:303-304`). -/
def exampleSec3Prefix : List (AnnotatedQuantifier ℕ) :=
  [ ⟨.ex, [0, 1], .lt 3⟩,
    ⟨.ex, [2, 3, 4], .eqSet {[true, false, true], [true, true, true]}⟩,
    ⟨.all, [5, 6], .gt 2⟩,
    ⟨.all, [7], .top⟩,
    ⟨.ex, [8], .top⟩ ]

/-- Accounted/unaccounted counts and syntactic well-formedness for the Section 3 syntax example
(`main.tex:303-304`): AE counts `[3, 2, 1, 2, 2]` and UE counts `[1, 6, 3, 0, 0]`. -/
theorem exampleSec3Prefix_counts :
    exampleSec3Prefix.map AnnotatedQuantifier.aeCount = [3, 2, 1, 2, 2] ∧
    exampleSec3Prefix.map AnnotatedQuantifier.ueCount = [1, 6, 3, 0, 0] ∧
    (IntSplitQBF.mk exampleSec3Prefix []).WellFormed ∧
    (IntSplitQBF.mk exampleSec3Prefix []).NonemptyAccounted := by
  have h0ae : (AnnotatedQuantifier.mk (V := ℕ) .ex [0, 1] (.lt 3)).aeCount = 3 := by
    rw [AnnotatedQuantifier.aeCount_lt]; decide
  have h1ae : (AnnotatedQuantifier.mk (V := ℕ) .ex [2, 3, 4]
      (.eqSet {[true, false, true], [true, true, true]})).aeCount = 2 := by
    rw [AnnotatedQuantifier.aeCount_eqSet]; decide
  have h2ae : (AnnotatedQuantifier.mk (V := ℕ) .all [5, 6] (.gt 2)).aeCount = 1 := by
    rw [AnnotatedQuantifier.aeCount_gt]; decide
  have h3ae : (AnnotatedQuantifier.mk (V := ℕ) .all [7] .top).aeCount = 2 := by
    rw [AnnotatedQuantifier.aeCount_top]; decide
  have h4ae : (AnnotatedQuantifier.mk (V := ℕ) .ex [8] .top).aeCount = 2 := by
    rw [AnnotatedQuantifier.aeCount_top]; decide
  have hae : exampleSec3Prefix.map AnnotatedQuantifier.aeCount = [3, 2, 1, 2, 2] := by
    simp [exampleSec3Prefix, h0ae, h1ae, h2ae, h3ae, h4ae]
  have hue : exampleSec3Prefix.map AnnotatedQuantifier.ueCount = [1, 6, 3, 0, 0] := by
    simp only [exampleSec3Prefix, List.map_cons, List.map_nil, AnnotatedQuantifier.ueCount_eq_sub,
      h0ae, h1ae, h2ae, h3ae, h4ae]
    decide
  refine ⟨hae, hue, ?_, ?_⟩
  · rw [IntSplitQBF.wellFormed_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      simp only [exampleSec3Prefix, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide
    · simp only [IntSplitQBF.boundVars_eq, exampleSec3Prefix]
      decide
    · intro v hv
      simp [CNF.vars] at hv
  · rw [IntSplitQBF.nonemptyAccounted_iff]
    intro q hq
    simp only [exampleSec3Prefix, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> omega

/-- Figure 1 example (`main.tex:355-360, 372-374, 403-469`): for
`∀ x⃗_{<3} ∃ y⃗_{<3}` with `|x⃗| = |y⃗| = 2`, each quantifier has `3` AEs and `1` UE, yielding
`9` accounted branches and `7` non-expanded UEs out of `16` total branches (`7 / 16`). -/
theorem exampleFig1_counts :
    let qx : AnnotatedQuantifier ℕ := ⟨.all, [0, 1], .lt 3⟩
    let qy : AnnotatedQuantifier ℕ := ⟨.ex, [2, 3], .lt 3⟩
    qx.aeCount = 3 ∧ qx.ueCount = 1 ∧
    qy.aeCount = 3 ∧ qy.ueCount = 1 ∧
    2 ^ (qx.width + qy.width) = 16 ∧
    qx.aeCount * qy.aeCount = 9 ∧
    2 ^ (qx.width + qy.width) - qx.aeCount * qy.aeCount = 7 := by
  dsimp only
  have hx : (AnnotatedQuantifier.mk (V := ℕ) .all [0, 1] (.lt 3)).aeCount = 3 := by
    rw [AnnotatedQuantifier.aeCount_lt]; decide
  have hy : (AnnotatedQuantifier.mk (V := ℕ) .ex [2, 3] (.lt 3)).aeCount = 3 := by
    rw [AnnotatedQuantifier.aeCount_lt]; decide
  have hxu : (AnnotatedQuantifier.mk (V := ℕ) .all [0, 1] (.lt 3)).ueCount = 1 := by
    rw [AnnotatedQuantifier.ueCount_eq_sub, hx]; decide
  have hyu : (AnnotatedQuantifier.mk (V := ℕ) .ex [2, 3] (.lt 3)).ueCount = 1 := by
    rw [AnnotatedQuantifier.ueCount_eq_sub, hy]; decide
  refine ⟨hx, hxu, hy, hyu, ?_, ?_, ?_⟩
  · simp [AnnotatedQuantifier.width_eq]
  · rw [hx, hy]
  · simp [AnnotatedQuantifier.width_eq, hx, hy]

end Papers.arxiv_2304_08308
