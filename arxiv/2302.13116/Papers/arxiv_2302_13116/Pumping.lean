module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Göller, Nathan Grosshans, "The
   $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages", arXiv:2302.13116,
   https://arxiv.org/abs/2302.13116, DOI: https://doi.org/10.46298/lmcs-22(3:5)2026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2302_13116.ExtRecognition
public import Papers.arxiv_2302_13116.FiniteMonoids
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pumping Lemma for Ext-Algebras and Synchronicity Definitions

This module formalizes Section 4.1 (`lem:Ext_pumping`) and the core reachability and
(weak) length-synchronicity definitions of Section 4.2 of *"The $\mathsf{AC}^0$-Complexity Of
Visibly Pushdown Languages"* (Göller & Grosshans, `arXiv:2302.13116`).

## Main definitions

* `extPumpingConst`: explicit pumping constant $3^{|R| + 1}$ for a finite $\mathrm{Ext}$-algebra
* `IsReachableR`, `IsReachableO`: $F$-reachability in an $\mathrm{Ext}$-algebra
* `preimageCtx` ($\mathcal{R}_e$), `stabCtx` ($\mathcal{U}_e$)
* `IsWeaklyLengthSynchronousHom`, `IsWeaklyLengthSynchronousVPL`
* `IsLengthSynchronousHom`, `IsLengthSynchronousVPL`

## Main results

* `wellMatched_pumping`, `ext_pumping_left`, `ext_pumping_right`: Lemma `lem:Ext_pumping`
-/

public section

namespace Papers.arxiv_2302_13116

/-! ### Non-redundant parse trees and direct Pumping Lemma (`lem:Ext_pumping`) -/

/-- Parse tree for a well-matched word over a visibly pushdown alphabet. -/
private inductive WMTree {α : Type*} (V : VPAlphabet α) : Type _
  | nil : WMTree V
  | int (c : α) (hc : V.IsInt c) : WMTree V
  | wrap (a b : α) (ha : V.IsCall a) (hb : V.IsRet b) (t : WMTree V) : WMTree V
  | append (t₁ t₂ : WMTree V) : WMTree V

namespace WMTree

variable {α : Type*} {V : VPAlphabet α}

/-- The well-matched word yielded by a `WMTree`. -/
private def yield : WMTree V → WellMatchedWord V
  | nil => 1
  | int c hc => ⟨[c], .int hc⟩
  | wrap _ _ ha hb t => (Context.ofCallRet ha hb).apply t.yield
  | append t₁ t₂ => t₁.yield * t₂.yield

/-- Height of a `WMTree`. -/
private def height : WMTree V → ℕ
  | nil => 0
  | int _ _ => 1
  | wrap _ _ _ _ t => 1 + t.height
  | append t₁ t₂ => 1 + max t₁.height t₂.height

/-- A `WMTree` is non-redundant if no `append` node has `nil` as a child. -/
private def NonRedundant : WMTree V → Prop
  | nil => True
  | int _ _ => True
  | wrap _ _ _ _ t => t.NonRedundant
  | append t₁ t₂ => t₁ ≠ nil ∧ t₂ ≠ nil ∧ t₁.NonRedundant ∧ t₂.NonRedundant

private theorem yield_length_le_pow_three (t : WMTree V) :
    t.yield.val.length ≤ 3 ^ t.height := by
  induction t with
  | nil => simp [yield, height]
  | int c hc => simp [yield, height]
  | wrap a b ha hb t ih =>
    simp only [yield, height, Context.ofCallRet_apply, List.length_append, List.length_singleton]
    have h1 : 1 ≤ 3 ^ t.height := Nat.one_le_pow _ _ (by omega)
    rw [add_comm 1 t.height, pow_succ']
    omega
  | append t₁ t₂ ih₁ ih₂ =>
    simp only [yield, height, WellMatchedWord.mul_val, List.length_append]
    have h1 : 3 ^ t₁.height ≤ 3 ^ max t₁.height t₂.height :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have h2 : 3 ^ t₂.height ≤ 3 ^ max t₁.height t₂.height :=
      Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    rw [add_comm 1 (max t₁.height t₂.height), pow_succ']
    omega

private theorem yield_length_pos_of_ne_nil {t : WMTree V} (hnr : t.NonRedundant) (hne : t ≠ nil) :
    0 < t.yield.val.length := by
  induction t with
  | nil => exact absurd rfl hne
  | int c hc => simp [yield]
  | wrap a b ha hb t _ => rw [yield, Context.ofCallRet_apply]; simp
  | append t₁ t₂ ih₁ _ =>
    simp only [yield, WellMatchedWord.mul_val, List.length_append]
    have h1 := ih₁ hnr.2.2.1 hnr.1
    omega

private theorem exists_nonRedundant_of_wellMatched {w : List α} (hw : WellMatched V w) :
    ∃ t : WMTree V, t.NonRedundant ∧ t.yield.val = w := by
  induction hw with
  | nil => exact ⟨.nil, trivial, rfl⟩
  | int hc => exact ⟨.int _ hc, trivial, rfl⟩
  | wrap ha hb _ ih =>
    obtain ⟨t, hnr, ht⟩ := ih
    exact ⟨.wrap _ _ ha hb t, hnr, by rw [yield, Context.ofCallRet_apply]; simp [ht]⟩
  | append _ _ ih₁ ih₂ =>
    obtain ⟨t₁, hnr₁, ht₁⟩ := ih₁
    obtain ⟨t₂, hnr₂, ht₂⟩ := ih₂
    by_cases h1 : t₁ = .nil
    · subst h1; exact ⟨t₂, hnr₂, by simp [yield] at ht₁; simp [← ht₁, ht₂]⟩
    · by_cases h2 : t₂ = .nil
      · subst h2; exact ⟨t₁, hnr₁, by simp [yield] at ht₂; simp [← ht₂, ht₁]⟩
      · exact ⟨.append t₁ t₂, ⟨h1, h2, hnr₁, hnr₂⟩, by simp [yield, ht₁, ht₂]⟩

/-- Extract a subtree of exact target height `k ≤ t.height` along with its enclosing context. -/
private theorem exists_subtree_of_height_le (t : WMTree V) :
    ∀ k ≤ t.height, ∃ (c : Context V) (s : WMTree V),
      s.height = k ∧ (t.NonRedundant → s.NonRedundant) ∧ t.yield = c.apply s.yield := by
  induction t with
  | nil =>
    intro k hk
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    exact ⟨1, .nil, rfl, fun h => h, (Context.one_apply _).symm⟩
  | int c hc =>
    intro k hk
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · exact ⟨Context.ofLeft ⟨[c], .int hc⟩, .nil, rfl, fun _ => trivial,
        by ext; simp [yield]⟩
    · exact ⟨1, .int c hc, rfl, fun h => h, (Context.one_apply _).symm⟩
  | wrap a b ha hb t ih =>
    intro k hk
    by_cases heq : k = 1 + t.height
    · subst heq
      exact ⟨1, .wrap a b ha hb t, rfl, fun h => h, (Context.one_apply _).symm⟩
    · have hk' : k ≤ t.height := by simp [height] at hk; omega
      obtain ⟨c, s, hs, hnr, hy⟩ := ih k hk'
      refine ⟨Context.ofCallRet ha hb * c, s, hs, hnr, ?_⟩
      rw [Context.mul_apply, ← hy]; rfl
  | append t₁ t₂ ih₁ ih₂ =>
    intro k hk
    by_cases heq : k = 1 + max t₁.height t₂.height
    · subst heq
      exact ⟨1, .append t₁ t₂, rfl, fun h => h, (Context.one_apply _).symm⟩
    · have hk' : k ≤ max t₁.height t₂.height := by simp [height] at hk; omega
      rcases le_max_iff.mp hk' with h1 | h2
      · obtain ⟨c, s, hs, hnr, hy⟩ := ih₁ k h1
        refine ⟨Context.ofRight t₂.yield * c, s, hs, fun h => hnr h.2.2.1, ?_⟩
        rw [Context.mul_apply, ← hy, Context.ofRight_apply]; rfl
      · obtain ⟨c, s, hs, hnr, hy⟩ := ih₂ k h2
        refine ⟨Context.ofLeft t₁.yield * c, s, hs, fun h => hnr h.2.2.2, ?_⟩
        rw [Context.mul_apply, ← hy, Context.ofLeft_apply]; rfl

/-- Given a non-redundant `WMTree` of height `h`, produce a strictly descending chain of `h + 1`
subtrees together with strictly shrinking contexts connecting any pair `i < j`. -/
private theorem exists_strict_chain (t : WMTree V) (hnr : t.NonRedundant) :
    ∃ (sub : Fin (t.height + 1) → WMTree V)
      (ctx : ∀ i j : Fin (t.height + 1), i ≤ j → Context V),
      sub ⟨0, Nat.zero_lt_succ _⟩ = t ∧
      (∀ (i j : Fin (t.height + 1)) (hij : i ≤ j),
        (sub i).yield = (ctx i j hij).apply (sub j).yield) ∧
      (∀ (i j : Fin (t.height + 1)), i < j →
        (sub j).yield.val.length < (sub i).yield.val.length) := by
  induction t with
  | nil =>
    refine ⟨fun _ => .nil, fun _ _ _ => 1, rfl, fun i j _ => ?_, fun i j hij => ?_⟩
    · simp [Context.one_apply]
    · have hi := i.isLt; have hj := j.isLt; simp only [height] at hi hj; omega
  | int c hc =>
    refine ⟨fun i => if i.val = 0 then .int c hc else .nil,
      fun i j _ => if i.val = 0 ∧ j.val = 1 then Context.ofLeft ⟨[c], .int hc⟩ else 1,
      rfl, fun i j hij => ?_, fun i j hij => ?_⟩
    · have hi := i.isLt; have hj := j.isLt; simp only [height] at hi hj
      have hle : i.val ≤ j.val := hij
      by_cases hi0 : i.val = 0
      · by_cases hj1 : j.val = 1
        · simp only [hi0, hj1, and_self, ↓reduceIte, Nat.one_ne_zero]
          exact WellMatchedWord.ext (by simp [yield])
        · have hj0 : j.val = 0 := by omega
          simp [hi0, hj0, Context.one_apply]
      · have hj1 : j.val = 1 := by omega
        have hj0 : j.val ≠ 0 := by omega
        simp [hi0, hj0, Context.one_apply]
    · have hi := i.isLt; have hj := j.isLt; simp only [height] at hi hj
      have hlt : i.val < j.val := hij
      have hi0 : i.val = 0 := by omega
      have hj1 : j.val = 1 := by omega
      simp [hi0, hj1, yield]
  | wrap a b ha hb t ih =>
    obtain ⟨sub, ctx, hsub0, happly, hlen⟩ := ih hnr
    let sub' : Fin ((WMTree.wrap a b ha hb t).height + 1) → WMTree V := fun i =>
      if h0 : i.val = 0 then .wrap a b ha hb t
      else sub ⟨i.val - 1, by have : i.val < (1 + t.height) + 1 := i.isLt; omega⟩
    let ctx' : ∀ i j : Fin ((WMTree.wrap a b ha hb t).height + 1), i ≤ j → Context V :=
      fun i j hij =>
        if h0 : i.val = 0 then
          if hj : j.val = 0 then 1
          else Context.ofCallRet ha hb *
            ctx ⟨0, Nat.zero_lt_succ _⟩
              ⟨j.val - 1, by have : j.val < (1 + t.height) + 1 := j.isLt; omega⟩
              (Nat.zero_le _)
        else
          ctx ⟨i.val - 1, by have : i.val < (1 + t.height) + 1 := i.isLt; omega⟩
              ⟨j.val - 1, by have : j.val < (1 + t.height) + 1 := j.isLt; omega⟩ (by
                change i.val - 1 ≤ j.val - 1; have : i.val ≤ j.val := hij; omega)
    refine ⟨sub', ctx', rfl, fun i j hij => ?_, fun i j hij => ?_⟩
    · dsimp only [sub', ctx']
      by_cases hi : i.val = 0
      · by_cases hj : j.val = 0
        · simp [hi, hj, Context.one_apply]
        · simp only [hi, hj, ↓reduceDIte]
          rw [Context.mul_apply, ← happly, hsub0]; rfl
      · have hj : j.val ≠ 0 := by have : i.val ≤ j.val := hij; omega
        simp only [hi, hj, ↓reduceDIte]
        exact happly _ _ _
    · dsimp only [sub']
      by_cases hi : i.val = 0
      · have hj : j.val ≠ 0 := by have : i.val < j.val := hij; omega
        simp only [hi, hj, ↓reduceDIte]
        have hj_lt : j.val - 1 < t.height + 1 := by
          have : j.val < (1 + t.height) + 1 := j.isLt; omega
        have hle : (sub ⟨j.val - 1, hj_lt⟩).yield.val.length ≤ t.yield.val.length := by
          by_cases hj1 : j.val - 1 = 0
          · have : (⟨j.val - 1, hj_lt⟩ : Fin (t.height + 1)) = ⟨0, Nat.zero_lt_succ _⟩ :=
              Fin.ext hj1
            rw [this, hsub0]
          · have hst := hlen ⟨0, Nat.zero_lt_succ _⟩ ⟨j.val - 1, hj_lt⟩
              (by change 0 < j.val - 1; omega)
            rw [hsub0] at hst
            exact le_of_lt hst
        rw [yield, Context.ofCallRet_apply]
        simp only [List.length_append, List.length_singleton]
        omega
      · have hj : j.val ≠ 0 := by have : i.val < j.val := hij; omega
        simp only [hi, hj, ↓reduceDIte]
        exact hlen _ _ (by change i.val - 1 < j.val - 1; have : i.val < j.val := hij; omega)
  | append t₁ t₂ ih₁ ih₂ =>
    rcases le_total t₂.height t₁.height with hle | hle
    · have hmax : (WMTree.append t₁ t₂).height = t₁.height + 1 := by
        simp [height, max_eq_left hle]; omega
      obtain ⟨sub, ctx, hsub0, happly, hlen⟩ := ih₁ hnr.2.2.1
      have hpos₂ : 0 < t₂.yield.val.length := yield_length_pos_of_ne_nil hnr.2.2.2 hnr.2.1
      let sub' : Fin ((WMTree.append t₁ t₂).height + 1) → WMTree V := fun i =>
        if h0 : i.val = 0 then .append t₁ t₂
        else sub ⟨i.val - 1, by have := i.isLt; omega⟩
      let ctx' : ∀ i j : Fin ((WMTree.append t₁ t₂).height + 1), i ≤ j → Context V :=
        fun i j hij =>
          if h0 : i.val = 0 then
            if hj : j.val = 0 then 1
            else Context.ofRight t₂.yield *
              ctx ⟨0, Nat.zero_lt_succ _⟩ ⟨j.val - 1, by have := j.isLt; omega⟩ (Nat.zero_le _)
          else
            ctx ⟨i.val - 1, by have := i.isLt; omega⟩ ⟨j.val - 1, by have := j.isLt; omega⟩ (by
              change i.val - 1 ≤ j.val - 1; have : i.val ≤ j.val := hij; omega)
      refine ⟨sub', ctx', rfl, fun i j hij => ?_, fun i j hij => ?_⟩
      · dsimp only [sub', ctx']
        by_cases hi : i.val = 0
        · by_cases hj : j.val = 0
          · simp [hi, hj, Context.one_apply]
          · simp only [hi, hj, ↓reduceDIte]
            rw [Context.mul_apply, ← happly, hsub0, Context.ofRight_apply]; rfl
        · have hj : j.val ≠ 0 := by have : i.val ≤ j.val := hij; omega
          simp only [hi, hj, ↓reduceDIte]
          exact happly _ _ _
      · dsimp only [sub']
        by_cases hi : i.val = 0
        · have hj : j.val ≠ 0 := by have : i.val < j.val := hij; omega
          simp only [hi, hj, ↓reduceDIte]
          have hle1 : (sub ⟨j.val - 1, by have := j.isLt; omega⟩).yield.val.length ≤
              t₁.yield.val.length := by
            by_cases hj1 : j.val - 1 = 0
            · have : (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin (t₁.height + 1)) =
                  ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hj1
              rw [this, hsub0]
            · have hst := hlen ⟨0, Nat.zero_lt_succ _⟩ ⟨j.val - 1, by have := j.isLt; omega⟩
                (by change 0 < j.val - 1; omega)
              rw [hsub0] at hst
              exact le_of_lt hst
          simp only [yield, WellMatchedWord.mul_val, List.length_append]
          omega
        · have hj : j.val ≠ 0 := by have : i.val < j.val := hij; omega
          simp only [hi, hj, ↓reduceDIte]
          exact hlen _ _ (by change i.val - 1 < j.val - 1; have : i.val < j.val := hij; omega)
    · have hmax : (WMTree.append t₁ t₂).height = t₂.height + 1 := by
        simp [height, max_eq_right hle]; omega
      obtain ⟨sub, ctx, hsub0, happly, hlen⟩ := ih₂ hnr.2.2.2
      have hpos₁ : 0 < t₁.yield.val.length := yield_length_pos_of_ne_nil hnr.2.2.1 hnr.1
      let sub' : Fin ((WMTree.append t₁ t₂).height + 1) → WMTree V := fun i =>
        if h0 : i.val = 0 then .append t₁ t₂
        else sub ⟨i.val - 1, by have := i.isLt; omega⟩
      let ctx' : ∀ i j : Fin ((WMTree.append t₁ t₂).height + 1), i ≤ j → Context V :=
        fun i j hij =>
          if h0 : i.val = 0 then
            if hj : j.val = 0 then 1
            else Context.ofLeft t₁.yield *
              ctx ⟨0, Nat.zero_lt_succ _⟩ ⟨j.val - 1, by have := j.isLt; omega⟩ (Nat.zero_le _)
          else
            ctx ⟨i.val - 1, by have := i.isLt; omega⟩ ⟨j.val - 1, by have := j.isLt; omega⟩ (by
              change i.val - 1 ≤ j.val - 1; have : i.val ≤ j.val := hij; omega)
      refine ⟨sub', ctx', rfl, fun i j hij => ?_, fun i j hij => ?_⟩
      · dsimp only [sub', ctx']
        by_cases hi : i.val = 0
        · by_cases hj : j.val = 0
          · simp [hi, hj, Context.one_apply]
          · simp only [hi, hj, ↓reduceDIte]
            rw [Context.mul_apply, ← happly, hsub0, Context.ofLeft_apply]; rfl
        · have hj : j.val ≠ 0 := by have : i.val ≤ j.val := hij; omega
          simp only [hi, hj, ↓reduceDIte]
          exact happly _ _ _
      · dsimp only [sub']
        by_cases hi : i.val = 0
        · have hj : j.val ≠ 0 := by have : i.val < j.val := hij; omega
          simp only [hi, hj, ↓reduceDIte]
          have hle2 : (sub ⟨j.val - 1, by have := j.isLt; omega⟩).yield.val.length ≤
              t₂.yield.val.length := by
            by_cases hj1 : j.val - 1 = 0
            · have : (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin (t₂.height + 1)) =
                  ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hj1
              rw [this, hsub0]
            · have hst := hlen ⟨0, Nat.zero_lt_succ _⟩ ⟨j.val - 1, by have := j.isLt; omega⟩
                (by change 0 < j.val - 1; omega)
              rw [hsub0] at hst
              exact le_of_lt hst
          simp only [yield, WellMatchedWord.mul_val, List.length_append]
          omega
        · have hj : j.val ≠ 0 := by have : i.val < j.val := hij; omega
          simp only [hi, hj, ↓reduceDIte]
          exact hlen _ _ (by change i.val - 1 < j.val - 1; have : i.val < j.val := hij; omega)

end WMTree

/-- Explicit pumping constant $n = 3^{|R| + 1} > 0$ for a finite $\mathrm{Ext}$-algebra $(R, O)$. -/
@[expose] def extPumpingConst (R : Type*) [Fintype R] : ℕ :=
  3 ^ (Fintype.card R + 1)

theorem extPumpingConst_eq (R : Type*) [Fintype R] :
    extPumpingConst R = 3 ^ (Fintype.card R + 1) := rfl

theorem extPumpingConst_pos (R : Type*) [Fintype R] : 0 < extPumpingConst R := by
  dsimp only [extPumpingConst]; positivity

/-- Repeat a list `k` times (`u ^ k`). -/
def listPow {α : Type*} (u : List α) : ℕ → List α
  | 0 => []
  | k + 1 => u ++ listPow u k

@[simp]
theorem listPow_zero {α : Type*} (u : List α) : listPow u 0 = [] := by rfl

theorem listPow_succ {α : Type*} (u : List α) (k : ℕ) :
    listPow u (k + 1) = u ++ listPow u k := by rfl

theorem listPow_succ' {α : Type*} (u : List α) (k : ℕ) :
    listPow u (k + 1) = listPow u k ++ u := by
  induction k with
  | zero => simp [listPow_succ]
  | succ k ih =>
    change u ++ listPow u (k + 1) = listPow u (k + 1) ++ u
    conv_lhs => rw [ih]
    rw [← List.append_assoc]; rfl

@[simp]
theorem listPow_one {α : Type*} (u : List α) : listPow u 1 = u := by
  simp [listPow_succ]

theorem listPow_length {α : Type*} (u : List α) (k : ℕ) :
    (listPow u k).length = k * u.length := by
  induction k with
  | zero => simp
  | succ k ih => rw [listPow_succ, List.length_append, ih, Nat.succ_mul]; omega

theorem listPow_append_add {α : Type*} (u : List α) (m n : ℕ) :
    listPow u (m + n) = listPow u m ++ listPow u n := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, listPow_succ, ih, listPow_succ, List.append_assoc]

theorem context_pow_left {α : Type*} {V : VPAlphabet α} (c : Context V) (k : ℕ) :
    (c ^ k).left = listPow c.left k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Context.mul_left, ih, listPow_succ]

theorem context_pow_right {α : Type*} {V : VPAlphabet α} (c : Context V) (k : ℕ) :
    (c ^ k).right = listPow c.right k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Context.mul_right, ih, listPow_succ']

/-- Direct pumping lemma for well-matched words evaluated under a morphism `f : FreeExtHom V E`
into a finite $\mathrm{Ext}$-algebra $(R, O)$. -/
theorem wellMatched_pumping {α R : Type*} [Monoid R] [Fintype R] {V : VPAlphabet α}
    {E : ExtAlgebra R} (f : FreeExtHom V E) (w : WellMatchedWord V)
    (hlen : extPumpingConst R ≤ w.val.length) :
    ∃ (c_out c_pump : Context V) (z : WellMatchedWord V),
      w = c_out.apply (c_pump.apply z) ∧
      1 ≤ c_pump.left.length + c_pump.right.length ∧
      (c_pump.apply z).val.length ≤ extPumpingConst R ∧
      ∀ i : ℕ, f.toFunR (c_out.apply ((c_pump ^ i).apply z)) = f.toFunR w := by
  obtain ⟨t, hnr, hty⟩ := WMTree.exists_nonRedundant_of_wellMatched w.prop
  have hw_eq : w = t.yield := WellMatchedWord.ext hty.symm
  have hht : Fintype.card R + 1 ≤ t.height := by
    by_contra hlt
    have hle : t.height ≤ Fintype.card R := by omega
    have hpow := t.yield_length_le_pow_three
    have hlt_pow : 3 ^ t.height < 3 ^ (Fintype.card R + 1) :=
      Nat.pow_lt_pow_right (by omega) (by omega)
    rw [hty] at hpow
    dsimp only [extPumpingConst] at hlen
    omega
  obtain ⟨c_top, t₀, ht₀_h, ht₀_nr, ht_eq⟩ := t.exists_subtree_of_height_le (Fintype.card R + 1) hht
  obtain ⟨sub, ctx, hsub0, happly, hstrict⟩ := t₀.exists_strict_chain (ht₀_nr hnr)
  have hcard : Fintype.card R < Fintype.card (Fin (t₀.height + 1)) := by
    rw [Fintype.card_fin, ht₀_h]; omega
  obtain ⟨i, j, hij_ne, hsame⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt
      (fun k : Fin (t₀.height + 1) => f.toFunR (sub k).yield) hcard
  wlog hij : i < j generalizing i j
  · exact this j i hij_ne.symm hsame.symm (lt_of_le_of_ne (not_lt.mp hij) hij_ne.symm)
  let c_mid : Context V := ctx ⟨0, Nat.zero_lt_succ _⟩ i (Nat.zero_le _)
  let c_pump : Context V := ctx i j (le_of_lt hij)
  let z : WellMatchedWord V := (sub j).yield
  refine ⟨c_top * c_mid, c_pump, z, ?_, ?_, ?_, ?_⟩
  · rw [hw_eq, ht_eq, Context.mul_apply, ← hsub0]
    congr 1
    rw [happly ⟨0, Nat.zero_lt_succ _⟩ i (Nat.zero_le _), happly i j (le_of_lt hij)]
  · have hlt := hstrict i j hij
    have hlen_eq : (sub i).yield.val.length =
        c_pump.left.length + z.val.length + c_pump.right.length := by
      rw [happly i j (le_of_lt hij), Context.apply_val, List.length_append, List.length_append]
    dsimp only [z] at hlen_eq; omega
  · have hle_sub : (c_pump.apply z).val.length ≤ t₀.yield.val.length := by
      rw [← happly i j (le_of_lt hij)]
      by_cases hi0 : i.val = 0
      · have : i = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hi0
        rw [this, hsub0]
      · have hpos : (⟨0, Nat.zero_lt_succ _⟩ : Fin (t₀.height + 1)) < i := by
          change 0 < i.val; omega
        have hst := hstrict ⟨0, Nat.zero_lt_succ _⟩ i hpos
        rw [hsub0] at hst
        exact le_of_lt hst
    exact le_trans hle_sub (by simpa [extPumpingConst, ht₀_h] using t₀.yield_length_le_pow_three)
  · intro k
    have hfix : ∀ n : ℕ, f.toFunR ((c_pump ^ n).apply z) = f.toFunR z := by
      intro n
      induction n with
      | zero => simp [Context.one_apply]
      | succ n ih =>
        rw [pow_succ', Context.mul_apply, ← f.map_apply, ih, f.map_apply,
          ← happly i j (le_of_lt hij)]
        exact hsame
    rw [← f.map_apply, hfix k]
    have hw_decomp : w = (c_top * c_mid).apply (c_pump.apply z) := by
      rw [hw_eq, ht_eq, Context.mul_apply, ← hsub0]
      congr 1
      rw [happly ⟨0, Nat.zero_lt_succ _⟩ i (Nat.zero_le _), happly i j (le_of_lt hij)]
    rw [hw_decomp, ← f.map_apply, ← happly i j (le_of_lt hij), hsame]

/-- No well-matched factor of `s.toContext.left` can cross an unmatched call letter in `s`. -/
private theorem wellMatched_factor_in_stair_left {α : Type*} {V : VPAlphabet α}
    (s : StairFactorization V) :
    ∀ {p w q : List α}, WellMatched V w → s.toContext.left = p ++ w ++ q →
      ∃ (c₁ c₂ : Context V) (x : WellMatchedWord V) (x₁ x₂ : List α),
        s.toContext = c₁ * Context.ofLeft x * c₂ ∧
        x.val = x₁ ++ w ++ x₂ ∧
        p = c₁.left ++ x₁ ∧
        q = x₂ ++ c₂.left := by
  induction s with
  | base x y =>
    intro p w q _ heq
    refine ⟨1, Context.ofRight y, x, p, q, ?_, heq, by simp, by simp⟩
    ext <;> simp
  | step x y a b ha hb rest ih =>
    intro p w q hw heq
    have heq' : x.val ++ (a :: rest.toContext.left) = p ++ w ++ q := by
      simpa [
        List.append_assoc] using heq
    by_cases h1 : p.length + w.length ≤ x.val.length
    · have hx_pre : p ++ w = x.val.take (p.length + w.length) := by
        have htake := congrArg (List.take (p.length + w.length)) heq'
        rw [List.take_append_of_le_length h1,
          show (p ++ w ++ q).take (p.length + w.length) = p ++ w by
            have hlen_pw : (p ++ w).length = p.length + w.length := List.length_append
            rw [← hlen_pw]; exact List.take_left] at htake
        exact htake.symm
      let x₂ := x.val.drop (p.length + w.length)
      have hx_eq : x.val = p ++ w ++ x₂ := by
        rw [hx_pre]; exact (List.take_append_drop _ x.val).symm
      have hq_eq : q = x₂ ++ (a :: rest.toContext.left) := by
        have := heq'
        rw [hx_eq, List.append_assoc (p ++ w) x₂] at this
        exact (List.append_cancel_left this).symm
      refine ⟨1, Context.ofRight y * Context.ofCallRet ha hb * rest.toContext, x, p, x₂,
        ?_, hx_eq, by simp, ?_⟩
      · ext <;> simp [
          List.append_assoc]
      · simpa using hq_eq
    · by_cases h2 : x.val.length < p.length
      · have hlen_xa : (x.val ++ [a]).length = x.val.length + 1 := by simp
        have hxa_le : (x.val ++ [a]).length ≤ p.length := by omega
        have hp_pre : x.val ++ [a] = p.take (x.val.length + 1) := by
          have htake := congrArg (List.take (x.val.length + 1)) heq'
          rw [show x.val ++ a :: rest.toContext.left = (x.val ++ [a]) ++ rest.toContext.left by
              simp, List.append_assoc p w q,
            List.take_append_of_le_length (by omega : x.val.length + 1 ≤ (x.val ++ [a]).length),
            List.take_append_of_le_length (by omega : x.val.length + 1 ≤ p.length),
            ← hlen_xa, List.take_length, hlen_xa] at htake
          exact htake
        let p' := p.drop (x.val.length + 1)
        have hp_eq : p = x.val ++ [a] ++ p' := by
          rw [hp_pre]; exact (List.take_append_drop _ p).symm
        have hrest_eq : rest.toContext.left = p' ++ w ++ q := by
          have := heq'
          rw [hp_eq, show x.val ++ a :: rest.toContext.left = (x.val ++ [a]) ++ rest.toContext.left
            by simp, List.append_assoc (x.val ++ [a]), List.append_assoc (x.val ++ [a])] at this
          exact List.append_cancel_left this
        obtain ⟨c₁, c₂, x', x₁, x₂, hctx, hx', hp', hq'⟩ := ih hw hrest_eq
        refine ⟨Context.ofPair x y * Context.ofCallRet ha hb * c₁, c₂, x', x₁, x₂, ?_, hx', ?_, hq'⟩
        · rw [StairFactorization.toContext_step, hctx]; simp only [mul_assoc]
        · simp [hp_eq, hp', List.append_assoc]
      · exfalso
        have hpx : p.length ≤ x.val.length := not_lt.mp h2
        have hxw : x.val.length < p.length + w.length := not_le.mp h1
        let k := x.val.length - p.length
        have hk_lt : k < w.length := by omega
        let w₁ := w.take k
        let w₂ := w.drop (k + 1)
        have hx_eq : x.val = p ++ w₁ := by
          have htake := congrArg (List.take x.val.length) heq'
          rw [List.take_left, List.append_assoc p w q,
            List.take_append, List.take_of_length_le hpx] at htake
          have htake2 : (w ++ q).take (x.val.length - p.length) = w₁ :=
            List.take_append_of_le_length (by omega)
          rw [htake2] at htake
          exact htake
        have ha_w : w[k]'hk_lt = a := by
          have hget := congrArg (fun l => l[x.val.length]?) heq'
          have hlhs : (x.val ++ a :: rest.toContext.left)[x.val.length]? = some a := by
            rw [List.getElem?_append_right le_rfl]; simp
          have hrhs : (p ++ w ++ q)[x.val.length]? = some (w[k]'hk_lt) := by
            rw [List.append_assoc, List.getElem?_append_right hpx,
              List.getElem?_append_left (by omega), List.getElem?_eq_getElem hk_lt]
          rw [hlhs, hrhs] at hget
          exact (Option.some.inj hget).symm
        have hw_split : w = w₁ ++ [a] ++ w₂ := by
          have htk : w.take (k + 1) = w₁ ++ [a] := by
            rw [List.take_succ_eq_append_getElem hk_lt, ha_w]
          rw [← htk, List.take_append_drop]
        have hrest_eq : rest.toContext.left = w₂ ++ q := by
          have hEq : (x.val ++ [a]) ++ rest.toContext.left = (x.val ++ [a]) ++ (w₂ ++ q) := by
            calc (x.val ++ [a]) ++ rest.toContext.left
                = x.val ++ a :: rest.toContext.left := by simp
              _ = p ++ w ++ q := heq'
              _ = (p ++ w₁ ++ [a]) ++ (w₂ ++ q) := by rw [hw_split]; simp [List.append_assoc]
              _ = (x.val ++ [a]) ++ (w₂ ++ q) := by rw [← hx_eq]
          exact List.append_cancel_left hEq
        have hp_nn : 0 ≤ heightDelta V p := x.prop.prefix_heightDelta_nonneg p w₁ hx_eq
        have hx0 : heightDelta V p + heightDelta V w₁ = 0 := by
          rw [← heightDelta_append, ← hx_eq]; exact x.prop.heightDelta_eq_zero
        have hw1_nn : 0 ≤ heightDelta V w₁ :=
          hw.prefix_heightDelta_nonneg w₁ ([a] ++ w₂) (by rw [hw_split, List.append_assoc])
        have hw0 : heightDelta V w₁ + 1 + heightDelta V w₂ = 0 := by
          have := hw.heightDelta_eq_zero
          rw [hw_split, heightDelta_append, heightDelta_append, heightDelta_singleton,
            V.letterDelta_call ha] at this
          exact this
        have hw2_nn : 0 ≤ heightDelta V w₂ :=
          rest.toContext.wellMatched.prefix_heightDelta_nonneg w₂ (q ++ rest.toContext.right)
            (by rw [← List.append_assoc, ← hrest_eq])
        omega

/-- Symmetric factor containment for the right component `s.toContext.right`. -/
private theorem wellMatched_factor_in_stair_right {α : Type*} {V : VPAlphabet α}
    (s : StairFactorization V) :
    ∀ {p w q : List α}, WellMatched V w → s.toContext.right = p ++ w ++ q →
      ∃ (c₁ c₂ : Context V) (y : WellMatchedWord V) (y₁ y₂ : List α),
        s.toContext = c₁ * Context.ofRight y * c₂ ∧
        y.val = y₁ ++ w ++ y₂ ∧
        p = c₂.right ++ y₁ ∧
        q = y₂ ++ c₁.right := by
  induction s with
  | base x y =>
    intro p w q _ heq
    refine ⟨Context.ofLeft x, 1, y, p, q, ?_, heq, by simp, by simp⟩
    ext <;> simp
  | step x y a b ha hb rest ih =>
    intro p w q hw heq
    have heq' : (rest.toContext.right ++ [b]) ++ y.val = p ++ w ++ q := by
      simpa [
        List.append_assoc] using heq
    by_cases h1 : (rest.toContext.right ++ [b]).length ≤ p.length
    · have hlen_rb : (rest.toContext.right ++ [b]).length = rest.toContext.right.length + 1 := by
        simp
      have hp_pre : rest.toContext.right ++ [b] = p.take (rest.toContext.right.length + 1) := by
        have htake := congrArg (List.take (rest.toContext.right.length + 1)) heq'
        rw [List.append_assoc p w q,
          List.take_append_of_le_length
            (by omega : rest.toContext.right.length + 1 ≤ (rest.toContext.right ++ [b]).length),
          List.take_append_of_le_length (by omega : rest.toContext.right.length + 1 ≤ p.length),
          ← hlen_rb, List.take_length, hlen_rb] at htake
        exact htake
      let y₁ := p.drop (rest.toContext.right.length + 1)
      have hp_eq : p = rest.toContext.right ++ [b] ++ y₁ := by
        rw [hp_pre]; exact (List.take_append_drop _ p).symm
      have hy_eq : y.val = y₁ ++ w ++ q := by
        have := heq'
        rw [hp_eq, List.append_assoc (rest.toContext.right ++ [b]),
          List.append_assoc (rest.toContext.right ++ [b])] at this
        exact List.append_cancel_left this
      refine ⟨Context.ofLeft x, Context.ofCallRet ha hb * rest.toContext, y, y₁, q, ?_, hy_eq,
        ?_, by simp⟩
      · ext <;> simp [
          List.append_assoc]
      · simpa using hp_eq
    · by_cases h2 : p.length + w.length ≤ rest.toContext.right.length
      · have hpw_pre : p ++ w = rest.toContext.right.take (p.length + w.length) := by
          have htake := congrArg (List.take (p.length + w.length)) heq'
          rw [List.append_assoc rest.toContext.right [b] y.val,
            List.take_append_of_le_length h2,
            show (p ++ w ++ q).take (p.length + w.length) = p ++ w by
              have hlen_pw : (p ++ w).length = p.length + w.length := List.length_append
              rw [← hlen_pw]; exact List.take_left] at htake
          exact htake.symm
        let q' := rest.toContext.right.drop (p.length + w.length)
        have hrest_eq : rest.toContext.right = p ++ w ++ q' := by
          rw [hpw_pre]; exact (List.take_append_drop _ rest.toContext.right).symm
        have hq_eq : q = q' ++ [b] ++ y.val := by
          have := heq'
          rw [hrest_eq, List.append_assoc (p ++ w) q', List.append_assoc (p ++ w)] at this
          simpa [List.append_assoc] using (List.append_cancel_left this).symm
        obtain ⟨c₁, c₂, y', y₁, y₂, hctx, hy', hp', hq'⟩ := ih hw hrest_eq
        refine ⟨Context.ofPair x y * Context.ofCallRet ha hb * c₁, c₂, y', y₁, y₂, ?_, hy', hp', ?_⟩
        · rw [StairFactorization.toContext_step, hctx]; simp only [mul_assoc]
        · simp [hq_eq, hq', List.append_assoc]
      · exfalso
        have hp_le : p.length ≤ rest.toContext.right.length := by simp at h1; omega
        have hpw_gt : rest.toContext.right.length < p.length + w.length := not_le.mp h2
        let k := rest.toContext.right.length - p.length
        have hk_lt : k < w.length := by omega
        let w₁ := w.take k
        let w₂ := w.drop (k + 1)
        have hrest_eq : rest.toContext.right = p ++ w₁ := by
          have htake := congrArg (List.take rest.toContext.right.length) heq'
          rw [List.append_assoc rest.toContext.right [b] y.val, List.take_left,
            List.append_assoc p w q, List.take_append, List.take_of_length_le hp_le,
            List.take_append_of_le_length (by omega)] at htake
          exact htake
        have hb_w : w[k]'hk_lt = b := by
          have hget := congrArg (fun l => l[rest.toContext.right.length]?) heq'
          have hlhs : ((rest.toContext.right ++ [b]) ++ y.val)[rest.toContext.right.length]? =
              some b := by
            rw [List.append_assoc, List.getElem?_append_right le_rfl]; simp
          have hrhs : (p ++ w ++ q)[rest.toContext.right.length]? = some (w[k]'hk_lt) := by
            rw [List.append_assoc, List.getElem?_append_right hp_le,
              List.getElem?_append_left (by omega), List.getElem?_eq_getElem hk_lt]
          rw [hlhs, hrhs] at hget
          exact (Option.some.inj hget).symm
        have hw_split : w = w₁ ++ [b] ++ w₂ := by
          have htk : w.take (k + 1) = w₁ ++ [b] := by
            rw [List.take_succ_eq_append_getElem hk_lt, hb_w]
          rw [← htk, List.take_append_drop]
        have hw1b_nn : 0 ≤ heightDelta V (w₁ ++ [b]) :=
          hw.prefix_heightDelta_nonneg (w₁ ++ [b]) w₂ hw_split
        rw [heightDelta_append, heightDelta_singleton, V.letterDelta_ret hb] at hw1b_nn
        -- Check suffix of `rest.toContext.right`: `Δ(w₁) ≤ 0`!
        have hw1_np : heightDelta V w₁ ≤ 0 := by
          have h1 := rest.toContext.wellMatched.prefix_heightDelta_nonneg
            (rest.toContext.left ++ p) w₁ (by rw [List.append_assoc, ← hrest_eq])
          have htot := rest.toContext.wellMatched.heightDelta_eq_zero
          rw [hrest_eq, ← List.append_assoc, heightDelta_append] at htot
          omega
        omega

/-- Lemma `lem:Ext_pumping` (left-hand side): if `c.left` contains a well-matched factor `w` of
length `≥ extPumpingConst R`, then `c.left` admits a pumping decomposition `s ++ x ++ z ++ y ++ t`
preserving well-matchedness of `(s ++ x^i ++ z ++ y^i ++ t, c.right)` and `f.toFunO`. -/
theorem ext_pumping_left {α R : Type*} [Monoid R] [Fintype R] {V : VPAlphabet α}
    {E : ExtAlgebra R} (f : FreeExtHom V E) (c : Context V)
    {p w q : List α} (hw : WellMatched V w) (hfac : c.left = p ++ w ++ q)
    (hlen : extPumpingConst R ≤ w.length) :
    ∃ (s x z y t : List α),
      c.left = s ++ x ++ z ++ y ++ t ∧
      1 ≤ x.length + y.length ∧
      (x ++ z ++ y).length ≤ extPumpingConst R ∧
      ∀ i : ℕ, ∃ hw_i : WellMatched V ((s ++ listPow x i ++ z ++ listPow y i ++ t) ++ c.right),
        f.toFunO ⟨s ++ listPow x i ++ z ++ listPow y i ++ t, c.right, hw_i⟩ = f.toFunO c := by
  have hfac' : (stairFactor c).toContext.left = p ++ w ++ q := by
    rw [stairFactor_toContext]; exact hfac
  obtain ⟨c₁, c₂, x₀, x₁, x₂, hctx, hx₀_eq, _, _⟩ :=
    wellMatched_factor_in_stair_left (stairFactor c) hw hfac'
  rw [stairFactor_toContext] at hctx
  have hlen_x₀ : extPumpingConst R ≤ x₀.val.length := by
    have := congrArg List.length hx₀_eq; simp at this; omega
  obtain ⟨c_out, c_pump, z₀, hx₀_p, hne, hle_p, hpump⟩ := wellMatched_pumping f x₀ hlen_x₀
  refine ⟨c₁.left ++ c_out.left, c_pump.left, z₀.val, c_pump.right, c_out.right ++ c₂.left,
    ?_, hne, ?_, ?_⟩
  · have hl := congrArg Context.left hctx
    simp only [Context.mul_left, Context.ofLeft_left] at hl
    rw [hl, hx₀_p, Context.apply_val, Context.apply_val]
    simp [List.append_assoc]
  · simpa [Context.apply_val, List.append_assoc] using hle_p
  · intro i
    let xi : WellMatchedWord V := c_out.apply ((c_pump ^ i).apply z₀)
    let ci : Context V := c₁ * Context.ofLeft xi * c₂
    have hci_left : ci.left =
        (c₁.left ++ c_out.left) ++ listPow c_pump.left i ++ z₀.val ++
          listPow c_pump.right i ++ (c_out.right ++ c₂.left) := by
      simp [ci, xi, Context.apply_val, context_pow_left, context_pow_right,
        List.append_assoc]
    have hci_right : ci.right = c.right := by
      have hr := congrArg Context.right hctx
      simpa [ci] using hr.symm
    have hw_i : WellMatched V
        ((c₁.left ++ c_out.left) ++ listPow c_pump.left i ++ z₀.val ++
          listPow c_pump.right i ++ (c_out.right ++ c₂.left) ++ c.right) := by
      rw [← hci_left, ← hci_right]; exact ci.wellMatched
    refine ⟨hw_i, ?_⟩
    have hce : (⟨(c₁.left ++ c_out.left) ++ listPow c_pump.left i ++ z₀.val ++
        listPow c_pump.right i ++ (c_out.right ++ c₂.left), c.right, hw_i⟩ : Context V) = ci :=
      Context.ext hci_left.symm hci_right.symm
    rw [hce, hctx]
    simp only [ci, map_mul, f.map_leftMul, xi, hpump i]

/-- Lemma `lem:Ext_pumping` (right-hand side): symmetric pumping decomposition inside `c.right`. -/
theorem ext_pumping_right {α R : Type*} [Monoid R] [Fintype R] {V : VPAlphabet α}
    {E : ExtAlgebra R} (f : FreeExtHom V E) (c : Context V)
    {p w q : List α} (hw : WellMatched V w) (hfac : c.right = p ++ w ++ q)
    (hlen : extPumpingConst R ≤ w.length) :
    ∃ (s x z y t : List α),
      c.right = s ++ x ++ z ++ y ++ t ∧
      1 ≤ x.length + y.length ∧
      (x ++ z ++ y).length ≤ extPumpingConst R ∧
      ∀ i : ℕ, ∃ hw_i : WellMatched V (c.left ++ (s ++ listPow x i ++ z ++ listPow y i ++ t)),
        f.toFunO ⟨c.left, s ++ listPow x i ++ z ++ listPow y i ++ t, hw_i⟩ = f.toFunO c := by
  have hfac' : (stairFactor c).toContext.right = p ++ w ++ q := by
    rw [stairFactor_toContext]; exact hfac
  obtain ⟨c₁, c₂, y₀, y₁, y₂, hctx, hy₀_eq, _, _⟩ :=
    wellMatched_factor_in_stair_right (stairFactor c) hw hfac'
  rw [stairFactor_toContext] at hctx
  have hlen_y₀ : extPumpingConst R ≤ y₀.val.length := by
    have := congrArg List.length hy₀_eq; simp at this; omega
  obtain ⟨c_out, c_pump, z₀, hy₀_p, hne, hle_p, hpump⟩ := wellMatched_pumping f y₀ hlen_y₀
  refine ⟨c₂.right ++ c_out.left, c_pump.left, z₀.val, c_pump.right, c_out.right ++ c₁.right,
    ?_, hne, ?_, ?_⟩
  · have hr := congrArg Context.right hctx
    simp only [Context.mul_right, Context.ofRight_right] at hr
    rw [hr, hy₀_p, Context.apply_val, Context.apply_val]
    simp [List.append_assoc]
  · simpa [Context.apply_val, List.append_assoc] using hle_p
  · intro i
    let yi : WellMatchedWord V := c_out.apply ((c_pump ^ i).apply z₀)
    let ci : Context V := c₁ * Context.ofRight yi * c₂
    have hci_right : ci.right =
        (c₂.right ++ c_out.left) ++ listPow c_pump.left i ++ z₀.val ++
          listPow c_pump.right i ++ (c_out.right ++ c₁.right) := by
      simp [ci, yi, Context.apply_val, context_pow_left, context_pow_right,
        List.append_assoc]
    have hci_left : ci.left = c.left := by
      have hl := congrArg Context.left hctx
      simpa [ci] using hl.symm
    have hw_i : WellMatched V
        (c.left ++ ((c₂.right ++ c_out.left) ++ listPow c_pump.left i ++ z₀.val ++
          listPow c_pump.right i ++ (c_out.right ++ c₁.right))) := by
      rw [← hci_left, ← hci_right]; exact ci.wellMatched
    refine ⟨hw_i, ?_⟩
    have hce : (⟨c.left, (c₂.right ++ c_out.left) ++ listPow c_pump.left i ++ z₀.val ++
        listPow c_pump.right i ++ (c_out.right ++ c₁.right), hw_i⟩ : Context V) = ci :=
      Context.ext hci_left.symm hci_right.symm
    rw [hce, hctx]
    simp only [ci, map_mul, f.map_rightMul, yi, hpump i]

/-! ### Reachability, $\mathcal{R}_e$, $\mathcal{U}_e$, and (Weak) Length-Synchronicity -/

/-- An element $r \in R$ is $F$-reachable in $(R, O)$ if $e(r) \in F$ for some $e \in O$. -/
@[expose] def IsReachableR {R : Type*} [Monoid R] (E : ExtAlgebra R) (F : Set R) (r : R) : Prop :=
  ∃ e : E.O, e.1 r ∈ F

/-- An element $e \in O$ is $F$-reachable in $(R, O)$ if $e(r)$ is $F$-reachable for some $r \in R$
(equivalently, $(g \circ e)(r) \in F$ for some $g \in O$ and $r \in R$). -/
@[expose] def IsReachableO {R : Type*} [Monoid R] (E : ExtAlgebra R) (F : Set R) (e : E.O) : Prop :=
  ∃ r : R, IsReachableR E F (e.1 r)

theorem isReachableO_iff {R : Type*} [Monoid R] {E : ExtAlgebra R} {F : Set R} {e : E.O} :
    IsReachableO E F e ↔ ∃ r : R, ∃ g : E.O, g.1 (e.1 r) ∈ F := Iff.rfl

theorem IsReachableO.of_mul_left {R : Type*} [Monoid R] {E : ExtAlgebra R} {F : Set R}
    {e f : E.O} (h : IsReachableO E F (e * f)) : IsReachableO E F f := by
  obtain ⟨r, g, hgr⟩ := h
  exact ⟨r, g * e, hgr⟩

theorem IsReachableO.of_mul_right {R : Type*} [Monoid R] {E : ExtAlgebra R} {F : Set R}
    {e f : E.O} (h : IsReachableO E F (e * f)) : IsReachableO E F e := by
  obtain ⟨r, g, hgr⟩ := h
  exact ⟨f.1 r, g, hgr⟩

/-- The context preimage $\mathcal{R}_e = \{c \in \mathrm{Con}(\Sigma) \mid \psi(c) = e\}$. -/
@[expose] def preimageCtx {α R : Type*} [Monoid R] {V : VPAlphabet α} {E : ExtAlgebra R}
    (f : FreeExtHom V E) (e : E.O) : Set (Context V) :=
  { c | f.toFunO c = e }

@[simp] theorem mem_preimageCtx {α R : Type*} [Monoid R] {V : VPAlphabet α} {E : ExtAlgebra R}
    {f : FreeExtHom V E} {e : E.O} {c : Context V} :
    c ∈ preimageCtx f e ↔ f.toFunO c = e := Iff.rfl

/-- The right-stabilizer context set
$\mathcal{U}_e = \{c \in \mathrm{Con}(\Sigma) \mid e \circ \psi(c) = e\}$. -/
@[expose] def stabCtx {α R : Type*} [Monoid R] {V : VPAlphabet α} {E : ExtAlgebra R}
    (f : FreeExtHom V E) (e : E.O) : Set (Context V) :=
  { c | e * f.toFunO c = e }

@[simp] theorem mem_stabCtx {α R : Type*} [Monoid R] {V : VPAlphabet α} {E : ExtAlgebra R}
    {f : FreeExtHom V E} {e : E.O} {c : Context V} :
    c ∈ stabCtx f e ↔ e * f.toFunO c = e := Iff.rfl

/-- A morphism $(\varphi, \psi)$ is $F$-weakly-length-synchronous if $\mathcal{R}_e$ is weakly
length-synchronous for every $F$-reachable idempotent $e \in O$. -/
@[expose] def IsWeaklyLengthSynchronousHom {α R : Type*} [Monoid R] {V : VPAlphabet α}
    {E : ExtAlgebra R} (f : FreeExtHom V E) (F : Set R) : Prop :=
  ∀ e : E.O, IsReachableO E F e → e * e = e → IsWeaklyLengthSynchronousSet (preimageCtx f e)

/-- A VPL $L \subseteq \Sigma^\triangle$ is *weakly length-synchronous* if its syntactic morphism
$(\varphi_L, \psi_L)$ is $\varphi_L(L)$-weakly-length-synchronous. -/
@[expose] def IsWeaklyLengthSynchronousVPL {α : Type*} (V : VPAlphabet α) (L : Language α) : Prop :=
  IsWeaklyLengthSynchronousHom (syntacticHom V L)
    ((syntacticHom V L).toFunR '' { w : WellMatchedWord V | w.val ∈ L })

theorem isWeaklyLengthSynchronousVPL_iff {α : Type*} {V : VPAlphabet α} {L : Language α} :
    IsWeaklyLengthSynchronousVPL V L ↔
      ∀ e : (syntacticExtAlgebra V L).O,
        IsReachableO (syntacticExtAlgebra V L)
          ((syntacticHom V L).toFunR '' { w : WellMatchedWord V | w.val ∈ L }) e →
        e * e = e →
        ∀ c₁ : Context V, (syntacticHom V L).toFunO c₁ = e →
          ∀ c₂ : Context V, (syntacticHom V L).toFunO c₂ = e →
            0 < c₁.delta → 0 < c₂.delta →
            (c₁.left = c₂.left → c₁.right.length = c₂.right.length) ∧
            (c₁.right = c₂.right → c₁.left.length = c₂.left.length) := Iff.rfl

/-- A morphism $(\varphi, \psi)$ is $F$-length-synchronous if $\mathcal{R}_e$ is length-synchronous
for every $F$-reachable idempotent $e \in O$. -/
@[expose] def IsLengthSynchronousHom {α R : Type*} [Monoid R] {V : VPAlphabet α}
    {E : ExtAlgebra R} (f : FreeExtHom V E) (F : Set R) : Prop :=
  ∀ e : E.O, IsReachableO E F e → e * e = e → IsLengthSynchronousSet (preimageCtx f e)

/-- A VPL $L \subseteq \Sigma^\triangle$ is *length-synchronous* if its syntactic morphism
$(\varphi_L, \psi_L)$ is $\varphi_L(L)$-length-synchronous. -/
@[expose] def IsLengthSynchronousVPL {α : Type*} (V : VPAlphabet α) (L : Language α) : Prop :=
  IsLengthSynchronousHom (syntacticHom V L)
    ((syntacticHom V L).toFunR '' { w : WellMatchedWord V | w.val ∈ L })

theorem isLengthSynchronousVPL_iff {α : Type*} {V : VPAlphabet α} {L : Language α} :
    IsLengthSynchronousVPL V L ↔
      IsLengthSynchronousHom (syntacticHom V L)
        ((syntacticHom V L).toFunR '' { w : WellMatchedWord V | w.val ∈ L }) := Iff.rfl

theorem isLengthSynchronousVPL_iff_expanded {α : Type*} {V : VPAlphabet α} {L : Language α} :
    IsLengthSynchronousVPL V L ↔
      ∀ e : (syntacticExtAlgebra V L).O,
        IsReachableO (syntacticExtAlgebra V L)
          ((syntacticHom V L).toFunR '' { w : WellMatchedWord V | w.val ∈ L }) e →
        e * e = e →
        ∀ c₁ ∈ preimageCtx (syntacticHom V L) e, ∀ c₂ ∈ preimageCtx (syntacticHom V L) e,
          0 < c₁.delta → 0 < c₂.delta →
          c₁.left.length * c₂.right.length = c₂.left.length * c₁.right.length := Iff.rfl

theorem IsLengthSynchronousHom.weakly {α R : Type*} [Monoid R] {V : VPAlphabet α}
    {E : ExtAlgebra R} {f : FreeExtHom V E} {F : Set R} (h : IsLengthSynchronousHom f F) :
    IsWeaklyLengthSynchronousHom f F := fun e hreach hidem => (h e hreach hidem).weakly

theorem IsLengthSynchronousVPL.weakly {α : Type*} {V : VPAlphabet α} {L : Language α}
    (h : IsLengthSynchronousVPL V L) : IsWeaklyLengthSynchronousVPL V L :=
  IsLengthSynchronousHom.weakly h

/-- Helper: positive powers stay in a subsemigroup. -/
theorem pow_mem_subsemigroup {M : Type*} [Monoid M] {P : Set M}
    (hmul : ∀ x ∈ P, ∀ y ∈ P, x * y ∈ P) {x : M} (hx : x ∈ P) :
    ∀ k : ℕ, 0 < k → x ^ k ∈ P
  | 0, hk => absurd hk (Nat.not_lt_zero 0)
  | 1, _ => by simpa using hx
  | k + 2, _ => by
    rw [pow_succ]
    exact hmul _ (pow_mem_subsemigroup hmul hx (k + 1) (Nat.succ_pos k)) _ hx

theorem context_pow_delta {α : Type*} {V : VPAlphabet α} (c : Context V) (k : ℕ) :
    (c ^ k).delta = (k : ℤ) * c.delta := by
  induction k with
  | zero => simp [Context.delta_eq c]
  | succ k ih =>
    rw [pow_succ', Context.delta_mul, ih]
    push_cast; ring


end Papers.arxiv_2302_13116
