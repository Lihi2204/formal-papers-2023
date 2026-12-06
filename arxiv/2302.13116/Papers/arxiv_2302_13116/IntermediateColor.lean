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

public import Papers.arxiv_2302_13116.IntermediateOracle
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stair Coloring and Finite Ext-Algebra Recognition of `N_e` (Section 5.4)

This module proves the coloring and VPL-recognition infrastructure used in Lemma `L intermediate N`
(`longversion.tex:5704–5946`) of *"The $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages"*
(Göller & Grosshans, `arXiv:2302.13116`):

* Monoid-homomorphism, injectivity, and stair-splitting properties of `colorContext` and
  `daggerWord`.
* `daggerWord_factor_middle`: factoring `((A * B * C).apply z).val = daggerWord d` along
  call/return-delimited colored contexts.
* Finite $\mathrm{Ext}$-algebra recognition (`isVPL_langNeHom`) showing that $N_e$ is a VPL
  whenever all positive-height contexts in $\mathcal{U}_e$ have bounded hills.

## Main results

* `colorContext_mul`, `colorContext_injective`, `daggerWord_injective`
* `stairFactor_split_prefix_of_color`, `daggerWord_factor_middle`
* `isVPL_langNeHom`
-/

public section

namespace Papers.arxiv_2302_13116

open Cslib

/-! ### Homomorphism, injectivity, and stair-splitting properties of `colorContext` -/

theorem colorStair_eq_colorContext {α : Type*} {V : VPAlphabet α} (s : StairFactorization V) :
    colorContext s.toContext = colorStair s := by
  rw [colorContext_eq]
  exact congrArg colorStair (stairFactorization_unique (stairFactor_toContext s.toContext))

theorem colorStair_compose {α : Type*} {V : VPAlphabet α} (s₁ s₂ : StairFactorization V) :
    colorStair (s₁.compose s₂) = colorStair s₁ * colorStair s₂ := by
  induction s₁ with
  | base x y =>
    cases s₂ with
    | base x' y' =>
      have hcmp : (StairFactorization.base x y).compose (.base x' y') =
          .base (x * x') (y' * y) := by
        apply stairFactorization_unique
        rw [StairFactorization.toContext_compose]
        apply Context.ext <;>
          simp [WellMatchedWord.mul_val]
      rw [hcmp]
      apply Context.ext <;>
        simp [tildeWord_eq_map, barWord_eq_map, WellMatchedWord.mul_val,
          List.map_append]
    | step x' y' a b ha hb rest =>
      have hcmp : (StairFactorization.base x y).compose (.step x' y' a b ha hb rest) =
          .step (x * x') (y' * y) a b ha hb rest := by
        apply stairFactorization_unique
        rw [StairFactorization.toContext_compose]
        apply Context.ext <;>
          simp [
            WellMatchedWord.mul_val, List.append_assoc]
      rw [hcmp]
      apply Context.ext <;>
        simp [tildeWord_eq_map, barWord_eq_map,
          WellMatchedWord.mul_val, List.map_append, List.append_assoc]
  | step x y a b ha hb rest ih =>
    have hcmp : (StairFactorization.step x y a b ha hb rest).compose s₂ =
        .step x y a b ha hb (rest.compose s₂) := by
      apply stairFactorization_unique
      rw [StairFactorization.toContext_compose]
      simp [StairFactorization.toContext_compose, mul_assoc]
    rw [hcmp]
    simp only [colorStair_step, ih, mul_assoc]

theorem colorContext_mul {α : Type*} {V : VPAlphabet α} (c₁ c₂ : Context V) :
    colorContext (c₁ * c₂) = colorContext c₁ * colorContext c₂ := by
  rw [colorContext_eq, stairFactor_mul, colorStair_compose]; rfl

theorem colorContext_one {α : Type*} {V : VPAlphabet α} :
    colorContext (1 : Context V) = 1 := by
  have h1 : (1 : Context V) = (StairFactorization.base 1 1).toContext := by
    ext <;> rfl
  rw [h1, colorStair_eq_colorContext]
  apply Context.ext <;> rfl

theorem colorContext_pow {α : Type*} {V : VPAlphabet α} (c : Context V) (k : ℕ) :
    colorContext (c ^ k) = colorContext c ^ k := by
  induction k with
  | zero => exact colorContext_one
  | succ k ih => rw [pow_succ, pow_succ, colorContext_mul (c ^ k) c, ih]

theorem colorContext_ofPair {α : Type*} {V : VPAlphabet α} (x y : WellMatchedWord V) :
    colorContext (Context.ofPair x y) =
      Context.ofPair ⟨tildeWord x.val, wellMatched_tildeWord V x.val⟩
        ⟨barWord y.val, wellMatched_barWord V y.val⟩ := by
  have h : Context.ofPair x y = (StairFactorization.base x y).toContext := rfl
  rw [h, colorStair_eq_colorContext]; rfl

theorem colorContext_ofCallRet {α : Type*} {V : VPAlphabet α} {a b : α}
    (ha : V.IsCall a) (hb : V.IsRet b) :
    colorContext (Context.ofCallRet ha hb) =
      Context.ofCallRet (V := upsilonVPAlphabet V) (a := .orig a) (b := .orig b)
        (show (upsilonVPAlphabet V).IsCall (.orig a) from ha)
        (show (upsilonVPAlphabet V).IsRet (.orig b) from hb) := by
  have h : Context.ofCallRet ha hb =
      (StairFactorization.step 1 1 a b ha hb (.base 1 1)).toContext := by
    apply Context.ext <;> simp
  rw [h, colorStair_eq_colorContext]
  apply Context.ext <;>
    simp [tildeWord_eq_map, barWord_eq_map]

theorem colorContext_lengths {α : Type*} {V : VPAlphabet α} (c : Context V) :
    (colorContext c).left.length = c.left.length ∧
    (colorContext c).right.length = c.right.length := by
  simpa only [colorContext_eq, stairFactor_toContext] using colorStair_lengths (stairFactor c)

theorem colorContext_delta {α : Type*} {V : VPAlphabet α} (c : Context V) :
    (colorContext c).delta = c.delta := by
  simpa only [colorContext_eq, stairFactor_toContext] using colorStair_delta (stairFactor c)

theorem colorContext_chars {α : Type*} {V : VPAlphabet α} (c : Context V) :
    (∀ u ∈ (colorContext c).left,
      (∃ a, u = .tilde a) ∨ (∃ a, u = .orig a ∧ V.IsCall a)) ∧
    (∀ v ∈ (colorContext c).right,
      (∃ b, v = .bar b) ∨ (∃ b, v = .orig b ∧ V.IsRet b)) :=
  colorStair_chars (stairFactor c)

theorem colorContext_uncolor {α : Type*} {V : VPAlphabet α} (c : Context V) :
    (colorContext c).left.map uncolorLeftLetter = c.left.map some ∧
    (colorContext c).right.map uncolorRightLetter = c.right.map some := by
  simpa only [colorContext_eq, stairFactor_toContext] using colorStair_uncolor (stairFactor c)

theorem colorContext_injective {α : Type*} {V : VPAlphabet α} :
    Function.Injective (colorContext (V := V)) := by
  intro c₁ c₂ h
  have hL : c₁.left.map some = c₂.left.map some := by
    rw [← (colorContext_uncolor c₁).1, ← (colorContext_uncolor c₂).1, h]
  have hR : c₁.right.map some = c₂.right.map some := by
    rw [← (colorContext_uncolor c₁).2, ← (colorContext_uncolor c₂).2, h]
  exact Context.ext
    (List.map_injective_iff.mpr (Option.some_injective α) hL)
    (List.map_injective_iff.mpr (Option.some_injective α) hR)

/-- Left-colored and right-colored letter sets in $\Upsilon$ are disjoint. -/
theorem left_right_upsilon_disjoint {α : Type*} {V : VPAlphabet α} {x : UpsilonAlpha α}
    (hL : (∃ a, x = .tilde a) ∨ (∃ a, x = .orig a ∧ V.IsCall a))
    (hR : (∃ b, x = .bar b) ∨ (∃ b, x = .orig b ∧ V.IsRet b)) : False := by
  rcases hL with ⟨a, rfl⟩ | ⟨a, rfl, ha⟩ <;> rcases hR with ⟨b, h⟩ | ⟨b, h, hb⟩
  · cases h
  · cases h
  · cases h
  · injection h with hab; subst hab
    change V.kind a = .call at ha; change V.kind a = .ret at hb; rw [ha] at hb; cases hb

theorem daggerWord_wellMatched {α : Type*} {V : VPAlphabet α} (c : Context V) :
    WellMatched (upsilonVPAlphabet V) (daggerWord c) :=
  (colorContext c).wellMatched

theorem daggerWord_injective {α : Type*} {V : VPAlphabet α} :
    Function.Injective (daggerWord (V := V)) := by
  intro c₁ c₂ h
  have hlen : (colorContext c₁).left.length = (colorContext c₂).left.length := by
    by_contra hne
    wlog hlt : (colorContext c₁).left.length < (colorContext c₂).left.length generalizing c₁ c₂
    · exact this h.symm (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
    have hget := congrArg (fun l => l[(colorContext c₁).left.length]?) h
    have hr_pos : 0 < (colorContext c₁).right.length := by
      have htot := congrArg List.length h
      simp only [daggerWord_eq, List.length_append] at htot; omega
    have h1 : (daggerWord c₁)[(colorContext c₁).left.length]? =
        some ((colorContext c₁).right[0]'hr_pos) := by
      rw [daggerWord_eq]
      rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_eq_getElem hr_pos]
    have h2 : (daggerWord c₂)[(colorContext c₁).left.length]? =
        some ((colorContext c₂).left[(colorContext c₁).left.length]'hlt) := by
      rw [daggerWord_eq]
      rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
    rw [h1, h2] at hget
    injection hget with hxeq
    exact left_right_upsilon_disjoint
      ((colorContext_chars c₂).1 _ (List.getElem_mem _))
      (hxeq ▸ (colorContext_chars c₁).2 _ (List.getElem_mem _))
  have ⟨hL, hR⟩ := List.append_inj h hlen
  exact colorContext_injective (Context.ext hL hR)

theorem daggerWord_ne_nil_of_delta_pos {α : Type*} {V : VPAlphabet α} {c : Context V}
    (hd : 0 < c.delta) : daggerWord c ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  simp only [daggerWord_eq, List.length_append, List.length_nil, (colorContext_lengths c).1,
    (colorContext_lengths c).2] at hlen
  have := (c.lengths_pos_of_delta_pos hd).1
  omega

/-- Auxiliary: split `tildeWord x ++ [.orig a] ++ r` vs `u ++ (.orig a' :: v)` when `u` contains
no `.orig (call)` letters, yielding `u = tildeWord x`. -/
private theorem tilde_prefix_eq_of_no_call {α : Type*} {V : VPAlphabet α}
    {x : List α} {a a' : α} (ha : V.IsCall a) (_ : V.IsCall a')
    {r u v : List (UpsilonAlpha α)}
    (heq : tildeWord x ++ [.orig a] ++ r = u ++ (.orig a' :: v))
    (hu_no_call : ∀ z ∈ u, ¬ (upsilonVPAlphabet V).IsCall z) :
    u = tildeWord x ∧ a = a' ∧ r = v := by
  have hlen : u.length = (tildeWord x).length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hget := congrArg (fun l => l[u.length]?) heq
      rw [List.append_assoc, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt,
        List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at hget
      injection hget with hEq
      have hmem : (tildeWord x)[u.length]'hlt ∈ tildeWord x := List.getElem_mem _
      rw [hEq] at hmem
      simp only [tildeWord_eq_map, List.mem_map] at hmem
      obtain ⟨_, _, hcontra⟩ := hmem
      cases hcontra
    · have hget := congrArg (fun l => l[(tildeWord x).length]?) heq
      rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self,
        List.singleton_append, List.getElem?_cons_zero, List.getElem?_append_left hgt,
        List.getElem?_eq_getElem hgt] at hget
      injection hget with hEq
      have hmem : .orig a ∈ u := by rw [hEq]; exact List.getElem_mem _
      exact hu_no_call (.orig a) hmem ha
  have heq' : tildeWord x ++ (.orig a :: r) = u ++ (.orig a' :: v) := by
    simpa [List.append_assoc] using heq
  have ⟨h1, h2⟩ := List.append_inj heq' hlen.symm
  have ⟨h3, h4⟩ := List.cons.inj h2
  exact ⟨h1.symm, UpsilonAlpha.orig.inj h3, h4⟩

/-- Dual helper for `barWord y` suffixes after a return letter `.orig b`. -/
private theorem bar_suffix_eq_of_no_ret {α : Type*} {V : VPAlphabet α}
    {y : List α} {b b' : α} (hb : V.IsRet b) (_ : V.IsRet b')
    {r u v : List (UpsilonAlpha α)}
    (heq : r ++ [.orig b] ++ barWord y = (u ++ [.orig b']) ++ v)
    (hv_no_ret : ∀ z ∈ v, ¬ (upsilonVPAlphabet V).IsRet z) :
    v = barWord y ∧ b = b' ∧ r = u := by
  have hrev : (barWord y).reverse ++ (.orig b :: r.reverse) =
      v.reverse ++ (.orig b' :: u.reverse) := by
    have h1 := congrArg List.reverse heq
    simp only [List.reverse_append, List.reverse_singleton, List.append_assoc] at h1
    simpa only [List.singleton_append] using h1
  have hlen : v.reverse.length = (barWord y).reverse.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hget := congrArg (fun l => l[v.reverse.length]?) hrev
      rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt,
        List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at hget
      injection hget with hEq
      have hmem : .orig b' ∈ (barWord y).reverse := by rw [← hEq]; exact List.getElem_mem _
      rw [List.mem_reverse] at hmem
      simp only [barWord_eq_map, List.mem_map] at hmem
      obtain ⟨_, _, hcontra⟩ := hmem
      cases hcontra
    · have hget := congrArg (fun l => l[(barWord y).reverse.length]?) hrev
      rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
        List.getElem?_append_left hgt, List.getElem?_eq_getElem hgt] at hget
      injection hget with hEq
      have hmem : .orig b ∈ v.reverse := by rw [hEq]; exact List.getElem_mem _
      rw [List.mem_reverse] at hmem
      exact hv_no_ret (.orig b) hmem hb
  have ⟨h1, h2⟩ := List.append_inj hrev hlen.symm
  have ⟨h3, h4⟩ := List.cons.inj h2
  exact ⟨List.reverse_injective h1.symm, UpsilonAlpha.orig.inj h3, List.reverse_injective h4⟩

/-- Stair-splitting lemma for colored contexts: if `colorStair s = c₁ * c₂` where `c₂.left`
begins with `.orig a` (a call) and `c₂.right` ends with `.orig b` (a return), then `s.toContext`
factors as `d₁ * d₂` with `colorContext d₁ = c₁` and `colorContext d₂ = c₂`. -/
theorem stairFactor_split_prefix_of_color {α : Type*} {V : VPAlphabet α}
    (s : StairFactorization V) (c₁ c₂ : Context (upsilonVPAlphabet V))
    (heq : colorStair s = c₁ * c₂)
    (hc₂L : ∃ a restL, V.IsCall a ∧ c₂.left = .orig a :: restL)
    (hc₂R : ∃ b restR, V.IsRet b ∧ c₂.right = restR ++ [.orig b]) :
    ∃ d₁ d₂ : Context V, s.toContext = d₁ * d₂ ∧ colorContext d₁ = c₁ ∧ colorContext d₂ = c₂ := by
  induction s generalizing c₁ with
  | base x y =>
    exfalso
    obtain ⟨a, restL, ha, hL⟩ := hc₂L
    have hmem : UpsilonAlpha.orig a ∈ (colorStair (StairFactorization.base x y)).left := by
      rw [heq, Context.mul_left, hL]; simp
    simp only [colorStair_base, Context.ofPair_left,
      tildeWord_eq_map, List.mem_map] at hmem
    obtain ⟨_, _, hc⟩ := hmem
    cases hc
  | step x y a b ha hb rest ih =>
    have hchars := colorStair_chars (.step x y a b ha hb rest)
    have hc₁_no_ret : ∀ z ∈ c₁.left, ¬ (upsilonVPAlphabet V).IsRet z := by
      intro z hz hret
      have hmem : z ∈ (colorStair (.step x y a b ha hb rest)).left := by
        rw [heq, Context.mul_left]; exact List.mem_append_left _ hz
      rcases hchars.1 z hmem with ⟨u, rfl⟩ | ⟨u, rfl, huc⟩
      · cases hret
      · change V.kind u = .call at huc; change V.kind u = .ret at hret; rw [huc] at hret; cases hret
    have hc₁_no_call_r : ∀ z ∈ c₁.right, ¬ (upsilonVPAlphabet V).IsCall z := by
      intro z hz hcall
      have hmem : z ∈ (colorStair (.step x y a b ha hb rest)).right := by
        rw [heq, Context.mul_right]; exact List.mem_append_right _ hz
      rcases hchars.2 z hmem with ⟨u, rfl⟩ | ⟨u, rfl, hur⟩
      · cases hcall
      · change V.kind u = .ret at hur; change V.kind u = .call at hcall; rw [hur] at hcall
        cases hcall
    have hL_eq : tildeWord x.val ++ [.orig a] ++ (colorStair rest).left = c₁.left ++ c₂.left := by
      simpa [List.append_assoc] using
        congrArg Context.left heq
    have hR_eq : (colorStair rest).right ++ [.orig b] ++ barWord y.val = c₂.right ++ c₁.right := by
      simpa [List.append_assoc] using
        congrArg Context.right heq
    by_cases hd0 : c₁.delta = 0
    · have hc₁_no_call : ∀ z ∈ c₁.left, ¬ (upsilonVPAlphabet V).IsCall z := by
        intro z hz hcall
        have hhd : 0 < heightDelta (upsilonVPAlphabet V) c₁.left := by
          obtain ⟨p, q, hpq⟩ := List.append_of_mem hz
          have hnn : ∀ l : List (UpsilonAlpha α),
              (∀ u ∈ l, ¬ (upsilonVPAlphabet V).IsRet u) →
              0 ≤ heightDelta (upsilonVPAlphabet V) l := by
            intro l hl
            induction l with
            | nil => exact WellMatched.nil.heightDelta_eq_zero.ge
            | cons u us ihu =>
              rw [heightDelta_cons]
              have hu := hl u List.mem_cons_self
              have hus := ihu fun w hw => hl w (List.mem_cons_of_mem _ hw)
              cases hk : (upsilonVPAlphabet V).kind u with
              | call => rw [(upsilonVPAlphabet V).letterDelta_call hk]; omega
              | int => rw [(upsilonVPAlphabet V).letterDelta_int hk]; omega
              | ret => exact absurd hk hu
          rw [hpq, heightDelta_append, heightDelta_cons,
            (upsilonVPAlphabet V).letterDelta_call hcall]
          have hp := hnn p fun u hu => hc₁_no_ret u (by rw [hpq]; simp [hu])
          have hq := hnn q fun u hu => hc₁_no_ret u (by rw [hpq]; simp [hu])
          omega
        rw [Context.delta_eq] at hd0; omega
      have hc₁_no_ret_r : ∀ z ∈ c₁.right, ¬ (upsilonVPAlphabet V).IsRet z := by
        intro z hz hret
        have hhd_neg : heightDelta (upsilonVPAlphabet V) c₁.right < 0 := by
          obtain ⟨p, q, hpq⟩ := List.append_of_mem hz
          have hnp : ∀ l : List (UpsilonAlpha α),
              (∀ u ∈ l, ¬ (upsilonVPAlphabet V).IsCall u) →
              heightDelta (upsilonVPAlphabet V) l ≤ 0 := by
            intro l hl
            induction l with
            | nil => exact WellMatched.nil.heightDelta_eq_zero.le
            | cons u us ihu =>
              rw [heightDelta_cons]
              have hu := hl u List.mem_cons_self
              have hus := ihu fun w hw => hl w (List.mem_cons_of_mem _ hw)
              cases hk : (upsilonVPAlphabet V).kind u with
              | call => exact absurd hk hu
              | int => rw [(upsilonVPAlphabet V).letterDelta_int hk]; omega
              | ret => rw [(upsilonVPAlphabet V).letterDelta_ret hk]; omega
          rw [hpq, heightDelta_append, heightDelta_cons,
            (upsilonVPAlphabet V).letterDelta_ret hret]
          have hp := hnp p fun u hu => hc₁_no_call_r u (by rw [hpq]; simp [hu])
          have hq := hnp q fun u hu => hc₁_no_call_r u (by rw [hpq]; simp [hu])
          omega
        have htot := c₁.wellMatched.heightDelta_eq_zero
        rw [heightDelta_append] at htot
        rw [Context.delta_eq] at hd0; omega
      obtain ⟨a', restL, ha', hL2⟩ := hc₂L
      obtain ⟨b', restR, hb', hR2⟩ := hc₂R
      rw [hL2] at hL_eq
      rw [hR2] at hR_eq
      obtain ⟨huL, rfl, hrestL⟩ := tilde_prefix_eq_of_no_call ha ha' hL_eq hc₁_no_call
      obtain ⟨hvR, rfl, hrestR⟩ := bar_suffix_eq_of_no_ret hb hb' hR_eq hc₁_no_ret_r
      refine ⟨Context.ofPair x y, Context.ofCallRet ha hb * rest.toContext, by
        simp [mul_assoc], ?_, ?_⟩
      · rw [colorContext_ofPair]
        exact Context.ext huL.symm hvR.symm
      · rw [colorContext_mul, colorContext_ofCallRet, colorStair_eq_colorContext]
        apply Context.ext
        · simp [hL2, hrestL]
        · simp [hR2, hrestR]
    · have hd_pos : 0 < c₁.delta := by have := c₁.delta_nonneg; omega
      have hcall_c₁ : ∃ z ∈ c₁.left, (upsilonVPAlphabet V).IsCall z :=
        exists_call_of_heightDelta_pos (by rwa [← Context.delta_eq])
      have hret_c₁ : ∃ z ∈ c₁.right, (upsilonVPAlphabet V).IsRet z := by
        have htot := c₁.wellMatched.heightDelta_eq_zero
        rw [heightDelta_append] at htot
        rw [Context.delta_eq] at hd_pos
        exact exists_ret_of_heightDelta_neg (by omega)
      -- Split `c₁.left` at its first call letter and `c₁.right` at its last return letter
      have hsplitL : ∃ p₁ q₁ a₁, V.IsCall a₁ ∧ c₁.left = p₁ ++ (.orig a₁ :: q₁) ∧
          ∀ z ∈ p₁, ¬ (upsilonVPAlphabet V).IsCall z := by
        have haux : ∀ l : List (UpsilonAlpha α),
            (∀ z ∈ l, (∃ u, z = .tilde u) ∨ (∃ u, z = .orig u ∧ V.IsCall u)) →
            (∃ z ∈ l, (upsilonVPAlphabet V).IsCall z) →
            ∃ p q a₁, V.IsCall a₁ ∧ l = p ++ (.orig a₁ :: q) ∧
              ∀ z ∈ p, ¬ (upsilonVPAlphabet V).IsCall z := by
          intro l hl hex
          induction l with
          | nil => obtain ⟨_, h, _⟩ := hex; cases h
          | cons z zs ihz =>
            rcases hl z List.mem_cons_self with ⟨u, rfl⟩ | ⟨u, rfl, hu⟩
            · have hex' : ∃ w ∈ zs, (upsilonVPAlphabet V).IsCall w := by
                obtain ⟨w, hw, hwc⟩ := hex
                rcases List.mem_cons.mp hw with rfl | hws
                · cases hwc
                · exact ⟨w, hws, hwc⟩
              obtain ⟨p, q, a₁, ha₁, hzs, hnp⟩ :=
                ihz (fun w hw => hl w (List.mem_cons_of_mem _ hw)) hex'
              refine ⟨.tilde u :: p, q, a₁, ha₁, by simp [hzs], fun w hw hwc => ?_⟩
              rcases List.mem_cons.mp hw with rfl | hwp
              · cases hwc
              · exact hnp w hwp hwc
            · exact ⟨[], zs, u, hu, rfl, fun _ h => by cases h⟩
        exact haux c₁.left (fun z hz => hchars.1 z (by rw [heq, Context.mul_left]; simp [hz]))
          hcall_c₁
      have hsplitR : ∃ p₂ q₂ b₁, V.IsRet b₁ ∧ c₁.right = (p₂ ++ [.orig b₁]) ++ q₂ ∧
          ∀ z ∈ q₂, ¬ (upsilonVPAlphabet V).IsRet z := by
        have haux : ∀ l : List (UpsilonAlpha α),
            (∀ z ∈ l, (∃ u, z = .bar u) ∨ (∃ u, z = .orig u ∧ V.IsRet u)) →
            (∃ z ∈ l, (upsilonVPAlphabet V).IsRet z) →
            ∃ p q b₁, V.IsRet b₁ ∧ l = p ++ (.orig b₁ :: q) ∧
              ∀ z ∈ p, ¬ (upsilonVPAlphabet V).IsRet z := by
          intro l hl hex
          induction l with
          | nil => obtain ⟨_, h, _⟩ := hex; cases h
          | cons z zs ihz =>
            rcases hl z List.mem_cons_self with ⟨u, rfl⟩ | ⟨u, rfl, hu⟩
            · have hex' : ∃ w ∈ zs, (upsilonVPAlphabet V).IsRet w := by
                obtain ⟨w, hw, hwr⟩ := hex
                rcases List.mem_cons.mp hw with rfl | hws
                · cases hwr
                · exact ⟨w, hws, hwr⟩
              obtain ⟨p, q, b₁, hb₁, hzs, hnp⟩ :=
                ihz (fun w hw => hl w (List.mem_cons_of_mem _ hw)) hex'
              refine ⟨.bar u :: p, q, b₁, hb₁, by simp [hzs], fun w hw hwr => ?_⟩
              rcases List.mem_cons.mp hw with rfl | hwp
              · cases hwr
              · exact hnp w hwp hwr
            · exact ⟨[], zs, u, hu, rfl, fun _ h => by cases h⟩
        obtain ⟨p, q, b₁, hb₁, hrev, hnp⟩ := haux c₁.right.reverse
          (fun z hz => hchars.2 z (by
            rw [heq, Context.mul_right]; exact List.mem_append_right _ (List.mem_reverse.mp hz)))
          (let ⟨z, hz, hzr⟩ := hret_c₁; ⟨z, List.mem_reverse.mpr hz, hzr⟩)
        refine ⟨q.reverse, p.reverse, b₁, hb₁, ?_, fun z hz => hnp z (List.mem_reverse.mp hz)⟩
        have h1 := congrArg List.reverse hrev
        simp only [List.reverse_reverse, List.reverse_append, List.reverse_cons,
          List.append_assoc] at h1
        simpa [List.append_assoc] using h1
      obtain ⟨p₁, q₁, a₁, ha₁, hc₁L, hp₁⟩ := hsplitL
      obtain ⟨p₂, q₂, b₁, hb₁, hc₁R, hq₂⟩ := hsplitR
      have hL_eq' : tildeWord x.val ++ [.orig a] ++ (colorStair rest).left =
          p₁ ++ (.orig a₁ :: (q₁ ++ c₂.left)) := by
        simpa [hc₁L, List.append_assoc] using hL_eq
      obtain ⟨hp₁_eq, rfl, hrestL⟩ := tilde_prefix_eq_of_no_call ha ha₁ hL_eq' hp₁
      have hR_eq' : (colorStair rest).right ++ [.orig b] ++ barWord y.val =
          ((c₂.right ++ p₂) ++ [.orig b₁]) ++ q₂ := by
        simpa [hc₁R, List.append_assoc] using hR_eq
      obtain ⟨hq₂_eq, rfl, hrestR⟩ := bar_suffix_eq_of_no_ret hb hb₁ hR_eq' hq₂
      have hwm_q1p2 : WellMatched (upsilonVPAlphabet V) (q₁ ++ p₂) := by
        have h1 : WellMatched (upsilonVPAlphabet V)
            (tildeWord x.val ++ ([.orig a] ++ (q₁ ++ p₂) ++ [.orig b]) ++ barWord y.val) := by
          have hc1_eq : c₁.left ++ c₁.right =
              tildeWord x.val ++ ([.orig a] ++ (q₁ ++ p₂) ++ [.orig b]) ++ barWord y.val := by
            rw [hc₁L, hc₁R, hp₁_eq, hq₂_eq]; simp [List.append_assoc]
          exact hc1_eq ▸ c₁.wellMatched
        have h2 := (wellMatched_tildeWord V x.val).of_append_left
          ((wellMatched_barWord V y.val).of_append_right h1)
        have hhd0 : heightDelta (upsilonVPAlphabet V) (q₁ ++ p₂) = 0 := by
          have hhd := h2.heightDelta_eq_zero
          rw [heightDelta_append, heightDelta_append, heightDelta_singleton,
            heightDelta_singleton, (upsilonVPAlphabet V).letterDelta_call (a := .orig a) ha,
            (upsilonVPAlphabet V).letterDelta_ret (a := .orig b) hb] at hhd
          omega
        have hq1_nn : ∀ z ∈ q₁, 0 ≤ (upsilonVPAlphabet V).letterDelta z := by
          intro z hz
          have hmem : z ∈ (colorStair (.step x y a b ha hb rest)).left := by
            rw [heq, Context.mul_left, hc₁L]; simp [hz]
          rcases hchars.1 z hmem with ⟨u, rfl⟩ | ⟨u, rfl, hu⟩
          · rw [(upsilonVPAlphabet V).letterDelta_int (by rfl)]
          · rw [(upsilonVPAlphabet V).letterDelta_call (a := .orig u) hu]; omega
        have hp2_np : ∀ z ∈ p₂, (upsilonVPAlphabet V).letterDelta z ≤ 0 := by
          intro z hz
          have hmem : z ∈ (colorStair (.step x y a b ha hb rest)).right := by
            rw [heq, Context.mul_right, hc₁R]; simp [hz]
          rcases hchars.2 z hmem with ⟨u, rfl⟩ | ⟨u, rfl, hu⟩
          · rw [(upsilonVPAlphabet V).letterDelta_int (by rfl)]
          · rw [(upsilonVPAlphabet V).letterDelta_ret (a := .orig u) hu]; omega
        have hsum_nn : ∀ l : List (UpsilonAlpha α),
            (∀ z ∈ l, 0 ≤ (upsilonVPAlphabet V).letterDelta z) →
            0 ≤ heightDelta (upsilonVPAlphabet V) l := fun l hl => by
          induction l with
          | nil => simp
          | cons z zs ih =>
            rw [heightDelta_cons]
            have := hl z List.mem_cons_self
            have := ih fun w hw => hl w (List.mem_cons_of_mem _ hw); omega
        have hsum_np : ∀ l : List (UpsilonAlpha α),
            (∀ z ∈ l, (upsilonVPAlphabet V).letterDelta z ≤ 0) →
            heightDelta (upsilonVPAlphabet V) l ≤ 0 := fun l hl => by
          induction l with
          | nil => simp
          | cons z zs ih =>
            rw [heightDelta_cons]
            have := hl z List.mem_cons_self
            have := ih fun w hw => hl w (List.mem_cons_of_mem _ hw); omega
        rw [wellMatched_iff_heightDelta]
        refine ⟨hhd0, fun p s hps => ?_⟩
        by_cases hlen : p.length ≤ q₁.length
        · have hsub : ∀ z ∈ p, z ∈ q₁ := fun z hz => by
            have htk := congrArg (List.take p.length) hps
            rw [List.take_left, List.take_append_of_le_length hlen] at htk
            rw [← htk] at hz; exact List.mem_of_mem_take hz
          exact hsum_nn p fun z hz => hq1_nn z (hsub z hz)
        · have hlen' : q₁.length ≤ p.length := Nat.le_of_not_le hlen
          have hsub : ∀ z ∈ s, z ∈ p₂ := fun z hz => by
            have hdr := congrArg (List.drop p.length) hps
            simp only [List.drop_append, List.drop_eq_nil_of_le hlen', List.nil_append,
              Nat.sub_self, List.drop_zero, List.drop_length] at hdr
            rw [← hdr] at hz; exact List.mem_of_mem_drop hz
          have hs_np := hsum_np s fun z hz => hp2_np z (hsub z hz)
          have hps_d := congrArg (heightDelta (upsilonVPAlphabet V)) hps
          rw [heightDelta_append, heightDelta_append] at hps_d
          rw [heightDelta_append] at hhd0; omega
      let c₁' : Context (upsilonVPAlphabet V) := ⟨q₁, p₂, hwm_q1p2⟩
      have hrest_eq : colorStair rest = c₁' * c₂ := Context.ext hrestL hrestR
      obtain ⟨d₁', d₂, hd_eq, hc1', hc2'⟩ := ih c₁' hrest_eq
      refine ⟨Context.ofPair x y * Context.ofCallRet ha hb * d₁', d₂,
        by simp [hd_eq, mul_assoc], ?_, hc2'⟩
      rw [colorContext_mul, colorContext_mul, colorContext_ofPair, colorContext_ofCallRet, hc1']
      apply Context.ext
      · simp [c₁', hc₁L, hp₁_eq, List.append_assoc]
      · simp [c₁', hc₁R, hq₂_eq, List.append_assoc]

/-- Factor a `daggerWord d` matching `((A * B * C).apply z).val` when `B` and `C` both start with
an original call on the left and end with an original return on the right. -/
theorem daggerWord_factor_middle {α : Type*} {V : VPAlphabet α}
    {A B C : Context (upsilonVPAlphabet V)} {z : WellMatchedWord (upsilonVPAlphabet V)}
    {d : Context V}
    (heq : ((A * B * C).apply z).val = daggerWord d)
    (hBL : ∃ a restL, V.IsCall a ∧ B.left = .orig a :: restL)
    (hBR : ∃ b restR, V.IsRet b ∧ B.right = restR ++ [.orig b])
    (hCL : ∃ a restL, V.IsCall a ∧ C.left = .orig a :: restL)
    (hCR : ∃ b restR, V.IsRet b ∧ C.right = restR ++ [.orig b]) :
    ∃ dA dB dC : Context V,
      d = dA * dB * dC ∧ colorContext dA = A ∧ colorContext dB = B ∧
      daggerWord dC = (C.apply z).val := by
  have hchars := colorContext_chars d
  have hfull : (A * B).left ++ (C.apply z).val ++ (A * B).right =
      (colorContext d).left ++ (colorContext d).right := by
    simpa [daggerWord_eq, Context.apply_val, Context.mul_left, Context.mul_right,
      List.append_assoc] using heq
  have hlo : (A * B).left.length < (colorContext d).left.length := by
    by_contra hge
    have hle : (colorContext d).left.length ≤ (A * B).left.length := by omega
    obtain ⟨a, restL, ha, hCLeq⟩ := hCL
    have hget := congrArg (fun l => l[(A * B).left.length]?) hfull
    have hl : ((A * B).left ++ (C.apply z).val ++ (A * B).right)[(A * B).left.length]? =
        some (.orig a) := by
      rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
      simp [Context.apply_val, hCLeq]
    have hidx_lt : (A * B).left.length - (colorContext d).left.length <
        (colorContext d).right.length := by
      have htot := congrArg List.length hfull
      simp only [List.length_append, Context.apply_val, hCLeq, List.length_cons] at htot; omega
    have hr : ((colorContext d).left ++ (colorContext d).right)[(A * B).left.length]? =
        some ((colorContext d).right[(A * B).left.length -
          (colorContext d).left.length]'hidx_lt) := by
      rw [List.getElem?_append_right hle, List.getElem?_eq_getElem hidx_lt]
    rw [hl, hr] at hget
    injection hget with hEq
    exact left_right_upsilon_disjoint (.inr ⟨a, rfl, ha⟩)
      (hEq ▸ hchars.2 _ (List.getElem_mem _))
  have hhi : (A * B).right.length < (colorContext d).right.length := by
    by_contra hge
    have hle : (colorContext d).right.length ≤ (A * B).right.length := by omega
    obtain ⟨b, restR, hb, hCReq⟩ := hCR
    have hrev := congrArg List.reverse hfull
    simp only [List.reverse_append, List.append_assoc] at hrev
    have hget := congrArg (fun l => l[(A * B).right.length]?) hrev
    let lhsR := (A * B).right.reverse ++ ((C.apply z).val.reverse ++ (A * B).left.reverse)
    have hl : lhsR[(A * B).right.length]? = some (.orig b) := by
      dsimp only [lhsR]
      rw [List.getElem?_append_right (by rw [List.length_reverse]), List.length_reverse,
        Nat.sub_self]
      have hCz : (C.apply z).val.reverse =
          .orig b :: (restR.reverse ++ z.val.reverse ++ C.left.reverse) := by
        simp [Context.apply_val, hCReq, List.reverse_append, List.append_assoc]
      rw [hCz, List.cons_append, List.getElem?_cons_zero]
    have hidx_lt : (A * B).right.length - (colorContext d).right.length <
        (colorContext d).left.reverse.length := by
      have htot := congrArg List.length hfull
      simp only [List.length_append, Context.apply_val, hCReq, List.length_singleton] at htot
      rw [List.length_reverse]; omega
    let rhsR := (colorContext d).right.reverse ++ (colorContext d).left.reverse
    have hr : rhsR[(A * B).right.length]? =
        some ((colorContext d).left.reverse[(A * B).right.length -
          (colorContext d).right.length]'hidx_lt) := by
      dsimp only [rhsR]
      rw [List.getElem?_append_right (by rw [List.length_reverse]; exact hle), List.length_reverse,
        List.getElem?_eq_getElem hidx_lt]
    change lhsR[(A * B).right.length]? = rhsR[(A * B).right.length]? at hget
    rw [hl, hr] at hget
    injection hget with hEq
    exact left_right_upsilon_disjoint
      (hEq ▸ hchars.1 _ (List.mem_reverse.mp (List.getElem_mem _)))
      (.inr ⟨b, rfl, hb⟩)
  let cInL := (colorContext d).left.drop (A * B).left.length
  let cInR := (colorContext d).right.take ((colorContext d).right.length - (A * B).right.length)
  have hAB_L_pref : (colorContext d).left = (A * B).left ++ cInL := by
    have htk := congrArg (List.take (A * B).left.length) hfull
    rw [List.append_assoc, List.take_left,
      List.take_append_of_le_length (le_of_lt hlo)] at htk
    exact (List.take_append_drop _ _).symm.trans (congrArg (· ++ cInL) htk.symm)
  have hAB_R_suff : (colorContext d).right = cInR ++ (A * B).right := by
    have hrev := congrArg List.reverse hfull
    simp only [List.reverse_append, List.append_assoc] at hrev
    have htk := congrArg (List.take (A * B).right.length) hrev
    rw [show (A * B).right.length = (A * B).right.reverse.length by rw [List.length_reverse],
      List.take_left, List.take_append_of_le_length
        (by rw [List.length_reverse, List.length_reverse]; exact le_of_lt hhi)] at htk
    have hrev2 := congrArg List.reverse htk
    rw [List.reverse_reverse, List.reverse_take, List.reverse_reverse,
      List.length_reverse, List.length_reverse] at hrev2
    have hdrop : (colorContext d).right.drop
        ((colorContext d).right.length - (A * B).right.length) =
        (A * B).right := hrev2.symm
    exact (List.take_append_drop _ _).symm.trans (congrArg (cInR ++ ·) hdrop)
  have hcIn_eq : cInL ++ cInR = (C.apply z).val := by
    have h1 := hfull
    rw [hAB_L_pref, hAB_R_suff] at h1
    have h2 : (C.apply z).val ++ (A * B).right = (cInL ++ cInR) ++ (A * B).right := by
      have h1' : (A * B).left ++ ((C.apply z).val ++ (A * B).right) =
          (A * B).left ++ ((cInL ++ cInR) ++ (A * B).right) := by
        simpa [List.append_assoc] using h1
      exact List.append_cancel_left h1'
    exact (List.append_cancel_right h2).symm
  let C_in : Context (upsilonVPAlphabet V) := ⟨cInL, cInR, hcIn_eq.symm ▸ (C.apply z).prop⟩
  have hcInL_start : ∃ a restL, V.IsCall a ∧ C_in.left = .orig a :: restL := by
    obtain ⟨a, restL, ha, hCLeq⟩ := hCL
    have hcInL_pos : 0 < cInL.length := by simp only [cInL, List.length_drop]; omega
    cases hcL : cInL with
    | nil => simp [hcL] at hcInL_pos
    | cons x xs =>
      have h0 := congrArg (fun l => l[0]?) hcIn_eq
      rw [hcL, List.cons_append, List.getElem?_cons_zero] at h0
      simp only [Context.apply_val, hCLeq, List.cons_append, List.getElem?_cons_zero,
        Option.some.injEq] at h0
      exact ⟨a, xs, ha, by simp only [C_in, hcL, h0]⟩
  have hcInR_end : ∃ b restR, V.IsRet b ∧ C_in.right = restR ++ [.orig b] := by
    obtain ⟨b, restR, hb, hCReq⟩ := hCR
    have hcInR_pos : 0 < cInR.length := by simp only [cInR, List.length_take]; omega
    have hne : cInR ≠ [] := List.ne_nil_of_length_pos hcInR_pos
    have hlast : cInR.getLast hne = .orig b := by
      have h1 := congrArg List.reverse hcIn_eq
      rw [List.reverse_append, ← List.dropLast_append_getLast hne, List.reverse_append,
        List.reverse_singleton, List.singleton_append, List.cons_append] at h1
      have hCz : (C.apply z).val.reverse =
          .orig b :: (restR.reverse ++ z.val.reverse ++ C.left.reverse) := by
        simp [Context.apply_val, hCReq, List.reverse_append, List.append_assoc]
      rw [hCz] at h1
      exact (List.cons.inj h1).1
    exact ⟨b, cInR.dropLast, hb, by rw [← hlast, List.dropLast_append_getLast]⟩
  have hcol_d : colorStair (stairFactor d) = A * (B * C_in) := by
    change colorContext d = A * (B * C_in)
    rw [← mul_assoc]
    exact Context.ext hAB_L_pref hAB_R_suff
  have hBC_L : ∃ a restL, V.IsCall a ∧ (B * C_in).left = .orig a :: restL := by
    obtain ⟨a, restL, ha, hBLeq⟩ := hBL
    exact ⟨a, restL ++ C_in.left, ha, by simp [Context.mul_left, hBLeq]⟩
  have hBC_R : ∃ b restR, V.IsRet b ∧ (B * C_in).right = restR ++ [.orig b] := by
    obtain ⟨b, restR, hb, hBReq⟩ := hBR
    exact ⟨b, C_in.right ++ restR, hb, by simp [Context.mul_right, hBReq, List.append_assoc]⟩
  obtain ⟨dA, dBC, hd1, hcA, hcBC⟩ :=
    stairFactor_split_prefix_of_color (stairFactor d) A (B * C_in) hcol_d hBC_L hBC_R
  rw [stairFactor_toContext] at hd1
  have hcol_dBC : colorStair (stairFactor dBC) = B * C_in := hcBC
  obtain ⟨dB, dC, hd2, hcB, hcC⟩ :=
    stairFactor_split_prefix_of_color (stairFactor dBC) B C_in hcol_dBC hcInL_start hcInR_end
  rw [stairFactor_toContext] at hd2
  refine ⟨dA, dB, dC, by rw [hd1, hd2, mul_assoc], hcA, hcB, ?_⟩
  rw [daggerWord_eq]; rw [hcC]; exact hcIn_eq

/-! ### Finite `ExtAlgebra` recognition of `langNeHom f e` (`isVPL_langNeHom`) -/

/-- Bounded-length list carrier `{ l : List α // l.length ≤ n }`. -/
private abbrev BoundedList (α : Type*) (n : ℕ) := { l : List α // l.length ≤ n }

private instance instFiniteBoundedList (α : Type*) [Finite α] (n : ℕ) :
    Finite (BoundedList α n) := by
  have : Fintype α := Fintype.ofFinite α
  refine Finite.of_injective
    (fun l : BoundedList α n =>
      (⟨⟨l.1.length, Nat.lt_succ_of_le l.2⟩, fun i : Fin l.1.length => l.1[i.val]⟩ :
        Σ k : Fin (n + 1), Fin k.val → α)) ?_
  intro a b h
  have hlen : a.1.length = b.1.length := by
    have := congrArg (fun p => p.1.val) h; exact this
  apply Subtype.ext
  refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
  have hcast : ∀ (k₁ k₂ : Fin (n + 1)) (hk : k₁ = k₂)
      (f₁ : Fin k₁.val → α) (f₂ : Fin k₂.val → α),
      HEq f₁ f₂ → ∀ (i : ℕ) (h1 : i < k₁.val) (h2 : i < k₂.val),
        f₁ ⟨i, h1⟩ = f₂ ⟨i, h2⟩ := by
    intro k₁ k₂ hk f₁ f₂ hf i h1 h2; subst hk; cases eq_of_heq hf; rfl
  exact hcast _ _ (Fin.ext hlen) _ _ (Sigma.ext_iff.mp h).2 i hi₁ hi₂

/-- Three-constructor finite monoid recognizing $N_e$ under hill bound `n`. -/
private inductive NeMonoid (α O : Type*) (n : ℕ) : Type _
  | flat (u v : BoundedList α n)
  | wrapped (u v : BoundedList α n) (g : O)
  | bot

private instance instFiniteNeMonoid (α O : Type*) [Finite α] [Finite O] (n : ℕ) :
    Finite (NeMonoid α O n) := by
  refine Finite.of_injective (fun x : NeMonoid α O n =>
    match x with
    | .flat u v => some (u, v, none)
    | .wrapped u v g => some (u, v, some g)
    | .bot => none) ?_
  intro a b h
  cases a <;> cases b <;>
    simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq, and_false] at h
  · exact congrArg₂ NeMonoid.flat h.1 h.2.1
  · obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  · rfl

private def neMonoidMul {α O : Type*} {n : ℕ} :
    NeMonoid α O n → NeMonoid α O n → NeMonoid α O n
  | .flat u₁ v₁, .flat u₂ v₂ =>
      if v₁.1 = [] then
        if h : u₁.1.length + u₂.1.length ≤ n then
          .flat ⟨u₁.1 ++ u₂.1, by simp [h]⟩ v₂
        else .bot
      else if u₂.1 = [] then
        if h : v₁.1.length + v₂.1.length ≤ n then
          .flat u₁ ⟨v₁.1 ++ v₂.1, by simp [h]⟩
        else .bot
      else .bot
  | .flat u₁ v₁, .wrapped u₂ v₂ g =>
      if v₁.1 = [] then
        if h : u₁.1.length + u₂.1.length ≤ n then
          .wrapped ⟨u₁.1 ++ u₂.1, by simp [h]⟩ v₂ g
        else .bot
      else .bot
  | .wrapped u₁ v₁ g, .flat u₂ v₂ =>
      if u₂.1 = [] then
        if h : v₁.1.length + v₂.1.length ≤ n then
          .wrapped u₁ ⟨v₁.1 ++ v₂.1, by simp [h]⟩ g
        else .bot
      else .bot
  | _, _ => .bot

private def neTag {α O : Type*} : α ⊕ O ⊕ α → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

private def neWord {α O : Type*} {n : ℕ} : NeMonoid α O n → Option (List (α ⊕ O ⊕ α))
  | .flat u v => some (u.1.map .inl ++ v.1.map (.inr ∘ .inr))
  | .wrapped u v g => some (u.1.map .inl ++ [.inr (.inl g)] ++ v.1.map (.inr ∘ .inr))
  | .bot => none

private def neValid {α O : Type*} (n : ℕ) (w : List (α ⊕ O ⊕ α)) : Prop :=
  (w.filter fun x => decide (neTag x = 0)).length ≤ n ∧
  (w.filter fun x => decide (neTag x = 1)).length ≤ 1 ∧
  (w.filter fun x => decide (neTag x = 2)).length ≤ n ∧
  (∀ i j : ℕ, (hi : i < w.length) → (hj : j < w.length) → i < j →
    neTag (w[i]'hi) ≤ neTag (w[j]'hj))

private theorem neValid_append_left {α O : Type*} {n : ℕ} {x y : List (α ⊕ O ⊕ α)}
    (h : neValid n (x ++ y)) : neValid n x := by
  refine ⟨?_, ?_, ?_, fun i j hi hj hij => ?_⟩
  · have := h.1; simp only [List.filter_append, List.length_append] at this; omega
  · have := h.2.1; simp only [List.filter_append, List.length_append] at this; omega
  · have := h.2.2.1; simp only [List.filter_append, List.length_append] at this; omega
  · have hxy := h.2.2.2 i j (by simp; omega) (by simp; omega) hij
    rwa [List.getElem_append_left hi, List.getElem_append_left hj] at hxy

private theorem neValid_append_right {α O : Type*} {n : ℕ} {x y : List (α ⊕ O ⊕ α)}
    (h : neValid n (x ++ y)) : neValid n y := by
  refine ⟨?_, ?_, ?_, fun i j hi hj hij => ?_⟩
  · have := h.1; simp only [List.filter_append, List.length_append] at this; omega
  · have := h.2.1; simp only [List.filter_append, List.length_append] at this; omega
  · have := h.2.2.1; simp only [List.filter_append, List.length_append] at this; omega
  · have hxy := h.2.2.2 (x.length + i) (x.length + j) (by simp; omega) (by simp; omega)
      (by omega)
    simpa [List.getElem_append_right] using hxy

private theorem neWord_injective {α O : Type*} {n : ℕ} :
    Function.Injective (@neWord α O n) := by
  have hdisj : ∀ {u₁ v₁ u₂ v₂ : List α} {m₁ m₂ : List O},
      u₁.map (.inl : α → α ⊕ O ⊕ α) ++ m₁.map (.inr ∘ .inl) ++ v₁.map (.inr ∘ .inr) =
      u₂.map .inl ++ m₂.map (.inr ∘ .inl) ++ v₂.map (.inr ∘ .inr) →
      u₁ = u₂ ∧ m₁ = m₂ ∧ v₁ = v₂ := by
    intro u₁ v₁ u₂ v₂ m₁ m₂ h
    have h0 := congrArg (List.filterMap fun x : α ⊕ O ⊕ α =>
      match x with | .inl a => some a | _ => none) h
    have h1 := congrArg (List.filterMap fun x : α ⊕ O ⊕ α =>
      match x with | .inr (.inl g) => some g | _ => none) h
    have h2 := congrArg (List.filterMap fun x : α ⊕ O ⊕ α =>
      match x with | .inr (.inr b) => some b | _ => none) h
    simp only [List.filterMap_append, List.filterMap_map, Function.comp_def, List.filterMap_some,
      List.filterMap_none, List.append_nil, List.nil_append] at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  intro a b h
  cases a with
  | bot => cases b with | bot => rfl | _ => cases h
  | flat u₁ v₁ =>
    cases b with
    | bot => cases h
    | flat u₂ v₂ =>
      injection h with hw
      have h' := hdisj (m₁ := ([] : List O)) (m₂ := []) (by simpa using hw)
      exact congrArg₂ NeMonoid.flat (Subtype.ext h'.1) (Subtype.ext h'.2.2)
    | wrapped u₂ v₂ g₂ =>
      injection h with hw
      have h' := hdisj (m₁ := ([] : List O)) (m₂ := [g₂]) (by simpa using hw)
      cases h'.2.1
  | wrapped u₁ v₁ g₁ =>
    cases b with
    | bot => cases h
    | flat u₂ v₂ =>
      injection h with hw
      have h' := hdisj (m₁ := [g₁]) (m₂ := ([] : List O)) (by simpa using hw)
      cases h'.2.1
    | wrapped u₂ v₂ g₂ =>
      injection h with hw
      have h' := hdisj (m₁ := [g₁]) (m₂ := [g₂]) (by simpa using hw)
      injection h'.2.1 with hg
      subst hg
      exact congrArg₂ (fun x y => NeMonoid.wrapped x y g₁) (Subtype.ext h'.1) (Subtype.ext h'.2.2)

private theorem neValid_of_parts {α O : Type*} {n : ℕ} (u v : BoundedList α n) (m : List O)
    (hm : m.length ≤ 1) :
    neValid n (u.1.map .inl ++ m.map (.inr ∘ .inl) ++ v.1.map (.inr ∘ .inr)) := by
  have hf : ∀ (k : ℕ) (w : List (α ⊕ O ⊕ α)),
      (∀ x ∈ w, neTag x = k) → (w.filter fun x => decide (neTag x = k)).length = w.length := by
    intro k w hw; rw [List.filter_eq_self.mpr fun x hx => decide_eq_true (hw x hx)]
  have hf0 : ∀ (k : ℕ) (w : List (α ⊕ O ⊕ α)),
      (∀ x ∈ w, neTag x ≠ k) → (w.filter fun x => decide (neTag x = k)).length = 0 := by
    intro k w hw
    rw [List.filter_eq_nil_iff.mpr fun x hx => by simp [hw x hx]]; rfl
  refine ⟨?_, ?_, ?_, fun i j hi hj hij => ?_⟩
  · simp only [List.filter_append, List.length_append]
    rw [hf 0 _ (by simp [neTag]), hf0 0 _ (by simp [neTag]), hf0 0 _ (by simp [neTag]),
      List.length_map]; have := u.2; omega
  · simp only [List.filter_append, List.length_append]
    rw [hf0 1 _ (by simp [neTag]), hf 1 _ (by simp [neTag]), hf0 1 _ (by simp [neTag]),
      List.length_map]; omega
  · simp only [List.filter_append, List.length_append]
    rw [hf0 2 _ (by simp [neTag]), hf0 2 _ (by simp [neTag]), hf 2 _ (by simp [neTag]),
      List.length_map]; have := v.2; omega
  · let w : List (α ⊕ O ⊕ α) :=
      u.1.map (.inl : α → α ⊕ O ⊕ α) ++ m.map (.inr ∘ .inl : O → α ⊕ O ⊕ α) ++
      v.1.map (.inr ∘ .inr : α → α ⊕ O ⊕ α)
    have htag : ∀ (k : ℕ) (hk : k < w.length),
        neTag (w[k]'hk) =
          if k < u.1.length then 0 else if k < u.1.length + m.length then 1 else 2 := by
      intro k hk
      dsimp only [w]
      by_cases h1 : k < u.1.length
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_map]; simp [neTag, h1]
      · by_cases h2 : k < u.1.length + m.length
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega),
            List.getElem_map]; simp [neTag, h1, h2]
        · rw [List.getElem_append_right (by simp; omega), List.getElem_map]; simp [neTag, h1, h2]
    change neTag (w[i]'hi) ≤ neTag (w[j]'hj)
    rw [htag i hi, htag j hj]
    split_ifs <;> omega

private theorem neWord_mul {α O : Type*} {n : ℕ} (a b : NeMonoid α O n) :
    neWord (neMonoidMul a b) =
      match neWord a, neWord b with
      | some wa, some wb =>
          @ite _ (neValid n (wa ++ wb)) (Classical.propDecidable _) (some (wa ++ wb)) none
      | _, _ => none := by
  classical
  have hcnt0 : ∀ (u : List α), ((u.map (.inl : α → α ⊕ O ⊕ α)).filter
      fun x => decide (neTag x = 0)).length = u.length := fun u => by
    rw [List.filter_eq_self.mpr (by simp [neTag]), List.length_map]
  have hcnt2 : ∀ (v : List α), ((v.map (.inr ∘ .inr : α → α ⊕ O ⊕ α)).filter
      fun x => decide (neTag x = 2)).length = v.length := fun v => by
    rw [List.filter_eq_self.mpr (by simp [neTag]), List.length_map]
  have hinv_ord : ∀ (p q r : List (α ⊕ O ⊕ α)) (x y : α ⊕ O ⊕ α),
      neTag y < neTag x → ¬ neValid n (p ++ [x] ++ q ++ [y] ++ r) := by
    intro p q r x y hlt hval
    let w := p ++ [x] ++ q ++ [y] ++ r
    have hord := hval.2.2.2 p.length (p.length + 1 + q.length)
      (by simp) (by simp; omega) (by omega)
    have hget : ∀ (a b : List (α ⊕ O ⊕ α)) (z : α ⊕ O ⊕ α),
        (a ++ z :: b)[a.length]'(by simp) = z := fun a b z => by simp
    have hx : w[p.length]'(by simp [w]) = x := by
      have hw : w = p ++ (x :: (q ++ [y] ++ r)) := by simp [w, List.append_assoc]
      exact (List.getElem_of_eq hw _).trans (hget p (q ++ [y] ++ r) x)
    have hy : w[p.length + 1 + q.length]'(by simp [w]; omega) = y := by
      have hw : w = (p ++ [x] ++ q) ++ (y :: r) := by simp [w, List.append_assoc]
      have hlen : (p ++ [x] ++ q).length = p.length + 1 + q.length := by simp; omega
      exact (List.getElem_of_eq hw _).trans (by simpa only [hlen] using hget (p ++ [x] ++ q) r y)
    change neTag (w[p.length]'_) ≤ neTag (w[p.length + 1 + q.length]'_) at hord
    rw [hx, hy] at hord; omega
  cases a with
  | bot => rfl
  | flat u₁ v₁ =>
    cases b with
    | bot => rfl
    | flat u₂ v₂ =>
      simp only [neMonoidMul, neWord]
      by_cases hv₁ : v₁.1 = []
      · simp only [hv₁, ↓reduceIte, List.map_nil, List.append_nil]
        split_ifs with hlen hval hval
        · simp [List.map_append]
        · exfalso; apply hval
          have hv := neValid_of_parts ⟨u₁.1 ++ u₂.1, by simp [hlen]⟩ v₂ ([] : List O) (by simp)
          simpa [List.map_append] using hv
        · exfalso; apply hlen
          have h1 := hval.1
          simp only [List.filter_append, List.length_append, hcnt0] at h1; omega
        · rfl
      · by_cases hu₂ : u₂.1 = []
        · simp only [hv₁, hu₂, ↓reduceIte, List.map_nil, List.nil_append]
          split_ifs with hlen hval hval
          · simp [List.map_append, List.append_assoc]
          · exfalso; apply hval
            have hv := neValid_of_parts u₁ ⟨v₁.1 ++ v₂.1, by simp [hlen]⟩ ([] : List O) (by simp)
            simpa [List.map_append, List.append_assoc] using hv
          · exfalso; apply hlen
            have h2 := hval.2.2.1
            simp only [List.filter_append, List.length_append, hcnt2] at h2; omega
          · rfl
        · simp only [hv₁, hu₂, ↓reduceIte]
          split_ifs with hval
          · exfalso
            obtain ⟨b₁, v₁', hv₁'⟩ := List.exists_cons_of_ne_nil hv₁
            obtain ⟨a₂, u₂', hu₂'⟩ := List.exists_cons_of_ne_nil hu₂
            have h' : neValid (α := α) (O := O) n (u₁.1.map .inl ++ [.inr (.inr b₁)] ++
                v₁'.map (.inr ∘ .inr) ++ [.inl a₂] ++
                (u₂'.map .inl ++ v₂.1.map (.inr ∘ .inr))) := by
              simpa [hv₁', hu₂', List.append_assoc] using hval
            exact hinv_ord _ _ _ _ _ (by simp [neTag]) h'
          · rfl
    | wrapped u₂ v₂ g =>
      simp only [neMonoidMul, neWord]
      by_cases hv₁ : v₁.1 = []
      · simp only [hv₁, ↓reduceIte, List.map_nil, List.append_nil]
        split_ifs with hlen hval hval
        · simp [List.map_append]
        · exfalso; apply hval
          have hv := neValid_of_parts ⟨u₁.1 ++ u₂.1, by simp [hlen]⟩ v₂ [g] (by simp)
          simpa [List.map_append, List.append_assoc] using hv
        · exfalso; apply hlen
          have h1 := hval.1
          simp only [List.filter_append, List.length_append, hcnt0] at h1; omega
        · rfl
      · simp only [hv₁, ↓reduceIte]
        split_ifs with hval
        · exfalso
          obtain ⟨b₁, v₁', hv₁'⟩ := List.exists_cons_of_ne_nil hv₁
          have h' : neValid n (u₁.1.map .inl ++ [.inr (.inr b₁)] ++
              (v₁'.map (.inr ∘ .inr) ++ u₂.1.map .inl) ++ [.inr (.inl g)] ++
              v₂.1.map (.inr ∘ .inr)) := by
            simpa [hv₁', List.append_assoc] using hval
          exact hinv_ord _ _ _ _ _ (by simp [neTag]) h'
        · rfl
  | wrapped u₁ v₁ g =>
    cases b with
    | bot => rfl
    | flat u₂ v₂ =>
      simp only [neMonoidMul, neWord]
      by_cases hu₂ : u₂.1 = []
      · simp only [hu₂, ↓reduceIte, List.map_nil, List.nil_append]
        split_ifs with hlen hval hval
        · simp [List.map_append, List.append_assoc]
        · exfalso; apply hval
          have hv := neValid_of_parts u₁ ⟨v₁.1 ++ v₂.1, by simp [hlen]⟩ [g] (by simp)
          simpa [List.map_append, List.append_assoc] using hv
        · exfalso; apply hlen
          have h2 := hval.2.2.1
          simp only [List.filter_append, List.length_append, hcnt2] at h2; omega
        · rfl
      · simp only [hu₂, ↓reduceIte]
        split_ifs with hval
        · exfalso
          obtain ⟨a₂, u₂', hu₂'⟩ := List.exists_cons_of_ne_nil hu₂
          have h' : neValid n (u₁.1.map .inl ++ [.inr (.inl g)] ++
              v₁.1.map (.inr ∘ .inr) ++ [.inl a₂] ++
              (u₂'.map .inl ++ v₂.1.map (.inr ∘ .inr))) := by
            simpa [hu₂', List.append_assoc] using hval
          exact hinv_ord _ _ _ _ _ (by simp [neTag]) h'
        · rfl
    | wrapped u₂ v₂ g₂ =>
      simp only [neMonoidMul, neWord]
      split_ifs with hval
      · exfalso
        have h1 := hval.2.1
        simp only [List.filter_append, List.length_append, List.filter_cons, List.filter_nil,
          neTag, decide_true, ↓reduceIte, List.length_cons] at h1
        omega
      · rfl

private instance instMonoidNeMonoid (α O : Type*) (n : ℕ) : Monoid (NeMonoid α O n) where
  one := .flat ⟨[], Nat.zero_le n⟩ ⟨[], Nat.zero_le n⟩
  mul := neMonoidMul
  one_mul a := by
    cases a with
    | flat u v =>
      change neMonoidMul (.flat ⟨[], _⟩ ⟨[], _⟩) (.flat u v) = .flat u v
      simp only [neMonoidMul, ↓reduceIte, List.length_nil, zero_add, u.2, ↓reduceDIte,
        List.nil_append]
    | wrapped u v g =>
      change neMonoidMul (.flat ⟨[], _⟩ ⟨[], _⟩) (.wrapped u v g) = .wrapped u v g
      simp only [neMonoidMul, ↓reduceIte, List.length_nil, zero_add, u.2, ↓reduceDIte,
        List.nil_append]
    | bot => rfl
  mul_one a := by
    cases a with
    | flat u v =>
      change neMonoidMul (.flat u v) (.flat ⟨[], _⟩ ⟨[], _⟩) = .flat u v
      unfold neMonoidMul
      by_cases hv : v.1 = []
      · simp only [hv, ↓reduceIte, List.length_nil, add_zero, u.2, ↓reduceDIte, List.append_nil]
        exact congrArg (NeMonoid.flat u) (Subtype.ext hv.symm)
      · simp only [hv, ↓reduceIte, List.length_nil, add_zero, v.2, ↓reduceDIte, List.append_nil]
    | wrapped u v g =>
      change neMonoidMul (.wrapped u v g) (.flat ⟨[], _⟩ ⟨[], _⟩) = .wrapped u v g
      simp only [neMonoidMul, ↓reduceIte, List.length_nil, add_zero, v.2, ↓reduceDIte,
        List.append_nil]
    | bot => rfl
  mul_assoc a b c := by
    classical
    apply neWord_injective
    change neWord (neMonoidMul (neMonoidMul a b) c) = neWord (neMonoidMul a (neMonoidMul b c))
    rw [neWord_mul, neWord_mul, neWord_mul, neWord_mul]
    cases ha : neWord a with
    | none => simp
    | some wa =>
      cases hb : neWord b with
      | none => simp
      | some wb =>
        cases hc : neWord c with
        | none => simp
        | some wc =>
          simp only
          by_cases habc : neValid n (wa ++ wb ++ wc)
          · have hab : neValid n (wa ++ wb) := neValid_append_left habc
            have hbc : neValid n (wb ++ wc) :=
              neValid_append_right (by simpa [List.append_assoc] using habc)
            simp only [hab, hbc, ↓reduceIte, ← List.append_assoc, habc]
          · have habc' : ¬ neValid n (wa ++ (wb ++ wc)) := by simpa [List.append_assoc] using habc
            split_ifs <;> simp_all [List.append_assoc]

/-- If every positive-height stabilizer context $c \in \mathcal{U}_e$ has hills bounded by `n`,
then $N_e = \mathrm{langNeHom}\; f\; e$ is a VPL over `upsilonVPAlphabet V`. -/
theorem isVPL_langNeHom {α R : Type} [Finite α] [Monoid R] {V : VPAlphabet α}
    {E : ExtAlgebra R} [Finite E.O] (f : FreeExtHom V E) (e : E.O) (n : ℕ)
    (hn : ∀ c : Context V, c ∈ stabCtx f e → 0 < c.delta → (stairFactor c).hillsBoundedBy n) :
    IsVPL (upsilonVPAlphabet V) (langNeHom f e) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have : Fintype (NeMonoid α E.O n) := Fintype.ofFinite _
  let φ₀ : { c : UpsilonAlpha α // (upsilonVPAlphabet V).IsInt c } → NeMonoid α E.O n := fun c =>
    match c.1 with
    | .tilde a => if h : 1 ≤ n then .flat ⟨[a], h⟩ ⟨[], Nat.zero_le n⟩ else .bot
    | .bar b => if h : 1 ≤ n then .flat ⟨[], Nat.zero_le n⟩ ⟨[b], h⟩ else .bot
    | _ => .bot
  let ψ₀ : { a : UpsilonAlpha α // (upsilonVPAlphabet V).IsCall a } →
      { b : UpsilonAlpha α // (upsilonVPAlphabet V).IsRet b } →
      (ExtAlgebra.full (NeMonoid α E.O n)).O := fun a b =>
    ⟨fun x =>
      match a.1, a.2, b.1, b.2 with
      | .orig a', ha', .orig b', hb' =>
        match x with
        | .flat u v =>
            if hu : WellMatched V u.1 then
              if hv : WellMatched V v.1 then
                .wrapped ⟨[], Nat.zero_le n⟩ ⟨[], Nat.zero_le n⟩
                  (f.toFunO (Context.ofCallRet (V := V) (a := a') (b := b') ha' hb' *
                    Context.ofPair ⟨u.1, hu⟩ ⟨v.1, hv⟩))
              else .bot
            else .bot
        | .wrapped u v g =>
            if hu : WellMatched V u.1 then
              if hv : WellMatched V v.1 then
                .wrapped ⟨[], Nat.zero_le n⟩ ⟨[], Nat.zero_le n⟩
                  (f.toFunO (Context.ofCallRet (V := V) (a := a') (b := b') ha' hb' *
                    Context.ofPair ⟨u.1, hu⟩ ⟨v.1, hv⟩) * g)
              else .bot
            else .bot
        | .bot => .bot
      | _, _, _, _ => .bot, trivial⟩
  let hNe := freeExtHomOfGenerators (V := upsilonVPAlphabet V)
    (E := ExtAlgebra.full (NeMonoid α E.O n)) φ₀ ψ₀
  -- Forward soundness of `hNe.toFunR`
  have hsound : ∀ (w : List (UpsilonAlpha α)) (hw : WellMatched (upsilonVPAlphabet V) w),
      (∀ u v, hNe.toFunR ⟨w, hw⟩ = .flat u v → w = tildeWord u.1 ++ barWord v.1) ∧
      (∀ u v g, hNe.toFunR ⟨w, hw⟩ = .wrapped u v g →
        ∃ c : Context V, 0 < c.delta ∧ f.toFunO c = g ∧
          w = tildeWord u.1 ++ daggerWord c ++ barWord v.1) := by
    intro w hw
    induction hw with
    | nil =>
      have h1 : hNe.toFunR ⟨[], .nil⟩ = .flat ⟨[], Nat.zero_le n⟩ ⟨[], Nat.zero_le n⟩ :=
        hNe.toFunR.map_one
      rw [h1]
      refine ⟨fun u v h => ?_, fun _ _ _ h => by cases h⟩
      injection h with hu hv
      have hu' : u.1 = [] := congrArg Subtype.val hu.symm
      have hv' : v.1 = [] := congrArg Subtype.val hv.symm
      simp [hu', hv', tildeWord_eq_map, barWord_eq_map]
    | @int c hc =>
      have h1 : hNe.toFunR ⟨[c], .int hc⟩ = φ₀ ⟨c, hc⟩ :=
        freeExtHomOfGenerators_int φ₀ ψ₀ c hc
      rw [h1]
      cases c with
      | orig a =>
        exact ⟨fun _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
      | hash =>
        exact ⟨fun _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
      | tilde a =>
        dsimp only [φ₀]
        split_ifs with h1n
        · refine ⟨fun u v h => ?_, fun _ _ _ h => (by cases h)⟩
          injection h with hu hv
          have hu' : u.1 = [a] := congrArg Subtype.val hu.symm
          have hv' : v.1 = [] := congrArg Subtype.val hv.symm
          simp [hu', hv', tildeWord_eq_map, barWord_eq_map]
        · exact ⟨fun _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
      | bar b =>
        dsimp only [φ₀]
        split_ifs with h1n
        · refine ⟨fun u v h => ?_, fun _ _ _ h => (by cases h)⟩
          injection h with hu hv
          have hu' : u.1 = [] := congrArg Subtype.val hu.symm
          have hv' : v.1 = [b] := congrArg Subtype.val hv.symm
          simp [hu', hv', tildeWord_eq_map, barWord_eq_map]
        · exact ⟨fun _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
    | @wrap a b u ha hb hu ih =>
      have hcr : (⟨[a] ++ u ++ [b], .wrap ha hb hu⟩ : WellMatchedWord (upsilonVPAlphabet V)) =
          (Context.ofCallRet (V := upsilonVPAlphabet V) ha hb).apply ⟨u, hu⟩ :=
        WellMatchedWord.ext (by simp [Context.apply_val])
      rw [hcr, ← hNe.map_apply, freeExtHomOfGenerators_callRet]
      cases a with
      | tilde _ => cases ha
      | bar _ => cases ha
      | hash => cases ha
      | orig a' =>
        cases b with
        | tilde _ => cases hb
        | bar _ => cases hb
        | hash => cases hb
        | orig b' =>
          cases hval : hNe.toFunR ⟨u, hu⟩ with
          | bot =>
            exact ⟨fun _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
          | flat x y =>
            dsimp only [ψ₀]
            split_ifs with hx hy
            · refine ⟨fun _ _ h => (by cases h), fun u' v' g' h => ?_⟩
              injection h with hu' hv' hg'
              have hu'0 : u'.1 = [] := congrArg Subtype.val hu'.symm
              have hv'0 : v'.1 = [] := congrArg Subtype.val hv'.symm
              have haV : V.IsCall a' := ha
              have hbV : V.IsRet b' := hb
              let c : Context V :=
                Context.ofCallRet haV hbV *
                Context.ofPair ⟨x.1, hx⟩ ⟨y.1, hy⟩
              have hcd : 0 < c.delta := by
                rw [Context.delta_mul, Context.delta_eq, Context.delta_eq]
                simp only [Context.ofCallRet_left, Context.ofPair_left
                  ]
                rw [heightDelta_singleton, V.letterDelta_call haV, hx.heightDelta_eq_zero]; omega
              refine ⟨c, hcd, hg', ?_⟩
              have hu_eq := ih.1 x y hval
              simp only [daggerWord_eq, c]
              rw [colorContext_mul, colorContext_ofCallRet, colorContext_ofPair]
              simp only [hu'0, hv'0, tildeWord_eq_map, barWord_eq_map, List.map_nil,
                List.nil_append,
                List.append_nil, Context.mul_left, Context.mul_right, Context.ofCallRet_left,
                  Context.ofCallRet_right,
                Context.ofPair_left, Context.ofPair_right, List.append_assoc, hu_eq]
            · exact ⟨fun _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
            · exact ⟨fun _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
          | wrapped x y g =>
            dsimp only [ψ₀]
            split_ifs with hx hy
            · refine ⟨fun _ _ h => (by cases h), fun u' v' g' h => ?_⟩
              injection h with hu' hv' hg'
              have hu'0 : u'.1 = [] := congrArg Subtype.val hu'.symm
              have hv'0 : v'.1 = [] := congrArg Subtype.val hv'.symm
              obtain ⟨c_in, hcd_in, hfc_in, hu_eq⟩ := ih.2 x y g hval
              have haV : V.IsCall a' := ha
              have hbV : V.IsRet b' := hb
              let c : Context V :=
                Context.ofCallRet haV hbV *
                Context.ofPair ⟨x.1, hx⟩ ⟨y.1, hy⟩ * c_in
              have hcd : 0 < c.delta := by
                rw [Context.delta_mul, Context.delta_mul, Context.delta_eq, Context.delta_eq]
                simp only [Context.ofCallRet_left, Context.ofPair_left
                  ]
                rw [heightDelta_singleton, V.letterDelta_call haV, hx.heightDelta_eq_zero]; omega
              refine ⟨c, hcd, by rw [map_mul, hfc_in, hg'], ?_⟩
              simp only [daggerWord_eq, c]
              rw [colorContext_mul, colorContext_mul, colorContext_ofCallRet, colorContext_ofPair]
              simp only [hu'0, hv'0, tildeWord_eq_map, barWord_eq_map, List.map_nil,
                List.nil_append,
                List.append_nil, Context.mul_left, Context.mul_right, Context.ofCallRet_left,
                  Context.ofCallRet_right,
                Context.ofPair_left, Context.ofPair_right, List.append_assoc, hu_eq, daggerWord_eq]
            · exact ⟨fun _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
            · exact ⟨fun _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
    | @append w₁ w₂ hw₁ hw₂ ih1 ih2 =>
      have hmul : (⟨w₁ ++ w₂, .append hw₁ hw₂⟩ : WellMatchedWord (upsilonVPAlphabet V)) =
          ⟨w₁, hw₁⟩ * ⟨w₂, hw₂⟩ := rfl
      rw [hmul, map_mul]
      refine ⟨?_, ?_⟩
      · intro u v heq
        change neMonoidMul (hNe.toFunR ⟨w₁, hw₁⟩) (hNe.toFunR ⟨w₂, hw₂⟩) = .flat u v at heq
        cases h1 : hNe.toFunR ⟨w₁, hw₁⟩ <;> cases h2 : hNe.toFunR ⟨w₂, hw₂⟩ <;>
          rw [h1, h2] at heq <;> simp only [neMonoidMul] at heq
        all_goals try cases heq
        · rename_i u₁ v₁ u₂ v₂
          split_ifs at heq with hv₁ hu12 hu₂ hv12
          · injection heq with hu hv
            have hu' : u.1 = u₁.1 ++ u₂.1 := congrArg Subtype.val hu.symm
            have hv' : v.1 = v₂.1 := congrArg Subtype.val hv.symm
            rw [ih1.1 u₁ v₁ h1, ih2.1 u₂ v₂ h2, hv₁, hu', hv']
            simp [tildeWord_eq_map, barWord_eq_map, List.map_append, List.append_assoc]
          · injection heq with hu hv
            have hu' : u.1 = u₁.1 := congrArg Subtype.val hu.symm
            have hv' : v.1 = v₁.1 ++ v₂.1 := congrArg Subtype.val hv.symm
            rw [ih1.1 u₁ v₁ h1, ih2.1 u₂ v₂ h2, hu₂, hu', hv']
            simp [tildeWord_eq_map, barWord_eq_map, List.map_append, List.append_assoc]
        · split_ifs at heq
        · split_ifs at heq
      · intro u v g heq
        change neMonoidMul (hNe.toFunR ⟨w₁, hw₁⟩) (hNe.toFunR ⟨w₂, hw₂⟩) = .wrapped u v g at heq
        cases h1 : hNe.toFunR ⟨w₁, hw₁⟩ <;> cases h2 : hNe.toFunR ⟨w₂, hw₂⟩ <;>
          rw [h1, h2] at heq <;> simp only [neMonoidMul] at heq
        all_goals try cases heq
        · split_ifs at heq
        · rename_i u₁ v₁ u₂ v₂ g₂
          split_ifs at heq with hv₁ hlen
          injection heq with hu hv hg
          subst hg
          have hu' : u.1 = u₁.1 ++ u₂.1 := congrArg Subtype.val hu.symm
          have hv' : v.1 = v₂.1 := congrArg Subtype.val hv.symm
          obtain ⟨c, hcd, hfc, hw₂_eq⟩ := ih2.2 u₂ v₂ g₂ h2
          refine ⟨c, hcd, hfc, ?_⟩
          rw [ih1.1 u₁ v₁ h1, hw₂_eq, hv₁, hu', hv']
          simp [tildeWord_eq_map, barWord_eq_map, List.map_append, List.append_assoc]
        · rename_i u₁ v₁ g₁ u₂ v₂
          split_ifs at heq with hu₂ hlen
          injection heq with hu hv hg
          subst hg
          have hu' : u.1 = u₁.1 := congrArg Subtype.val hu.symm
          have hv' : v.1 = v₁.1 ++ v₂.1 := congrArg Subtype.val hv.symm
          obtain ⟨c, hcd, hfc, hw₁_eq⟩ := ih1.2 u₁ v₁ g₁ h1
          refine ⟨c, hcd, hfc, ?_⟩
          rw [hw₁_eq, ih2.1 u₂ v₂ h2, hu₂, hu', hv']
          simp [tildeWord_eq_map, barWord_eq_map, List.map_append, List.append_assoc]
  -- Completeness on bounded `tildeWord`, `barWord`, and `StairFactorization`
  have htilde : ∀ (u : List α) (hu : u.length ≤ n),
      hNe.toFunR ⟨tildeWord u, wellMatched_tildeWord V u⟩ = .flat ⟨u, hu⟩ ⟨[], Nat.zero_le n⟩ := by
    intro u
    induction u with
    | nil => intro _; exact hNe.toFunR.map_one
    | cons a rest ih =>
      intro hu
      have hlen1 : 1 ≤ n := by simp at hu; omega
      have hrest : rest.length ≤ n := by simp at hu; omega
      have hmul : (⟨tildeWord (a :: rest), wellMatched_tildeWord V (a :: rest)⟩ :
          WellMatchedWord (upsilonVPAlphabet V)) =
          ⟨[.tilde a], .int (by rfl)⟩ * ⟨tildeWord rest, wellMatched_tildeWord V rest⟩ :=
        WellMatchedWord.ext rfl
      rw [hmul, map_mul, freeExtHomOfGenerators_int φ₀ ψ₀ (.tilde a) rfl, ih hrest]
      change neMonoidMul (if h : 1 ≤ n then .flat ⟨[a], h⟩ ⟨[], Nat.zero_le n⟩ else .bot) _ = _
      simp only [hlen1, ↓reduceDIte, neMonoidMul, ↓reduceIte, List.length_singleton]
      have hsum : 1 + rest.length ≤ n := by simp at hu; omega
      simp only [hsum, ↓reduceDIte, List.singleton_append]
  have hbar : ∀ (v : List α) (hv : v.length ≤ n),
      hNe.toFunR ⟨barWord v, wellMatched_barWord V v⟩ = .flat ⟨[], Nat.zero_le n⟩ ⟨v, hv⟩ := by
    intro v
    induction v with
    | nil => intro _; exact hNe.toFunR.map_one
    | cons b rest ih =>
      intro hv
      have hlen1 : 1 ≤ n := by simp at hv; omega
      have hrest : rest.length ≤ n := by simp at hv; omega
      have hmul : (⟨barWord (b :: rest), wellMatched_barWord V (b :: rest)⟩ :
          WellMatchedWord (upsilonVPAlphabet V)) =
          ⟨[.bar b], .int (by rfl)⟩ * ⟨barWord rest, wellMatched_barWord V rest⟩ :=
        WellMatchedWord.ext rfl
      rw [hmul, map_mul, freeExtHomOfGenerators_int φ₀ ψ₀ (.bar b) rfl, ih hrest]
      change neMonoidMul (if h : 1 ≤ n then .flat ⟨[], Nat.zero_le n⟩ ⟨[b], h⟩ else .bot) _ = _
      simp only [hlen1, ↓reduceDIte, neMonoidMul, List.cons_ne_nil, ↓reduceIte,
        List.length_singleton]
      have hsum : 1 + rest.length ≤ n := by simp at hv; omega
      simp only [hsum, ↓reduceDIte, List.singleton_append]
  have hstair : ∀ (s : StairFactorization V), s.hillsBoundedBy n →
      (∀ x y, s = .base x y → ∀ (hx : x.val.length ≤ n) (hy : y.val.length ≤ n),
        hNe.toFunR ⟨daggerWord s.toContext, daggerWord_wellMatched _⟩ =
          .flat ⟨x.val, hx⟩ ⟨y.val, hy⟩) ∧
      (∀ x y a b ha hb rest, s = .step x y a b ha hb rest →
        ∀ (hx : x.val.length ≤ n) (hy : y.val.length ≤ n),
        hNe.toFunR ⟨daggerWord s.toContext, daggerWord_wellMatched _⟩ =
          .wrapped ⟨x.val, hx⟩ ⟨y.val, hy⟩
            (f.toFunO (Context.ofCallRet ha hb * rest.toContext))) := by
    intro s
    induction s with
    | base x y =>
      intro _
      refine ⟨fun x' y' heq' hx hy => ?_, fun _ _ _ _ _ _ _ h => (by cases h)⟩
      cases heq'
      have heq : (⟨daggerWord (StairFactorization.base x y).toContext,
            daggerWord_wellMatched _⟩ : WellMatchedWord (upsilonVPAlphabet V)) =
          ⟨tildeWord x.val, wellMatched_tildeWord V x.val⟩ *
          ⟨barWord y.val, wellMatched_barWord V y.val⟩ := by
        apply WellMatchedWord.ext
        simp [daggerWord_eq, colorContext_ofPair]
      rw [heq, map_mul, htilde x.val hx, hbar y.val hy]
      change neMonoidMul _ _ = _
      simp only [neMonoidMul, ↓reduceIte, List.length_nil, add_zero, hx, ↓reduceDIte,
        List.append_nil]
    | step x y a b ha hb rest ih =>
      intro hbd
      refine ⟨fun _ _ h => (by cases h), fun x' y' a' b' ha' hb' rest' heq' hx hy => ?_⟩
      cases heq'
      have ha_u : (upsilonVPAlphabet V).IsCall (.orig a) := ha
      have hb_u : (upsilonVPAlphabet V).IsRet (.orig b) := hb
      have heq : (⟨daggerWord (StairFactorization.step x y a b ha hb rest).toContext,
            daggerWord_wellMatched _⟩ : WellMatchedWord (upsilonVPAlphabet V)) =
          ⟨tildeWord x.val, wellMatched_tildeWord V x.val⟩ *
          ((Context.ofCallRet ha_u hb_u).apply
            ⟨daggerWord rest.toContext, daggerWord_wellMatched _⟩) *
          ⟨barWord y.val, wellMatched_barWord V y.val⟩ := by
        apply WellMatchedWord.ext
        change daggerWord (StairFactorization.step x y a b ha hb rest).toContext =
          tildeWord x.val ++ ((Context.ofCallRet ha_u hb_u).apply
            ⟨daggerWord rest.toContext, daggerWord_wellMatched _⟩).val ++ barWord y.val
        rw [daggerWord_eq, colorStair_eq_colorContext, Context.apply_val]
        dsimp only
        rw [daggerWord_eq, colorStair_eq_colorContext]
        simp [List.append_assoc]
      rw [heq, map_mul, map_mul, htilde x.val hx, hbar y.val hy, ← hNe.map_apply,
        freeExtHomOfGenerators_callRet]
      have hrest := hbd.2.2
      cases rest with
      | base x₁ y₁ =>
        have hih := (ih hrest).1 x₁ y₁ rfl hrest.1 hrest.2
        rw [hih]
        change neMonoidMul (neMonoidMul _ _) _ = _
        simp only [ψ₀, x₁.prop, y₁.prop, ↓reduceDIte, neMonoidMul, ↓reduceIte, List.length_nil,
          add_zero, zero_add, hx, hy, List.append_nil, List.nil_append]
        rfl
      | step x₁ y₁ a₁ b₁ ha₁ hb₁ rest₁ =>
        have hih := (ih hrest).2 x₁ y₁ a₁ b₁ ha₁ hb₁ rest₁ rfl hrest.1 hrest.2.1
        rw [hih]
        change neMonoidMul (neMonoidMul _ _) _ = _
        simp only [ψ₀, x₁.prop, y₁.prop, ↓reduceDIte, neMonoidMul, ↓reduceIte, List.length_nil,
          add_zero, zero_add, hx, hy, List.append_nil, List.nil_append]
        congr 1
        rw [← map_mul]
        congr 1
        simp [mul_assoc]
  -- Acceptance set `F` in `NeMonoid α E.O n`
  let F : Set (NeMonoid α E.O n) :=
    { x | x = 1 ∨ ∃ (u v : BoundedList α n) (g : E.O)
        (hu : WellMatched V u.1) (hv : WellMatched V v.1),
        x = .wrapped u v g ∧ e * (f.toFunO (Context.ofPair ⟨u.1, hu⟩ ⟨v.1, hv⟩) * g) = e }
  rw [isVPL_iff_recognizedByFiniteExtAlgebra]
  refine ⟨NeMonoid α E.O n, inferInstance, inferInstance, inferInstance,
    ExtAlgebra.full (NeMonoid α E.O n), hNe, ?_, F, fun w => ?_⟩
  · rintro w (rfl | ⟨c, _, _, rfl⟩)
    · exact .nil
    · exact daggerWord_wellMatched c
  · constructor
    · rintro (h0 | ⟨c, hd, hstab, hwd⟩)
      · left; have : w = 1 := WellMatchedWord.ext h0; rw [this, map_one]
      · right
        have hbd := hn c hstab hd
        have hst := hstair (stairFactor c) hbd
        cases hs : stairFactor c with
        | base x y =>
          exfalso
          have hcd : c.delta = 0 := by
            rw [← stairFactor_toContext c, hs, StairFactorization.delta_toContext]; rfl
          omega
        | step x y a b ha hb rest =>
          have hc_eq : (StairFactorization.step x y a b ha hb rest).toContext = c := by
            rw [← hs, stairFactor_toContext]
          rw [hs] at hbd
          have hst' := hst.2 x y a b ha hb rest hs hbd.1 hbd.2.1
          have hw_eq : w = ⟨daggerWord (stairFactor c).toContext,
              daggerWord_wellMatched _⟩ := WellMatchedWord.ext (by rw [hwd, stairFactor_toContext])
          rw [hw_eq, hst']
          refine ⟨⟨x.val, hbd.1⟩, ⟨y.val, hbd.2.1⟩,
            f.toFunO (Context.ofCallRet ha hb * rest.toContext), x.prop, y.prop, rfl, ?_⟩
          rw [← map_mul, show Context.ofPair x y * (Context.ofCallRet ha hb * rest.toContext) = c
            from by rw [← hc_eq]; simp [mul_assoc]]
          exact hstab
    · rintro (h1 | ⟨u, v, g, hu, hv, hwr, heq⟩)
      · left
        have h0 := (hsound w.val w.prop).1 ⟨[], Nat.zero_le n⟩ ⟨[], Nat.zero_le n⟩ h1
        simpa [tildeWord_eq_map, barWord_eq_map] using h0
      · right
        obtain ⟨c_in, hcd_in, hfc_in, hw_eq⟩ := (hsound w.val w.prop).2 u v g hwr
        let c : Context V := Context.ofPair ⟨u.1, hu⟩ ⟨v.1, hv⟩ * c_in
        have hcd : 0 < c.delta := by
          rw [Context.delta_mul, Context.delta_eq]; simp only [Context.ofPair_left]
          rw [hu.heightDelta_eq_zero]; omega
        refine ⟨c, hcd, by rw [map_mul, hfc_in]; exact heq, ?_⟩
        rw [hw_eq]; simp only [daggerWord_eq, c]; rw [colorContext_mul, colorContext_ofPair]
        simp [Context.mul_left, Context.mul_right, List.append_assoc]

/-- No word in `langNe V L e` (when hills are bounded by `n`) contains `n + 1` consecutive
`.tilde _` or `.bar _` letters as an infix. -/
theorem no_long_tilde_or_bar_in_dagger {α : Type*} {V : VPAlphabet α} {n : ℕ}
    (s : StairFactorization V) (hbd : s.hillsBoundedBy n) :
    (∀ p u q : List (UpsilonAlpha α),
      (colorStair s).left = p ++ u ++ q → (∀ z ∈ u, ∃ a, z = .tilde a) → u.length ≤ n) ∧
    (∀ p u q : List (UpsilonAlpha α),
      (colorStair s).right = p ++ u ++ q → (∀ z ∈ u, ∃ b, z = .bar b) → u.length ≤ n) := by
  induction s with
  | base x y =>
    refine ⟨fun p u q heq _ => ?_, fun p u q heq _ => ?_⟩
    · have hlen := congrArg List.length heq
      simp only [colorStair_base, Context.ofPair_left, tildeWord_eq_map,
        List.length_map, List.length_append] at hlen
      have := hbd.1; omega
    · have hlen := congrArg List.length heq
      simp only [colorStair_base, Context.ofPair_right, barWord_eq_map,
        List.length_map, List.length_append] at hlen
      have := hbd.2; omega
  | step x y a b ha hb rest ih =>
    have ih' := ih hbd.2.2
    constructor
    · intro p u q heq hu
      let wL : List (UpsilonAlpha α) := tildeWord x.val ++ [.orig a] ++ (colorStair rest).left
      have heq' : wL = p ++ u ++ q := by simpa [wL, List.append_assoc] using heq
      by_cases hle : p.length + u.length ≤ (tildeWord x.val).length
      · simp only [tildeWord_eq_map, List.length_map] at hle; have := hbd.1; omega
      · by_cases hgt : (tildeWord x.val).length < p.length
        · have hdrop := congrArg (List.drop ((tildeWord x.val).length + 1)) heq'
          have h1 : wL.drop ((tildeWord x.val).length + 1) = (colorStair rest).left := by
            have hlen : (tildeWord x.val ++ [UpsilonAlpha.orig a]).length =
                (tildeWord x.val).length + 1 := by simp
            dsimp only [wL]; rw [← hlen, List.drop_left]
          rw [h1, List.append_assoc, List.drop_append_of_le_length (by omega),
            ← List.append_assoc] at hdrop
          exact ih'.1 (p.drop ((tildeWord x.val).length + 1)) u q hdrop hu
        · exfalso
          have hget := congrArg (fun l => l[(tildeWord x.val).length]?) heq'
          have hl : wL[(tildeWord x.val).length]? = some (.orig a) := by simp [wL]
          have hidx : (tildeWord x.val).length - p.length < u.length := by omega
          have hr : (p ++ u ++ q)[(tildeWord x.val).length]? =
              some (u[(tildeWord x.val).length - p.length]'hidx) := by
            rw [List.append_assoc, List.getElem?_append_right (by omega),
              List.getElem?_append_left hidx, List.getElem?_eq_getElem hidx]
          rw [hl, hr] at hget; injection hget with hEq
          obtain ⟨c, hc⟩ := hu _ (List.getElem_mem _); rw [← hEq] at hc; cases hc
    · intro p u q heq hu
      let wR : List (UpsilonAlpha α) := (colorStair rest).right ++ [.orig b] ++ barWord y.val
      have heq' : wR = p ++ u ++ q := by simpa [wR, List.append_assoc] using heq
      by_cases hle : p.length + u.length ≤ (colorStair rest).right.length
      · have hpu : (colorStair rest).right =
            p ++ u ++ (colorStair rest).right.drop (p.length + u.length) := by
          have htk2 := congrArg (List.take (p.length + u.length)) heq'
          dsimp only [wR] at htk2
          rw [List.append_assoc, List.take_append_of_le_length hle,
            show p.length + u.length = (p ++ u).length by simp, List.take_left,
            List.length_append] at htk2
          exact (List.take_append_drop _ _).symm.trans (congrArg (· ++ _) htk2)
        exact ih'.2 p u _ hpu hu
      · by_cases hgt : (colorStair rest).right.length < p.length
        · have htot := congrArg List.length heq'
          simp only [wR, List.length_append, List.length_singleton, barWord_eq_map,
            List.length_map] at htot
          have := hbd.2.1; omega
        · exfalso
          have hget := congrArg (fun l => l[(colorStair rest).right.length]?) heq'
          have hl : wR[(colorStair rest).right.length]? = some (.orig b) := by simp [wR]
          have hidx : (colorStair rest).right.length - p.length < u.length := by omega
          have hr : (p ++ u ++ q)[(colorStair rest).right.length]? =
              some (u[(colorStair rest).right.length - p.length]'hidx) := by
            rw [List.append_assoc, List.getElem?_append_right (by omega),
              List.getElem?_append_left hidx, List.getElem?_eq_getElem hidx]
          rw [hl, hr] at hget; injection hget with hEq
          obtain ⟨c, hc⟩ := hu _ (List.getElem_mem _); rw [← hEq] at hc; cases hc

end Papers.arxiv_2302_13116
