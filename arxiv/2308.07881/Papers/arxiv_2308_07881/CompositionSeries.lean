/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vyacheslav Futorny, Samuel A. Lopes,
   Eduardo M. Mendonça, "Representations of Smith algebras which are free over the Cartan
   subalgebra", arXiv:2308.07881, https://arxiv.org/abs/2308.07881, DOI:
   https://doi.org/10.1016/j.jalgebra.2023.11.030. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.SimpleModule.Socle
public import Mathlib.RingTheory.Length
public import Papers.arxiv_2308_07881.SubmoduleStructure

/-!
# Composition Series, Finite Length, and Socle of $A_C(X)$

Formalization of the first half of Section 3.4 of Futorny--Lopes--Mendon\c{c}a
(`arXiv:2308.07881`): shift-filtered multisets $Z_{\undernegpreccurlyeq \beta}$ and
$Z_{\succcurlyeq \beta}$, the star step $X \star \beta$, the length upper bound invariant
$\ell(Z)$, finite length of every $A_C(X)$ and every object of $\mathfrak{U}_1$, and the
simplicity, uniqueness, and maximal-chain characterization of the socle
$\mathrm{soc}(A_C(X)) = A_C(X^\star)$.

## Main declarations

* `multisetFilterLT`, `mem_multisetFilterLT_iff`, `multisetFilterGE`, `mem_multisetFilterGE_iff`:
  shift-filtered submultisets $Z_{\undernegpreccurlyeq \beta}$ and $Z_{\succcurlyeq \beta}$.
* `starDist`, `starPred`, `starStep`, `starStep_add_singleton`, `starStep_le_roots`,
  `rootsComplement_starStep_add`, `gaplessChainPoly_eq_iff`, `roots_lcxQuotQ_eq_starStep`:
  minimum-distance predecessor $\hat{\beta}$ and star operation $X \star \beta$.
* `ell`, `ell_eq_zero_iff`, `ell_starStep_add_one_le`, `ell_eq_zero_iff_isSimpleModule`,
  `exists_minimal_lcx_of_zero_lt_ell`, `exists_minimal_lcx_of_not_isSimpleModule`,
  `length_acx_le`, `isFiniteLength_acx`, `torusTwistModSubmoduleOrderIso`,
  `length_torusTwistMod_eq`, `isFiniteLength_categoryU1`: length upper bound $\ell(Z)$ and finite
  length of all rank-one Cartan-free modules.
* `acx_inf_ne_bot`, `eq_of_isSimpleModule_acx_submodule`,
  `socle_eq_of_isSimpleModule_acx_submodule`,
  `sameIntShiftCoset`, `equivalence_sameIntShiftCoset`, `multisetCosetFilter`,
  `existsUnique_ell_eq_zero_same_coset_card`, `acxSocleRoots`, `acxSocleRoots_le`,
  `ell_acxSocleRoots`, `acxSocleRoots_starStep`, `isSimpleModule_socle_acx`, `socle_acx_equiv`,
  `eq_acxSocleRoots_of_socle_equiv`, `existsUnique_acxSocleRoots_eq_coset_card`,
  `isSimpleModule_socle_categoryU1`: simplicity and uniqueness of the socle $A_C(X^\star)$ and
  maximal-chain uniqueness characterization of $X^\star$.

## Source correspondence

In `main.tex` (`arXiv:2308.07881`):
* Lines 589--605: `multisetFilterLT`, `starDist`, `starPred`, `starStep`,
  `roots_lcxQuotQ_eq_starStep`.
* Lines 606--618: `ell`, `ell_eq_zero_iff_isSimpleModule`,
  `ell_starStep_add_one_le`, `length_acx_le`, `isFiniteLength_acx`, `isFiniteLength_categoryU1`.
* Lines 624--636 (socle Corollary and maximal-chain Remark): `acx_inf_ne_bot`, `acxSocleRoots`,
  `isSimpleModule_socle_acx`, `socle_acx_equiv`, `eq_acxSocleRoots_of_socle_equiv`,
  `existsUnique_acxSocleRoots_eq_coset_card`, `isSimpleModule_socle_categoryU1`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_07881

open Polynomial CategoryTheory Algebra
open PaperLib.Algebra PaperLib.Algebra.SmithAlgebra

universe u

/-! ### 1. Shift-filtered multisets, $\hat{\beta}$, and the star step $X \star \beta$ -/

section StarOperation

section MultisetFilters

variable {k : Type*} [Ring k]

/-- Submultiset $Z_{\undernegpreccurlyeq \beta} = \{\alpha \in Z \mid \alpha \prec \beta\}$ without
exposing a decidability binder. -/
@[expose] def multisetFilterLT (Z : Multiset k) (β : k) : Multiset k :=
  @Multiset.filter _ (fun α ↦ intShiftLT α β) (Classical.decPred _) Z

/-- Definitional characterization of `multisetFilterLT`. -/
theorem multisetFilterLT_def (Z : Multiset k) (β : k) :
    multisetFilterLT Z β =
      @Multiset.filter _ (fun α ↦ intShiftLT α β) (Classical.decPred _) Z := rfl

@[simp, grind =] theorem mem_multisetFilterLT_iff (Z : Multiset k) (β α : k) :
    α ∈ multisetFilterLT Z β ↔ α ∈ Z ∧ intShiftLT α β := by
  classical rw [multisetFilterLT_def, Multiset.mem_filter]

/-- `multisetFilterLT Z β` is a submultiset of `Z`. -/
theorem multisetFilterLT_le (Z : Multiset k) (β : k) : multisetFilterLT Z β ≤ Z := by
  classical rw [multisetFilterLT_def]; exact Multiset.filter_le _ _

@[simp, grind =] theorem multisetFilterLT_zero (β : k) :
    multisetFilterLT (0 : Multiset k) β = 0 := by
  classical simp [multisetFilterLT_def]

@[simp, grind =] theorem multisetFilterLT_add (Z₁ Z₂ : Multiset k) (β : k) :
    multisetFilterLT (Z₁ + Z₂) β = multisetFilterLT Z₁ β + multisetFilterLT Z₂ β := by
  classical simp [multisetFilterLT_def]

/-- Submultiset $Z_{\succcurlyeq \beta} = \{\alpha \in Z \mid \beta \preccurlyeq \alpha\}$ without
exposing a decidability binder. -/
@[expose] def multisetFilterGE (Z : Multiset k) (β : k) : Multiset k :=
  @Multiset.filter _ (fun α ↦ intShiftLE β α) (Classical.decPred _) Z

/-- Definitional characterization of `multisetFilterGE`. -/
theorem multisetFilterGE_def (Z : Multiset k) (β : k) :
    multisetFilterGE Z β =
      @Multiset.filter _ (fun α ↦ intShiftLE β α) (Classical.decPred _) Z := rfl

@[simp, grind =] theorem mem_multisetFilterGE_iff (Z : Multiset k) (β α : k) :
    α ∈ multisetFilterGE Z β ↔ α ∈ Z ∧ intShiftLE β α := by
  classical rw [multisetFilterGE_def, Multiset.mem_filter]

/-- `multisetFilterGE Z β` is a submultiset of `Z`. -/
theorem multisetFilterGE_le (Z : Multiset k) (β : k) : multisetFilterGE Z β ≤ Z := by
  classical rw [multisetFilterGE_def]; exact Multiset.filter_le _ _

@[simp, grind =] theorem multisetFilterGE_zero (β : k) :
    multisetFilterGE (0 : Multiset k) β = 0 := by
  classical simp [multisetFilterGE_def]

@[simp, grind =] theorem multisetFilterGE_add (Z₁ Z₂ : Multiset k) (β : k) :
    multisetFilterGE (Z₁ + Z₂) β = multisetFilterGE Z₁ β + multisetFilterGE Z₂ β := by
  classical simp [multisetFilterGE_def]

private lemma card_filter_add_singleton {α : Type*} (p : α → Prop) [DecidablePred p]
    {Z₁ Z₂ : Multiset α} {a b : α} (h : Z₁ + {b} = Z₂ + {a}) :
    (Z₁.filter p).card + (if p b then 1 else 0) = (Z₂.filter p).card + (if p a then 1 else 0) := by
  have h1 := congrArg (fun M : Multiset α ↦ (M.filter p).card) h
  simpa only [Multiset.filter_add, Multiset.card_add, Multiset.filter_singleton,
    Multiset.card_singleton, apply_ite Multiset.card, Multiset.empty_eq_zero,
    Multiset.card_zero] using h1

/-- `multisetFilterLT Z β` is nonzero iff some `α ∈ Z` satisfies `intShiftLT α β`. -/
theorem multisetFilterLT_ne_zero_iff (Z : Multiset k) (β : k) :
    multisetFilterLT Z β ≠ 0 ↔ ∃ α ∈ Z, intShiftLT α β := by
  rw [ne_eq, Multiset.eq_zero_iff_forall_notMem]
  push Not
  simp only [mem_multisetFilterLT_iff]

end MultisetFilters

section StarDefs

variable {k : Type*} [Field k]

/-- Positive distance `min {β - α | α ∈ (rootsComplement u C X)_{\prec β}}` realizing
$\hat{\beta}$. -/
@[expose] def starDist (u : k[X]) (C : k) (X : Multiset k) (β : k) : ℕ :=
  sInf { n : ℕ | 1 ≤ n ∧ β - (n : k) ∈ rootsComplement u C X }

/-- Definitional characterization of `starDist`. -/
theorem starDist_def (u : k[X]) (C : k) (X : Multiset k) (β : k) :
    starDist u C X β = sInf { n : ℕ | 1 ≤ n ∧ β - (n : k) ∈ rootsComplement u C X } := rfl

/-- The closest predecessor
$\hat{\beta} \in (\mathrm{Roots}_{u+C} \setminus X)_{\undernegpreccurlyeq \beta}$ to $\beta$. -/
@[expose] def starPred (u : k[X]) (C : k) (X : Multiset k) (β : k) : k :=
  β - (starDist u C X β : k)

/-- Definitional characterization of `starPred`. -/
theorem starPred_def (u : k[X]) (C : k) (X : Multiset k) (β : k) :
    starPred u C X β = β - (starDist u C X β : k) := rfl

/-- The star operation $X \star \beta = \{\hat{\beta}\} + (X \setminus \{\beta\})$, defined without
exposing `DecidableEq k`. -/
@[expose] def starStep (u : k[X]) (C : k) (X : Multiset k) (β : k) : Multiset k :=
  starPred u C X β ::ₘ @Multiset.erase _ (Classical.decEq k) X β

/-- Definitional characterization of `starStep`. -/
theorem starStep_def (u : k[X]) (C : k) (X : Multiset k) (β : k) :
    starStep u C X β =
      starPred u C X β ::ₘ @Multiset.erase _ (Classical.decEq k) X β := rfl

/-- Adding `{β}` to `starStep u C X β` recovers `X + {starPred u C X β}` when `β ∈ X`. -/
theorem starStep_add_singleton (u : k[X]) (C : k) {X : Multiset k} {β : k} (hβ : β ∈ X) :
    starStep u C X β + {β} = X + {starPred u C X β} := by
  classical
  rw [starStep_def]
  calc (starPred u C X β ::ₘ X.erase β) + {β}
      = starPred u C X β ::ₘ (X.erase β + {β}) := Multiset.cons_add _ _ _
    _ = starPred u C X β ::ₘ X := by rw [add_comm (X.erase β), Multiset.singleton_add,
        Multiset.cons_erase hβ]
    _ = {starPred u C X β} + X := (Multiset.singleton_add _ _).symm
    _ = X + {starPred u C X β} := add_comm _ _

end StarDefs

section StarProps

variable {k : Type*} [Field k] [CharZero k]

omit [CharZero k] in
private lemma starDist_set_nonempty (u : k[X]) (C : k) (X : Multiset k) {β : k}
    (hnon : multisetFilterLT (rootsComplement u C X) β ≠ 0) :
    { n : ℕ | 1 ≤ n ∧ β - (n : k) ∈ rootsComplement u C X }.Nonempty := by
  obtain ⟨α, hα, n, hn1, hn⟩ := (multisetFilterLT_ne_zero_iff (rootsComplement u C X) β).mp hnon
  exact ⟨n, hn1, by rwa [show β - (n : k) = α by linear_combination hn]⟩

omit [CharZero k] in
/-- When `(rootsComplement u C X)_{\prec β}` is nonempty, `starPred u C X β` lies in
`rootsComplement u C X`. -/
theorem starPred_mem_rootsComplement (u : k[X]) (C : k) (X : Multiset k) {β : k}
    (hnon : multisetFilterLT (rootsComplement u C X) β ≠ 0) :
    starPred u C X β ∈ rootsComplement u C X :=
  (Nat.sInf_mem (starDist_set_nonempty u C X hnon)).2

omit [CharZero k] in
/-- When `(rootsComplement u C X)_{\prec β}` is nonempty, `intShiftLT (starPred u C X β) β`. -/
theorem intShiftLT_starPred (u : k[X]) (C : k) (X : Multiset k) {β : k}
    (hnon : multisetFilterLT (rootsComplement u C X) β ≠ 0) :
    intShiftLT (starPred u C X β) β :=
  ⟨starDist u C X β, (Nat.sInf_mem (starDist_set_nonempty u C X hnon)).1,
    by rw [starPred_def]; abel⟩

/-- Every element of `rootsComplement u C X` strictly below `β` satisfies
`intShiftLE α (starPred u C X β)`. -/
theorem le_starPred_of_intShiftLT (u : k[X]) (C : k) (X : Multiset k) {α β : k}
    (hα : α ∈ rootsComplement u C X) (hlt : intShiftLT α β) :
    intShiftLE α (starPred u C X β) := by
  rcases hlt with ⟨n, hn1, hn⟩
  have hmem : n ∈ { m : ℕ | 1 ≤ m ∧ β - (m : k) ∈ rootsComplement u C X } :=
    ⟨hn1, by rwa [show β - (n : k) = α by linear_combination hn]⟩
  have hle : starDist u C X β ≤ n := Nat.sInf_le hmem
  refine ⟨n - starDist u C X β, ?_⟩
  have hcast : ((n - starDist u C X β : ℕ) : k) + (starDist u C X β : k) = (n : k) := by
    exact_mod_cast Nat.sub_add_cancel hle
  rw [starPred_def]
  linear_combination hn - hcast

/-- Unique characterization of `starPred u C X β` as the maximum element of
`(rootsComplement u C X)_{\prec β}` under `intShiftLE` (minimum distance to `β`). -/
theorem existsUnique_starPred (u : k[X]) (C : k) (X : Multiset k) {β : k}
    (hnon : multisetFilterLT (rootsComplement u C X) β ≠ 0) :
    ∃! α ∈ multisetFilterLT (rootsComplement u C X) β,
      ∀ γ ∈ multisetFilterLT (rootsComplement u C X) β, intShiftLE γ α := by
  refine ⟨starPred u C X β, ⟨(mem_multisetFilterLT_iff _ _ _).mpr
    ⟨starPred_mem_rootsComplement u C X hnon, intShiftLT_starPred u C X hnon⟩, fun γ hγ ↦ ?_⟩,
    fun α' ⟨hα', hmax⟩ ↦ intShiftLE_antisymm ?_ (hmax _ ((mem_multisetFilterLT_iff _ _ _).mpr
      ⟨starPred_mem_rootsComplement u C X hnon, intShiftLT_starPred u C X hnon⟩))⟩
  · rw [mem_multisetFilterLT_iff] at hγ
    exact le_starPred_of_intShiftLT u C X hγ.1 hγ.2
  · rw [mem_multisetFilterLT_iff] at hα'
    exact le_starPred_of_intShiftLT u C X hα'.1 hα'.2

omit [CharZero k] in
/-- `starStep u C X β` remains a submultiset of `(u + C).roots`. -/
theorem starStep_le_roots (u : k[X]) (C : k) {X : Multiset k}
    (hX : X ≤ (u + Polynomial.C C).roots) {β : k} (hβ : β ∈ X)
    (hnon : multisetFilterLT (rootsComplement u C X) β ≠ 0) :
    starStep u C X β ≤ (u + Polynomial.C C).roots := by
  have hadd : starStep u C X β + {β} ≤ (u + Polynomial.C C).roots := by
    rw [starStep_add_singleton u C hβ, ← rootsComplement_add_eq u C X hX,
      add_comm (rootsComplement u C X)]
    exact add_le_add_right (Multiset.singleton_le.mpr (starPred_mem_rootsComplement u C X hnon)) X
  exact le_trans le_self_add hadd

omit [CharZero k] in
/-- Complementary multiset relation under `starStep`:
`rootsComplement u C (starStep u C X β) + {starPred u C X β} = rootsComplement u C X + {β}`. -/
theorem rootsComplement_starStep_add (u : k[X]) (C : k) {X : Multiset k}
    (hX : X ≤ (u + Polynomial.C C).roots) {β : k} (hβ : β ∈ X)
    (hnon : multisetFilterLT (rootsComplement u C X) β ≠ 0) :
    rootsComplement u C (starStep u C X β) + {starPred u C X β} =
      rootsComplement u C X + {β} := by
  have hX' := starStep_le_roots u C hX hβ hnon
  refine add_right_cancel (b := X) ?_
  calc rootsComplement u C (starStep u C X β) + {starPred u C X β} + X
      = rootsComplement u C (starStep u C X β) + (X + {starPred u C X β}) := by abel
    _ = rootsComplement u C (starStep u C X β) + (starStep u C X β + {β}) := by
          rw [starStep_add_singleton u C hβ]
    _ = (rootsComplement u C (starStep u C X β) + starStep u C X β) + {β} := by abel
    _ = (u + Polynomial.C C).roots + {β} := by rw [rootsComplement_add_eq u C _ hX']
    _ = (rootsComplement u C X + X) + {β} := by rw [rootsComplement_add_eq u C X hX]
    _ = rootsComplement u C X + {β} + X := by abel

/-- In characteristic zero, a positive-length gapless chain polynomial uniquely determines its
starting root `a` and length `m`. -/
theorem gaplessChainPoly_eq_iff {a a' : k} {m m' : ℕ} (hm : 1 ≤ m) (hm' : 1 ≤ m') :
    gaplessChainPoly a m = gaplessChainPoly a' m' ↔ a = a' ∧ m = m' := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hm_eq⟩ ↦ by subst ha hm_eq; rfl⟩
  have hdeg := congrArg Polynomial.natDegree h
  rw [natDegree_gaplessChainPoly, natDegree_gaplessChainPoly] at hdeg
  have hr := congrArg Polynomial.roots h
  have ha_mem : a ∈ (gaplessChainPoly a' m').roots :=
    hr ▸ (mem_roots_gaplessChainPoly_iff a m a).mpr ⟨0, hm, by simp⟩
  obtain ⟨j, _, hj⟩ := (mem_roots_gaplessChainPoly_iff a' m' a).mp ha_mem
  have ha'_mem : a' ∈ (gaplessChainPoly a m).roots :=
    hr.symm ▸ (mem_roots_gaplessChainPoly_iff a' m' a').mpr ⟨0, hm', by simp⟩
  obtain ⟨i, _, hi⟩ := (mem_roots_gaplessChainPoly_iff a m a').mp ha'_mem
  have hij : i + j = 0 := Nat.cast_eq_zero.mp (by push_cast; linear_combination hi.symm + hj.symm)
  have hj0 : j = 0 := by omega
  simp only [hj0, Nat.cast_zero, add_zero] at hj
  exact ⟨hj, hdeg⟩

/-- For any nonzero minimal `t ∈ LCX u C X \ {1}` with `t = gaplessChainPoly a m`, the closest
predecessor `starPred u C X (a + (m - 1))` equals `a - 1` and `(lcxQuotQ X t).roots` equals
`starStep u C X (a + (m - 1))`. -/
theorem roots_lcxQuotQ_eq_starStep [IsAlgClosed k] {g u : k[X]} (hu : delta k u = g) (hg : g ≠ 0)
    (C : k) (X : Multiset k) (hX : X ≤ (u + Polynomial.C C).roots) {t : LCX u C X}
    (hmin : Minimal (fun s : LCX u C X ↦ (s : k[X]) ≠ 1) t) {a : k} {m : ℕ} (hm : 1 ≤ m)
    (ht : (t : k[X]) = gaplessChainPoly a m) :
    starPred u C X (a + ((m - 1 : ℕ) : k)) = a - 1 ∧
      (lcxQuotQ X t).roots = starStep u C X (a + ((m - 1 : ℕ) : k)) := by
  have ht0 : (t : k[X]) ≠ 0 := ht ▸ gaplessChainPoly_ne_zero a m
  obtain ⟨a', m', hm', ht', ha', hb', hlt', hmax', _, hq⟩ :=
    minimal_lcx_gaplessChainPoly_step hu hg C X hX hmin ht0
  obtain ⟨rfl, rfl⟩ := (gaplessChainPoly_eq_iff hm' hm).mp (ht'.symm.trans ht)
  let β : k := a' + ((m' - 1 : ℕ) : k)
  have hnon : multisetFilterLT (rootsComplement u C X) β ≠ 0 :=
    (multisetFilterLT_ne_zero_iff (rootsComplement u C X) β).mpr ⟨a' - 1, ha', hlt'⟩
  have hpred : starPred u C X β = a' - 1 :=
    intShiftLE_antisymm
      (hmax' (starPred u C X β) (starPred_mem_rootsComplement u C X hnon)
        (intShiftLT_starPred u C X hnon))
      (le_starPred_of_intShiftLT u C X ha' hlt')
  refine ⟨hpred, add_right_cancel (b := {β}) ?_⟩
  rw [starStep_add_singleton u C hb', hpred]
  exact hq

end StarProps

end StarOperation

/-! ### 2. Length invariant $\ell(Z)$ and finite length in $\mathfrak{U}_1$ -/

section LengthBound

variable {k : Type*} [Field k] [CharZero k]

/-- The upper bound invariant
$\ell(Z) = \sum_{\beta \in Z} |(\mathrm{Roots}_{u+C} \setminus Z)_{\prec \beta}|$. -/
@[expose] def ell (u : k[X]) (C : k) (Z : Multiset k) : ℕ :=
  (Z.map fun β ↦ (multisetFilterLT (rootsComplement u C Z) β).card).sum

omit [CharZero k] in
/-- Definitional characterization of `ell`. -/
theorem ell_def (u : k[X]) (C : k) (Z : Multiset k) :
    ell u C Z = (Z.map fun β ↦ (multisetFilterLT (rootsComplement u C Z) β).card).sum := rfl

omit [CharZero k] in
/-- `ell u C Z = 0` iff no element of `rootsComplement u C Z` lies strictly below any element
of `Z`. -/
theorem ell_eq_zero_iff (u : k[X]) (C : k) (Z : Multiset k) :
    ell u C Z = 0 ↔ ∀ α ∈ rootsComplement u C Z, ∀ β ∈ Z, ¬ intShiftLT α β := by
  rw [ell_def, Multiset.sum_eq_zero_iff]
  simp only [Multiset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    Multiset.card_eq_zero, Multiset.eq_zero_iff_forall_notMem, mem_multisetFilterLT_iff,
    not_and]
  exact ⟨fun h α hα β hβ ↦ h β hβ α hα, fun h β hβ α hα ↦ h α hα β hβ⟩

/-- Under a single star step `Z ⋆ β`, the length bound strictly decreases:
`ell u C (starStep u C Z β) + 1 ≤ ell u C Z`. -/
theorem ell_starStep_add_one_le (u : k[X]) (C : k) {Z : Multiset k}
    (hZ : Z ≤ (u + Polynomial.C C).roots) {β : k} (hβ : β ∈ Z)
    (hnon : multisetFilterLT (rootsComplement u C Z) β ≠ 0) :
    ell u C (starStep u C Z β) + 1 ≤ ell u C Z := by
  classical
  let Z' := starStep u C Z β
  let Y := rootsComplement u C Z
  let Y' := rootsComplement u C Z'
  let βhat := starPred u C Z β
  have hY : Y' + {βhat} = Y + {β} := rootsComplement_starStep_add u C hZ hβ hnon
  have hZ_eq : Z' + {β} = Z + {βhat} := starStep_add_singleton u C hβ
  have hlt_β : intShiftLT βhat β := intShiftLT_starPred u C Z hnon
  have hsum_le : ∀ (M : Multiset k) (f g : k → ℕ), (∀ x ∈ M, f x ≤ g x) →
      (M.map f).sum ≤ (M.map g).sum := by
    intro M f g hfg
    induction M using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      exact Nat.add_le_add (hfg a (Multiset.mem_cons_self a s))
        (ih fun x hx ↦ hfg x (Multiset.mem_cons_of_mem hx))
  have hle_γ : ∀ γ : k, (multisetFilterLT Y' γ).card ≤ (multisetFilterLT Y γ).card := fun γ ↦ by
    rw [multisetFilterLT_def, multisetFilterLT_def]
    have hcard := card_filter_add_singleton (fun α ↦ intShiftLT α γ) hY
    by_cases h1 : intShiftLT βhat γ <;> by_cases h2 : intShiftLT β γ <;>
      simp only [h1, h2, ↓reduceIte] at hcard
    · omega
    · omega
    · exact absurd (intShiftLT_trans hlt_β h2) h1
    · omega
  have hcard_β : (multisetFilterLT Y' β).card + 1 = (multisetFilterLT Y β).card := by
    have hcard := card_filter_add_singleton (fun α ↦ intShiftLT α β) hY
    rw [multisetFilterLT_def, multisetFilterLT_def]
    simp only [hlt_β, intShiftLT_irrefl, ↓reduceIte, add_zero] at hcard
    exact hcard
  have hle_tail : (multisetFilterLT Y' βhat).card ≤ (multisetFilterLT Y' β).card := by
    rw [multisetFilterLT_def, multisetFilterLT_def]
    refine Multiset.card_le_card (Multiset.le_iff_count.mpr fun α ↦ ?_)
    by_cases hα : intShiftLT α βhat
    · rw [Multiset.count_filter_of_pos (p := fun x ↦ intShiftLT x βhat) hα,
        Multiset.count_filter_of_pos (p := fun x ↦ intShiftLT x β) (intShiftLT_trans hα hlt_β)]
    · rw [Multiset.count_filter_of_neg (p := fun x ↦ intShiftLT x βhat) hα]; exact Nat.zero_le _
  have hsum_Z : ell u C Z' + (multisetFilterLT Y' β).card =
      (Z.map fun γ ↦ (multisetFilterLT Y' γ).card).sum + (multisetFilterLT Y' βhat).card := by
    have hmap := congrArg (fun M : Multiset k ↦
      (M.map fun γ ↦ (multisetFilterLT Y' γ).card).sum) hZ_eq
    simpa only [Multiset.map_add, Multiset.sum_add, Multiset.map_singleton,
      Multiset.sum_singleton, ell_def] using hmap
  have hmap_strict : (Z.map fun γ ↦ (multisetFilterLT Y' γ).card).sum + 1 ≤ ell u C Z := by
    obtain ⟨W, hW_eq⟩ := Multiset.exists_cons_of_mem hβ
    have h1 : (Z.map fun γ ↦ (multisetFilterLT Y' γ).card).sum =
        (multisetFilterLT Y' β).card + (W.map fun γ ↦ (multisetFilterLT Y' γ).card).sum := by
      rw [hW_eq, Multiset.map_cons, Multiset.sum_cons]
    have h2 : ell u C Z =
        (multisetFilterLT Y β).card + (W.map fun γ ↦ (multisetFilterLT Y γ).card).sum := by
      rw [ell_def]; change (Z.map fun γ ↦ (multisetFilterLT Y γ).card).sum = _
      rw [hW_eq, Multiset.map_cons, Multiset.sum_cons]
    have hW : (W.map fun γ ↦ (multisetFilterLT Y' γ).card).sum ≤
        (W.map fun γ ↦ (multisetFilterLT Y γ).card).sum :=
      hsum_le W _ _ fun γ _ ↦ hle_γ γ
    omega
  change ell u C Z' + 1 ≤ ell u C Z
  omega

/-- Over an algebraically closed field of characteristic zero, `A_C(Z)` is simple iff
`ell u C Z = 0`. -/
theorem ell_eq_zero_iff_isSimpleModule [IsAlgClosed k] {g u : k[X]} (hu : delta k u = g)
    (hg : g ≠ 0) (C : k) (Z : Multiset k) (hZ : Z ≤ (u + Polynomial.C C).roots) :
    ell u C Z = 0 ↔ IsSimpleModule (SmithAlgebra k g) (ACX hu hg C Z hZ) := by
  rw [ell_eq_zero_iff, isSimpleModule_acx_iff]

/-- If `0 < ell u C Z`, there exists a nonzero minimal element `t` in `LCX u C Z \ {1}` realizing a
gapless chain polynomial `gaplessChainPoly a m`. -/
theorem exists_minimal_lcx_of_zero_lt_ell [IsAlgClosed k] {g u : k[X]} (hu : delta k u = g)
    (hg : g ≠ 0) (C : k) (Z : Multiset k) (hZ : Z ≤ (u + Polynomial.C C).roots)
    (hell : 0 < ell u C Z) :
    ∃ (t : LCX u C Z) (a : k) (m : ℕ), 1 ≤ m ∧ (t : k[X]) = gaplessChainPoly a m ∧
      Minimal (fun s : LCX u C Z ↦ (s : k[X]) ≠ 1) t := by
  classical
  have hex : ∃ n : ℕ, 1 ≤ n ∧
      ∃ α ∈ rootsComplement u C Z, ∃ β ∈ Z, β - α = (n : k) := by
    by_contra hnone; push Not at hnone
    have hz : ell u C Z = 0 := (ell_eq_zero_iff u C Z).mpr fun α hα β hβ ⟨n, hn1, hn⟩ ↦
      hnone n hn1 α hα β hβ hn
    omega
  let m := Nat.find hex
  have hm_spec := Nat.find_spec hex
  have hm1 : 1 ≤ m := hm_spec.1
  obtain ⟨α, hα, β, hβ, hba⟩ := hm_spec.2
  let a : k := α + 1
  have ha_rc : a - 1 ∈ rootsComplement u C Z := by simpa only [a, add_sub_cancel_right] using hα
  have hβ_eq : β = a + ((m - 1 : ℕ) : k) := by
    have hm_cast : ((m - 1 : ℕ) : k) + 1 = (m : k) := by
      rw [Nat.cast_sub hm1, Nat.cast_one, sub_add_cancel]
    dsimp only [a]; linear_combination hba - hm_cast
  let t : LCX u C Z := ⟨gaplessChainPoly a m, gaplessChainPoly_mem_lcx_of_ge_one u C Z hm1 ha_rc
    (hβ_eq ▸ hβ)⟩
  refine ⟨t, a, m, hm1, rfl, (minimal_lcx_iff hu hg C Z hZ t).mpr (Or.inr ?_)⟩
  refine ⟨a, m, hm1, rfl, ha_rc, hβ_eq ▸ hβ, fun i hi hiZ ↦ ?_, fun i hi1 him hiY ↦ ?_⟩
  · have hlt_m : i + 1 < m := by omega
    refine Nat.find_min hex hlt_m ⟨Nat.succ_pos i, α, hα, a + (i : k), hiZ, ?_⟩
    dsimp only [a]; push_cast; abel
  · have hlt_m : m - i < m := by omega
    refine Nat.find_min hex hlt_m ⟨by omega, a + (i : k) - 1, hiY, β, hβ, ?_⟩
    have hm_sub : ((m - i : ℕ) : k) + (i : k) = (m : k) := by
      exact_mod_cast Nat.sub_add_cancel (le_of_lt him)
    linear_combination hba - hm_sub

/-- Every non-simple `ACX` module admits a nonzero minimal element in `LCX u C Z \ {1}`. -/
theorem exists_minimal_lcx_of_not_isSimpleModule [IsAlgClosed k] {g u : k[X]}
    (hu : delta k u = g) (hg : g ≠ 0) (C : k) (Z : Multiset k)
    (hZ : Z ≤ (u + Polynomial.C C).roots)
    (hns : ¬ IsSimpleModule (SmithAlgebra k g) (ACX hu hg C Z hZ)) :
    ∃ (t : LCX u C Z) (a : k) (m : ℕ), 1 ≤ m ∧ (t : k[X]) = gaplessChainPoly a m ∧
      Minimal (fun s : LCX u C Z ↦ (s : k[X]) ≠ 1) t := by
  have hpos : 0 < ell u C Z :=
    Nat.pos_of_ne_zero fun hz ↦ hns ((ell_eq_zero_iff_isSimpleModule hu hg C Z hZ).mp hz)
  exact exists_minimal_lcx_of_zero_lt_ell hu hg C Z hZ hpos

/-- Length upper bound:
`Module.length (SmithAlgebra k g) (ACX hu hg C X hX) ≤ ell u C X + 1`. -/
theorem length_acx_le [IsAlgClosed k] {g u : k[X]} (hu : delta k u = g) (hg : g ≠ 0)
    (C : k) (X : Multiset k) (hX : X ≤ (u + Polynomial.C C).roots) :
    Module.length (SmithAlgebra k g) (ACX hu hg C X hX) ≤ (ell u C X + 1 : ℕ) := by
  suffices h : ∀ n : ℕ, ∀ Z : Multiset k, ∀ hZ : Z ≤ (u + Polynomial.C C).roots,
      ell u C Z ≤ n →
        Module.length (SmithAlgebra k g) (ACX hu hg C Z hZ) ≤ (ell u C Z + 1 : ℕ) from
    h (ell u C X) X hX le_rfl
  intro n; induction n with
  | zero =>
    intro Z hZ hle
    have h0 : ell u C Z = 0 := Nat.eq_zero_of_le_zero hle
    have _ : IsSimpleModule (SmithAlgebra k g) (ACX hu hg C Z hZ) :=
      (ell_eq_zero_iff_isSimpleModule hu hg C Z hZ).mp h0
    rw [Module.length_eq_one, h0]; simp
  | succ n ih =>
    intro Z hZ hle
    rcases Nat.eq_zero_or_pos (ell u C Z) with h0 | hpos
    · have _ : IsSimpleModule (SmithAlgebra k g) (ACX hu hg C Z hZ) :=
        (ell_eq_zero_iff_isSimpleModule hu hg C Z hZ).mp h0
      rw [Module.length_eq_one, h0]; simp
    · obtain ⟨t, a, m, hm, ht, hmin⟩ := exists_minimal_lcx_of_zero_lt_ell hu hg C Z hZ hpos
      have ht0 : (t : k[X]) ≠ 0 := ht ▸ gaplessChainPoly_ne_zero a m
      obtain ⟨a', m', hm', ht', ha', hb', hlt', _⟩ :=
        minimal_lcx_gaplessChainPoly_step hu hg C Z hZ hmin ht0
      obtain ⟨rfl, rfl⟩ := (gaplessChainPoly_eq_iff hm' hm).mp (ht'.symm.trans ht)
      let S := acxSubmodule hu hg C Z hZ t
      let eSub := acxSubmoduleEquiv hu hg C Z hZ t ht0
      have _ : IsSimpleModule (SmithAlgebra k g) (ACX hu hg C Z hZ ⧸ S) :=
        isSimpleModule_quotient_of_minimal_lcx hu hg C Z hZ hmin
      have hex : Module.length (SmithAlgebra k g) (ACX hu hg C Z hZ) =
          Module.length (SmithAlgebra k g) (ACX hu hg C (lcxQuotQ Z t).roots
            (roots_lcxQuotQ_le hu hg C Z hZ t ht0)) + 1 := by
        rw [Module.length_eq_add_of_exact S.subtype S.mkQ (Submodule.subtype_injective S)
          (Submodule.mkQ_surjective S) (LinearMap.exact_subtype_mkQ S),
          eSub.length_eq, Module.length_eq_one (R := SmithAlgebra k g) (M := ACX hu hg C Z hZ ⧸ S)]
      have hstep := roots_lcxQuotQ_eq_starStep hu hg C Z hZ hmin hm' ht'
      let β := a' + ((m' - 1 : ℕ) : k)
      have hnon : multisetFilterLT (rootsComplement u C Z) β ≠ 0 :=
        (multisetFilterLT_ne_zero_iff (rootsComplement u C Z) β).mpr ⟨a' - 1, ha', hlt'⟩
      have hell_lt : ell u C (lcxQuotQ Z t).roots + 1 ≤ ell u C Z := by
        rw [hstep.2]; exact ell_starStep_add_one_le u C hZ hb' hnon
      have hih := ih (lcxQuotQ Z t).roots (roots_lcxQuotQ_le hu hg C Z hZ t ht0) (by omega)
      have hell_enat : ((ell u C (lcxQuotQ Z t).roots + 1 : ℕ) : ℕ∞) + 1 ≤
          ((ell u C Z + 1 : ℕ) : ℕ∞) := by
        exact_mod_cast Nat.add_le_add_right hell_lt 1
      rw [hex]
      exact le_trans (add_le_add hih le_rfl) hell_enat

/-- Every canonical rank-one module `ACX hu hg C X hX` has finite length. -/
theorem isFiniteLength_acx [IsAlgClosed k] {g u : k[X]} (hu : delta k u = g) (hg : g ≠ 0)
    (C : k) (X : Multiset k) (hX : X ≤ (u + Polynomial.C C).roots) :
    IsFiniteLength (SmithAlgebra k g) (ACX hu hg C X hX) :=
  Module.length_ne_top_iff.mp <|
    lt_top_iff_ne_top.mp (lt_of_le_of_lt (length_acx_le hu hg C X hX) (WithTop.coe_lt_top _))

end LengthBound

section TorusTwistSubmodules

variable {R : Type*} [CommRing R] {g : R[X]}

/-- Twisting by a torus automorphism `torusTwist R g μ` induces an order isomorphism on the
`SmithAlgebra R g`-submodule lattice. -/
@[expose] def torusTwistModSubmoduleOrderIso (μ : Rˣ) (M : Type*) [AddCommGroup M]
    [Module (SmithAlgebra R g) M] :
    Submodule (SmithAlgebra R g) M ≃o Submodule (SmithAlgebra R g) (TorusTwistMod μ M) where
  toFun N :=
    { carrier := { v : TorusTwistMod μ M | v.to ∈ N }
      zero_mem' := N.zero_mem
      add_mem' := fun ha hb ↦ N.add_mem ha hb
      smul_mem' := fun a (v : TorusTwistMod μ M) hv ↦ by
        change (a • v).to ∈ N
        rw [TorusTwistMod.to_smul]
        exact N.smul_mem _ hv }
  invFun N' :=
    { carrier := { m : M | TorusTwistMod.of μ m ∈ N' }
      zero_mem' := N'.zero_mem
      add_mem' := fun ha hb ↦ N'.add_mem ha hb
      smul_mem' := fun a m hm ↦ by
        change TorusTwistMod.of μ (a • m) ∈ N'
        have heq : TorusTwistMod.of μ (a • m) =
            (torusTwist R g μ).symm a • TorusTwistMod.of μ m := by
          rw [TorusTwistMod.smul_of, AlgEquiv.apply_symm_apply]
        rw [heq]
        exact N'.smul_mem _ hm }
  left_inv N := by ext m; rfl
  right_inv N' := by ext v; rfl
  map_rel_iff' := Iff.rfl

/-- Twisting a `SmithAlgebra R g`-module by `torusTwist R g μ` preserves its module length. -/
theorem length_torusTwistMod_eq (μ : Rˣ) (M : Type*) [AddCommGroup M]
    [Module (SmithAlgebra R g) M] :
    Module.length (SmithAlgebra R g) (TorusTwistMod μ M) = Module.length (SmithAlgebra R g) M := by
  apply WithBot.coe_injective
  rw [Module.coe_length, Module.coe_length]
  exact (Order.krullDim_eq_of_orderIso (torusTwistModSubmoduleOrderIso (g := g) μ M)).symm

/-- Twisting a `SmithAlgebra R g`-module by `torusTwist R g μ` preserves finite length. -/
theorem isFiniteLength_torusTwistMod_iff (μ : Rˣ) (M : Type*) [AddCommGroup M]
    [Module (SmithAlgebra R g) M] :
    IsFiniteLength (SmithAlgebra R g) (TorusTwistMod μ M) ↔
      IsFiniteLength (SmithAlgebra R g) M := by
  rw [← Module.length_ne_top_iff, ← Module.length_ne_top_iff, length_torusTwistMod_eq]

/-- Twisting by `torusTwist R g μ` commutes with taking the socle submodule. -/
theorem map_torusTwistModSubmoduleOrderIso_socle (μ : Rˣ) (M : Type*) [AddCommGroup M]
    [Module (SmithAlgebra R g) M] :
    torusTwistModSubmoduleOrderIso (g := g) μ M (TauCeti.socle (SmithAlgebra R g) M) =
      TauCeti.socle (SmithAlgebra R g) (TorusTwistMod μ M) := by
  let φ := torusTwistModSubmoduleOrderIso (g := g) μ M
  rw [TauCeti.socle_eq_sSup, TauCeti.socle_eq_sSup, map_sSup]
  congr 1
  ext S
  simp only [Set.mem_image, Set.mem_ofPred_eq, isSimpleModule_iff_isAtom]
  refine ⟨?_, fun hS ↦ ⟨φ.symm S, (φ.symm.isAtom_iff S).mpr hS, φ.apply_symm_apply S⟩⟩
  rintro ⟨T, hT, rfl⟩
  exact (φ.isAtom_iff T).mpr hT

/-- Twisting a `SmithAlgebra R g`-module by `torusTwist R g μ` preserves simplicity of the socle. -/
theorem isSimpleModule_socle_torusTwistMod_iff (μ : Rˣ) (M : Type*) [AddCommGroup M]
    [Module (SmithAlgebra R g) M] :
    IsSimpleModule (SmithAlgebra R g) (TauCeti.socle (SmithAlgebra R g) (TorusTwistMod μ M)) ↔
      IsSimpleModule (SmithAlgebra R g) (TauCeti.socle (SmithAlgebra R g) M) := by
  let φ := torusTwistModSubmoduleOrderIso (g := g) μ M
  rw [isSimpleModule_iff_isAtom, isSimpleModule_iff_isAtom,
    ← map_torusTwistModSubmoduleOrderIso_socle μ M]
  exact φ.isAtom_iff (TauCeti.socle (SmithAlgebra R g) M)

/-- Every object of $\mathfrak{U}_1$ has finite length over `SmithAlgebra k g`
(`\label{prop:finite-length}`, Section 3.3--3.4). -/
theorem isFiniteLength_categoryU1 {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {g u : k[X]} (hu : delta k u = g) (hg : g ≠ 0) (M : CategoryU1 k g) :
    IsFiniteLength (SmithAlgebra k g) M.obj := by
  obtain ⟨μ, C, X, hX, ⟨e⟩⟩ :=
    (isCartanFreeRankOne_iff_exists_torusTwistMod_acx hu hg M.obj).mp M.property
  rw [← Module.length_ne_top_iff, e.length_eq, length_torusTwistMod_eq, Module.length_ne_top_iff]
  exact isFiniteLength_acx hu hg C X hX

end TorusTwistSubmodules

/-! ### 3. Socle of $A_C(X)$, uniqueness of $X^\star$, and maximal-chain remark -/

section SocleAndMaximalChains

section UniformACX

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {g u : k[X]}
  {hu : delta k u = g} {hg : g ≠ 0} {C : k} {X : Multiset k}
  {hX : X ≤ (u + Polynomial.C C).roots}

/-- Any two nonzero `SmithAlgebra k g`-submodules of `ACX hu hg C X hX` have nonzero intersection
(as `ACX` is uniform, being regular rank-one over the domain `k[h]`). -/
theorem acx_inf_ne_bot {N₁ N₂ : Submodule (SmithAlgebra k g) (ACX hu hg C X hX)}
    (h₁ : N₁ ≠ ⊥) (h₂ : N₂ ≠ ⊥) : N₁ ⊓ N₂ ≠ ⊥ := by
  obtain ⟨t₁, rfl⟩ := acxSubmodule_surjective hu hg C X hX N₁
  obtain ⟨t₂, rfl⟩ := acxSubmodule_surjective hu hg C X hX N₂
  have ht₁ : (t₁ : k[X]) ≠ 0 := fun h0 ↦ h₁ ((Submodule.eq_bot_iff _).mpr fun v hv ↦ by
    rw [mem_acxSubmodule_iff, h0, zero_dvd_iff] at hv
    exact (ACX.toPoly hu hg C X hX).injective (by simpa using hv))
  have ht₂ : (t₂ : k[X]) ≠ 0 := fun h0 ↦ h₂ ((Submodule.eq_bot_iff _).mpr fun v hv ↦ by
    rw [mem_acxSubmodule_iff, h0, zero_dvd_iff] at hv
    exact (ACX.toPoly hu hg C X hX).injective (by simpa using hv))
  intro hbot
  let v := ACX.ofPoly hu hg C X hX ((t₁ : k[X]) * (t₂ : k[X]))
  have hv₁ : v ∈ acxSubmodule hu hg C X hX t₁ :=
    (ofPoly_mem_acxSubmodule_iff t₁ _).mpr (dvd_mul_right _ _)
  have hv₂ : v ∈ acxSubmodule hu hg C X hX t₂ :=
    (ofPoly_mem_acxSubmodule_iff t₂ _).mpr (dvd_mul_left _ _)
  have hv0 : v = 0 := by
    have hmem : v ∈ acxSubmodule hu hg C X hX t₁ ⊓ acxSubmodule hu hg C X hX t₂ := ⟨hv₁, hv₂⟩
    rwa [hbot, Submodule.mem_bot] at hmem
  have hmul0 : (t₁ : k[X]) * (t₂ : k[X]) = 0 := by
    have := congrArg (ACX.toPoly hu hg C X hX) hv0
    simpa only [v, ACX.toPoly_ofPoly, map_zero] using this
  exact mul_ne_zero ht₁ ht₂ hmul0

/-- `ACX hu hg C X hX` has at most one simple `SmithAlgebra k g`-submodule. -/
theorem eq_of_isSimpleModule_acx_submodule
    {S₁ S₂ : Submodule (SmithAlgebra k g) (ACX hu hg C X hX)}
    (h₁ : IsSimpleModule (SmithAlgebra k g) S₁) (h₂ : IsSimpleModule (SmithAlgebra k g) S₂) :
    S₁ = S₂ := by
  have ha₁ : IsAtom S₁ := isSimpleModule_iff_isAtom.mp h₁
  have ha₂ : IsAtom S₂ := isSimpleModule_iff_isAtom.mp h₂
  have hinf : S₁ ⊓ S₂ ≠ ⊥ := acx_inf_ne_bot ha₁.1 ha₂.1
  have h12 : S₁ ≤ S₂ := by
    rcases ha₁.le_iff.mp inf_le_left with hbot | heq
    · exact absurd hbot hinf
    · exact heq ▸ inf_le_right
  have h21 : S₂ ≤ S₁ := by
    rcases ha₂.le_iff.mp inf_le_right with hbot | heq
    · exact absurd hbot hinf
    · exact heq ▸ inf_le_left
  exact le_antisymm h12 h21

/-- Any simple submodule of `ACX hu hg C X hX` equals `TauCeti.socle (SmithAlgebra k g) (ACX ...)`.
-/
theorem socle_eq_of_isSimpleModule_acx_submodule
    {S : Submodule (SmithAlgebra k g) (ACX hu hg C X hX)}
    (hS : IsSimpleModule (SmithAlgebra k g) S) :
    TauCeti.socle (SmithAlgebra k g) (ACX hu hg C X hX) = S :=
  le_antisymm
    (TauCeti.socle_le fun _ hT ↦ (eq_of_isSimpleModule_acx_submodule hT hS).le)
    (TauCeti.le_socle hS)

end UniformACX

section MaximalChainCosets

variable {k : Type*} [Field k] [CharZero k]

/-- Equivalence relation of lying in the same $\mathbb{Z}$-coset (same maximal $\preccurlyeq$-chain)
in `k`: `∃ n : ℤ, b - a = n`. -/
@[expose] def sameIntShiftCoset (a b : k) : Prop := ∃ n : ℤ, b - a = (n : k)

omit [CharZero k] in
/-- Definitional characterization of `sameIntShiftCoset`. -/
theorem sameIntShiftCoset_def (a b : k) : sameIntShiftCoset a b = (∃ n : ℤ, b - a = (n : k)) := rfl

omit [CharZero k] in
@[simp, grind =] theorem sameIntShiftCoset_iff (a b : k) :
    sameIntShiftCoset a b ↔ ∃ n : ℤ, b - a = (n : k) := Iff.rfl

omit [CharZero k] in
/-- `sameIntShiftCoset` is an equivalence relation on `k`. -/
theorem equivalence_sameIntShiftCoset : Equivalence (sameIntShiftCoset (k := k)) where
  refl a := ⟨0, by simp⟩
  symm := fun ⟨n, hn⟩ ↦ ⟨-n, by push_cast; linear_combination -hn⟩
  trans := fun ⟨m, hm⟩ ⟨n, hn⟩ ↦ ⟨m + n, by push_cast; linear_combination hm + hn⟩

/-- Elements in the same $\mathbb{Z}$-coset are totally ordered by `intShiftLE` / `intShiftLT`. -/
theorem eq_or_intShiftLT_or_intShiftLT_of_sameIntShiftCoset {a b : k}
    (h : sameIntShiftCoset a b) : b = a ∨ intShiftLT a b ∨ intShiftLT b a := by
  rcases h with ⟨n, hn⟩
  rcases lt_trichotomy n 0 with hneg | rfl | hpos
  · right; right
    refine ⟨(-n).toNat, by omega, ?_⟩
    have hcast : (((-n).toNat : ℕ) : ℤ) = -n := Int.toNat_of_nonneg (by omega)
    have hcastk : (((-n).toNat : ℕ) : k) = -(n : k) := by exact_mod_cast hcast
    linear_combination -hn - hcastk
  · left; exact sub_eq_zero.mp (by simpa using hn)
  · right; left
    refine ⟨n.toNat, by omega, ?_⟩
    have hcast : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg (by omega)
    have hcastk : ((n.toNat : ℕ) : k) = (n : k) := by exact_mod_cast hcast
    linear_combination hn - hcastk

/-- Submultiset of `Z` lying in the $\mathbb{Z}$-coset of `a` (without exposing a decidability
binder). -/
@[expose] def multisetCosetFilter (Z : Multiset k) (a : k) : Multiset k :=
  @Multiset.filter _ (sameIntShiftCoset a) (Classical.decPred _) Z

omit [CharZero k] in
/-- Definitional characterization of `multisetCosetFilter`. -/
theorem multisetCosetFilter_def (Z : Multiset k) (a : k) :
    multisetCosetFilter Z a =
      @Multiset.filter _ (sameIntShiftCoset a) (Classical.decPred _) Z := rfl

omit [CharZero k] in
@[simp, grind =] theorem mem_multisetCosetFilter_iff (Z : Multiset k) (a b : k) :
    b ∈ multisetCosetFilter Z a ↔ b ∈ Z ∧ sameIntShiftCoset a b := by
  classical
  rw [multisetCosetFilter_def, Multiset.mem_filter]

omit [CharZero k] in
/-- A star step `Z ↦ starStep u C Z β` preserves the cardinality of every $\mathbb{Z}$-coset. -/
theorem card_multisetCosetFilter_starStep (u : k[X]) (C : k) {Z : Multiset k} {β : k} (hβ : β ∈ Z)
    (hnon : multisetFilterLT (rootsComplement u C Z) β ≠ 0) (a : k) :
    (multisetCosetFilter (starStep u C Z β) a).card = (multisetCosetFilter Z a).card := by
  classical
  have hstep := starStep_add_singleton u C hβ
  have hcard := card_filter_add_singleton (sameIntShiftCoset a) hstep
  have hsame : sameIntShiftCoset (starPred u C Z β) β := by
    obtain ⟨n, _, hn⟩ := intShiftLT_starPred u C Z hnon
    exact ⟨(n : ℤ), by exact_mod_cast hn⟩
  have hiff : sameIntShiftCoset a β ↔ sameIntShiftCoset a (starPred u C Z β) :=
    ⟨fun h ↦ equivalence_sameIntShiftCoset.trans h (equivalence_sameIntShiftCoset.symm hsame),
      fun h ↦ equivalence_sameIntShiftCoset.trans h hsame⟩
  rw [multisetCosetFilter_def, multisetCosetFilter_def]
  by_cases ha : sameIntShiftCoset a β
  · simp only [ha, hiff.mp ha, ↓reduceIte] at hcard; omega
  · simp only [ha, mt hiff.mpr ha, ↓reduceIte] at hcard; omega

/-- Combinatorial existence and uniqueness (`main.tex` Remark after the socle Corollary): for every
submultiset `X ≤ (u + C).roots`, there is a unique submultiset `Z ≤ (u + C).roots` with
`ell u C Z = 0` having the same intersection cardinality with every maximal $\preccurlyeq$-chain
(every $\mathbb{Z}$-coset) as `X`. -/
theorem existsUnique_ell_eq_zero_same_coset_card (u : k[X]) (C : k) (X : Multiset k)
    (hX : X ≤ (u + Polynomial.C C).roots) :
    ∃! Z : Multiset k, Z ≤ (u + Polynomial.C C).roots ∧ ell u C Z = 0 ∧
      ∀ a : k, (multisetCosetFilter Z a).card = (multisetCosetFilter X a).card := by
  classical
  have hex : ∀ n : ℕ, ∀ W : Multiset k, W ≤ (u + Polynomial.C C).roots → ell u C W ≤ n →
      ∃ Z : Multiset k, Z ≤ (u + Polynomial.C C).roots ∧ ell u C Z = 0 ∧
        ∀ a : k, (multisetCosetFilter Z a).card = (multisetCosetFilter W a).card := by
    intro n; induction n with
    | zero =>
      intro W hW hle
      exact ⟨W, hW, Nat.eq_zero_of_le_zero hle, fun _ ↦ rfl⟩
    | succ n ih =>
      intro W hW hle
      rcases Nat.eq_zero_or_pos (ell u C W) with h0 | hpos
      · exact ⟨W, hW, h0, fun _ ↦ rfl⟩
      · have hne : ∃ β ∈ W, multisetFilterLT (rootsComplement u C W) β ≠ 0 := by
          by_contra hnone; push Not at hnone
          have hz : ell u C W = 0 := (ell_eq_zero_iff u C W).mpr fun α hα β hβ hlt ↦
            ((multisetFilterLT_ne_zero_iff (rootsComplement u C W) β).mpr ⟨α, hα, hlt⟩) (hnone β hβ)
          omega
        obtain ⟨β, hβ, hnon⟩ := hne
        have hW' := starStep_le_roots u C hW hβ hnon
        have hell' := ell_starStep_add_one_le u C hW hβ hnon
        obtain ⟨Z, hZ, hZ0, hZcard⟩ := ih (starStep u C W β) hW' (by omega)
        exact ⟨Z, hZ, hZ0, fun a ↦ (hZcard a).trans
          (card_multisetCosetFilter_starStep u C hβ hnon a)⟩
  obtain ⟨Z₀, hZ₀_le, hZ₀_ell, hZ₀_card⟩ := hex (ell u C X) X hX le_rfl
  refine ⟨Z₀, ⟨hZ₀_le, hZ₀_ell, hZ₀_card⟩, fun Z ⟨hZ_le, hZ_ell, hZ_card⟩ ↦ ?_⟩
  have huniq : ∀ (Z₁ Z₂ : Multiset k),
      Z₁ ≤ (u + Polynomial.C C).roots → Z₂ ≤ (u + Polynomial.C C).roots →
      ell u C Z₁ = 0 → ell u C Z₂ = 0 →
      (∀ a : k, (multisetCosetFilter Z₁ a).card = (multisetCosetFilter Z₂ a).card) →
      Z₁ = Z₂ := by
    intro Z₁ Z₂ h₁ h₂ h1_ell h2_ell hcard
    suffices hle : ∀ (A B : Multiset k),
        A ≤ (u + Polynomial.C C).roots → B ≤ (u + Polynomial.C C).roots →
        ell u C A = 0 → ell u C B = 0 →
        (∀ a : k, (multisetCosetFilter A a).card = (multisetCosetFilter B a).card) →
        ∀ a : k, ¬ A.count a < B.count a by
      ext a
      exact le_antisymm (not_lt.mp (hle Z₂ Z₁ h₂ h₁ h2_ell h1_ell (fun x ↦ (hcard x).symm) a))
        (not_lt.mp (hle Z₁ Z₂ h₁ h₂ h1_ell h2_ell hcard a))
    intro A B hA hB hA0 hB0 hAB a hlt
    have hA_rc : a ∈ rootsComplement u C A := by
      rw [rootsComplement_def, Multiset.mem_sub]
      have hB_le : B.count a ≤ (u + Polynomial.C C).roots.count a := Multiset.le_iff_count.mp hB a
      omega
    have hB_mem : a ∈ B := Multiset.count_pos.mp (by omega)
    have hcnt : ∀ b : k, sameIntShiftCoset a b → A.count b ≤ B.count b := fun b hab ↦ by
      rcases eq_or_intShiftLT_or_intShiftLT_of_sameIntShiftCoset hab with rfl | hgt | hlt_ba
      · exact le_of_lt hlt
      · have hbA : b ∉ A := fun hb ↦ (ell_eq_zero_iff u C A).mp hA0 a hA_rc b hb hgt
        rw [Multiset.count_eq_zero.mpr hbA]; exact Nat.zero_le _
      · have hbB : b ∉ rootsComplement u C B := fun hb ↦
          (ell_eq_zero_iff u C B).mp hB0 b hb a hB_mem hlt_ba
        rw [rootsComplement_def, Multiset.mem_sub, not_lt] at hbB
        exact le_trans (Multiset.le_iff_count.mp hA b) hbB
    have hfle : multisetCosetFilter A a ≤ multisetCosetFilter B a := by
      rw [multisetCosetFilter_def, multisetCosetFilter_def, Multiset.le_iff_count]
      intro b
      by_cases hab : sameIntShiftCoset a b
      · rw [Multiset.count_filter_of_pos hab, Multiset.count_filter_of_pos hab]; exact hcnt b hab
      · rw [Multiset.count_filter_of_neg hab, Multiset.count_filter_of_neg hab]
    have hfne : multisetCosetFilter A a ≠ multisetCosetFilter B a := by
      intro heq
      have hc := congrArg (Multiset.count a) heq
      rw [multisetCosetFilter_def, multisetCosetFilter_def,
        Multiset.count_filter_of_pos (equivalence_sameIntShiftCoset.refl a),
        Multiset.count_filter_of_pos (equivalence_sameIntShiftCoset.refl a)] at hc
      omega
    have hcard_lt := Multiset.card_lt_card (lt_of_le_of_ne hfle hfne)
    have hcard_eq := hAB a
    omega
  exact huniq Z Z₀ hZ_le hZ₀_le hZ_ell hZ₀_ell (fun a ↦ (hZ_card a).trans (hZ₀_card a).symm)

/-- The canonical socle root multiset $X^\star$ attached to `X ≤ (u + C).roots`: the unique
submultiset of `(u + C).roots` with `ell u C X^\star = 0` having the same intersection cardinality
with every $\mathbb{Z}$-coset as `X` (and `0` outside `X ≤ (u + C).roots`). -/
@[expose] def acxSocleRoots (u : k[X]) (C : k) (X : Multiset k) : Multiset k :=
  let _ : Decidable (X ≤ (u + Polynomial.C C).roots) := Classical.dec _
  if hX : X ≤ (u + Polynomial.C C).roots then
    (existsUnique_ell_eq_zero_same_coset_card u C X hX).choose
  else 0

/-- When `X ≤ (u + C).roots`, `acxSocleRoots u C X ≤ (u + C).roots`. -/
theorem acxSocleRoots_le (u : k[X]) (C : k) {X : Multiset k}
    (hX : X ≤ (u + Polynomial.C C).roots) :
    acxSocleRoots u C X ≤ (u + Polynomial.C C).roots := by
  unfold acxSocleRoots
  simp only [hX, ↓reduceDIte]
  exact (existsUnique_ell_eq_zero_same_coset_card u C X hX).choose_spec.1.1

/-- When `X ≤ (u + C).roots`, `ell u C (acxSocleRoots u C X) = 0`. -/
theorem ell_acxSocleRoots (u : k[X]) (C : k) {X : Multiset k}
    (hX : X ≤ (u + Polynomial.C C).roots) :
    ell u C (acxSocleRoots u C X) = 0 := by
  unfold acxSocleRoots
  simp only [hX, ↓reduceDIte]
  exact (existsUnique_ell_eq_zero_same_coset_card u C X hX).choose_spec.1.2.1

/-- `acxSocleRoots u C X` has the same cardinality as `X` in every $\mathbb{Z}$-coset. -/
theorem card_multisetCosetFilter_acxSocleRoots (u : k[X]) (C : k) {X : Multiset k}
    (hX : X ≤ (u + Polynomial.C C).roots) (a : k) :
    (multisetCosetFilter (acxSocleRoots u C X) a).card = (multisetCosetFilter X a).card := by
  unfold acxSocleRoots
  simp only [hX, ↓reduceDIte]
  exact (existsUnique_ell_eq_zero_same_coset_card u C X hX).choose_spec.1.2.2 a

/-- Uniqueness characterization of `acxSocleRoots u C X`: any `Z ≤ (u + C).roots` with
`ell u C Z = 0` and equal $\mathbb{Z}$-coset cardinalities equals `acxSocleRoots u C X`. -/
theorem eq_acxSocleRoots_of_ell_eq_zero (u : k[X]) (C : k) {X Z : Multiset k}
    (hX : X ≤ (u + Polynomial.C C).roots) (hZ : Z ≤ (u + Polynomial.C C).roots)
    (hZ0 : ell u C Z = 0)
    (hcard : ∀ a : k, (multisetCosetFilter Z a).card = (multisetCosetFilter X a).card) :
    Z = acxSocleRoots u C X := by
  unfold acxSocleRoots
  simp only [hX, ↓reduceDIte]
  exact (existsUnique_ell_eq_zero_same_coset_card u C X hX).choose_spec.2 Z ⟨hZ, hZ0, hcard⟩

/-- If `ell u C X = 0`, then `acxSocleRoots u C X = X`. -/
theorem acxSocleRoots_of_ell_eq_zero (u : k[X]) (C : k) {X : Multiset k}
    (hX : X ≤ (u + Polynomial.C C).roots) (h0 : ell u C X = 0) :
    acxSocleRoots u C X = X :=
  (eq_acxSocleRoots_of_ell_eq_zero u C hX hX h0 fun _ ↦ rfl).symm

/-- `acxSocleRoots` is invariant under every star step `X ↦ starStep u C X β`. -/
theorem acxSocleRoots_starStep (u : k[X]) (C : k) {X : Multiset k}
    (hX : X ≤ (u + Polynomial.C C).roots) {β : k} (hβ : β ∈ X)
    (hnon : multisetFilterLT (rootsComplement u C X) β ≠ 0) :
    acxSocleRoots u C (starStep u C X β) = acxSocleRoots u C X := by
  have hX' := starStep_le_roots u C hX hβ hnon
  exact eq_acxSocleRoots_of_ell_eq_zero u C hX (acxSocleRoots_le u C hX')
    (ell_acxSocleRoots u C hX') fun a ↦
      (card_multisetCosetFilter_acxSocleRoots u C hX' a).trans
        (card_multisetCosetFilter_starStep u C hβ hnon a)

/-- Maximal-chain Remark (`main.tex`, lines 634--636): `X^\star = acxSocleRoots u C X` is the
unique submultiset of `(u + C).roots` with `ell = 0` whose intersection with every maximal
$\preccurlyeq$-chain has the same cardinality as that of `X`. -/
theorem existsUnique_acxSocleRoots_eq_coset_card (u : k[X]) (C : k) {X : Multiset k}
    (hX : X ≤ (u + Polynomial.C C).roots) :
    ∀ Z : Multiset k, Z ≤ (u + Polynomial.C C).roots ∧ ell u C Z = 0 ∧
      (∀ a : k, (multisetCosetFilter Z a).card = (multisetCosetFilter X a).card) ↔
        Z = acxSocleRoots u C X := by
  intro Z
  refine ⟨fun ⟨hZ, h0, hcard⟩ ↦ eq_acxSocleRoots_of_ell_eq_zero u C hX hZ h0 hcard, fun h ↦ ?_⟩
  subst h
  exact ⟨acxSocleRoots_le u C hX, ell_acxSocleRoots u C hX,
    card_multisetCosetFilter_acxSocleRoots u C hX⟩

end MaximalChainCosets

section SocleCorollary

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]

/-- Canonical `SmithAlgebra k g`-linear equivalence `ACX ... X₁ ≃ₗ ACX ... X₂` when `X₁ = X₂`. -/
@[expose] def acxEquivOfEq {g u : k[X]} (hu : delta k u = g) (hg : g ≠ 0) (C : k)
    {X₁ X₂ : Multiset k} (hX₁ : X₁ ≤ (u + Polynomial.C C).roots)
    (hX₂ : X₂ ≤ (u + Polynomial.C C).roots) (h : X₁ = X₂) :
    ACX hu hg C X₁ hX₁ ≃ₗ[SmithAlgebra k g] ACX hu hg C X₂ hX₂ := by
  subst h; exact LinearEquiv.refl _ _

/-- Existence of a `SmithAlgebra k g`-linear isomorphism between `TauCeti.socle (ACX X)` and
`ACX (acxSocleRoots u C X)` (socle Corollary, `main.tex` lines 624--632). -/
theorem exists_socle_acx_equiv {g u : k[X]} (hu : delta k u = g) (hg : g ≠ 0)
    (C : k) (X : Multiset k) (hX : X ≤ (u + Polynomial.C C).roots) :
    Nonempty (TauCeti.socle (SmithAlgebra k g) (ACX hu hg C X hX) ≃ₗ[SmithAlgebra k g]
      ACX hu hg C (acxSocleRoots u C X) (acxSocleRoots_le u C hX)) := by
  suffices h : ∀ n : ℕ, ∀ Z : Multiset k, ∀ hZ : Z ≤ (u + Polynomial.C C).roots,
      ell u C Z ≤ n →
        Nonempty (TauCeti.socle (SmithAlgebra k g) (ACX hu hg C Z hZ) ≃ₗ[SmithAlgebra k g]
          ACX hu hg C (acxSocleRoots u C Z) (acxSocleRoots_le u C hZ)) from
    h (ell u C X) X hX le_rfl
  intro n; induction n with
  | zero =>
    intro Z hZ hle
    have h0 : ell u C Z = 0 := Nat.eq_zero_of_le_zero hle
    have _ : IsSimpleModule (SmithAlgebra k g) (ACX hu hg C Z hZ) :=
      (ell_eq_zero_iff_isSimpleModule hu hg C Z hZ).mp h0
    have htop : TauCeti.socle (SmithAlgebra k g) (ACX hu hg C Z hZ) = ⊤ :=
      TauCeti.socle_eq_top
    have hstar : acxSocleRoots u C Z = Z := acxSocleRoots_of_ell_eq_zero u C hZ h0
    let eTop : TauCeti.socle (SmithAlgebra k g) (ACX hu hg C Z hZ) ≃ₗ[SmithAlgebra k g]
        ACX hu hg C Z hZ := (LinearEquiv.ofEq _ _ htop).trans Submodule.topEquiv
    exact ⟨eTop.trans (acxEquivOfEq hu hg C hZ (acxSocleRoots_le u C hZ) hstar.symm)⟩
  | succ n ih =>
    intro Z hZ hle
    rcases Nat.eq_zero_or_pos (ell u C Z) with h0 | hpos
    · have _ : IsSimpleModule (SmithAlgebra k g) (ACX hu hg C Z hZ) :=
        (ell_eq_zero_iff_isSimpleModule hu hg C Z hZ).mp h0
      have htop : TauCeti.socle (SmithAlgebra k g) (ACX hu hg C Z hZ) = ⊤ :=
        TauCeti.socle_eq_top
      have hstar : acxSocleRoots u C Z = Z := acxSocleRoots_of_ell_eq_zero u C hZ h0
      let eTop : TauCeti.socle (SmithAlgebra k g) (ACX hu hg C Z hZ) ≃ₗ[SmithAlgebra k g]
          ACX hu hg C Z hZ := (LinearEquiv.ofEq _ _ htop).trans Submodule.topEquiv
      exact ⟨eTop.trans (acxEquivOfEq hu hg C hZ (acxSocleRoots_le u C hZ) hstar.symm)⟩
    · obtain ⟨t, a, m, hm, ht, hmin⟩ := exists_minimal_lcx_of_zero_lt_ell hu hg C Z hZ hpos
      have ht0 : (t : k[X]) ≠ 0 := ht ▸ gaplessChainPoly_ne_zero a m
      obtain ⟨a', m', hm', ht', ha', hb', hlt', _⟩ :=
        minimal_lcx_gaplessChainPoly_step hu hg C Z hZ hmin ht0
      obtain ⟨rfl, rfl⟩ := (gaplessChainPoly_eq_iff hm' hm).mp (ht'.symm.trans ht)
      let S := acxSubmodule hu hg C Z hZ t
      let eSub := acxSubmoduleEquiv hu hg C Z hZ t ht0
      have hstep := roots_lcxQuotQ_eq_starStep hu hg C Z hZ hmin hm' ht'
      let β := a' + ((m' - 1 : ℕ) : k)
      have hnon : multisetFilterLT (rootsComplement u C Z) β ≠ 0 :=
        (multisetFilterLT_ne_zero_iff (rootsComplement u C Z) β).mpr ⟨a' - 1, ha', hlt'⟩
      have hZ' := roots_lcxQuotQ_le hu hg C Z hZ t ht0
      have hell_lt : ell u C (lcxQuotQ Z t).roots + 1 ≤ ell u C Z := by
        rw [hstep.2]; exact ell_starStep_add_one_le u C hZ hb' hnon
      obtain ⟨eIH⟩ := ih (lcxQuotQ Z t).roots hZ' (by omega)
      have hstar_eq : acxSocleRoots u C (lcxQuotQ Z t).roots = acxSocleRoots u C Z := by
        rw [hstep.2]; exact acxSocleRoots_starStep u C hZ hb' hnon
      let eSocSub : TauCeti.socle (SmithAlgebra k g) S ≃ₗ[SmithAlgebra k g]
          ACX hu hg C (acxSocleRoots u C (lcxQuotQ Z t).roots) (acxSocleRoots_le u C hZ') :=
        (TauCeti.socleEquiv eSub).trans eIH
      have hsimp_star : IsSimpleModule (SmithAlgebra k g)
          (ACX hu hg C (acxSocleRoots u C (lcxQuotQ Z t).roots) (acxSocleRoots_le u C hZ')) :=
        (ell_eq_zero_iff_isSimpleModule hu hg C _ _).mp (ell_acxSocleRoots u C hZ')
      let S₀ : Submodule (SmithAlgebra k g) (ACX hu hg C Z hZ) :=
        (TauCeti.socle (SmithAlgebra k g) S).map S.subtype
      let eS₀ : S₀ ≃ₗ[SmithAlgebra k g]
          ACX hu hg C (acxSocleRoots u C (lcxQuotQ Z t).roots) (acxSocleRoots_le u C hZ') :=
        ((TauCeti.socle (SmithAlgebra k g) S).equivMapOfInjective
          S.subtype (Submodule.subtype_injective S)).symm.trans eSocSub
      have hsimp_S₀ : IsSimpleModule (SmithAlgebra k g) S₀ :=
        eS₀.isSimpleModule_iff.mpr hsimp_star
      have hsoc_eq : TauCeti.socle (SmithAlgebra k g) (ACX hu hg C Z hZ) = S₀ :=
        socle_eq_of_isSimpleModule_acx_submodule hsimp_S₀
      let eFinal : TauCeti.socle (SmithAlgebra k g) (ACX hu hg C Z hZ) ≃ₗ[SmithAlgebra k g]
          ACX hu hg C (acxSocleRoots u C (lcxQuotQ Z t).roots) (acxSocleRoots_le u C hZ') :=
        (LinearEquiv.ofEq _ _ hsoc_eq).trans eS₀
      exact ⟨eFinal.trans (acxEquivOfEq hu hg C (acxSocleRoots_le u C hZ')
        (acxSocleRoots_le u C hZ) hstar_eq)⟩

/-- The socle of `ACX hu hg C X hX` is isomorphic as a `SmithAlgebra k g`-module to
`ACX hu hg C (acxSocleRoots u C X) _`. -/
def socle_acx_equiv {g u : k[X]} (hu : delta k u = g) (hg : g ≠ 0)
    (C : k) (X : Multiset k) (hX : X ≤ (u + Polynomial.C C).roots) :
    TauCeti.socle (SmithAlgebra k g) (ACX hu hg C X hX) ≃ₗ[SmithAlgebra k g]
      ACX hu hg C (acxSocleRoots u C X) (acxSocleRoots_le u C hX) :=
  Classical.choice (exists_socle_acx_equiv hu hg C X hX)

/-- The socle of `ACX hu hg C X hX` is a simple `SmithAlgebra k g`-module
(and hence the unique simple submodule of `ACX hu hg C X hX`). -/
theorem isSimpleModule_socle_acx {g u : k[X]} (hu : delta k u = g) (hg : g ≠ 0)
    (C : k) (X : Multiset k) (hX : X ≤ (u + Polynomial.C C).roots) :
    IsSimpleModule (SmithAlgebra k g) (TauCeti.socle (SmithAlgebra k g) (ACX hu hg C X hX)) :=
  (socle_acx_equiv hu hg C X hX).isSimpleModule_iff.mpr
    ((ell_eq_zero_iff_isSimpleModule hu hg C _ _).mp (ell_acxSocleRoots u C hX))

/-- Uniqueness of the socle parameter via Lemma `\label{lem:distinct-Ac's}`: if `A_C(Z)` is
isomorphic to `TauCeti.socle (ACX hu hg C X hX)`, then `Z = acxSocleRoots u C X`. -/
theorem eq_acxSocleRoots_of_socle_equiv {g u : k[X]} (hu : delta k u = g) (hg : g ≠ 0)
    (C : k) (X Z : Multiset k) (hX : X ≤ (u + Polynomial.C C).roots)
    (hZ : Z ≤ (u + Polynomial.C C).roots)
    (e : TauCeti.socle (SmithAlgebra k g) (ACX hu hg C X hX) ≃ₗ[SmithAlgebra k g]
      ACX hu hg C Z hZ) :
    Z = acxSocleRoots u C X := by
  have heq : Nonempty (TorusTwistMod (1 : kˣ) (ACX hu hg C Z hZ) ≃ₗ[SmithAlgebra k g]
      TorusTwistMod (1 : kˣ) (ACX hu hg C (acxSocleRoots u C X) (acxSocleRoots_le u C hX))) := by
    let eACX := e.symm.trans (socle_acx_equiv hu hg C X hX)
    refine ⟨{ toFun := fun v ↦ TorusTwistMod.of 1 (eACX v.to)
              invFun := fun w ↦ TorusTwistMod.of 1 (eACX.symm w.to)
              left_inv := fun v ↦ TorusTwistMod.ext (eACX.left_inv v.to)
              right_inv := fun w ↦ TorusTwistMod.ext (eACX.right_inv w.to)
              map_add' := fun v₁ v₂ ↦ TorusTwistMod.ext (eACX.map_add v₁.to v₂.to)
              map_smul' := fun a v ↦ TorusTwistMod.ext <| by
                change eACX (torusTwist k g 1 a • v.to) = torusTwist k g 1 a • eACX v.to
                exact eACX.map_smul _ _ }⟩
  exact ((nonempty_linearEquiv_torusTwistMod_acx_iff hu hg 1 1 C C Z _ hZ _).mp heq).2.2

end SocleCorollary

/-- Every object of $\mathfrak{U}_1$ has a simple (hence unique minimal) socle submodule. -/
theorem isSimpleModule_socle_categoryU1 {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {g u : k[X]} (hu : delta k u = g) (hg : g ≠ 0) (M : CategoryU1 k g) :
    IsSimpleModule (SmithAlgebra k g) (TauCeti.socle (SmithAlgebra k g) M.obj) := by
  obtain ⟨μ, C, X, hX, ⟨e⟩⟩ :=
    (isCartanFreeRankOne_iff_exists_torusTwistMod_acx hu hg M.obj).mp M.property
  exact (TauCeti.socleEquiv e).isSimpleModule_iff.mpr <|
    (isSimpleModule_socle_torusTwistMod_iff (g := g) μ (ACX hu hg C X hX)).mpr
      (isSimpleModule_socle_acx hu hg C X hX)

end SocleAndMaximalChains

end Papers.arxiv_2308_07881
