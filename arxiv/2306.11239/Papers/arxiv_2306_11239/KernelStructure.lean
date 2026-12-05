module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Chuzhinov, Andrey Vesnin,
   "Representations of flat virtual braids by automorphisms of free group", arXiv:2306.11239,
   https://arxiv.org/abs/2306.11239. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.Commutator.Basic
public import Papers.arxiv_2306_11239.LocalRepresentations
public import Papers.arxiv_2306_11239.ThetaKernelAction
public import Papers.arxiv_2306_11239.PureThreeStructure

import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.FreeGroup.Reduce
import TauCeti.GroupTheory.FreeGroup.Syllables
import TauCeti.GroupTheory.FreeGroup.TwoGenerator

/-!
# Faithfulness for $n = 2$ and Free Rank-$2$ Subgroups of $\mathrm{Ker}(\Theta_n^{w,m})$ ($n \ge 3$)

This module formalizes the exactness criterion and kernel structure of the local representations
$\Theta_2^{w,m} : FVB_2 \to \mathrm{Aut}(\mathbb{F}_4)$ on two strands, together with the iterated
commutator inclusion $\big[Q_n^i, [M_n^{i+1}, P_n^{i+2}]\big] \le \mathrm{Ker}(\Theta_n^w)$ and
the existence of subgroups isomorphic to the rank-$2$ free group $\mathbb{F}_2$ inside
$\mathrm{Ker}(\Theta_n^w)$ and $\mathrm{Ker}(\Theta_n^{w,m})$ for all $n \ge 3$, arbitrary defining
words $w \in \mathbb{F}_2$, and arbitrary integer tuples $m = (m_1, \dots, m_{n-1})$, in Lean with
standard axioms.

## Main declarations

- `Papers.arxiv_2306_11239.thetaWM_two_ne_one`: nontriviality of
  $\Theta_2^{w,m}$ for all $w$ and $m$.
- `Papers.arxiv_2306_11239.altPrefixWord`,
  `Papers.arxiv_2306_11239.altSuffixWord`,
  `Papers.arxiv_2306_11239.IsNonExactTwoWord`: explicit
  alternating-exponent defining-word condition
  $w(A, B) = A^{k_1} B^{k_2} \cdots A^{k_r} B^{-k_r} \cdots A^{-k_2} B^{-k_1} A^{m_1}$ and its
  equivalences with $w = u \, \tau(u)^{-1} A^{m_1}$ and $(w A^{-m_1}) \, \tau(w A^{-m_1}) = 1$.
- `Papers.arxiv_2306_11239.not_injective_thetaWM_two_iff`,
  `Papers.arxiv_2306_11239.injective_thetaWM_two_iff`,
  `Papers.arxiv_2306_11239.kerThetaWMTwoEquivInt`,
  `Papers.arxiv_2306_11239.etaHom_two_injective`: faithfulness
  characterization and kernel structure for $n = 2$.
- `Papers.arxiv_2306_11239.QSubgroup`,
  `Papers.arxiv_2306_11239.MSubgroup`,
  `Papers.arxiv_2306_11239.PSubgroup`,
  `Papers.arxiv_2306_11239.YSubgroup`,
  `Papers.arxiv_2306_11239.supportedAutSubgroup`:
  local kernel subgroups and support-filtration commutator engine
  (`commutator_QSubgroup_MSubgroup_PSubgroup_le_ker_thetaW`).
- `Papers.arxiv_2306_11239.hZeroElem`,
  `Papers.arxiv_2306_11239.hOneElem`,
  `Papers.arxiv_2306_11239.injective_lift_hZeroElem_hOneElem`,
  `Papers.arxiv_2306_11239.ker_thetaW_contains_freeGroup_two`,
  `Papers.arxiv_2306_11239.ker_thetaWM_contains_freeGroup_two`:
  rank-$2$ free subgroups inside $\mathrm{Ker}(\Theta_n^w)$ and $\mathrm{Ker}(\Theta_n^{w,m})$ for
  $n \ge 3$.

## Source correspondence

- `main.tex` (`arXiv:2306.11239`):
  - Section 3: `thetaWM_two_ne_one`, `altPrefixWord`, `altSuffixWord`,
    `IsNonExactTwoWord`, `not_injective_thetaWM_two_iff`, `injective_thetaWM_two_iff`,
    `ker_thetaWM_two_eq_XSubgroup_of_isNonExactTwoWord`, `kerThetaWMTwoEquivInt`,
    `ker_thetaWM_two_eq_bot_of_not_isNonExactTwoWord`, `etaHom_two_injective`.
  - Section 4: `QSubgroup`, `MSubgroup`, `PSubgroup`,
    `commutator_QSubgroup_MSubgroup_PSubgroup_le_ker_thetaW`, `hZeroElem`, `hOneElem`,
    `injective_lift_hZeroElem_hOneElem`, `ker_thetaW_contains_freeGroup_two`,
    `ker_thetaWM_contains_freeGroup_two`.

## Formalization Notes

None in the results formalized in this module.
-/

public section

open PaperLib.Braid
open PaperLib.Braid.FlatVirtualBraidGroup
open TauCeti.BraidGroup
open scoped commutatorElement

namespace Papers.arxiv_2306_11239

/-! ### 1. Faithfulness and Kernel Structure of $\Theta_2^{w,m}$ on Two Strands -/

section RankTwoFaithfulness

/-- For every defining word `w` and exponent `m`, the two-strand representation
$\Theta_2^{w,m} : FVB_2 \to \mathrm{Aut}(\mathbb{F}_4)$ is nontrivial. -/
theorem thetaWM_two_ne_one (w : FreeGroup (Fin 2)) (m : Fin 1 → ℤ) :
    thetaWM 2 w m ≠ 1 := by
  intro h
  have hy := congrArg (fun φ ↦ applyAut φ (yGen (0 : Fin 2)))
    (DFunLike.congr_fun h (rho (0 : Fin 1)))
  simp only [applyAut_thetaWM_rho_yGen, MonoidHom.one_apply, applyAut_one, yGen_inj] at hy
  have hs0 : (0 : Fin 2) = strand (0 : Fin 1) := Fin.ext (by simp)
  have hs1 : strandSucc (0 : Fin 1) = (1 : Fin 2) := Fin.ext (by simp)
  rw [hs0, transposition_apply_strand, hs1, ← hs0] at hy
  exact absurd hy (by decide)

/-- Alternating prefix word $A^{k_0} B^{k_1} A^{k_2} \cdots B^{k_{2s-1}} A^{k_{2s}}$ in
$\mathbb{F}_2 = \langle A, B \rangle$ of odd syllable count $2s + 1$. -/
def altPrefixWord (s : ℕ) (k : Fin (2 * s + 1) → ℤ) : FreeGroup (Fin 2) :=
  ((List.finRange (2 * s + 1)).map fun j ↦ (if Even j.1 then wordA else wordB) ^ k j).prod

/-- Definitional formula for `altPrefixWord`. -/
lemma altPrefixWord_def (s : ℕ) (k : Fin (2 * s + 1) → ℤ) :
    altPrefixWord s k =
      ((List.finRange (2 * s + 1)).map fun j ↦ (if Even j.1 then wordA else wordB) ^ k j).prod :=
  (rfl)

/-- Alternating reverse-inverse suffix word
$B^{-k_{2s}} A^{-k_{2s-1}} \cdots B^{-k_2} A^{-k_1} B^{-k_0}$ in
$\mathbb{F}_2 = \langle A, B \rangle$. -/
def altSuffixWord (s : ℕ) (k : Fin (2 * s + 1) → ℤ) : FreeGroup (Fin 2) :=
  ((List.finRange (2 * s + 1)).reverse.map fun j ↦
    (if Even j.1 then wordB else wordA) ^ (-k j)).prod

/-- Definitional formula for `altSuffixWord`. -/
lemma altSuffixWord_def (s : ℕ) (k : Fin (2 * s + 1) → ℤ) :
    altSuffixWord s k =
      ((List.finRange (2 * s + 1)).reverse.map fun j ↦
        (if Even j.1 then wordB else wordA) ^ (-k j)).prod :=
  (rfl)

/-- Explicit alternating-exponent word condition characterizing when $\Theta_2^{w,m}$ is not
faithful:
$$w(A, B) = A^{k_1} B^{k_2} \cdots A^{k_r} B^{-k_r} \cdots A^{-k_2} B^{-k_1} A^{m_1}$$
where all interior exponents $k_i$ ($1 < i < r$, i.e. $0 < j < 2s$ in $0$-indexed notation with
$r = 2s + 1$) are nonzero integers. -/
def IsNonExactTwoWord (w : FreeGroup (Fin 2)) (m₀ : ℤ) : Prop :=
  ∃ (s : ℕ) (k : Fin (2 * s + 1) → ℤ),
    (∀ j : Fin (2 * s + 1), 0 < j.1 → j.1 < 2 * s → k j ≠ 0) ∧
    w = altPrefixWord s k * altSuffixWord s k * wordA ^ m₀

/-- Definitional formula for `IsNonExactTwoWord`. -/
lemma IsNonExactTwoWord_def (w : FreeGroup (Fin 2)) (m₀ : ℤ) :
    IsNonExactTwoWord w m₀ =
      ∃ (s : ℕ) (k : Fin (2 * s + 1) → ℤ),
        (∀ j : Fin (2 * s + 1), 0 < j.1 → j.1 < 2 * s → k j ≠ 0) ∧
        w = altPrefixWord s k * altSuffixWord s k * wordA ^ m₀ :=
  (rfl)

/-- Unfolding equivalence for `IsNonExactTwoWord`. -/
@[simp, grind =]
theorem isNonExactTwoWord_iff {w : FreeGroup (Fin 2)} {m₀ : ℤ} :
    IsNonExactTwoWord w m₀ ↔
      ∃ (s : ℕ) (k : Fin (2 * s + 1) → ℤ),
        (∀ j : Fin (2 * s + 1), 0 < j.1 → j.1 < 2 * s → k j ≠ 0) ∧
        w = altPrefixWord s k * altSuffixWord s k * wordA ^ m₀ :=
  Iff.rfl

private lemma inv_list_prod_zpow {G α : Type*} [Group G] (g : α → G) (e : α → ℤ) (l : List α) :
    ((l.map fun x ↦ g x ^ e x).prod)⁻¹ = (l.reverse.map fun x ↦ g x ^ (-e x)).prod := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.map_cons, List.prod_cons, mul_inv_rev, ih, List.reverse_cons, List.map_append,
      List.prod_append, List.map_singleton, List.prod_singleton, zpow_neg]

/-- `altSuffixWord s k` is the inverse of `swapWordAut (altPrefixWord s k)`. -/
theorem altSuffixWord_eq_inv_swapWordAut_altPrefixWord (s : ℕ) (k : Fin (2 * s + 1) → ℤ) :
    altSuffixWord s k = (swapWordAut (altPrefixWord s k))⁻¹ := by
  rw [altPrefixWord_def, altSuffixWord_def, map_list_prod, List.map_map]
  have hmap : (⇑swapWordAut ∘ fun x : Fin (2 * s + 1) ↦
      (if Even x.1 then wordA else wordB) ^ k x) =
      fun x : Fin (2 * s + 1) ↦ (if Even x.1 then wordB else wordA) ^ k x := by
    ext x; simp only [Function.comp_apply, map_zpow]; split_ifs <;> simp
  rw [hmap, inv_list_prod_zpow]

private lemma syllableProd_append {X : Type*} (l₁ l₂ : List (X × ℤ)) :
    FreeGroup.syllableProd (l₁ ++ l₂) =
      FreeGroup.syllableProd l₁ * FreeGroup.syllableProd l₂ := by
  induction l₁ with
  | nil => simp
  | cons a tl ih =>
    rw [List.cons_append, FreeGroup.syllableProd_cons, ih, FreeGroup.syllableProd_cons, mul_assoc]

private lemma fin_two_ne_iff {x y : Fin 2} : x ≠ y ↔ y = if x = 0 then 1 else 0 := by
  fin_cases x <;> fin_cases y <;> decide

private lemma chain_fin_two_fst_aux :
    ∀ (l : List (Fin 2 × ℤ)) (p : Bool),
      l.IsChain (fun a b ↦ a.1 ≠ b.1) →
      (∀ h : 0 < l.length, (l[0]'h).1 = if p then 0 else 1) →
      ∀ (i : ℕ) (hi : i < l.length),
        (l[i]'hi).1 = if (if Even i then p else !p) then 0 else 1
  | [], _, _, _, _, hi => absurd hi (by simp)
  | _ :: _, _, _, h0, 0, hi => by simpa using h0 hi
  | a :: tl, p, hc, h0, i + 1, hi => by
    have ha : a.1 = if p then 0 else 1 := h0 (by simp)
    have htl0 : ∀ h : 0 < tl.length, (tl[0]'h).1 = if (!p) then 0 else 1 := by
      intro h
      cases tl with
      | nil => simp at h
      | cons b tl' =>
        have hab : a.1 ≠ b.1 := (List.isChain_cons_cons.mp hc).1
        rw [fin_two_ne_iff, ha] at hab
        cases p <;> simpa using hab
    have step := chain_fin_two_fst_aux tl (!p) hc.tail htl0 i (Nat.lt_of_succ_lt_succ hi)
    simp only [List.getElem_cons_succ, Nat.even_add_one]
    rw [step]
    by_cases he : Even i <;> cases p <;> simp [he]

private lemma chain_fin_two_fst_eq (l : List (Fin 2 × ℤ))
    (hc : l.IsChain fun a b ↦ a.1 ≠ b.1) (h0 : ∀ h : 0 < l.length, (l[0]'h).1 = 0)
    (i : ℕ) (hi : i < l.length) : (l[i]'hi).1 = if Even i then 0 else 1 := by
  have h := chain_fin_two_fst_aux l true hc (by simpa using h0) i hi
  by_cases he : Even i <;> simpa [he] using h

private lemma syllableProd_eq_prod_map {X : Type*} (l : List (X × ℤ)) :
    FreeGroup.syllableProd l = (l.map fun a ↦ FreeGroup.of a.1 ^ a.2).prod := by
  induction l with
  | nil => simp
  | cons _ _ ih => rw [FreeGroup.syllableProd_cons, List.map_cons, List.prod_cons, ih]

private lemma prod_finRange_getElem {G α : Type*} [Monoid G] (l : List α) (f : α → G) :
    ((List.finRange l.length).map fun j ↦ f (l[j.1]'j.2)).prod = (l.map f).prod := by
  congr 1; exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp

private lemma exists_altPrefixWord (u : FreeGroup (Fin 2)) :
    ∃ (s : ℕ) (k : Fin (2 * s + 1) → ℤ),
      (∀ j : Fin (2 * s + 1), 0 < j.1 → j.1 < 2 * s → k j ≠ 0) ∧
      u = altPrefixWord s k := by
  obtain ⟨t, ht, htu⟩ := FreeGroup.exists_isSyllableNormal u
  obtain ⟨ht0, htc⟩ := FreeGroup.isSyllableNormal_iff.mp ht
  cases t with
  | nil =>
    refine ⟨0, fun _ ↦ 0, fun _ _ hj2 ↦ absurd hj2 (by omega), ?_⟩
    rw [← htu, FreeGroup.syllableProd_nil, altPrefixWord_def]; simp
  | cons a tl =>
    let t₁ : List (Fin 2 × ℤ) := if a.1 = 0 then a :: tl else (0, 0) :: a :: tl
    have ht₁_prod : FreeGroup.syllableProd t₁ = u := by dsimp only [t₁]; split_ifs <;> simp [htu]
    have ht₁_pos : 0 < t₁.length := by dsimp only [t₁]; split_ifs <;> simp
    have ht₁_head : ∀ h : 0 < t₁.length, (t₁[0]'h).1 = 0 := by
      intro h; dsimp only [t₁]; split_ifs with ha0 <;> simp [ha0]
    have ht₁_chain : t₁.IsChain fun x y ↦ x.1 ≠ y.1 := by
      dsimp only [t₁]; split_ifs with ha0
      · exact htc
      · exact List.IsChain.cons_cons (Ne.symm ha0) htc
    have ht₁_nz : ∀ (i : ℕ) (hi : i < t₁.length), 0 < i → (t₁[i]'hi).2 ≠ 0 := by
      intro i; dsimp only [t₁]; split_ifs with ha0
      · intro hi _; exact ht0 _ (List.getElem_mem hi)
      · intro hi hipos
        obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        simp only [List.getElem_cons_succ]; exact ht0 _ (List.getElem_mem _)
    have ht₁_fst := chain_fin_two_fst_eq t₁ ht₁_chain ht₁_head
    rcases Nat.even_or_odd t₁.length with ⟨s, hs⟩ | ⟨s, hs⟩
    · let t₂ : List (Fin 2 × ℤ) := t₁ ++ [(0, 0)]
      have ht₂_len : t₂.length = 2 * s + 1 := by simp [t₂]; omega
      have ht₂_prod : FreeGroup.syllableProd t₂ = u := by simp [t₂, syllableProd_append, ht₁_prod]
      have ht₂_fst : ∀ (i : ℕ) (hi : i < t₂.length), (t₂[i]'hi).1 = if Even i then 0 else 1 := by
        intro i hi
        by_cases hi1 : i < t₁.length
        · rw [List.getElem_append_left hi1]; exact ht₁_fst i hi1
        · obtain rfl : i = t₁.length := by simp [t₂] at hi; omega
          simp [t₂, hs]
      refine ⟨s, fun j ↦ (t₂[j.1]'(by omega)).2, fun j hj1 hj2 ↦ ?_, ?_⟩
      · have hj_lt : j.1 < t₁.length := by omega
        simpa only [t₂, List.getElem_append_left hj_lt] using ht₁_nz j.1 hj_lt hj1
      · rw [← ht₂_prod, syllableProd_eq_prod_map, altPrefixWord_def]
        have hconv : ((List.finRange (2 * s + 1)).map fun j : Fin (2 * s + 1) ↦
            (if Even j.1 then wordA else wordB) ^ (t₂[j.1]'(by omega)).2) =
            (List.finRange t₂.length).map fun j : Fin t₂.length ↦
              FreeGroup.of (t₂[j.1]'j.2).1 ^ (t₂[j.1]'j.2).2 := by
          refine List.ext_getElem (by simp [ht₂_len]) fun i h1 h2 ↦ ?_
          simp only [List.length_map, List.length_finRange] at h1
          simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
          rw [ht₂_fst i (by omega)]; split_ifs <;> simp [wordA_def, wordB_def]
        rw [hconv, prod_finRange_getElem t₂ (fun a ↦ FreeGroup.of a.1 ^ a.2)]
    · refine ⟨s, fun j ↦ (t₁[j.1]'(by omega)).2, fun j hj1 _ ↦ ht₁_nz j.1 (by omega) hj1, ?_⟩
      rw [← ht₁_prod, syllableProd_eq_prod_map, altPrefixWord_def]
      have hconv : ((List.finRange (2 * s + 1)).map fun j : Fin (2 * s + 1) ↦
          (if Even j.1 then wordA else wordB) ^ (t₁[j.1]'(by omega)).2) =
          (List.finRange t₁.length).map fun j : Fin t₁.length ↦
            FreeGroup.of (t₁[j.1]'j.2).1 ^ (t₁[j.1]'j.2).2 := by
        refine List.ext_getElem (by simp [hs]) fun i h1 h2 ↦ ?_
        simp only [List.length_map, List.length_finRange] at h1
        simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
        rw [ht₁_fst i (by omega)]; split_ifs <;> simp [wordA_def, wordB_def]
      rw [hconv, prod_finRange_getElem t₁ (fun a ↦ FreeGroup.of a.1 ^ a.2)]

private lemma swapWordAut_eq_map (x : FreeGroup (Fin 2)) :
    swapWordAut x = FreeGroup.map (Equiv.swap 0 1) x := by
  have hhom : swapWordAut.toMonoidHom = FreeGroup.map (Equiv.swap (0 : Fin 2) 1) := by
    ext i; fin_cases i
    · change swapWordAut (FreeGroup.of 0) = FreeGroup.map (Equiv.swap 0 1) (FreeGroup.of 0)
      rw [FreeGroup.map.of, ← wordA_def, swapWordAut_wordA, wordB_def]; rfl
    · change swapWordAut (FreeGroup.of 1) = FreeGroup.map (Equiv.swap 0 1) (FreeGroup.of 1)
      rw [FreeGroup.map.of, ← wordB_def, swapWordAut_wordB, wordA_def]; rfl
  exact DFunLike.congr_fun hhom x

private lemma isReduced_map_injective {α β : Type*} {σ : α → β} (hσ : Function.Injective σ)
    {L : List (α × Bool)} (hL : FreeGroup.IsReduced L) :
    FreeGroup.IsReduced (L.map fun x ↦ (σ x.1, x.2)) := by
  unfold FreeGroup.IsReduced at hL ⊢
  rw [List.isChain_map]
  exact hL.imp fun a b hab heq ↦ hab (hσ heq)

private lemma toWord_swapWordAut (f : FreeGroup (Fin 2)) :
    (swapWordAut f).toWord = f.toWord.map fun x ↦ (Equiv.swap 0 1 x.1, x.2) := by
  have hmk : swapWordAut f = FreeGroup.mk (f.toWord.map fun x ↦ (Equiv.swap 0 1 x.1, x.2)) := by
    conv_lhs => rw [← FreeGroup.mk_toWord (x := f)]
    rw [swapWordAut_eq_map, FreeGroup.map.mk]
  rw [hmk, FreeGroup.toWord_mk]
  exact (isReduced_map_injective (Equiv.injective _) FreeGroup.isReduced_toWord).reduce_eq

private lemma invRev_append {α : Type*} (L₁ L₂ : List (α × Bool)) :
    FreeGroup.invRev (L₁ ++ L₂) = FreeGroup.invRev L₂ ++ FreeGroup.invRev L₁ := by
  simp [FreeGroup.invRev]

private lemma exists_mul_inv_swapWordAut_iff (f : FreeGroup (Fin 2)) :
    (∃ u : FreeGroup (Fin 2), f = u * (swapWordAut u)⁻¹) ↔ f * swapWordAut f = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    rw [map_mul, map_inv, swapWordAut_swapWordAut]; group
  · intro hf
    have hinv : swapWordAut f = f⁻¹ := eq_inv_of_mul_eq_one_right hf
    have hw : (swapWordAut f).toWord = f⁻¹.toWord := congrArg FreeGroup.toWord hinv
    rw [toWord_swapWordAut, FreeGroup.toWord_inv] at hw
    set L := f.toWord
    rcases Nat.even_or_odd L.length with ⟨m, hm⟩ | ⟨m, hm⟩
    · let L₁ := L.take m
      let L₂ := L.drop m
      have hsplit : L₁ ++ L₂ = L := List.take_append_drop m L
      have hlen1 : L₁.length = m := by simp [L₁, hm]
      have hlen2 : L₂.length = m := by simp [L₂, hm]
      rw [← hsplit, List.map_append, invRev_append] at hw
      have hl_eq : (L₁.map fun x ↦ (Equiv.swap 0 1 x.1, x.2)).length =
          (FreeGroup.invRev L₂).length := by simp [FreeGroup.invRev, hlen1, hlen2]
      have hhalf : L₁.map (fun x ↦ (Equiv.swap 0 1 x.1, x.2)) = FreeGroup.invRev L₂ :=
        (List.append_inj hw hl_eq).1
      have hL₂ : L₂ = FreeGroup.invRev (L₁.map fun x ↦ (Equiv.swap 0 1 x.1, x.2)) := by
        simpa using (congrArg FreeGroup.invRev hhalf).symm
      refine ⟨FreeGroup.mk L₁, ?_⟩
      rw [swapWordAut_eq_map, FreeGroup.map.mk, FreeGroup.inv_mk, ← hL₂, FreeGroup.mul_mk,
        hsplit, FreeGroup.mk_toWord]
    · exfalso
      have hlt : m < L.length := by omega
      have hget := congrArg (fun l : List (Fin 2 × Bool) ↦ l[m]?) hw
      have hlhs : (L.map fun x ↦ (Equiv.swap 0 1 x.1, x.2))[m]? =
          some (Equiv.swap 0 1 (L[m]'hlt).1, (L[m]'hlt).2) := by
        rw [List.getElem?_eq_getElem (by simp [hlt]), List.getElem_map]
      have hrhs : (FreeGroup.invRev L)[m]? = some ((L[m]'hlt).1, !(L[m]'hlt).2) := by
        simp only [FreeGroup.invRev]
        rw [List.getElem?_eq_getElem (by simp [hlt]), List.getElem_reverse, List.getElem_map]
        have hidx : L.length - 1 - m = m := by omega
        congr 1; ext <;> simp [hidx]
      rw [hlhs, hrhs] at hget
      injection hget with hp
      exact (Bool.eq_not_self _).mp (congrArg Prod.snd hp)

/-- `IsNonExactTwoWord w m₀` holds iff `w = u * (swapWordAut u)⁻¹ * wordA ^ m₀` for some
`u : FreeGroup (Fin 2)`. -/
theorem isNonExactTwoWord_iff_exists_mul_inv_swapWordAut (w : FreeGroup (Fin 2)) (m₀ : ℤ) :
    IsNonExactTwoWord w m₀ ↔
      ∃ u : FreeGroup (Fin 2), w = u * (swapWordAut u)⁻¹ * wordA ^ m₀ := by
  constructor
  · rintro ⟨s, k, _, rfl⟩
    exact ⟨altPrefixWord s k, by rw [altSuffixWord_eq_inv_swapWordAut_altPrefixWord]⟩
  · rintro ⟨u, rfl⟩
    obtain ⟨s, k, hk, rfl⟩ := exists_altPrefixWord u
    exact ⟨s, k, hk, by rw [altSuffixWord_eq_inv_swapWordAut_altPrefixWord]⟩

/-- Existence of `u` with `w = u * (swapWordAut u)⁻¹ * wordA ^ m₀` is equivalent to the involutive
identity `(w * wordA ^ (-m₀)) * swapWordAut (w * wordA ^ (-m₀)) = 1`. -/
theorem exists_mul_inv_swapWordAut_iff_mul_swapWordAut_eq_one (w : FreeGroup (Fin 2)) (m₀ : ℤ) :
    (∃ u : FreeGroup (Fin 2), w = u * (swapWordAut u)⁻¹ * wordA ^ m₀) ↔
      (w * wordA ^ (-m₀)) * swapWordAut (w * wordA ^ (-m₀)) = 1 := by
  rw [← exists_mul_inv_swapWordAut_iff]
  refine exists_congr fun u ↦ ?_
  constructor
  · rintro rfl
    rw [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
  · intro h
    calc w = w * (wordA ^ (-m₀) * wordA ^ m₀) := by
          rw [← zpow_add, neg_add_cancel, zpow_zero, mul_one]
      _ = (w * wordA ^ (-m₀)) * wordA ^ m₀ := by rw [mul_assoc]
      _ = u * (swapWordAut u)⁻¹ * wordA ^ m₀ := by rw [h]

/-- `IsNonExactTwoWord w m₀` holds iff
`(w * wordA ^ (-m₀)) * swapWordAut (w * wordA ^ (-m₀)) = 1`. -/
theorem isNonExactTwoWord_iff_mul_swapWordAut_eq_one (w : FreeGroup (Fin 2)) (m₀ : ℤ) :
    IsNonExactTwoWord w m₀ ↔ (w * wordA ^ (-m₀)) * swapWordAut (w * wordA ^ (-m₀)) = 1 :=
  (isNonExactTwoWord_iff_exists_mul_inv_swapWordAut w m₀).trans
    (exists_mul_inv_swapWordAut_iff_mul_swapWordAut_eq_one w m₀)

private lemma eq_zero_of_zpow_eq_one_freeGroup {α : Type*} {r : FreeGroup α} {k : ℤ}
    (hr : r ≠ 1) (hk : r ^ k = 1) : k = 0 := by
  by_contra hne
  have hnat : k.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hne
  have hpow : r ^ k.natAbs = (1 : FreeGroup α) ^ k.natAbs := by
    rcases Int.natAbs_eq k with hpos | hneg
    · rw [← zpow_natCast, hpos.symm, hk, one_pow]
    · rw [← zpow_natCast, show (k.natAbs : ℤ) = -k by omega, zpow_neg, hk, inv_one, one_pow]
  exact hr (HasUniqueRoots.pow_left_injective hnat hpow)

private lemma thetaWM_two_tElem_zpow_eq_one_of_isNonExactTwoWord {w : FreeGroup (Fin 2)}
    {m : Fin 1 → ℤ} (h : IsNonExactTwoWord w (m 0)) (k : ℤ) :
    thetaWM 2 w m (tElem (0 : Fin 2) 1 (by decide) ^ k) = 1 := by
  have hf := (isNonExactTwoWord_iff_mul_swapWordAut_eq_one w (m 0)).mp h
  have heval := congrArg (evalWord2 (yGen (n := 2) 0) (yGen (n := 2) 1)) hf
  simp only [evalWord2_mul, evalWord2_zpow, evalWord2_wordA, evalWord2_swapWordAut,
    evalWord2_one] at heval
  set g : FreeGroup2n 2 := evalWord2 (yGen 0) (yGen 1) w * yGen 0 ^ (-m 0)
  set q : FreeGroup2n 2 := evalWord2 (yGen 1) (yGen 0) w * yGen 1 ^ (-m 0)
  have hq : q = g⁻¹ := eq_inv_of_mul_eq_one_right heval
  have hx1_base : evalWord2 (yGen (n := 2) 0) (yGen 1) w * yGen 0 ^ (-m 0) *
      evalWord2 (yGen 1) (yGen 0) w * yGen 1 ^ (-m 0) = 1 := by
    simpa only [g, q, mul_assoc] using heval
  have hx0_base : (evalWord2 (yGen (n := 2) 0) (yGen 1) w)⁻¹ * yGen 1 ^ m 0 *
      (evalWord2 (yGen 1) (yGen 0) w)⁻¹ * yGen 0 ^ m 0 = 1 := by
    have hcalc : (evalWord2 (yGen (n := 2) 0) (yGen 1) w)⁻¹ * yGen 1 ^ m 0 *
        (evalWord2 (yGen 1) (yGen 0) w)⁻¹ * yGen 0 ^ m 0 =
        yGen 0 ^ (-m 0) * (g⁻¹ * q⁻¹) * yGen 0 ^ m 0 := by
      simp only [g, q, mul_inv_rev, zpow_neg, inv_inv]
      group
    rw [hcalc, hq, inv_inv, inv_mul_cancel, mul_one, zpow_neg, inv_mul_cancel]
  refine autLR_freeGroup2n_ext (fun i ↦ ?_) (fun i ↦ ?_)
  · fin_cases i
    · change applyAut (thetaWM 2 w m (tElem 0 1 (by decide) ^ k)) (xGen 0) = applyAut 1 (xGen 0)
      rw [applyAut_thetaWM_two_tElem_zpow_xGen_zero, hx0_base, one_zpow, mul_one, applyAut_one]
    · change applyAut (thetaWM 2 w m (tElem 0 1 (by decide) ^ k)) (xGen 1) = applyAut 1 (xGen 1)
      rw [applyAut_thetaWM_two_tElem_zpow_xGen_one, hx1_base, one_zpow, mul_one, applyAut_one]
  · rw [applyAut_thetaWM_two_tElem_zpow_yGen, applyAut_one]

/-- When `IsNonExactTwoWord w (m 0)` holds, the kernel of $\Theta_2^{w,m}$ equals $X_2$. -/
theorem ker_thetaWM_two_eq_XSubgroup_of_isNonExactTwoWord {w : FreeGroup (Fin 2)} {m : Fin 1 → ℤ}
    (h : IsNonExactTwoWord w (m 0)) :
    (thetaWM 2 w m).ker = XSubgroup 2 := by
  refine le_antisymm (ker_thetaWM_le_XSubgroup 2 w m) ?_
  rw [XSubgroup_two_eq_zpowers, Subgroup.zpowers_le, MonoidHom.mem_ker]
  simpa only [zpow_one] using thetaWM_two_tElem_zpow_eq_one_of_isNonExactTwoWord h 1

/-- When `IsNonExactTwoWord w (m 0)` holds, $\mathrm{Ker}(\Theta_2^{w,m})$ is isomorphic to
$\mathbb{Z}$. -/
noncomputable def kerThetaWMTwoEquivInt {w : FreeGroup (Fin 2)} {m : Fin 1 → ℤ}
    (h : IsNonExactTwoWord w (m 0)) :
    (thetaWM 2 w m).ker ≃* Multiplicative ℤ :=
  (MulEquiv.subgroupCongr (ker_thetaWM_two_eq_XSubgroup_of_isNonExactTwoWord h)).trans xTwoEquivInt

/-- When `¬ IsNonExactTwoWord w (m 0)`, the kernel of $\Theta_2^{w,m}$ is trivial. -/
theorem ker_thetaWM_two_eq_bot_of_not_isNonExactTwoWord {w : FreeGroup (Fin 2)} {m : Fin 1 → ℤ}
    (h : ¬ IsNonExactTwoWord w (m 0)) :
    (thetaWM 2 w m).ker = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  have hgX : g ∈ XSubgroup 2 := ker_thetaWM_le_XSubgroup 2 w m hg
  rw [XSubgroup_two_eq_zpowers, Subgroup.mem_zpowers_iff] at hgX
  obtain ⟨k, rfl⟩ := hgX
  rw [MonoidHom.mem_ker] at hg
  have hx1 := congrArg (fun φ ↦ applyAut φ (xGen (1 : Fin 2))) hg
  rw [applyAut_thetaWM_two_tElem_zpow_xGen_one, applyAut_one] at hx1
  have hzpow : (evalWord2 (yGen (n := 2) 0) (yGen 1) w * yGen 0 ^ (-m 0) *
      evalWord2 (yGen 1) (yGen 0) w * yGen 1 ^ (-m 0)) ^ k = 1 :=
    mul_left_cancel (hx1.trans (mul_one _).symm)
  have hf_ne : (w * wordA ^ (-m 0)) * swapWordAut (w * wordA ^ (-m 0)) ≠ 1 :=
    fun hf ↦ h ((isNonExactTwoWord_iff_mul_swapWordAut_eq_one w (m 0)).mpr hf)
  have heval_ne : evalWord2 (yGen (n := 2) 0) (yGen 1) w * yGen 0 ^ (-m 0) *
      evalWord2 (yGen 1) (yGen 0) w * yGen 1 ^ (-m 0) ≠ 1 := by
    intro heq
    apply hf_ne
    apply evalWord2_yGen_injective (n := 2) (i := 0) (j := 1) (by decide)
    simpa only [evalWord2_mul, evalWord2_zpow, evalWord2_wordA, evalWord2_swapWordAut,
      evalWord2_one, mul_assoc] using heq
  have hk0 : k = 0 := eq_zero_of_zpow_eq_one_freeGroup heval_ne hzpow
  simp [hk0]

/-- $\Theta_2^{w,m}$ fails to be injective if and only if `IsNonExactTwoWord w (m 0)` holds. -/
theorem not_injective_thetaWM_two_iff (w : FreeGroup (Fin 2)) (m : Fin 1 → ℤ) :
    ¬ Function.Injective (thetaWM 2 w m) ↔ IsNonExactTwoWord w (m 0) := by
  constructor
  · intro hnot
    by_contra hexact
    exact hnot ((thetaWM 2 w m).ker_eq_bot_iff.mp
      (ker_thetaWM_two_eq_bot_of_not_isNonExactTwoWord hexact))
  · intro hnon hinj
    have hker := ker_thetaWM_two_eq_XSubgroup_of_isNonExactTwoWord hnon
    rw [(thetaWM 2 w m).ker_eq_bot_iff.mpr hinj] at hker
    have ht_mem : tElem (0 : Fin 2) 1 (by decide) ∈ (⊥ : Subgroup (FlatVirtualBraidGroup 2)) := by
      rw [hker]
      exact tElem_mem_XSubgroup 0 1 (by decide)
    rw [Subgroup.mem_bot] at ht_mem
    have h1 := xTwoEquivInt_tElem
    have h0 : (⟨tElem (0 : Fin 2) 1 (by decide), tElem_mem_XSubgroup 0 1 (by decide)⟩ :
        XSubgroup 2) = 1 := Subtype.ext ht_mem
    rw [h0, map_one] at h1
    exact absurd (congrArg Multiplicative.toAdd h1) (by decide)

/-- $\Theta_2^{w,m}$ is injective if and only if `¬ IsNonExactTwoWord w (m 0)`. -/
theorem injective_thetaWM_two_iff (w : FreeGroup (Fin 2)) (m : Fin 1 → ℤ) :
    Function.Injective (thetaWM 2 w m) ↔ ¬ IsNonExactTwoWord w (m 0) := by
  rw [← not_injective_thetaWM_two_iff, Classical.not_not]

/-- Specialization of `injective_thetaWM_two_iff` to $\Theta_2^w = \Theta_2^{w, 0}$. -/
theorem injective_thetaW_two_iff (w : FreeGroup (Fin 2)) :
    Function.Injective (thetaW 2 w) ↔ ¬ IsNonExactTwoWord w 0 := by
  rw [thetaW_def]
  exact injective_thetaWM_two_iff w 0

/-- The canonical two-strand representation $\eta_2 = \Theta_2^B : FVB_2 \to
\mathrm{Aut}(\mathbb{F}_4)$ is faithful. -/
theorem etaHom_two_injective : Function.Injective (etaHom 2) := by
  rw [etaHom_def, injective_thetaW_two_iff, isNonExactTwoWord_iff_mul_swapWordAut_eq_one]
  simp only [neg_zero, zpow_zero, mul_one, swapWordAut_wordB]
  intro h
  rw [wordA_def, wordB_def] at h
  have hw := congrArg FreeGroup.toWord h
  exact absurd hw (by decide)

/-- Concrete non-exactness benchmark on $2$ strands: for $w = A B^{-1} A$ and $m = (1)$,
$\Theta_2^{w,m}$ is not injective and its kernel is $X_2$. -/
theorem thetaWM_two_nonExact_benchmark :
    ¬ Function.Injective (thetaWM 2 (wordA * wordB⁻¹ * wordA) ![1]) ∧
      (thetaWM 2 (wordA * wordB⁻¹ * wordA) ![1]).ker = XSubgroup 2 := by
  have hnon : IsNonExactTwoWord (wordA * wordB⁻¹ * wordA) (![(1 : ℤ)] 0) := by
    rw [isNonExactTwoWord_iff_exists_mul_inv_swapWordAut]
    exact ⟨wordA, by simp⟩
  exact ⟨(not_injective_thetaWM_two_iff _ _).mpr hnon,
    ker_thetaWM_two_eq_XSubgroup_of_isNonExactTwoWord hnon⟩

end RankTwoFaithfulness

/-! ### 2. Subgroups $Q_n^i, M_n^{i+1}, P_n^{i+2}$ and Support-Subgroup Commutator Engine -/

section SupportCommutatorEngine

/-- First consecutive strand index `i` in `Fin n` associated to `i : Fin (n - 2)`. -/
def idx0 {n : ℕ} (i : Fin (n - 2)) : Fin n := ⟨i.1, by omega⟩

/-- Second consecutive strand index `i + 1` in `Fin n` associated to `i : Fin (n - 2)`. -/
def idx1 {n : ℕ} (i : Fin (n - 2)) : Fin n := ⟨i.1 + 1, by omega⟩

/-- Third consecutive strand index `i + 2` in `Fin n` associated to `i : Fin (n - 2)`. -/
def idx2 {n : ℕ} (i : Fin (n - 2)) : Fin n := ⟨i.1 + 2, by omega⟩

@[simp, grind =]
theorem val_idx0 {n : ℕ} (i : Fin (n - 2)) : (idx0 i).1 = i.1 := (rfl)

@[simp, grind =]
theorem val_idx1 {n : ℕ} (i : Fin (n - 2)) : (idx1 i).1 = i.1 + 1 := (rfl)

@[simp, grind =]
theorem val_idx2 {n : ℕ} (i : Fin (n - 2)) : (idx2 i).1 = i.1 + 2 := (rfl)

theorem idx0_lt_idx1 {n : ℕ} (i : Fin (n - 2)) : idx0 i < idx1 i := Fin.lt_def.mpr (by simp)

theorem idx1_lt_idx2 {n : ℕ} (i : Fin (n - 2)) : idx1 i < idx2 i := Fin.lt_def.mpr (by simp)

theorem idx0_lt_idx2 {n : ℕ} (i : Fin (n - 2)) : idx0 i < idx2 i := Fin.lt_def.mpr (by simp)

/-- Subgroup $Q_n^i = \langle t_{i, i+1}, e_{i, i+1, i+2} \rangle \le FVB_n$ for
`i : Fin (n - 2)`. -/
def QSubgroup (n : ℕ) (i : Fin (n - 2)) : Subgroup (FlatVirtualBraidGroup n) :=
  Subgroup.closure
    {tElem (idx0 i) (idx1 i) (idx0_lt_idx1 i),
      eElem (idx0 i) (idx1 i) (idx2 i) (idx0_lt_idx1 i) (idx1_lt_idx2 i)}

/-- Definitional formula for `QSubgroup`. -/
lemma QSubgroup_def (n : ℕ) (i : Fin (n - 2)) :
    QSubgroup n i = Subgroup.closure
      {tElem (idx0 i) (idx1 i) (idx0_lt_idx1 i),
        eElem (idx0 i) (idx1 i) (idx2 i) (idx0_lt_idx1 i) (idx1_lt_idx2 i)} :=
  (rfl)

/-- Subgroup $M_n^{i+1} = \langle t_{i+1, i+2}, d_{i, i+1, i+2} \rangle \le FVB_n$ for
`i : Fin (n - 2)`. -/
def MSubgroup (n : ℕ) (i : Fin (n - 2)) : Subgroup (FlatVirtualBraidGroup n) :=
  Subgroup.closure
    {tElem (idx1 i) (idx2 i) (idx1_lt_idx2 i),
      dElem (idx0 i) (idx1 i) (idx2 i) (idx0_lt_idx1 i) (idx1_lt_idx2 i)}

/-- Definitional formula for `MSubgroup`. -/
lemma MSubgroup_def (n : ℕ) (i : Fin (n - 2)) :
    MSubgroup n i = Subgroup.closure
      {tElem (idx1 i) (idx2 i) (idx1_lt_idx2 i),
        dElem (idx0 i) (idx1 i) (idx2 i) (idx0_lt_idx1 i) (idx1_lt_idx2 i)} :=
  (rfl)

/-- Subgroup $P_n^{i+2} = \langle t_{i, i+2} \rangle \le FVB_n$ for `i : Fin (n - 2)`. -/
def PSubgroup (n : ℕ) (i : Fin (n - 2)) : Subgroup (FlatVirtualBraidGroup n) :=
  Subgroup.zpowers (tElem (idx0 i) (idx2 i) (idx0_lt_idx2 i))

/-- Definitional formula for `PSubgroup`. -/
lemma PSubgroup_def (n : ℕ) (i : Fin (n - 2)) :
    PSubgroup n i = Subgroup.zpowers (tElem (idx0 i) (idx2 i) (idx0_lt_idx2 i)) :=
  (rfl)

/-- `PSubgroup n i` coincides with `Subgroup.closure {tElem (idx0 i) (idx2 i) _}`. -/
theorem PSubgroup_eq_closure (n : ℕ) (i : Fin (n - 2)) :
    PSubgroup n i = Subgroup.closure {tElem (idx0 i) (idx2 i) (idx0_lt_idx2 i)} := by
  rw [PSubgroup_def]
  exact Subgroup.zpowers_eq_closure _

/-- `tElem (idx0 i) (idx1 i)` belongs to `QSubgroup n i`. -/
theorem tElem_mem_QSubgroup (n : ℕ) (i : Fin (n - 2)) :
    tElem (idx0 i) (idx1 i) (idx0_lt_idx1 i) ∈ QSubgroup n i :=
  Subgroup.subset_closure (Set.mem_insert _ _)

/-- `eElem (idx0 i) (idx1 i) (idx2 i)` belongs to `QSubgroup n i`. -/
theorem eElem_mem_QSubgroup (n : ℕ) (i : Fin (n - 2)) :
    eElem (idx0 i) (idx1 i) (idx2 i) (idx0_lt_idx1 i) (idx1_lt_idx2 i) ∈ QSubgroup n i :=
  Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- `tElem (idx1 i) (idx2 i)` belongs to `MSubgroup n i`. -/
theorem tElem_mem_MSubgroup (n : ℕ) (i : Fin (n - 2)) :
    tElem (idx1 i) (idx2 i) (idx1_lt_idx2 i) ∈ MSubgroup n i :=
  Subgroup.subset_closure (Set.mem_insert _ _)

/-- `dElem (idx0 i) (idx1 i) (idx2 i)` belongs to `MSubgroup n i`. -/
theorem dElem_mem_MSubgroup (n : ℕ) (i : Fin (n - 2)) :
    dElem (idx0 i) (idx1 i) (idx2 i) (idx0_lt_idx1 i) (idx1_lt_idx2 i) ∈ MSubgroup n i :=
  Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- `tElem (idx0 i) (idx2 i)` belongs to `PSubgroup n i`. -/
theorem tElem_mem_PSubgroup (n : ℕ) (i : Fin (n - 2)) :
    tElem (idx0 i) (idx2 i) (idx0_lt_idx2 i) ∈ PSubgroup n i :=
  Subgroup.mem_zpowers _

/-- Subgroup $\langle y_1, \dots, y_n \rangle \le \mathbb{F}_{2n}$ generated by the
$y$-generators. -/
def YSubgroup (n : ℕ) : Subgroup (FreeGroup2n n) :=
  Subgroup.closure (Set.range (yGen (n := n)))

/-- Definitional formula for `YSubgroup`. -/
lemma YSubgroup_def (n : ℕ) :
    YSubgroup n = Subgroup.closure (Set.range (yGen (n := n))) :=
  (rfl)

/-- Every generator `yGen r` belongs to `YSubgroup n`. -/
theorem yGen_mem_YSubgroup {n : ℕ} (r : Fin n) : yGen r ∈ YSubgroup n :=
  Subgroup.subset_closure ⟨r, rfl⟩

/-- Substituting any two $y$-generators into a word `w : FreeGroup (Fin 2)` yields an element of
`YSubgroup n`. -/
theorem evalWord2_yGen_mem_YSubgroup {n : ℕ} (i j : Fin n) (w : FreeGroup (Fin 2)) :
    evalWord2 (yGen (n := n) i) (yGen (n := n) j) w ∈ YSubgroup n := by
  induction w using FreeGroup.induction_on with
  | one => simpa only [evalWord2_one] using (YSubgroup n).one_mem
  | of x =>
    fin_cases x
    · change evalWord2 (yGen i) (yGen j) (FreeGroup.of 0) ∈ YSubgroup n
      rw [← wordA_def, evalWord2_wordA]; exact yGen_mem_YSubgroup i
    · change evalWord2 (yGen i) (yGen j) (FreeGroup.of 1) ∈ YSubgroup n
      rw [← wordB_def, evalWord2_wordB]; exact yGen_mem_YSubgroup j
  | inv_of _ ih => rw [evalWord2_inv]; exact (YSubgroup n).inv_mem ih
  | mul _ _ ihu ihv => rw [evalWord2_mul]; exact (YSubgroup n).mul_mem ihu ihv

/-- Any automorphism `φ : AutLR (FreeGroup2n n)` fixing all `yGen r` fixes every element of
`YSubgroup n`. -/
theorem applyAut_eq_self_of_mem_YSubgroup {n : ℕ} {φ : AutLR (FreeGroup2n n)}
    (hy : ∀ r : Fin n, applyAut φ (yGen r) = yGen r) {u : FreeGroup2n n} (hu : u ∈ YSubgroup n) :
    applyAut φ u = u := by
  rw [YSubgroup_def] at hu
  induction hu using Subgroup.closure_induction with
  | mem _ hx => rcases hx with ⟨r, rfl⟩; exact hy r
  | one => exact applyAut_map_one φ
  | mul _ _ _ _ ih1 ih2 => rw [applyAut_map_mul, ih1, ih2]
  | inv _ _ ih => rw [applyAut_map_inv, ih]

/-- Subgroup of `AutLR (FreeGroup2n n)` consisting of automorphisms fixing every $y$-generator,
multiplying every $x$-generator on the right by an element of `YSubgroup n`, and fixing `xGen r`
for all `r ∉ S`. -/
def supportedAutSubgroup (n : ℕ) (S : Set (Fin n)) : Subgroup (AutLR (FreeGroup2n n)) where
  carrier :=
    { φ | (∀ r : Fin n, applyAut φ (yGen r) = yGen r) ∧
          (∀ r : Fin n, ∃ u ∈ YSubgroup n, applyAut φ (xGen r) = xGen r * u) ∧
          (∀ r : Fin n, r ∉ S → applyAut φ (xGen r) = xGen r) }
  one_mem' :=
    ⟨fun r ↦ applyAut_one (yGen r), fun _ ↦ ⟨1, (YSubgroup n).one_mem, by simp⟩,
      fun r _ ↦ applyAut_one (xGen r)⟩
  mul_mem' {φ ψ} hφ hψ := by
    rcases hφ with ⟨hφy, hφx, hφS⟩
    rcases hψ with ⟨hψy, hψx, hψS⟩
    refine ⟨fun r ↦ by rw [applyAut_mul, hφy, hψy], fun r ↦ ?_,
      fun r hr ↦ by rw [applyAut_mul, hφS r hr, hψS r hr]⟩
    obtain ⟨u, hu, hφr⟩ := hφx r
    obtain ⟨v, hv, hψr⟩ := hψx r
    refine ⟨v * u, (YSubgroup n).mul_mem hv hu, ?_⟩
    rw [applyAut_mul, hφr, applyAut_map_mul, hψr, applyAut_eq_self_of_mem_YSubgroup hψy hu,
      mul_assoc]
  inv_mem' {φ} hφ := by
    rcases hφ with ⟨hφy, hφx, hφS⟩
    refine ⟨fun r ↦ ?_, fun r ↦ ?_, fun r hr ↦ ?_⟩
    · simpa only [applyAut_inv_applyAut] using (congrArg (applyAut φ⁻¹) (hφy r)).symm
    · obtain ⟨u, hu, hφr⟩ := hφx r
      refine ⟨u⁻¹, (YSubgroup n).inv_mem hu, ?_⟩
      have hf : applyAut φ (xGen r * u⁻¹) = xGen r := by
        rw [applyAut_map_mul, applyAut_map_inv, hφr, applyAut_eq_self_of_mem_YSubgroup hφy hu,
          mul_inv_cancel_right]
      simpa only [applyAut_inv_applyAut] using (congrArg (applyAut φ⁻¹) hf).symm
    · simpa only [applyAut_inv_applyAut] using (congrArg (applyAut φ⁻¹) (hφS r hr)).symm

/-- Membership characterization for `supportedAutSubgroup n S`. -/
@[simp, grind =]
theorem mem_supportedAutSubgroup {n : ℕ} {S : Set (Fin n)} {φ : AutLR (FreeGroup2n n)} :
    φ ∈ supportedAutSubgroup n S ↔
      (∀ r : Fin n, applyAut φ (yGen r) = yGen r) ∧
      (∀ r : Fin n, ∃ u ∈ YSubgroup n, applyAut φ (xGen r) = xGen r * u) ∧
      (∀ r : Fin n, r ∉ S → applyAut φ (xGen r) = xGen r) := by
  simp [supportedAutSubgroup]

/-- Monotonicity of `supportedAutSubgroup n S` in the support set `S`. -/
theorem supportedAutSubgroup_mono {n : ℕ} {S T : Set (Fin n)} (hST : S ⊆ T) :
    supportedAutSubgroup n S ≤ supportedAutSubgroup n T := by
  intro φ hφ
  rw [mem_supportedAutSubgroup] at hφ ⊢
  exact ⟨hφ.1, hφ.2.1, fun r hrT ↦ hφ.2.2 r (fun hrS ↦ hrT (hST hrS))⟩

/-- Commutators of automorphisms supported on `S₁` and `S₂` are supported on `S₁ ∩ S₂`. -/
theorem commutator_supportedAutSubgroup_le (n : ℕ) (S₁ S₂ : Set (Fin n)) :
    ⁅supportedAutSubgroup n S₁, supportedAutSubgroup n S₂⁆ ≤ supportedAutSubgroup n (S₁ ∩ S₂) := by
  rw [Subgroup.commutator_le]
  intro φ hφ ψ hψ
  have huniv : ⁅φ, ψ⁆ ∈ supportedAutSubgroup n Set.univ := by
    have hφu := supportedAutSubgroup_mono (Set.subset_univ S₁) hφ
    have hψu := supportedAutSubgroup_mono (Set.subset_univ S₂) hψ
    rw [commutatorElement_def]
    exact (supportedAutSubgroup n Set.univ).mul_mem
      ((supportedAutSubgroup n Set.univ).mul_mem
        ((supportedAutSubgroup n Set.univ).mul_mem hφu hψu)
        ((supportedAutSubgroup n Set.univ).inv_mem hφu))
      ((supportedAutSubgroup n Set.univ).inv_mem hψu)
  have hφ_inv : φ⁻¹ ∈ supportedAutSubgroup n S₁ := (supportedAutSubgroup n S₁).inv_mem hφ
  have hψ_inv : ψ⁻¹ ∈ supportedAutSubgroup n S₂ := (supportedAutSubgroup n S₂).inv_mem hψ
  rw [mem_supportedAutSubgroup] at hφ hψ huniv hφ_inv hψ_inv ⊢
  refine ⟨huniv.1, huniv.2.1, fun r hr ↦ ?_⟩
  rw [commutatorElement_def]
  by_cases hr₁ : r ∈ S₁
  · have hr₂ : r ∉ S₂ := fun hr₂ ↦ hr ⟨hr₁, hr₂⟩
    obtain ⟨u, hu, hφr⟩ := hφ.2.1 r
    have hstep : applyAut ψ (xGen r * u) = applyAut φ (xGen r) := by
      rw [applyAut_map_mul, hψ.2.2 r hr₂, applyAut_eq_self_of_mem_YSubgroup hψ.1 hu, hφr]
    rw [applyAut_mul, applyAut_mul, applyAut_mul, hφr, hstep, applyAut_inv_applyAut,
      hψ_inv.2.2 r hr₂]
  · obtain ⟨v, hv, hψr⟩ := hψ.2.1 r
    have hstep : applyAut φ⁻¹ (xGen r * v) = applyAut ψ (xGen r) := by
      rw [applyAut_map_mul, hφ_inv.2.2 r hr₁, applyAut_eq_self_of_mem_YSubgroup hφ_inv.1 hv, hψr]
    rw [applyAut_mul, applyAut_mul, applyAut_mul, hφ.2.2 r hr₁, hψr, hstep, applyAut_inv_applyAut]

/-- An automorphism in `supportedAutSubgroup n ∅` is the identity. -/
theorem supportedAutSubgroup_empty (n : ℕ) : supportedAutSubgroup n ∅ = ⊥ := by
  rw [eq_bot_iff]
  intro φ hφ
  rw [mem_supportedAutSubgroup] at hφ
  rw [Subgroup.mem_bot]
  exact autLR_freeGroup2n_ext
    (fun r ↦ (hφ.2.2 r (Set.notMem_empty r)).trans (applyAut_one _).symm)
    (fun r ↦ (hφ.1 r).trans (applyAut_one _).symm)

private lemma applyAut_thetaWM_mem_YSubgroup {n : ℕ} (w : FreeGroup (Fin 2)) (m : Fin (n - 1) → ℤ)
    (g : FlatVirtualBraidGroup n) {u : FreeGroup2n n} (hu : u ∈ YSubgroup n) :
    applyAut (thetaWM n w m g) u ∈ YSubgroup n := by
  rw [YSubgroup_def] at hu
  induction hu using Subgroup.closure_induction with
  | mem _ hx => rcases hx with ⟨r, rfl⟩; rw [applyAut_thetaWM_yGen]; exact yGen_mem_YSubgroup _
  | one => rw [applyAut_map_one]; exact (YSubgroup n).one_mem
  | mul _ _ _ _ ih1 ih2 => rw [applyAut_map_mul]; exact (YSubgroup n).mul_mem ih1 ih2
  | inv _ _ ih => rw [applyAut_map_inv]; exact (YSubgroup n).inv_mem ih

private lemma exists_mem_YSubgroup_applyAut_thetaWM_xGen {n : ℕ} (w : FreeGroup (Fin 2))
    (m : Fin (n - 1) → ℤ) (g : FlatVirtualBraidGroup n) :
    ∀ r : Fin n, ∃ u ∈ YSubgroup n,
      applyAut (thetaWM n w m g) (xGen r) =
        xGen ((FlatVirtualBraidGroup.permHom n g)⁻¹ r) * u := by
  induction g using gen_induction_on with
  | one => exact fun r ↦ ⟨1, (YSubgroup n).one_mem, by simp⟩
  | sigma k =>
    intro r
    have hinv : (transposition k)⁻¹ = transposition k :=
      inv_eq_of_mul_eq_one_right (transposition_mul_self k)
    rw [FlatVirtualBraidGroup.permHom_sigma, hinv]
    by_cases hr1 : r = strand k
    · subst hr1; rw [transposition_apply_strand]
      exact ⟨evalWord2 (yGen (strand k)) (yGen (strandSucc k)) (definingWordSeq w m k),
        evalWord2_yGen_mem_YSubgroup _ _ _, applyAut_thetaWM_sigma_xGen_strand n w m k⟩
    by_cases hr2 : r = strandSucc k
    · subst hr2; rw [transposition_apply_strandSucc]
      exact ⟨(evalWord2 (yGen (strand k)) (yGen (strandSucc k)) (definingWordSeq w m k))⁻¹,
        (YSubgroup n).inv_mem (evalWord2_yGen_mem_YSubgroup _ _ _),
        applyAut_thetaWM_sigma_xGen_strandSucc n w m k⟩
    have htr : transposition k r = r := by
      rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hr1 hr2]
    rw [htr]
    exact ⟨1, (YSubgroup n).one_mem, by simp [applyAut_thetaWM_sigma_xGen_of_ne n w m k hr1 hr2]⟩
  | rho k =>
    intro r
    have hinv : (transposition k)⁻¹ = transposition k :=
      inv_eq_of_mul_eq_one_right (transposition_mul_self k)
    rw [permHom_rho, hinv]
    by_cases hr1 : r = strand k
    · subst hr1; rw [transposition_apply_strand]
      exact ⟨yGen (strandSucc k) ^ m k, (YSubgroup n).zpow_mem (yGen_mem_YSubgroup _) _,
        applyAut_thetaWM_rho_xGen_strand n w m k⟩
    by_cases hr2 : r = strandSucc k
    · subst hr2; rw [transposition_apply_strandSucc]
      exact ⟨yGen (strand k) ^ (-m k), (YSubgroup n).zpow_mem (yGen_mem_YSubgroup _) _,
        applyAut_thetaWM_rho_xGen_strandSucc n w m k⟩
    have htr : transposition k r = r := by
      rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hr1 hr2]
    rw [htr]
    exact ⟨1, (YSubgroup n).one_mem, by simp [applyAut_thetaWM_rho_xGen_of_ne n w m k hr1 hr2]⟩
  | mul g₁ g₂ ih₁ ih₂ =>
    intro r
    obtain ⟨u₁, hu₁, hg₁⟩ := ih₁ r
    obtain ⟨u₂, hu₂, hg₂⟩ := ih₂ ((FlatVirtualBraidGroup.permHom n g₁)⁻¹ r)
    refine ⟨u₂ * applyAut (thetaWM n w m g₂) u₁,
      (YSubgroup n).mul_mem hu₂ (applyAut_thetaWM_mem_YSubgroup w m g₂ hu₁), ?_⟩
    rw [map_mul, applyAut_mul, hg₁, applyAut_map_mul, hg₂, map_mul, mul_inv_rev,
      Equiv.Perm.mul_apply, mul_assoc]
  | inv g₁ ih₁ =>
    intro r
    obtain ⟨u, hu, hg₁⟩ := ih₁ (FlatVirtualBraidGroup.permHom n g₁ r)
    simp only [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply] at hg₁
    refine ⟨(applyAut (thetaWM n w m g₁⁻¹) u)⁻¹,
      (YSubgroup n).inv_mem (applyAut_thetaWM_mem_YSubgroup w m g₁⁻¹ hu), ?_⟩
    have hstep := congrArg (applyAut (thetaWM n w m g₁⁻¹)) hg₁
    rw [map_inv, applyAut_inv_applyAut, applyAut_map_mul, ← map_inv] at hstep
    simpa only [map_inv, inv_inv, mul_inv_cancel_right] using
      congrArg (· * (applyAut (thetaWM n w m g₁⁻¹) u)⁻¹) hstep.symm

private lemma thetaWM_mem_supportedAutSubgroup_of_mem_XSubgroup {n : ℕ} (w : FreeGroup (Fin 2))
    (m : Fin (n - 1) → ℤ) {g : FlatVirtualBraidGroup n} (hg : g ∈ XSubgroup n)
    (S : Set (Fin n)) (hfix : ∀ r : Fin n, r ∉ S → applyAut (thetaWM n w m g) (xGen r) = xGen r) :
    thetaWM n w m g ∈ supportedAutSubgroup n S := by
  obtain ⟨hpi, hnu⟩ := mem_XSubgroup.mp hg
  rw [mem_supportedAutSubgroup]
  refine ⟨fun r ↦ by rw [applyAut_thetaWM_yGen, hnu, inv_one, Equiv.Perm.one_apply],
    fun r ↦ ?_, hfix⟩
  obtain ⟨u, hu, hx⟩ := exists_mem_YSubgroup_applyAut_thetaWM_xGen w m g r
  rw [hpi, inv_one, Equiv.Perm.one_apply] at hx
  exact ⟨u, hu, hx⟩

/-! ### 3. Inclusion $\big[Q_n^i, [M_n^{i+1}, P_n^{i+2}]\big] \le \mathrm{Ker}(\Theta_n^w)$ -/

private lemma thetaW_tElem_mem_supportedAutSubgroup (n : ℕ) (w : FreeGroup (Fin 2))
    (a b : Fin n) (hab : a < b) :
    thetaW n w (tElem a b hab) ∈ supportedAutSubgroup n {a, b} := by
  rw [thetaW_def]
  refine thetaWM_mem_supportedAutSubgroup_of_mem_XSubgroup w 0 (tElem_mem_XSubgroup a b hab) _
    fun r hr ↦ ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hr
  rw [← thetaW_def]
  exact applyAut_thetaW_tElem_xGen_of_ne w a b hab hr.1 hr.2

private lemma thetaW_dElem_mem_supportedAutSubgroup (n : ℕ) (w : FreeGroup (Fin 2))
    (a b c : Fin n) (hab : a < b) (hbc : b < c) :
    thetaW n w (dElem a b c hab hbc) ∈ supportedAutSubgroup n {b, c} := by
  rw [thetaW_def]
  refine thetaWM_mem_supportedAutSubgroup_of_mem_XSubgroup w 0 (dElem_mem_XSubgroup a b c hab hbc) _
    fun r hr ↦ ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hr
  rw [← thetaW_def]
  by_cases hra : r = a
  · subst hra; exact applyAut_thetaW_dElem_xGen_first w r b c hab hbc
  · exact applyAut_thetaW_dElem_xGen_of_ne w a b c hab hbc hra hr.1 hr.2

private lemma thetaW_eElem_mem_supportedAutSubgroup (n : ℕ) (w : FreeGroup (Fin 2))
    (a b c : Fin n) (hab : a < b) (hbc : b < c) :
    thetaW n w (eElem a b c hab hbc) ∈ supportedAutSubgroup n {a, b} := by
  rw [thetaW_def]
  refine thetaWM_mem_supportedAutSubgroup_of_mem_XSubgroup w 0 (eElem_mem_XSubgroup a b c hab hbc) _
    fun r hr ↦ ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hr
  rw [← thetaW_def]
  by_cases hrc : r = c
  · subst hrc; exact applyAut_thetaW_eElem_xGen_third w a b r hab hbc
  · exact applyAut_thetaW_eElem_xGen_of_ne w a b c hab hbc hr.1 hr.2 hrc

/-- $\Theta_n^w(Q_n^i)$ acts nontrivially only on $x_i$ and $x_{i+1}$. -/
theorem map_thetaW_QSubgroup_le (n : ℕ) (w : FreeGroup (Fin 2)) (i : Fin (n - 2)) :
    Subgroup.map (thetaW n w) (QSubgroup n i) ≤ supportedAutSubgroup n {idx0 i, idx1 i} := by
  rw [QSubgroup_def, Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
  rintro g (rfl | rfl) <;> rw [SetLike.mem_coe, Subgroup.mem_comap]
  · exact thetaW_tElem_mem_supportedAutSubgroup n w _ _ _
  · exact thetaW_eElem_mem_supportedAutSubgroup n w _ _ _ _ _

/-- $\Theta_n^w(M_n^{i+1})$ acts nontrivially only on $x_{i+1}$ and $x_{i+2}$. -/
theorem map_thetaW_MSubgroup_le (n : ℕ) (w : FreeGroup (Fin 2)) (i : Fin (n - 2)) :
    Subgroup.map (thetaW n w) (MSubgroup n i) ≤ supportedAutSubgroup n {idx1 i, idx2 i} := by
  rw [MSubgroup_def, Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
  rintro g (rfl | rfl) <;> rw [SetLike.mem_coe, Subgroup.mem_comap]
  · exact thetaW_tElem_mem_supportedAutSubgroup n w _ _ _
  · exact thetaW_dElem_mem_supportedAutSubgroup n w _ _ _ _ _

/-- $\Theta_n^w(P_n^{i+2})$ acts nontrivially only on $x_i$ and $x_{i+2}$. -/
theorem map_thetaW_PSubgroup_le (n : ℕ) (w : FreeGroup (Fin 2)) (i : Fin (n - 2)) :
    Subgroup.map (thetaW n w) (PSubgroup n i) ≤ supportedAutSubgroup n {idx0 i, idx2 i} := by
  rw [PSubgroup_def, Subgroup.map_le_iff_le_comap, Subgroup.zpowers_le, Subgroup.mem_comap]
  exact thetaW_tElem_mem_supportedAutSubgroup n w _ _ _

private lemma inter_pair_idx_eq_empty {n : ℕ} (i : Fin (n - 2)) :
    ({idx0 i, idx1 i} : Set (Fin n)) ∩ ({idx1 i, idx2 i} ∩ {idx0 i, idx2 i}) = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
    iff_false, Fin.ext_iff, val_idx0, val_idx1, val_idx2]
  omega

/-- For every defining word `w` and index `i : Fin (n - 2)`, the iterated commutator subgroup
$\big[Q_n^i, [M_n^{i+1}, P_n^{i+2}]\big]$ is contained in $\mathrm{Ker}(\Theta_n^w)$. -/
theorem commutator_QSubgroup_MSubgroup_PSubgroup_le_ker_thetaW (n : ℕ) (w : FreeGroup (Fin 2))
    (i : Fin (n - 2)) :
    ⁅QSubgroup n i, ⁅MSubgroup n i, PSubgroup n i⁆⁆ ≤ (thetaW n w).ker := by
  rw [← Subgroup.map_eq_bot_iff, ← le_bot_iff, Subgroup.map_commutator, Subgroup.map_commutator]
  calc ⁅Subgroup.map (thetaW n w) (QSubgroup n i),
          ⁅Subgroup.map (thetaW n w) (MSubgroup n i),
            Subgroup.map (thetaW n w) (PSubgroup n i)⁆⁆
      ≤ ⁅supportedAutSubgroup n {idx0 i, idx1 i},
          ⁅supportedAutSubgroup n {idx1 i, idx2 i},
            supportedAutSubgroup n {idx0 i, idx2 i}⁆⁆ :=
        Subgroup.commutator_mono (map_thetaW_QSubgroup_le n w i)
          (Subgroup.commutator_mono (map_thetaW_MSubgroup_le n w i)
            (map_thetaW_PSubgroup_le n w i))
    _ ≤ ⁅supportedAutSubgroup n {idx0 i, idx1 i},
          supportedAutSubgroup n ({idx1 i, idx2 i} ∩ {idx0 i, idx2 i})⁆ :=
        Subgroup.commutator_mono_right (commutator_supportedAutSubgroup_le n _ _)
    _ ≤ supportedAutSubgroup n ({idx0 i, idx1 i} ∩ ({idx1 i, idx2 i} ∩ {idx0 i, idx2 i})) :=
        commutator_supportedAutSubgroup_le n _ _
    _ = ⊥ := by rw [inter_pair_idx_eq_empty, supportedAutSubgroup_empty]

end SupportCommutatorEngine

/-! ### 4. Free Rank-$2$ Subgroups of $\mathrm{Ker}(\Theta_n^w)$ and
$\mathrm{Ker}(\Theta_n^{w,m})$ -/

section FreeRankTwoKernel

/-- First iterated-commutator element
$h_0 = \big[t_{1,2}, [t_{2,3}, t_{1,3}]\big] \in FVB_n$ for $n \ge 3$ ($0$-indexed strands
$0, 1, 2$). -/
def hZeroElem (n : ℕ) (hn : 3 ≤ n) : FlatVirtualBraidGroup n :=
  let i₀ : Fin (n - 2) := ⟨0, by omega⟩
  ⁅tElem (idx0 i₀) (idx1 i₀) (idx0_lt_idx1 i₀),
    ⁅tElem (idx1 i₀) (idx2 i₀) (idx1_lt_idx2 i₀),
      tElem (idx0 i₀) (idx2 i₀) (idx0_lt_idx2 i₀)⁆⁆

/-- Definitional formula for `hZeroElem`. -/
lemma hZeroElem_def (n : ℕ) (hn : 3 ≤ n) :
    hZeroElem n hn =
      let i₀ : Fin (n - 2) := ⟨0, by omega⟩
      ⁅tElem (idx0 i₀) (idx1 i₀) (idx0_lt_idx1 i₀),
        ⁅tElem (idx1 i₀) (idx2 i₀) (idx1_lt_idx2 i₀),
          tElem (idx0 i₀) (idx2 i₀) (idx0_lt_idx2 i₀)⁆⁆ :=
  (rfl)

/-- Second iterated-commutator element
$h_1 = \big[t_{1,2}, [d_{1,2,3}, t_{1,3}]\big] \in FVB_n$ for $n \ge 3$ ($0$-indexed strands
$0, 1, 2$). -/
def hOneElem (n : ℕ) (hn : 3 ≤ n) : FlatVirtualBraidGroup n :=
  let i₀ : Fin (n - 2) := ⟨0, by omega⟩
  ⁅tElem (idx0 i₀) (idx1 i₀) (idx0_lt_idx1 i₀),
    ⁅dElem (idx0 i₀) (idx1 i₀) (idx2 i₀) (idx0_lt_idx1 i₀) (idx1_lt_idx2 i₀),
      tElem (idx0 i₀) (idx2 i₀) (idx0_lt_idx2 i₀)⁆⁆

/-- Definitional formula for `hOneElem`. -/
lemma hOneElem_def (n : ℕ) (hn : 3 ≤ n) :
    hOneElem n hn =
      let i₀ : Fin (n - 2) := ⟨0, by omega⟩
      ⁅tElem (idx0 i₀) (idx1 i₀) (idx0_lt_idx1 i₀),
        ⁅dElem (idx0 i₀) (idx1 i₀) (idx2 i₀) (idx0_lt_idx1 i₀) (idx1_lt_idx2 i₀),
          tElem (idx0 i₀) (idx2 i₀) (idx0_lt_idx2 i₀)⁆⁆ :=
  (rfl)

private lemma commutator_mem_sub {G : Type*} [Group G] {H : Subgroup G} {x y : G}
    (hx : x ∈ H) (hy : y ∈ H) : ⁅x, y⁆ ∈ H := by
  rw [commutatorElement_def]
  exact H.mul_mem (H.mul_mem (H.mul_mem hx hy) (H.inv_mem hx)) (H.inv_mem hy)

/-- `hZeroElem n hn` lies in the flat virtual pure braid group `FVP n`. -/
theorem hZeroElem_mem_FVP (n : ℕ) (hn : 3 ≤ n) : hZeroElem n hn ∈ FVP n :=
  commutator_mem_sub (tElem_mem_FVP _ _ _)
    (commutator_mem_sub (tElem_mem_FVP _ _ _) (tElem_mem_FVP _ _ _))

/-- `hOneElem n hn` lies in the flat virtual pure braid group `FVP n`. -/
theorem hOneElem_mem_FVP (n : ℕ) (hn : 3 ≤ n) : hOneElem n hn ∈ FVP n :=
  commutator_mem_sub (tElem_mem_FVP _ _ _)
    (commutator_mem_sub (dElem_mem_FVP _ _ _ _ _) (tElem_mem_FVP _ _ _))

/-- `hZeroElem n hn` lies in $\big[Q_n^0, [M_n^1, P_n^2]\big]$. -/
theorem hZeroElem_mem_commutator_QMP (n : ℕ) (hn : 3 ≤ n) :
    hZeroElem n hn ∈
      ⁅QSubgroup n ⟨0, by omega⟩, ⁅MSubgroup n ⟨0, by omega⟩, PSubgroup n ⟨0, by omega⟩⁆⁆ :=
  Subgroup.commutator_mem_commutator (tElem_mem_QSubgroup n _)
    (Subgroup.commutator_mem_commutator (tElem_mem_MSubgroup n _) (tElem_mem_PSubgroup n _))

/-- `hOneElem n hn` lies in $\big[Q_n^0, [M_n^1, P_n^2]\big]$. -/
theorem hOneElem_mem_commutator_QMP (n : ℕ) (hn : 3 ≤ n) :
    hOneElem n hn ∈
      ⁅QSubgroup n ⟨0, by omega⟩, ⁅MSubgroup n ⟨0, by omega⟩, PSubgroup n ⟨0, by omega⟩⁆⁆ :=
  Subgroup.commutator_mem_commutator (tElem_mem_QSubgroup n _)
    (Subgroup.commutator_mem_commutator (dElem_mem_MSubgroup n _) (tElem_mem_PSubgroup n _))

private def barH0 : FreeGroup (Fin 2) :=
  let a := FreeGroup.of (0 : Fin 2)
  let b := FreeGroup.of (1 : Fin 2)
  ⁅b ^ 2, ⁅b ^ 2, (b⁻¹ * a) ^ 2⁆⁆

private def barH1 : FreeGroup (Fin 2) :=
  let a := FreeGroup.of (0 : Fin 2)
  let b := FreeGroup.of (1 : Fin 2)
  ⁅b ^ 2, ⁅b⁻¹ * b⁻¹ * b * (b⁻¹ * a), (b⁻¹ * a) ^ 2⁆⁆

private lemma not_commute_barH0_barH1 : ¬ Commute barH0 barH1 := by
  have hne : (barH0 * barH1).toWord ≠ (barH1 * barH0).toWord := by decide
  exact fun hc ↦ hne (congrArg FreeGroup.toWord hc.eq)

/-- For $n \ge 3$, the elements `hZeroElem n hn` and `hOneElem n hn` freely generate a rank-$2$
free subgroup of `FlatVirtualBraidGroup n`. -/
theorem injective_lift_hZeroElem_hOneElem {n : ℕ} (hn : 3 ≤ n) :
    Function.Injective (FreeGroup.lift ![hZeroElem n hn, hOneElem n hn]) := by
  let h0P : FVP n := ⟨hZeroElem n hn, hZeroElem_mem_FVP n hn⟩
  let h1P : FVP n := ⟨hOneElem n hn, hOneElem_mem_FVP n hn⟩
  let lam01 : FVP n :=
    ⟨lambda ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.lt_def.mpr (by simp)), lambda_mem_FVP _ _ _⟩
  let lam02 : FVP n :=
    ⟨lambda ⟨0, by omega⟩ ⟨2, by omega⟩ (Fin.lt_def.mpr (by simp)), lambda_mem_FVP _ _ _⟩
  let lam12 : FVP n :=
    ⟨lambda ⟨1, by omega⟩ ⟨2, by omega⟩ (Fin.lt_def.mpr (by simp)), lambda_mem_FVP _ _ _⟩
  have hh0_eq : h0P = ⁅lam01 ^ 2, ⁅lam12 ^ 2, lam02 ^ 2⁆⁆ := by
    apply Subtype.ext
    simp only [h0P, hZeroElem_def, lam01, lam02, lam12, idx0, idx1, idx2, tElem_def,
      commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow]
  have hh1_eq : h1P = ⁅lam01 ^ 2, ⁅lam12⁻¹ * lam01⁻¹ * lam12 * lam02, lam02 ^ 2⁆⁆ := by
    apply Subtype.ext
    simp only [h1P, hOneElem_def, lam01, lam02, lam12, idx0, idx1, idx2, tElem_def, dElem_def,
      commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow]
  have hpsi0 : fvpToFreeGroupTwo n h0P = barH0 := by
    rw [hh0_eq]
    simp only [map_commutatorElement, map_pow, lam01, lam02, lam12, fvpToFreeGroupTwo_lambda_01 hn,
      fvpToFreeGroupTwo_lambda_02 hn, fvpToFreeGroupTwo_lambda_12 hn, barH0]
  have hpsi1 : fvpToFreeGroupTwo n h1P = barH1 := by
    rw [hh1_eq]
    simp only [map_commutatorElement, map_mul, map_inv, map_pow, lam01, lam02, lam12,
      fvpToFreeGroupTwo_lambda_01 hn, fvpToFreeGroupTwo_lambda_02 hn,
      fvpToFreeGroupTwo_lambda_12 hn, barH1]
  have hcomp_psi : (fvpToFreeGroupTwo n).comp (FreeGroup.lift ![h0P, h1P]) =
      FreeGroup.lift ![barH0, barH1] := by
    ext x; fin_cases x <;> simp [hpsi0, hpsi1]
  have hinj_P : Function.Injective (FreeGroup.lift ![h0P, h1P]) := by
    have hinj_bar : Function.Injective (FreeGroup.lift ![barH0, barH1]) :=
      IsFreeGroup.injective_lift_of_not_commute not_commute_barH0_barH1
    rw [← hcomp_psi, MonoidHom.coe_comp] at hinj_bar
    exact hinj_bar.of_comp
  have hcomp_sub : (FVP n).subtype.comp (FreeGroup.lift ![h0P, h1P]) =
      FreeGroup.lift ![hZeroElem n hn, hOneElem n hn] := by
    ext x; fin_cases x <;> rfl
  rw [← hcomp_sub, MonoidHom.coe_comp]
  exact Subtype.val_injective.comp hinj_P

private lemma thetaWM_tElem_adj_mem_supportedAutSubgroup {n : ℕ} (w : FreeGroup (Fin 2))
    (m : Fin (n - 1) → ℤ) (a b : Fin n) (hab : a < b) (hadj : b.1 = a.1 + 1) :
    thetaWM n w m (tElem a b hab) ∈ supportedAutSubgroup n {a, b} := by
  refine thetaWM_mem_supportedAutSubgroup_of_mem_XSubgroup w m (tElem_mem_XSubgroup a b hab) _
    fun r hr ↦ ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hr
  let k : Fin (n - 1) := ⟨a.1, by have := b.2; omega⟩
  have hka : strand k = a := Fin.ext (by simp [k])
  have hkb : strandSucc k = b := Fin.ext (by simp [k, hadj])
  have hr1 : r ≠ strand k := hka.symm ▸ hr.1
  have hr2 : r ≠ strandSucc k := hkb.symm ▸ hr.2
  rw [tElem_def, lambda_adjacent a b hab hadj, sq]
  change applyAut (thetaWM n w m ((rho k * FlatVirtualBraidGroup.sigma k) *
    (rho k * FlatVirtualBraidGroup.sigma k))) (xGen r) = xGen r
  simp [hr1, hr2]

private lemma thetaWM_tElem_02_mem_supportedAutSubgroup {n : ℕ} (hn : 3 ≤ n) (w : FreeGroup (Fin 2))
    (m : Fin (n - 1) → ℤ) :
    let i₀ : Fin (n - 2) := ⟨0, by omega⟩
    thetaWM n w m (tElem (idx0 i₀) (idx2 i₀) (idx0_lt_idx2 i₀)) ∈
      supportedAutSubgroup n {idx0 i₀, idx2 i₀} := by
  intro i₀
  refine thetaWM_mem_supportedAutSubgroup_of_mem_XSubgroup w m
    (tElem_mem_XSubgroup _ _ _) _ fun r hr ↦ ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hr
  let r0 : Fin (n - 1) := ⟨0, by omega⟩
  let r1 : Fin (n - 1) := ⟨1, by omega⟩
  have hlam : lambda (idx0 i₀) (idx2 i₀) (idx0_lt_idx2 i₀) =
      rho r1 * (rho r0 * FlatVirtualBraidGroup.sigma r0) * rho r1 := by
    rw [lambda_step _ _ _ (by simp), lambda_adjacent _ _ _ rfl]
    rfl
  have hfix_lam :
      applyAut (thetaWM n w m (rho r1 * (rho r0 * FlatVirtualBraidGroup.sigma r0) * rho r1))
        (xGen r) = xGen r := by
    by_cases hr1_idx : r = idx1 i₀
    · subst hr1_idx
      have hs1_1 : idx1 i₀ = strand r1 := Fin.ext (by simp [i₀, r1])
      have hs2_ne0 : strandSucc r1 ≠ strand r0 := Fin.ne_of_val_ne (by simp [r0, r1])
      have hs2_ne1 : strandSucc r1 ≠ strandSucc r0 := Fin.ne_of_val_ne (by simp [r0, r1])
      have htr0 : transposition r0 (strandSucc r1) = strandSucc r1 := by
        rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hs2_ne0 hs2_ne1]
      rw [hs1_1]
      simp only [map_mul, applyAut_mul, applyAut_thetaWM_rho_xGen_strand, applyAut_map_mul,
        applyAut_map_zpow, applyAut_thetaWM_rho_xGen_of_ne n w m r0 hs2_ne0 hs2_ne1,
        applyAut_thetaWM_rho_yGen, htr0,
        applyAut_thetaWM_sigma_xGen_of_ne n w m r0 hs2_ne0 hs2_ne1, applyAut_thetaWM_sigma_yGen,
        applyAut_thetaWM_rho_xGen_strandSucc, transposition_apply_strandSucc, mul_assoc, ← zpow_add,
        neg_add_cancel, zpow_zero, mul_one]
    · have hne00 : r ≠ strand r0 := fun h ↦ hr.1 (h.trans (Fin.ext (by simp [r0, i₀])))
      have hne01 : r ≠ strandSucc r0 := fun h ↦ hr1_idx (h.trans (Fin.ext (by simp [r0, i₀])))
      have hne10 : r ≠ strand r1 := fun h ↦ hr1_idx (h.trans (Fin.ext (by simp [r1, i₀])))
      have hne11 : r ≠ strandSucc r1 := fun h ↦ hr.2 (h.trans (Fin.ext (by simp [r1, i₀])))
      simp [hne00, hne01, hne10, hne11]
  rw [tElem_def, hlam, sq, map_mul, applyAut_mul, hfix_lam, hfix_lam]

private lemma thetaWM_dElem_012_mem_supportedAutSubgroup {n : ℕ} (hn : 3 ≤ n)
    (w : FreeGroup (Fin 2)) (m : Fin (n - 1) → ℤ) :
    let i₀ : Fin (n - 2) := ⟨0, by omega⟩
    thetaWM n w m (dElem (idx0 i₀) (idx1 i₀) (idx2 i₀) (idx0_lt_idx1 i₀) (idx1_lt_idx2 i₀)) ∈
      supportedAutSubgroup n {idx1 i₀, idx2 i₀} := by
  intro i₀
  refine thetaWM_mem_supportedAutSubgroup_of_mem_XSubgroup w m
    (dElem_mem_XSubgroup _ _ _ _ _) _ fun r hr ↦ ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hr
  let r0 : Fin (n - 1) := ⟨0, by omega⟩
  let r1 : Fin (n - 1) := ⟨1, by omega⟩
  have hlam01 : lambda (idx0 i₀) (idx1 i₀) (idx0_lt_idx1 i₀) =
      rho r0 * FlatVirtualBraidGroup.sigma r0 :=
    lambda_adjacent _ _ _ rfl
  have hlam12 : lambda (idx1 i₀) (idx2 i₀) (idx1_lt_idx2 i₀) =
      rho r1 * FlatVirtualBraidGroup.sigma r1 :=
    lambda_adjacent _ _ _ rfl
  have hlam02 : lambda (idx0 i₀) (idx2 i₀) ((idx0_lt_idx1 i₀).trans (idx1_lt_idx2 i₀)) =
      rho r1 * (rho r0 * FlatVirtualBraidGroup.sigma r0) * rho r1 := by
    rw [lambda_step _ _ _ (by simp), lambda_adjacent _ _ _ rfl]
    rfl
  rw [dElem_def, hlam01, hlam12, hlam02]
  simp only [mul_inv_rev, FlatVirtualBraidGroup.sigma_inv, rho_inv]
  by_cases hr0_idx : r = idx0 i₀
  · subst hr0_idx
    have hs0_eq : idx0 i₀ = strand r0 := Fin.ext (by simp [i₀, r0])
    have hs01_eq : strandSucc r0 = strand r1 := Fin.ext (by simp [r0, r1])
    have hs0_ne10 : strand r0 ≠ strand r1 := Fin.ne_of_val_ne (by simp [r0, r1])
    have hs0_ne11 : strand r0 ≠ strandSucc r1 := Fin.ne_of_val_ne (by simp [r0, r1])
    have htr1_0 : transposition r1 (strand r0) = strand r0 := by
      rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hs0_ne10 hs0_ne11]
    have htr1_s01 : transposition r1 (strandSucc r0) = strandSucc r1 := by
      rw [hs01_eq, transposition_apply_strand]
    have htr1_s11 : transposition r1 (strandSucc r1) = strandSucc r0 := by
      rw [transposition_apply_strandSucc, ← hs01_eq]
    rw [hs0_eq]
    simp only [map_mul, applyAut_mul,
      applyAut_thetaWM_sigma_xGen_of_ne n w m r1 hs0_ne10 hs0_ne11,
      applyAut_thetaWM_rho_xGen_of_ne n w m r1 hs0_ne10 hs0_ne11,
      applyAut_thetaWM_sigma_xGen_strand, applyAut_map_mul, applyAut_map_inv, applyAut_evalWord2,
      applyAut_thetaWM_rho_xGen_strandSucc, applyAut_thetaWM_rho_yGen,
      transposition_apply_strand, transposition_apply_strandSucc,
      applyAut_map_zpow, htr1_0, htr1_s01, htr1_s11, applyAut_thetaWM_sigma_yGen,
      applyAut_thetaWM_rho_xGen_strand, applyAut_thetaWM_sigma_xGen_strandSucc]
    group
  · have hne00 : r ≠ strand r0 := fun h ↦ hr0_idx (h.trans (Fin.ext (by simp [r0, i₀])))
    have hne01 : r ≠ strandSucc r0 := fun h ↦ hr.1 (h.trans (Fin.ext (by simp [r0, i₀])))
    have hne10 : r ≠ strand r1 := fun h ↦ hr.1 (h.trans (Fin.ext (by simp [r1, i₀])))
    have hne11 : r ≠ strandSucc r1 := fun h ↦ hr.2 (h.trans (Fin.ext (by simp [r1, i₀])))
    simp [hne00, hne01, hne10, hne11]

/-- For every $n \ge 3$, word `w`, and exponent tuple `m`, `hZeroElem n hn` lies in
$\mathrm{Ker}(\Theta_n^{w,m})$. -/
theorem hZeroElem_mem_ker_thetaWM {n : ℕ} (hn : 3 ≤ n) (w : FreeGroup (Fin 2))
    (m : Fin (n - 1) → ℤ) :
    hZeroElem n hn ∈ (thetaWM n w m).ker := by
  let i₀ : Fin (n - 2) := ⟨0, by omega⟩
  have h01 := thetaWM_tElem_adj_mem_supportedAutSubgroup w m (idx0 i₀) (idx1 i₀)
    (idx0_lt_idx1 i₀) rfl
  have h12 := thetaWM_tElem_adj_mem_supportedAutSubgroup w m (idx1 i₀) (idx2 i₀)
    (idx1_lt_idx2 i₀) rfl
  have h02 := thetaWM_tElem_02_mem_supportedAutSubgroup hn w m
  have hcomm := commutator_supportedAutSubgroup_le n {idx0 i₀, idx1 i₀}
    ({idx1 i₀, idx2 i₀} ∩ {idx0 i₀, idx2 i₀})
    (Subgroup.commutator_mem_commutator h01
      (commutator_supportedAutSubgroup_le n _ _ (Subgroup.commutator_mem_commutator h12 h02)))
  rw [inter_pair_idx_eq_empty, supportedAutSubgroup_empty, Subgroup.mem_bot] at hcomm
  rw [MonoidHom.mem_ker, hZeroElem_def]
  simpa only [map_commutatorElement] using hcomm

/-- For every $n \ge 3$, word `w`, and exponent tuple `m`, `hOneElem n hn` lies in
$\mathrm{Ker}(\Theta_n^{w,m})$. -/
theorem hOneElem_mem_ker_thetaWM {n : ℕ} (hn : 3 ≤ n) (w : FreeGroup (Fin 2))
    (m : Fin (n - 1) → ℤ) :
    hOneElem n hn ∈ (thetaWM n w m).ker := by
  let i₀ : Fin (n - 2) := ⟨0, by omega⟩
  have h01 := thetaWM_tElem_adj_mem_supportedAutSubgroup w m (idx0 i₀) (idx1 i₀)
    (idx0_lt_idx1 i₀) rfl
  have hd := thetaWM_dElem_012_mem_supportedAutSubgroup hn w m
  have h02 := thetaWM_tElem_02_mem_supportedAutSubgroup hn w m
  have hcomm := commutator_supportedAutSubgroup_le n {idx0 i₀, idx1 i₀}
    ({idx1 i₀, idx2 i₀} ∩ {idx0 i₀, idx2 i₀})
    (Subgroup.commutator_mem_commutator h01
      (commutator_supportedAutSubgroup_le n _ _ (Subgroup.commutator_mem_commutator hd h02)))
  rw [inter_pair_idx_eq_empty, supportedAutSubgroup_empty, Subgroup.mem_bot] at hcomm
  rw [MonoidHom.mem_ker, hOneElem_def]
  simpa only [map_commutatorElement] using hcomm

/-- Explicit subgroup $\langle h_0, h_1 \rangle \le FVB_n$ for $n \ge 3$. -/
def kerFreeTwoSubgroup (n : ℕ) (hn : 3 ≤ n) : Subgroup (FlatVirtualBraidGroup n) :=
  (FreeGroup.lift ![hZeroElem n hn, hOneElem n hn]).range

/-- Explicit group isomorphism `kerFreeTwoSubgroup n hn ≃* FreeGroup (Fin 2)` for $n \ge 3$. -/
noncomputable def kerFreeTwoSubgroupEquiv {n : ℕ} (hn : 3 ≤ n) :
    kerFreeTwoSubgroup n hn ≃* FreeGroup (Fin 2) :=
  (MonoidHom.ofInjective (injective_lift_hZeroElem_hOneElem hn)).symm

/-- For every $n \ge 3$, word `w`, and tuple `m`, `kerFreeTwoSubgroup n hn` is contained in
$\mathrm{Ker}(\Theta_n^{w,m})$. -/
theorem kerFreeTwoSubgroup_le_ker_thetaWM {n : ℕ} (hn : 3 ≤ n) (w : FreeGroup (Fin 2))
    (m : Fin (n - 1) → ℤ) :
    kerFreeTwoSubgroup n hn ≤ (thetaWM n w m).ker := by
  rw [kerFreeTwoSubgroup]
  apply FreeGroup.range_lift_le
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact hZeroElem_mem_ker_thetaWM hn w m
  · exact hOneElem_mem_ker_thetaWM hn w m

/-- For every $n \ge 3$ and word `w`, `kerFreeTwoSubgroup n hn` is contained in
$\mathrm{Ker}(\Theta_n^w)$. -/
theorem kerFreeTwoSubgroup_le_ker_thetaW {n : ℕ} (hn : 3 ≤ n) (w : FreeGroup (Fin 2)) :
    kerFreeTwoSubgroup n hn ≤ (thetaW n w).ker := by
  rw [thetaW_def]
  exact kerFreeTwoSubgroup_le_ker_thetaWM hn w 0

/-- Explicit rank-$2$ free subgroup inside `(thetaWM n w m).ker` for $n \ge 3$. -/
def kerFreeTwoSubgroupThetaWM {n : ℕ} (hn : 3 ≤ n) (w : FreeGroup (Fin 2))
    (m : Fin (n - 1) → ℤ) : Subgroup (thetaWM n w m).ker :=
  (kerFreeTwoSubgroup n hn).subgroupOf (thetaWM n w m).ker

/-- Explicit isomorphism identifying `kerFreeTwoSubgroupThetaWM hn w m` with `FreeGroup (Fin 2)`. -/
noncomputable def kerFreeTwoEquivThetaWM {n : ℕ} (hn : 3 ≤ n) (w : FreeGroup (Fin 2))
    (m : Fin (n - 1) → ℤ) :
    kerFreeTwoSubgroupThetaWM hn w m ≃* FreeGroup (Fin 2) :=
  (Subgroup.subgroupOfEquivOfLe (kerFreeTwoSubgroup_le_ker_thetaWM hn w m)).trans
    (kerFreeTwoSubgroupEquiv hn)

/-- Explicit rank-$2$ free subgroup inside `(thetaW n w).ker` for $n \ge 3$. -/
def kerFreeTwoSubgroupThetaW {n : ℕ} (hn : 3 ≤ n) (w : FreeGroup (Fin 2)) :
    Subgroup (thetaW n w).ker :=
  (kerFreeTwoSubgroup n hn).subgroupOf (thetaW n w).ker

/-- Explicit isomorphism identifying `kerFreeTwoSubgroupThetaW hn w` with `FreeGroup (Fin 2)`. -/
noncomputable def kerFreeTwoEquivThetaW {n : ℕ} (hn : 3 ≤ n) (w : FreeGroup (Fin 2)) :
    kerFreeTwoSubgroupThetaW hn w ≃* FreeGroup (Fin 2) :=
  (Subgroup.subgroupOfEquivOfLe (kerFreeTwoSubgroup_le_ker_thetaW hn w)).trans
    (kerFreeTwoSubgroupEquiv hn)

/-- For $n \ge 3$ and any defining word $w \in \mathbb{F}_2$, $\mathrm{Ker}(\Theta_n^w)$ contains
a subgroup isomorphic to a free group of rank $2$. -/
theorem ker_thetaW_contains_freeGroup_two {n : ℕ} (hn : 3 ≤ n) (w : FreeGroup (Fin 2)) :
    ∃ H : Subgroup (FlatVirtualBraidGroup n),
      H ≤ (thetaW n w).ker ∧ Nonempty (H ≃* FreeGroup (Fin 2)) :=
  ⟨kerFreeTwoSubgroup n hn, kerFreeTwoSubgroup_le_ker_thetaW hn w, ⟨kerFreeTwoSubgroupEquiv hn⟩⟩

/-- Subgroup formulation: for $n \ge 3$ and any defining word $w \in \mathbb{F}_2$, the group
`(thetaW n w).ker` has a subgroup isomorphic to `FreeGroup (Fin 2)`. -/
theorem ker_thetaW_subgroup_freeGroup_two {n : ℕ} (hn : 3 ≤ n) (w : FreeGroup (Fin 2)) :
    ∃ K : Subgroup (thetaW n w).ker, Nonempty (K ≃* FreeGroup (Fin 2)) :=
  ⟨kerFreeTwoSubgroupThetaW hn w, ⟨kerFreeTwoEquivThetaW hn w⟩⟩

/-- For $n \ge 3$, any defining word $w \in \mathbb{F}_2$, and any integer tuple
$m = (m_1, \dots, m_{n-1})$, $\mathrm{Ker}(\Theta_n^{w,m})$ contains a subgroup isomorphic to a
free group of rank $2$. -/
theorem ker_thetaWM_contains_freeGroup_two {n : ℕ} (hn : 3 ≤ n) (w : FreeGroup (Fin 2))
    (m : Fin (n - 1) → ℤ) :
    ∃ H : Subgroup (FlatVirtualBraidGroup n),
      H ≤ (thetaWM n w m).ker ∧ Nonempty (H ≃* FreeGroup (Fin 2)) :=
  ⟨kerFreeTwoSubgroup n hn, kerFreeTwoSubgroup_le_ker_thetaWM hn w m,
    ⟨kerFreeTwoSubgroupEquiv hn⟩⟩

/-- Subgroup formulation: for $n \ge 3$, any defining word $w \in \mathbb{F}_2$, and any integer
tuple $m$, `(thetaWM n w m).ker` has a subgroup isomorphic to `FreeGroup (Fin 2)`. -/
theorem ker_thetaWM_subgroup_freeGroup_two {n : ℕ} (hn : 3 ≤ n) (w : FreeGroup (Fin 2))
    (m : Fin (n - 1) → ℤ) :
    ∃ K : Subgroup (thetaWM n w m).ker, Nonempty (K ≃* FreeGroup (Fin 2)) :=
  ⟨kerFreeTwoSubgroupThetaWM hn w m, ⟨kerFreeTwoEquivThetaWM hn w m⟩⟩

/-- Consequently, for $n \ge 3$, no representation $\Theta_n^{w,m}$ is faithful. -/
theorem not_injective_thetaWM_of_three_le {n : ℕ} (hn : 3 ≤ n) (w : FreeGroup (Fin 2))
    (m : Fin (n - 1) → ℤ) :
    ¬ Function.Injective (thetaWM n w m) := by
  intro hinj
  have h1 : FreeGroup.lift ![hZeroElem n hn, hOneElem n hn] (FreeGroup.of 0) =
      FreeGroup.lift ![hZeroElem n hn, hOneElem n hn] 1 := by
    rw [FreeGroup.lift_apply_of, Matrix.cons_val_zero, map_one]
    exact hinj (by simpa only [MonoidHom.mem_ker, map_one] using hZeroElem_mem_ker_thetaWM hn w m)
  have hof := injective_lift_hZeroElem_hOneElem hn h1
  exact absurd (congrArg FreeGroup.toWord hof) (by decide)

/-- Specialization of `not_injective_thetaWM_of_three_le` to $\Theta_n^w$. -/
theorem not_injective_thetaW_of_three_le {n : ℕ} (hn : 3 ≤ n) (w : FreeGroup (Fin 2)) :
    ¬ Function.Injective (thetaW n w) := by
  rw [thetaW_def]
  exact not_injective_thetaWM_of_three_le hn w 0

/-- Specialization of `not_injective_thetaWM_of_three_le` to $\eta_n = \Theta_n^B$. -/
theorem not_injective_etaHom_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    ¬ Function.Injective (etaHom n) := by
  rw [etaHom_def]
  exact not_injective_thetaW_of_three_le hn wordB

end FreeRankTwoKernel

end Papers.arxiv_2306_11239
