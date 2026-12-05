module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junyao Pan, "A Note On The Cross-Sperner
   Families", arXiv:2307.03531, https://arxiv.org/abs/2307.03531. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03531.UpperBound

import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify

/-!
# Classification of Extremal Cross-Sperner Pairs and Affirmative Answer to Problem 5.6

This module completes the formalization of `arXiv:2307.03531` by proving the remaining main
results from Section 2 and Section 1:

* Lemma 2.3: containment and cardinality comparison into the type-$(X, Y)$ pair.
* Lemma 2.4: disjointness and full coverage of common intersections
  $\bigcap_{A \in \mathcal{F}} A$ and $\bigcap_{B \in \mathcal{G}} B$ for extremal pairs ($n > 1$).
* Theorem 1.2: full structural characterization of extremal Cross-Sperner pairs
  for $n > 1$ as pairs of type $(X, Y)$ with $\{\lvert X\rvert, \lvert Y\rvert\} =
  \{\lfloor n/2 \rfloor, \lceil n/2 \rceil\}$, and the exact formula
  $m(n) = 2^n - 2^{\lfloor n/2 \rfloor} - 2^{\lceil n/2 \rceil} + 1$.
* Question 1.1 (`\label{pan1-1}`, Problem 5.6 of Frankl–Wang): affirmative resolution for all
  odd ground sets $n = 2d + 1$ ($d \ge 1$).

## Source correspondence

* Section 2, Lemma 2.3 (`main.tex`, lines 191–194) ->
  `interFamily_subset_of_familyInter_union_eq`, `interFamily_subset_of_isOfType_familyInter`.
* Section 2, Lemma 2.4 (`main.tex`, lines 200–206) ->
  `familyInter_disjoint_and_union_eq`.
* Section 1, Theorem 1.2 (`main.tex`, lines 164–166) ->
  `isOfType_of_card_interFamily_eq_maxInterCard`,
  `isOfType_ordered_or_symm_of_card_interFamily_eq_maxInterCard`, `maxInterCard_eq_of_one_lt`.
* Section 1, Question 1.1 (`main.tex`, lines 157–159) ->
  `maxInterCard_odd_eq`, `maxInterCard_odd_int_eq`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2307_03531/Errata.lean` regarding the
$n > 1$ guard on Theorem 1.2 and Lemma 2.4, unordered type sizes in Theorem 1.2 for odd $n$,
the disjointness condition $X \cap Y = \emptyset$ on Lemma 2.3, and the repair of the proof step
in Lemma 2.4 (`main.tex`, line 206) via the upward-closure partition from `UpperBound.lean`.
-/

public section

open Finset

namespace Papers.arxiv_2307_03531

section Lemma2_3

private lemma subset_typeRight_typeLeft_of_familyInter {n : ℕ} {ℱ 𝒢 : Finset (Finset ℕ)}
    (h : IsCrossSpernerPair n ℱ 𝒢) (hℱne : ℱ.Nonempty) (h𝒢ne : 𝒢.Nonempty)
    (hunion : familyInter n ℱ ∪ familyInter n 𝒢 = groundSet n) :
    ℱ ⊆ typeRight (familyInter n ℱ) (familyInter n 𝒢) ∧
      𝒢 ⊆ typeLeft (familyInter n ℱ) (familyInter n 𝒢) := by
  obtain ⟨hℱn, h𝒢n, hcs⟩ := isCrossSpernerPair_iff.1 h
  set X := familyInter n ℱ
  set Y := familyInter n 𝒢
  have hℱsub : ℱ ⊆ typeRight X Y := by
    intro F hF
    have hFn : F ⊆ groundSet n := mem_powerset.1 (hℱn hF)
    have hXF : X ⊆ F := fun z hz ↦ (mem_familyInter.1 hz).2 F hF
    refine mem_typeRight.2 ⟨F ∩ Y, ?_, ?_⟩
    · refine Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_right, fun hEq ↦ ?_⟩
      have hYF : Y ⊆ F := hEq ▸ inter_subset_left
      have hgF : groundSet n ⊆ F := hunion ▸ union_subset hXF hYF
      obtain ⟨G₀, hG₀⟩ := h𝒢ne
      exact (isCrossSperner_iff.1 hcs F hF G₀ hG₀).2
        ((mem_powerset.1 (h𝒢n hG₀)).trans hgF)
    · ext z
      simp only [mem_union, mem_inter]
      constructor
      · rintro (⟨hzF, _⟩ | hzX)
        · exact hzF
        · exact hXF hzX
      · intro hzF
        have hzu : z ∈ X ∪ Y := hunion ▸ hFn hzF
        rcases mem_union.1 hzu with hzX | hzY
        · right; exact hzX
        · left; exact ⟨hzF, hzY⟩
  have h𝒢sub : 𝒢 ⊆ typeLeft X Y := by
    intro G hG
    have hGn : G ⊆ groundSet n := mem_powerset.1 (h𝒢n hG)
    have hYG : Y ⊆ G := fun z hz ↦ (mem_familyInter.1 hz).2 G hG
    refine mem_typeLeft.2 ⟨G ∩ X, ?_, ?_⟩
    · refine Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_right, fun hEq ↦ ?_⟩
      have hXG : X ⊆ G := hEq ▸ inter_subset_left
      have hgG : groundSet n ⊆ G := hunion ▸ union_subset hXG hYG
      obtain ⟨F₀, hF₀⟩ := hℱne
      exact (isCrossSperner_iff.1 hcs F₀ hF₀ G hG).1
        ((mem_powerset.1 (hℱn hF₀)).trans hgG)
    · ext z
      simp only [mem_union, mem_inter]
      constructor
      · rintro (⟨hzG, _⟩ | hzY)
        · exact hzG
        · exact hYG hzY
      · intro hzG
        have hzu : z ∈ X ∪ Y := hunion ▸ hGn hzG
        rcases mem_union.1 hzu with hzX | hzY
        · left; exact ⟨hzG, hzX⟩
        · right; exact hzY
  exact ⟨hℱsub, h𝒢sub⟩

/-- **Lemma 2.3**: For a Cross-Sperner pair $(\mathcal{F}, \mathcal{G})$ on
$[n]$ whose common intersections $X = \bigcap_{A \in \mathcal{F}} A$ and
$Y = \bigcap_{B \in \mathcal{G}} B$ satisfy $X \cup Y = [n]$ and $X \cap Y = \emptyset$,
the type-$(X, Y)$ families form a Cross-Sperner pair containing $\mathcal{I}(\mathcal{F},
\mathcal{G})$. -/
theorem interFamily_subset_of_familyInter_union_eq {n : ℕ} {ℱ 𝒢 : Finset (Finset ℕ)}
    (h : IsCrossSpernerPair n ℱ 𝒢)
    (hunion : familyInter n ℱ ∪ familyInter n 𝒢 = groundSet n)
    (hdisj : Disjoint (familyInter n ℱ) (familyInter n 𝒢)) :
    let X := familyInter n ℱ
    let Y := familyInter n 𝒢
    IsOfType n X Y (typeLeft X Y) (typeRight X Y) ∧
      IsCrossSpernerPair n (typeLeft X Y) (typeRight X Y) ∧
        interFamily ℱ 𝒢 ⊆ interFamily (typeLeft X Y) (typeRight X Y) ∧
          #(interFamily ℱ 𝒢) ≤ #(interFamily (typeLeft X Y) (typeRight X Y)) := by
  intro X Y
  have htype : IsOfType n X Y (typeLeft X Y) (typeRight X Y) :=
    isOfType_iff.2 ⟨hunion, hdisj, rfl, rfl⟩
  have hpair : IsCrossSpernerPair n (typeLeft X Y) (typeRight X Y) :=
    isCrossSpernerPair_of_isOfType htype
  have hsub : interFamily ℱ 𝒢 ⊆ interFamily (typeLeft X Y) (typeRight X Y) := by
    by_cases hℱe : ℱ = ∅
    · simp [hℱe, interFamily_empty_left]
    by_cases h𝒢e : 𝒢 = ∅
    · simp [h𝒢e, interFamily_empty_right]
    have hℱne : ℱ.Nonempty := nonempty_iff_ne_empty.2 hℱe
    have h𝒢ne : 𝒢.Nonempty := nonempty_iff_ne_empty.2 h𝒢e
    obtain ⟨hℱsub, h𝒢sub⟩ := subset_typeRight_typeLeft_of_familyInter h hℱne h𝒢ne hunion
    rw [interFamily_comm]
    exact interFamily_mono h𝒢sub hℱsub
  exact ⟨htype, hpair, hsub, card_le_card hsub⟩

/-- **Lemma 2.3 for an explicit type-$(X, Y)$ pair**: if $(\mathcal{F}',
\mathcal{G}')$ is of type $(X, Y)$ where $X = \bigcap_{A \in \mathcal{F}} A$ and
$Y = \bigcap_{B \in \mathcal{G}} B$, then $\mathcal{I}(\mathcal{F}, \mathcal{G}) \subseteq
\mathcal{I}(\mathcal{F}', \mathcal{G}')$ and $|\mathcal{I}(\mathcal{F}, \mathcal{G})| \le
|\mathcal{I}(\mathcal{F}', \mathcal{G}')|$. -/
theorem interFamily_subset_of_isOfType_familyInter {n : ℕ} {ℱ 𝒢 ℱ' 𝒢' : Finset (Finset ℕ)}
    (h : IsCrossSpernerPair n ℱ 𝒢)
    (htype : IsOfType n (familyInter n ℱ) (familyInter n 𝒢) ℱ' 𝒢') :
    interFamily ℱ 𝒢 ⊆ interFamily ℱ' 𝒢' ∧ #(interFamily ℱ 𝒢) ≤ #(interFamily ℱ' 𝒢') := by
  obtain ⟨hunion, hdisj, rfl, rfl⟩ := isOfType_iff.1 htype
  obtain ⟨_, _, hsub, hcard⟩ := interFamily_subset_of_familyInter_union_eq h hunion hdisj
  exact ⟨hsub, hcard⟩

end Lemma2_3

section Lemma2_4

private lemma card_interFamily_lt_of_mem_left_inter {n : ℕ} (hn : 1 < n)
    {ℱ 𝒢 : Finset (Finset ℕ)} {I₀ J₀ : Finset ℕ} {m : ℕ}
    (hIJ : I₀ ∪ J₀ = groundSet n) (hdisj : Disjoint I₀ J₀)
    (hℱsub : ℱ ⊆ typeLeft I₀ J₀) (h𝒢sub : 𝒢 ⊆ typeRight I₀ J₀)
    (hmI₀ : m ∈ I₀) (hmF : m ∈ familyInter n ℱ) :
    #(interFamily ℱ 𝒢) < (2 ^ (n / 2) - 1) * (2 ^ ((n + 1) / 2) - 1) := by
  let f : Finset ℕ → Finset ℕ := fun A ↦ A ∩ I₀.erase m
  have hf_sub : ℱ.image f ⊆ (I₀.erase m).powerset.erase (I₀.erase m) := by
    intro T hT
    rcases mem_image.1 hT with ⟨A, hA, rfl⟩
    refine mem_erase.2 ⟨?_, mem_powerset.2 inter_subset_right⟩
    intro hEq
    have hIer : I₀.erase m ⊆ A := hEq ▸ inter_subset_left
    have hmA : m ∈ A := (mem_familyInter.1 hmF).2 A hA
    have hIA : I₀ ⊆ A := by
      intro x hx
      by_cases hxm : x = m
      · exact hxm ▸ hmA
      · exact hIer (mem_erase.2 ⟨hxm, hx⟩)
    rcases mem_typeLeft.1 (hℱsub hA) with ⟨S, hS_ssub, hSA⟩
    have hIS : I₀ ⊆ S := by
      intro x hx
      have hxA : x ∈ S ∪ J₀ := hSA ▸ hIA hx
      rcases mem_union.1 hxA with hxS | hxJ
      · exact hxS
      · exact False.elim (disjoint_left.1 hdisj hx hxJ)
    exact (Finset.ssubset_iff_subset_ne.1 hS_ssub).2
      (Subset.antisymm (Finset.ssubset_iff_subset_ne.1 hS_ssub).1 hIS)
  have hf_inj : Set.InjOn f ℱ := by
    have hrec : ∀ A ∈ ℱ, A = insert m (f A) ∪ J₀ := by
      intro A hA
      rcases mem_typeLeft.1 (hℱsub hA) with ⟨S, hS_ssub, hSA⟩
      have hSI : S ⊆ I₀ := (Finset.ssubset_iff_subset_ne.1 hS_ssub).1
      have hmA : m ∈ A := (mem_familyInter.1 hmF).2 A hA
      ext x
      simp only [f, mem_union, mem_inter, mem_erase, mem_insert]
      constructor
      · intro hxA
        have hxU : x ∈ S ∪ J₀ := hSA ▸ hxA
        rcases mem_union.1 hxU with hxS | hxJ
        · by_cases hxm : x = m
          · left; left; exact hxm
          · left; right; exact ⟨hxA, hxm, hSI hxS⟩
        · right; exact hxJ
      · rintro ((hxm | ⟨hxA, _, _⟩) | hxJ)
        · exact hxm ▸ hmA
        · exact hxA
        · exact hSA ▸ mem_union_right S hxJ
    intro A₁ hA₁ A₂ hA₂ hEq
    rw [hrec A₁ hA₁, hrec A₂ hA₂, hEq]
  have hℱ_card : #ℱ ≤ 2 ^ (#I₀ - 1) - 1 := by
    calc
      #ℱ = #(ℱ.image f) := (card_image_of_injOn hf_inj).symm
      _ ≤ #((I₀.erase m).powerset.erase (I₀.erase m)) := card_le_card hf_sub
      _ = 2 ^ (#I₀ - 1) - 1 := by
        rw [card_erase_of_mem (mem_powerset_self _), card_powerset, card_erase_of_mem hmI₀]
  have h𝒢_card : #𝒢 ≤ 2 ^ #J₀ - 1 := by
    calc
      #𝒢 ≤ #(typeRight I₀ J₀) := card_le_card h𝒢sub
      _ = 2 ^ #J₀ - 1 := card_typeRight hdisj
  have hsumIJ : #I₀ + #J₀ = n := by
    rw [← card_union_of_disjoint hdisj, hIJ, card_groundSet]
  have hI₀_pos : 1 ≤ #I₀ := card_pos.2 ⟨m, hmI₀⟩
  have hhalf := half_mul_ceil_half_bounds (P := #I₀ - 1) (Q := #J₀) (n := n - 1) (by omega)
  have hdiv_eq : ((n - 1) + 1) / 2 = n / 2 := by
    congr 1
    omega
  rw [hdiv_eq] at hhalf
  have hlt_pow : 2 ^ ((n - 1) / 2) - 1 < 2 ^ ((n + 1) / 2) - 1 := by
    have hpow_lt : 2 ^ ((n - 1) / 2) < 2 ^ ((n + 1) / 2) :=
      Nat.pow_lt_pow_right (by omega) (by omega)
    have h1 : 1 ≤ 2 ^ ((n - 1) / 2) := Nat.one_le_two_pow
    omega
  have hpos_mid : 0 < 2 ^ (n / 2) - 1 := by
    have h2 : 2 ^ 1 ≤ 2 ^ (n / 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hlt_bal : (2 ^ ((n - 1) / 2) - 1) * (2 ^ (n / 2) - 1) <
      (2 ^ (n / 2) - 1) * (2 ^ ((n + 1) / 2) - 1) := by
    rw [mul_comm (2 ^ (n / 2) - 1) (2 ^ ((n + 1) / 2) - 1)]
    exact Nat.mul_lt_mul_of_pos_right hlt_pow hpos_mid
  have hmul : #(interFamily ℱ 𝒢) ≤ (2 ^ (#I₀ - 1) - 1) * (2 ^ #J₀ - 1) :=
    (card_interFamily_le_mul ℱ 𝒢).trans (Nat.mul_le_mul hℱ_card h𝒢_card)
  exact lt_of_le_of_lt (hmul.trans hhalf) hlt_bal

/-- **Lemma 2.4**: For $n > 1$, every Cross-Sperner pair $(\mathcal{F},
\mathcal{G})$ on $[n]$ with $|\mathcal{I}(\mathcal{F}, \mathcal{G})| = m(n)$ has
disjoint common intersections $X = \bigcap_{A \in \mathcal{F}} A$ and
$Y = \bigcap_{B \in \mathcal{G}} B$ satisfying $X \cup Y = [n]$. -/
theorem familyInter_disjoint_and_union_eq {n : ℕ} (hn : 1 < n)
    {ℱ 𝒢 : Finset (Finset ℕ)} (h : IsCrossSpernerPair n ℱ 𝒢)
    (hmax : #(interFamily ℱ 𝒢) = maxInterCard n) :
    Disjoint (familyInter n ℱ) (familyInter n 𝒢) ∧
      familyInter n ℱ ∪ familyInter n 𝒢 = groundSet n := by
  have hlb : (2 ^ (n / 2) - 1) * (2 ^ ((n + 1) / 2) - 1) ≤ #(interFamily ℱ 𝒢) :=
    hmax ▸ balanced_mul_le_maxInterCard n
  have hpos : 0 < (2 ^ (n / 2) - 1) * (2 ^ ((n + 1) / 2) - 1) := by
    have h2a : 2 ^ 1 ≤ 2 ^ (n / 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2b : 2 ^ 1 ≤ 2 ^ ((n + 1) / 2) := Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.mul_pos (by omega) (by omega)
  have hℱne : ℱ.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    rw [interFamily_empty_left, card_empty] at hlb
    omega
  have h𝒢ne : 𝒢.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    rw [interFamily_empty_right, card_empty] at hlb
    omega
  have hc1 := inter_upSet_card_eq_one_of_balanced_le hn h hlb
  obtain ⟨I₀, J₀, hIJ, hdisj, _, _, hℱsub, h𝒢sub⟩ :=
    exists_partition_of_inter_upSet_eq_one h hℱne h𝒢ne hc1
  have hJ₀_sub : J₀ ⊆ familyInter n ℱ := by
    intro x hx
    refine mem_familyInter.2 ⟨hIJ ▸ mem_union_right I₀ hx, fun A hA ↦ ?_⟩
    rcases mem_typeLeft.1 (hℱsub hA) with ⟨S, _, hSA⟩
    exact hSA ▸ mem_union_right S hx
  have hI₀_sub : I₀ ⊆ familyInter n 𝒢 := by
    intro x hx
    refine mem_familyInter.2 ⟨hIJ ▸ mem_union_left J₀ hx, fun B hB ↦ ?_⟩
    rcases mem_typeRight.1 (h𝒢sub hB) with ⟨T, _, hTB⟩
    exact hTB ▸ mem_union_right T hx
  have hunion : familyInter n ℱ ∪ familyInter n 𝒢 = groundSet n := by
    apply Subset.antisymm
    · exact union_subset (familyInter_subset_groundSet n ℱ) (familyInter_subset_groundSet n 𝒢)
    · rw [← hIJ, union_comm I₀ J₀]
      exact union_subset_union hJ₀_sub hI₀_sub
  have hdisjXY : Disjoint (familyInter n ℱ) (familyInter n 𝒢) := by
    rw [disjoint_left]
    intro m hmF hmG
    have hm_gn : m ∈ I₀ ∪ J₀ := hIJ ▸ (mem_familyInter.1 hmF).1
    rcases mem_union.1 hm_gn with hmI₀ | hmJ₀
    · have hlt := card_interFamily_lt_of_mem_left_inter hn hIJ hdisj hℱsub h𝒢sub hmI₀ hmF
      omega
    · have h𝒢sub' : 𝒢 ⊆ typeLeft J₀ I₀ := by rwa [← typeRight_eq_typeLeft]
      have hℱsub' : ℱ ⊆ typeRight J₀ I₀ := by rwa [typeRight_eq_typeLeft]
      have hlt := card_interFamily_lt_of_mem_left_inter hn (union_comm I₀ J₀ ▸ hIJ)
        hdisj.symm h𝒢sub' hℱsub' hmJ₀ hmG
      rw [interFamily_comm] at hlt
      omega
  exact ⟨hdisjXY, hunion⟩

end Lemma2_4

section Theorem1_2

private lemma eq_halves_of_balanced_mul_le {P Q n : ℕ} (hn : 1 < n) (hPQ : P + Q = n)
    (hle : (2 ^ (n / 2) - 1) * (2 ^ ((n + 1) / 2) - 1) ≤ (2 ^ P - 1) * (2 ^ Q - 1)) :
    (P = n / 2 ∧ Q = (n + 1) / 2) ∨ (P = (n + 1) / 2 ∧ Q = n / 2) := by
  by_contra hnot
  have h1P : 1 ≤ 2 ^ P := Nat.one_le_two_pow
  have h1Q : 1 ≤ 2 ^ Q := Nat.one_le_two_pow
  have h1L : 1 ≤ 2 ^ (n / 2) := Nat.one_le_two_pow
  have h1R : 1 ≤ 2 ^ ((n + 1) / 2) := Nat.one_le_two_pow
  have hpow : 2 ^ P * 2 ^ Q = 2 ^ (n / 2) * 2 ^ ((n + 1) / 2) := by
    rw [← pow_add, ← pow_add, hPQ]
    congr 1
    omega
  have hsum : 2 ^ P + 2 ^ Q ≤ 2 ^ (n / 2) + 2 ^ ((n + 1) / 2) := by
    zify [h1P, h1Q, h1L, h1R] at hpow hle ⊢
    linarith
  have hsum_gt : ∀ A B : ℕ, A ≤ B → A + B = n → ¬ (A = n / 2 ∧ B = (n + 1) / 2) →
      2 ^ (n / 2) + 2 ^ ((n + 1) / 2) < 2 ^ A + 2 ^ B := by
    intro A B hAB hAB_sum hAB_ne
    have hA_pos : 0 < 2 ^ A := Nat.two_pow_pos A
    rcases Nat.even_or_odd n with ⟨d, hd_eq⟩ | ⟨d, hd_eq⟩
    · have hn2 : n = 2 * d := by omega
      subst hn2
      have hB_ge : d + 1 ≤ B := by omega
      have hpow_d1 : 2 ^ (d + 1) ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB_ge
      have h2d : 2 ^ ((2 * d) / 2) + 2 ^ ((2 * d + 1) / 2) = 2 ^ (d + 1) := by
        rw [show (2 * d) / 2 = d by omega, show (2 * d + 1) / 2 = d by omega, pow_succ]
        omega
      omega
    · subst hd_eq
      have hB_ge : d + 2 ≤ B := by omega
      have hpow_d2 : 2 ^ (d + 2) ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB_ge
      have hpow_eq1 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ, mul_comm]
      have hpow_eq2 : 2 ^ (d + 2) = 4 * 2 ^ d := by rw [pow_succ, hpow_eq1]; omega
      have h2d1 : (2 * d + 1) / 2 = d := by omega
      have h2d2 : (2 * d + 1 + 1) / 2 = d + 1 := by omega
      rw [h2d1, h2d2]
      omega
  rcases le_total P Q with hPQ_le | hQP_le
  · have hlt := hsum_gt P Q hPQ_le hPQ (fun h1 ↦ hnot (Or.inl h1))
    omega
  · have hlt := hsum_gt Q P hQP_le (by omega) (fun ⟨hQ, hP⟩ ↦ hnot (Or.inr ⟨hP, hQ⟩))
    omega

/-- **Theorem 1.2 (`\label{pan1-6}`, structural characterization)**: For $n > 1$, every
Cross-Sperner pair $(\mathcal{F}, \mathcal{G})$ on $[n]$ with $|\mathcal{I}(\mathcal{F},
\mathcal{G})| = m(n)$ is a Cross-Sperner pair of type $(X, Y)$ for some $X, Y \subseteq [n]$
with $\{\lvert X\rvert, \lvert Y\rvert\} = \{\lfloor n/2 \rfloor, \lceil n/2 \rceil\}$. -/
theorem isOfType_of_card_interFamily_eq_maxInterCard {n : ℕ} (hn : 1 < n)
    {ℱ 𝒢 : Finset (Finset ℕ)} (h : IsCrossSpernerPair n ℱ 𝒢)
    (hmax : #(interFamily ℱ 𝒢) = maxInterCard n) :
    ∃ X Y : Finset ℕ, IsOfType n X Y ℱ 𝒢 ∧
      ((#X = n / 2 ∧ #Y = (n + 1) / 2) ∨ (#X = (n + 1) / 2 ∧ #Y = n / 2)) := by
  have hlb : (2 ^ (n / 2) - 1) * (2 ^ ((n + 1) / 2) - 1) ≤ #(interFamily ℱ 𝒢) :=
    hmax ▸ balanced_mul_le_maxInterCard n
  have hpos : 0 < (2 ^ (n / 2) - 1) * (2 ^ ((n + 1) / 2) - 1) := by
    have h2a : 2 ^ 1 ≤ 2 ^ (n / 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2b : 2 ^ 1 ≤ 2 ^ ((n + 1) / 2) := Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.mul_pos (by omega) (by omega)
  have hℱne : ℱ.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    rw [interFamily_empty_left, card_empty] at hlb
    omega
  have h𝒢ne : 𝒢.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    rw [interFamily_empty_right, card_empty] at hlb
    omega
  obtain ⟨hdisj, hunion⟩ := familyInter_disjoint_and_union_eq hn h hmax
  obtain ⟨hXne, hYne⟩ := familyInter_nonempty_of_card_interFamily_eq_maxInterCard hn h hmax
  set X := familyInter n ℱ
  set Y := familyInter n 𝒢
  obtain ⟨hℱ_subR, h𝒢_subL⟩ := subset_typeRight_typeLeft_of_familyInter h hℱne h𝒢ne hunion
  have hℱsub : ℱ ⊆ typeLeft Y X := by rwa [← typeRight_eq_typeLeft]
  have h𝒢sub : 𝒢 ⊆ typeRight Y X := by rwa [typeRight_eq_typeLeft]
  have htypeYX : IsOfType n Y X (typeLeft Y X) (typeRight Y X) :=
    isOfType_iff.2 ⟨union_comm X Y ▸ hunion, hdisj.symm, rfl, rfl⟩
  have hle_max : #(interFamily (typeLeft Y X) (typeRight Y X)) ≤ maxInterCard n :=
    le_maxInterCard (isCrossSpernerPair_of_isOfType htypeYX)
  have hcard_full : #(interFamily (typeLeft Y X) (typeRight Y X)) =
      #(typeLeft Y X) * #(typeRight Y X) := by
    rw [card_interFamily_of_isOfType htypeYX, card_typeLeft hdisj.symm, card_typeRight hdisj.symm]
  have hL_pos : 0 < #(typeLeft Y X) := by
    rw [card_typeLeft hdisj.symm]
    have h1 : 1 ≤ #Y := card_pos.2 hYne
    have h2 : 2 ^ 1 ≤ 2 ^ #Y := Nat.pow_le_pow_right (by omega) h1
    omega
  have hR_pos : 0 < #(typeRight Y X) := by
    rw [card_typeRight hdisj.symm]
    have h1 : 1 ≤ #X := card_pos.2 hXne
    have h2 : 2 ^ 1 ≤ 2 ^ #X := Nat.pow_le_pow_right (by omega) h1
    omega
  have hmul_le : #(typeLeft Y X) * #(typeRight Y X) ≤ #ℱ * #𝒢 :=
    calc
      #(typeLeft Y X) * #(typeRight Y X) = #(interFamily (typeLeft Y X) (typeRight Y X)) :=
        hcard_full.symm
      _ ≤ #(interFamily ℱ 𝒢) := hmax ▸ hle_max
      _ ≤ #ℱ * #𝒢 := card_interFamily_le_mul ℱ 𝒢
  have hℱ_eq : ℱ = typeLeft Y X := by
    apply eq_of_subset_of_card_le hℱsub
    by_contra hlt
    have hℱlt : #ℱ < #(typeLeft Y X) := Nat.lt_of_not_le hlt
    have h𝒢le : #𝒢 ≤ #(typeRight Y X) := card_le_card h𝒢sub
    have hprod_lt : #ℱ * #𝒢 < #(typeLeft Y X) * #(typeRight Y X) :=
      lt_of_le_of_lt (Nat.mul_le_mul_left #ℱ h𝒢le) (Nat.mul_lt_mul_of_pos_right hℱlt hR_pos)
    omega
  have h𝒢_eq : 𝒢 = typeRight Y X := by
    apply eq_of_subset_of_card_le h𝒢sub
    by_contra hlt
    have h𝒢lt : #𝒢 < #(typeRight Y X) := Nat.lt_of_not_le hlt
    have hℱle : #ℱ ≤ #(typeLeft Y X) := card_le_card hℱsub
    have hprod_lt : #ℱ * #𝒢 < #(typeLeft Y X) * #(typeRight Y X) :=
      lt_of_le_of_lt (Nat.mul_le_mul_right #𝒢 hℱle) (Nat.mul_lt_mul_of_pos_left h𝒢lt hL_pos)
    omega
  have htype : IsOfType n Y X ℱ 𝒢 := by
    rw [hℱ_eq, h𝒢_eq]
    exact htypeYX
  have hsum_eq : #Y + #X = n := by
    rw [← card_union_of_disjoint hdisj.symm, union_comm Y X, hunion, card_groundSet]
  have hprod_ge : (2 ^ (n / 2) - 1) * (2 ^ ((n + 1) / 2) - 1) ≤ (2 ^ #Y - 1) * (2 ^ #X - 1) := by
    rw [← card_interFamily_of_isOfType htype]
    exact hlb
  exact ⟨Y, X, htype, eq_halves_of_balanced_mul_le hn hsum_eq hprod_ge⟩

/-- **Theorem 1.2 (`\label{pan1-6}`, ordered-size form up to swapping $(\mathcal{F},
\mathcal{G})$)**: for $n > 1$, every extremal Cross-Sperner pair $(\mathcal{F}, \mathcal{G})$ on
$[n]$ satisfies either `IsOfType n X Y ℱ 𝒢` or `IsOfType n X Y 𝒢 ℱ` for some $X, Y \subseteq [n]$
with $\lvert X\rvert = \lfloor n/2 \rfloor$ and $\lvert Y\rvert = \lceil n/2 \rceil$. -/
theorem isOfType_ordered_or_symm_of_card_interFamily_eq_maxInterCard {n : ℕ} (hn : 1 < n)
    {ℱ 𝒢 : Finset (Finset ℕ)} (h : IsCrossSpernerPair n ℱ 𝒢)
    (hmax : #(interFamily ℱ 𝒢) = maxInterCard n) :
    ∃ X Y : Finset ℕ, #X = n / 2 ∧ #Y = (n + 1) / 2 ∧
      (IsOfType n X Y ℱ 𝒢 ∨ IsOfType n X Y 𝒢 ℱ) := by
  obtain ⟨X, Y, htype, hsizes⟩ := isOfType_of_card_interFamily_eq_maxInterCard hn h hmax
  rcases hsizes with ⟨hX, hY⟩ | ⟨hX, hY⟩
  · exact ⟨X, Y, hX, hY, Or.inl htype⟩
  · exact ⟨Y, X, hY, hX, Or.inr htype.symm⟩

/-- **Theorem 1.2 (`\label{pan1-6}`, exact formula for $m(n)$)**:
$m(n) = 2^n - 2^{\lfloor n/2 \rfloor} - 2^{\lceil n/2 \rceil} + 1$ for all $n > 1$. -/
theorem maxInterCard_eq_of_one_lt {n : ℕ} (hn : 1 < n) :
    maxInterCard n = 2 ^ n - 2 ^ (n / 2) - 2 ^ ((n + 1) / 2) + 1 := by
  obtain ⟨ℱ, 𝒢, h, hmax⟩ := exists_isCrossSpernerPair_card_eq_maxInterCard n
  obtain ⟨X, Y, htype, hsizes⟩ := isOfType_of_card_interFamily_eq_maxInterCard hn h hmax
  have hXne : X.Nonempty := card_pos.1 (by rcases hsizes with ⟨hX, _⟩ | ⟨hX, _⟩ <;> omega)
  have hYne : Y.Nonempty := card_pos.1 (by rcases hsizes with ⟨_, hY⟩ | ⟨_, hY⟩ <;> omega)
  rw [← hmax, card_interFamily_of_isOfType_eq_sub htype hXne hYne]
  rcases hsizes with ⟨hX, hY⟩ | ⟨hX, hY⟩
  · rw [hX, hY]
  · rw [hX, hY, Nat.sub_right_comm]

/-- **Question 1.1 (`\label{pan1-1}`, Problem 5.6 of Frankl–Wang)**:
for $n = 2d + 1$ with $d \ge 1$, $m(2d + 1) = 2^{2d + 1} - 2^{d + 1} - 2^d + 1$. -/
theorem maxInterCard_odd_eq {d : ℕ} (hd : 1 ≤ d) :
    maxInterCard (2 * d + 1) = 2 ^ (2 * d + 1) - 2 ^ (d + 1) - 2 ^ d + 1 := by
  rw [maxInterCard_eq_of_one_lt (by omega)]
  rw [show (2 * d + 1) / 2 = d by omega, show (2 * d + 1 + 1) / 2 = d + 1 by omega,
    Nat.sub_right_comm]

/-- Integer form of Question 1.1 holding for all $d \in \mathbb{N}$
(including $d = 0$, where $m(1) = 0 = 2^1 - 2^1 - 2^0 + 1$ in $\mathbb{Z}$). -/
theorem maxInterCard_odd_int_eq (d : ℕ) :
    (maxInterCard (2 * d + 1) : ℤ) = 2 ^ (2 * d + 1) - 2 ^ (d + 1) - 2 ^ d + 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [maxInterCard_one]
  · have hnat := maxInterCard_odd_eq hd
    have hpow : 2 ^ (d + 1) + 2 ^ d ≤ 2 ^ (2 * d + 1) := by
      have h1 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ, mul_comm]
      have h2 : 2 ^ (2 * d + 1) = 2 * (2 ^ d * 2 ^ d) := by
        rw [pow_succ, two_mul, pow_add, mul_comm _ 2]
      have h3 : 2 ≤ 2 ^ d := by
        calc
          2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd
      nlinarith
    have hsub1 : 2 ^ (d + 1) ≤ 2 ^ (2 * d + 1) := le_trans (Nat.le_add_right _ _) hpow
    have hsub2 : 2 ^ d ≤ 2 ^ (2 * d + 1) - 2 ^ (d + 1) := Nat.le_sub_of_add_le' hpow
    zify [hsub1, hsub2] at hnat
    exact_mod_cast hnat

end Theorem1_2

section NonVacuity

private lemma nonvacuity_witness_of_disjoint_union {n : ℕ} (hn : 1 < n)
    {X Y : Finset ℕ} (hU : X ∪ Y = groundSet n) (hD : Disjoint X Y)
    (hX : #X = n / 2) (hY : #Y = (n + 1) / 2) :
    let ℱ := typeLeft X Y
    let 𝒢 := typeRight X Y
    IsCrossSpernerPair n ℱ 𝒢 ∧
      #(interFamily ℱ 𝒢) = maxInterCard n ∧
      (ℱ ∩ (groundSet n).powersetCard (n - 1)).Nonempty ∧
      (𝒢 ∩ (groundSet n).powersetCard (n - 1)).Nonempty ∧
      (familyInter n ℱ).Nonempty ∧
      (familyInter n 𝒢).Nonempty ∧
      Disjoint (familyInter n ℱ) (familyInter n 𝒢) ∧
      familyInter n ℱ ∪ familyInter n 𝒢 = groundSet n := by
  intro ℱ 𝒢
  have htype : IsOfType n X Y ℱ 𝒢 := isOfType_iff.2 ⟨hU, hD, rfl, rfl⟩
  have hpair := isCrossSpernerPair_of_isOfType htype
  have hXne : X.Nonempty := card_pos.1 (by omega)
  have hYne : Y.Nonempty := card_pos.1 (by omega)
  have hcard : #(interFamily ℱ 𝒢) = maxInterCard n := by
    rw [card_interFamily_of_isOfType_eq_sub htype hXne hYne, hX, hY, maxInterCard_eq_of_one_lt hn]
  obtain ⟨hL21_1, hL21_2⟩ :=
    exists_card_eq_sub_one_of_card_interFamily_eq_maxInterCard hn hpair hcard
  obtain ⟨hC22_1, hC22_2⟩ :=
    familyInter_nonempty_of_card_interFamily_eq_maxInterCard hn hpair hcard
  obtain ⟨hL24_1, hL24_2⟩ := familyInter_disjoint_and_union_eq hn hpair hcard
  exact ⟨hpair, hcard, hL21_1, hL21_2, hC22_1, hC22_2, hL24_1, hL24_2⟩

/-- Joint non-vacuity witness at $n = 2$ ($m(2) = 1$, $X = \{1\}$, $Y = \{2\}$). -/
theorem nonvacuity_n2 :
    let X : Finset ℕ := {1}
    let Y : Finset ℕ := {2}
    let ℱ := typeLeft X Y
    let 𝒢 := typeRight X Y
    IsCrossSpernerPair 2 ℱ 𝒢 ∧ #(interFamily ℱ 𝒢) = maxInterCard 2 ∧ maxInterCard 2 = 1 ∧
      Disjoint (familyInter 2 ℱ) (familyInter 2 𝒢) ∧
      familyInter 2 ℱ ∪ familyInter 2 𝒢 = groundSet 2 := by
  have hU : ({1} : Finset ℕ) ∪ {2} = groundSet 2 := by
    ext x
    simp only [mem_union, mem_singleton, mem_groundSet]
    omega
  have h := nonvacuity_witness_of_disjoint_union (n := 2) (by decide)
    (X := {1}) (Y := {2}) hU (by decide) (by decide) (by decide)
  refine ⟨h.1, h.2.1, ?_, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
  rw [maxInterCard_eq_of_one_lt (by decide)]
  decide

/-- Joint non-vacuity witness at $n = 3$ ($m(3) = 3$, $X = \{1\}$, $Y = \{2, 3\}$). -/
theorem nonvacuity_n3 :
    let X : Finset ℕ := {1}
    let Y : Finset ℕ := {2, 3}
    let ℱ := typeLeft X Y
    let 𝒢 := typeRight X Y
    IsCrossSpernerPair 3 ℱ 𝒢 ∧ #(interFamily ℱ 𝒢) = maxInterCard 3 ∧ maxInterCard 3 = 3 ∧
      (ℱ ∩ (groundSet 3).powersetCard 2).Nonempty ∧
      (𝒢 ∩ (groundSet 3).powersetCard 2).Nonempty ∧
      (familyInter 3 ℱ).Nonempty ∧ (familyInter 3 𝒢).Nonempty ∧
      Disjoint (familyInter 3 ℱ) (familyInter 3 𝒢) ∧
      familyInter 3 ℱ ∪ familyInter 3 𝒢 = groundSet 3 := by
  have hU : ({1} : Finset ℕ) ∪ {2, 3} = groundSet 3 := by
    ext x
    simp only [mem_union, mem_singleton, mem_insert, mem_groundSet]
    omega
  have h := nonvacuity_witness_of_disjoint_union (n := 3) (by decide)
    (X := {1}) (Y := {2, 3}) hU (by decide) (by decide) (by decide)
  refine ⟨h.1, h.2.1, ?_, h.2.2⟩
  rw [maxInterCard_odd_eq (d := 1) (by decide)]
  decide

/-- Joint non-vacuity witness at $n = 4$ ($m(4) = 9$, $X = \{1, 2\}$, $Y = \{3, 4\}$). -/
theorem nonvacuity_n4 :
    let X : Finset ℕ := {1, 2}
    let Y : Finset ℕ := {3, 4}
    let ℱ := typeLeft X Y
    let 𝒢 := typeRight X Y
    IsCrossSpernerPair 4 ℱ 𝒢 ∧ #(interFamily ℱ 𝒢) = maxInterCard 4 ∧ maxInterCard 4 = 9 ∧
      Disjoint (familyInter 4 ℱ) (familyInter 4 𝒢) ∧
      familyInter 4 ℱ ∪ familyInter 4 𝒢 = groundSet 4 := by
  have hU : ({1, 2} : Finset ℕ) ∪ {3, 4} = groundSet 4 := by
    ext x
    simp only [mem_union, mem_singleton, mem_insert, mem_groundSet]
    omega
  have h := nonvacuity_witness_of_disjoint_union (n := 4) (by decide)
    (X := {1, 2}) (Y := {3, 4}) hU (by decide) (by decide) (by decide)
  refine ⟨h.1, h.2.1, ?_, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
  rw [maxInterCard_eq_of_one_lt (by decide)]
  decide

/-- Joint non-vacuity witness at $n = 5$ ($m(5) = 21$, $X = \{1, 2\}$, $Y = \{3, 4, 5\}$). -/
theorem nonvacuity_n5 :
    let X : Finset ℕ := {1, 2}
    let Y : Finset ℕ := {3, 4, 5}
    let ℱ := typeLeft X Y
    let 𝒢 := typeRight X Y
    IsCrossSpernerPair 5 ℱ 𝒢 ∧ #(interFamily ℱ 𝒢) = maxInterCard 5 ∧ maxInterCard 5 = 21 ∧
      Disjoint (familyInter 5 ℱ) (familyInter 5 𝒢) ∧
      familyInter 5 ℱ ∪ familyInter 5 𝒢 = groundSet 5 := by
  have hU : ({1, 2} : Finset ℕ) ∪ {3, 4, 5} = groundSet 5 := by
    ext x
    simp only [mem_union, mem_singleton, mem_insert, mem_groundSet]
    omega
  have h := nonvacuity_witness_of_disjoint_union (n := 5) (by decide)
    (X := {1, 2}) (Y := {3, 4, 5}) hU (by decide) (by decide) (by decide)
  refine ⟨h.1, h.2.1, ?_, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
  rw [maxInterCard_odd_eq (d := 2) (by decide)]
  decide

end NonVacuity

end Papers.arxiv_2307_03531
