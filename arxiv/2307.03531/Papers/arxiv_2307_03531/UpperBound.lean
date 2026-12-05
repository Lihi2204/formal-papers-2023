module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junyao Pan, "A Note On The Cross-Sperner
   Families", arXiv:2307.03531, https://arxiv.org/abs/2307.03531. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03531.OddCoatom

import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify

/-!
# Extremal Upper Bounds, $(n - 1)$-Subsets, and Nonempty Common Intersections

This module establishes the structural properties of Cross-Sperner pairs $(\mathcal{F},
\mathcal{G})$ on $[n]$ ($n \ge 2$) meeting the balanced product lower bound
$(2^{\lfloor n/2 \rfloor} - 1)(2^{\lceil n/2 \rceil} - 1) \le |\mathcal{I}(\mathcal{F},
\mathcal{G})|$: their upward closures intersect solely at $[n]$, both families contain an
$(n - 1)$-subset of $[n]$ when $|\mathcal{I}(\mathcal{F}, \mathcal{G})| = m(n)$, and both common
intersections $\bigcap_{A \in \mathcal{F}} A$ and $\bigcap_{B \in \mathcal{G}} B$ are nonempty.

## Main declarations

* `Papers.arxiv_2307_03531.inter_upSet_card_eq_one_of_balanced_le`: every Cross-Sperner pair
  with $|\mathcal{I}(\mathcal{F}, \mathcal{G})| \ge (2^{\lfloor n/2 \rfloor} - 1)
  (2^{\lceil n/2 \rceil} - 1)$ satisfies $|\mathcal{U}(\mathcal{F}) \cap \mathcal{U}(\mathcal{G})|
  = 1$.
* `Papers.arxiv_2307_03531.no_coatom_bound`: excluding all $(n - 1)$-subsets from $\mathcal{F}$
  forces $|\mathcal{I}(\mathcal{F}, \mathcal{G})| < (2^{\lfloor n/2 \rfloor} - 1)
  (2^{\lceil n/2 \rceil} - 1)$.
* `Papers.arxiv_2307_03531.exists_card_eq_sub_one_of_card_interFamily_eq_maxInterCard`:
  Lemma 2.1.
* `Papers.arxiv_2307_03531.familyInter_nonempty_of_card_interFamily_eq_maxInterCard`:
  Corollary 2.2.

## Source correspondence

* Section 2, Lemma 2.1 (`main.tex`, lines 177–180) ->
  `exists_card_eq_sub_one_of_card_interFamily_eq_maxInterCard`.
* Section 2, Corollary 2.2 (`main.tex`, lines 184–187) ->
  `familyInter_nonempty_of_card_interFamily_eq_maxInterCard`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2307_03531/Errata.lean` regarding the
missing $n > 1$ guard on Lemma 2.1 and Corollary 2.2 (`main.tex`, lines 177–187) and the
intermediate bound $|\mathcal{I}(\mathcal{F}, \mathcal{G})| \le 2^{n-3}$ in the proof of Lemma 2.1
(`main.tex`, line 180), which fails at $n = 4$.
-/

public section

open Finset

namespace Papers.arxiv_2307_03531

/-- For $n \ge 2$, any Cross-Sperner pair $(\mathcal{F}, \mathcal{G})$ on $[n]$ satisfying
$(2^{\lfloor n/2 \rfloor} - 1)(2^{\lceil n/2 \rceil} - 1) \le
|\mathcal{I}(\mathcal{F}, \mathcal{G})|$ has $|\mathcal{U}(\mathcal{F}) \cap
\mathcal{U}(\mathcal{G})| = 1$. -/
theorem inter_upSet_card_eq_one_of_balanced_le {n : ℕ} (hn : 2 ≤ n)
    {ℱ 𝒢 : Finset (Finset ℕ)} (h : IsCrossSpernerPair n ℱ 𝒢)
    (hge : (2 ^ (n / 2) - 1) * (2 ^ ((n + 1) / 2) - 1) ≤ #(interFamily ℱ 𝒢)) :
    #(upSet n ℱ ∩ upSet n 𝒢) = 1 := by
  have hpos : 0 < (2 ^ (n / 2) - 1) * (2 ^ ((n + 1) / 2) - 1) := by
    have h2a : 2 ^ 1 ≤ 2 ^ (n / 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2b : 2 ^ 1 ≤ 2 ^ ((n + 1) / 2) := Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.mul_pos (by omega) (by omega)
  have hℱne : ℱ.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    rw [interFamily_empty_left, card_empty] at hge
    omega
  have h𝒢ne : 𝒢.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    rw [interFamily_empty_right, card_empty] at hge
    omega
  obtain ⟨hc1, hmul, hsum⟩ := partition_upSet_bounds h hℱne h𝒢ne
  set a := #(upSet n ℱ \ upSet n 𝒢)
  set b := #(upSet n 𝒢 \ upSet n ℱ)
  set c := #(upSet n ℱ ∩ upSet n 𝒢)
  by_contra hne
  have hc2 : 2 ≤ c := by omega
  rcases Nat.even_or_odd n with ⟨d, hd_eq⟩ | ⟨d, hd_eq⟩
  · have hn2 : n = 2 * d := by omega
    subst hn2
    have hd : 1 ≤ d := by omega
    have h2d : 2 ≤ 2 ^ d := calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd
    have hd1_div : (2 * d) / 2 = d := by omega
    have hd2_div : (2 * d + 1) / 2 = d := by omega
    rw [hd1_div, hd2_div] at hge
    have hpow2 : 2 ^ (2 * d) = 2 ^ d * 2 ^ d := by rw [two_mul, pow_add]
    by_cases hab : a + b ≤ 2 ^ d + 2 ^ d - 3
    · have h4 : 4 * (a * b) ≤ (a + b) * (a + b) := by
        zify
        nlinarith [sq_nonneg ((a : ℤ) - b)]
      have hsq : (a + b) * (a + b) ≤ (2 ^ d + 2 ^ d - 3) * (2 ^ d + 2 ^ d - 3) :=
        Nat.mul_le_mul hab hab
      have h3 : 3 ≤ 2 ^ d + 2 ^ d := by omega
      have htarget : (2 ^ d + 2 ^ d - 3) * (2 ^ d + 2 ^ d - 3) <
          4 * ((2 ^ d - 1) * (2 ^ d - 1)) := by
        zify [Nat.one_le_two_pow, h2d, h3]
        nlinarith
      omega
    · have hle_sub : #(interFamily ℱ 𝒢) ≤ 2 ^ (2 * d) - 2 * 2 ^ d := by omega
      have h2d2 : 2 * 2 ^ d ≤ 2 ^ d * 2 ^ d := by nlinarith
      have hsub_lt : 2 ^ (2 * d) - 2 * 2 ^ d < (2 ^ d - 1) * (2 ^ d - 1) := by
        rw [hpow2]
        zify [Nat.one_le_two_pow, h2d, h2d2]
        nlinarith
      omega
  · subst hd_eq
    have hd : 1 ≤ d := by omega
    have hd1_div : (2 * d + 1) / 2 = d := by omega
    have hd2_div : (2 * d + 1 + 1) / 2 = d + 1 := by omega
    rw [hd1_div, hd2_div] at hge
    exact odd_c_ge_two_absurd hd h hℱne h𝒢ne hge hc2

/-- For $n \ge 2$, if a Cross-Sperner pair $(\mathcal{F}, \mathcal{G})$ on $[n]$ contains no
$(n - 1)$-subset of $[n]$ in $\mathcal{F}$, then $|\mathcal{I}(\mathcal{F}, \mathcal{G})| <
(2^{\lfloor n/2 \rfloor} - 1)(2^{\lceil n/2 \rceil} - 1)$. -/
theorem no_coatom_bound (n : ℕ) (hn : 2 ≤ n) {ℱ 𝒢 : Finset (Finset ℕ)}
    (h : IsCrossSpernerPair n ℱ 𝒢)
    (hno : ℱ ∩ (groundSet n).powersetCard (n - 1) = ∅) :
    #(interFamily ℱ 𝒢) < (2 ^ (n / 2) - 1) * (2 ^ ((n + 1) / 2) - 1) := by
  by_contra hnot
  have hge : (2 ^ (n / 2) - 1) * (2 ^ ((n + 1) / 2) - 1) ≤ #(interFamily ℱ 𝒢) :=
    Nat.not_lt.1 hnot
  have hpos : 0 < (2 ^ (n / 2) - 1) * (2 ^ ((n + 1) / 2) - 1) := by
    have h2a : 2 ^ 1 ≤ 2 ^ (n / 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2b : 2 ^ 1 ≤ 2 ^ ((n + 1) / 2) := Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.mul_pos (by omega) (by omega)
  have hℱne : ℱ.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    rw [interFamily_empty_left, card_empty] at hge
    omega
  have h𝒢ne : 𝒢.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    rw [interFamily_empty_right, card_empty] at hge
    omega
  have hc1 := inter_upSet_card_eq_one_of_balanced_le hn h hge
  exact no_coatom_of_inter_upSet_eq_one h hℱne h𝒢ne hge hc1 hno

/-- **Lemma 2.1**: If $(\mathcal{F}, \mathcal{G})$ is a Cross-Sperner pair of
$[n]$ ($n > 1$) attaining $|\mathcal{I}(\mathcal{F}, \mathcal{G})| = m(n)$, then
$\mathcal{F} \cap \binom{[n]}{n-1} \neq \emptyset$ and
$\mathcal{G} \cap \binom{[n]}{n-1} \neq \emptyset$. -/
theorem exists_card_eq_sub_one_of_card_interFamily_eq_maxInterCard {n : ℕ} (hn : 1 < n)
    {ℱ 𝒢 : Finset (Finset ℕ)} (h : IsCrossSpernerPair n ℱ 𝒢)
    (hmax : #(interFamily ℱ 𝒢) = maxInterCard n) :
    (ℱ ∩ (groundSet n).powersetCard (n - 1)).Nonempty ∧
      (𝒢 ∩ (groundSet n).powersetCard (n - 1)).Nonempty := by
  have hlb : (2 ^ (n / 2) - 1) * (2 ^ ((n + 1) / 2) - 1) ≤ #(interFamily ℱ 𝒢) :=
    hmax ▸ balanced_mul_le_maxInterCard n
  have hleft : (ℱ ∩ (groundSet n).powersetCard (n - 1)).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hno
    have hlt := no_coatom_bound n (by omega) h hno
    omega
  have hright : (𝒢 ∩ (groundSet n).powersetCard (n - 1)).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hno
    have hmax' : #(interFamily 𝒢 ℱ) = maxInterCard n := by
      rw [interFamily_comm]
      exact hmax
    have hlt := no_coatom_bound n (by omega) h.symm hno
    omega
  exact ⟨hleft, hright⟩

/-- **Corollary 2.2**: If $(\mathcal{F}, \mathcal{G})$ is a Cross-Sperner
pair of $[n]$ ($n > 1$) attaining $|\mathcal{I}(\mathcal{F}, \mathcal{G})| = m(n)$, then both
$\bigcap_{A \in \mathcal{F}} A$ and $\bigcap_{B \in \mathcal{G}} B$ are nonempty. -/
theorem familyInter_nonempty_of_card_interFamily_eq_maxInterCard {n : ℕ} (hn : 1 < n)
    {ℱ 𝒢 : Finset (Finset ℕ)} (h : IsCrossSpernerPair n ℱ 𝒢)
    (hmax : #(interFamily ℱ 𝒢) = maxInterCard n) :
    (familyInter n ℱ).Nonempty ∧ (familyInter n 𝒢).Nonempty := by
  obtain ⟨hℱn, h𝒢n, hcs⟩ := isCrossSpernerPair_iff.1 h
  obtain ⟨⟨A₀, hA₀⟩, ⟨B₀, hB₀⟩⟩ :=
    exists_card_eq_sub_one_of_card_interFamily_eq_maxInterCard hn h hmax
  obtain ⟨hA₀ℱ, hA₀pc⟩ := mem_inter.1 hA₀
  obtain ⟨hB₀𝒢, hB₀pc⟩ := mem_inter.1 hB₀
  obtain ⟨hA₀sub, hA₀card⟩ := mem_powersetCard.1 hA₀pc
  obtain ⟨hB₀sub, hB₀card⟩ := mem_powersetCard.1 hB₀pc
  have hdiffB : 0 < #(groundSet n \ B₀) := by
    rw [card_sdiff_of_subset hB₀sub, card_groundSet]
    omega
  have hdiffA : 0 < #(groundSet n \ A₀) := by
    rw [card_sdiff_of_subset hA₀sub, card_groundSet]
    omega
  obtain ⟨i, hi⟩ := card_pos.1 hdiffB
  obtain ⟨j, hj⟩ := card_pos.1 hdiffA
  obtain ⟨hig, hiB₀⟩ := mem_sdiff.1 hi
  obtain ⟨hjg, hjA₀⟩ := mem_sdiff.1 hj
  have hi_inter : i ∈ familyInter n ℱ := by
    refine mem_familyInter.2 ⟨hig, fun A hA ↦ ?_⟩
    by_contra hiA
    have hsub : A ⊆ B₀ := by
      intro z hz
      have hzg : z ∈ groundSet n := mem_powerset.1 (hℱn hA) hz
      have hzne : z ≠ i := fun hzi ↦ hiA (hzi ▸ hz)
      have hz_erase : z ∈ (groundSet n).erase i := mem_erase.2 ⟨hzne, hzg⟩
      have her_eq : B₀ = (groundSet n).erase i :=
        eq_of_subset_of_card_le (subset_erase.2 ⟨hB₀sub, hiB₀⟩) (by simp [hig, hB₀card])
      rwa [her_eq]
    exact (isCrossSperner_iff.1 hcs A hA B₀ hB₀𝒢).1 hsub
  have hj_inter : j ∈ familyInter n 𝒢 := by
    refine mem_familyInter.2 ⟨hjg, fun B hB ↦ ?_⟩
    by_contra hjB
    have hsub : B ⊆ A₀ := by
      intro z hz
      have hzg : z ∈ groundSet n := mem_powerset.1 (h𝒢n hB) hz
      have hzne : z ≠ j := fun hzj ↦ hjB (hzj ▸ hz)
      have hz_erase : z ∈ (groundSet n).erase j := mem_erase.2 ⟨hzne, hzg⟩
      have her_eq : A₀ = (groundSet n).erase j :=
        eq_of_subset_of_card_le (subset_erase.2 ⟨hA₀sub, hjA₀⟩) (by simp [hjg, hA₀card])
      rwa [her_eq]
    exact (isCrossSperner_iff.1 hcs A₀ hA₀ℱ B hB).2 hsub
  exact ⟨⟨i, hi_inter⟩, ⟨j, hj_inter⟩⟩

end Papers.arxiv_2307_03531
