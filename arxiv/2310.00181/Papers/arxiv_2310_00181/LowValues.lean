module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iulia Cătălina Pleşca, Marius Tărnăuceanu,
   "Finite groups with integer harmonic mean of element orders", arXiv:2310.00181,
   https://arxiv.org/abs/2310.00181, DOI: https://doi.org/10.1142/s0219498825500835. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00181.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import PaperLib.GroupTheory.PGroup.MaximalClassTwo
import PaperLib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Positivity
import TauCeti.GroupTheory.ExponentPrime
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Low Values of the Harmonic Mean of Element Orders

Classification of finite groups with $h_m(G) = 1$, $h_m(G) = 2$, and $h_m(G) \le 2$, together with
the sharp minimum $h_m(G) \ge 4/3$ on nontrivial finite groups, for Pleşca and Tărnăuceanu,
*Finite groups with integer harmonic mean of element orders* (`arXiv:2310.00181`).

All results are proved under standard Lean axioms without invoking the refuted literal form of
Lemma 2.3, using instead the exact cyclic-subgroup-order decomposition of
$|G|/2 - m(G)$.

## Main declarations

* `Papers.arxiv_2310_00181.harmonicMean_eq_one_iff`: $h_m(G) = 1$ iff $G$ is trivial.
* `Papers.arxiv_2310_00181.harmonicMean_dihedralGroup_four`: $h_m(D_8) = 2$.
* `Papers.arxiv_2310_00181.natCard_le_natCard_cyclicSubgroups_add_one_of_harmonicMean_le_two`:
  every finite group with $h_m(G) \le 2$ satisfies $|G| \le |C(G)| + 1$.
* `Papers.arxiv_2310_00181.harmonicMean_elemAbelian_two`:
  $h_m(C_2^n) = 2^{n+1} / (2^n + 1)$.
* `Papers.arxiv_2310_00181.harmonicMean_eq_two_iff`:
  $h_m(G) = 2$ iff $G \cong C_4$ or $G \cong D_8$.
* `Papers.arxiv_2310_00181.harmonicMean_le_two_iff_of_nontrivial`,
  `Papers.arxiv_2310_00181.harmonicMean_le_two_iff`:
  classification of finite (nontrivial) groups with $h_m(G) \le 2$ as
  $C_2^n$, $C_3$, $S_3$, $C_4$, and $D_8$.
* `Papers.arxiv_2310_00181.four_thirds_le_harmonicMean`,
  `Papers.arxiv_2310_00181.harmonicMean_eq_four_thirds_iff`:
  sharp lower bound $h_m(G) \ge 4/3$ for nontrivial finite groups, with equality iff
  $G \cong C_2$.

## Source correspondence

* Section 2 (`main.tex:294`): `harmonicMean_eq_one_iff`.
* Section 2 (`main.tex:296`): `harmonicMean_dihedralGroup_four`.
* Section 2, equation `\eqref{eq:2}` (`main.tex:306-308`):
  `natCard_le_natCard_cyclicSubgroups_add_one_of_harmonicMean_le_two`.
* Section 2, Theorem 2.7 (`\label{th:2.5}`, `main.tex:298-334`): `harmonicMean_eq_two_iff`.
* Section 2, Theorem 2.8 (`main.tex:336-376`): `harmonicMean_elemAbelian_two`,
  `harmonicMean_le_two_iff_of_nontrivial`, `harmonicMean_le_two_iff`,
  `four_thirds_le_harmonicMean`, `harmonicMean_eq_four_thirds_iff`.
-/

public section

namespace Papers.arxiv_2310_00181

/-! ### 1. Characterization of $h_m(G) = 1$ and Computation of $h_m(D_8) = 2$ -/

section ValueOneAndD8

/-- A finite group has harmonic mean of element orders equal to $1$ if and only if it is
trivial. -/
theorem harmonicMean_eq_one_iff {G : Type*} [Group G] [Finite G] :
    harmonicMean G = 1 ↔ Subsingleton G := by
  constructor
  · intro h
    by_contra hns
    have : Nontrivial G := not_subsingleton_iff_nontrivial.mp hns
    linarith [one_lt_harmonicMean G]
  · intro _
    exact harmonicMean_of_subsingleton G

/-- The dihedral group $D_8 = \mathrm{DihedralGroup}\ 4$ has harmonic mean of element orders
equal to $2$. -/
theorem harmonicMean_dihedralGroup_four : harmonicMean (DihedralGroup 4) = 2 := by
  have hcard : Nat.card (DihedralGroup 4) = 2 ^ 3 := by
    rw [Nat.card_eq_fintype_card, DihedralGroup.card]
    norm_num
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP : IsPGroup 2 (DihedralGroup 4) := IsPGroup.iff_card.mpr ⟨3, hcard⟩
  rw [harmonicMean_eq_of_isPGroup Nat.prime_two hP, hcard,
    DihedralGroup.natCard_cyclicSubgroups_four]
  norm_num

/-- The quaternion group $Q_8 = \mathrm{QuaternionGroup}\ 2$ has harmonic mean of element orders
equal to $8 / 3$. -/
private theorem harmonicMean_quaternionGroup_two : harmonicMean (QuaternionGroup 2) = 8 / 3 := by
  have hcard : Nat.card (QuaternionGroup 2) = 2 ^ 3 := by
    rw [QuaternionGroup.nat_card]
    norm_num
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP : IsPGroup 2 (QuaternionGroup 2) := IsPGroup.iff_card.mpr ⟨3, hcard⟩
  rw [harmonicMean_eq_of_isPGroup Nat.prime_two hP, hcard,
    QuaternionGroup.natCard_cyclicSubgroups_two]
  norm_num

end ValueOneAndD8

/-! ### 2. Exact Identity and Cyclic-Subgroup Constraints for $h_m(G) \le 2$ -/

section CoreAnalysis

private lemma natCard_cyclicSubgroupsOfOrder_eq_zero_of_not_dvd {G : Type*} [Group G]
    {d : ℕ} (hd : ¬ d ∣ Nat.card G) :
    Nat.card (Group.cyclicSubgroupsOfOrder d G) = 0 := by
  by_contra hne
  have hpos : 0 < Nat.card (Group.cyclicSubgroupsOfOrder d G) := Nat.pos_of_ne_zero hne
  obtain ⟨⟨H, hH⟩⟩ := (Nat.card_pos_iff.mp hpos).1
  rw [Group.mem_cyclicSubgroupsOfOrder_iff] at hH
  have hdvd : Nat.card H ∣ Nat.card G := Subgroup.card_subgroup_dvd_card H
  rw [hH.2] at hdvd
  exact hd hdvd

private lemma orderOf_ne_of_natCard_cyclicSubgroupsOfOrder_eq_zero {G : Type*} [Group G]
    [Finite G] {d : ℕ} (hd : Nat.card (Group.cyclicSubgroupsOfOrder d G) = 0) (x : G) :
    orderOf x ≠ d := by
  intro hord
  have hmem : Subgroup.zpowers x ∈ Group.cyclicSubgroupsOfOrder d G := by
    rw [Group.mem_cyclicSubgroupsOfOrder_iff]
    exact ⟨inferInstance, by rw [Nat.card_zpowers, hord]⟩
  have hpos : 0 < Nat.card (Group.cyclicSubgroupsOfOrder d G) :=
    Nat.card_pos_iff.mpr ⟨⟨⟨Subgroup.zpowers x, hmem⟩⟩, inferInstance⟩
  omega

/-- Exact identity decomposing $|G|/2 - m(G)$ into cyclic subgroups of order at least $3$. -/
private lemma half_card_sub_invOrderSum_eq (G : Type*) [Group G] [Finite G] :
    (Nat.card G : ℚ) / 2 - Monoid.invOrderSum G =
      -1 / 2 +
        ∑ d ∈ (Nat.card G).divisors.filter (3 ≤ ·),
          (Nat.card (Group.cyclicSubgroupsOfOrder d G) : ℚ) * (d.totient : ℚ) *
            (1 / 2 - 1 / (d : ℚ)) := by
  have hcard_nat :
      Nat.card G =
        ∑ d ∈ (Nat.card G).divisors,
          d.totient * Nat.card (Group.cyclicSubgroupsOfOrder d G) :=
    Group.natCard_eq_sum_divisors_totient_mul_cyclicSubgroupsOfOrder
  have hcard_q :
      (Nat.card G : ℚ) / 2 =
        ∑ d ∈ (Nat.card G).divisors,
          (Nat.card (Group.cyclicSubgroupsOfOrder d G) : ℚ) * (d.totient : ℚ) * (1 / 2) := by
    have hq : (Nat.card G : ℚ) =
        ∑ d ∈ (Nat.card G).divisors,
          (d.totient : ℚ) * (Nat.card (Group.cyclicSubgroupsOfOrder d G) : ℚ) := by
      exact_mod_cast hcard_nat
    rw [hq, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    ring
  have hinv := invOrderSum_eq_sum_divisors_cyclicSubgroupsOfOrder G
  rw [hcard_q, hinv, ← Finset.sum_sub_distrib]
  have hterm :
      ∑ d ∈ (Nat.card G).divisors,
          ((Nat.card (Group.cyclicSubgroupsOfOrder d G) : ℚ) * (d.totient : ℚ) * (1 / 2) -
            (Nat.card (Group.cyclicSubgroupsOfOrder d G) : ℚ) * ((d.totient : ℚ) / (d : ℚ))) =
        ∑ d ∈ (Nat.card G).divisors,
          (Nat.card (Group.cyclicSubgroupsOfOrder d G) : ℚ) * (d.totient : ℚ) *
            (1 / 2 - 1 / (d : ℚ)) := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    ring
  rw [hterm]
  let f : ℕ → ℚ := fun d ↦
    (Nat.card (Group.cyclicSubgroupsOfOrder d G) : ℚ) * (d.totient : ℚ) * (1 / 2 - 1 / (d : ℚ))
  change ∑ d ∈ (Nat.card G).divisors, f d =
    -1 / 2 + ∑ d ∈ (Nat.card G).divisors.filter (3 ≤ ·), f d
  rw [← Finset.sum_filter_add_sum_filter_not (Nat.card G).divisors (3 ≤ ·) f, add_comm]
  congr 1
  have h1_mem : 1 ∈ (Nat.card G).divisors.filter (fun d ↦ ¬ 3 ≤ d) := by
    simp only [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨one_dvd _, Nat.card_pos.ne'⟩, by decide⟩
  rw [← Finset.add_sum_erase _ f h1_mem]
  have hf1 : f 1 = -1 / 2 := by
    simp only [f, Group.natCard_cyclicSubgroupsOfOrder_one, Nat.totient_one, Nat.cast_one]
    norm_num
  have hrest : ∑ d ∈ ((Nat.card G).divisors.filter (fun d ↦ ¬ 3 ≤ d)).erase 1, f d = 0 := by
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    simp only [Finset.mem_erase, Finset.mem_filter, Nat.mem_divisors] at hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd.2.1.1 Nat.card_pos
    have hd2 : d = 2 := by omega
    subst hd2
    simp only [f]
    norm_num
  rw [hf1, hrest, add_zero]

private lemma sum_ge_three_le_half_of_harmonicMean_le_two {G : Type*} [Group G] [Finite G]
    (h : harmonicMean G ≤ 2) :
    ∑ d ∈ (Nat.card G).divisors.filter (3 ≤ ·),
      (Nat.card (Group.cyclicSubgroupsOfOrder d G) : ℚ) * (d.totient : ℚ) *
        (1 / 2 - 1 / (d : ℚ)) ≤ 1 / 2 := by
  have hm_pos : 0 < Monoid.invOrderSum G := Monoid.invOrderSum_pos G
  rw [harmonicMean_eq_div, div_le_iff₀ hm_pos] at h
  have hid := half_card_sub_invOrderSum_eq G
  linarith

private lemma term_nonneg_of_three_le {G : Type*} [Group G] {d : ℕ} (hd : 3 ≤ d) :
    0 ≤ (Nat.card (Group.cyclicSubgroupsOfOrder d G) : ℚ) * (d.totient : ℚ) *
      (1 / 2 - 1 / (d : ℚ)) := by
  have h1 : (0 : ℚ) ≤ (Nat.card (Group.cyclicSubgroupsOfOrder d G) : ℚ) := Nat.cast_nonneg _
  have h2 : (0 : ℚ) ≤ (d.totient : ℚ) := Nat.cast_nonneg _
  have h3 : (0 : ℚ) ≤ 1 / 2 - 1 / (d : ℚ) := by
    have hdq : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast (by omega : 2 ≤ d)
    have hdiv : (1 : ℚ) / (d : ℚ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hdq
    linarith
  positivity

private lemma natCard_cyclicSubgroupsOfOrder_eq_zero_of_ge_five {G : Type*} [Group G] [Finite G]
    (h : harmonicMean G ≤ 2) {d : ℕ} (hd : 5 ≤ d) :
    Nat.card (Group.cyclicSubgroupsOfOrder d G) = 0 := by
  by_contra hne
  have hdvd : d ∣ Nat.card G := by
    by_contra hnd
    exact hne (natCard_cyclicSubgroupsOfOrder_eq_zero_of_not_dvd hnd)
  have hd_mem : d ∈ (Nat.card G).divisors.filter (3 ≤ ·) := by
    simp only [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨hdvd, Nat.card_pos.ne'⟩, by omega⟩
  have hle := Finset.single_le_sum (f := fun k ↦
      (Nat.card (Group.cyclicSubgroupsOfOrder k G) : ℚ) * (k.totient : ℚ) *
        (1 / 2 - 1 / (k : ℚ)))
    (fun k hk ↦ term_nonneg_of_three_le (Finset.mem_filter.mp hk).2) hd_mem
  have hsum := sum_ge_three_le_half_of_harmonicMean_le_two h
  have hc1 : (1 : ℚ) ≤ (Nat.card (Group.cyclicSubgroupsOfOrder d G) : ℚ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
  have htot2 : 2 ≤ d.totient := by
    have hev : Even d.totient := Nat.totient_even (by omega)
    have hpos : 0 < d.totient := Nat.totient_pos.mpr (by omega)
    rcases hev with ⟨k, hk⟩
    omega
  have htot_q : (2 : ℚ) ≤ (d.totient : ℚ) := by exact_mod_cast htot2
  have hfrac : (3 : ℚ) / 10 ≤ 1 / 2 - 1 / (d : ℚ) := by
    have hd5 : (5 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    have hinv : (1 : ℚ) / (d : ℚ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hd5
    linarith
  have hprod : (3 : ℚ) / 5 ≤
      (Nat.card (Group.cyclicSubgroupsOfOrder d G) : ℚ) * (d.totient : ℚ) *
        (1 / 2 - 1 / (d : ℚ)) := by
    have h12 : (2 : ℚ) ≤ (Nat.card (Group.cyclicSubgroupsOfOrder d G) : ℚ) * (d.totient : ℚ) :=
      by nlinarith
    nlinarith
  linarith

private lemma two_mul_c3_add_three_mul_c4_le_three {G : Type*} [Group G] [Finite G]
    (h : harmonicMean G ≤ 2) :
    2 * Nat.card (Group.cyclicSubgroupsOfOrder 3 G) +
      3 * Nat.card (Group.cyclicSubgroupsOfOrder 4 G) ≤ 3 := by
  let S := (Nat.card G).divisors.filter (3 ≤ ·)
  let f : ℕ → ℚ := fun k ↦
    (Nat.card (Group.cyclicSubgroupsOfOrder k G) : ℚ) * (k.totient : ℚ) * (1 / 2 - 1 / (k : ℚ))
  have hsum : ∑ k ∈ S, f k ≤ 1 / 2 := sum_ge_three_le_half_of_harmonicMean_le_two h
  have hnonneg : ∀ k ∈ S, 0 ≤ f k := fun k hk ↦
    term_nonneg_of_three_le (Finset.mem_filter.mp hk).2
  have hsub : ∑ k ∈ S ∩ ({3, 4} : Finset ℕ), f k ≤ ∑ k ∈ S, f k :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun k hk _ ↦ hnonneg k hk
  have hc3_eq : (Nat.card (Group.cyclicSubgroupsOfOrder 3 G) : ℚ) / 3 =
      if 3 ∈ S then f 3 else 0 := by
    split_ifs with h3
    · simp only [f, show Nat.totient 3 = 2 by decide, Nat.cast_ofNat]
      ring
    · have hnd : ¬ 3 ∣ Nat.card G := by
        intro hdvd
        exact h3 (Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨hdvd, Nat.card_pos.ne'⟩, by decide⟩)
      rw [natCard_cyclicSubgroupsOfOrder_eq_zero_of_not_dvd hnd, Nat.cast_zero, zero_div]
  have hc4_eq : (Nat.card (Group.cyclicSubgroupsOfOrder 4 G) : ℚ) / 2 =
      if 4 ∈ S then f 4 else 0 := by
    split_ifs with h4
    · simp only [f, show Nat.totient 4 = 2 by decide, Nat.cast_ofNat]
      ring
    · have hnd : ¬ 4 ∣ Nat.card G := by
        intro hdvd
        exact h4 (Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨hdvd, Nat.card_pos.ne'⟩, by decide⟩)
      rw [natCard_cyclicSubgroupsOfOrder_eq_zero_of_not_dvd hnd, Nat.cast_zero, zero_div]
  have hinter : ∑ k ∈ S ∩ ({3, 4} : Finset ℕ), f k =
      (if 3 ∈ S then f 3 else 0) + (if 4 ∈ S then f 4 else 0) := by
    have hset : S ∩ ({3, 4} : Finset ℕ) = ({3, 4} : Finset ℕ).filter (· ∈ S) := by
      ext k
      simp [and_comm]
    rw [hset, Finset.sum_filter, Finset.sum_pair (by decide : (3 : ℕ) ≠ 4)]
  have hq :
      (Nat.card (Group.cyclicSubgroupsOfOrder 3 G) : ℚ) / 3 +
        (Nat.card (Group.cyclicSubgroupsOfOrder 4 G) : ℚ) / 2 ≤ 1 / 2 := by
    linarith
  have hq2 :
      (2 * Nat.card (Group.cyclicSubgroupsOfOrder 3 G) +
        3 * Nat.card (Group.cyclicSubgroupsOfOrder 4 G) : ℚ) ≤ 3 := by
    linarith
  exact_mod_cast hq2

private lemma natCard_cyclicSubgroupsOfOrder_three_add_four_le_one {G : Type*} [Group G]
    [Finite G] (h : harmonicMean G ≤ 2) :
    Nat.card (Group.cyclicSubgroupsOfOrder 3 G) +
      Nat.card (Group.cyclicSubgroupsOfOrder 4 G) ≤ 1 := by
  have h23 := two_mul_c3_add_three_mul_c4_le_three h
  omega

/-- Every finite group with $h_m(G) \le 2$ satisfies $|G| \le |C(G)| + 1$. -/
theorem natCard_le_natCard_cyclicSubgroups_add_one_of_harmonicMean_le_two {G : Type*} [Group G]
    [Finite G] (h : harmonicMean G ≤ 2) :
    Nat.card G ≤ Nat.card (Group.cyclicSubgroups G) + 1 := by
  rw [Group.natCard_eq_sum_divisors_totient_mul_cyclicSubgroupsOfOrder,
    Group.natCard_cyclicSubgroups_eq_sum_divisors]
  have hle_sum :
      ∑ d ∈ (Nat.card G).divisors,
          d.totient * Nat.card (Group.cyclicSubgroupsOfOrder d G) ≤
        ∑ d ∈ (Nat.card G).divisors,
          (Nat.card (Group.cyclicSubgroupsOfOrder d G) +
            (if d = 3 ∨ d = 4 then Nat.card (Group.cyclicSubgroupsOfOrder d G) else 0)) := by
    refine Finset.sum_le_sum fun d hd ↦ ?_
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 Nat.card_pos
    by_cases h5 : 5 ≤ d
    · rw [natCard_cyclicSubgroupsOfOrder_eq_zero_of_ge_five h h5]
      simp
    · interval_cases d
      · simp [show Nat.totient 1 = 1 by decide]
      · simp [show Nat.totient 2 = 1 by decide]
      · simp [show Nat.totient 3 = 2 by decide]; omega
      · simp [show Nat.totient 4 = 2 by decide]; omega
  rw [Finset.sum_add_distrib] at hle_sum
  have hextra :
      ∑ d ∈ (Nat.card G).divisors,
          (if d = 3 ∨ d = 4 then Nat.card (Group.cyclicSubgroupsOfOrder d G) else 0) ≤
        Nat.card (Group.cyclicSubgroupsOfOrder 3 G) +
          Nat.card (Group.cyclicSubgroupsOfOrder 4 G) := by
    calc ∑ d ∈ (Nat.card G).divisors,
            (if d = 3 ∨ d = 4 then Nat.card (Group.cyclicSubgroupsOfOrder d G) else 0)
        = ∑ d ∈ (Nat.card G).divisors.filter (fun d ↦ d = 3 ∨ d = 4),
            Nat.card (Group.cyclicSubgroupsOfOrder d G) := by
          rw [Finset.sum_filter]
      _ ≤ ∑ d ∈ ({3, 4} : Finset ℕ), Nat.card (Group.cyclicSubgroupsOfOrder d G) := by
          refine Finset.sum_le_sum_of_subset fun d hd ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hd ⊢
          exact hd.2
      _ = Nat.card (Group.cyclicSubgroupsOfOrder 3 G) +
            Nat.card (Group.cyclicSubgroupsOfOrder 4 G) := by
          rw [Finset.sum_pair (by decide : (3 : ℕ) ≠ 4)]
  have h34 := natCard_cyclicSubgroupsOfOrder_three_add_four_le_one h
  omega

end CoreAnalysis

/-! ### 3. Elementary Abelian $2$-Groups and Exact Formula for $h_m(C_2^n)$ -/

section ElemAbelianTwo

/-- Coordinate-wise equivalence between `Multiplicative (Fin n → ZMod 2)` and
`Fin n → Multiplicative (ZMod 2)`. -/
private def mulEquivPiMultiplicative (n : ℕ) :
    Multiplicative (Fin n → ZMod 2) ≃* (Fin n → Multiplicative (ZMod 2)) where
  toFun x i := Multiplicative.ofAdd (Multiplicative.toAdd x i)
  invFun f := Multiplicative.ofAdd (fun i ↦ Multiplicative.toAdd (f i))
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private lemma elemAbelian_two_sq_eq_one (n : ℕ) (x : Fin n → Multiplicative (ZMod 2)) :
    x ^ 2 = 1 := by
  ext i
  rw [Pi.pow_apply, Pi.one_apply, sq]
  change Multiplicative.ofAdd (Multiplicative.toAdd (x i) + Multiplicative.toAdd (x i)) =
    Multiplicative.ofAdd 0
  congr 1
  exact CharTwo.add_self_eq_zero (Multiplicative.toAdd (x i))

/-- The elementary abelian $2$-group $C_2^n$ has harmonic mean of element orders
$h_m(C_2^n) = \frac{2^{n+1}}{2^n + 1}$. -/
theorem harmonicMean_elemAbelian_two (n : ℕ) :
    harmonicMean (Fin n → Multiplicative (ZMod 2)) = (2 ^ (n + 1) : ℚ) / (2 ^ n + 1) := by
  classical
  have hcard : Nat.card (Fin n → Multiplicative (ZMod 2)) = 2 ^ n := by
    rw [Nat.card_fun, Nat.card_fin, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hinv : Monoid.invOrderSum (Fin n → Multiplicative (ZMod 2)) = ((2 ^ n : ℚ) + 1) / 2 := by
    rw [Monoid.invOrderSum_eq_sum,
      ← Finset.add_sum_erase Finset.univ
        (fun x : Fin n → Multiplicative (ZMod 2) ↦ (1 : ℚ) / (orderOf x : ℚ))
        (Finset.mem_univ 1),
      orderOf_one, Nat.cast_one, div_one]
    have hord2 : ∀ x ∈ (Finset.univ : Finset (Fin n → Multiplicative (ZMod 2))).erase 1,
        (1 : ℚ) / (orderOf x : ℚ) = 1 / 2 := by
      intro x hx
      have hx1 : x ≠ 1 := (Finset.mem_erase.mp hx).1
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hord : orderOf x = 2 := orderOf_eq_prime (elemAbelian_two_sq_eq_one n x) hx1
      rw [hord]
      norm_num
    rw [Finset.sum_congr rfl hord2, Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ← Nat.card_eq_fintype_card, hcard]
    have hpow_ge : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [Nat.cast_sub hpow_ge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    ring
  rw [harmonicMean_eq_div, hcard, hinv]
  have hden : ((2 ^ n : ℚ) + 1) ≠ 0 := by positivity
  rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ]
  field_simp [hden]

private lemma harmonicMean_elemAbelian_two_lt_two (n : ℕ) :
    harmonicMean (Fin n → Multiplicative (ZMod 2)) < 2 := by
  rw [harmonicMean_elemAbelian_two]
  have hden : (0 : ℚ) < (2 ^ n : ℚ) + 1 := by positivity
  rw [div_lt_iff₀ hden, pow_succ]
  linarith

private lemma case_sq_eq_one {G : Type*} [Group G] [Finite G] (hsq : ∀ x : G, x ^ 2 = 1) :
    ∃ n : ℕ, Nonempty (G ≃* (Fin n → Multiplicative (ZMod 2))) := by
  have hinv : ∀ x : G, x⁻¹ = x := fun x ↦ by
    have hmul : x * x = 1 := by simpa [sq] using hsq x
    exact inv_eq_of_mul_eq_one_right hmul
  have hcomm : IsMulCommutative G := ⟨⟨fun x y ↦ by
    calc x * y = (x * y)⁻¹ := (hinv (x * y)).symm
      _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
      _ = y * x := by rw [hinv y, hinv x]⟩⟩
  have hP : IsPGroup 2 G := fun x ↦ ⟨1, by simpa using hsq x⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, hcard⟩ := IsPGroup.iff_card.mp hP
  have hexp : Monoid.exponent G ∣ 2 := Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr hsq
  obtain ⟨e⟩ :=
    TauCeti.nonempty_mulEquiv_of_exponent_dvd_of_natCard_eq_pow Nat.prime_two hexp hcard
  exact ⟨n, ⟨e.trans (mulEquivPiMultiplicative n)⟩⟩

end ElemAbelianTwo

/-! ### 4. Unique Cyclic Subgroup of Order $3$ or $4$ -/

section UniqueCyclicCases

private lemma exists_unique_cyclicSubgroup_of_card_one {G : Type*} [Group G] [Finite G] {d : ℕ}
    (hc : Nat.card (Group.cyclicSubgroupsOfOrder d G) = 1) :
    ∃ H : Subgroup G, IsCyclic H ∧ Nat.card H = d ∧ H.Normal ∧
      ∀ K : Subgroup G, IsCyclic K → Nat.card K = d → K = H := by
  have hpos : 0 < Nat.card (Group.cyclicSubgroupsOfOrder d G) := by omega
  obtain ⟨⟨H, hH⟩⟩ := (Nat.card_pos_iff.mp hpos).1
  have hsub : Subsingleton (Group.cyclicSubgroupsOfOrder d G) :=
    Finite.card_le_one_iff_subsingleton.mp (by omega)
  have huniq : ∀ K : Subgroup G, IsCyclic K → Nat.card K = d → K = H := by
    intro K hK_cyc hK_card
    have hK_mem : K ∈ Group.cyclicSubgroupsOfOrder d G :=
      Group.mem_cyclicSubgroupsOfOrder_iff.mpr ⟨hK_cyc, hK_card⟩
    exact congrArg Subtype.val (Subsingleton.elim ⟨K, hK_mem⟩ ⟨H, hH⟩)
  rw [Group.mem_cyclicSubgroupsOfOrder_iff] at hH
  have hnorm : H.Normal := by
    constructor
    intro a ha g
    let K := H.map (MulAut.conj g).toMonoidHom
    have eHK : H ≃* K :=
      H.equivMapOfInjective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective
    have hK_cyc : IsCyclic K := (MulEquiv.isCyclic eHK).mp hH.1
    have hK_card : Nat.card K = d := by rw [← Nat.card_congr eHK.toEquiv, hH.2]
    have hKH : K = H := huniq K hK_cyc hK_card
    have hmem : g * a * g⁻¹ ∈ K := ⟨a, ha, rfl⟩
    rwa [hKH] at hmem
  exact ⟨H, hH.1, hH.2, hnorm, huniq⟩

private lemma exists_gen_zpowers_eq {G : Type*} [Group G] {H : Subgroup G}
    (hcyc : IsCyclic H) :
    ∃ x : G, Subgroup.zpowers x = H ∧ orderOf x = Nat.card H := by
  obtain ⟨⟨x, hxH⟩, hxgen⟩ := hcyc.exists_generator
  have hzp : Subgroup.zpowers x = H := by
    apply le_antisymm
    · rw [Subgroup.zpowers_le]; exact hxH
    · intro y hyH
      obtain ⟨k, hk⟩ := hxgen ⟨y, hyH⟩
      refine ⟨k, ?_⟩
      simpa using congrArg Subtype.val hk
  refine ⟨x, hzp, ?_⟩
  rw [← Nat.card_zpowers, hzp]

private lemma mem_eq_gen_or_inv_of_orderOf_three_or_four {G : Type*} [Group G] [Finite G]
    {x y : G} {d : ℕ} (hd : d = 3 ∨ d = 4) (hordx : orderOf x = d)
    (hy : y ∈ Subgroup.zpowers x) (hordy : orderOf y = d) :
    y = x ∨ y = x⁻¹ := by
  have hfin : IsOfFinOrder x := isOfFinOrder_of_finite x
  rw [Subgroup.mem_zpowers_iff] at hy
  obtain ⟨k, rfl⟩ := hy
  have hd_pos : 0 < d := by omega
  have hmod : x ^ k = x ^ (k % (d : ℤ)).toNat := by
    have hnonneg : 0 ≤ k % (d : ℤ) := Int.emod_nonneg k (by omega)
    calc x ^ k = x ^ (k % (orderOf x : ℤ)) := (zpow_mod_orderOf x k).symm
      _ = x ^ (k % (d : ℤ)) := by rw [hordx]
      _ = x ^ (k % (d : ℤ)).toNat := by rw [← zpow_natCast, Int.toNat_of_nonneg hnonneg]
  set m := (k % (d : ℤ)).toNat
  have hm_lt : m < d := by
    have hlt : k % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos k (by omega)
    omega
  rw [hmod] at hordy ⊢
  rcases hd with rfl | rfl
  · interval_cases m
    · simp at hordy
    · left; simp
    · right
      apply eq_inv_of_mul_eq_one_left
      calc x ^ 2 * x = x ^ 3 := by group
        _ = 1 := hordx ▸ pow_orderOf_eq_one x
  · interval_cases m
    · simp at hordy
    · left; simp
    · exfalso
      have hsq : (x ^ 2) ^ 2 = 1 := by
        calc (x ^ 2) ^ 2 = x ^ 4 := by group
          _ = 1 := hordx ▸ pow_orderOf_eq_one x
      have hdvd : orderOf (x ^ 2) ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
      rw [hordy] at hdvd
      norm_num at hdvd
    · right
      apply eq_inv_of_mul_eq_one_left
      calc x ^ 3 * x = x ^ 4 := by group
        _ = 1 := hordx ▸ pow_orderOf_eq_one x

private lemma index_eq_two_of_conj_gen_eq_or_inv {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} [H.Normal] {x s : G} (hzp : Subgroup.zpowers x = H)
    (hcent : Subgroup.centralizer (H : Set G) = H)
    (hconj : ∀ g : G, g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x⁻¹) (hs : s ∉ H) :
    s * x * s⁻¹ = x⁻¹ ∧ (∀ g : G, g ∈ H ∨ s⁻¹ * g ∈ H) ∧ H.index = 2 := by
  have hcomm_iff : ∀ g : G, g * x * g⁻¹ = x ↔ g ∈ H := by
    intro g
    constructor
    · intro hgx
      have hcgx : Commute g x := by
        rw [Commute, SemiconjBy]
        calc g * x = g * x * g⁻¹ * g := by group
          _ = x * g := by rw [hgx]
      have hmem : g ∈ Subgroup.centralizer (H : Set G) := by
        rw [Subgroup.mem_centralizer_iff]
        intro h hh
        rw [SetLike.mem_coe, ← hzp, Subgroup.mem_zpowers_iff] at hh
        obtain ⟨k, rfl⟩ := hh
        exact (hcgx.symm.zpow_left k)
      rwa [hcent] at hmem
    · intro hgH
      rw [← hzp, Subgroup.mem_zpowers_iff] at hgH
      obtain ⟨k, rfl⟩ := hgH
      have hcomm : Commute (x ^ k) x := Commute.zpow_left (Commute.refl x) k
      calc x ^ k * x * (x ^ k)⁻¹ = x * x ^ k * (x ^ k)⁻¹ := by rw [hcomm.eq]
        _ = x := by group
  have hsx : s * x * s⁻¹ = x⁻¹ := by
    rcases hconj s with h1 | h2
    · exact absurd ((hcomm_iff s).mp h1) hs
    · exact h2
  have hsinvx : s⁻¹ * x * s = x⁻¹ := by
    have h1 : s⁻¹ * (s * x * s⁻¹) * s = x := by group
    rw [hsx] at h1
    have h2 : (s⁻¹ * x * s)⁻¹ = x := by
      calc (s⁻¹ * x * s)⁻¹ = s⁻¹ * x⁻¹ * s := by group
        _ = x := h1
    calc s⁻¹ * x * s = ((s⁻¹ * x * s)⁻¹)⁻¹ := (inv_inv _).symm
      _ = x⁻¹ := by rw [h2]
  have hcoset : ∀ g : G, g ∈ H ∨ s⁻¹ * g ∈ H := by
    intro g
    rcases hconj g with h1 | h2
    · exact Or.inl ((hcomm_iff g).mp h1)
    · right
      rw [← hcomm_iff]
      calc (s⁻¹ * g) * x * (s⁻¹ * g)⁻¹ = s⁻¹ * (g * x * g⁻¹) * s := by group
        _ = s⁻¹ * x⁻¹ * s := by rw [h2]
        _ = (s⁻¹ * x * s)⁻¹ := by group
        _ = x := by rw [hsinvx, inv_inv]
  have hidx : H.index = 2 := by
    classical
    let _ := Fintype.ofFinite (G ⧸ H)
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
    have hne : (1 : G ⧸ H) ≠ QuotientGroup.mk s := by
      intro heq
      exact hs ((QuotientGroup.eq_one_iff s).mp heq.symm)
    have huniv : (Finset.univ : Finset (G ⧸ H)) = {1, QuotientGroup.mk s} := by
      ext q
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      rcases hcoset g with hg | hsg
      · left; exact (QuotientGroup.eq_one_iff g).mpr hg
      · right; exact (QuotientGroup.eq.mpr hsg).symm
    rw [← Finset.card_univ, huniv, Finset.card_pair hne]
  exact ⟨hsx, hcoset, hidx⟩

private lemma nonempty_mulEquiv_zmod_of_isCyclic {G : Type*} [Group G] [IsCyclic G]
    {n : ℕ} (hcard : Nat.card G = n) :
    Nonempty (G ≃* Multiplicative (ZMod n)) := by
  subst hcard
  exact ⟨(zmodCyclicMulEquiv (G := G) inferInstance).symm⟩

private noncomputable def dihedralThreeEquivPermFinThree :
    DihedralGroup 3 ≃* Equiv.Perm (Fin 3) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hord3 : orderOf (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) = 3 :=
    orderOf_eq_prime (by decide) (by decide)
  have hgen : Subgroup.closure
      ({Equiv.swap (0 : Fin 3) 1, Equiv.swap 1 2} : Set (Equiv.Perm (Fin 3))) = ⊤ := by
    let S : Subgroup (Equiv.Perm (Fin 3)) :=
      Subgroup.closure {Equiv.swap (0 : Fin 3) 1, Equiv.swap 1 2}
    have hs : Equiv.swap (0 : Fin 3) 1 ∈ S := Subgroup.subset_closure (Set.mem_insert _ _)
    have ht : Equiv.swap (1 : Fin 3) 2 ∈ S :=
      Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
    have h02 : Equiv.swap (0 : Fin 3) 2 ∈ S := by
      have h5 : Equiv.swap (0 : Fin 3) 2 =
          Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 := by decide
      rw [h5]
      exact S.mul_mem (S.mul_mem hs ht) hs
    have hall : ∀ σ : Equiv.Perm (Fin 3),
        σ = 1 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 1 2 ∨ σ = Equiv.swap 0 2 ∨
          σ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ σ = Equiv.swap 1 2 * Equiv.swap 0 1 := by decide
    rw [eq_top_iff]
    intro σ _
    rcases hall σ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact S.one_mem
    · exact hs
    · exact ht
    · exact h02
    · exact S.mul_mem hs ht
    · exact S.mul_mem ht hs
  exact TauCeti.dihedralGroupMulEquiv (G := Equiv.Perm (Fin 3))
    (s := Equiv.swap (0 : Fin 3) 1) (t := Equiv.swap (1 : Fin 3) 2)
    (by decide) (by decide) (by decide) (by decide) hord3 hgen

private lemma case_unique_order_four {G : Type*} [Group G] [Finite G]
    (h : harmonicMean G ≤ 2)
    (hc3 : Nat.card (Group.cyclicSubgroupsOfOrder 3 G) = 0)
    (hc4 : Nat.card (Group.cyclicSubgroupsOfOrder 4 G) = 1) :
    Nonempty (G ≃* Multiplicative (ZMod 4)) ∨ Nonempty (G ≃* DihedralGroup 4) := by
  obtain ⟨H, hH_cyc, hH_card, hH_norm, hH_uniq⟩ := exists_unique_cyclicSubgroup_of_card_one hc4
  obtain ⟨x, hzp, hordx⟩ := exists_gen_zpowers_eq hH_cyc
  rw [hH_card] at hordx
  have hord_cases : ∀ g : G, orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 4 := by
    intro g
    have hpos : 0 < orderOf g := orderOf_pos g
    have hne3 : orderOf g ≠ 3 := orderOf_ne_of_natCard_cyclicSubgroupsOfOrder_eq_zero hc3 g
    have hlt5 : orderOf g < 5 := by
      by_contra hge
      exact orderOf_ne_of_natCard_cyclicSubgroupsOfOrder_eq_zero
        (natCard_cyclicSubgroupsOfOrder_eq_zero_of_ge_five h (by omega)) g rfl
    omega
  have hcent : Subgroup.centralizer (H : Set G) = H := by
    apply le_antisymm
    · intro z hz
      by_contra hzH
      rcases hord_cases z with h1 | h2 | h4
      · exact hzH (by rw [orderOf_eq_one_iff.mp h1]; exact H.one_mem)
      · have hcomm : Commute z x := by
          have hxH : x ∈ H := hzp ▸ Subgroup.mem_zpowers x
          exact (Subgroup.mem_centralizer_iff.mp hz x hxH).symm
        have hzx4 : (z * x) ^ 4 = 1 := by
          rw [hcomm.mul_pow]
          have hz4 : z ^ 4 = 1 := by
            calc z ^ 4 = (z ^ 2) ^ 2 := by group
              _ = 1 ^ 2 := by rw [← h2, pow_orderOf_eq_one]
              _ = 1 := one_pow 2
          rw [hz4, ← hordx, pow_orderOf_eq_one, one_mul]
        have hzx2 : (z * x) ^ 2 ≠ 1 := by
          have hz2 : z ^ 2 = 1 := h2 ▸ pow_orderOf_eq_one z
          rw [hcomm.mul_pow, hz2, one_mul]
          intro hx2
          have hdvd : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one hx2
          rw [hordx] at hdvd
          norm_num at hdvd
        have hord_zx : orderOf (z * x) = 4 := by
          have hd4 : orderOf (z * x) ∣ 4 := orderOf_dvd_of_pow_eq_one hzx4
          have hnd2 : ¬ orderOf (z * x) ∣ 2 := fun hd2 ↦
            hzx2 (orderOf_dvd_iff_pow_eq_one.mp hd2)
          have hle4 : orderOf (z * x) ≤ 4 := Nat.le_of_dvd (by decide) hd4
          have hpos : 0 < orderOf (z * x) := orderOf_pos (z * x)
          interval_cases hord : orderOf (z * x)
          · norm_num at hnd2
          · norm_num at hnd2
          · norm_num at hd4
          · rfl
        have hK : Subgroup.zpowers (z * x) = H :=
          hH_uniq (Subgroup.zpowers (z * x)) inferInstance (by rw [Nat.card_zpowers, hord_zx])
        have hzxH : z * x ∈ H := hK ▸ Subgroup.mem_zpowers (z * x)
        have hxH : x ∈ H := hzp ▸ Subgroup.mem_zpowers x
        have hz_in : z ∈ H := by
          have : z = (z * x) * x⁻¹ := by group
          rw [this]
          exact H.mul_mem hzxH (H.inv_mem hxH)
        exact hzH hz_in
      · have hK : Subgroup.zpowers z = H :=
          hH_uniq (Subgroup.zpowers z) inferInstance (by rw [Nat.card_zpowers, h4])
        exact hzH (hK ▸ Subgroup.mem_zpowers z)
    · intro h hh
      rw [Subgroup.mem_centralizer_iff]
      intro y hy
      rw [← hzp, Subgroup.mem_zpowers_iff] at hh
      rw [SetLike.mem_coe, ← hzp, Subgroup.mem_zpowers_iff] at hy
      obtain ⟨a, rfl⟩ := hh
      obtain ⟨b, rfl⟩ := hy
      exact (Commute.zpow_zpow (Commute.refl x) b a).eq
  have hconj : ∀ g : G, g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x⁻¹ := by
    intro g
    have hmem : g * x * g⁻¹ ∈ Subgroup.zpowers x := by
      rw [hzp]
      exact hH_norm.conj_mem x (hzp ▸ Subgroup.mem_zpowers x) g
    have hordg : orderOf (g * x * g⁻¹) = 4 := by
      rw [← hordx]
      exact MulEquiv.orderOf_eq (MulAut.conj g) x
    exact mem_eq_gen_or_inv_of_orderOf_three_or_four (Or.inr rfl) hordx hmem hordg
  by_cases htop : H = ⊤
  · left
    have eHG : H ≃* G := (MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv
    have : IsCyclic G := (MulEquiv.isCyclic eHG).mp hH_cyc
    have hGcard : Nat.card G = 4 := by rw [← Nat.card_congr eHG.toEquiv, hH_card]
    exact nonempty_mulEquiv_zmod_of_isCyclic hGcard
  · right
    have hex : ∃ s : G, s ∉ H := by
      by_contra hall
      push Not at hall
      exact htop (eq_top_iff.mpr fun g _ ↦ hall g)
    obtain ⟨s, hs⟩ := hex
    obtain ⟨hsx, _, hidx⟩ := index_eq_two_of_conj_gen_eq_or_inv hzp hcent hconj hs
    have hGcard : Nat.card G = 8 := by
      have hlag := Subgroup.card_mul_index H
      rw [hH_card, hidx] at hlag
      omega
    have hnoncomm : ¬ IsMulCommutative G := by
      intro hcomm
      have hxinv : x⁻¹ = x := by
        calc x⁻¹ = s * x * s⁻¹ := hsx.symm
          _ = x * s * s⁻¹ := by rw [hcomm.is_comm.comm s x]
          _ = x := by group
      have hx2 : x ^ 2 = 1 := by
        calc x ^ 2 = x * x := sq x
          _ = x * x⁻¹ := by rw [hxinv]
          _ = 1 := mul_inv_cancel x
      have hdvd : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one hx2
      rw [hordx] at hdvd
      norm_num at hdvd
    rcases (Group.not_isMulCommutative_iff_of_natCard_eq_eight hGcard).mp hnoncomm with
      hD8 | hQ8
    · exact hD8
    · exfalso
      obtain ⟨eQ8⟩ := hQ8
      have hhm : harmonicMean G = 8 / 3 := by
        rw [harmonicMean_congr eQ8, harmonicMean_quaternionGroup_two]
      linarith

private lemma case_unique_order_three {G : Type*} [Group G] [Finite G]
    (h : harmonicMean G ≤ 2)
    (hc3 : Nat.card (Group.cyclicSubgroupsOfOrder 3 G) = 1)
    (hc4 : Nat.card (Group.cyclicSubgroupsOfOrder 4 G) = 0) :
    Nonempty (G ≃* Multiplicative (ZMod 3)) ∨ Nonempty (G ≃* Equiv.Perm (Fin 3)) := by
  obtain ⟨H, hH_cyc, hH_card, hH_norm, hH_uniq⟩ := exists_unique_cyclicSubgroup_of_card_one hc3
  obtain ⟨x, hzp, hordx⟩ := exists_gen_zpowers_eq hH_cyc
  rw [hH_card] at hordx
  have hord_cases : ∀ g : G, orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3 := by
    intro g
    have hpos : 0 < orderOf g := orderOf_pos g
    have hne4 : orderOf g ≠ 4 := orderOf_ne_of_natCard_cyclicSubgroupsOfOrder_eq_zero hc4 g
    have hlt5 : orderOf g < 5 := by
      by_contra hge
      exact orderOf_ne_of_natCard_cyclicSubgroupsOfOrder_eq_zero
        (natCard_cyclicSubgroupsOfOrder_eq_zero_of_ge_five h (by omega)) g rfl
    omega
  have hcent : Subgroup.centralizer (H : Set G) = H := by
    apply le_antisymm
    · intro z hz
      by_contra hzH
      rcases hord_cases z with h1 | h2 | h3
      · exact hzH (by rw [orderOf_eq_one_iff.mp h1]; exact H.one_mem)
      · have hcomm : Commute z x := by
          have hxH : x ∈ H := hzp ▸ Subgroup.mem_zpowers x
          exact (Subgroup.mem_centralizer_iff.mp hz x hxH).symm
        have hcop : Nat.Coprime (orderOf z) (orderOf x) := by
          rw [h2, hordx]; decide
        have hord6 : orderOf (z * x) = 6 := by
          rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop, h2, hordx]
        exact orderOf_ne_of_natCard_cyclicSubgroupsOfOrder_eq_zero
          (natCard_cyclicSubgroupsOfOrder_eq_zero_of_ge_five h (by decide)) (z * x) hord6
      · have hK : Subgroup.zpowers z = H :=
          hH_uniq (Subgroup.zpowers z) inferInstance (by rw [Nat.card_zpowers, h3])
        exact hzH (hK ▸ Subgroup.mem_zpowers z)
    · intro h hh
      rw [Subgroup.mem_centralizer_iff]
      intro y hy
      rw [← hzp, Subgroup.mem_zpowers_iff] at hh
      rw [SetLike.mem_coe, ← hzp, Subgroup.mem_zpowers_iff] at hy
      obtain ⟨a, rfl⟩ := hh
      obtain ⟨b, rfl⟩ := hy
      exact (Commute.zpow_zpow (Commute.refl x) b a).eq
  have hconj : ∀ g : G, g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x⁻¹ := by
    intro g
    have hmem : g * x * g⁻¹ ∈ Subgroup.zpowers x := by
      rw [hzp]
      exact hH_norm.conj_mem x (hzp ▸ Subgroup.mem_zpowers x) g
    have hordg : orderOf (g * x * g⁻¹) = 3 := by
      rw [← hordx]
      exact MulEquiv.orderOf_eq (MulAut.conj g) x
    exact mem_eq_gen_or_inv_of_orderOf_three_or_four (Or.inl rfl) hordx hmem hordg
  by_cases htop : H = ⊤
  · left
    have eHG : H ≃* G := (MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv
    have : IsCyclic G := (MulEquiv.isCyclic eHG).mp hH_cyc
    have hGcard : Nat.card G = 3 := by rw [← Nat.card_congr eHG.toEquiv, hH_card]
    exact nonempty_mulEquiv_zmod_of_isCyclic hGcard
  · right
    have hex : ∃ s : G, s ∉ H := by
      by_contra hall
      push Not at hall
      exact htop (eq_top_iff.mpr fun g _ ↦ hall g)
    obtain ⟨s, hs⟩ := hex
    obtain ⟨_, hcoset, _⟩ := index_eq_two_of_conj_gen_eq_or_inv hzp hcent hconj hs
    have hord_two_of_notMem : ∀ g : G, g ∉ H → g * g = 1 ∧ g ≠ 1 := by
      intro g hg
      rcases hord_cases g with h1 | h2 | h3
      · exact absurd (by rw [orderOf_eq_one_iff.mp h1]; exact H.one_mem) hg
      · have hg2 : g ^ 2 = 1 := h2 ▸ pow_orderOf_eq_one g
        refine ⟨by simpa [sq] using hg2, ?_⟩
        intro hg1
        rw [hg1, orderOf_one] at h2
        omega
      · have hK : Subgroup.zpowers g = H :=
          hH_uniq (Subgroup.zpowers g) inferInstance (by rw [Nat.card_zpowers, h3])
        exact absurd (hK ▸ Subgroup.mem_zpowers g) hg
    obtain ⟨hss, hs1⟩ := hord_two_of_notMem s hs
    have ht_notMem : s * x ∉ H := by
      intro hmem
      have hxH : x ∈ H := hzp ▸ Subgroup.mem_zpowers x
      have : s = (s * x) * x⁻¹ := by group
      exact hs (this ▸ H.mul_mem hmem (H.inv_mem hxH))
    obtain ⟨htt, ht1⟩ := hord_two_of_notMem (s * x) ht_notMem
    have hst : s * (s * x) = x := by rw [← mul_assoc, hss, one_mul]
    have hord_st : orderOf (s * (s * x)) = 3 := by rw [hst, hordx]
    have hgen : Subgroup.closure ({s, s * x} : Set G) = ⊤ := by
      rw [eq_top_iff]
      intro g _
      let K := Subgroup.closure ({s, s * x} : Set G)
      have hsK : s ∈ K := Subgroup.subset_closure (Set.mem_insert _ _)
      have htK : s * x ∈ K := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
      have hxK : x ∈ K := hst ▸ K.mul_mem hsK htK
      have hHK : H ≤ K := by
        rw [← hzp, Subgroup.zpowers_le]
        exact hxK
      rcases hcoset g with hgH | hsgH
      · exact hHK hgH
      · have : g = s * (s⁻¹ * g) := by group
        rw [this]
        exact K.mul_mem hsK (hHK hsgH)
    have eDG : DihedralGroup 3 ≃* G :=
      TauCeti.dihedralGroupMulEquiv hss htt hs1 ht1 hord_st hgen
    exact ⟨eDG.symm.trans dihedralThreeEquivPermFinThree⟩

end UniqueCyclicCases

/-! ### 5. Classification of $h_m(G) \le 2$, $h_m(G) = 2$, and Minimum $4 / 3$ -/

section MainTheorems

/-- Classification of all finite groups $G$ with $h_m(G) \le 2$: they are precisely the
elementary abelian $2$-groups $C_2^n$ ($n \ge 0$), $C_3$, $S_3$, $C_4$, and $D_8$. -/
theorem harmonicMean_le_two_iff {G : Type*} [Group G] [Finite G] :
    harmonicMean G ≤ 2 ↔
      (∃ n : ℕ, Nonempty (G ≃* (Fin n → Multiplicative (ZMod 2)))) ∨
        Nonempty (G ≃* Multiplicative (ZMod 3)) ∨
        Nonempty (G ≃* Equiv.Perm (Fin 3)) ∨
        Nonempty (G ≃* Multiplicative (ZMod 4)) ∨
        Nonempty (G ≃* DihedralGroup 4) := by
  constructor
  · intro h
    have h34 := natCard_cyclicSubgroupsOfOrder_three_add_four_le_one h
    set c3 := Nat.card (Group.cyclicSubgroupsOfOrder 3 G)
    set c4 := Nat.card (Group.cyclicSubgroupsOfOrder 4 G)
    have hcases : (c3 = 0 ∧ c4 = 0) ∨ (c3 = 1 ∧ c4 = 0) ∨ (c3 = 0 ∧ c4 = 1) := by omega
    rcases hcases with ⟨hc3, hc4⟩ | ⟨hc3, hc4⟩ | ⟨hc3, hc4⟩
    · left
      have hsq : ∀ x : G, x ^ 2 = 1 := by
        intro x
        have hpos : 0 < orderOf x := orderOf_pos x
        have hne3 : orderOf x ≠ 3 := orderOf_ne_of_natCard_cyclicSubgroupsOfOrder_eq_zero hc3 x
        have hne4 : orderOf x ≠ 4 := orderOf_ne_of_natCard_cyclicSubgroupsOfOrder_eq_zero hc4 x
        have hlt5 : orderOf x < 5 := by
          by_contra hge
          exact orderOf_ne_of_natCard_cyclicSubgroupsOfOrder_eq_zero
            (natCard_cyclicSubgroupsOfOrder_eq_zero_of_ge_five h (by omega)) x rfl
        have h12 : orderOf x = 1 ∨ orderOf x = 2 := by omega
        rcases h12 with h1 | h2
        · rw [orderOf_eq_one_iff.mp h1, one_pow]
        · exact h2 ▸ pow_orderOf_eq_one x
      exact case_sq_eq_one hsq
    · rcases case_unique_order_three h hc3 hc4 with hC3 | hS3
      · exact Or.inr (Or.inl hC3)
      · exact Or.inr (Or.inr (Or.inl hS3))
    · rcases case_unique_order_four h hc3 hc4 with hC4 | hD8
      · exact Or.inr (Or.inr (Or.inr (Or.inl hC4)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hD8)))
  · rintro (⟨n, ⟨e⟩⟩ | hC3 | hS3 | hC4 | hD8)
    · rw [harmonicMean_congr e]
      exact (harmonicMean_elemAbelian_two_lt_two n).le
    · obtain ⟨e⟩ := hC3
      rw [harmonicMean_congr e]
      have : harmonicMean (Multiplicative (ZMod 3)) = 9 / 5 := cyclicHarmonicMean_three
      linarith
    · obtain ⟨e⟩ := hS3
      rw [harmonicMean_congr e, harmonicMean_perm_fin_three]
      norm_num
    · obtain ⟨e⟩ := hC4
      rw [harmonicMean_congr e]
      have : harmonicMean (Multiplicative (ZMod 4)) = 2 := cyclicHarmonicMean_four
      linarith
    · obtain ⟨e⟩ := hD8
      rw [harmonicMean_congr e, harmonicMean_dihedralGroup_four]

/-- Classification of nontrivial finite groups $G$ with $h_m(G) \le 2$: they are precisely
$C_2^n$ ($n \ge 1$), $C_3$, $S_3$, $C_4$, and $D_8$. -/
theorem harmonicMean_le_two_iff_of_nontrivial {G : Type*} [Group G] [Finite G] [Nontrivial G] :
    harmonicMean G ≤ 2 ↔
      (∃ n : ℕ, 1 ≤ n ∧ Nonempty (G ≃* (Fin n → Multiplicative (ZMod 2)))) ∨
        Nonempty (G ≃* Multiplicative (ZMod 3)) ∨
        Nonempty (G ≃* Equiv.Perm (Fin 3)) ∨
        Nonempty (G ≃* Multiplicative (ZMod 4)) ∨
        Nonempty (G ≃* DihedralGroup 4) := by
  rw [harmonicMean_le_two_iff]
  constructor
  · rintro (⟨n, ⟨e⟩⟩ | hrest)
    · left
      refine ⟨n, ?_, ⟨e⟩⟩
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0
      have hcard : Nat.card G = 1 := by
        rw [Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_fin, pow_zero]
      have h1 : 1 < Nat.card G := Finite.one_lt_card_iff_nontrivial.mpr ‹Nontrivial G›
      omega
    · exact Or.inr hrest
  · rintro (⟨n, _, he⟩ | hrest)
    · exact Or.inl ⟨n, he⟩
    · exact Or.inr hrest

/-- A finite group $G$ satisfies $h_m(G) = 2$ if and only if $G \cong C_4$ or $G \cong D_8$. -/
theorem harmonicMean_eq_two_iff {G : Type*} [Group G] [Finite G] :
    harmonicMean G = 2 ↔
      Nonempty (G ≃* Multiplicative (ZMod 4)) ∨ Nonempty (G ≃* DihedralGroup 4) := by
  constructor
  · intro h
    have hle : harmonicMean G ≤ 2 := h.le
    rcases harmonicMean_le_two_iff.mp hle with ⟨n, ⟨e⟩⟩ | hC3 | hS3 | hC4 | hD8
    · exfalso
      have hlt := harmonicMean_elemAbelian_two_lt_two n
      rw [← harmonicMean_congr e] at hlt
      linarith
    · exfalso
      obtain ⟨e⟩ := hC3
      have h3 : harmonicMean G = 9 / 5 := by
        rw [harmonicMean_congr e]
        exact cyclicHarmonicMean_three
      linarith
    · exfalso
      obtain ⟨e⟩ := hS3
      have hS3' : harmonicMean G = 36 / 19 := by
        rw [harmonicMean_congr e, harmonicMean_perm_fin_three]
      linarith
    · exact Or.inl hC4
    · exact Or.inr hD8
  · rintro (hC4 | hD8)
    · obtain ⟨e⟩ := hC4
      rw [harmonicMean_congr e]
      exact cyclicHarmonicMean_four
    · obtain ⟨e⟩ := hD8
      rw [harmonicMean_congr e, harmonicMean_dihedralGroup_four]

/-- Every nontrivial finite group satisfies $h_m(G) \ge 4 / 3$. -/
theorem four_thirds_le_harmonicMean {G : Type*} [Group G] [Finite G] [Nontrivial G] :
    (4 : ℚ) / 3 ≤ harmonicMean G := by
  have hcard2 : 2 ≤ Nat.card G := Finite.one_lt_card_iff_nontrivial.mpr ‹Nontrivial G›
  set p := (Nat.card G).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hge := harmonicMean_ge_minFac_sharp G
  change ((p : ℚ) * (Nat.card G : ℚ)) / ((Nat.card G : ℚ) + (p : ℚ) - 1) ≤ harmonicMean G at hge
  refine le_trans ?_ hge
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
  have hn2 : (2 : ℚ) ≤ (Nat.card G : ℚ) := by exact_mod_cast hcard2
  have hden : (0 : ℚ) < (Nat.card G : ℚ) + (p : ℚ) - 1 := by linarith
  rw [div_le_div_iff₀ (by norm_num) hden]
  nlinarith [mul_nonneg (show (0 : ℚ) ≤ (p : ℚ) - 2 by linarith)
    (show (0 : ℚ) ≤ (Nat.card G : ℚ) - 2 by linarith)]

/-- A nontrivial finite group attains the minimum $h_m(G) = 4 / 3$ if and only if
$G \cong C_2$. -/
theorem harmonicMean_eq_four_thirds_iff {G : Type*} [Group G] [Finite G] [Nontrivial G] :
    harmonicMean G = 4 / 3 ↔ Nonempty (G ≃* Multiplicative (ZMod 2)) := by
  constructor
  · intro h
    have hcard2 : 2 ≤ Nat.card G := Finite.one_lt_card_iff_nontrivial.mpr ‹Nontrivial G›
    have hcard_eq : Nat.card G = 2 := by
      by_contra hne
      have hcard3 : 3 ≤ Nat.card G := by omega
      set p := (Nat.card G).minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hge := harmonicMean_ge_minFac_sharp G
      change ((p : ℚ) * (Nat.card G : ℚ)) / ((Nat.card G : ℚ) + (p : ℚ) - 1) ≤
        harmonicMean G at hge
      have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
      have hn3 : (3 : ℚ) ≤ (Nat.card G : ℚ) := by exact_mod_cast hcard3
      have hden : (0 : ℚ) < (Nat.card G : ℚ) + (p : ℚ) - 1 := by linarith
      have hlt : (4 : ℚ) / 3 <
          ((p : ℚ) * (Nat.card G : ℚ)) / ((Nat.card G : ℚ) + (p : ℚ) - 1) := by
        rw [div_lt_div_iff₀ (by norm_num) hden]
        nlinarith [mul_nonneg (show (0 : ℚ) ≤ (p : ℚ) - 2 by linarith)
          (show (0 : ℚ) ≤ (Nat.card G : ℚ) - 3 by linarith)]
      linarith
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : IsCyclic G := isCyclic_of_prime_card hcard_eq
    exact nonempty_mulEquiv_zmod_of_isCyclic hcard_eq
  · rintro ⟨e⟩
    rw [harmonicMean_congr e]
    exact cyclicHarmonicMean_two

end MainTheorems

end Papers.arxiv_2310_00181

end
