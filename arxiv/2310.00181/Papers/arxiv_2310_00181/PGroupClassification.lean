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

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2310_00181.Basic

import PaperLib.GroupTheory.PGroup.CyclicCongruenceOdd
import PaperLib.GroupTheory.PGroup.CyclicCongruenceTwo
import PaperLib.GroupTheory.PGroup.MaximalClassTwo
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

/-!
# Classification of $p$-Groups and Dihedral Groups with Integer Harmonic Mean

Formalization of the $p$-group classification, its corollary characterizing $D_8$, the dihedral
group characterization, and the product/non-nilpotent constructions from Section 2 of Pleşca and
Tărnăuceanu, *Finite groups with integer harmonic mean of element orders* (`arXiv:2310.00181`).
All results in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_00181.exists_nat_eq_harmonicMean_iff_of_isPGroup_of_nontrivial`,
  `Papers.arxiv_2310_00181.exists_nat_eq_harmonicMean_iff_of_isPGroup`,
  `Papers.arxiv_2310_00181.harmonicMean_multiplicative_punit`:
  complete classification of finite $p$-groups with integer harmonic mean of element orders.
* `Papers.arxiv_2310_00181.exists_nat_eq_harmonicMean_iff_dihedral_eight_of_not_isCyclic`:
  characterization of $D_8$ as the unique non-cyclic $p$-group with integer harmonic mean.
* `Papers.arxiv_2310_00181.harmonicMean_dihedralGroup_eq`,
  `Papers.arxiv_2310_00181.dihedralGroup_harmonicMean_mem_nat_iff`,
  `Papers.arxiv_2310_00181.dihedralGroup_harmonicMean_pos_mem_nat_iff`:
  exact harmonic mean formula for dihedral groups and characterization of $D_8$ as the unique
  dihedral group with integer harmonic mean.
* `Papers.arxiv_2310_00181.harmonicMean_pi_mem_nat_of_pairwise_coprime`,
  `Papers.arxiv_2310_00181.natCard_sl2_zmod_three`,
  `Papers.arxiv_2310_00181.invOrderSum_sl2_zmod_three`,
  `Papers.arxiv_2310_00181.harmonicMean_sl2_zmod_three`,
  `Papers.arxiv_2310_00181.not_isNilpotent_sl2_zmod_three_prod_zmod_seven_pow`,
  `Papers.arxiv_2310_00181.harmonicMean_sl2_zmod_three_prod_zmod_seven_pow`:
  coprime-product construction and the non-nilpotent example $\mathrm{SL}(2, 3) \times C_{7^7}$.

## Source correspondence

* Section 2, Theorem 2.4 (`\label{th:2.2}`, `main.tex:159-222`):
  `exists_nat_eq_harmonicMean_iff_of_isPGroup_of_nontrivial`,
  `exists_nat_eq_harmonicMean_iff_of_isPGroup`, `harmonicMean_multiplicative_punit`.
* Section 2, Corollary 2.5 (`main.tex:226-228`):
  `exists_nat_eq_harmonicMean_iff_dihedral_eight_of_not_isCyclic`.
* Section 2, Proposition 2.6 (`\label{D8}`, `main.tex:232-283`):
  `harmonicMean_dihedralGroup_eq`, `dihedralGroup_harmonicMean_mem_nat_iff`,
  `dihedralGroup_harmonicMean_pos_mem_nat_iff`.
* Section 2, Remark (`main.tex:285-290`):
  `harmonicMean_pi_mem_nat_of_pairwise_coprime`, `natCard_sl2_zmod_three`,
  `invOrderSum_sl2_zmod_three`, `harmonicMean_sl2_zmod_three`,
  `not_isNilpotent_sl2_zmod_three_prod_zmod_seven_pow`,
  `harmonicMean_sl2_zmod_three_prod_zmod_seven_pow`.
-/

public section

namespace Papers.arxiv_2310_00181

/-! ### 1. Arithmetic Helpers for $p$-Groups -/

section PGroupArithmetic

private lemma geom_sum_mul_pred_add_one {p : ℕ} (hp : 1 ≤ p) (s : ℕ) :
    (p - 1) * (∑ i ∈ Finset.range (s + 1), p ^ i) + 1 = p ^ (s + 1) := by
  induction s with
  | zero => simp; omega
  | succ s ih =>
    rw [Finset.sum_range_succ, mul_add, add_right_comm, ih, pow_succ p (s + 1)]
    have hmul : (p - 1) * p ^ (s + 1) + p ^ (s + 1) = p * p ^ (s + 1) := by
      rw [← add_one_mul, Nat.sub_add_cancel hp]
    linarith [mul_comm p (p ^ (s + 1))]

private lemma sum_range_succ_eq_one_add_sum_Icc (p s : ℕ) :
    ∑ i ∈ Finset.range (s + 1), p ^ i = 1 + ∑ i ∈ Finset.Icc 1 s, p ^ i := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, ih]
    have hIcc : Finset.Icc 1 (s + 1) = insert (s + 1) (Finset.Icc 1 s) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : s + 1 ∉ Finset.Icc 1 s := by simp
    rw [hIcc, Finset.sum_insert hnotmem]
    ring

private lemma le_sum_Icc_pow {p : ℕ} (hp : 1 ≤ p) (s : ℕ) :
    s ≤ ∑ i ∈ Finset.Icc 1 s, p ^ i := by
  calc
    s = ∑ _i ∈ Finset.Icc 1 s, 1 := by simp
    _ ≤ ∑ i ∈ Finset.Icc 1 s, p ^ i :=
      Finset.sum_le_sum fun i _ ↦ Nat.one_le_pow i p hp

private lemma dvd_sum_Icc_pow (p s : ℕ) : p ∣ ∑ i ∈ Finset.Icc 1 s, p ^ i := by
  refine Finset.dvd_sum fun i hi ↦ ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  exact dvd_pow_self p (by omega)

private lemma nat_div_eq_nat_iff {a b : ℕ} (hb : 0 < b) :
    (∃ k : ℕ, (a : ℚ) / (b : ℚ) = (k : ℚ)) ↔ b ∣ a := by
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  constructor
  · rintro ⟨k, hk⟩
    have hq : (a : ℚ) = (k : ℚ) * (b : ℚ) := (div_eq_iff hb0).mp hk
    have hn : a = k * b := by exact_mod_cast hq
    exact ⟨k, by rw [hn, mul_comm]⟩
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast
    rw [mul_div_cancel_left₀ _ hb0]

private lemma add_four_lt_two_pow : ∀ k : ℕ, 3 ≤ k → k + 4 < 2 ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk3 : 3 ≤ k
    · have hih := ih hk3
      rw [pow_succ]
      omega
    · have hk2 : k = 2 := by omega
      subst hk2
      decide

private lemma not_two_pow_between {a t : ℕ} (h1 : 2 ^ a < 2 ^ t) (h2 : 2 ^ t < 2 ^ (a + 1)) :
    False := by
  have hlt1 : a < t := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h1
  have hlt2 : t < a + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2
  omega

private lemma harmonicMean_dihedralGroup_four : harmonicMean (DihedralGroup 4) = 2 := by
  have hcard : Nat.card (DihedralGroup 4) = 2 ^ 3 := by
    rw [Nat.card_eq_fintype_card, DihedralGroup.card]; decide
  have hP : IsPGroup 2 (DihedralGroup 4) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact IsPGroup.of_card hcard
  rw [harmonicMean_eq_of_isPGroup Nat.prime_two hP, hcard,
    DihedralGroup.natCard_cyclicSubgroups_four]
  norm_num

end PGroupArithmetic

/-! ### 2. Classification of Finite $p$-Groups with Integer Harmonic Mean -/

section PGroupClassification

/-- A finite $p$-group $G$ has integer harmonic mean of element orders if and only if either
$G$ is cyclic of order $p^{\sum_{i=1}^s p^i}$ for some $s \in \mathbb{N}$ (where $s = 0$ covers
the trivial group) or $G \cong D_8$. -/
theorem exists_nat_eq_harmonicMean_iff_of_isPGroup
    {p : ℕ} (hp : p.Prime) {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G) :
    (∃ k : ℕ, harmonicMean G = k) ↔
      (∃ s : ℕ, IsCyclic G ∧ Nat.card G = p ^ (∑ i ∈ Finset.Icc 1 s, p ^ i)) ∨
        Nonempty (G ≃* DihedralGroup 4) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hcard⟩ := IsPGroup.iff_card.mp hG
  set C := Nat.card (Group.cyclicSubgroups G) with hC_def
  have hC_pos : 0 < C := Group.natCard_cyclicSubgroups_pos
  have hD_pos : 0 < (p - 1) * C + 1 := Nat.succ_pos _
  have hhm : harmonicMean G = ((p ^ (n + 1) : ℕ) : ℚ) / (((p - 1) * C + 1 : ℕ) : ℚ) := by
    rw [harmonicMean_eq_of_isPGroup hp hG, hcard, ← hC_def, pow_succ']
    push_cast [Nat.cast_sub hp.one_le]
    ring
  have hdvd_iff : (∃ k : ℕ, harmonicMean G = k) ↔ (p - 1) * C + 1 ∣ p ^ (n + 1) := by
    rw [hhm]
    exact nat_div_eq_nat_iff hD_pos
  constructor
  · intro hnat
    have hdvd : (p - 1) * C + 1 ∣ p ^ (n + 1) := hdvd_iff.mp hnat
    obtain ⟨t, ht_le, ht_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    have ht_pos : 1 ≤ t := by
      by_contra ht0
      have ht_zero : t = 0 := by omega
      rw [ht_zero, pow_zero] at ht_eq
      have hp1 : 0 < p - 1 := by have := hp.two_le; omega
      have : 0 < (p - 1) * C := Nat.mul_pos hp1 hC_pos
      omega
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    have hC_sum : C = ∑ i ∈ Finset.range (s + 1), p ^ i := by
      have hgeom := geom_sum_mul_pred_add_one hp.one_le s
      have hmul : (p - 1) * C = (p - 1) * (∑ i ∈ Finset.range (s + 1), p ^ i) := by omega
      exact Nat.eq_of_mul_eq_mul_left (by have := hp.two_le; omega) hmul
    have hC_Icc : C = 1 + ∑ i ∈ Finset.Icc 1 s, p ^ i := by
      rw [hC_sum, sum_range_succ_eq_one_add_sum_Icc]
    by_cases hcyc : IsCyclic G
    · left
      refine ⟨s, hcyc, ?_⟩
      have hC_cyc : C = n + 1 := IsCyclic.natCard_cyclicSubgroups_of_card_prime_pow hp hcard
      have hn_eq : n = ∑ i ∈ Finset.Icc 1 s, p ^ i := by omega
      rw [hcard, hn_eq]
    · right
      have hC_mod : C % p = 1 := by
        obtain ⟨q, hq⟩ := dvd_sum_Icc_pow p s
        rw [hC_Icc, hq, add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hp.one_lt]
      by_cases hp2 : p = 2
      · subst hp2
        by_cases hmc : IsMaximalClassPGroup 2 G
        · have hn3 : 3 ≤ n := by
            by_contra hlt
            have hnotcomm := hmc.not_isMulCommutative
            interval_cases n
            · rw [pow_zero] at hcard
              have : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp hcard.le
              exact hcyc inferInstance
            · rw [pow_one] at hcard
              exact hcyc (isCyclic_of_prime_card hcard)
            · rcases hmc.nonempty_mulEquiv_two hcard with hD | hQ | ⟨h4, -⟩
              · obtain ⟨e⟩ := hD
                have hcomm : IsMulCommutative (DihedralGroup (2 ^ (2 - 1))) := ⟨⟨by decide⟩⟩
                exact hnotcomm ⟨⟨fun a b ↦
                  e.injective (by rw [map_mul, map_mul, hcomm.is_comm.comm])⟩⟩
              · obtain ⟨e⟩ := hQ
                have hcomm : IsMulCommutative (QuaternionGroup (2 ^ (2 - 2))) := ⟨⟨by decide⟩⟩
                exact hnotcomm ⟨⟨fun a b ↦
                  e.injective (by rw [map_mul, map_mul, hcomm.is_comm.comm])⟩⟩
              · omega
          have hC_pow : C + 1 = 2 ^ (s + 1) := by simpa using ht_eq
          rcases hmc.nonempty_mulEquiv_two hcard with hD | hQ | ⟨hn4, hSD⟩
          · obtain ⟨e⟩ := hD
            have hC_D : C = 2 ^ (n - 1) + n := by
              rw [hC_def, e.natCard_cyclicSubgroups_eq,
                DihedralGroup.natCard_cyclicSubgroups_two_pow (by omega)]
            by_cases hn3eq : n = 3
            · subst hn3eq
              exact ⟨e⟩
            · exfalso
              have hlt : n + 1 < 2 ^ (n - 1) := by
                have := add_four_lt_two_pow (n - 1) (by omega)
                omega
              have hlo : 2 ^ (n - 1) < 2 ^ (s + 1) := by omega
              have hhi : 2 ^ (s + 1) < 2 ^ (n - 1 + 1) := by
                rw [pow_succ]
                omega
              exact not_two_pow_between hlo hhi
          · exfalso
            obtain ⟨e⟩ := hQ
            have hC_Q : C = 2 ^ (n - 2) + n := by
              rw [hC_def, e.natCard_cyclicSubgroups_eq,
                QuaternionGroup.natCard_cyclicSubgroups_two_pow (by omega)]
            by_cases hn5 : 5 ≤ n
            · have hlt : n + 1 < 2 ^ (n - 2) := by
                have := add_four_lt_two_pow (n - 2) (by omega)
                omega
              have hlo : 2 ^ (n - 2) < 2 ^ (s + 1) := by omega
              have hhi : 2 ^ (s + 1) < 2 ^ (n - 2 + 1) := by
                rw [pow_succ]
                omega
              exact not_two_pow_between hlo hhi
            · interval_cases n
              · exact not_two_pow_between (a := 2) (t := s + 1) (by omega) (by omega)
              · exact not_two_pow_between (a := 3) (t := s + 1) (by omega) (by omega)
          · exfalso
            obtain ⟨e⟩ := hSD
            have hC_SD : C = 3 * 2 ^ (n - 3) + n := by
              rw [hC_def, e.natCard_cyclicSubgroups_eq, SemidihedralGroup.natCard_cyclicSubgroups]
              have h1 : n - 4 + 1 = n - 3 := by omega
              have h2 : n - 4 + 4 = n := by omega
              rw [h1, h2]
            by_cases hn6 : 6 ≤ n
            · have hlt : n + 1 < 2 ^ (n - 3) := by
                have := add_four_lt_two_pow (n - 3) (by omega)
                omega
              have hlo : 2 ^ (n - 2) < 2 ^ (s + 1) := by
                have hpow : 2 ^ (n - 2) = 2 * 2 ^ (n - 3) := by
                  rw [show n - 2 = (n - 3) + 1 by omega, pow_succ']
                omega
              have hhi : 2 ^ (s + 1) < 2 ^ (n - 2 + 1) := by
                have hpow : 2 ^ (n - 2 + 1) = 4 * 2 ^ (n - 3) := by
                  rw [show n - 2 + 1 = (n - 3) + 2 by omega, pow_add]
                  ring
                omega
              exact not_two_pow_between hlo hhi
            · interval_cases n
              · exact not_two_pow_between (a := 3) (t := s + 1) (by omega) (by omega)
              · exact not_two_pow_between (a := 4) (t := s + 1) (by omega) (by omega)
        · exfalso
          have heven : 2 ∣ C :=
            IsPGroup.even_natCard_cyclicSubgroups_of_not_isMaximalClass hG hcyc hmc
          omega
      · exfalso
        have hmod2 : C ≡ 2 [MOD p] :=
          IsPGroup.natCard_cyclicSubgroups_modEq_two_of_odd hp2 hG hcyc
        have hp3 : 3 ≤ p := by have := hp.two_le; omega
        have h2mod : 2 % p = 2 := Nat.mod_eq_of_lt (by omega)
        change C % p = 2 % p at hmod2
        omega
  · rintro (⟨s, hcyc, hcard_s⟩ | hD)
    · rw [hdvd_iff]
      have hn_eq : n = ∑ i ∈ Finset.Icc 1 s, p ^ i :=
        Nat.pow_right_injective hp.two_le (hcard.symm.trans hcard_s)
      have hC_cyc : C = n + 1 := IsCyclic.natCard_cyclicSubgroups_of_card_prime_pow hp hcard
      have hC_sum : C = ∑ i ∈ Finset.range (s + 1), p ^ i := by
        rw [hC_cyc, hn_eq, sum_range_succ_eq_one_add_sum_Icc, add_comm]
      rw [hC_sum, geom_sum_mul_pred_add_one hp.one_le s]
      have hs_le : s ≤ n := by rw [hn_eq]; exact le_sum_Icc_pow hp.one_le s
      exact pow_dvd_pow p (by omega)
    · obtain ⟨e⟩ := hD
      refine ⟨2, ?_⟩
      rw [harmonicMean_congr e, harmonicMean_dihedralGroup_four]
      norm_num

/-- A nontrivial finite $p$-group $G$ has integer harmonic mean of element orders if and only if
either $G$ is cyclic of order $p^{\sum_{i=1}^s p^i}$ for some $s \ge 1$ or $G \cong D_8$. -/
theorem exists_nat_eq_harmonicMean_iff_of_isPGroup_of_nontrivial
    {p : ℕ} (hp : p.Prime) {G : Type*} [Group G] [Finite G] [Nontrivial G] (hG : IsPGroup p G) :
    (∃ k : ℕ, harmonicMean G = k) ↔
      (∃ s : ℕ, 1 ≤ s ∧ IsCyclic G ∧ Nat.card G = p ^ (∑ i ∈ Finset.Icc 1 s, p ^ i)) ∨
        Nonempty (G ≃* DihedralGroup 4) := by
  rw [exists_nat_eq_harmonicMean_iff_of_isPGroup hp hG]
  constructor
  · rintro (⟨s, hcyc, hcard⟩ | hD)
    · left
      refine ⟨s, ?_, hcyc, hcard⟩
      by_contra hs0
      have hs : s = 0 := by omega
      rw [hs] at hcard
      simp only [Finset.Icc_eq_empty (by decide : ¬ (1 ≤ 0)), Finset.sum_empty, pow_zero] at hcard
      have hgt1 : 1 < Nat.card G := Finite.one_lt_card_iff_nontrivial.mpr ‹Nontrivial G›
      omega
    · exact Or.inr hD
  · rintro (⟨s, _, hcyc, hcard⟩ | hD)
    · exact Or.inl ⟨s, hcyc, hcard⟩
    · exact Or.inr hD

/-- The trivial group `Multiplicative PUnit` has harmonic mean $1$, realizing the $s = 0$ case of
the $p$-group classification. -/
theorem harmonicMean_multiplicative_punit :
    harmonicMean (Multiplicative PUnit) = 1 :=
  harmonicMean_of_subsingleton (Multiplicative PUnit)

/-- The dihedral group $D_8$ is the unique non-cyclic finite $p$-group with integer harmonic mean
of element orders. -/
theorem exists_nat_eq_harmonicMean_iff_dihedral_eight_of_not_isCyclic
    {p : ℕ} (hp : p.Prime) {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) (hnc : ¬ IsCyclic G) :
    (∃ k : ℕ, harmonicMean G = k) ↔ Nonempty (G ≃* DihedralGroup 4) := by
  rw [exists_nat_eq_harmonicMean_iff_of_isPGroup hp hG]
  exact ⟨fun h ↦ h.elim (fun ⟨_, hc, _⟩ ↦ absurd hc hnc) id, Or.inr⟩

end PGroupClassification

/-! ### 3. Dihedral Group Formula and Characterization of $D_8$ -/

section DihedralCharacterization

private def dihedralEquivSum (n : ℕ) : DihedralGroup n ≃ ZMod n ⊕ ZMod n where
  toFun
    | DihedralGroup.r i => Sum.inl i
    | DihedralGroup.sr i => Sum.inr i
  invFun
    | Sum.inl i => DihedralGroup.r i
    | Sum.inr i => DihedralGroup.sr i
  left_inv g := by cases g <;> rfl
  right_inv x := by rcases x with i | i <;> rfl

private lemma orderOf_dihedral_r (n : ℕ) (i : ZMod n) :
    orderOf (DihedralGroup.r i) = orderOf (Multiplicative.ofAdd i) := by
  let f : Multiplicative (ZMod n) →* DihedralGroup n :=
    { toFun := fun x ↦ DihedralGroup.r (Multiplicative.toAdd x)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hf : Function.Injective f := fun x y h ↦
    Multiplicative.toAdd.injective (DihedralGroup.r.inj h)
  exact orderOf_injective f hf (Multiplicative.ofAdd i)

private lemma orderOf_dihedral_sr (n : ℕ) (i : ZMod n) :
    orderOf (DihedralGroup.sr i) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine orderOf_eq_prime ?_ ?_
  · rw [sq, DihedralGroup.sr_mul_sr, sub_self]; rfl
  · intro h
    cases h

private lemma invOrderSum_dihedralGroup_eq {n : ℕ} (hn : 1 ≤ n) :
    Monoid.invOrderSum (DihedralGroup n) = Nat.cyclicInvOrderSum n + (n : ℚ) / 2 := by
  have : NeZero n := ⟨by omega⟩
  rw [Monoid.invOrderSum_eq_sum]
  rw [← Equiv.sum_comp (dihedralEquivSum n).symm, Fintype.sum_sum_type]
  have h1 : ∑ i : ZMod n, (1 : ℚ) / (orderOf ((dihedralEquivSum n).symm (Sum.inl i)) : ℚ) =
      Nat.cyclicInvOrderSum n := by
    rw [Nat.cyclicInvOrderSum_def, Monoid.invOrderSum_eq_sum]
    rw [← Equiv.sum_comp Multiplicative.ofAdd]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (1 : ℚ) / (orderOf (DihedralGroup.r i) : ℚ) = _
    rw [orderOf_dihedral_r]
  have h2 : ∑ i : ZMod n, (1 : ℚ) / (orderOf ((dihedralEquivSum n).symm (Sum.inr i)) : ℚ) =
      (n : ℚ) / 2 := by
    have hconst : ∀ i : ZMod n,
        (1 : ℚ) / (orderOf ((dihedralEquivSum n).symm (Sum.inr i)) : ℚ) = (1 : ℚ) / 2 := by
      intro i
      change (1 : ℚ) / (orderOf (DihedralGroup.sr i) : ℚ) = _
      rw [orderOf_dihedral_sr]
      norm_num
    rw [Finset.sum_congr rfl fun i _ ↦ hconst i, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul]
    ring
  rw [h1, h2]

/-- Exact harmonic mean formula for finite dihedral groups: for every $n \ge 1$,
$h_m(D_{2n}) = \frac{2n}{m(C_n) + n / 2}$. -/
theorem harmonicMean_dihedralGroup_eq {n : ℕ} (hn : 1 ≤ n) :
    harmonicMean (DihedralGroup n) =
      (2 * (n : ℚ)) / (Nat.cyclicInvOrderSum n + (n : ℚ) / 2) := by
  have : NeZero n := ⟨by omega⟩
  rw [harmonicMean_eq_div, invOrderSum_dihedralGroup_eq hn, Nat.card_eq_fintype_card,
    DihedralGroup.card, Nat.cast_mul, Nat.cast_ofNat]

private lemma bernoulli_factor_lt {p e : ℕ} (hp : 2 ≤ p) (he : 1 ≤ e) :
    (p - 1) * (e + 1) + 1 < p ^ (e + 1) := by
  induction e with
  | zero => omega
  | succ e ih =>
    by_cases he1 : 1 ≤ e
    · have hih := ih he1
      rw [pow_succ']
      have hge1 : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ _ (by omega)
      have hmul : (p - 1) * 1 ≤ (p - 1) * p ^ (e + 1) := Nat.mul_le_mul_left _ hge1
      have hstep : p * p ^ (e + 1) = (p - 1) * p ^ (e + 1) + p ^ (e + 1) := by
        rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
      nlinarith
    · have he0 : e = 0 := by omega
      subst he0
      change (p - 1) * 2 + 1 < p ^ 2
      have hsq : p ^ 2 = p * p := sq p
      have hsub : (p - 1) + 1 = p := by omega
      nlinarith

private lemma five_factor_lt_two_pow {p e : ℕ} (hp : 5 ≤ p) (he : 1 ≤ e) :
    5 * ((p - 1) * (e + 1) + 1) < 2 * p ^ (e + 1) := by
  induction e with
  | zero => omega
  | succ e ih =>
    by_cases he1 : 1 ≤ e
    · have hih := ih he1
      rw [pow_succ']
      have hge25 : 25 ≤ p ^ (e + 1) := by
        calc
          25 = 5 ^ 2 := by decide
          _ ≤ p ^ (e + 1) := Nat.pow_le_pow_left hp 2 |>.trans
            (Nat.pow_le_pow_right (by omega) (by omega))
      have hstep : p * p ^ (e + 1) = (p - 1) * p ^ (e + 1) + p ^ (e + 1) := by
        rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
      nlinarith
    · have he0 : e = 0 := by omega
      subst he0
      change 5 * ((p - 1) * 2 + 1) < 2 * p ^ 2
      have hsq : p ^ 2 = p * p := sq p
      have hsub : (p - 1) + 1 = p := by omega
      nlinarith

private lemma two_add_le_two_pow : ∀ e : ℕ, 2 ≤ e → e + 2 ≤ 2 ^ e := by
  intro e he
  induction e with
  | zero => omega
  | succ e ih =>
    by_cases he2 : 2 ≤ e
    · have := ih he2; rw [pow_succ]; omega
    · have he1 : e = 1 := by omega
      subst he1; decide

private lemma two_add_lt_two_pow : ∀ e : ℕ, 3 ≤ e → e + 2 < 2 ^ e := by
  intro e he
  induction e with
  | zero => omega
  | succ e ih =>
    by_cases he3 : 3 ≤ e
    · have := ih he3; rw [pow_succ]; omega
    · have he2 : e = 2 := by omega
      subst he2; decide

private lemma two_mul_add_three_lt_two_mul_three_pow : ∀ e : ℕ, 1 ≤ e → 2 * e + 3 < 2 * 3 ^ e := by
  intro e he
  induction e with
  | zero => omega
  | succ e ih =>
    by_cases he1 : 1 ≤ e
    · have := ih he1; rw [pow_succ]; omega
    · have he0 : e = 0 := by omega
      subst he0; decide

private lemma two_mul_add_three_lt_three_pow : ∀ e : ℕ, 2 ≤ e → 2 * e + 3 < 3 ^ e := by
  intro e he
  induction e with
  | zero => omega
  | succ e ih =>
    by_cases he2 : 2 ≤ e
    · have := ih he2; rw [pow_succ]; omega
    · have he1 : e = 1 := by omega
      subst he1; decide

private lemma two_mul_add_two_le_three_mul_two_pow : ∀ e : ℕ, 1 ≤ e → 2 * (e + 2) ≤ 3 * 2 ^ e := by
  intro e he
  induction e with
  | zero => omega
  | succ e ih =>
    by_cases he1 : 1 ≤ e
    · have := ih he1; rw [pow_succ]; omega
    · have he0 : e = 0 := by omega
      subst he0; decide

private lemma three_mul_lin_le_five_mul_three_pow :
    ∀ e : ℕ, 1 ≤ e → 3 * (2 * e + 3) ≤ 5 * 3 ^ e := by
  intro e he
  induction e with
  | zero => omega
  | succ e ih =>
    by_cases he1 : 1 ≤ e
    · have := ih he1; rw [pow_succ]; omega
    · have he0 : e = 0 := by omega
      subst he0; decide

private lemma prod_lt_prod_of_lt_of_nonempty {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f g : ι → ℕ} (hpos : ∀ i ∈ s, 0 < f i) (hlt : ∀ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hlt a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have hlt_a : f a < g a := hlt a (Finset.mem_cons_self a t)
    have hlt_t : ∏ i ∈ t, f i < ∏ i ∈ t, g i :=
      ih (fun i hi ↦ hpos i (Finset.mem_cons_of_mem hi))
        (fun i hi ↦ hlt i (Finset.mem_cons_of_mem hi))
    exact Nat.mul_lt_mul_of_lt_of_lt hlt_a hlt_t

private lemma cyclicInvOrderSum_mul_prod_primeFactors {n : ℕ} (hn : 1 ≤ n) :
    Nat.cyclicInvOrderSum n * (∏ p ∈ n.primeFactors, (p : ℚ)) =
      ((∏ p ∈ n.primeFactors, ((p - 1) * (n.factorization p + 1) + 1) : ℕ) : ℚ) := by
  rw [Nat.cyclicInvOrderSum_eq_prod_primeFactors hn, ← Finset.prod_mul_distrib, Nat.cast_prod]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hprime.ne_zero
  rw [hprime.cyclicInvOrderSum_pow (n.factorization p)]
  push_cast [Nat.cast_sub hprime.one_le]
  field_simp [hp0]
  ring

private lemma mul_prod_primeFactors_eq_prod_pow_succ {n : ℕ} (hn : 1 ≤ n) :
    n * (∏ p ∈ n.primeFactors, p) = ∏ p ∈ n.primeFactors, p ^ (n.factorization p + 1) := by
  conv_lhs =>
    arg 1
    rw [← Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)]
  rw [Finsupp.prod, Nat.support_factorization, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [pow_succ]

private lemma prime_mem_primeFactors_of_dvd_prod_pow {n q : ℕ} (hq : q.Prime)
    (hdvd : q ∣ ∏ p ∈ n.primeFactors, p ^ (n.factorization p + 1)) :
    q ∈ n.primeFactors := by
  obtain ⟨p, hp, hqp⟩ := hq.prime.exists_mem_finset_dvd hdvd
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hqp' : q ∣ p := hq.dvd_of_dvd_pow hqp
  have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp_prime).mp hqp'
  exact heq ▸ hp

private lemma dihedral_case_two {n : ℕ} (hn : 1 ≤ n)
    (heq : 2 * ∏ p ∈ n.primeFactors, ((p - 1) * (n.factorization p + 1) + 1) =
      ∏ p ∈ n.primeFactors, p ^ (n.factorization p + 1)) : n = 4 := by
  set S := n.primeFactors
  have h2_mem : 2 ∈ S := prime_mem_primeFactors_of_dvd_prod_pow Nat.prime_two ⟨_, heq.symm⟩
  set e₂ := n.factorization 2
  have he₂_pos : 1 ≤ e₂ := Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by omega)
    (Nat.dvd_of_mem_primeFactors h2_mem)
  set S' := S.erase 2
  have hLHS : ∏ p ∈ S, ((p - 1) * (n.factorization p + 1) + 1) =
      (e₂ + 2) * ∏ p ∈ S', ((p - 1) * (n.factorization p + 1) + 1) := by
    rw [← Finset.mul_prod_erase S _ h2_mem]
    congr 1
    omega
  have hRHS : ∏ p ∈ S, p ^ (n.factorization p + 1) =
      2 ^ (e₂ + 1) * ∏ p ∈ S', p ^ (n.factorization p + 1) := by
    rw [← Finset.mul_prod_erase S _ h2_mem]
  have hstep1 : (e₂ + 2) * ∏ p ∈ S', ((p - 1) * (n.factorization p + 1) + 1) =
      2 ^ e₂ * ∏ p ∈ S', p ^ (n.factorization p + 1) := by
    rw [hLHS, hRHS, pow_succ'] at heq
    linarith
  have hS'_lt : ∀ p ∈ S',
      (p - 1) * (n.factorization p + 1) + 1 < p ^ (n.factorization p + 1) := by
    intro p hp
    have hpm : p ∈ S := Finset.erase_subset 2 S hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hpm
    have hepos : 1 ≤ n.factorization p :=
      hprime.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hpm)
    exact bernoulli_factor_lt hprime.two_le hepos
  by_cases hS'_emp : S' = ∅
  · simp only [hS'_emp, Finset.prod_empty, mul_one] at hstep1
    have he₂_eq : e₂ = 2 := by
      by_contra hne
      by_cases hlt : e₂ < 2
      · have he1 : e₂ = 1 := by omega
        rw [he1] at hstep1
        norm_num at hstep1
      · have hge3 : 3 ≤ e₂ := by omega
        have := two_add_lt_two_pow e₂ hge3
        omega
    have hS_sing : S = {2} := by
      ext p
      simp only [Finset.mem_singleton]
      constructor
      · intro hp
        by_contra hne2
        have : p ∈ S' := Finset.mem_erase.mpr ⟨hne2, hp⟩
        rw [hS'_emp] at this
        exact Finset.notMem_empty p this
      · rintro rfl; exact h2_mem
    have hfac := Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
    rw [Finsupp.prod, Nat.support_factorization, show n.primeFactors = {2} from hS_sing,
      Finset.prod_singleton] at hfac
    rw [← hfac, show n.factorization 2 = 2 from he₂_eq]
    norm_num
  · exfalso
    have hS'_ne : S'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS'_emp
    have hprod_lt : ∏ p ∈ S', ((p - 1) * (n.factorization p + 1) + 1) <
        ∏ p ∈ S', p ^ (n.factorization p + 1) :=
      prod_lt_prod_of_lt_of_nonempty hS'_ne (fun _ _ ↦ Nat.succ_pos _) hS'_lt
    have he₂_eq1 : e₂ = 1 := by
      by_contra hne1
      have hge2 : 2 ≤ e₂ := by omega
      have hle := two_add_le_two_pow e₂ hge2
      have hstrict : (e₂ + 2) * ∏ p ∈ S', ((p - 1) * (n.factorization p + 1) + 1) <
          2 ^ e₂ * ∏ p ∈ S', p ^ (n.factorization p + 1) :=
        calc
          (e₂ + 2) * ∏ p ∈ S', ((p - 1) * (n.factorization p + 1) + 1)
              ≤ 2 ^ e₂ * ∏ p ∈ S', ((p - 1) * (n.factorization p + 1) + 1) :=
                Nat.mul_le_mul_right _ hle
          _ < 2 ^ e₂ * ∏ p ∈ S', p ^ (n.factorization p + 1) :=
                Nat.mul_lt_mul_of_pos_left hprod_lt (by positivity)
      omega
    rw [he₂_eq1] at hstep1
    have h3_dvd : 3 ∣ 2 * ∏ p ∈ S', p ^ (n.factorization p + 1) :=
      ⟨∏ p ∈ S', ((p - 1) * (n.factorization p + 1) + 1), by omega⟩
    have h3_dvd' : 3 ∣ ∏ p ∈ S', p ^ (n.factorization p + 1) :=
      ((by decide : Nat.Prime 3).dvd_mul.mp h3_dvd).resolve_left (by decide)
    have h3_mem : 3 ∈ S' := by
      obtain ⟨p, hp, h3p⟩ := (by decide : Nat.Prime 3).prime.exists_mem_finset_dvd h3_dvd'
      have hp_prime := Nat.prime_of_mem_primeFactors (Finset.erase_subset 2 S hp)
      have h3p' := (by decide : Nat.Prime 3).dvd_of_dvd_pow h3p
      have heq3 : 3 = p := (Nat.prime_dvd_prime_iff_eq (by decide) hp_prime).mp h3p'
      exact heq3 ▸ hp
    set e₃ := n.factorization 3
    have he₃_pos : 1 ≤ e₃ :=
      (by decide : Nat.Prime 3).factorization_pos_of_dvd (by omega)
        (Nat.dvd_of_mem_primeFactors (Finset.erase_subset 2 S h3_mem))
    set S'' := S'.erase 3
    have hL3 : ∏ p ∈ S', ((p - 1) * (n.factorization p + 1) + 1) =
        (2 * e₃ + 3) * ∏ p ∈ S'', ((p - 1) * (n.factorization p + 1) + 1) := by
      rw [← Finset.mul_prod_erase S' _ h3_mem]
      congr 1
    have hR3 : ∏ p ∈ S', p ^ (n.factorization p + 1) =
        3 ^ (e₃ + 1) * ∏ p ∈ S'', p ^ (n.factorization p + 1) := by
      rw [← Finset.mul_prod_erase S' _ h3_mem]
    have hstep2 : (2 * e₃ + 3) * ∏ p ∈ S'', ((p - 1) * (n.factorization p + 1) + 1) =
        2 * 3 ^ e₃ * ∏ p ∈ S'', p ^ (n.factorization p + 1) := by
      rw [hL3, hR3, pow_one, pow_succ' 3 e₃] at hstep1
      linarith
    have hprod_le : ∏ p ∈ S'', ((p - 1) * (n.factorization p + 1) + 1) ≤
        ∏ p ∈ S'', p ^ (n.factorization p + 1) :=
      Finset.prod_le_prod fun p hp ↦ (hS'_lt p (Finset.erase_subset 3 S' hp)).le
    have hprod_pos : 0 < ∏ p ∈ S'', ((p - 1) * (n.factorization p + 1) + 1) :=
      Finset.prod_pos fun _ _ ↦ Nat.succ_pos _
    have h3lt := two_mul_add_three_lt_two_mul_three_pow e₃ he₃_pos
    have hstrict : (2 * e₃ + 3) * ∏ p ∈ S'', ((p - 1) * (n.factorization p + 1) + 1) <
        2 * 3 ^ e₃ * ∏ p ∈ S'', p ^ (n.factorization p + 1) :=
      calc
        (2 * e₃ + 3) * ∏ p ∈ S'', ((p - 1) * (n.factorization p + 1) + 1)
            < 2 * 3 ^ e₃ * ∏ p ∈ S'', ((p - 1) * (n.factorization p + 1) + 1) :=
              Nat.mul_lt_mul_of_pos_right h3lt hprod_pos
        _ ≤ 2 * 3 ^ e₃ * ∏ p ∈ S'', p ^ (n.factorization p + 1) :=
              Nat.mul_le_mul_left _ hprod_le
    omega

private lemma dihedral_case_three {n : ℕ} (hn : 1 ≤ n)
    (heq : 6 * ∏ p ∈ n.primeFactors, ((p - 1) * (n.factorization p + 1) + 1) =
      ∏ p ∈ n.primeFactors, p ^ (n.factorization p + 1)) : False := by
  set S := n.primeFactors
  have h2_mem : 2 ∈ S := prime_mem_primeFactors_of_dvd_prod_pow Nat.prime_two
    ⟨3 * ∏ p ∈ S, ((p - 1) * (n.factorization p + 1) + 1), by linarith⟩
  have h3_mem : 3 ∈ S := prime_mem_primeFactors_of_dvd_prod_pow (by decide)
    ⟨2 * ∏ p ∈ S, ((p - 1) * (n.factorization p + 1) + 1), by linarith⟩
  have h3_mem' : 3 ∈ S.erase 2 := Finset.mem_erase.mpr ⟨by decide, h3_mem⟩
  set e₂ := n.factorization 2
  set e₃ := n.factorization 3
  have he₂_pos : 1 ≤ e₂ :=
    Nat.prime_two.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors h2_mem)
  have he₃_pos : 1 ≤ e₃ :=
    (by decide : Nat.Prime 3).factorization_pos_of_dvd (by omega)
      (Nat.dvd_of_mem_primeFactors h3_mem)
  set S' := (S.erase 2).erase 3
  have hLHS : ∏ p ∈ S, ((p - 1) * (n.factorization p + 1) + 1) =
      (e₂ + 2) * (2 * e₃ + 3) * ∏ p ∈ S', ((p - 1) * (n.factorization p + 1) + 1) := by
    rw [← Finset.mul_prod_erase S _ h2_mem, ← Finset.mul_prod_erase (S.erase 2) _ h3_mem']
    have h2 : (2 - 1) * (e₂ + 1) + 1 = e₂ + 2 := by omega
    have h3 : (3 - 1) * (e₃ + 1) + 1 = 2 * e₃ + 3 := by omega
    rw [h2, h3, mul_assoc]
  have hRHS : ∏ p ∈ S, p ^ (n.factorization p + 1) =
      2 ^ (e₂ + 1) * 3 ^ (e₃ + 1) * ∏ p ∈ S', p ^ (n.factorization p + 1) := by
    rw [← Finset.mul_prod_erase S _ h2_mem, ← Finset.mul_prod_erase (S.erase 2) _ h3_mem',
      mul_assoc]
  have hmain : (e₂ + 2) * (2 * e₃ + 3) * ∏ p ∈ S', ((p - 1) * (n.factorization p + 1) + 1) =
      2 ^ e₂ * 3 ^ e₃ * ∏ p ∈ S', p ^ (n.factorization p + 1) := by
    rw [hLHS, hRHS, pow_succ' 2 e₂, pow_succ' 3 e₃] at heq
    linarith
  by_cases hS'_emp : S' = ∅
  · simp only [hS'_emp, Finset.prod_empty, mul_one] at hmain
    by_cases he₂1 : e₂ = 1
    · rw [he₂1, pow_one] at hmain
      have hodd : (3 * (2 * e₃ + 3)) % 2 = 1 := by omega
      have heven : (2 * 3 ^ e₃) % 2 = 0 := by omega
      omega
    · by_cases he₃1 : e₃ = 1
      · rw [he₃1, pow_one] at hmain
        have h5 : 5 ∣ 2 ^ e₂ * 3 := ⟨e₂ + 2, by linarith⟩
        rcases (by decide : Nat.Prime 5).dvd_mul.mp h5 with h52 | h53
        · have : 5 ∣ 2 := (by decide : Nat.Prime 5).dvd_of_dvd_pow h52
          omega
        · omega
      · have h2le := two_add_le_two_pow e₂ (by omega)
        have h3lt := two_mul_add_three_lt_three_pow e₃ (by omega)
        have hlt : (e₂ + 2) * (2 * e₃ + 3) < 2 ^ e₂ * 3 ^ e₃ :=
          calc
            (e₂ + 2) * (2 * e₃ + 3) ≤ 2 ^ e₂ * (2 * e₃ + 3) := Nat.mul_le_mul_right _ h2le
            _ < 2 ^ e₂ * 3 ^ e₃ := Nat.mul_lt_mul_of_pos_left h3lt (by positivity)
        omega
  · obtain ⟨q, hq_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hS'_emp
    have hq_ne3 : q ≠ 3 := (Finset.mem_erase.mp hq_mem).1
    have hq_er2 : q ∈ S.erase 2 := (Finset.mem_erase.mp hq_mem).2
    have hq_ne2 : q ≠ 2 := (Finset.mem_erase.mp hq_er2).1
    have hq_S : q ∈ S := (Finset.mem_erase.mp hq_er2).2
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_S
    have hq_ge5 : 5 ≤ q := by
      have h2 := hq_prime.two_le
      by_contra hlt
      interval_cases q
      · exact hq_ne2 rfl
      · exact hq_ne3 rfl
      · exact absurd hq_prime (by decide)
    have hqe_pos : 1 ≤ n.factorization q :=
      hq_prime.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq_S)
    have hq_lt : 5 * ((q - 1) * (n.factorization q + 1) + 1) < 2 * q ^ (n.factorization q + 1) :=
      five_factor_lt_two_pow hq_ge5 hqe_pos
    have hrest_le : ∏ p ∈ S'.erase q, ((p - 1) * (n.factorization p + 1) + 1) ≤
        ∏ p ∈ S'.erase q, p ^ (n.factorization p + 1) := by
      refine Finset.prod_le_prod fun p hp ↦ ?_
      have hpS : p ∈ S :=
        Finset.erase_subset 2 S (Finset.erase_subset 3 (S.erase 2) (Finset.erase_subset q S' hp))
      have hp_prime := Nat.prime_of_mem_primeFactors hpS
      have hpe_pos := hp_prime.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hpS)
      exact (bernoulli_factor_lt hp_prime.two_le hpe_pos).le
    have hrest_pos : 0 < ∏ p ∈ S'.erase q, ((p - 1) * (n.factorization p + 1) + 1) :=
      Finset.prod_pos fun _ _ ↦ Nat.succ_pos _
    have hprod_lt : 5 * ∏ p ∈ S', ((p - 1) * (n.factorization p + 1) + 1) <
        2 * ∏ p ∈ S', p ^ (n.factorization p + 1) := by
      rw [← Finset.mul_prod_erase S' _ hq_mem, ← Finset.mul_prod_erase S' _ hq_mem,
        ← mul_assoc, ← mul_assoc]
      calc
        5 * ((q - 1) * (n.factorization q + 1) + 1) *
            ∏ p ∈ S'.erase q, ((p - 1) * (n.factorization p + 1) + 1)
          < 2 * q ^ (n.factorization q + 1) *
              ∏ p ∈ S'.erase q, ((p - 1) * (n.factorization p + 1) + 1) :=
            Nat.mul_lt_mul_of_pos_right hq_lt hrest_pos
        _ ≤ 2 * q ^ (n.factorization q + 1) *
              ∏ p ∈ S'.erase q, p ^ (n.factorization p + 1) :=
            Nat.mul_le_mul_left _ hrest_le
    have h23_le : 2 * (e₂ + 2) * (2 * e₃ + 3) ≤ 5 * (2 ^ e₂ * 3 ^ e₃) := by
      have h2 := two_mul_add_two_le_three_mul_two_pow e₂ he₂_pos
      have h3 := three_mul_lin_le_five_mul_three_pow e₃ he₃_pos
      have h6 : 3 * (2 * (e₂ + 2) * (2 * e₃ + 3)) ≤ 3 * (5 * (2 ^ e₂ * 3 ^ e₃)) := by
        calc
          3 * (2 * (e₂ + 2) * (2 * e₃ + 3)) = (2 * (e₂ + 2)) * (3 * (2 * e₃ + 3)) := by ring
          _ ≤ (3 * 2 ^ e₂) * (5 * 3 ^ e₃) := Nat.mul_le_mul h2 h3
          _ = 3 * (5 * (2 ^ e₂ * 3 ^ e₃)) := by ring
      omega
    have h23_pos : 0 < 2 ^ e₂ * 3 ^ e₃ := by positivity
    have hcontra : 2 * ((e₂ + 2) * (2 * e₃ + 3) *
        ∏ p ∈ S', ((p - 1) * (n.factorization p + 1) + 1)) <
        2 * (2 ^ e₂ * 3 ^ e₃ * ∏ p ∈ S', p ^ (n.factorization p + 1)) := by
      calc
        2 * ((e₂ + 2) * (2 * e₃ + 3) * ∏ p ∈ S', ((p - 1) * (n.factorization p + 1) + 1))
            = (2 * (e₂ + 2) * (2 * e₃ + 3)) *
                ∏ p ∈ S', ((p - 1) * (n.factorization p + 1) + 1) := by ring
        _ ≤ (5 * (2 ^ e₂ * 3 ^ e₃)) *
              ∏ p ∈ S', ((p - 1) * (n.factorization p + 1) + 1) :=
            Nat.mul_le_mul_right _ h23_le
        _ = (2 ^ e₂ * 3 ^ e₃) * (5 * ∏ p ∈ S', ((p - 1) * (n.factorization p + 1) + 1)) := by
            ring
        _ < (2 ^ e₂ * 3 ^ e₃) * (2 * ∏ p ∈ S', p ^ (n.factorization p + 1)) :=
            Nat.mul_lt_mul_of_pos_left hprod_lt h23_pos
        _ = 2 * (2 ^ e₂ * 3 ^ e₃ * ∏ p ∈ S', p ^ (n.factorization p + 1)) := by ring
    omega

/-- Among finite dihedral groups $D_{2n}$ ($n \ge 1$), $D_8$ ($n = 4$) is the unique dihedral
group with integer harmonic mean of element orders. -/
theorem dihedralGroup_harmonicMean_mem_nat_iff {n : ℕ} (hn : 1 ≤ n) :
    (∃ k : ℕ, harmonicMean (DihedralGroup n) = k) ↔ n = 4 := by
  constructor
  · rintro ⟨k, hk⟩
    have : NeZero n := ⟨by omega⟩
    have hk_pos : 1 ≤ k := by
      have hpos : (0 : ℚ) < harmonicMean (DihedralGroup n) := harmonicMean_pos (DihedralGroup n)
      rw [hk] at hpos
      have : 0 < k := by exact_mod_cast hpos
      omega
    have hm_pos : 0 < Nat.cyclicInvOrderSum n := Nat.cyclicInvOrderSum_pos hn
    have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn
    have hden_pos : (0 : ℚ) < Nat.cyclicInvOrderSum n + (n : ℚ) / 2 := by positivity
    rw [harmonicMean_dihedralGroup_eq hn] at hk
    have hk_lt4 : k < 4 := by
      have hlt : (k : ℚ) < 4 := by
        rw [← hk, div_lt_iff₀ hden_pos]
        linarith
      exact_mod_cast hlt
    have hmul_eq : (k : ℚ) * (Nat.cyclicInvOrderSum n + (n : ℚ) / 2) = 2 * (n : ℚ) := by
      have := (div_eq_iff hden_pos.ne').mp hk
      linarith
    interval_cases k
    · exfalso
      have hm_le : Nat.cyclicInvOrderSum n ≤ (n : ℚ) := by
        rw [Nat.cyclicInvOrderSum_def]
        have := Monoid.invOrderSum_le_card (Multiplicative (ZMod n))
        rwa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at this
      linarith
    · have h2m : 2 * Nat.cyclicInvOrderSum n = (n : ℚ) := by linarith
      have hprod_eq :
          2 * (Nat.cyclicInvOrderSum n * ∏ p ∈ n.primeFactors, (p : ℚ)) =
            (n : ℚ) * ∏ p ∈ n.primeFactors, (p : ℚ) := by
        rw [← mul_assoc, h2m]
      rw [cyclicInvOrderSum_mul_prod_primeFactors hn] at hprod_eq
      have hrhs_cast : (n : ℚ) * ∏ p ∈ n.primeFactors, (p : ℚ) =
          ((∏ p ∈ n.primeFactors, p ^ (n.factorization p + 1) : ℕ) : ℚ) := by
        rw [← mul_prod_primeFactors_eq_prod_pow_succ hn, Nat.cast_mul, Nat.cast_prod]
      rw [hrhs_cast] at hprod_eq
      have hnat : 2 * ∏ p ∈ n.primeFactors, ((p - 1) * (n.factorization p + 1) + 1) =
          ∏ p ∈ n.primeFactors, p ^ (n.factorization p + 1) := by
        exact_mod_cast hprod_eq
      exact dihedral_case_two hn hnat
    · exfalso
      have h6m : 6 * Nat.cyclicInvOrderSum n = (n : ℚ) := by linarith
      have hprod_eq :
          6 * (Nat.cyclicInvOrderSum n * ∏ p ∈ n.primeFactors, (p : ℚ)) =
            (n : ℚ) * ∏ p ∈ n.primeFactors, (p : ℚ) := by
        rw [← mul_assoc, h6m]
      rw [cyclicInvOrderSum_mul_prod_primeFactors hn] at hprod_eq
      have hrhs_cast : (n : ℚ) * ∏ p ∈ n.primeFactors, (p : ℚ) =
          ((∏ p ∈ n.primeFactors, p ^ (n.factorization p + 1) : ℕ) : ℚ) := by
        rw [← mul_prod_primeFactors_eq_prod_pow_succ hn, Nat.cast_mul, Nat.cast_prod]
      rw [hrhs_cast] at hprod_eq
      have hnat : 6 * ∏ p ∈ n.primeFactors, ((p - 1) * (n.factorization p + 1) + 1) =
          ∏ p ∈ n.primeFactors, p ^ (n.factorization p + 1) := by
        exact_mod_cast hprod_eq
      exact dihedral_case_three hn hnat
  · rintro rfl
    exact ⟨2, by rw [harmonicMean_dihedralGroup_four]; norm_num⟩

/-- Positive-integer formulation of the dihedral characterization covering all $n \in \mathbb{N}$
(including the infinite dihedral group $D_\infty = \mathrm{DihedralGroup}\ 0$, whose totalized
harmonic mean is $0$). -/
theorem dihedralGroup_harmonicMean_pos_mem_nat_iff (n : ℕ) :
    (∃ k : ℕ, 0 < k ∧ harmonicMean (DihedralGroup n) = k) ↔ n = 4 := by
  by_cases hn0 : n = 0
  · subst hn0
    have : Infinite (DihedralGroup 0) :=
      Infinite.of_injective DihedralGroup.r fun _ _ h ↦ DihedralGroup.r.inj h
    simp only [harmonicMean_of_infinite, OfNat.zero_ne_ofNat, iff_false, not_exists, not_and]
    intro k hk h0
    have : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    exact this h0.symm
  · have hn : 1 ≤ n := by omega
    have : NeZero n := ⟨hn0⟩
    rw [← exists_nat_eq_harmonicMean_iff_pos (DihedralGroup n)]
    exact dihedralGroup_harmonicMean_mem_nat_iff hn

end DihedralCharacterization

/-! ### 4. Coprime Direct Products and Non-Nilpotent Example $\mathrm{SL}(2, 3) \times C_{7^7}$ -/

section ProductConstructions

/-- A finite direct product of finite groups of pairwise coprime orders, each having integer
harmonic mean of element orders, also has integer harmonic mean of element orders. -/
theorem harmonicMean_pi_mem_nat_of_pairwise_coprime {ι : Type*} [Finite ι]
    {P : ι → Type*} [∀ i, Group (P i)] [∀ i, Finite (P i)]
    (hcop : Pairwise fun i j ↦ (Nat.card (P i)).Coprime (Nat.card (P j)))
    (hmem : ∀ i, ∃ k : ℕ, harmonicMean (P i) = k) :
    ∃ k : ℕ, harmonicMean (∀ i, P i) = k := by
  classical
  let _ := Fintype.ofFinite ι
  choose f hf using hmem
  refine ⟨∏ i, f i, ?_⟩
  rw [harmonicMean_pi_of_pairwise_coprime hcop, Nat.cast_prod]
  exact Finset.prod_congr rfl fun i _ ↦ hf i

private abbrev SL23 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)
private abbrev Mat23 := ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3
private abbrev SL23Tuple := {t : Mat23 // t.1 * t.2.2.2 - t.2.1 * t.2.2.1 = 1}

private def matMul (x y : Mat23) : Mat23 :=
  (x.1 * y.1 + x.2.1 * y.2.2.1, x.1 * y.2.1 + x.2.1 * y.2.2.2,
   x.2.2.1 * y.1 + x.2.2.2 * y.2.2.1, x.2.2.1 * y.2.1 + x.2.2.2 * y.2.2.2)

private def matPow (x : Mat23) : ℕ → Mat23
  | 0 => (1, 0, 0, 1)
  | k + 1 => matMul (matPow x k) x

private def sl23Order (t : Mat23) : ℕ :=
  if t = (1, 0, 0, 1) then 1
  else if matPow t 2 = (1, 0, 0, 1) then 2
  else if matPow t 3 = (1, 0, 0, 1) then 3
  else if matPow t 4 = (1, 0, 0, 1) then 4
  else 6

private def mkMat23 (a b c d : ZMod 3) : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d

private def sl23Equiv : SL23 ≃ SL23Tuple where
  toFun g := ⟨(g.1 0 0, g.1 0 1, g.1 1 0, g.1 1 1), by
    have h := g.2
    rw [Matrix.det_fin_two] at h
    exact h⟩
  invFun t := ⟨mkMat23 t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2, by
    rw [Matrix.det_fin_two]
    exact t.2⟩
  left_inv g := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  right_inv t := by
    rcases t with ⟨⟨a, b, c, d⟩, h⟩
    rfl

private lemma sl23Equiv_one : (sl23Equiv 1).1 = (1, 0, 0, 1) := rfl

private lemma sl23Equiv_mul (g h : SL23) :
    (sl23Equiv (g * h)).1 = matMul (sl23Equiv g).1 (sl23Equiv h).1 := by
  change ((g.1 * h.1) 0 0, (g.1 * h.1) 0 1, (g.1 * h.1) 1 0, (g.1 * h.1) 1 1) =
    (g.1 0 0 * h.1 0 0 + g.1 0 1 * h.1 1 0, g.1 0 0 * h.1 0 1 + g.1 0 1 * h.1 1 1,
     g.1 1 0 * h.1 0 0 + g.1 1 1 * h.1 1 0, g.1 1 0 * h.1 0 1 + g.1 1 1 * h.1 1 1)
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma sl23Equiv_pow (g : SL23) (k : ℕ) :
    (sl23Equiv (g ^ k)).1 = matPow (sl23Equiv g).1 k := by
  induction k with
  | zero => exact sl23Equiv_one
  | succ k ih =>
    rw [pow_succ, sl23Equiv_mul, ih]
    rfl

private lemma sl23Order_pos (t : Mat23) : 0 < sl23Order t := by
  unfold sl23Order
  split_ifs <;> decide

private lemma sl23Order_le_six (t : Mat23) : sl23Order t ≤ 6 := by
  unfold sl23Order
  split_ifs <;> decide

private lemma sl23Order_dvd_twelve (t : Mat23) : sl23Order t ∣ 12 := by
  unfold sl23Order
  split_ifs <;> decide

private lemma matPow_sl23Order_eq_one :
    ∀ t : Mat23, t.1 * t.2.2.2 - t.2.1 * t.2.2.1 = 1 →
      matPow t (sl23Order t) = (1, 0, 0, 1) := by
  decide

private lemma matPow_ne_one_of_lt_sl23Order :
    ∀ t : Mat23, t.1 * t.2.2.2 - t.2.1 * t.2.2.1 = 1 →
      ∀ m : Fin 6, 0 < m.1 → m.1 < sl23Order t → matPow t m.1 ≠ (1, 0, 0, 1) := by
  decide

private lemma orderOf_sl23 (g : SL23) : orderOf g = sl23Order (sl23Equiv g).1 := by
  have hpos := sl23Order_pos (sl23Equiv g).1
  rw [orderOf_eq_iff hpos]
  refine ⟨?_, ?_⟩
  · apply sl23Equiv.injective
    apply Subtype.ext
    rw [sl23Equiv_pow, sl23Equiv_one]
    exact matPow_sl23Order_eq_one (sl23Equiv g).1 (sl23Equiv g).2
  · intro m hlt hmpos hgm
    have hm6 : m < 6 := lt_of_lt_of_le hlt (sl23Order_le_six _)
    have hpow : matPow (sl23Equiv g).1 m = (1, 0, 0, 1) := by
      rw [← sl23Equiv_pow, hgm, sl23Equiv_one]
    exact matPow_ne_one_of_lt_sl23Order (sl23Equiv g).1 (sl23Equiv g).2
      ⟨m, hm6⟩ hmpos hlt hpow

/-- Cardinality of $\mathrm{SL}(2, \mathbb{Z}/3\mathbb{Z})$: $|\mathrm{SL}(2, 3)| = 24$. -/
theorem natCard_sl2_zmod_three :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) = 24 := by
  rw [Nat.card_congr sl23Equiv, Nat.card_eq_fintype_card]
  decide

private lemma sum_twelve_div_sl23Order :
    ∑ t : SL23Tuple, (12 / sl23Order t.1) = 84 := by
  decide

/-- Reciprocal element-order sum of $\mathrm{SL}(2, \mathbb{Z}/3\mathbb{Z})$:
$m(\mathrm{SL}(2, 3)) = 7$. -/
theorem invOrderSum_sl2_zmod_three :
    Monoid.invOrderSum (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) = 7 := by
  have h12 : (12 : ℚ) * Monoid.invOrderSum SL23 = 84 := by
    rw [Monoid.invOrderSum_eq_sum, Finset.mul_sum]
    have hterm : ∀ g : SL23,
        (12 : ℚ) * ((1 : ℚ) / (orderOf g : ℚ)) = ((12 / sl23Order (sl23Equiv g).1 : ℕ) : ℚ) := by
      intro g
      rw [orderOf_sl23 g]
      have hdvd := sl23Order_dvd_twelve (sl23Equiv g).1
      have hpos := sl23Order_pos (sl23Equiv g).1
      have hne : (sl23Order (sl23Equiv g).1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
      rw [Nat.cast_div hdvd hne]
      ring
    rw [Finset.sum_congr rfl fun g _ ↦ hterm g]
    rw [Equiv.sum_comp sl23Equiv (fun t : SL23Tuple ↦ ((12 / sl23Order t.1 : ℕ) : ℚ))]
    rw [← Nat.cast_sum, sum_twelve_div_sl23Order]
    norm_num
  linarith

/-- Harmonic mean of element orders of $\mathrm{SL}(2, \mathbb{Z}/3\mathbb{Z})$:
$h_m(\mathrm{SL}(2, 3)) = 24 / 7$. -/
theorem harmonicMean_sl2_zmod_three :
    harmonicMean (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) = 24 / 7 := by
  rw [harmonicMean_eq_div, natCard_sl2_zmod_three, invOrderSum_sl2_zmod_three]
  norm_num

open scoped commutatorElement in
private lemma not_isNilpotent_of_commutator_cycle {G : Type*} [Group G]
    (t g₀ g₁ g₂ : G) (h01 : ⁅t, g₀⁆ = g₁) (h12 : ⁅t, g₁⁆ = g₂) (h20 : ⁅t, g₂⁆ = g₀)
    (hne : g₀ ≠ 1) : ¬ Group.IsNilpotent G := by
  intro hnil
  let L : ℕ → Subgroup G := Subgroup.lowerCentralSeries (⊤ : Subgroup G)
  have hmem : ∀ n : ℕ, g₀ ∈ L n ∧ g₁ ∈ L n ∧ g₂ ∈ L n := by
    intro n
    induction n with
    | zero =>
      simp [L, Subgroup.lowerCentralSeries_zero]
    | succ n ih =>
      have step : ∀ a b : G, a ∈ L n → ⁅t, a⁆ = b → b ∈ L (n + 1) := by
        intro a b ha hab
        have hba : ⁅a, t⁆ ∈ L (n + 1) :=
          Subgroup.commutator_mem_commutator ha (Subgroup.mem_top t)
        have hinv : ⁅a, t⁆⁻¹ = ⁅t, a⁆ := commutatorElement_inv a t
        rw [← hab, ← hinv]
        exact Subgroup.inv_mem _ hba
      exact ⟨step g₂ g₀ ih.2.2 h20, step g₀ g₁ ih.1 h01, step g₁ g₂ ih.2.1 h12⟩
  obtain ⟨n, hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hnil
  have hg₀ : g₀ ∈ (⊥ : Subgroup G) := hn ▸ (hmem n).1
  exact hne (Subgroup.mem_bot.mp hg₀)

/-- The direct product $\mathrm{SL}(2, \mathbb{Z}/3\mathbb{Z}) \times C_{7^7}$ is not
nilpotent. -/
theorem not_isNilpotent_sl2_zmod_three_prod_zmod_seven_pow :
    ¬ Group.IsNilpotent
        (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) × Multiplicative (ZMod (7 ^ 7))) := by
  open scoped commutatorElement in
  let t : SL23 := ⟨mkMat23 1 1 0 1, by rw [Matrix.det_fin_two]; decide⟩
  let g₀ : SL23 := ⟨mkMat23 0 2 1 0, by rw [Matrix.det_fin_two]; decide⟩
  let g₁ : SL23 := ⟨mkMat23 2 1 1 1, by rw [Matrix.det_fin_two]; decide⟩
  let g₂ : SL23 := ⟨mkMat23 1 1 1 2, by rw [Matrix.det_fin_two]; decide⟩
  have hm01 : t * g₀ = g₁ * g₀ * t :=
    Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> decide)
  have hm12 : t * g₁ = g₂ * g₁ * t :=
    Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> decide)
  have hm20 : t * g₂ = g₀ * g₂ * t :=
    Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> decide)
  have h01 : ⁅t, g₀⁆ = g₁ := by
    rw [commutatorElement_def, hm01]
    simp
  have h12 : ⁅t, g₁⁆ = g₂ := by
    rw [commutatorElement_def, hm12]
    simp
  have h20 : ⁅t, g₂⁆ = g₀ := by
    rw [commutatorElement_def, hm20]
    simp
  have hne : g₀ ≠ 1 := by
    intro h
    have h01' : g₀.1 0 1 = (1 : SL23).1 0 1 := congrArg (fun x : SL23 ↦ x.1 0 1) h
    revert h01'
    decide
  refine not_isNilpotent_of_commutator_cycle (t, (1 : Multiplicative (ZMod (7 ^ 7))))
    (g₀, 1) (g₁, 1) (g₂, 1) ?_ ?_ ?_ ?_
  · apply Prod.ext
    · simpa [commutatorElement_def] using h01
    · simp [commutatorElement_def]
  · apply Prod.ext
    · simpa [commutatorElement_def] using h12
    · simp [commutatorElement_def]
  · apply Prod.ext
    · simpa [commutatorElement_def] using h20
    · simp [commutatorElement_def]
  · intro h
    exact hne (congrArg Prod.fst h)

/-- The non-nilpotent group $\mathrm{SL}(2, \mathbb{Z}/3\mathbb{Z}) \times C_{7^7}$ has integer
harmonic mean of element orders equal to $24 \cdot 7^5$. -/
theorem harmonicMean_sl2_zmod_three_prod_zmod_seven_pow :
    harmonicMean
        (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) × Multiplicative (ZMod (7 ^ 7))) =
      24 * 7 ^ 5 := by
  have hcard1 : Nat.card SL23 = 24 := natCard_sl2_zmod_three
  have hcard2 : Nat.card (Multiplicative (ZMod (7 ^ 7))) = 7 ^ 7 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hcop : (Nat.card SL23).Coprime (Nat.card (Multiplicative (ZMod (7 ^ 7)))) := by
    rw [hcard1, hcard2]
    decide
  rw [harmonicMean_prod_of_coprime hcop, harmonicMean_sl2_zmod_three,
    ← cyclicHarmonicMean_def, cyclicHarmonicMean_prime_pow (by decide : Nat.Prime 7) 7]
  norm_num

end ProductConstructions

end Papers.arxiv_2310_00181

end
