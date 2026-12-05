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

public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Papers.arxiv_2310_00181.Basic

import PaperLib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import TauCeti.GroupTheory.SpecificGroups.Quaternion.Basic

/-!
# Finite Groups with Harmonic Mean of Element Orders Equal to 3

Formalization of the Section 2 results on finite groups $G$ with $h_m(G) = 3$ from Pleşca and
Tărnăuceanu, *Finite groups with integer harmonic mean of element orders* (`arXiv:2310.00181`).

## Main declarations

* `Papers.arxiv_2310_00181.invOrderSum_quaternionGroup_three`,
  `Papers.arxiv_2310_00181.harmonicMean_quaternionGroup_three`,
  `Papers.arxiv_2310_00181.natCard_quaternionGroup_three`,
  `Papers.arxiv_2310_00181.not_isNilpotent_quaternionGroup_three`:
  the dicyclic group `QuaternionGroup 3` (order $12$, `SmallGroup(12, 1)`) is a non-nilpotent
  group with $m(Q_{12}) = 4$ and $h_m(Q_{12}) = 3$.
* `Papers.arxiv_2310_00181.harmonicMean_ne_three_of_odd`:
  no finite group of odd order satisfies $h_m(G) = 3$.
* `Papers.arxiv_2310_00181.harmonicMean_ne_three_of_isNilpotent`:
  no finite nilpotent group satisfies $h_m(G) = 3$.
* `Papers.arxiv_2310_00181.forall_card_lt_twelve_harmonicMean_ne_three`:
  every finite group of order strictly less than $12$ satisfies $h_m(G) \ne 3$, establishing exact
  minimality of `QuaternionGroup 3`.

## Source correspondence

* Section 2, opening remark (`main.tex:378`):
  `invOrderSum_quaternionGroup_three`, `harmonicMean_quaternionGroup_three`,
  `natCard_quaternionGroup_three`, `not_isNilpotent_quaternionGroup_three`,
  `forall_card_lt_twelve_harmonicMean_ne_three`.
* Section 2, Proposition 2.9 (odd-order proposition, `main.tex:380-415`):
  `harmonicMean_ne_three_of_odd`.
* Section 2, Proposition 2.10 (nilpotent proposition, `main.tex:417-426`):
  `harmonicMean_ne_three_of_isNilpotent`
  (closing the gap at `main.tex:425` where a direct factor $P_2 \cong C_2$ gives $h_m(P_2) = 4/3$
  and $h_m(P_p) = 9/4 > 2$ rather than $h_m(P_p) < 2$; we rule out $h_m(P) = 9/4$ for every
  finite $p$-group $P$ directly).
-/

public section

namespace Papers.arxiv_2310_00181

/-! ### 1. Minimal Witness of Order 12: `QuaternionGroup 3` -/

section QuaternionThree

private def quaternionThreeEquivSum :
    ZMod (2 * 3) ⊕ ZMod (2 * 3) ≃ QuaternionGroup 3 where
  toFun := Sum.elim QuaternionGroup.a QuaternionGroup.xa
  invFun
    | QuaternionGroup.a i => Sum.inl i
    | QuaternionGroup.xa i => Sum.inr i
  left_inv
    | Sum.inl _ => rfl
    | Sum.inr _ => rfl
  right_inv
    | QuaternionGroup.a _ => rfl
    | QuaternionGroup.xa _ => rfl

private lemma orderOf_quaternionGroup_a (n : ℕ) (i : ZMod (2 * n)) :
    orderOf (QuaternionGroup.a i) = orderOf (Multiplicative.ofAdd i) := by
  have h1 : orderOf (QuaternionGroup.a i) =
      orderOf (⟨QuaternionGroup.a i, TauCeti.a_mem_quaternionRotations i⟩ :
        TauCeti.quaternionRotations n) :=
    Subgroup.orderOf_coe ⟨QuaternionGroup.a i, TauCeti.a_mem_quaternionRotations i⟩
  rw [h1, ← MulEquiv.orderOf_eq (TauCeti.quaternionRotationsMulEquiv n),
    TauCeti.quaternionRotationsMulEquiv_a]

/-- The sum of reciprocals of element orders of the dicyclic group `QuaternionGroup 3` is $4$. -/
theorem invOrderSum_quaternionGroup_three :
    Monoid.invOrderSum (QuaternionGroup 3) = 4 := by
  rw [Monoid.invOrderSum_eq_sum]
  rw [← Equiv.sum_comp quaternionThreeEquivSum, Fintype.sum_sum_type]
  simp only [quaternionThreeEquivSum, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
  have h_a : ∑ i : ZMod (2 * 3), (1 : ℚ) / (orderOf (QuaternionGroup.a i) : ℚ) = 5 / 2 := by
    have hsum :
        ∑ i : ZMod (2 * 3), (1 : ℚ) / (orderOf (QuaternionGroup.a i) : ℚ) =
          ∑ x : Multiplicative (ZMod 6), (1 : ℚ) / (orderOf x : ℚ) := by
      simp_rw [orderOf_quaternionGroup_a]
      exact Equiv.sum_comp (Multiplicative.ofAdd : ZMod 6 ≃ Multiplicative (ZMod 6))
        (fun x : Multiplicative (ZMod 6) ↦ (1 : ℚ) / (orderOf x : ℚ))
    rw [hsum, ← Monoid.invOrderSum_eq_sum, ← Nat.cyclicInvOrderSum_def,
      Nat.cyclicInvOrderSum_six]
  have h_xa :
      ∑ i : ZMod (2 * 3), (1 : ℚ) / (orderOf (QuaternionGroup.xa i) : ℚ) = 3 / 2 := by
    have h4 : ∀ i : ZMod (2 * 3), orderOf (QuaternionGroup.xa i) = 4 :=
      fun i ↦ QuaternionGroup.orderOf_xa i
    simp_rw [h4]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    norm_num
  rw [h_a, h_xa]
  norm_num

/-- The dicyclic group `QuaternionGroup 3` has harmonic mean of element orders equal to $3$. -/
theorem harmonicMean_quaternionGroup_three :
    harmonicMean (QuaternionGroup 3) = 3 := by
  rw [harmonicMean_eq_div, QuaternionGroup.nat_card, invOrderSum_quaternionGroup_three]
  norm_num

/-- The dicyclic group `QuaternionGroup 3` has order $12$. -/
theorem natCard_quaternionGroup_three :
    Nat.card (QuaternionGroup 3) = 12 := by
  rw [QuaternionGroup.nat_card]

/-- The dicyclic group `QuaternionGroup 3` is not nilpotent. -/
theorem not_isNilpotent_quaternionGroup_three :
    ¬ Group.IsNilpotent (QuaternionGroup 3) := by
  rw [QuaternionGroup.isNilpotent_iff]
  rintro ⟨k, hk⟩
  have hk_le : k ≤ 1 := by
    by_contra hgt
    have h4 : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  interval_cases k <;> omega

end QuaternionThree

/-! ### 2. Odd-Order Groups Never Have Harmonic Mean 3 -/

section OddOrder

private lemma totient_le_card_orderGe {G : Type*} [Group G] [Fintype G]
    {d : ℕ} (hd : 5 ≤ d) (hz : ∃ z : G, orderOf z = d) :
    d.totient ≤ (Finset.univ.filter (fun g : G ↦ 5 ≤ orderOf g)).card := by
  classical
  obtain ⟨z, hz⟩ := hz
  have hmem : Subgroup.zpowers z ∈ Group.cyclicSubgroupsOfOrder d G := by
    rw [Group.mem_cyclicSubgroupsOfOrder_iff]
    exact ⟨inferInstance, by rw [Nat.card_zpowers, hz]⟩
  have hCpos : 1 ≤ Nat.card (Group.cyclicSubgroupsOfOrder d G) := by
    have : Nonempty (Group.cyclicSubgroupsOfOrder d G) := ⟨⟨Subgroup.zpowers z, hmem⟩⟩
    exact Nat.card_pos
  have hslice_eq :
      Nat.card (Monoid.orderSlice d G) =
        (Finset.univ.filter (fun g : G ↦ orderOf g = d)).card := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨g, hg⟩ ↦ ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ g, hg⟩⟩
        invFun := fun ⟨g, hg⟩ ↦ ⟨g, (Finset.mem_filter.mp hg).2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hsub :
      Finset.univ.filter (fun g : G ↦ orderOf g = d) ⊆
        Finset.univ.filter (fun g : G ↦ 5 ≤ orderOf g) := by
    intro g hg
    rw [Finset.mem_filter] at hg ⊢
    exact ⟨Finset.mem_univ g, hg.2 ▸ hd⟩
  calc d.totient
      ≤ d.totient * Nat.card (Group.cyclicSubgroupsOfOrder d G) :=
        Nat.le_mul_of_pos_right _ hCpos
    _ = Nat.card (Monoid.orderSlice d G) :=
        (Group.natCard_orderSlice_eq_totient_mul_natCard_cyclicSubgroupsOfOrder d).symm
    _ = (Finset.univ.filter (fun g : G ↦ orderOf g = d)).card := hslice_eq
    _ ≤ (Finset.univ.filter (fun g : G ↦ 5 ≤ orderOf g)).card := Finset.card_le_card hsub

private lemma commute_of_orderOf_three_of_unique_zpowers_five {G : Type*} [Group G] [Finite G]
    {x z : G} (hx : orderOf x = 3) (hz : orderOf z = 5)
    (huniq : Nat.card (Group.cyclicSubgroupsOfOrder 5 G) = 1) :
    Commute x z := by
  have hKmem : Subgroup.zpowers z ∈ Group.cyclicSubgroupsOfOrder 5 G := by
    rw [Group.mem_cyclicSubgroupsOfOrder_iff]
    exact ⟨inferInstance, by rw [Nat.card_zpowers, hz]⟩
  have hsub : Subsingleton (Group.cyclicSubgroupsOfOrder 5 G) :=
    Finite.card_le_one_iff_subsingleton.mp (by omega)
  have hconj_eq :
      (Subgroup.zpowers z).map (MulAut.conj x).toMonoidHom = Subgroup.zpowers z := by
    let e := MulEquiv.cyclicSubgroupsOfOrderEquiv 5 (MulAut.conj x)
    have heq : e ⟨Subgroup.zpowers z, hKmem⟩ = ⟨Subgroup.zpowers z, hKmem⟩ :=
      Subsingleton.elim _ _
    have hval := congrArg Subtype.val heq
    simpa [e, MulEquiv.cyclicSubgroupsOfOrderEquiv_apply] using hval
  have hxz_mem : x * z * x⁻¹ ∈ Subgroup.zpowers z := by
    rw [← hconj_eq]
    exact ⟨z, Subgroup.mem_zpowers z, rfl⟩
  obtain ⟨k, hk5, hk⟩ : ∃ k < 5, x * z * x⁻¹ = z ^ k := by
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hxz_mem
    have hmod_nonneg : 0 ≤ m % 5 := Int.emod_nonneg m (by decide)
    have hmod_lt : m % 5 < 5 := Int.emod_lt_of_pos m (by decide)
    refine ⟨(m % 5).toNat, by omega, ?_⟩
    have hdiv : 5 * (m / 5) + m % 5 = m := by omega
    have hz5 : z ^ (5 : ℤ) = 1 := by
      have : z ^ (5 : ℕ) = 1 := hz ▸ pow_orderOf_eq_one z
      exact_mod_cast this
    rw [← hm, ← zpow_natCast, Int.toNat_of_nonneg hmod_nonneg]
    conv_lhs => rw [← hdiv]
    rw [zpow_add, zpow_mul, hz5, one_zpow, one_mul]
  have hconj_pow : ∀ m : ℕ, x * z ^ m * x⁻¹ = z ^ (k * m) := by
    intro m
    calc x * z ^ m * x⁻¹
        = (x * z * x⁻¹) ^ m := by rw [conj_pow]
      _ = (z ^ k) ^ m := by rw [hk]
      _ = z ^ (k * m) := by rw [← pow_mul]
  have hiter3 : x ^ 3 * z * (x ^ 3)⁻¹ = z ^ (k ^ 3) := by
    have h2 : x ^ 2 * z * (x ^ 2)⁻¹ = z ^ (k ^ 2) := by
      calc x ^ 2 * z * (x ^ 2)⁻¹
          = x * (x * z * x⁻¹) * x⁻¹ := by rw [sq, mul_inv_rev]; simp [mul_assoc]
        _ = x * z ^ k * x⁻¹ := by rw [hk]
        _ = z ^ (k * k) := hconj_pow k
        _ = z ^ (k ^ 2) := by rw [sq]
    calc x ^ 3 * z * (x ^ 3)⁻¹
        = x * (x ^ 2 * z * (x ^ 2)⁻¹) * x⁻¹ := by
          rw [pow_succ', mul_inv_rev]; simp [mul_assoc]
      _ = x * z ^ (k ^ 2) * x⁻¹ := by rw [h2]
      _ = z ^ (k * k ^ 2) := hconj_pow (k ^ 2)
      _ = z ^ (k ^ 3) := by ring_nf
  have hx3 : x ^ 3 = 1 := hx ▸ pow_orderOf_eq_one x
  have hzk3 : z ^ (k ^ 3) = z ^ 1 := by
    rw [← hiter3, hx3, one_mul, inv_one, mul_one, pow_one]
  have hmod : k ^ 3 ≡ 1 [MOD 5] := by
    rw [← hz]
    exact pow_eq_pow_iff_modEq.mp hzk3
  have hk1 : k = 1 := by
    change k ^ 3 % 5 = 1 % 5 at hmod
    interval_cases k <;> omega
  rw [hk1, pow_one] at hk
  exact mul_inv_eq_iff_eq_mul.mp hk

private lemma six_le_card_orderGe_five {G : Type*} [Group G] [Fintype G]
    (hodd : Odd (Nat.card G)) (h3 : 3 ∣ Nat.card G)
    (hy : ∃ y : G, y ≠ 1 ∧ orderOf y ≠ 3) :
    6 ≤ (Finset.univ.filter (fun g : G ↦ 5 ≤ orderOf g)).card := by
  classical
  obtain ⟨y, hy1, hy3⟩ := hy
  set d := orderOf y with hd_def
  have hd_dvd : d ∣ Nat.card G := orderOf_dvd_natCard y
  have hd_pos : 0 < d := orderOf_pos y
  have hd_odd : Odd d := hodd.of_dvd_nat hd_dvd
  have hd_ne1 : d ≠ 1 := mt orderOf_eq_one_iff.mp hy1
  have hd5 : 5 ≤ d := by
    obtain ⟨m, hm⟩ := hd_odd
    omega
  by_cases h9 : 9 ∣ d
  · obtain ⟨m, hm⟩ := h9
    have hm_pos : 0 < m := by omega
    have hz : orderOf (y ^ m) = 9 := by
      rw [orderOf_pow' y hm_pos.ne', ← hd_def]
      have hgcd : d.gcd m = m := Nat.gcd_eq_right (dvd_of_mul_left_eq 9 hm.symm)
      rw [hgcd, hm, Nat.mul_div_cancel _ hm_pos]
    have htot := totient_le_card_orderGe (d := 9) (by decide) ⟨y ^ m, hz⟩
    have h9tot : Nat.totient 9 = 6 := by decide
    omega
  · have hexp : ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ d := by
      by_cases h3d : 3 ∣ d
      · obtain ⟨m, hm⟩ := h3d
        have hm2 : 2 ≤ m := by omega
        have hm_not3 : ¬ 3 ∣ m := fun h ↦ h9 (hm ▸ mul_dvd_mul_left 3 h)
        have hm_odd : Odd m := hd_odd.of_dvd_nat (dvd_of_mul_left_eq 3 hm.symm)
        have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
        have hpm : m.minFac ∣ m := Nat.minFac_dvd m
        have hp2 : m.minFac ≠ 2 := fun h2 ↦ by
          have : 2 ∣ m := h2 ▸ hpm
          obtain ⟨t, ht⟩ := hm_odd
          omega
        have hp3 : m.minFac ≠ 3 := fun h3' ↦ hm_not3 (h3' ▸ hpm)
        have hp5 : 5 ≤ m.minFac := by
          have := hp.two_le
          have hp4 : m.minFac ≠ 4 := fun h4 ↦ by rw [h4] at hp; exact absurd hp (by decide)
          omega
        exact ⟨m.minFac, hp, hp5, hpm.trans (dvd_of_mul_left_eq 3 hm.symm)⟩
      · have hp : d.minFac.Prime := Nat.minFac_prime (by omega)
        have hpd : d.minFac ∣ d := Nat.minFac_dvd d
        have hp2 : d.minFac ≠ 2 := fun h2 ↦ by
          have : 2 ∣ d := h2 ▸ hpd
          obtain ⟨t, ht⟩ := hd_odd
          omega
        have hp3 : d.minFac ≠ 3 := fun h3' ↦ h3d (h3' ▸ hpd)
        have hp5 : 5 ≤ d.minFac := by
          have := hp.two_le
          have hp4 : d.minFac ≠ 4 := fun h4 ↦ by rw [h4] at hp; exact absurd hp (by decide)
          omega
        exact ⟨d.minFac, hp, hp5, hpd⟩
    obtain ⟨p, hp, hp5, hpd⟩ := hexp
    obtain ⟨m, hm⟩ := hpd
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by
      rw [hm0, mul_zero] at hm
      omega
    have hz : orderOf (y ^ m) = p := by
      rw [orderOf_pow' y hm_pos.ne', ← hd_def]
      have hgcd : d.gcd m = m := Nat.gcd_eq_right (dvd_of_mul_left_eq p hm.symm)
      rw [hgcd, hm, Nat.mul_div_cancel _ hm_pos]
    by_cases hp7 : 7 ≤ p
    · have htot := totient_le_card_orderGe (d := p) hp5 ⟨y ^ m, hz⟩
      rw [Nat.totient_prime hp] at htot
      omega
    · have hp_eq5 : p = 5 := by
        have hp6 : p ≠ 6 := fun h6 ↦ by rw [h6] at hp; exact absurd hp (by decide)
        omega
      subst hp_eq5
      set z := y ^ m
      have hKmem : Subgroup.zpowers z ∈ Group.cyclicSubgroupsOfOrder 5 G := by
        rw [Group.mem_cyclicSubgroupsOfOrder_iff]
        exact ⟨inferInstance, by rw [Nat.card_zpowers, hz]⟩
      have hCpos : 1 ≤ Nat.card (Group.cyclicSubgroupsOfOrder 5 G) := by
        have : Nonempty (Group.cyclicSubgroupsOfOrder 5 G) := ⟨⟨Subgroup.zpowers z, hKmem⟩⟩
        exact Nat.card_pos
      by_cases hC1 : Nat.card (Group.cyclicSubgroupsOfOrder 5 G) = 1
      · have : Fact (Nat.Prime 3) := ⟨by decide⟩
        have h3' : 3 ∣ Fintype.card G := by rwa [← Nat.card_eq_fintype_card]
        obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card 3 h3'
        have hcomm : Commute x z :=
          commute_of_orderOf_three_of_unique_zpowers_five hx hz hC1
        have hord15 : orderOf (x * z) = 15 := by
          rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hx, hz]; decide), hx, hz]
        have htot := totient_le_card_orderGe (d := 15) (by decide) ⟨x * z, hord15⟩
        have h15tot : Nat.totient 15 = 8 := by decide
        omega
      · have hC2 : 2 ≤ Nat.card (Group.cyclicSubgroupsOfOrder 5 G) := by omega
        have hslice_eq :
            Nat.card (Monoid.orderSlice 5 G) =
              (Finset.univ.filter (fun g : G ↦ orderOf g = 5)).card := by
          rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
          refine Fintype.card_congr ?_
          exact
            { toFun := fun ⟨g, hg⟩ ↦ ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ g, hg⟩⟩
              invFun := fun ⟨g, hg⟩ ↦ ⟨g, (Finset.mem_filter.mp hg).2⟩
              left_inv := fun ⟨_, _⟩ ↦ rfl
              right_inv := fun ⟨_, _⟩ ↦ rfl }
        have hsub :
            Finset.univ.filter (fun g : G ↦ orderOf g = 5) ⊆
              Finset.univ.filter (fun g : G ↦ 5 ≤ orderOf g) := by
          intro g hg
          rw [Finset.mem_filter] at hg ⊢
          exact ⟨Finset.mem_univ g, hg.2 ▸ le_rfl⟩
        have hcard5 : 8 ≤ Nat.card (Monoid.orderSlice 5 G) := by
          rw [Group.natCard_orderSlice_eq_totient_mul_natCard_cyclicSubgroupsOfOrder 5]
          have h5tot : Nat.totient 5 = 4 := by decide
          rw [h5tot]
          omega
        have := Finset.card_le_card hsub
        omega

/-- No finite group of odd order has harmonic mean of element orders equal to $3$. -/
theorem harmonicMean_ne_three_of_odd {G : Type*} [Group G] [Finite G]
    (hodd : Odd (Nat.card G)) : harmonicMean G ≠ 3 := by
  classical
  let _ := Fintype.ofFinite G
  set n := Nat.card G with hn_def
  have hn_pos : 0 < n := Nat.card_pos
  by_cases hn1 : n = 1
  · have : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp (by omega)
    rw [harmonicMean_of_subsingleton G]
    norm_num
  · have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    by_cases h3 : 3 ∣ n
    · by_cases hall3 : ∀ x : G, x ≠ 1 → orderOf x = 3
      · have hm : Monoid.invOrderSum G = ((n : ℚ) + 2) / 3 := by
          rw [Monoid.invOrderSum_eq_sum,
            ← Finset.add_sum_erase Finset.univ (fun x : G ↦ (1 : ℚ) / (orderOf x : ℚ))
              (Finset.mem_univ (1 : G)),
            orderOf_one, Nat.cast_one, div_one]
          have hsum :
              ∑ x ∈ Finset.univ.erase (1 : G), (1 : ℚ) / (orderOf x : ℚ) =
                ((n : ℚ) - 1) / 3 := by
            have heach : ∀ x ∈ Finset.univ.erase (1 : G),
                (1 : ℚ) / (orderOf x : ℚ) = (1 : ℚ) / 3 := fun x hx ↦ by
              rw [hall3 x (Finset.mem_erase.mp hx).1]; norm_num
            rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul,
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              ← Nat.card_eq_fintype_card, ← hn_def, Nat.cast_sub (by omega : 1 ≤ n),
              Nat.cast_one, mul_one_div]
          rw [hsum]
          ring
        rw [harmonicMean_eq_div, ← hn_def, hm]
        intro hEq
        have hden : ((n : ℚ) + 2) / 3 ≠ 0 := by positivity
        rw [div_eq_iff hden] at hEq
        linarith
      · push Not at hall3
        set S := Finset.univ.filter (fun g : G ↦ 5 ≤ orderOf g)
        have hS6 : 6 ≤ S.card := six_le_card_orderGe_five hodd h3 hall3
        have h1notS : (1 : G) ∉ S := by
          simp [S, orderOf_one]
        have hSsub : S ⊆ Finset.univ.erase (1 : G) := by
          intro g hg
          exact Finset.mem_erase.mpr ⟨fun h ↦ h1notS (h ▸ hg), Finset.mem_univ g⟩
        have hm_le : Monoid.invOrderSum G ≤ (5 * (n : ℚ) - 2) / 15 := by
          rw [Monoid.invOrderSum_eq_sum,
            ← Finset.add_sum_erase Finset.univ (fun x : G ↦ (1 : ℚ) / (orderOf x : ℚ))
              (Finset.mem_univ (1 : G)),
            orderOf_one, Nat.cast_one, div_one]
          rw [← Finset.sum_sdiff hSsub]
          have hSsum : ∑ x ∈ S, (1 : ℚ) / (orderOf x : ℚ) ≤ (S.card : ℚ) / 5 := by
            have hle : ∀ x ∈ S, (1 : ℚ) / (orderOf x : ℚ) ≤ (1 : ℚ) / 5 := fun x hx ↦ by
              have h5 : (5 : ℚ) ≤ (orderOf x : ℚ) := by
                exact_mod_cast (Finset.mem_filter.mp hx).2
              exact one_div_le_one_div_of_le (by norm_num) h5
            calc ∑ x ∈ S, (1 : ℚ) / (orderOf x : ℚ)
                ≤ ∑ _x ∈ S, (1 : ℚ) / 5 := Finset.sum_le_sum hle
              _ = (S.card : ℚ) / 5 := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
          have hRsum :
              ∑ x ∈ (Finset.univ.erase (1 : G)) \ S, (1 : ℚ) / (orderOf x : ℚ) ≤
                ((n : ℚ) - 1 - (S.card : ℚ)) / 3 := by
            have hle : ∀ x ∈ (Finset.univ.erase (1 : G)) \ S,
                (1 : ℚ) / (orderOf x : ℚ) ≤ (1 : ℚ) / 3 := fun x hx ↦ by
              have hx1 : x ≠ 1 := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx).1).1
              have hodd_x : Odd (orderOf x) := hodd.of_dvd_nat (orderOf_dvd_natCard x)
              have hne1 : orderOf x ≠ 1 := mt orderOf_eq_one_iff.mp hx1
              have hge3 : 3 ≤ orderOf x := by obtain ⟨t, ht⟩ := hodd_x; omega
              exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hge3)
            have hcard_sdiff :
                (((Finset.univ.erase (1 : G)) \ S).card : ℚ) =
                  (n : ℚ) - 1 - (S.card : ℚ) := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSsub,
                Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                ← Nat.card_eq_fintype_card, ← hn_def]
              have hSle : S.card ≤ n - 1 := by
                have := Finset.card_le_card hSsub
                rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                  ← Nat.card_eq_fintype_card, ← hn_def] at this
                exact this
              rw [Nat.cast_sub hSle, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
            calc ∑ x ∈ (Finset.univ.erase (1 : G)) \ S, (1 : ℚ) / (orderOf x : ℚ)
                ≤ ∑ _x ∈ (Finset.univ.erase (1 : G)) \ S, (1 : ℚ) / 3 := Finset.sum_le_sum hle
              _ = (((Finset.univ.erase (1 : G)) \ S).card : ℚ) / 3 := by
                  rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
              _ = ((n : ℚ) - 1 - (S.card : ℚ)) / 3 := by rw [hcard_sdiff]
          have hS6q : (6 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hS6
          linarith
        have hgt3 : (3 : ℚ) < harmonicMean G := by
          rw [harmonicMean_eq_div, ← hn_def, lt_div_iff₀ (Monoid.invOrderSum_pos G)]
          have : 3 * ((5 * (n : ℚ) - 2) / 15) < (n : ℚ) := by linarith
          linarith
        exact hgt3.ne'
    · by_cases hn5 : n = 5
      · have : Fact (Nat.Prime 5) := ⟨by decide⟩
        have hcard5 : Nat.card G = 5 := hn5
        have : IsCyclic G := isCyclic_of_prime_card hcard5
        rw [isCyclic_harmonicMean_eq G, hcard5]
        have h5 : cyclicHarmonicMean 5 = 25 / 9 := by
          change cyclicHarmonicMean (5 ^ 1) = 25 / 9
          rw [cyclicHarmonicMean_prime_pow (by decide : Nat.Prime 5) 1]
          norm_num
        rw [h5]
        norm_num
      · have hp : n.minFac.Prime := Nat.minFac_prime hn1
        have hpd : n.minFac ∣ n := Nat.minFac_dvd n
        have hp2 : n.minFac ≠ 2 := fun h2 ↦ by
          have : 2 ∣ n := h2 ▸ hpd
          obtain ⟨t, ht⟩ := hodd
          omega
        have hp3 : n.minFac ≠ 3 := fun h3' ↦ h3 (h3' ▸ hpd)
        have hp5 : 5 ≤ n.minFac := by
          have := hp.two_le
          have hp4 : n.minFac ≠ 4 := fun h4 ↦ by rw [h4] at hp; exact absurd hp (by decide)
          omega
        have hn7 : 7 ≤ n := by
          obtain ⟨t, ht⟩ := hodd
          omega
        have hbound := harmonicMean_ge_minFac_sharp G
        dsimp only at hbound
        rw [← hn_def] at hbound
        have hden_pos : (0 : ℚ) < (n : ℚ) + (n.minFac : ℚ) - 1 := by
          have : (5 : ℚ) ≤ (n.minFac : ℚ) := by exact_mod_cast hp5
          have : (7 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn7
          linarith
        have h3lt :
            (3 : ℚ) < ((n.minFac : ℚ) * (n : ℚ)) / ((n : ℚ) + (n.minFac : ℚ) - 1) := by
          rw [lt_div_iff₀ hden_pos]
          have hpq : (5 : ℚ) ≤ (n.minFac : ℚ) := by exact_mod_cast hp5
          have hnq : (7 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn7
          nlinarith
        exact (h3lt.trans_le hbound).ne'

end OddOrder

/-! ### 3. Nilpotent Groups Never Have Harmonic Mean 3 -/

section Nilpotent

private lemma harmonicMean_odd_isPGroup_cases {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    {P : Type*} [Group P] [Finite P] [Nontrivial P] (hP : IsPGroup p P) :
    (Nat.card P = 3 ∧ harmonicMean P = 9 / 5) ∨ 2 < harmonicMean P := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hcard⟩ := IsPGroup.iff_card.mp hP
  have hcard1 : 1 < Nat.card P := Finite.one_lt_card_iff_nontrivial.mpr ‹Nontrivial P›
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have : k = 0 := by omega
    rw [this, pow_zero] at hcard
    omega
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hminFac : (Nat.card P).minFac = p := by
    rw [hcard]
    have hq_prime : (p ^ k).minFac.Prime := Nat.minFac_prime (by omega)
    have hq_dvd : (p ^ k).minFac ∣ p ^ k := Nat.minFac_dvd (p ^ k)
    exact (Nat.prime_dvd_prime_iff_eq hq_prime hp).mp (hq_prime.dvd_of_dvd_pow hq_dvd)
  by_cases h3 : p = 3 ∧ k = 1
  · left
    have hcard3 : Nat.card P = 3 := by rw [hcard, h3.1, h3.2, pow_one]
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have : IsCyclic P := isCyclic_of_prime_card hcard3
    refine ⟨hcard3, ?_⟩
    rw [isCyclic_harmonicMean_eq P, hcard3, cyclicHarmonicMean_three]
  · right
    have hbound := harmonicMean_ge_minFac_sharp P
    dsimp only at hbound
    rw [hminFac] at hbound
    have hden_pos : (0 : ℚ) < (Nat.card P : ℚ) + (p : ℚ) - 1 := by
      have : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp3
      have : (1 : ℚ) ≤ (Nat.card P : ℚ) := by exact_mod_cast (by omega : 1 ≤ Nat.card P)
      linarith
    have h2lt :
        (2 : ℚ) < ((p : ℚ) * (Nat.card P : ℚ)) / ((Nat.card P : ℚ) + (p : ℚ) - 1) := by
      rw [lt_div_iff₀ hden_pos]
      by_cases hp_eq3 : p = 3
      · have hk2 : 2 ≤ k := by omega
        have h9 : 9 ≤ Nat.card P := by
          rw [hcard, hp_eq3]
          calc 9 = 3 ^ 2 := by norm_num
            _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk2
        have h9q : (9 : ℚ) ≤ (Nat.card P : ℚ) := by exact_mod_cast h9
        rw [hp_eq3]
        norm_num
        linarith
      · have hp5 : 5 ≤ p := by
          have hp4 : p ≠ 4 := fun h4 ↦ by rw [h4] at hp; exact absurd hp (by decide)
          omega
        have hp_le_card : p ≤ Nat.card P := by
          rw [hcard]
          calc p = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk1
        have hpq : (5 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp5
        have hPq : (p : ℚ) ≤ (Nat.card P : ℚ) := by exact_mod_cast hp_le_card
        nlinarith
    exact h2lt.trans_le hbound

private lemma nine_fifths_le_harmonicMean_of_odd_isPGroup {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    {P : Type*} [Group P] [Finite P] [Nontrivial P] (hP : IsPGroup p P) :
    (9 : ℚ) / 5 ≤ harmonicMean P := by
  rcases harmonicMean_odd_isPGroup_cases hp hp_odd hP with ⟨_, h⟩ | h
  · linarith
  · linarith

private lemma harmonicMean_two_isPGroup_of_lt_two {P : Type*} [Group P] [Finite P] [Nontrivial P]
    (hP : IsPGroup 2 P) (hlt : harmonicMean P < 2) :
    ∃ n : ℕ, 1 ≤ n ∧ Nat.card P = 2 ^ n ∧
      harmonicMean P = (2 ^ (n + 1) : ℚ) / ((2 ^ n : ℚ) + 1) := by
  classical
  let _ := Fintype.ofFinite P
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, hcard⟩ := IsPGroup.iff_card.mp hP
  have hcard1 : 1 < Nat.card P := Finite.one_lt_card_iff_nontrivial.mpr ‹Nontrivial P›
  have hn1 : 1 ≤ n := by
    by_contra hn0
    have : n = 0 := by omega
    rw [this, pow_zero] at hcard
    omega
  have hall2 : ∀ x : P, x ^ 2 = 1 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨y, hy⟩ := hnot
    have hord_dvd : orderOf y ∣ 2 ^ n := hcard ▸ orderOf_dvd_natCard y
    have hord_not_dvd2 : ¬ orderOf y ∣ 2 := fun hdvd ↦ hy (orderOf_dvd_iff_pow_eq_one.mp hdvd)
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord_dvd
    have hj2 : 2 ≤ j := by
      by_contra hlt2
      interval_cases j <;> simp_all
    have hord4 : 4 ≤ orderOf y := by
      rw [hj]
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj2
    set S := Finset.univ.filter (fun g : P ↦ 4 ≤ orderOf g)
    have hy_ne_inv : y ≠ y⁻¹ := fun h ↦ hy (by rw [sq, mul_eq_one_iff_eq_inv]; exact h)
    have hpair_sub : ({y, y⁻¹} : Finset P) ⊆ S := by
      intro g hg
      rw [Finset.mem_insert, Finset.mem_singleton] at hg
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ g, ?_⟩
      rcases hg with rfl | rfl
      · exact hord4
      · rwa [orderOf_inv]
    have hS2 : 2 ≤ S.card := by
      calc 2 = ({y, y⁻¹} : Finset P).card := (Finset.card_pair hy_ne_inv).symm
        _ ≤ S.card := Finset.card_le_card hpair_sub
    have h1notS : (1 : P) ∉ S := by simp [S, orderOf_one]
    have hSsub : S ⊆ Finset.univ.erase (1 : P) := fun g hg ↦
      Finset.mem_erase.mpr ⟨fun h ↦ h1notS (h ▸ hg), Finset.mem_univ g⟩
    have hm_le : Monoid.invOrderSum P ≤ (Nat.card P : ℚ) / 2 := by
      rw [Monoid.invOrderSum_eq_sum,
        ← Finset.add_sum_erase Finset.univ (fun x : P ↦ (1 : ℚ) / (orderOf x : ℚ))
          (Finset.mem_univ (1 : P)),
        orderOf_one, Nat.cast_one, div_one, ← Finset.sum_sdiff hSsub]
      have hSsum : ∑ x ∈ S, (1 : ℚ) / (orderOf x : ℚ) ≤ (S.card : ℚ) / 4 := by
        have hle : ∀ x ∈ S, (1 : ℚ) / (orderOf x : ℚ) ≤ (1 : ℚ) / 4 := fun x hx ↦
          one_div_le_one_div_of_le (by norm_num)
            (by exact_mod_cast (Finset.mem_filter.mp hx).2)
        calc ∑ x ∈ S, (1 : ℚ) / (orderOf x : ℚ)
            ≤ ∑ _x ∈ S, (1 : ℚ) / 4 := Finset.sum_le_sum hle
          _ = (S.card : ℚ) / 4 := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      have hRsum :
          ∑ x ∈ (Finset.univ.erase (1 : P)) \ S, (1 : ℚ) / (orderOf x : ℚ) ≤
            ((Nat.card P : ℚ) - 1 - (S.card : ℚ)) / 2 := by
        have hle : ∀ x ∈ (Finset.univ.erase (1 : P)) \ S,
            (1 : ℚ) / (orderOf x : ℚ) ≤ (1 : ℚ) / 2 := fun x hx ↦ by
          have hx1 : x ≠ 1 := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx).1).1
          have hpos : 0 < orderOf x := orderOf_pos x
          have hne1 : orderOf x ≠ 1 := mt orderOf_eq_one_iff.mp hx1
          exact one_div_le_one_div_of_le (by norm_num)
            (by exact_mod_cast (by omega : 2 ≤ orderOf x))
        have hcard_sdiff :
            (((Finset.univ.erase (1 : P)) \ S).card : ℚ) =
              (Nat.card P : ℚ) - 1 - (S.card : ℚ) := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSsub,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            ← Nat.card_eq_fintype_card]
          have hSle : S.card ≤ Nat.card P - 1 := by
            have := Finset.card_le_card hSsub
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              ← Nat.card_eq_fintype_card] at this
            exact this
          rw [Nat.cast_sub hSle, Nat.cast_sub (by omega : 1 ≤ Nat.card P), Nat.cast_one]
        calc ∑ x ∈ (Finset.univ.erase (1 : P)) \ S, (1 : ℚ) / (orderOf x : ℚ)
            ≤ ∑ _x ∈ (Finset.univ.erase (1 : P)) \ S, (1 : ℚ) / 2 := Finset.sum_le_sum hle
          _ = (((Finset.univ.erase (1 : P)) \ S).card : ℚ) / 2 := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
          _ = ((Nat.card P : ℚ) - 1 - (S.card : ℚ)) / 2 := by rw [hcard_sdiff]
      have hS2q : (2 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hS2
      linarith
    have hge2 : (2 : ℚ) ≤ harmonicMean P := by
      rw [harmonicMean_eq_div, le_div_iff₀ (Monoid.invOrderSum_pos P)]
      linarith
    linarith
  have hm : Monoid.invOrderSum P = ((2 ^ n : ℚ) + 1) / 2 := by
    rw [Monoid.invOrderSum_eq_sum,
      ← Finset.add_sum_erase Finset.univ (fun x : P ↦ (1 : ℚ) / (orderOf x : ℚ))
        (Finset.mem_univ (1 : P)),
      orderOf_one, Nat.cast_one, div_one]
    have heach :
        ∀ x ∈ Finset.univ.erase (1 : P), (1 : ℚ) / (orderOf x : ℚ) = (1 : ℚ) / 2 := by
      intro x hx
      have hx1 : x ≠ 1 := (Finset.mem_erase.mp hx).1
      have hord : orderOf x = 2 := orderOf_eq_prime (hall2 x) hx1
      rw [hord]
      norm_num
    rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ← Nat.card_eq_fintype_card, hcard, Nat.cast_sub (by omega : 1 ≤ 2 ^ n),
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, mul_one_div]
    ring
  refine ⟨n, hn1, hcard, ?_⟩
  rw [harmonicMean_eq_div, hcard, hm, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
  have hden : (2 ^ n : ℚ) + 1 ≠ 0 := by positivity
  field_simp [hden]

private lemma harmonicMean_ne_nine_fourths_of_isPGroup {p : ℕ} (hp : p.Prime)
    {P : Type*} [Group P] [Finite P] (hP : IsPGroup p P) :
    harmonicMean P ≠ 9 / 4 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hcard⟩ := IsPGroup.iff_card.mp hP
  rw [harmonicMean_eq_of_isPGroup hp hP, hcard]
  intro hEq
  set c := Nat.card (Group.cyclicSubgroups P)
  have hp1 : (0 : ℚ) ≤ (p : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
    linarith
  have hden_pos : (0 : ℚ) < ((p : ℚ) - 1) * (c : ℚ) + 1 := by positivity
  have hEq' : 4 * ((p : ℚ) * (p : ℚ) ^ k) = 9 * (((p : ℚ) - 1) * (c : ℚ) + 1) := by
    rw [div_eq_div_iff hden_pos.ne' (by norm_num)] at hEq
    push_cast at hEq
    linarith
  have hnat : 4 * p ^ (k + 1) = 9 * ((p - 1) * c + 1) := by
    have hcast : ((4 * p ^ (k + 1) : ℕ) : ℚ) = ((9 * ((p - 1) * c + 1) : ℕ) : ℚ) := by
      push_cast [Nat.cast_sub hp.one_le]
      rw [pow_succ']
      linarith
    exact_mod_cast hcast
  have h3dvd : 3 ∣ 4 * p ^ (k + 1) := by
    rw [hnat]
    exact ⟨3 * ((p - 1) * c + 1), by ring⟩
  have h3p : 3 ∣ p := by
    rcases Nat.prime_three.dvd_mul.mp h3dvd with h34 | h3pow
    · omega
    · exact Nat.prime_three.dvd_of_dvd_pow h3pow
  have hp3 : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p).symm
  subst hp3
  cases k with
  | zero =>
    simp at hnat
    omega
  | succ m =>
    have h9 : 9 * (4 * 3 ^ m) = 9 * (2 * c + 1) := by
      have : 3 ^ (m + 1 + 1) = 9 * 3 ^ m := by ring
      linarith
    have heven : 4 * 3 ^ m = 2 * c + 1 := Nat.eq_of_mul_eq_mul_left (by decide) h9
    omega

private lemma harmonicMean_ne_three_of_isPGroup_two {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup 2 G) : harmonicMean G ≠ 3 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, hcard⟩ := IsPGroup.iff_card.mp hG
  rw [harmonicMean_eq_of_isPGroup Nat.prime_two hG, hcard]
  intro hEq
  set c := Nat.card (Group.cyclicSubgroups G)
  have hden_pos : (0 : ℚ) < ((2 : ℕ) - 1 : ℚ) * (c : ℚ) + 1 := by positivity
  rw [div_eq_iff hden_pos.ne'] at hEq
  push_cast at hEq
  have hnat : 2 ^ (n + 1) = 3 * (c + 1) := by
    have hcast : ((2 ^ (n + 1) : ℕ) : ℚ) = ((3 * (c + 1) : ℕ) : ℚ) := by
      push_cast
      rw [pow_succ']
      linarith
    exact_mod_cast hcast
  have h3dvd : 3 ∣ 2 ^ (n + 1) := ⟨c + 1, hnat⟩
  have h32 : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow h3dvd
  omega

/-- No finite nilpotent group has harmonic mean of element orders equal to $3$. -/
theorem harmonicMean_ne_three_of_isNilpotent {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] : harmonicMean G ≠ 3 := by
  classical
  intro hhm
  have heven : ¬ Odd (Nat.card G) := fun hodd ↦ harmonicMean_ne_three_of_odd hodd hhm
  have h2dvd : 2 ∣ Nat.card G := (Nat.not_odd_iff_even.mp heven).two_dvd
  have hcard_ne0 : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have h2mem : 2 ∈ (Nat.card G).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hcard_ne0⟩
  set pf := (Nat.card G).primeFactors with hpf_def
  by_cases hpf2 : pf = {2}
  · have h2grp : IsPGroup 2 G := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      rw [IsPGroup.iff_card]
      refine ⟨(Nat.card G).factorization 2, ?_⟩
      have hprod := Nat.prod_factorization_pow_eq_self hcard_ne0
      rw [Finsupp.prod, Nat.support_factorization, ← hpf_def, hpf2, Finset.prod_singleton]
        at hprod
      exact hprod.symm
    exact harmonicMean_ne_three_of_isPGroup_two h2grp hhm
  · let P : (p : pf) → Sylow p.1 G := fun p ↦ Classical.arbitrary (Sylow p.1 G)
    have hprod := harmonicMean_eq_prod_sylow_of_isNilpotent P
    rw [hhm] at hprod
    have hP_nontriv : ∀ p : pf, Nontrivial (P p : Subgroup G) := fun p ↦ by
      have : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
      have hcardP : Nat.card (P p : Subgroup G) = p.1 ^ (Nat.card G).factorization p.1 :=
        (P p).card_eq_multiplicity
      have hfac_pos : 0 < (Nat.card G).factorization p.1 :=
        Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors p.2) hcard_ne0
          (Nat.dvd_of_mem_primeFactors p.2)
      have h1lt : 1 < Nat.card (P p : Subgroup G) := by
        rw [hcardP]
        exact one_lt_pow₀ (Nat.prime_of_mem_primeFactors p.2).one_lt hfac_pos.ne'
      exact Finite.one_lt_card_iff_nontrivial.mp h1lt
    have hodd_nonempty : (pf.erase 2).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hpf2
      ext q
      simp only [Finset.mem_singleton]
      constructor
      · intro hq
        by_contra hq2
        have : q ∈ pf.erase 2 := Finset.mem_erase.mpr ⟨hq2, hq⟩
        rw [hemp] at this
        exact Finset.notMem_empty q this
      · rintro rfl; exact h2mem
    have hodd_card_eq1 : (pf.erase 2).card = 1 := by
      by_contra hne1
      have hge2 : 2 ≤ (pf.erase 2).card := by
        have := Finset.card_pos.mpr hodd_nonempty
        omega
      obtain ⟨p, hp_mem, q, hq_mem, hpq⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < (pf.erase 2).card)
      have hp_pf : p ∈ pf := Finset.mem_of_mem_erase hp_mem
      have hq_pf : q ∈ pf := Finset.mem_of_mem_erase hq_mem
      let p' : pf := ⟨p, hp_pf⟩
      let q' : pf := ⟨q, hq_pf⟩
      have hp'q' : p' ≠ q' := fun h ↦ hpq (congrArg Subtype.val h)
      have : Nontrivial (P p' : Subgroup G) := hP_nontriv p'
      have : Nontrivial (P q' : Subgroup G) := hP_nontriv q'
      have hP_p : (9 : ℚ) / 5 ≤ harmonicMean (P p' : Subgroup G) :=
        nine_fifths_le_harmonicMean_of_odd_isPGroup (Nat.prime_of_mem_primeFactors hp_pf)
          (Finset.ne_of_mem_erase hp_mem) (P p').isPGroup
      have hP_q : (9 : ℚ) / 5 ≤ harmonicMean (P q' : Subgroup G) :=
        nine_fifths_le_harmonicMean_of_odd_isPGroup (Nat.prime_of_mem_primeFactors hq_pf)
          (Finset.ne_of_mem_erase hq_mem) (P q').isPGroup
      have hge_prod :
          harmonicMean (P p' : Subgroup G) * harmonicMean (P q' : Subgroup G) ≤
            ∏ r : pf, harmonicMean (P r : Subgroup G) := by
        have hsplit :
            ∏ r : pf, harmonicMean (P r : Subgroup G) =
              (∏ r ∈ ({p', q'} : Finset pf), harmonicMean (P r : Subgroup G)) *
                ∏ r ∈ Finset.univ \ ({p', q'} : Finset pf), harmonicMean (P r : Subgroup G) := by
          rw [← Finset.prod_union Finset.disjoint_sdiff,
            Finset.union_sdiff_of_subset (Finset.subset_univ _)]
        have hrest :
            (1 : ℚ) ≤
              ∏ r ∈ Finset.univ \ ({p', q'} : Finset pf), harmonicMean (P r : Subgroup G) := by
          induction (Finset.univ \ ({p', q'} : Finset pf)) using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha]
            have ha1 : (1 : ℚ) ≤ harmonicMean (P a : Subgroup G) :=
              one_le_harmonicMean (P a : Subgroup G)
            nlinarith
        rw [hsplit, Finset.prod_pair hp'q']
        exact le_mul_of_one_le_right
          (mul_nonneg (harmonicMean_pos _).le (harmonicMean_pos _).le) hrest
      have h81 : (81 : ℚ) / 25 ≤ harmonicMean (P p' : Subgroup G) *
          harmonicMean (P q' : Subgroup G) := by nlinarith
      linarith
    obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hodd_card_eq1
    have hp_erase : p ∈ pf.erase 2 := hp_eq ▸ Finset.mem_singleton_self p
    have hp_pf : p ∈ pf := Finset.mem_of_mem_erase hp_erase
    have hp_ne2 : p ≠ 2 := Finset.ne_of_mem_erase hp_erase
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
    let p2 : pf := ⟨2, h2mem⟩
    let pp : pf := ⟨p, hp_pf⟩
    have hp2_ne : p2 ≠ pp := fun h ↦ hp_ne2 (congrArg Subtype.val h).symm
    have huniv : (Finset.univ : Finset pf) = {p2, pp} := by
      ext ⟨r, hr⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
        true_iff]
      by_cases hr2 : r = 2
      · left; exact hr2
      · right
        have : r ∈ pf.erase 2 := Finset.mem_erase.mpr ⟨hr2, hr⟩
        rw [hp_eq, Finset.mem_singleton] at this
        exact this
    have hmul :
        (3 : ℚ) = harmonicMean (P p2 : Subgroup G) * harmonicMean (P pp : Subgroup G) := by
      rw [hprod, huniv, Finset.prod_pair hp2_ne]
    have : Nontrivial (P p2 : Subgroup G) := hP_nontriv p2
    have : Nontrivial (P pp : Subgroup G) := hP_nontriv pp
    have hPp_ge : (9 : ℚ) / 5 ≤ harmonicMean (P pp : Subgroup G) :=
      nine_fifths_le_harmonicMean_of_odd_isPGroup hp_prime hp_ne2 (P pp).isPGroup
    have hP2_pos : 0 < harmonicMean (P p2 : Subgroup G) := harmonicMean_pos _
    have hP2_le : harmonicMean (P p2 : Subgroup G) ≤ 5 / 3 := by nlinarith
    have hP2_lt2 : harmonicMean (P p2 : Subgroup G) < 2 := by linarith
    obtain ⟨n, hn1, _, hP2_eq⟩ := harmonicMean_two_isPGroup_of_lt_two (P p2).isPGroup hP2_lt2
    have hn_le2 : n ≤ 2 := by
      rw [hP2_eq] at hP2_le
      have hden : (0 : ℚ) < (2 ^ n : ℚ) + 1 := by positivity
      rw [div_le_iff₀ hden] at hP2_le
      have h2n_le5 : (2 ^ n : ℚ) ≤ 5 := by
        rw [pow_succ] at hP2_le
        linarith
      have h2n_nat : 2 ^ n ≤ 5 := by exact_mod_cast h2n_le5
      by_contra hgt
      have h8 : 2 ^ 3 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    interval_cases n
    · rw [hP2_eq] at hmul
      have hPp_eq : harmonicMean (P pp : Subgroup G) = 9 / 4 := by
        norm_num at hmul
        linarith
      exact harmonicMean_ne_nine_fourths_of_isPGroup hp_prime (P pp).isPGroup hPp_eq
    · rw [hP2_eq] at hmul
      have hPp_eq : harmonicMean (P pp : Subgroup G) = 15 / 8 := by
        norm_num at hmul
        linarith
      rcases harmonicMean_odd_isPGroup_cases hp_prime hp_ne2 (P pp).isPGroup with
        ⟨_, h95⟩ | hgt2
      · linarith
      · linarith

end Nilpotent

/-! ### 4. Minimality of Order 12 -/

section Minimality

private lemma harmonicMean_ne_three_of_card_ten {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G = 10) : harmonicMean G ≠ 3 := by
  by_cases hcyc : IsCyclic G
  · rw [isCyclic_harmonicMean_eq G, hcard, cyclicHarmonicMean_ten]
    norm_num
  · have hc10 : Nat.card (Group.cyclicSubgroupsOfOrder 10 G) = 0 := by
      have : IsEmpty (Group.cyclicSubgroupsOfOrder 10 G) := ⟨fun ⟨H, hH⟩ ↦ by
        rw [Group.mem_cyclicSubgroupsOfOrder_iff] at hH
        have htop : H = ⊤ := Subgroup.eq_top_of_card_eq H (hH.2.trans hcard.symm)
        have : IsCyclic H := hH.1
        have e : H ≃* G := (MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv
        exact hcyc (isCyclic_of_surjective e e.surjective)⟩
      simp
    have hm := invOrderSum_eq_sum_divisors_cyclicSubgroupsOfOrder G
    have hdiv : (10 : ℕ).divisors = {1, 2, 5, 10} := by decide
    rw [hcard, hdiv] at hm
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
      OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true] at hm
    rw [Group.natCard_cyclicSubgroupsOfOrder_one, hc10] at hm
    have htot1 : Nat.totient 1 = 1 := by decide
    have htot2 : Nat.totient 2 = 1 := by decide
    have htot5 : Nat.totient 5 = 4 := by decide
    rw [htot1, htot2, htot5] at hm
    intro h3
    rw [harmonicMean_eq_div, hcard] at h3
    have hm_eq : Monoid.invOrderSum G = 10 / 3 := by
      have hmpos := (Monoid.invOrderSum_pos G).ne'
      rw [div_eq_iff hmpos] at h3
      norm_num at h3
      linarith
    rw [hm_eq] at hm
    set c2 := Nat.card (Group.cyclicSubgroupsOfOrder 2 G)
    set c5 := Nat.card (Group.cyclicSubgroupsOfOrder 5 G)
    have hnat : 30 + 15 * c2 + 24 * c5 = 100 := by
      have hcast : ((30 + 15 * c2 + 24 * c5 : ℕ) : ℚ) = (100 : ℚ) := by
        push_cast
        norm_num at hm
        linarith
      exact_mod_cast hcast
    omega

/-- Every finite group of order strictly less than $12$ has harmonic mean of element orders
different from $3$. -/
theorem forall_card_lt_twelve_harmonicMean_ne_three {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G < 12) : harmonicMean G ≠ 3 := by
  by_cases hodd : Odd (Nat.card G)
  · exact harmonicMean_ne_three_of_odd hodd
  · have hpos : 0 < Nat.card G := Nat.card_pos
    have heven : 2 ∣ Nat.card G := (Nat.not_odd_iff_even.mp hodd).two_dvd
    have hcases :
        Nat.card G = 2 ∨ Nat.card G = 4 ∨ Nat.card G = 6 ∨ Nat.card G = 8 ∨ Nat.card G = 10 := by
      omega
    rcases hcases with h2 | h4 | h6 | h8 | h10
    · exact harmonicMean_ne_three_of_isPGroup_two
        (IsPGroup.of_card (by rw [h2]; norm_num : Nat.card G = 2 ^ 1))
    · exact harmonicMean_ne_three_of_isPGroup_two
        (IsPGroup.of_card (by rw [h4]; norm_num : Nat.card G = 2 ^ 2))
    · have hle : harmonicMean G ≤ 12 / 5 := by
        calc harmonicMean G ≤ cyclicHarmonicMean 6 := (harmonicMean_le_cyclic h6).1
          _ = 12 / 5 := cyclicHarmonicMean_six
      linarith
    · exact harmonicMean_ne_three_of_isPGroup_two
        (IsPGroup.of_card (by rw [h8]; norm_num : Nat.card G = 2 ^ 3))
    · exact harmonicMean_ne_three_of_card_ten h10

end Minimality

end Papers.arxiv_2310_00181

end
