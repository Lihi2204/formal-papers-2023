module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingjing Duan, Lijian An, "On quadratic
   conjecture", arXiv:2309.10474, https://arxiv.org/abs/2309.10474v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.PGroup.MaximalClassPower
public import Papers.arxiv_2309_10474.QuadraticElements
public import Papers.arxiv_2309_10474.SmallOrderMaximalClass

/-!
# The Quadratic Conjecture for $p$-Groups of Maximal Class

This module formalizes Theorem 4.6, Main Theorem 1.3,
the $p \le 7$ corollary, and non-vacuity witnesses on concrete maximal-class $p$-groups from
Jingjing Duan and Lijian An, *On quadratic conjecture* (`arXiv:2309.10474`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `Papers.arxiv_2309_10474.satisfiesQuadraticConjecture_maximalClass_of_large_order`:
  Theorem 4.6: for an odd prime $p$ and a $p$-group $G$ of maximal class
  of order $p^n$ with $n \ge \max(2p - 6, p + 2)$, $G$ satisfies the Quadratic Conjecture.
- `Papers.arxiv_2309_10474.satisfiesQuadraticConjecture_maximalClass_main`:
  Main Theorem 1.3: for an odd prime $p$ and a $p$-group $G$ of maximal class of
  order $p^n$ with $n \le 8$ or $n \ge \max(2p - 6, p + 2)$, $G$ satisfies the Quadratic Conjecture.
- `Papers.arxiv_2309_10474.satisfiesQuadraticConjecture_maximalClass_of_prime_le_seven`:
  Corollary for $p \le 7$ (for every prime $p \le 7$, every $p$-group of maximal class satisfies
  the Quadratic Conjecture).
- `Papers.arxiv_2309_10474.satisfiesQuadraticConjecture_heisenbergGroup_zmod_three`,
  `Papers.arxiv_2309_10474.satisfiesQuadraticConjecture_unipotentShiftFiveThree`, and
  `Papers.arxiv_2309_10474.satisfiesQuadraticConjecture_dihedralGroup_two_pow`:
  joint non-vacuity witnesses exhibiting genuine maximal-class $p$-groups satisfying the hypotheses
  and conclusions of the main results.
-/

public section

namespace Papers.arxiv_2309_10474

open scoped commutatorElement

/-! ### Private Commutator Helpers -/

section PrivateHelpers

private lemma isMulCommutative_of_commutator_self_eq_bot {G : Type*} [Group G] {H : Subgroup G}
    (h : ⁅H, H⁆ = ⊥) : IsMulCommutative ↥H :=
  ⟨⟨fun x y ↦ Subtype.ext <| commutatorElement_eq_one_iff_mul_comm.mp <|
    Subgroup.mem_bot.mp (h ▸ Subgroup.commutator_mem_commutator x.2 y.2)⟩⟩

private lemma exists_commutator_ne_one_of_commutator_ne_bot {G : Type*} [Group G]
    {A B : Subgroup G} (h : ⁅A, B⁆ ≠ ⊥) : ∃ a ∈ A, ∃ b ∈ B, ⁅a, b⁆ ≠ 1 := by
  by_contra hall; push Not at hall
  exact h <| le_bot_iff.mp <| Subgroup.commutator_le.mpr fun a ha b hb ↦
    Subgroup.mem_bot.mpr (hall a ha b hb)

private lemma commutator_normalClosure_eq_bot {G : Type*} [Group G] {A B : Subgroup G}
    [B.Normal] (h : ⁅A, B⁆ = ⊥) : ⁅Subgroup.normalClosure (A : Set G), B⁆ = ⊥ := by
  have hCB_norm : (Subgroup.centralizer (B : Set G)).Normal := ⟨fun x hx g ↦
    Subgroup.mem_centralizer_iff.mpr fun b hb ↦ by
      have hgb : g⁻¹ * b * g ∈ B := by simpa using ‹B.Normal›.conj_mem b hb g⁻¹
      have hcomm := Subgroup.mem_centralizer_iff.mp hx (g⁻¹ * b * g) hgb
      have h' := congrArg (fun t ↦ g * t * g⁻¹) hcomm
      simpa [mul_assoc] using h'⟩
  have hA_le : (A : Set G) ⊆ (Subgroup.centralizer (B : Set G) : Set G) := fun a ha ↦
    Subgroup.mem_centralizer_iff.mpr fun b hb ↦
      (commutatorElement_eq_one_iff_mul_comm.mp
        (Subgroup.mem_bot.mp (h ▸ Subgroup.commutator_mem_commutator ha hb))).symm
  have hle : Subgroup.normalClosure (A : Set G) ≤ Subgroup.centralizer (B : Set G) :=
    Subgroup.normalClosure_le_normal hA_le
  rw [eq_bot_iff, Subgroup.commutator_le]
  intro x hx b hb
  rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
  exact (Subgroup.mem_centralizer_iff.mp (hle hx) b hb).symm

end PrivateHelpers

/-! ### Theorem 4.6 -/

section Theorem46

/-- For an odd prime $p$ and a $p$-group $G$ of maximal class of order $p^n$ with
$n \ge \max(2p - 6, p + 2)$, $G$ satisfies the Quadratic Conjecture. -/
theorem satisfiesQuadraticConjecture_maximalClass_of_large_order.{u, v} {p : ℕ} [Fact p.Prime]
    (hp_odd : Odd p) {G : Type u} [Group G] (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) (hn : max (2 * p - 6) (p + 2) ≤ n) :
    Group.SatisfiesQuadraticConjecture.{u, v} p G := by
  have := hG.finite
  have hp3 : 3 ≤ p := by
    have h2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    rcases hp_odd with ⟨k, rfl⟩
    omega
  have hn_p2 : p + 2 ≤ n := le_of_max_le_right hn
  have hn_2p : 2 * p - 6 ≤ n := le_of_max_le_left hn
  have hn5 : 5 ≤ n := by omega
  have hn_gt : p + 1 < n := by omega
  rw [Group.satisfiesQuadraticConjecture_iff]
  intro V _ _ _ ρ hF
  by_contra hno; push Not at hno
  have hfaith : Function.Injective ρ := (Representation.isFModule_iff.mp hF).1
  obtain ⟨E, hEq, hwc, _⟩ := ρ.exists_weaklyClosed_isQuadraticOffender hF
  have hEoff : ρ.IsOffender p E := (Representation.isQuadraticOffender_iff.mp hEq).1
  have hEquad : ρ.IsQuadraticSubgroup E := (Representation.isQuadraticOffender_iff.mp hEq).2
  have hEea : E.IsElemAbelian p := (Representation.isOffender_iff.mp hEoff).1
  -- E^G is not abelian (by Theorem 3.4(1)), hence [E, E^G] ≠ 1.
  have hEG_nc : ¬ IsMulCommutative ↥(Subgroup.normalClosure (E : Set G)) := fun hcomm ↦
    not_isOffender_of_le_normal_abelian hG.isPGroup ρ hfaith hno hcomm
      Subgroup.subset_normalClosure hEoff
  have hcomm_E_EG_ne : ⁅E, Subgroup.normalClosure (E : Set G)⁆ ≠ ⊥ := fun hbot ↦
    hEG_nc (isMulCommutative_of_commutator_self_eq_bot (commutator_normalClosure_eq_bot hbot))
  -- [Z_3(G), E] = 1 gives E ≤ C_G(G_{n-3} / G_{n-1}) = G_1.
  have hcomm_Z3_E : ⁅Subgroup.upperCentralSeries G 3, E⁆ = ⊥ :=
    commutator_upperCentralSeries_three_eq_bot hG.isPGroup ρ hF hno hEq hwc
  have hZ3 : Subgroup.upperCentralSeries G 3 = Group.maximalClassSeries G (n - 3) :=
    (hG.maximalClassSeries_sub_eq_upperCentralSeries hcard (j := 3) (by omega)).symm
  have hE_le_tsc : E ≤ Group.twoStepCentralizer G (n - 4) := by
    rw [Group.le_twoStepCentralizer_iff_commutator_le]
    have hEq_lcs : (⊤ : Subgroup G).lowerCentralSeries (n - 4) =
        Group.maximalClassSeries G (n - 3) := by
      have h := Group.maximalClassSeries_add_two G (n - 5)
      rw [show n - 5 + 2 = n - 3 by omega, show n - 5 + 1 = n - 4 by omega] at h
      exact h.symm
    rw [hEq_lcs, Subgroup.commutator_comm, ← hZ3, hcomm_Z3_E]
    exact bot_le
  have hnot_exc : ¬ IsExceptionalMaximalClassPGroup p G :=
    hG.not_isExceptional_of_gt_add_one hcard hn_gt
  have hdeg_pos : 0 < IsMaximalClassPGroup.degreeOfCommutativity G n :=
    hG.degreeOfCommutativity_pos_of_gt_add_one hcard hn_gt
  have hE_le_G1 : E ≤ Group.firstTwoStepCentralizer G := by
    rw [← (hG.not_isExceptional_iff_twoStepCentralizer_eq hcard (by omega)).mp hnot_exc (n - 4)
      (by omega) (by omega)]
    exact hE_le_tsc
  -- E ≤ Ω_1(G_1) = G_{n - p + 1}, hence E^G ≤ G_{n - p + 1}.
  have hE_le_ohm : E ≤ (Group.firstTwoStepCentralizer G).ohm p 1 := fun x hx ↦
    Subgroup.mem_ohm_of_pow_eq_one (hE_le_G1 hx) (by rw [pow_one]; exact hEea.pow_eq_one hx)
  have hE_le_Gnp : E ≤ Group.maximalClassSeries G (n - p + 1) := by
    rwa [hG.ohm_one_firstTwoStepCentralizer hcard hn_gt] at hE_le_ohm
  have hEG_le_Gnp : Subgroup.normalClosure (E : Set G) ≤ Group.maximalClassSeries G (n - p + 1) :=
    Subgroup.normalClosure_le_normal (SetLike.coe_subset_coe.mpr hE_le_Gnp)
  -- [E, E^G] ≤ [G_{n-p+1}, G_{n-p+1}] = [G_{n-p+1}, G_{n-p+2}] ≤ G_{2n-2p+4} ≤ G_{n-2} = Z_2(G).
  have hcomm_le_Z2 : ⁅E, Subgroup.normalClosure (E : Set G)⁆ ≤ Subgroup.upperCentralSeries G 2 := by
    have h1 : ⁅E, Subgroup.normalClosure (E : Set G)⁆ ≤
        ⁅Group.maximalClassSeries G (n - p + 1), Group.maximalClassSeries G (n - p + 1)⁆ :=
      Subgroup.commutator_mono hE_le_Gnp hEG_le_Gnp
    have h2 : ⁅Group.maximalClassSeries G (n - p + 1), Group.maximalClassSeries G (n - p + 1)⁆ ≤
        Group.maximalClassSeries G ((n - p + 1) + (n - p + 2) + 1) := by
      rw [hG.commutator_maximalClassSeries_self_eq hcard (by omega) (n - p + 1)]
      exact hG.commutator_maximalClassSeries_le_of_le_degreeOfCommutativity hcard (by omega)
        (l := 1) hdeg_pos (by omega) (by omega)
    have h3 : Group.maximalClassSeries G ((n - p + 1) + (n - p + 2) + 1) ≤
        Group.maximalClassSeries G (n - 2) :=
      Group.maximalClassSeries_antitone G (by omega)
    rw [← hG.maximalClassSeries_sub_eq_upperCentralSeries hcard (j := 2) (by omega)]
    exact (h1.trans h2).trans h3
  -- Extract 1 ≠ c = [a, b] ∈ Z_2(G); Lemma 3.2(2) + Lemma 3.1 give a quadratic element in Z_2(G).
  obtain ⟨a, haE, b, hbEG, hab_ne⟩ := exists_commutator_ne_one_of_commutator_ne_bot hcomm_E_EG_ne
  have hab_Z2 : ⁅a, b⁆ ∈ Subgroup.upperCentralSeries G 2 :=
    hcomm_le_Z2 (Subgroup.commutator_mem_commutator haE hbEG)
  have ha1 : a ≠ 1 := fun h ↦ hab_ne (by rw [h]; simp)
  have hcomm_Z2_E : ⁅Subgroup.upperCentralSeries G 2, E⁆ = ⊥ :=
    (inf_upperCentralSeries_two_eq_bot_and_commutator_eq_bot hG.isPGroup ρ hF hno hEq hwc).2
  have hcomm_Z2_EG : ⁅Subgroup.upperCentralSeries G 2, Subgroup.normalClosure (E : Set G)⁆ = ⊥ := by
    rw [Subgroup.commutator_comm]
    exact commutator_normalClosure_eq_bot (by rwa [Subgroup.commutator_comm])
  have hca : ⁅a, b⁆ * a = a * ⁅a, b⁆ := commutatorElement_eq_one_iff_mul_comm.mp
    (Subgroup.mem_bot.mp (hcomm_Z2_E ▸ Subgroup.commutator_mem_commutator hab_Z2 haE))
  have hcb : ⁅a, b⁆ * b = b * ⁅a, b⁆ := commutatorElement_eq_one_iff_mul_comm.mp
    (Subgroup.mem_bot.mp (hcomm_Z2_EG ▸ Subgroup.commutator_mem_commutator hab_Z2 hbEG))
  exact no_isQuadraticElem_upperCentralSeries_two hG.isPGroup ρ hF hno hab_Z2
    (isQuadraticElem_commutator_of_mem_centralizer hp_odd ρ hfaith hab_ne hca hcb
      (hEquad.isQuadraticElem hfaith haE ha1))

end Theorem46

/-! ### Main Theorem 1.3 and the $p \le 7$ Corollary -/

section MainTheorem

/-- For an odd prime $p$ and a $p$-group $G$ of maximal class of order $p^n$ with $n \le 8$ or
$n \ge \max(2p - 6, p + 2)$, $G$ satisfies the Quadratic Conjecture. -/
theorem satisfiesQuadraticConjecture_maximalClass_main.{u, v} {p : ℕ} [Fact p.Prime]
    (hp_odd : Odd p) {G : Type u} [Group G] (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) (hn : n ≤ 8 ∨ max (2 * p - 6) (p + 2) ≤ n) :
    Group.SatisfiesQuadraticConjecture.{u, v} p G := by
  rcases hn with hle8 | hge
  · by_cases h5 : n ≤ 5
    · have := hG.finite
      have hcl : Group.nilpotencyClass G ≤ 4 := by
        rw [hG.nilpotencyClass_eq_of_natCard_eq_pow hcard]; omega
      exact satisfiesQuadraticConjecture_of_nilpotencyClass_le_four hG.isPGroup hcl
    · rcases (by omega : n = 6 ∨ n = 7 ∨ n = 8) with rfl | rfl | rfl
      · exact satisfiesQuadraticConjecture_maximalClass_pow_six hG hcard
      · exact satisfiesQuadraticConjecture_maximalClass_pow_seven hG hcard
      · exact satisfiesQuadraticConjecture_maximalClass_pow_eight hp_odd hG hcard
  · exact satisfiesQuadraticConjecture_maximalClass_of_large_order hp_odd hG hcard hge

/-- For every prime $p \le 7$, every $p$-group of maximal class satisfies the Quadratic
Conjecture. -/
theorem satisfiesQuadraticConjecture_maximalClass_of_prime_le_seven.{u, v} {p : ℕ} [Fact p.Prime]
    (hp : p ≤ 7) {G : Type u} [Group G] (hG : IsMaximalClassPGroup p G) :
    Group.SatisfiesQuadraticConjecture.{u, v} p G := by
  by_cases hp2 : p = 2
  · subst hp2
    have := hG.finite
    exact Group.satisfiesQuadraticConjecture_two hG.isPGroup
  · have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
    obtain ⟨n, _, hcard, _⟩ := isMaximalClassPGroup_iff.mp hG
    exact satisfiesQuadraticConjecture_maximalClass_main hp_odd hG hcard (by omega)

end MainTheorem

/-! ### Joint Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- The mod-$3$ Heisenberg group is a $3$-group of maximal class of order $3^3$ and satisfies the
Quadratic Conjecture. -/
theorem satisfiesQuadraticConjecture_heisenbergGroup_zmod_three.{v} :
    IsMaximalClassPGroup 3 (TauCeti.HeisenbergGroup (ZMod 3)) ∧
    Nat.card (TauCeti.HeisenbergGroup (ZMod 3)) = 3 ^ 3 ∧
    Group.SatisfiesQuadraticConjecture.{0, v} 3 (TauCeti.HeisenbergGroup (ZMod 3)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hG : IsMaximalClassPGroup 3 (TauCeti.HeisenbergGroup (ZMod 3)) :=
    isMaximalClassPGroup_heisenbergGroup_zmod
  have hcard : Nat.card (TauCeti.HeisenbergGroup (ZMod 3)) = 3 ^ 3 := by
    rw [TauCeti.HeisenbergGroup.card_eq, Nat.card_zmod]
  exact ⟨hG, hcard, satisfiesQuadraticConjecture_maximalClass_main (by decide) hG hcard (by omega)⟩

/-- `Group.UnipotentShiftFiveThree` is a $5$-group of maximal class of order $5^4$ and satisfies
the Quadratic Conjecture. -/
theorem satisfiesQuadraticConjecture_unipotentShiftFiveThree.{v} :
    IsMaximalClassPGroup 5 Group.UnipotentShiftFiveThree ∧
    Nat.card Group.UnipotentShiftFiveThree = 5 ^ 4 ∧
    Group.SatisfiesQuadraticConjecture.{0, v} 5 Group.UnipotentShiftFiveThree := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hG : IsMaximalClassPGroup 5 Group.UnipotentShiftFiveThree :=
    Group.isMaximalClassPGroup_five_unipotentShiftFiveThree
  have hcard : Nat.card Group.UnipotentShiftFiveThree = 5 ^ 4 :=
    Group.natCard_unipotentShiftFiveThree
  exact ⟨hG, hcard, satisfiesQuadraticConjecture_maximalClass_main (by decide) hG hcard (by omega)⟩

/-- For every $m \ge 2$, `DihedralGroup (2 ^ m)` is a $2$-group of maximal class and satisfies the
Quadratic Conjecture. -/
theorem satisfiesQuadraticConjecture_dihedralGroup_two_pow.{v} {m : ℕ} (hm : 2 ≤ m) :
    IsMaximalClassPGroup 2 (DihedralGroup (2 ^ m)) ∧
    Group.SatisfiesQuadraticConjecture.{0, v} 2 (DihedralGroup (2 ^ m)) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hG : IsMaximalClassPGroup 2 (DihedralGroup (2 ^ m)) :=
    isMaximalClassPGroup_two_dihedralGroup_two_pow hm
  exact ⟨hG, satisfiesQuadraticConjecture_maximalClass_of_prime_le_seven (by omega) hG⟩

end NonVacuityWitnesses

end Papers.arxiv_2309_10474

end
