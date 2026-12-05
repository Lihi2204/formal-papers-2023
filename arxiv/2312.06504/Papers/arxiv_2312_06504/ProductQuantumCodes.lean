module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Dastbasteh, Josu Etxezarreta Martinez,
   Andrew Nemec, Antonio deMarti iOlius, Pedro Crespo Bofill, "An infinite class of quantum
   codes derived from duadic constacyclic codes", arXiv:2312.06504 (v1),
   https://arxiv.org/abs/2312.06504. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06504.ExtendedOddLikeDistance
public import Papers.arxiv_2312_06504.QuantumDuadicExamples

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Preimage Lifts and Quantum Duadic Product Rules (Corollary `\ref{C:5}`)

This module formalizes the full preimage lift construction and Corollary `\ref{C:5}` from
Section 4.2 of `arXiv:2312.06504v1`:

* **Full preimage lift** (`preimageLift_isSplitting`, `preimageLift_quantumCode_params`,
  `exists_dvd_two_pow_odd_add_one_of_three_pow`): for any odd `m` with
  `orderOf a * m ∣ 2 ^ (2 * j - 1) + 1` (including `m = 3 ^ j` for all `j : ℕ`) and any
  `μ_{-2}`-splitting `(U₀, U₁, U₂)` of `Ω_a(n₂)`, lifting to `(extLiftU U₀, extLiftU U₁,
  extLiftU U₂)` yields a `μ_{-2}`-splitting of `Ω_a(m * n₂)` giving a `[[m * n₂, m * |U₀|,
  d_o(C₂)]]₂` binary quantum code with identical classical distance `d(C) = d(C₂)` and matching
  degeneracy status (`Q.IsDegenerate ↔ Q₂.IsDegenerate`).
* **Dimension-one splitting characterization & Corollary `\ref{C:5}`**
  (`coprime_two_pow_odd_add_one_of_card_eq_one`, `cor_C5_part1`, `cor_C5_part2`): any splitting
  `(U₀, U₁, U₂)` with `|U₀| = 1` automatically satisfies `a = 1 ∨ Nat.Coprime 3 n₂` and
  `gcd(n₂, 2^(2j-1)+1) = 1` for all `j ≥ 1`, giving the quantum duadic product rules
  `([[n₁, k, d₁]]₂, [[n₂, 1, d₂]]₂) ↦ [[n₁ * n₂, k, d₁ * d₂]]₂` (when `Q₂` is non-degenerate)
  and `[[m * n₂, m, d₂]]₂` (when `t * m ∣ 2 ^ (2 * j - 1) + 1`, preserving degeneracy).

## Main declarations

* `Papers.arxiv_2312_06504.preimageLift_isSplitting`
* `Papers.arxiv_2312_06504.preimageLift_quantumCode_params`
* `Papers.arxiv_2312_06504.exists_dvd_two_pow_odd_add_one_of_three_pow`
* `Papers.arxiv_2312_06504.coprime_two_pow_odd_add_one_of_card_eq_one`
* `Papers.arxiv_2312_06504.cor_C5_part1`, `Papers.arxiv_2312_06504.cor_C5_part2`

## Source correspondence

* Section 4.2: `Corollary \ref{C:5}` Parts (1) and (2), and its extension to arbitrary `|U₀|`.
-/

@[expose] public section

namespace Papers.arxiv_2312_06504

open Polynomial TauCeti

/-! ### Full Preimage Lift `(extLiftU U₀, extLiftU U₁, extLiftU U₂)` -/

section PreimageLift

private lemma duadicCode_dual_and_params
    {m : ℕ} (hm : Odd m) (a : GF4ˣ) {A₀ A₁ A₂ : Finset (ZMod (orderOf a * m))}
    (hA : IsSplitting m a A₀ A₁ A₂ (-2))
    {L : Type*} [Field L] [Algebra GF4 L] [Algebra.IsAlgebraic GF4 L]
    {γ : L} (hγ : IsConstacyclicRoot m a γ) :
    let hA₁₀ := isCyclotomicUnion_union hA.isUnion_S₁ hA.isUnion_X
    let CA := cyclicCodeOfGenPoly m (genPolyOfSet hm.pos a hγ hA.isUnion_S₁)
    let DA := cyclicCodeOfGenPoly m (genPolyOfSet hm.pos a hγ hA₁₀)
    let hCA : IsHermitianDualContaining CA := duadicCode_hermitianDualContaining hm a hA hγ
    hermitianDual CA = DA ∧ DA ≠ CA ∧
    (crssStabilizerCode hCA).logicalDim = A₀.card ∧
    (crssStabilizerCode hCA).minDist = oddLikeMinWeight CA DA := by
  intro hA₁₀ CA DA hCA
  have hT2 := duadicCode_properties hm a hA hγ
  rcases hT2 with ⟨_, ⟨hCA_dim, _, hDA_dim, _⟩, _, ⟨hdualA, _, _⟩, _⟩
  obtain ⟨hDA_dual, _, _⟩ := hdualA rfl
  change hermitianDual DA = CA at hDA_dual
  have hCA_dual : hermitianDual CA = DA := by rw [← hDA_dual, hermitianDual_hermitianDual]
  have hdual_dim := RingEquiv.finrank_add_finrank_galoisDual (frobeniusEquiv GF4 2) CA
  rw [Fintype.card_fin, ← hermitianDual_def, hCA_dual] at hdual_dim
  have hX_pos : 0 < A₀.card := hA.nonempty_X.card_pos
  have hX_le : A₀.card ≤ m := by
    have hA₀_sub : A₀ ⊆ omegaSet m (orderOf a) := by
      rw [← hA.union_eq]; exact Finset.subset_union_left.trans Finset.subset_union_left
    calc A₀.card ≤ (omegaSet m (orderOf a)).card := Finset.card_le_card hA₀_sub
      _ = m := card_omegaSet hm.pos a
  have hDA_ne : DA ≠ CA := by
    intro heq
    have hdim := congrArg (fun M : LinearCode GF4 (Fin m) ↦ Module.finrank GF4 M) heq
    rw [hDA_dim, hCA_dim] at hdim
    omega
  have hsum : (m + A₀.card) / 2 + (m - A₀.card) / 2 = m := by
    rw [← hCA_dim, ← hDA_dim]
    exact hdual_dim
  have hdim_eq : (crssStabilizerCode hCA).logicalDim = A₀.card := by
    rw [logicalDim_crssStabilizerCode, hCA_dim]
    omega
  have hdist_eq : (crssStabilizerCode hCA).minDist = oddLikeMinWeight CA DA := by
    rw [minDist_crssStabilizerCode_of_ne hCA (hCA_dual ▸ hDA_ne), hCA_dual, oddLikeMinWeight_def]
  exact ⟨hCA_dual, hDA_ne, hdim_eq, hdist_eq⟩

private lemma coset_negTwo_eq_of_dvd {n : ℕ} (hn : Odd n) (a : GF4ˣ) {s : ZMod (orderOf a * n)}
    {E : ℕ} (hE : Odd E) (hdvd : orderOf a * (n / Nat.gcd n s.val) ∣ 2 ^ E + 1) :
    (cyclotomicCoset4 (orderOf a * n) s).image (multiplier (orderOf a * n) (-2)) =
      cyclotomicCoset4 (orderOf a * n) s := by
  have hne : NeZero (orderOf a * n) := neZero_orderOf_mul hn.pos a
  have hcop4 : Nat.Coprime 4 (orderOf a * n) := coprime_four_orderOf_mul hn a
  have hE_pos : 1 ≤ E := hE.pos
  let K := (E + 1) / 2
  have hK_eq : 2 * K - 1 = E := by obtain ⟨k, hk⟩ := hE; omega
  have h2k_eq : 2 * (4 ^ K + 2 : ℤ) = 4 * ((2 ^ E + 1 : ℕ) : ℤ) := by
    have h4K : (4 : ℤ) ^ K = (2 : ℤ) * (2 : ℤ) ^ E := by
      rw [show (4 : ℤ) = (2 : ℤ) ^ 2 by norm_num, ← pow_mul]
      rw [show 2 * K = 1 + E by omega, pow_add, pow_one]
    push_cast [h4K]
    ring
  have hdvd_s_int : ((orderOf a * n : ℕ) : ℤ) ∣ (s.val : ℤ) * ((2 ^ E + 1 : ℕ) : ℤ) := by
    have hn_eq : orderOf a * n = Nat.gcd n s.val * (orderOf a * (n / Nat.gcd n s.val)) := by
      rw [mul_left_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_left n s.val)]
    have hdvd_nat : orderOf a * n ∣ s.val * (2 ^ E + 1) := by
      conv_lhs => rw [hn_eq]
      exact Nat.mul_dvd_mul (Nat.gcd_dvd_right n s.val) hdvd
    exact_mod_cast hdvd_nat
  have hdvd_2 : ((orderOf a * n : ℕ) : ℤ) ∣ (s.val : ℤ) * (4 ^ K + 2 : ℤ) := by
    have hcop2 : IsCoprime (2 : ℤ) ((orderOf a * n : ℕ) : ℤ) := by
      obtain ⟨k, hk⟩ := odd_orderOf_mul hn a
      exact ⟨-(k : ℤ), 1, by push_cast [hk]; ring⟩
    refine hcop2.symm.dvd_of_dvd_mul_left ?_
    have hmul2 : (2 : ℤ) * ((s.val : ℤ) * (4 ^ K + 2)) =
        (4 : ℤ) * ((s.val : ℤ) * ((2 ^ E + 1 : ℕ) : ℤ)) := by
      calc (2 : ℤ) * ((s.val : ℤ) * (4 ^ K + 2))
          = (s.val : ℤ) * (2 * (4 ^ K + 2)) := by ring
        _ = (s.val : ℤ) * (4 * ((2 ^ E + 1 : ℕ) : ℤ)) := by rw [h2k_eq]
        _ = (4 : ℤ) * ((s.val : ℤ) * ((2 ^ E + 1 : ℕ) : ℤ)) := by ring
    rw [hmul2]
    exact dvd_mul_of_dvd_right hdvd_s_int 4
  have hz0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (orderOf a * n)).mpr hdvd_2
  push_cast at hz0
  rw [ZMod.natCast_zmod_val] at hz0
  have hs_fix_pow : (-2 : ZMod (orderOf a * n)) * s = s * (4 : ZMod (orderOf a * n)) ^ K := by
    linear_combination -hz0
  rw [image_negTwo_cyclotomicCoset4 hn a s, cyclotomicCoset4_def, cyclotomicCoset4_def]
  exact ZMod.cyclotomicCoset_eq_of_mem hcop4 ((ZMod.mem_cyclotomicCoset).mpr ⟨K, hs_fix_pow⟩)

private lemma zmod_pow_neg_one_pow_odd {M : ℕ} {z : ℤ} {a b : ℕ} {p : ℕ}
    (hp : Nat.Prime p) (hp_odd : p ≠ 2) (ha : 1 ≤ a)
    (hz : z ≡ -1 [ZMOD (p ^ a : ℕ)]) (hM_odd : Odd M) (hpb : p ^ b ∣ M) :
    z ^ M ≡ -1 [ZMOD (p ^ (a + b) : ℕ)] := by
  have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
  induction b generalizing M with
  | zero =>
    rw [add_zero]
    have hcast : ((z : ZMod (p ^ a)) ^ M) = (-1 : ZMod (p ^ a)) ^ M := by
      have h1 : (z : ZMod (p ^ a)) = -1 := by
        simpa using (ZMod.intCast_eq_intCast_iff z (-1) (p ^ a)).mpr hz
      rw [h1]
    rw [hM_odd.neg_one_pow] at hcast
    exact (ZMod.intCast_eq_intCast_iff (z ^ M) (-1) (p ^ a)).mp (by simpa using hcast)
  | succ b ih =>
    have hM_dvd : p ∣ M := dvd_trans (dvd_pow_self p (Nat.succ_ne_zero b)) hpb
    obtain ⟨M', rfl⟩ := hM_dvd
    have hM'_odd : Odd M' := (Nat.odd_mul.mp hM_odd).2
    have hpb' : p ^ b ∣ M' := by
      rw [pow_succ'] at hpb
      exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hpb
    have ih_res := ih hM'_odd hpb'
    obtain ⟨c, hc⟩ : ((p ^ (a + b) : ℕ) : ℤ) ∣ z ^ M' - (-1) :=
      Int.modEq_iff_dvd.mp ih_res.symm
    have hzm : z ^ M' = -1 + ((p ^ (a + b) : ℕ) : ℤ) * c := by omega
    rw [mul_comm p M', pow_mul, hzm, add_comm (-1 : ℤ) _]
    have hbin := add_pow (((p ^ (a + b) : ℕ) : ℤ) * c) (-1 : ℤ) p
    rw [Finset.sum_range_succ'] at hbin
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
      mul_one] at hbin
    have hneg1 : (-1 : ℤ) ^ p = -1 := (Nat.Prime.odd_of_ne_two hp hp_odd).neg_one_pow
    have htail_dvd : ((p ^ (a + (b + 1)) : ℕ) : ℤ) ∣
        ∑ j ∈ Finset.range p, (((p ^ (a + b) : ℕ) : ℤ) * c) ^ (j + 1) *
          (-1 : ℤ) ^ (p - (j + 1)) * (p.choose (j + 1) : ℤ) := by
      refine Finset.dvd_sum fun j _ ↦ ?_
      cases j with
      | zero =>
        simp only [zero_add, pow_one, Nat.choose_one_right]
        have heq : ((p ^ (a + b) : ℕ) : ℤ) * c * (-1) ^ (p - 1) * (p : ℤ) =
            ((p ^ (a + (b + 1)) : ℕ) : ℤ) * (c * (-1) ^ (p - 1)) := by
          have hp_eq : p ^ (a + (b + 1)) = p ^ (a + b) * p := by rw [← add_assoc, pow_succ]
          rw [hp_eq]
          push_cast
          ring
        rw [heq]; exact dvd_mul_right _ _
      | succ k =>
        have hexp : a + (b + 1) ≤ (a + b) * (k + 2) := by nlinarith
        have hpow_dvd : ((p ^ (a + (b + 1)) : ℕ) : ℤ) ∣ ((p ^ (a + b) : ℕ) : ℤ) ^ (k + 2) := by
          exact_mod_cast (by rw [← pow_mul]; exact pow_dvd_pow p hexp :
            p ^ (a + (b + 1)) ∣ (p ^ (a + b)) ^ (k + 2))
        rw [mul_pow]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpow_dvd _) _) _
    rw [hbin, hneg1]
    exact (Int.modEq_iff_dvd.mpr (by
      rw [sub_neg_eq_add, add_assoc, neg_add_cancel, add_zero]
      exact htail_dvd)).symm

private lemma dvd_two_pow_odd_add_one_mul_lift {A B m M e₁ e₂ : ℕ}
    (hA_odd : Odd A) (hm_odd : Odd m) (hM_odd : Odd M)
    (he₁_odd : Odd e₁) (he₂_odd : Odd e₂)
    (hA : A ∣ 2 ^ e₁ + 1) (hB : B ∣ 2 ^ e₂ + 1) (hmB : m ∣ B) (hmM : m ∣ M) :
    m * A ∣ 2 ^ (e₁ * e₂ * M) + 1 := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hpk
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  have hm_pos : 0 < m := hm_odd.pos
  have hA_pos : 0 < A := hA_odd.pos
  have hk_le : k ≤ (m * A).factorization p := by
    rw [← hp.pow_dvd_iff_le_factorization (Nat.mul_pos hm_pos hA_pos).ne']
    exact hpk
  rw [Nat.factorization_mul hm_pos.ne' hA_pos.ne', Finsupp.add_apply] at hk_le
  let a := A.factorization p
  let b := m.factorization p
  have hpa : p ^ a ∣ A := Nat.ordProj_dvd A p
  have hpb : p ^ b ∣ m := Nat.ordProj_dvd m p
  have hp_odd : p ≠ 2 := by
    intro h2
    subst h2
    have h2dvd : 2 ∣ m * A := dvd_trans (pow_dvd_pow 2 hk_pos) hpk
    obtain ⟨q, hq⟩ := hm_odd.mul hA_odd
    omega
  rcases Nat.eq_zero_or_pos a with ha0 | ha_pos
  · have hk_le_b : k ≤ b := by omega
    have hpk_B : p ^ k ∣ 2 ^ e₂ + 1 :=
      dvd_trans (pow_dvd_pow p hk_le_b) (dvd_trans hpb (dvd_trans hmB hB))
    have heM_odd : Odd (e₁ * M) := he₁_odd.mul hM_odd
    have hcast : (2 : ZMod (p ^ k)) ^ e₂ = -1 := by
      have hz0 : ((2 ^ e₂ + 1 : ℕ) : ZMod (p ^ k)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hpk_B
      push_cast at hz0
      exact eq_neg_of_add_eq_zero_left hz0
    have hpow_z : ((2 ^ (e₁ * e₂ * M) + 1 : ℕ) : ZMod (p ^ k)) = 0 := by
      have hexp : e₁ * e₂ * M = e₂ * (e₁ * M) := by ring
      push_cast
      rw [hexp, pow_mul, hcast, heM_odd.neg_one_pow, neg_add_cancel]
    exact (ZMod.natCast_eq_zero_iff _ _).mp hpow_z
  · have hz_a : ((2 ^ e₁ : ℕ) : ℤ) ≡ -1 [ZMOD (p ^ a : ℕ)] := by
      have hd0 : ((p ^ a : ℕ) : ℤ) ∣ ((2 ^ e₁ : ℕ) : ℤ) + 1 := by
        exact_mod_cast dvd_trans hpa hA
      exact Int.modEq_iff_dvd.mpr
        (by rw [show (-1 : ℤ) - ((2 ^ e₁ : ℕ) : ℤ) = -(((2 ^ e₁ : ℕ) : ℤ) + 1) by ring]
            exact dvd_neg.mpr hd0)
    have hres := zmod_pow_neg_one_pow_odd hp hp_odd ha_pos hz_a (he₂_odd.mul hM_odd)
      (dvd_trans (dvd_trans hpb hmM) (dvd_mul_left M e₂))
    have hdvd_ab : p ^ (a + b) ∣ 2 ^ (e₁ * e₂ * M) + 1 := by
      have hd := Int.modEq_iff_dvd.mp hres.symm
      have hd' : ((p ^ (a + b) : ℕ) : ℤ) ∣ ((2 ^ (e₁ * e₂ * M) + 1 : ℕ) : ℤ) := by
        convert hd using 1
        push_cast
        rw [← pow_mul, mul_assoc]
        ring
      exact_mod_cast hd'
    have hk_le' : k ≤ a + b := by omega
    exact dvd_trans (pow_dvd_pow p hk_le') hdvd_ab

/-- **Full preimage lift (`extLiftU`)**: For any odd `m, n₂`, `a ∈ 𝔽₄ˣ`, any `μ_{-2}`-splitting
`(U₀, U₁, U₂)` of `Ω_a(n₂)` (of arbitrary dimension `|U₀|`), and any `j ≥ 1` with
`orderOf a * m ∣ 2 ^ (2 * j - 1) + 1`, the preimages `(extLiftU U₀, extLiftU U₁, extLiftU U₂)`
form a `μ_{-2}`-splitting of `Ω_a(m * n₂)` with cardinalities `m * |U_k|`. -/
theorem preimageLift_isSplitting {m n₂ : ℕ} (hm : Odd m) (hn₂ : Odd n₂) (a : GF4ˣ)
    {U₀ U₁ U₂ : Finset (ZMod (orderOf a * n₂))} (hU : IsSplitting n₂ a U₀ U₁ U₂ (-2))
    (hjm : ∃ j : ℕ, 1 ≤ j ∧ (orderOf a * m) ∣ 2 ^ (2 * j - 1) + 1) :
    let S₀ := extLiftU m n₂ a U₀
    let S₁ := extLiftU m n₂ a U₁
    let S₂ := extLiftU m n₂ a U₂
    IsSplitting (m * n₂) a S₀ S₁ S₂ (-2) ∧
    S₀.card = m * U₀.card ∧
    S₁.card = m * U₁.card ∧
    S₂.card = m * U₂.card := by
  intro S₀ S₁ S₂
  have hn_odd : Odd (m * n₂) := hm.mul hn₂
  have hne₂ : NeZero (orderOf a * n₂) := neZero_orderOf_mul hn₂.pos a
  have hne : NeZero (orderOf a * (m * n₂)) := neZero_orderOf_mul hn_odd.pos a
  have hcop_mul : Int.gcd (-2) (orderOf a * (m * n₂)) = 1 := by
    have hodd_prod : Odd (orderOf a * (m * n₂)) := odd_orderOf_mul hn_odd a
    change (-2 : ℤ).natAbs.gcd ((orderOf a : ℤ) * ((m : ℤ) * (n₂ : ℤ))).natAbs = 1
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast,
      Int.natAbs_natCast, show (-2 : ℤ).natAbs = 2 by rfl]
    exact (Nat.coprime_two_left.mpr hodd_prod).gcd_eq_one
  have hunion_eq : S₀ ∪ S₁ ∪ S₂ = omegaSet (m * n₂) (orderOf a) := by
    have hsub : S₀ ∪ S₁ ∪ S₂ ⊆ omegaSet (m * n₂) (orderOf a) := by
      have hU₀_sub : U₀ ⊆ omegaSet n₂ (orderOf a) := by
        rw [← hU.union_eq]; exact Finset.subset_union_left.trans Finset.subset_union_left
      have hU₁_sub : U₁ ⊆ omegaSet n₂ (orderOf a) := by
        rw [← hU.union_eq]; exact Finset.subset_union_right.trans Finset.subset_union_left
      have hU₂_sub : U₂ ⊆ omegaSet n₂ (orderOf a) := by
        rw [← hU.union_eq]; exact Finset.subset_union_right
      exact Finset.union_subset (Finset.union_subset (extLiftU_subset_omegaSet hm hn₂ a hU₀_sub)
        (extLiftU_subset_omegaSet hm hn₂ a hU₁_sub)) (extLiftU_subset_omegaSet hm hn₂ a hU₂_sub)
    refine Finset.eq_of_subset_of_card_le hsub ?_
    have hd01 : Disjoint S₀ S₁ := by
      rw [Finset.disjoint_left]; intro x hx0 hx1
      rw [mem_extLiftU_iff hm.pos hn₂.pos] at hx0 hx1
      exact Finset.disjoint_left.mp hU.disjoint_XS₁ hx0 hx1
    have hd02 : Disjoint S₀ S₂ := by
      rw [Finset.disjoint_left]; intro x hx0 hx2
      rw [mem_extLiftU_iff hm.pos hn₂.pos] at hx0 hx2
      exact Finset.disjoint_left.mp hU.disjoint_XS₂ hx0 hx2
    have hd12 : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rw [mem_extLiftU_iff hm.pos hn₂.pos] at hx1 hx2
      exact Finset.disjoint_left.mp hU.disjoint_S₁S₂ hx1 hx2
    have hU_sum : U₀.card + U₁.card + U₂.card = n₂ := by
      rw [← Finset.card_union_of_disjoint hU.disjoint_XS₁,
        ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
          ⟨hU.disjoint_XS₂, hU.disjoint_S₁S₂⟩),
        hU.union_eq, card_omegaSet hn₂.pos a]
    rw [card_omegaSet hn_odd.pos a,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
      Finset.card_union_of_disjoint hd01,
      card_extLiftU hm.pos hn₂.pos, card_extLiftU hm.pos hn₂.pos, card_extLiftU hm.pos hn₂.pos]
    refine (calc m * n₂ = m * (U₀.card + U₁.card + U₂.card) := by rw [hU_sum]
      _ = m * U₀.card + m * U₁.card + m * U₂.card := by ring).le
  have hdisj01 : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]; intro x hx0 hx1
    rw [mem_extLiftU_iff hm.pos hn₂.pos] at hx0 hx1
    exact Finset.disjoint_left.mp hU.disjoint_XS₁ hx0 hx1
  have hdisj02 : Disjoint S₀ S₂ := by
    rw [Finset.disjoint_left]; intro x hx0 hx2
    rw [mem_extLiftU_iff hm.pos hn₂.pos] at hx0 hx2
    exact Finset.disjoint_left.mp hU.disjoint_XS₂ hx0 hx2
  have hdisj12 : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rw [mem_extLiftU_iff hm.pos hn₂.pos] at hx1 hx2
    exact Finset.disjoint_left.mp hU.disjoint_S₁S₂ hx1 hx2
  have hfix : ∀ s ∈ S₀,
      (cyclotomicCoset4 (orderOf a * (m * n₂)) s).image (multiplier (orderOf a * (m * n₂)) (-2)) =
        cyclotomicCoset4 (orderOf a * (m * n₂)) s := by
    intro s hs
    rw [mem_extLiftU_iff hm.pos hn₂.pos] at hs
    let u := ZMod.castHom (dvd_mul_mid m n₂ a) (ZMod (orderOf a * n₂)) s
    have hu_omega : u ∈ omegaSet n₂ (orderOf a) := by
      rw [← hU.union_eq]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hs)
    obtain ⟨r, hr1, _, hr_dvd⟩ :=
      (fix_coset_negTwo_iff_dvd_two_pow_odd_add_one hn₂ a hu_omega).mp (hU.fix_coset u hs)
    obtain ⟨j, hj1, hj_dvd⟩ := hjm
    let e₁ := 2 * r - 1
    let e₂ := 2 * j - 1
    let M := m * n₂
    let E := e₁ * e₂ * M
    have he₁_odd : Odd e₁ := ⟨r - 1, by omega⟩
    have he₂_odd : Odd e₂ := ⟨j - 1, by omega⟩
    have hE_odd : Odd E := (he₁_odd.mul he₂_odd).mul hn_odd
    have hA_odd : Odd (orderOf a * (n₂ / Nat.gcd n₂ u.val)) :=
      odd_orderOf_mul (hn₂.of_dvd_nat (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n₂ u.val))) a
    have hlte := dvd_two_pow_odd_add_one_mul_lift hA_odd hm (hm.mul hn₂) he₁_odd he₂_odd
      hr_dvd hj_dvd (dvd_mul_left m (orderOf a)) (dvd_mul_right m n₂)
    have hg₀_dvd_s : Nat.gcd n₂ u.val ∣ s.val := by
      have hmod : s.val ≡ u.val [MOD orderOf a * n₂] := by
        have hz : ((s.val : ℕ) : ZMod (orderOf a * n₂)) =
            ((u.val : ℕ) : ZMod (orderOf a * n₂)) := by
          dsimp only [u]; rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_zmod_val]
        exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hz
      have hd_mod : Nat.gcd n₂ u.val ∣ orderOf a * n₂ :=
        dvd_trans (Nat.gcd_dvd_left n₂ u.val) (dvd_mul_left n₂ (orderOf a))
      exact (Nat.ModEq.dvd_iff hmod hd_mod).mpr (Nat.gcd_dvd_right n₂ u.val)
    have hg₀_dvd_g : Nat.gcd n₂ u.val ∣ Nat.gcd (m * n₂) s.val :=
      Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left n₂ u.val) (dvd_mul_left n₂ m)) hg₀_dvd_s
    have hdiv_dvd : (m * n₂) / Nat.gcd (m * n₂) s.val ∣ m * (n₂ / Nat.gcd n₂ u.val) := by
      have hg₀_pos : 0 < Nat.gcd n₂ u.val := Nat.gcd_pos_of_pos_left u.val hn₂.pos
      have h1 : Nat.gcd (m * n₂) s.val * ((m * n₂) / Nat.gcd (m * n₂) s.val) = m * n₂ :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      have h2 : Nat.gcd n₂ u.val * (n₂ / Nat.gcd n₂ u.val) = n₂ :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      obtain ⟨q, hq⟩ := hg₀_dvd_g
      have h1' : Nat.gcd n₂ u.val * (q * ((m * n₂) / Nat.gcd (m * n₂) s.val)) = m * n₂ := by
        calc Nat.gcd n₂ u.val * (q * ((m * n₂) / Nat.gcd (m * n₂) s.val))
            = (Nat.gcd n₂ u.val * q) * ((m * n₂) / Nat.gcd (m * n₂) s.val) := by ring
          _ = Nat.gcd (m * n₂) s.val * ((m * n₂) / Nat.gcd (m * n₂) s.val) := by rw [← hq]
          _ = m * n₂ := h1
      have h3 : Nat.gcd n₂ u.val * (q * ((m * n₂) / Nat.gcd (m * n₂) s.val)) =
          Nat.gcd n₂ u.val * (m * (n₂ / Nat.gcd n₂ u.val)) := by
        calc Nat.gcd n₂ u.val * (q * ((m * n₂) / Nat.gcd (m * n₂) s.val))
            = m * n₂ := h1'
          _ = m * (Nat.gcd n₂ u.val * (n₂ / Nat.gcd n₂ u.val)) := by rw [h2]
          _ = Nat.gcd n₂ u.val * (m * (n₂ / Nat.gcd n₂ u.val)) := by ring
      have h4 := Nat.eq_of_mul_eq_mul_left hg₀_pos h3
      exact ⟨q, by rw [← h4, mul_comm q _]⟩
    have hmain_dvd : orderOf a * ((m * n₂) / Nat.gcd (m * n₂) s.val) ∣ 2 ^ E + 1 :=
      dvd_trans (by
        calc orderOf a * ((m * n₂) / Nat.gcd (m * n₂) s.val)
            ∣ orderOf a * (m * (n₂ / Nat.gcd n₂ u.val)) := Nat.mul_dvd_mul_left _ hdiv_dvd
          _ = m * (orderOf a * (n₂ / Nat.gcd n₂ u.val)) := by ring) hlte
    exact coset_negTwo_eq_of_dvd hn_odd a hE_odd hmain_dvd
  exact ⟨⟨hcop_mul, isCyclotomicUnion_extLiftU hm hn₂ a hU.isUnion_X,
    isCyclotomicUnion_extLiftU hm hn₂ a hU.isUnion_S₁,
    isCyclotomicUnion_extLiftU hm hn₂ a hU.isUnion_S₂,
    hunion_eq, (hU.nonempty_X.product ⟨0, Finset.mem_range.mpr hm.pos⟩).image _,
    (hU.nonempty_S₁.product ⟨0, Finset.mem_range.mpr hm.pos⟩).image _,
    (hU.nonempty_S₂.product ⟨0, Finset.mem_range.mpr hm.pos⟩).image _,
    hdisj01, hdisj02, hdisj12,
    (image_extLiftU_multiplier hm.pos hn₂.pos a hcop_mul U₁).trans (congrArg _ hU.map_S₁),
    (image_extLiftU_multiplier hm.pos hn₂.pos a hcop_mul U₂).trans (congrArg _ hU.map_S₂),
    hfix⟩,
    card_extLiftU hm.pos hn₂.pos a U₀, card_extLiftU hm.pos hn₂.pos a U₁,
    card_extLiftU hm.pos hn₂.pos a U₂⟩

/-- **Quantum parameters of the full preimage lift**: For any odd `m, n₂`, `a ∈ 𝔽₄ˣ`, any
`μ_{-2}`-splitting `(U₀, U₁, U₂)` of `Ω_a(n₂)` (with arbitrary `|U₀|`), and any `j ≥ 1` with
`orderOf a * m ∣ 2 ^ (2 * j - 1) + 1`, the preimage-lifted splitting `(extLiftU U₀, extLiftU U₁,
extLiftU U₂)` yields an odd-like duadic `a`-constacyclic code `C` of length `m * n₂` whose binary
stabilizer code `Q` has parameters `[[m * n₂, m * |U₀|, Q₂.minDist]]₂`, classical distance
`d(C) = d(C₂)`, and `Q.IsDegenerate ↔ Q₂.IsDegenerate`. -/
theorem preimageLift_quantumCode_params {m n₂ : ℕ} (hm : Odd m) (hn₂ : Odd n₂)
    (a : GF4ˣ) {U₀ U₁ U₂ : Finset (ZMod (orderOf a * n₂))}
    (hU : IsSplitting n₂ a U₀ U₁ U₂ (-2))
    (hjm : ∃ j : ℕ, 1 ≤ j ∧ (orderOf a * m) ∣ 2 ^ (2 * j - 1) + 1)
    {K₂ : Type*} [Field K₂] [Algebra GF4 K₂] [Algebra.IsAlgebraic GF4 K₂]
    {α₂ : K₂} (hα₂ : IsConstacyclicRoot n₂ a α₂) :
    let C₂ := cyclicCodeOfGenPoly n₂ (genPolyOfSet hn₂.pos a hα₂ hU.isUnion_S₁)
    let hC₂ : IsHermitianDualContaining C₂ := duadicCode_hermitianDualContaining hn₂ a hU hα₂
    let Q₂ := crssStabilizerCode hC₂
    ∃ (C : LinearCode GF4 (Fin (m * n₂))) (hC : IsHermitianDualContaining C),
      TauCeti.IsConstacyclicCode a C ∧
      let Q := crssStabilizerCode hC
      Q.logicalDim = m * U₀.card ∧
      Q.minDist = Q₂.minDist ∧
      (let _ := Classical.decEq GF4; (C : Set (Fin (m * n₂) → GF4)).hammingMinDist) =
        (let _ := Classical.decEq GF4; (C₂ : Set (Fin n₂ → GF4)).hammingMinDist) ∧
      (Q.IsDegenerate ↔ Q₂.IsDegenerate) := by
  classical
  intro C₂ hC₂ Q₂
  let hU₁₀ := isCyclotomicUnion_union hU.isUnion_S₁ hU.isUnion_X
  have hn_odd : Odd (m * n₂) := hm.mul hn₂
  have : NeZero (m * n₂) := ⟨Nat.mul_ne_zero hm.pos.ne' hn₂.pos.ne'⟩
  obtain ⟨hS, hS₀_card, _, _⟩ := preimageLift_isSplitting hm hn₂ a hU hjm
  obtain ⟨K, _, _, _, δ, hδ⟩ := isPrimitiveRoot_constacyclic_exists (m * n₂) hn_odd a
  let C := cyclicCodeOfGenPoly (m * n₂) (genPolyOfSet hn_odd.pos a hδ hS.isUnion_S₁)
  have hC : IsHermitianDualContaining C := duadicCode_hermitianDualContaining hn_odd a hS hδ
  have hS₁_sub : extLiftU m n₂ a U₁ ⊆ omegaSet (m * n₂) (orderOf a) := by
    rw [← hS.union_eq]; exact Finset.subset_union_right.trans Finset.subset_union_left
  have hC_consta : TauCeti.IsConstacyclicCode a C :=
    TauCeti.isConstacyclicCode_cyclicCodeOfGenPoly
      (genPolyOfSet_dvd_X_pow_sub_C hn_odd.pos a hδ hS₁_sub hS.isUnion_S₁)
  obtain ⟨hC_dual_eq, hD_ne_C, hQ_dim', hQ_dist'⟩ := duadicCode_dual_and_params hn_odd a hS hδ
  have hQ_dim : (crssStabilizerCode hC).logicalDim = m * U₀.card := hQ_dim'.trans hS₀_card
  let hβ₂ := isConstacyclicRoot_pow_left hm.pos hδ
  have hwt := preimageLift_weights_eq hm hn₂ a hU hδ
  obtain ⟨u, e, hequiv⟩ := duadicCode_root_equiv hn₂ a hβ₂ hα₂
  have hU₁_sub : U₁ ⊆ omegaSet n₂ (orderOf a) := by
    rw [← hU.union_eq]; exact Finset.subset_union_right.trans Finset.subset_union_left
  have hU₁₀_sub : U₁ ∪ U₀ ⊆ omegaSet n₂ (orderOf a) := by
    rw [← hU.union_eq]
    exact Finset.union_subset (Finset.subset_union_right.trans Finset.subset_union_left)
      (Finset.subset_union_left.trans Finset.subset_union_left)
  have hparams := duadicCode_params_of_monomialEquiv u e
    (hequiv hU₁_sub hU.isUnion_S₁) (hequiv hU₁₀_sub hU₁₀)
  obtain ⟨hC₂_dual_eq, hD₂_ne_C₂, _, hQ₂_dist'⟩ := duadicCode_dual_and_params hn₂ a hU hα₂
  have hQ_dist : (crssStabilizerCode hC).minDist = Q₂.minDist := by
    rw [hQ_dist', hQ₂_dist']
    exact hwt.2.2.trans hparams.2.2.2
  have hC_dist : (C : Set (Fin (m * n₂) → GF4)).hammingMinDist =
      (C₂ : Set (Fin n₂ → GF4)).hammingMinDist := hwt.1.trans hparams.2.1
  have hdeg_iff : (crssStabilizerCode hC).IsDegenerate ↔ Q₂.IsDegenerate := by
    rw [← not_iff_not,
      ← hammingMinDist_eq_oddLikeMinWeight_iff_not_isDegenerate hC hC_dual_eq hD_ne_C,
      ← hammingMinDist_eq_oddLikeMinWeight_iff_not_isDegenerate hC₂ hC₂_dual_eq hD₂_ne_C₂,
      hC_dist, hwt.2.2.trans hparams.2.2.2]
  exact ⟨C, hC, hC_consta, hQ_dim, hQ_dist, hC_dist, hdeg_iff⟩

/-- For any `a ∈ 𝔽₄ˣ` and `j : ℕ`, `m = 3 ^ j` satisfies `orderOf a * m ∣ 2 ^ (2 * r - 1) + 1`
for `r = (3 ^ j + 1) / 2 ≥ 1`. -/
theorem exists_dvd_two_pow_odd_add_one_of_three_pow (a : GF4ˣ) (j : ℕ) :
    ∃ r : ℕ, 1 ≤ r ∧ (orderOf a * 3 ^ j) ∣ 2 ^ (2 * r - 1) + 1 := by
  have h3_odd : Odd (3 ^ j) := (by decide : Odd 3).pow
  obtain ⟨k, hk⟩ := h3_odd
  refine ⟨k + 1, by omega, ?_⟩
  rw [show 2 * (k + 1) - 1 = 3 ^ j by omega]
  have hdvd_3 : orderOf a * 3 ^ j ∣ 3 ^ (j + 1) := by
    rw [pow_succ']
    exact Nat.mul_dvd_mul_right (gf4_orderOf_unit_dvd_three a) (3 ^ j)
  exact dvd_trans hdvd_3 (three_pow_succ_dvd_two_pow_three_pow_add_one j)

end PreimageLift

/-! ### Dimension-One Characterization and Corollary `\ref{C:5}` -/

section CorollaryC5

/-- Any `μ_{-2}`-splitting `(U₀, U₁, U₂)` of `Ω_a(n₂)` with `|U₀| = 1` automatically satisfies
`a = 1 ∨ Nat.Coprime 3 n₂` and `Nat.Coprime n₂ (2 ^ (2 * j - 1) + 1)` for every `j ≥ 1`. -/
theorem coprime_two_pow_odd_add_one_of_card_eq_one {n₂ : ℕ} (hn₂ : Odd n₂) (a : GF4ˣ)
    {U₀ U₁ U₂ : Finset (ZMod (orderOf a * n₂))} (hU : IsSplitting n₂ a U₀ U₁ U₂ (-2))
    (hU₀_card : U₀.card = 1) :
    (a = 1 ∨ Nat.Coprime 3 n₂) ∧
    ∀ j : ℕ, 1 ≤ j → Nat.Coprime n₂ (2 ^ (2 * j - 1) + 1) := by
  have hne₂ : NeZero (orderOf a * n₂) := neZero_orderOf_mul hn₂.pos a
  have hcop3 : a = 1 ∨ Nat.Coprime 3 n₂ :=
    coprime_three_of_splitting_card_eq_one hn₂ a hU hU₀_card
  refine ⟨hcop3, fun j hj ↦ ?_⟩
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne1
  obtain ⟨p, hp, hdvd_gcd⟩ := Nat.exists_prime_and_dvd hne1
  have hp_n₂ : p ∣ n₂ := hdvd_gcd.trans (Nat.gcd_dvd_left _ _)
  have hp_pow : p ∣ 2 ^ (2 * j - 1) + 1 := hdvd_gcd.trans (Nat.gcd_dvd_right _ _)
  have hp_ne2 : p ≠ 2 := by
    intro h2; subst h2
    obtain ⟨k, hk⟩ := hn₂
    omega
  have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
  let m := n₂ / p
  have hmp : m * p = n₂ := Nat.div_mul_cancel hp_n₂
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn₂.pos hp_n₂) hp.pos
  have hexists_s : ∃ s ∈ omegaSet n₂ (orderOf a), m ∣ s.val ∧ s ∉ U₀ := by
    rcases gf4_orderOf_unit_eq_one_or_three a with ht | ht
    · have hm_eq : orderOf a * n₂ = n₂ := by rw [ht, one_mul]
      let f : Fin p → ZMod (orderOf a * n₂) := fun r ↦ ((r.1 * m : ℕ) : ZMod (orderOf a * n₂))
      have hf_inj : Function.Injective f := by
        intro r₁ r₂ heq
        have hv := congrArg ZMod.val heq
        have hlt₁ : r₁.1 * m < orderOf a * n₂ := by
          rw [hm_eq, ← hmp, mul_comm m p]; exact Nat.mul_lt_mul_of_pos_right r₁.isLt hm_pos
        have hlt₂ : r₂.1 * m < orderOf a * n₂ := by
          rw [hm_eq, ← hmp, mul_comm m p]; exact Nat.mul_lt_mul_of_pos_right r₂.isLt hm_pos
        dsimp only [f] at hv
        rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hv
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right hm_pos hv)
      have hcard_img : (Finset.univ.image f).card = p := by
        rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
      have hnot_sub : ¬ Finset.univ.image f ⊆ U₀ := fun hsub ↦ by
        have hle := (Finset.card_le_card hsub).trans_eq hU₀_card
        omega
      obtain ⟨s, hs_img, hs_notU₀⟩ := Finset.not_subset.mp hnot_sub
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hs_img
      have hlt : r.1 * m < orderOf a * n₂ := by
        rw [hm_eq, ← hmp, mul_comm m p]; exact Nat.mul_lt_mul_of_pos_right r.isLt hm_pos
      refine ⟨f r, ?_, ?_, hs_notU₀⟩
      · rw [mem_omegaSet_iff hn₂.pos a]
        exact (congrArg (fun t ↦ (f r).val % t) ht).trans
          ((Nat.mod_one _).trans ((Nat.mod_one 1).symm.trans (congrArg (fun t ↦ 1 % t) ht).symm))
      · dsimp only [f]; rw [ZMod.val_natCast_of_lt hlt]; exact dvd_mul_left m r.1
    · have ha_ne1 : a ≠ 1 := fun h ↦ by rw [h, orderOf_one] at ht; omega
      have hcop3_n₂ : Nat.Coprime 3 n₂ := hcop3.resolve_left ha_ne1
      have hndvd_3_n₂ : ¬ 3 ∣ n₂ := Nat.prime_three.coprime_iff_not_dvd.mp hcop3_n₂
      have hm_ndvd3 : ¬ 3 ∣ m := fun hm3 ↦ hndvd_3_n₂ (dvd_trans hm3 (Nat.div_dvd_of_dvd hp_n₂))
      let k₀ : ℕ := if m % 3 = 1 then 1 else 2
      have hk₀_lt3 : k₀ < 3 := by dsimp only [k₀]; split_ifs <;> omega
      have hk₀_mod : (k₀ * m) % 3 = 1 := by dsimp only [k₀]; split_ifs <;> omega
      have hm_eq : orderOf a * n₂ = 3 * n₂ := congrArg (· * n₂) ht
      let f : Fin p → ZMod (orderOf a * n₂) :=
        fun r ↦ (((k₀ + 3 * r.1) * m : ℕ) : ZMod (orderOf a * n₂))
      have hf_lt : ∀ r : Fin p, (k₀ + 3 * r.1) * m < orderOf a * n₂ := fun r ↦ by
        rw [hm_eq, ← hmp, mul_comm m p, ← mul_assoc]
        have hr_lt : k₀ + 3 * r.1 < 3 * p := by have := r.isLt; omega
        exact Nat.mul_lt_mul_of_pos_right hr_lt hm_pos
      have hf_inj : Function.Injective f := by
        intro r₁ r₂ heq
        have hv := congrArg ZMod.val heq
        dsimp only [f] at hv
        rw [ZMod.val_natCast_of_lt (hf_lt r₁), ZMod.val_natCast_of_lt (hf_lt r₂)] at hv
        have hk_eq := Nat.eq_of_mul_eq_mul_right hm_pos hv
        exact Fin.ext (by omega)
      have hcard_img : (Finset.univ.image f).card = p := by
        rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
      have hnot_sub : ¬ Finset.univ.image f ⊆ U₀ := fun hsub ↦ by
        have hle := (Finset.card_le_card hsub).trans_eq hU₀_card
        omega
      obtain ⟨s, hs_img, hs_notU₀⟩ := Finset.not_subset.mp hnot_sub
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hs_img
      refine ⟨f r, ?_, ?_, hs_notU₀⟩
      · rw [mem_omegaSet_iff hn₂.pos a]
        have hval : (f r).val = (k₀ + 3 * r.1) * m := by
          dsimp only [f]; exact ZMod.val_natCast_of_lt (hf_lt r)
        have hmod3 : (f r).val % 3 = 1 := by
          rw [hval, add_mul, add_comm (k₀ * m), mul_assoc 3 r.1 m, Nat.mul_add_mod, hk₀_mod]
        exact (congrArg (fun t ↦ (f r).val % t) ht).trans
          (hmod3.trans ((congrArg (fun t ↦ 1 % t) ht).symm))
      · dsimp only [f]; rw [ZMod.val_natCast_of_lt (hf_lt r)]; exact dvd_mul_left m _
  obtain ⟨s, hs_omega, hm_dvd_s, hs_notU₀⟩ := hexists_s
  have hdiv_p : n₂ / Nat.gcd n₂ s.val ∣ p := by
    have hm_dvd_g : m ∣ Nat.gcd n₂ s.val := Nat.dvd_gcd (Nat.div_dvd_of_dvd hp_n₂) hm_dvd_s
    obtain ⟨d, hd⟩ := hm_dvd_g
    have hd_dvd_p : d ∣ p := by
      have hdvd_mp : m * d ∣ m * p := by rw [← hd, hmp]; exact Nat.gcd_dvd_left n₂ s.val
      exact (Nat.mul_dvd_mul_iff_left hm_pos).mp hdvd_mp
    obtain ⟨q, hq⟩ := hd_dvd_p
    have hdiv_eq : n₂ / Nat.gcd n₂ s.val = q := by
      have hprod : n₂ = Nat.gcd n₂ s.val * q := by
        calc n₂ = m * p := hmp.symm
          _ = m * (d * q) := by rw [hq]
          _ = (m * d) * q := by ring
          _ = Nat.gcd n₂ s.val * q := by rw [hd]
      exact Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left s.val hn₂.pos)
        ((Nat.mul_div_cancel' (Nat.gcd_dvd_left n₂ s.val)).trans hprod)
    rw [hdiv_eq]
    exact ⟨d, by rw [hq, mul_comm]⟩
  have hmain_dvd : orderOf a * (n₂ / Nat.gcd n₂ s.val) ∣ 2 ^ (2 * j - 1) + 1 := by
    rcases gf4_orderOf_unit_eq_one_or_three a with ht | ht
    · have h1 : orderOf a * (n₂ / Nat.gcd n₂ s.val) = n₂ / Nat.gcd n₂ s.val :=
        (congrArg (· * (n₂ / Nat.gcd n₂ s.val)) ht).trans (one_mul _)
      rw [h1]
      exact dvd_trans hdiv_p hp_pow
    · have ha_ne1 : a ≠ 1 := fun h ↦ by rw [h, orderOf_one] at ht; omega
      have hcop3_n₂ : Nat.Coprime 3 n₂ := hcop3.resolve_left ha_ne1
      have hp_ne3 : p ≠ 3 :=
        fun hp3 ↦ (Nat.prime_three.coprime_iff_not_dvd.mp hcop3_n₂) (hp3 ▸ hp_n₂)
      have h3_pow : 3 ∣ 2 ^ (2 * j - 1) + 1 := by
        have hz3 : ((2 ^ (2 * j - 1) + 1 : ℕ) : ZMod 3) = 0 := by
          have hexp : 2 * j - 1 = 2 * (j - 1) + 1 := by omega
          rw [hexp, pow_add, pow_mul]
          push_cast
          rw [show (4 : ZMod 3) = 1 by decide, one_pow, one_mul]
          decide
        exact (ZMod.natCast_eq_zero_iff _ 3).mp hz3
      have h3p_pow : 3 * p ∣ 2 ^ (2 * j - 1) + 1 :=
        Nat.Coprime.mul_dvd_of_dvd_of_dvd
          ((Nat.coprime_primes Nat.prime_three hp).mpr hp_ne3.symm) h3_pow hp_pow
      have h3 : orderOf a * (n₂ / Nat.gcd n₂ s.val) = 3 * (n₂ / Nat.gcd n₂ s.val) :=
        congrArg (· * (n₂ / Nat.gcd n₂ s.val)) ht
      rw [h3]
      exact dvd_trans (Nat.mul_dvd_mul_left 3 hdiv_p) h3p_pow
  have he_odd : Odd (2 * j - 1) := ⟨j - 1, by omega⟩
  have hfix_s := coset_negTwo_eq_of_dvd hn₂ a he_odd hmain_dvd
  have hmem_neg : multiplier (orderOf a * n₂) (-2) s ∈ cyclotomicCoset4 (orderOf a * n₂) s := by
    rw [← hfix_s]
    exact Finset.mem_image_of_mem _ (ZMod.self_mem_cyclotomicCoset _ _ _)
  rw [← hU.union_eq, Finset.mem_union, Finset.mem_union] at hs_omega
  rcases hs_omega with (hs0 | hs1) | hs2
  · exact hs_notU₀ hs0
  · have h1 : multiplier (orderOf a * n₂) (-2) s ∈ U₁ := hU.isUnion_S₁ s hs1 hmem_neg
    have h2 : multiplier (orderOf a * n₂) (-2) s ∈ U₂ :=
      hU.map_S₁ ▸ Finset.mem_image_of_mem _ hs1
    exact Finset.disjoint_left.mp hU.disjoint_S₁S₂ h1 h2
  · have h1 : multiplier (orderOf a * n₂) (-2) s ∈ U₂ := hU.isUnion_S₂ s hs2 hmem_neg
    have h2 : multiplier (orderOf a * n₂) (-2) s ∈ U₁ :=
      hU.map_S₂ ▸ Finset.mem_image_of_mem _ hs2
    exact Finset.disjoint_left.mp hU.disjoint_S₁S₂ h2 h1

/-- **Corollary `\ref{C:5}` Part (1)**: Given odd `n₁, n₂`, `a ∈ 𝔽₄ˣ`, a `μ_{-2}`-splitting
`(T₀, T₁, T₂)` of `Ω_a(n₁)` yielding a `[[n₁, k, d₁]]₂` quantum duadic code `Q₁`, and a
`μ_{-2}`-splitting `(U₀, U₁, U₂)` of `Ω_a(n₂)` with `|U₀| = 1` yielding a **non-degenerate**
`[[n₂, 1, d₂]]₂` quantum duadic code `Q₂`, the extended splitting produces an `a`-constacyclic
quantum duadic code `Q` with parameters `[[n₁ * n₂, k, d₁ * d₂]]₂`. -/
theorem cor_C5_part1 {n₁ n₂ : ℕ} (hn₁ : Odd n₁) (hn₂ : Odd n₂) (a : GF4ˣ)
    {T₀ T₁ T₂ : Finset (ZMod (orderOf a * n₁))}
    {U₀ U₁ U₂ : Finset (ZMod (orderOf a * n₂))}
    (hT : IsSplitting n₁ a T₀ T₁ T₂ (-2)) (hU : IsSplitting n₂ a U₀ U₁ U₂ (-2))
    (hU₀_card : U₀.card = 1)
    {K₁ : Type*} [Field K₁] [Algebra GF4 K₁] [Algebra.IsAlgebraic GF4 K₁]
    {α₁ : K₁} (hα₁ : IsConstacyclicRoot n₁ a α₁)
    {K₂ : Type*} [Field K₂] [Algebra GF4 K₂] [Algebra.IsAlgebraic GF4 K₂]
    {α₂ : K₂} (hα₂ : IsConstacyclicRoot n₂ a α₂)
    (hndeg₂ :
      ¬ (crssStabilizerCode (duadicCode_hermitianDualContaining hn₂ a hU hα₂)).IsDegenerate) :
    let Q₁ := crssStabilizerCode (duadicCode_hermitianDualContaining hn₁ a hT hα₁)
    let Q₂ := crssStabilizerCode (duadicCode_hermitianDualContaining hn₂ a hU hα₂)
    ∃ (C : LinearCode GF4 (Fin (n₁ * n₂))) (hC : IsHermitianDualContaining C),
      TauCeti.IsConstacyclicCode a C ∧
      let Q := crssStabilizerCode hC
      Q.logicalDim = Q₁.logicalDim ∧
      Q.minDist = Q₁.minDist * Q₂.minDist := by
  classical
  intro Q₁ Q₂
  have hn_odd : Odd (n₁ * n₂) := hn₁.mul hn₂
  have : NeZero (n₁ * n₂) := ⟨Nat.mul_ne_zero hn₁.pos.ne' hn₂.pos.ne'⟩
  obtain ⟨hS, hS₀_card, _, _⟩ :=
    extSplit_isSplitting_of_card_eq_one hn₁ hn₂ a (Or.inl hT) hU hU₀_card
  obtain ⟨K, _, _, _, δ, hδ⟩ := isPrimitiveRoot_constacyclic_exists (n₁ * n₂) hn_odd a
  let C := cyclicCodeOfGenPoly (n₁ * n₂) (genPolyOfSet hn_odd.pos a hδ hS.isUnion_S₁)
  have hC : IsHermitianDualContaining C := duadicCode_hermitianDualContaining hn_odd a hS hδ
  have hS₁_sub : extSplitSet n₁ n₂ a T₁ U₁ ⊆ omegaSet (n₁ * n₂) (orderOf a) := by
    rw [← hS.union_eq]; exact Finset.subset_union_right.trans Finset.subset_union_left
  have hC_consta : TauCeti.IsConstacyclicCode a C :=
    TauCeti.isConstacyclicCode_cyclicCodeOfGenPoly
      (genPolyOfSet_dvd_X_pow_sub_C hn_odd.pos a hδ hS₁_sub hS.isUnion_S₁)
  obtain ⟨_, _, hQ_dim, hQ_dist⟩ := duadicCode_dual_and_params hn_odd a hS hδ
  obtain ⟨_, _, hQ₁_dim, hQ₁_dist⟩ := duadicCode_dual_and_params hn₁ a hT hα₁
  obtain ⟨hC₂_dual, hD₂_ne, _, hQ₂_dist⟩ := duadicCode_dual_and_params hn₂ a hU hα₂
  let hβ₁ := isConstacyclicRoot_pow_right hn₂.pos hδ
  let hβ₂ := isConstacyclicRoot_pow_left hn₁.pos hδ
  obtain ⟨u₁, e₁, heq₁⟩ := duadicCode_root_equiv hn₁ a hβ₁ hα₁
  obtain ⟨u₂, e₂, heq₂⟩ := duadicCode_root_equiv hn₂ a hβ₂ hα₂
  have hT₁_sub : T₁ ⊆ omegaSet n₁ (orderOf a) := by
    rw [← hT.union_eq]; exact Finset.subset_union_right.trans Finset.subset_union_left
  have hT₁₀_sub : T₁ ∪ T₀ ⊆ omegaSet n₁ (orderOf a) := by
    rw [← hT.union_eq]
    exact Finset.union_subset (Finset.subset_union_right.trans Finset.subset_union_left)
      (Finset.subset_union_left.trans Finset.subset_union_left)
  have hU₁_sub : U₁ ⊆ omegaSet n₂ (orderOf a) := by
    rw [← hU.union_eq]; exact Finset.subset_union_right.trans Finset.subset_union_left
  have hU₁₀_sub : U₁ ∪ U₀ ⊆ omegaSet n₂ (orderOf a) := by
    rw [← hU.union_eq]
    exact Finset.union_subset (Finset.subset_union_right.trans Finset.subset_union_left)
      (Finset.subset_union_left.trans Finset.subset_union_left)
  have hp₁ := duadicCode_params_of_monomialEquiv u₁ e₁ (heq₁ hT₁_sub hT.isUnion_S₁)
    (heq₁ hT₁₀_sub (isCyclotomicUnion_union hT.isUnion_S₁ hT.isUnion_X))
  have hp₂ := duadicCode_params_of_monomialEquiv u₂ e₂ (heq₂ hU₁_sub hU.isUnion_S₁)
    (heq₂ hU₁₀_sub (isCyclotomicUnion_union hU.isUnion_S₁ hU.isUnion_X))
  have hndeg₂' :
      (let _ := Classical.decEq GF4;
        (cyclicCodeOfGenPoly n₂ (genPolyOfSet hn₂.pos a hβ₂ hU.isUnion_S₁) :
          Set (Fin n₂ → GF4)).hammingMinDist) =
        oddLikeMinWeight
          (cyclicCodeOfGenPoly n₂ (genPolyOfSet hn₂.pos a hβ₂ hU.isUnion_S₁))
          (cyclicCodeOfGenPoly n₂ (genPolyOfSet hn₂.pos a hβ₂
            (isCyclotomicUnion_union hU.isUnion_S₁ hU.isUnion_X))) := by
    rw [hp₂.2.1, hp₂.2.2.2]
    exact (hammingMinDist_eq_oddLikeMinWeight_iff_not_isDegenerate
      (duadicCode_hermitianDualContaining hn₂ a hU hα₂) hC₂_dual hD₂_ne).mpr hndeg₂
  have hT31 := oddLikeMinDist_extSplit_eq hn₁ hn₂ a hT hU hU₀_card hδ hndeg₂'
  refine ⟨C, hC, hC_consta, ?_, ?_⟩
  · rw [hQ_dim, hS₀_card, hQ₁_dim]
  · rw [hQ_dist, hT31, hp₁.2.2.2, hp₂.2.2.2, ← hQ₁_dist, ← hQ₂_dist]

/-- **Corollary `\ref{C:5}` Part (2)**: Let `n₂` be odd, `a ∈ 𝔽₄ˣ` of order `t`, `m > 0` with
`t * m ∣ 2 ^ (2 * j - 1) + 1` for some `1 ≤ j ≤ orderOf (4 : ZMod (t * m))`, and let `(U₀, U₁, U₂)`
be a `μ_{-2}`-splitting of `Ω_a(n₂)` with `|U₀| = 1` yielding a `[[n₂, 1, d₂]]₂` quantum duadic
code `Q₂`. Then the preimage lift yields an `a`-constacyclic quantum duadic code `Q` with
parameters `[[m * n₂, m, d₂]]₂` that is degenerate whenever `Q₂` is degenerate. -/
theorem cor_C5_part2 {m n₂ : ℕ} (hm_pos : 0 < m) (hn₂ : Odd n₂) (a : GF4ˣ)
    (hjm : ∃ j : ℕ, 1 ≤ j ∧ j ≤ orderOf (4 : ZMod (orderOf a * m)) ∧
      (orderOf a * m) ∣ 2 ^ (2 * j - 1) + 1)
    {U₀ U₁ U₂ : Finset (ZMod (orderOf a * n₂))}
    (hU : IsSplitting n₂ a U₀ U₁ U₂ (-2)) (hU₀_card : U₀.card = 1)
    {K₂ : Type*} [Field K₂] [Algebra GF4 K₂] [Algebra.IsAlgebraic GF4 K₂]
    {α₂ : K₂} (hα₂ : IsConstacyclicRoot n₂ a α₂) :
    let hC₂ : IsHermitianDualContaining
        (cyclicCodeOfGenPoly n₂ (genPolyOfSet hn₂.pos a hα₂ hU.isUnion_S₁)) :=
      duadicCode_hermitianDualContaining hn₂ a hU hα₂
    let Q₂ := crssStabilizerCode hC₂
    ∃ (C : LinearCode GF4 (Fin (m * n₂))) (hC : IsHermitianDualContaining C),
      TauCeti.IsConstacyclicCode a C ∧
      let Q := crssStabilizerCode hC
      Q.logicalDim = m ∧
      Q.minDist = Q₂.minDist ∧
      (Q₂.IsDegenerate → Q.IsDegenerate) := by
  classical
  let _ := hm_pos
  obtain ⟨j, hj1, _, hdvd⟩ := hjm
  have hpow_odd : Odd (2 ^ (2 * j - 1) + 1) := by
    have h2j : 1 ≤ 2 * j - 1 := by omega
    have hexp : 2 * j - 1 = (2 * j - 2) + 1 := by omega
    rw [hexp, pow_succ']
    exact ⟨2 ^ (2 * j - 2), by ring⟩
  have hm_odd : Odd m := hpow_odd.of_dvd_nat (dvd_trans (dvd_mul_left m (orderOf a)) hdvd)
  obtain ⟨C, hC, hC_consta, hdim, hdist, _, hdeg⟩ :=
    preimageLift_quantumCode_params hm_odd hn₂ a hU ⟨j, hj1, hdvd⟩ hα₂
  exact ⟨C, hC, hC_consta, by simpa [hU₀_card] using hdim, hdist, hdeg.mpr⟩

end CorollaryC5

end Papers.arxiv_2312_06504
