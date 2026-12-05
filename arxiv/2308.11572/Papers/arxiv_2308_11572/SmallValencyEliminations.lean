module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mojtaba Jazaeri, "Neumaier Cayley graphs",
   arXiv:2308.11572v1, https://arxiv.org/abs/2308.11572. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DistanceRegular.RegularCliqueBound
public import PaperLib.Combinatorics.SpectralGraph.StronglyRegular
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2308_11572.SmallValencyCommon

import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Sylow

/-!
# Small-Order Group Classifications and Parameter Eliminations (`arXiv:2308.11572v1`)

Group classifications of orders `10`, `15`, and `35`, complement-graph counting identities, and
standalone non-existence/SRG-identification results supporting Section 4.3 of Mojtaba Jazaeri,
"Neumaier Cayley graphs" (`arXiv:2308.11572v1`), proved under standard Lean axioms.

## Main declarations

- **Small-order group classifications**:
  `Papers.«arxiv-2308.11572».isCyclic_of_card_eq_fifteen`,
  `Papers.«arxiv-2308.11572».isCyclic_of_card_eq_thirtyfive`,
  `Papers.«arxiv-2308.11572».card_eq_ten_isCyclic_or_dihedral`.
- **Complement counting helpers**:
  `Papers.«arxiv-2308.11572».compl_isRegularOfDegree_of_isEdgeRegularWith`,
  `Papers.«arxiv-2308.11572».compl_card_neighborFinset_inter_of_not_adj`,
  `Papers.«arxiv-2308.11572».compl_card_neighborFinset_inter_add_eq`,
  `Papers.«arxiv-2308.11572».compl_clique_indep`,
  `Papers.«arxiv-2308.11572».compl_card_neighborFinset_inter_clique`.
- **Targeted parameter eliminations and SRG identifications**:
  `Papers.«arxiv-2308.11572».isSRGWith_ten_six_three_four`,
  `Papers.«arxiv-2308.11572».not_isNeumaierWith_sixteen_ten_six`,
  `Papers.«arxiv-2308.11572».not_isNeumaierWith_twentyone_eight_one_three`,
  `Papers.«arxiv-2308.11572».not_isNeumaierWith_thirty_nine_three`,
  `Papers.«arxiv-2308.11572».not_isSRGWith_twentyfour_eight_two`,
  `Papers.«arxiv-2308.11572».not_isSRGWith_twentyeight_nine_two`.

## Source correspondence

From `Neumaier_Cayley_graphs-22-08-2023.tex` (`arXiv:2308.11572v1`,
Section 4.3, lines 306–377):
- Groups of orders `10`, `15`, and `35`: `card_eq_ten_isCyclic_or_dihedral`,
  `isCyclic_of_card_eq_fifteen`, `isCyclic_of_card_eq_thirtyfive`.
- SRG characterization of `(10, 6, 3; 2, 4)`: `isSRGWith_ten_six_three_four`.
- Non-existence of `(16, 10, 6; 3, 6)`, `(21, 8, 1; 1, 3)`, and `(30, 9, 3; 1, 5)` Neumaier
  graphs: `not_isNeumaierWith_sixteen_ten_six`, `not_isNeumaierWith_twentyone_eight_one_three`,
  `not_isNeumaierWith_thirty_nine_three`.
- Non-SRG status of `(24, 8, 2; 1, 4)` and `(28, 9, 2; 1, 4)`:
  `not_isSRGWith_twentyfour_eight_two`, `not_isSRGWith_twentyeight_nine_two`.
-/

@[expose] public section

namespace Papers.arxiv_2308_11572

open SimpleGraph

/-! ### 1. Small-Order Group Classifications -/

section GroupClassifications

private lemma sylow_card_index_of_mul_prime {G : Type*} [Group G] [Finite G]
    {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (hpq : p ≠ q)
    (hcard : Nat.card G = p * q) (P : Sylow p G) : Nat.card P = p ∧ P.index = q := by
  have hdvd_P : p ∣ Nat.card P := P.dvd_card_of_dvd_card (hcard ▸ dvd_mul_right p q)
  have hP_dvd : Nat.card P ∣ p * q := hcard ▸ P.toSubgroup.card_subgroup_dvd_card
  obtain ⟨k, hk⟩ := P.isPGroup.exists_card_eq
  have hk_eq : k = 1 := by_contra fun hk1 ↦ by
    rcases lt_or_gt_of_ne hk1 with hk0 | hk2
    · rw [show k = 0 by omega, pow_zero] at hk; rw [hk] at hdvd_P; exact hp.out.not_dvd_one hdvd_P
    · have hp2 : p ^ 2 ∣ p * q := (pow_dvd_pow p hk2).trans (hk ▸ hP_dvd); rw [pow_two] at hp2
      exact hpq ((Nat.dvd_prime hq.out).mp
        ((Nat.mul_dvd_mul_iff_left hp.out.pos).mp hp2) |>.resolve_left hp.out.ne_one)
  have hP_card : Nat.card P = p := by rw [hk, hk_eq, pow_one]
  have hmul := P.toSubgroup.card_mul_index; rw [hP_card, hcard] at hmul
  exact ⟨hP_card, Nat.eq_of_mul_eq_mul_left hp.out.pos hmul⟩

private lemma sylow_normal_of_not_dvd_pred {G : Type*} [Group G] [Finite G]
    {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (hpq : p ≠ q)
    (hcard : Nat.card G = p * q) (hndvd : ¬ p ∣ q - 1) (P : Sylow p G) : P.Normal := by
  have hdvd : Nat.card (Sylow p G) ∣ q :=
    (sylow_card_index_of_mul_prime hpq hcard P).2 ▸ P.card_dvd_index
  have hmod : Nat.card (Sylow p G) ≡ 1 [MOD p] := card_sylow_modEq_one p G
  have hcard1 : Nat.card (Sylow p G) = 1 := by
    rcases (Nat.dvd_prime hq.out).mp hdvd with h1 | hq_eq; · exact h1
    rw [hq_eq] at hmod; exact (hndvd ((Nat.modEq_iff_dvd' hq.out.pos).mp hmod.symm)).elim
  have : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp hcard1).1
  exact Sylow.normal_of_subsingleton P

private lemma sylow_prime_order_element {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (P : Sylow p G) (hP : Nat.card P = p) : ∃ x ∈ P, orderOf x = p := by
  have : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp (by rw [hP]; exact hp.one_lt)
  obtain ⟨⟨x, hxP⟩, hx_ne⟩ := exists_ne (1 : P)
  have hdvd := orderOf_dvd_natCard (⟨x, hxP⟩ : P)
  rw [Subgroup.orderOf_mk] at hdvd
  change orderOf x ∣ Nat.card P at hdvd
  rw [hP] at hdvd
  exact ⟨x, hxP, (Nat.dvd_prime hp).mp hdvd |>.resolve_left
    (mt orderOf_eq_one_iff.mp (fun h ↦ hx_ne (Subtype.ext h)))⟩

private lemma isCyclic_of_card_eq_mul_prime {G : Type*} [Group G] [Fintype G]
    (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (h1 : ¬ p ∣ q - 1) (h2 : ¬ q ∣ p - 1) (hcard : Fintype.card G = p * q) : IsCyclic G := by
  have : Fact p.Prime := ⟨hp⟩; have : Fact q.Prime := ⟨hq⟩
  have hnat : Nat.card G = p * q := Nat.card_eq_fintype_card.trans hcard
  let P : Sylow p G := default; let Q : Sylow q G := default
  have hP_card := (sylow_card_index_of_mul_prime hpq hnat P).1
  have hQ_card := (sylow_card_index_of_mul_prime hpq.symm (hnat.trans (mul_comm p q)) Q).1
  have hP_norm := sylow_normal_of_not_dvd_pred hpq hnat h1 P
  have hQ_norm := sylow_normal_of_not_dvd_pred hpq.symm (hnat.trans (mul_comm p q)) h2 Q
  obtain ⟨x, hxP, hord_x⟩ := sylow_prime_order_element hp P hP_card
  obtain ⟨y, hyQ, hord_y⟩ := sylow_prime_order_element hq Q hQ_card
  have hcop : Nat.Coprime p q := (hp.coprime_iff_not_dvd).mpr fun hd ↦
    hpq ((Nat.dvd_prime hq).mp hd |>.resolve_left hp.ne_one)
  have hdisj : Disjoint P.toSubgroup Q.toSubgroup := by
    rw [disjoint_iff, eq_bot_iff]; intro z hz; rw [Subgroup.mem_inf] at hz
    have hzp : orderOf z ∣ Nat.card P := by
      rw [← Subgroup.orderOf_mk (H := P.toSubgroup) z hz.1]
      exact orderOf_dvd_natCard (⟨z, hz.1⟩ : P.toSubgroup)
    have hzq : orderOf z ∣ Nat.card Q := by
      rw [← Subgroup.orderOf_mk (H := Q.toSubgroup) z hz.2]
      exact orderOf_dvd_natCard (⟨z, hz.2⟩ : Q.toSubgroup)
    rw [hP_card] at hzp; rw [hQ_card] at hzq; rw [Subgroup.mem_bot]
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hzp hzq))
  have hcomm := Subgroup.commute_of_normal_of_disjoint P.toSubgroup Q.toSubgroup
    hP_norm hQ_norm hdisj x y hxP hyQ
  have hord_mul : orderOf (x * y) = p * q := by
    rw [Commute.orderOf_mul_eq_mul_orderOf_of_coprime hcomm (by rwa [hord_x, hord_y]),
      hord_x, hord_y]
  exact isCyclic_of_orderOf_eq_card (x * y) (hord_mul.trans hnat.symm)

/-- Every finite group of order `15` is cyclic. -/
theorem isCyclic_of_card_eq_fifteen {G : Type*} [Group G] [Fintype G]
    (hcard : Fintype.card G = 15) : IsCyclic G :=
  isCyclic_of_card_eq_mul_prime 3 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    hcard

/-- Every finite group of order `35` is cyclic. -/
theorem isCyclic_of_card_eq_thirtyfive {G : Type*} [Group G] [Fintype G]
    (hcard : Fintype.card G = 35) : IsCyclic G :=
  isCyclic_of_card_eq_mul_prime 5 7 (by decide) (by decide) (by decide) (by decide) (by decide)
    hcard

/-- Every finite group of order `10` is either cyclic or isomorphic to `DihedralGroup 5`. -/
theorem card_eq_ten_isCyclic_or_dihedral {G : Type*} [Group G] [Fintype G]
    (hcard : Fintype.card G = 10) : IsCyclic G ∨ Nonempty (DihedralGroup 5 ≃* G) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩; have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hnat : Nat.card G = 10 := Nat.card_eq_fintype_card.trans hcard
  let Q : Sylow 5 G := default; let P : Sylow 2 G := default
  have hQ_card := (sylow_card_index_of_mul_prime (p := 5) (q := 2) (by decide) hnat Q).1
  have hP_card := (sylow_card_index_of_mul_prime (p := 2) (q := 5) (by decide)
    (hnat.trans (by decide)) P).1
  have hQ_norm := sylow_normal_of_not_dvd_pred (p := 5) (q := 2) (by decide) hnat (by decide) Q
  obtain ⟨x, hxQ, hord_x⟩ := sylow_prime_order_element (by decide) Q hQ_card
  obtain ⟨y, hyP, hord_y⟩ := sylow_prime_order_element (by decide) P hP_card
  have hx1 : x ≠ 1 := fun h ↦ by simp [h] at hord_x
  have hx5 : x ^ 5 = 1 := hord_x ▸ pow_orderOf_eq_one x
  have hy2 : y ^ 2 = 1 := hord_y ▸ pow_orderOf_eq_one y
  have hy_inv : y⁻¹ = y := inv_eq_of_mul_eq_one_left (by simpa [sq] using hy2)
  have hy_not_Q : y ∉ Q := fun hyQ ↦ by
    have hd := orderOf_dvd_natCard (⟨y, hyQ⟩ : Q.toSubgroup)
    rw [Subgroup.orderOf_mk] at hd
    change orderOf y ∣ Nat.card Q at hd
    rw [hQ_card, hord_y] at hd; omega
  have hQ_eq : Subgroup.zpowers x = Q.toSubgroup := Subgroup.eq_of_le_of_card_ge
    (Subgroup.zpowers_le.mpr hxQ) (by rw [Nat.card_zpowers, hord_x, hQ_card])
  have hconj : y * x * y⁻¹ ∈ Subgroup.zpowers x := hQ_eq ▸ hQ_norm.conj_mem x hxQ y
  obtain ⟨k, hk5, hk_eq⟩ : ∃ k : ℕ, k < 5 ∧ x ^ k = y * x * y⁻¹ := by
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hconj; refine ⟨(m % 5).toNat, by omega, ?_⟩
    have hx5z : x ^ (5 : ℤ) = 1 := by exact_mod_cast hx5
    have hmeq : 5 * (m / 5) + m % 5 = m := by omega
    calc x ^ (m % 5).toNat = x ^ ((m % 5).toNat : ℤ) := (zpow_natCast x _).symm
      _ = x ^ (m % 5) := by rw [Int.toNat_of_nonneg (Int.emod_nonneg m (by decide))]
      _ = x ^ (5 * (m / 5) + m % 5) := by rw [zpow_add, zpow_mul, hx5z, one_zpow, one_mul]
      _ = y * x * y⁻¹ := by rw [hmeq, hm]
  have hk_sq : x ^ (k ^ 2) = x := by
    calc x ^ (k ^ 2) = (x ^ k) ^ k := by rw [sq, pow_mul]
      _ = y * (x ^ k) * y⁻¹ := by nth_rw 1 [hk_eq]; rw [conj_pow]
      _ = (y * y) * x * (y * y)⁻¹ := by rw [hk_eq]; simp only [mul_assoc, mul_inv_rev]
      _ = x := by rw [show y * y = 1 by simpa [sq] using hy2, inv_one, one_mul, mul_one]
  have hk0 : k ≠ 0 := fun h ↦ hx1 (by rw [h, pow_zero] at hk_eq; calc
    x = y⁻¹ * (y * x * y⁻¹) * y := by group
    _ = 1 := by rw [← hk_eq]; group)
  have hdvd5 : 5 ∣ k ^ 2 - 1 := by
    rw [← hord_x, orderOf_dvd_iff_pow_eq_one]; exact mul_right_cancel (b := x) (by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow 2 k (Nat.pos_of_ne_zero hk0)),
        hk_sq, one_mul])
  interval_cases k
  · exact (hk0 rfl).elim
  · left; rw [pow_one] at hk_eq
    have hcomm : Commute x y := by
      calc x * y = y⁻¹ * (y * x * y⁻¹) * y * y := by group
        _ = y * x * (y * y) := by rw [← hk_eq, hy_inv]; simp [mul_assoc]
        _ = y * x := by rw [show y * y = 1 by simpa [sq] using hy2, mul_one]
    have hord_mul : orderOf (x * y) = 10 := by
      rw [Commute.orderOf_mul_eq_mul_orderOf_of_coprime hcomm (by rw [hord_x, hord_y]; decide),
        hord_x, hord_y]
    exact isCyclic_of_orderOf_eq_card (x * y) (hord_mul.trans hnat.symm)
  · simp at hdvd5
  · simp at hdvd5
  · right
    have hx4 : x ^ 4 = x⁻¹ := mul_right_cancel (b := x)
      (by rw [← pow_succ, show (4 : ℕ) + 1 = 5 by rfl, hx5, inv_mul_cancel])
    have hxy_rel : x * y = y * x⁻¹ := by
      have hcon : y * x * y = x⁻¹ := by
        calc y * x * y = y * x * y⁻¹ := by conv_lhs => rhs; rw [← hy_inv]
          _ = x ^ 4 := hk_eq.symm
          _ = x⁻¹ := hx4
      calc x * y = y * (y * x * y) := by
            rw [← mul_assoc, ← mul_assoc, show y * y = 1 by simpa [sq] using hy2, one_mul]
        _ = y * x⁻¹ := by rw [hcon]
    have hx_mod : ∀ n : ℕ, x ^ n = x ^ (n % 5) := fun n ↦ by
      conv_lhs => rw [← Nat.div_add_mod n 5, pow_add, pow_mul, hx5, one_pow, one_mul]
    have hx_add : ∀ a b : ZMod 5, x ^ (a + b).val = x ^ a.val * x ^ b.val :=
      fun a b ↦ by rw [ZMod.val_add, ← hx_mod, pow_add]
    have hx_neg : ∀ a : ZMod 5, x ^ (-a).val = (x ^ a.val)⁻¹ := fun a ↦
      mul_right_cancel (b := x ^ a.val) (by rw [← hx_add, neg_add_cancel, inv_mul_cancel]; simp)
    have hx_sub : ∀ a b : ZMod 5, x ^ (b - a).val = (x ^ a.val)⁻¹ * x ^ b.val := fun a b ↦ by
      rw [sub_eq_add_neg, hx_add, hx_neg]
      exact (Commute.pow_right (Commute.pow_left (Commute.refl x) _) _).inv_right
    have hxy_pow : ∀ n : ℕ, x ^ n * y = y * (x ^ n)⁻¹ := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        calc x ^ (n + 1) * y = (x ^ n * y) * x⁻¹ := by rw [pow_succ, mul_assoc, hxy_rel, mul_assoc]
          _ = y * (x ^ (n + 1))⁻¹ := by rw [ih, mul_assoc, pow_succ', mul_inv_rev]
    let φ : DihedralGroup 5 →* G :=
      { toFun := fun g ↦ match g with | .r i => x ^ i.val | .sr i => y * x ^ i.val
        map_one' := by rw [DihedralGroup.one_def]; simp
        map_mul' := fun a b ↦ by
          rcases a with i | i <;> rcases b with j | j
          · rw [DihedralGroup.r_mul_r]; simp [hx_add]
          · rw [DihedralGroup.r_mul_sr]; dsimp only; rw [← mul_assoc, hxy_pow, hx_sub, mul_assoc]
          · rw [DihedralGroup.sr_mul_r]; dsimp only; rw [mul_assoc, hx_add]
          · rw [DihedralGroup.sr_mul_sr]; dsimp only
            rw [mul_assoc, ← mul_assoc (x ^ i.val) y, hxy_pow, mul_assoc y, ← mul_assoc y y,
              show y * y = 1 by simpa [sq] using hy2, one_mul, hx_sub] }
    have hZ5 : ∀ a b : ZMod 5, x ^ a.val = x ^ b.val → a = b := fun a b heq ↦ by
      have hpow : x ^ (b - a).val = 1 := by rw [hx_sub a b, heq, inv_mul_cancel]
      have hdvd := orderOf_dvd_iff_pow_eq_one.mpr hpow
      rw [hord_x] at hdvd
      exact (sub_eq_zero.mp (ZMod.val_injective 5
        (Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt (b - a))))).symm
    have h_notQ : ∀ i j : ZMod 5, x ^ i.val = y * x ^ j.val → False := fun i j h ↦ hy_not_Q (by
      rw [show y = x ^ i.val * (x ^ j.val)⁻¹ by rw [h, mul_assoc, mul_inv_cancel, mul_one]]
      exact Q.mul_mem (Q.pow_mem hxQ _) (Q.inv_mem (Q.pow_mem hxQ _)))
    have hinj : Function.Injective φ := fun a b hab ↦ by
      rcases a with i | i <;> rcases b with j | j
      · exact congrArg DihedralGroup.r (hZ5 i j hab)
      · exact (h_notQ i j hab).elim
      · exact (h_notQ j i hab.symm).elim
      · exact congrArg DihedralGroup.sr (hZ5 i j (mul_left_cancel hab))
    exact ⟨MulEquiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr
      ⟨hinj, by rw [DihedralGroup.card, hcard]⟩)⟩

end GroupClassifications

/-! ### 2. Complement Graph Counting Helpers -/

section ComplementHelpers

/-- The complement of an `(n, k, l)`-edge-regular graph is `(n - k - 1)`-regular. -/
theorem compl_isRegularOfDegree_of_isEdgeRegularWith {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] {n k l : ℕ}
    (hG : G.IsEdgeRegularWith n k l) : Gᶜ.IsRegularOfDegree (n - k - 1) := by
  classical
  intro v
  have hd := hG.regular.compl v
  rw [hG.card_eq] at hd
  rw [show n - k - 1 = n - 1 - k by omega]
  convert hd

/-- Number of common neighbors in `Gᶜ` of two distinct vertices non-adjacent in `Gᶜ`. -/
theorem compl_card_neighborFinset_inter_of_not_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] {n k l : ℕ}
    (hG : G.IsEdgeRegularWith n k l) {u v : V} (hne : u ≠ v) (hna : ¬ Gᶜ.Adj u v) :
    (Gᶜ.neighborFinset u ∩ Gᶜ.neighborFinset v).card = n - (2 * k - l) := by
  have hadj : G.Adj u v := by_contra fun hna' ↦ hna ⟨hne, hna'⟩
  have heq : Gᶜ.neighborFinset u ∩ Gᶜ.neighborFinset v =
      Finset.univ \ (G.neighborFinset u ∪ G.neighborFinset v) := by
    ext w; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ,
      true_and, mem_neighborFinset, compl_adj, not_or]
    refine ⟨fun ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨?_, h1⟩, ⟨?_, h2⟩⟩⟩
    · rintro rfl; exact h2 hadj.symm
    · rintro rfl; exact h1 hadj
  have hcu := Finset.card_union_add_card_inter (G.neighborFinset u) (G.neighborFinset v)
  rw [hG.card_neighborFinset_inter_eq hadj, hG.card_neighborFinset_eq u,
    hG.card_neighborFinset_eq v] at hcu
  rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hG.card_eq]; omega

/-- Common-neighbor relation between `Gᶜ` and `G` on an edge of `Gᶜ`. -/
theorem compl_card_neighborFinset_inter_add_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] {n k l : ℕ}
    (hG : G.IsEdgeRegularWith n k l) {u v : V} (hadj : Gᶜ.Adj u v) :
    (Gᶜ.neighborFinset u ∩ Gᶜ.neighborFinset v).card + 2 * k =
      (n - 2) + (G.neighborFinset u ∩ G.neighborFinset v).card := by
  have hne : u ≠ v := hadj.ne; have huniv : (Finset.univ.erase u).erase v =
      (G.neighborFinset u ∪ G.neighborFinset v) ∪ (Gᶜ.neighborFinset u ∩ Gᶜ.neighborFinset v) := by
    ext w; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_inter, mem_neighborFinset, compl_adj]
    by_cases hwu : w = u <;> by_cases hwv : w = v <;> simp_all [G.adj_comm]; tauto
  have hdis : Disjoint (G.neighborFinset u ∪ G.neighborFinset v)
      (Gᶜ.neighborFinset u ∩ Gᶜ.neighborFinset v) := Finset.disjoint_left.mpr fun _ hw₁ hw₂ ↦ by
    simp only [Finset.mem_union, mem_neighborFinset] at hw₁
    simp only [Finset.mem_inter, mem_neighborFinset, compl_adj] at hw₂
    rcases hw₁ with h | h <;> [exact hw₂.1.2 h; exact hw₂.2.2 h]
  have hsum := congrArg Finset.card huniv
  rw [Finset.card_union_of_disjoint hdis,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩),
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hG.card_eq] at hsum
  have hcu := Finset.card_union_add_card_inter (G.neighborFinset u) (G.neighborFinset v)
  rw [hG.card_neighborFinset_eq u, hG.card_neighborFinset_eq v] at hcu; omega

/-- A regular clique `C` in `G` is an independent set in `Gᶜ`. -/
theorem compl_clique_indep {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V} {c a : ℕ}
    (hC : G.IsRegularCliqueWith C c a) {x y : V} (hx : x ∈ C) (hy : y ∈ C) :
    ¬ Gᶜ.Adj x y := fun h ↦ by rw [compl_adj] at h; exact h.2 (hC.isClique hx hy h.1)

/-- Each vertex outside a regular `(c, a)`-clique `C` has `c - a` neighbors in `C` in `Gᶜ`. -/
theorem compl_card_neighborFinset_inter_clique {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] {C : Finset V} {c a : ℕ}
    (hC : G.IsRegularCliqueWith C c a) {x : V} (hx : x ∉ C) :
    (Gᶜ.neighborFinset x ∩ C).card = c - a := by
  have heq : Gᶜ.neighborFinset x ∩ C = C \ (G.neighborFinset x ∩ C) := by
    ext y; simp only [Finset.mem_inter, Finset.mem_sdiff, mem_neighborFinset, compl_adj]
    exact ⟨fun ⟨⟨_, hna⟩, hyC⟩ ↦ ⟨hyC, fun ⟨hadj, _⟩ ↦ hna hadj⟩,
      fun ⟨hyC, hna⟩ ↦ ⟨⟨fun hxy ↦ hx (hxy ▸ hyC), fun hadj ↦ hna ⟨hadj, hyC⟩⟩, hyC⟩⟩
  rw [heq, Finset.card_sdiff_of_subset Finset.inter_subset_right, hC.card_eq,
    hC.card_neighborFinset_inter_eq hx]

end ComplementHelpers

/-! ### 3. Targeted Parameter Eliminations and SRG Identifications -/

section TargetedEliminations

/-- Every Neumaier graph with parameters `(10, 6, 3; 2, 4)` is strongly regular with parameters
`(10, 6, 3, 4)`. -/
theorem isSRGWith_ten_six_three_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hN : IsNeumaierWith G 10 6 3 2 4) :
    G.IsSRGWith 10 6 3 4 := by
  classical
  let H := Gᶜ; have hH_reg := compl_isRegularOfDegree_of_isEdgeRegularWith hN.isEdgeRegularWith
  have hH_mu : ∀ {u v : V}, u ≠ v → ¬ H.Adj u v →
      (H.neighborFinset u ∩ H.neighborFinset v).card = 1 :=
    compl_card_neighborFinset_inter_of_not_adj hN.isEdgeRegularWith
  obtain ⟨C, hC⟩ := hN.exists_regularClique
  have hC_ind : ∀ x ∈ C, ∀ y ∈ C, ¬ H.Adj x y := fun _ hx _ hy ↦ compl_clique_indep hC hx hy
  have hC_nbr : ∀ x ∉ C, (H.neighborFinset x ∩ C).card = 2 := fun _ hx ↦
    compl_card_neighborFinset_inter_clique hC hx
  have hC_compl_nbr : ∀ x ∉ C, (H.neighborFinset x \ C).card = 1 := fun x hx ↦ by
    have hadd := Finset.card_inter_add_card_sdiff (H.neighborFinset x) C
    rw [hC_nbr x hx, card_neighborFinset_eq_degree, hH_reg x] at hadd; omega
  have htri : ∀ a b c : V, H.Adj a b → H.Adj b c → H.Adj a c → False := by
    suffices hstep : ∀ x y z : V, x ∈ C → y ∉ C → z ∉ C →
        H.Adj x y → H.Adj y z → H.Adj x z → False by
      intro a b c hab hbc hac
      by_cases haC : a ∈ C
      · exact hstep a b c haC (fun h ↦ hC_ind a haC b h hab)
          (fun h ↦ hC_ind a haC c h hac) hab hbc hac
      by_cases hbC : b ∈ C
      · exact hstep b c a hbC (fun h ↦ hC_ind b hbC c h hbc) haC hbc hac.symm hab.symm
      by_cases hcC : c ∈ C; · exact hstep c a b hcC haC hbC hac.symm hab hbc.symm
      have hle := Finset.card_le_card (s := ({b, c} : Finset V)) (t := H.neighborFinset a \ C)
        fun w hw ↦ by
          rw [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with hwb | hwc
          · rw [hwb]; exact Finset.mem_sdiff.mpr ⟨(mem_neighborFinset H a b).mpr hab, hbC⟩
          · rw [hwc]; exact Finset.mem_sdiff.mpr ⟨(mem_neighborFinset H a c).mpr hac, hcC⟩
      rw [Finset.card_pair hbc.ne, hC_compl_nbr a haC] at hle; omega
    intro x y z hxC hyC hzC hxy hyz hxz
    let T : Finset V := Finset.univ \ (C ∪ H.neighborFinset x)
    have hdis_CN : Disjoint C (H.neighborFinset x) := Finset.disjoint_left.mpr fun w hwC hwN ↦
      hC_ind x hxC w hwC ((mem_neighborFinset H x w).mp hwN)
    have hT_card : T.card = 3 := by
      dsimp only [T]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hN.card_eq,
        Finset.card_union_of_disjoint hdis_CN, hC.card_eq, card_neighborFinset_eq_degree,
        hH_reg x]
    have huniq : ∀ u v : V, u ∉ C → v ∉ C → H.Adj u v → H.neighborFinset u \ C = {v} :=
      fun u v huC hvC huv ↦ Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_sdiff.mpr
        ⟨(mem_neighborFinset H u v).mpr huv, hvC⟩, fun w hw ↦ by
        obtain ⟨z', hz'⟩ := Finset.card_eq_one.mp (hC_compl_nbr u huC)
        have hv_m := hz' ▸ Finset.mem_sdiff.mpr ⟨(mem_neighborFinset H u v).mpr huv, hvC⟩
        have hw_m := hz' ▸ hw; rw [Finset.mem_singleton] at hv_m hw_m; exact hw_m.trans hv_m.symm⟩
    have hNy := huniq y z hyC hzC hyz; have hNz := huniq z y hzC hyC hyz.symm
    obtain ⟨y', hy'⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr
      ⟨(mem_neighborFinset H y x).mpr hxy.symm, hxC⟩), hC_nbr y hyC])
    have hy'_adj : H.Adj y' y := ((mem_neighborFinset H y y').mp
      (Finset.mem_inter.mp (Finset.mem_erase.mp (hy' ▸ Finset.mem_singleton_self y')).2).1).symm
    have hT_sub : T ⊆ H.neighborFinset y' := fun t ht ↦ by
      rw [Finset.mem_sdiff, Finset.mem_union, mem_neighborFinset] at ht
      have htC : t ∉ C := fun h ↦ ht.2 (Or.inl h)
      have htx : ¬ H.Adj x t := fun h ↦ ht.2 (Or.inr h)
      have hty_ne : t ≠ y := fun h ↦ ht.2 (Or.inr (h ▸ hxy))
      have hty_na : ¬ H.Adj y t := fun h ↦ ht.2 (Or.inr ((Finset.mem_singleton.mp
        (hNy ▸ Finset.mem_sdiff.mpr ⟨(mem_neighborFinset H y t).mpr h, htC⟩)) ▸ hxz))
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [hH_mu hty_ne.symm hty_na]; omega)
      rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hw
      have hwC : w ∈ C := by_contra fun hwC ↦ by
        have hwm := hNy ▸ Finset.mem_sdiff.mpr ⟨(mem_neighborFinset H y w).mpr hw.1, hwC⟩
        rw [Finset.mem_singleton] at hwm; subst hwm
        exact hty_ne (Finset.mem_singleton.mp (hNz ▸ Finset.mem_sdiff.mpr
          ⟨(mem_neighborFinset H w t).mpr hw.2.symm, htC⟩))
      have hw_eq : w = y' := Finset.mem_singleton.mp (hy' ▸ Finset.mem_erase.mpr
        ⟨fun h ↦ htx (h ▸ hw.2.symm),
          Finset.mem_inter.mpr ⟨(mem_neighborFinset H y w).mpr hw.1, hwC⟩⟩)
      rw [mem_neighborFinset]; exact hw_eq ▸ hw.2.symm
    have hle := Finset.card_le_card (Finset.insert_subset_iff.mpr
      ⟨(mem_neighborFinset H y' y).mpr hy'_adj, hT_sub⟩)
    rw [Finset.card_insert_of_notMem (fun h ↦ (Finset.mem_sdiff.mp h).2
      (Finset.mem_union_right _ ((mem_neighborFinset H x y).mpr hxy))), hT_card,
      card_neighborFinset_eq_degree, hH_reg y'] at hle; omega
  refine hN.isEdgeRegularWith.isSRGWith_iff.mpr fun u v hne hna ↦ ?_
  have hadj : H.Adj u v := (compl_adj G u v).mpr ⟨hne, hna⟩
  have hH0 : (H.neighborFinset u ∩ H.neighborFinset v).card = 0 :=
    Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
      rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hw
      exact htri u v w hadj hw.2 hw.1)
  have hadd := compl_card_neighborFinset_inter_add_eq hN.isEdgeRegularWith hadj
  rw [hH0, zero_add] at hadd; rw [← G.card_neighborFinset_inter_eq_card_commonNeighbors]; omega

private lemma eq_pair_of_mem {α : Type*} [DecidableEq α] {S : Finset α} {x y : α}
    (h2 : S.card = 2) (hne : x ≠ y) (hx : x ∈ S) (hy : y ∈ S) : S = {x, y} :=
  (Finset.eq_of_subset_of_card_le (fun _ hz ↦ by
    rw [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
    (by rw [h2, Finset.card_pair hne])).symm

private lemma pair_of_mem_card_two {α : Type*} [DecidableEq α] {S : Finset α} {x : α}
    (h2 : S.card = 2) (hx : x ∈ S) : ∃ y ∈ S, y ≠ x ∧ S = {x, y} := by
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hx, h2])
  have hmy := Finset.mem_erase.mp (hy ▸ Finset.mem_singleton_self y)
  exact ⟨y, hmy.2, hmy.1, by rw [← Finset.insert_erase hx, hy, Finset.insert_eq]⟩

private lemma card_le_four_of_pairwise_not_disjoint_card_two {V : Type*}
    {N₀ : Finset V} (hN₀ : N₀.card = 5) {𝒜 : Finset (Finset V)} (h𝒜 : 𝒜 ⊆ N₀.powersetCard 2)
    (hinter : (𝒜 : Set (Finset V)).Pairwise fun A B ↦ ¬ Disjoint A B) : 𝒜.card ≤ 4 := by
  classical
  by_cases hem : 𝒜 = ∅; · simp [hem]
  obtain ⟨S₀, hS₀⟩ := Finset.nonempty_iff_ne_empty.mpr hem
  have hS₀_s := Finset.mem_powersetCard.mp (h𝒜 hS₀)
  obtain ⟨a, b, hab, hS₀_eq⟩ := Finset.card_eq_two.mp hS₀_s.2
  have haN : a ∈ N₀ := hS₀_s.1 (hS₀_eq ▸ Finset.mem_insert_self a {b})
  have hbN : b ∈ N₀ := hS₀_s.1 (hS₀_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  have hstar : ∀ {x : V}, x ∈ N₀ → (∀ S ∈ 𝒜, x ∈ S) → 𝒜.card ≤ 4 := fun {x} hxN hx_all ↦ by
    have himg : 𝒜.image (fun S ↦ S.erase x) ⊆ (N₀.erase x).powersetCard 1 := fun _ hT ↦ by
      rcases Finset.mem_image.mp hT with ⟨S, hS, rfl⟩
      have hS_s := Finset.mem_powersetCard.mp (h𝒜 hS)
      rw [Finset.mem_powersetCard, Finset.card_erase_of_mem (hx_all S hS), hS_s.2]
      exact ⟨Finset.erase_subset_erase x hS_s.1, rfl⟩
    have hinj : Set.InjOn (fun S ↦ S.erase x) (𝒜 : Set (Finset V)) := fun S₁ h₁ S₂ h₂ heq ↦ by
      dsimp only at heq
      rw [← Finset.insert_erase (hx_all S₁ h₁), ← Finset.insert_erase (hx_all S₂ h₂), heq]
    calc 𝒜.card = (𝒜.image (fun S ↦ S.erase x)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((N₀.erase x).powersetCard 1).card := Finset.card_le_card himg
      _ = 4 := by rw [Finset.card_powersetCard, Finset.card_erase_of_mem hxN, hN₀]; decide
  by_cases ha_all : ∀ S ∈ 𝒜, a ∈ S; · exact hstar haN ha_all
  by_cases hb_all : ∀ S ∈ 𝒜, b ∈ S; · exact hstar hbN hb_all
  push Not at ha_all hb_all; obtain ⟨S₁, hS₁, ha1⟩ := ha_all; obtain ⟨S₂, hS₂, hb2⟩ := hb_all
  have hS₂_s := Finset.mem_powersetCard.mp (h𝒜 hS₂)
  have hb1 : b ∈ S₁ := by
    obtain ⟨_, hx1, hx0⟩ := Finset.not_disjoint_iff.mp
      (hinter hS₁ hS₀ (fun h ↦ ha1 (h ▸ hS₀_eq ▸ Finset.mem_insert_self a {b})))
    rw [hS₀_eq, Finset.mem_insert, Finset.mem_singleton] at hx0
    rcases hx0 with rfl | rfl <;> [exact (ha1 hx1).elim; exact hx1]
  have ha2 : a ∈ S₂ := by
    obtain ⟨_, hx2, hx0⟩ := Finset.not_disjoint_iff.mp (hinter hS₂ hS₀
      (fun h ↦ hb2 (h ▸ hS₀_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))))
    rw [hS₀_eq, Finset.mem_insert, Finset.mem_singleton] at hx0
    rcases hx0 with rfl | rfl <;> [exact hx2; exact (hb2 hx2).elim]
  obtain ⟨c, hc1, hcb, hS1_eq⟩ := pair_of_mem_card_two (Finset.mem_powersetCard.mp (h𝒜 hS₁)).2 hb1
  have hca : c ≠ a := fun h ↦ ha1 (h ▸ hc1)
  have hS2_eq : S₂ = {a, c} := by
    obtain ⟨_, hx2, hx1⟩ := Finset.not_disjoint_iff.mp (hinter hS₂ hS₁ (fun h ↦ hb2 (h ▸ hb1)))
    rw [hS1_eq, Finset.mem_insert, Finset.mem_singleton] at hx1
    exact eq_pair_of_mem hS₂_s.2 hca.symm ha2
      (by rcases hx1 with rfl | rfl <;> [exact (hb2 hx2).elim; exact hx2])
  have hsub3 : 𝒜 ⊆ {{a, b}, {b, c}, {a, c}} := fun S hS ↦ by
    have hS_s := Finset.mem_powersetCard.mp (h𝒜 hS)
    have hhit : ∀ T ∈ 𝒜, ¬ Disjoint S T := fun T hT hdis ↦ by
      by_cases hST : S = T
      · subst hST; obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [hS_s.2]; omega)
        exact Finset.disjoint_left.mp hdis hz hz
      · exact hinter hS hT hST hdis
    have hmem_pair : ∀ {T : Finset V} {x y : V}, T ∈ 𝒜 → T = {x, y} → x ∈ S ∨ y ∈ S :=
      fun hT hTeq ↦ by
        obtain ⟨_, _, hz⟩ := Finset.not_disjoint_iff.mp (hhit _ hT)
        rw [hTeq, Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> tauto
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S
    · exact Or.inl (eq_pair_of_mem hS_s.2 hab haS hbS)
    · exact Or.inr (Or.inr (eq_pair_of_mem hS_s.2 hca.symm haS
        ((hmem_pair hS₁ hS1_eq).resolve_left hbS)))
    · exact Or.inr (Or.inl (eq_pair_of_mem hS_s.2 hcb.symm hbS
        ((hmem_pair hS₂ hS2_eq).resolve_left haS)))
    · exact ((hmem_pair hS₀ hS₀_eq).elim haS hbS).elim
  have hle := Finset.card_le_card hsub3
  have hc3 : ({{a, b}, {b, c}, {a, c}} : Finset (Finset V)).card ≤ 3 :=
    le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ Finset.card_le_two)
  omega

/-- There is no Neumaier graph with parameters `(16, 10, 6; 3, 6)`. -/
theorem not_isNeumaierWith_sixteen_ten_six {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hN : IsNeumaierWith G 16 10 6 3 6) : False := by
  classical
  let H := Gᶜ; have hH_reg := compl_isRegularOfDegree_of_isEdgeRegularWith hN.isEdgeRegularWith
  have hH_mu : ∀ {u v : V}, u ≠ v → ¬ H.Adj u v →
      (H.neighborFinset u ∩ H.neighborFinset v).card = 2 :=
    compl_card_neighborFinset_inter_of_not_adj hN.isEdgeRegularWith
  have htri_free : ∀ u v : V, H.Adj u v → H.neighborFinset u ∩ H.neighborFinset v = ∅ := by
    intro u v huv
    have hsum_L :
        ∑ y ∈ Finset.univ.erase u, (H.neighborFinset u ∩ H.neighborFinset y).card = 20 := by
      have hrw : ∀ y : V, (H.neighborFinset u ∩ H.neighborFinset y).card =
          ∑ a ∈ H.neighborFinset u, if y ∈ H.neighborFinset a then 1 else 0 := fun y ↦ by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
        exact Finset.sum_congr (by ext a; simp [mem_neighborFinset, H.adj_comm]) (fun _ _ ↦ rfl)
      simp_rw [hrw]; rw [Finset.sum_comm]
      have hcongr : ∑ a ∈ H.neighborFinset u,
          ∑ y ∈ Finset.univ.erase u, (if y ∈ H.neighborFinset a then 1 else 0) =
          ∑ _a ∈ H.neighborFinset u, 4 := Finset.sum_congr rfl fun a ha ↦ by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
          show (Finset.univ.erase u).filter (fun y ↦ y ∈ H.neighborFinset a) =
            (H.neighborFinset a).erase u by ext y; simp [and_comm],
          Finset.card_erase_of_mem ((mem_neighborFinset H a u).mpr
            ((mem_neighborFinset H u a).mp ha).symm), card_neighborFinset_eq_degree, hH_reg a]
      rw [hcongr, Finset.sum_const, smul_eq_mul, card_neighborFinset_eq_degree, hH_reg u]
    have hsub : H.neighborFinset u ⊆ Finset.univ.erase u := fun y hy ↦
      Finset.mem_erase.mpr ⟨((mem_neighborFinset H u y).mp hy).ne.symm, Finset.mem_univ y⟩
    have hsum_na : ∑ y ∈ Finset.univ.erase u \ H.neighborFinset u,
        (H.neighborFinset u ∩ H.neighborFinset y).card = 20 := by
      have hcongr : ∑ y ∈ Finset.univ.erase u \ H.neighborFinset u,
          (H.neighborFinset u ∩ H.neighborFinset y).card =
          ∑ _y ∈ Finset.univ.erase u \ H.neighborFinset u, 2 := Finset.sum_congr rfl fun y hy ↦ by
        rw [Finset.mem_sdiff, Finset.mem_erase, mem_neighborFinset] at hy
        exact hH_mu hy.1.1.symm hy.2
      rw [hcongr, Finset.sum_const, smul_eq_mul, Finset.card_sdiff_of_subset hsub,
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hN.card_eq,
        card_neighborFinset_eq_degree, hH_reg u]
    rw [← Finset.union_sdiff_of_subset hsub, Finset.sum_union disjoint_sdiff_self_right,
      hsum_na] at hsum_L
    exact Finset.card_eq_zero.mp (Finset.sum_eq_zero_iff.mp (by omega :
      ∑ y ∈ H.neighborFinset u, (H.neighborFinset u ∩ H.neighborFinset y).card = 0)
      v ((mem_neighborFinset H u v).mpr huv))
  obtain ⟨C, hC⟩ := hN.exists_regularClique
  have hC_ind : ∀ x ∈ C, ∀ y ∈ C, ¬ H.Adj x y := fun _ hx _ hy ↦ compl_clique_indep hC hx hy
  obtain ⟨v₀, hv₀C⟩ := Finset.card_pos.mp (by rw [hC.card_eq]; omega)
  let N₀ : Finset V := H.neighborFinset v₀
  have hN₀_card : N₀.card = 5 := by rw [card_neighborFinset_eq_degree, hH_reg v₀]
  let U : Finset V := Finset.univ \ insert v₀ N₀
  have hU_sub : C.erase v₀ ⊆ U := fun u hu ↦ by
    rw [Finset.mem_erase] at hu; refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun hm ↦ ?_⟩
    rw [Finset.mem_insert, mem_neighborFinset] at hm
    rcases hm with rfl | hadj <;> [exact hu.1 rfl; exact hC_ind v₀ hv₀C u hu.2 hadj]
  let φ (u : V) : Finset V := H.neighborFinset u ∩ N₀
  have hφ_sub : ∀ u : V, φ u ⊆ N₀ := fun _ ↦ Finset.inter_subset_right
  have hφ_card : ∀ {u : V}, u ∈ U → (φ u).card = 2 := fun {u} hu ↦ hH_mu
    (fun h ↦ (Finset.mem_sdiff.mp hu).2 (h ▸ Finset.mem_insert_self v₀ N₀))
    (fun hadj ↦ (Finset.mem_sdiff.mp hu).2
      (Finset.mem_insert_of_mem ((mem_neighborFinset H v₀ u).mpr hadj.symm)))
  have hφ_inj : Set.InjOn φ (U : Set V) := fun u₁ hu₁ u₂ hu₂ heq ↦ by_contra fun hne ↦ by
    by_cases hadj : H.Adj u₁ u₂
    · have hemp : φ u₁ ∩ φ u₂ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun a ha ↦ by
        dsimp only [φ] at ha; simp only [Finset.mem_inter] at ha
        exact Finset.notMem_empty a (htri_free u₁ u₂ hadj ▸ Finset.mem_inter.mpr ⟨ha.1.1, ha.2.1⟩)
      have hdis : (φ u₁).card = 0 := by rw [← heq, Finset.inter_self] at hemp; simp [hemp]
      rw [hφ_card hu₁] at hdis; omega
    · obtain ⟨a, b, hab, hφ1⟩ := Finset.card_eq_two.mp (hφ_card hu₁)
      have ha1 := hφ1 ▸ Finset.mem_insert_self a {b}
      have hb1 := hφ1 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      have haN := hφ_sub u₁ ha1; have hbN := hφ_sub u₁ hb1
      have hna_ab : ¬ H.Adj a b := fun hadj_ab ↦ Finset.notMem_empty v₀ (htri_free a b hadj_ab ▸
        Finset.mem_inter.mpr ⟨(mem_neighborFinset H a v₀).mpr
          ((mem_neighborFinset H v₀ a).mp haN).symm,
          (mem_neighborFinset H b v₀).mpr ((mem_neighborFinset H v₀ b).mp hbN).symm⟩)
      have hsub3 : ({v₀, u₁, u₂} : Finset V) ⊆ H.neighborFinset a ∩ H.neighborFinset b :=
        fun z hz ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset]
          rcases hz with h | h | h
          · rw [h]
            exact ⟨((mem_neighborFinset H v₀ a).mp haN).symm,
              ((mem_neighborFinset H v₀ b).mp hbN).symm⟩
          · rw [h]
            exact ⟨((mem_neighborFinset H u₁ a).mp (Finset.mem_inter.mp ha1).1).symm,
              ((mem_neighborFinset H u₁ b).mp (Finset.mem_inter.mp hb1).1).symm⟩
          · rw [h]
            exact ⟨((mem_neighborFinset H u₂ a).mp (Finset.mem_inter.mp (heq ▸ ha1)).1).symm,
              ((mem_neighborFinset H u₂ b).mp (Finset.mem_inter.mp (heq ▸ hb1)).1).symm⟩
      have hv01 : v₀ ≠ u₁ := fun h ↦ (Finset.mem_sdiff.mp hu₁).2 (h ▸ Finset.mem_insert_self v₀ N₀)
      have hv02 : v₀ ≠ u₂ := fun h ↦ (Finset.mem_sdiff.mp hu₂).2 (h ▸ Finset.mem_insert_self v₀ N₀)
      have hle := Finset.card_le_card hsub3
      rw [hH_mu hab hna_ab, Finset.card_insert_of_notMem (by simp [hv01, hv02]),
        Finset.card_pair hne] at hle; omega
  have hdis_img : ∀ u ∈ U, ∀ S ∈ (N₀ \ φ u).powersetCard 2, ∃ w ∈ H.neighborFinset u \ N₀,
      φ w = S := fun u hu ↦ by
    have hna : ¬ H.Adj u v₀ := fun hadj ↦ (Finset.mem_sdiff.mp hu).2
      (Finset.mem_insert_of_mem ((mem_neighborFinset H v₀ u).mpr hadj.symm))
    have hNu_sub : H.neighborFinset u \ N₀ ⊆ U := fun w hw ↦ by
      rw [Finset.mem_sdiff, mem_neighborFinset] at hw
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hm ↦ ?_⟩
      rw [Finset.mem_insert] at hm; rcases hm with rfl | hmN <;> [exact hna hw.1; exact hw.2 hmN]
    have hNu_card : (H.neighborFinset u \ N₀).card = 3 := by
      have hadd := Finset.card_inter_add_card_sdiff (H.neighborFinset u) N₀
      change (φ u).card + (H.neighborFinset u \ N₀).card = (H.neighborFinset u).card at hadd
      rw [hφ_card hu, card_neighborFinset_eq_degree, hH_reg u] at hadd; omega
    have himg : (H.neighborFinset u \ N₀).image φ = (N₀ \ φ u).powersetCard 2 :=
      Finset.eq_of_subset_of_card_le (fun _ hS ↦ by
        rcases Finset.mem_image.mp hS with ⟨w, hw, rfl⟩
        rw [Finset.mem_powersetCard, hφ_card (hNu_sub hw)]
        refine ⟨fun a ha ↦ Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp ha).2, fun hau ↦
          Finset.notMem_empty a (htri_free u w ((mem_neighborFinset H u w).mp
            (Finset.mem_sdiff.mp hw).1) ▸ Finset.mem_inter.mpr
            ⟨(Finset.mem_inter.mp hau).1, (Finset.mem_inter.mp ha).1⟩)⟩, rfl⟩)
        (by rw [Finset.card_image_of_injOn (hφ_inj.mono (Finset.coe_subset.mpr hNu_sub)),
          hNu_card, Finset.card_powersetCard, Finset.card_sdiff_of_subset (hφ_sub u),
          hN₀_card, hφ_card hu]; decide)
    intro S hS; rw [← himg] at hS; exact Finset.mem_image.mp hS
  let 𝒜 : Finset (Finset V) := (C.erase v₀).image φ
  have h𝒜_card : 𝒜.card = 5 := by
    rw [Finset.card_image_of_injOn (hφ_inj.mono (Finset.coe_subset.mpr hU_sub)),
      Finset.card_erase_of_mem hv₀C, hC.card_eq]
  have h𝒜_sub : 𝒜 ⊆ N₀.powersetCard 2 := fun _ hS ↦ by
    rcases Finset.mem_image.mp hS with ⟨u, hu, rfl⟩
    exact Finset.mem_powersetCard.mpr ⟨hφ_sub u, hφ_card (hU_sub hu)⟩
  have h𝒜_inter : (𝒜 : Set (Finset V)).Pairwise fun A B ↦ ¬ Disjoint A B := by
    intro _ hA _ hB _ hdis; rw [Finset.mem_coe, Finset.mem_image] at hA hB
    rcases hA with ⟨u₁, hu₁, rfl⟩; rcases hB with ⟨u₂, hu₂, rfl⟩
    obtain ⟨w, hw, hweq⟩ := hdis_img u₁ (hU_sub hu₁) (φ u₂) (Finset.mem_powersetCard.mpr
      ⟨fun _ ha ↦ Finset.mem_sdiff.mpr ⟨hφ_sub u₂ ha, fun hau₁ ↦
        Finset.disjoint_left.mp hdis hau₁ ha⟩, hφ_card (hU_sub hu₂)⟩)
    have hw_eq : w = u₂ := hφ_inj (by
      rw [Finset.mem_sdiff, mem_neighborFinset] at hw
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hm ↦ ?_⟩
      rw [Finset.mem_insert] at hm; rcases hm with h | hmN
      · exact hC_ind u₁ (Finset.mem_erase.mp hu₁).2 v₀ hv₀C (h ▸ hw.1)
      · exact hw.2 hmN) (hU_sub hu₂) hweq
    subst hw_eq; exact hC_ind u₁ (Finset.mem_erase.mp hu₁).2 w (Finset.mem_erase.mp hu₂).2
      ((mem_neighborFinset H u₁ w).mp (Finset.mem_sdiff.mp hw).1)
  have hle := card_le_four_of_pairwise_not_disjoint_card_two hN₀_card h𝒜_sub h𝒜_inter; omega

/-- There is no Neumaier graph with parameters `(21, 8, 1; 1, 3)`. -/
theorem not_isNeumaierWith_twentyone_eight_one_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hN : IsNeumaierWith G 21 8 1 1 3) : False := by
  obtain ⟨C, hC⟩ := hN.exists_regularClique
  have hSRG : G.IsSRGWith 21 8 1 4 := by
    simpa using hC.isSRGWith_of_card_eq_three_of_nexus_eq_one hN.isEdgeRegularWith hN.ne_top
  have hmult := hSRG.eigenvalueMultiplicity_srgEigPos_eq (by decide) (by decide)
  have hΔ : srgDiscriminant 8 1 4 = 25 := by rw [srgDiscriminant_def]; norm_num
  have hsqrt : Real.sqrt (srgDiscriminant 8 1 4) = 5 := by
    rw [hΔ, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt] at hmult
  have h5 : (5 : ℝ) * (G.eigenvalueMultiplicity (srgEigPos 8 1 4) : ℝ) = 72 := by
    linear_combination 5 * hmult
  have hnat : 5 * G.eigenvalueMultiplicity (srgEigPos 8 1 4) = 72 := by exact_mod_cast h5
  omega

/-- There is no Neumaier graph with parameters `(30, 9, 3; 1, 5)`. -/
theorem not_isNeumaierWith_thirty_nine_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hN : IsNeumaierWith G 30 9 3 1 5) : False := by
  have hdvd := two_dvd_sdiff_mul_l_of_isNeumaierWith hN
  norm_num at hdvd

/-- There is no strongly regular graph with parameters `(24, 8, 2, μ)`. -/
theorem not_isSRGWith_twentyfour_eight_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {μ : ℕ} (hSRG : G.IsSRGWith 24 8 2 μ) : False := by
  have hp := IsSRGWith.param_eq G hSRG (by decide)
  omega

/-- There is no strongly regular graph with parameters `(28, 9, 2, μ)`. -/
theorem not_isSRGWith_twentyeight_nine_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {μ : ℕ} (hSRG : G.IsSRGWith 28 9 2 μ) : False := by
  classical
  have hp := IsSRGWith.param_eq G hSRG (by decide)
  have hμ : μ = 3 := by omega
  subst hμ
  have hmult := hSRG.eigenvalueMultiplicity_srgEigPos_eq (by decide) (by decide)
  have hΔ : srgDiscriminant 9 2 3 = 25 := by rw [srgDiscriminant_def]; norm_num
  have hsqrt : Real.sqrt (srgDiscriminant 9 2 3) = 5 := by
    rw [hΔ, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt] at hmult
  have h5 : (5 : ℝ) * (G.eigenvalueMultiplicity (srgEigPos 9 2 3) : ℝ) = 72 := by
    linear_combination 5 * hmult
  have hnat : 5 * G.eigenvalueMultiplicity (srgEigPos 9 2 3) = 72 := by exact_mod_cast h5
  omega

end TargetedEliminations

end Papers.arxiv_2308_11572
