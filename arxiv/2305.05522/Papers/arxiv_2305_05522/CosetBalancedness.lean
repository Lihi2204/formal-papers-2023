module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Goodman, "On Power Sums and the
   Kummer Congruences", arXiv:2305.05522, https://arxiv.org/abs/2305.05522v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05522.Preliminaries
public import Papers.arxiv_2305_05522.BalancedMultisets

import Papers.arxiv_2305_05522.ShiftEquivariance
import Papers.arxiv_2305_05522.StabilizerInclusion
import Papers.arxiv_2305_05522.PolynomialValuations
import Papers.arxiv_2305_05522.TaylorLifting
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Coset Balancedness and Unbalancedness (`arXiv:2305.05522`)

Multiset decomposition of $\mathfrak{S}$ into coset multisets $\mathfrak{S}_x$, cardinality
divisibility of $j$-balanced multisets, $a$-balancedness in Case 1 ($v < t$), and failure of
$1$-balancedness in Case 2 ($v = t$, $a \ge 1$) for Samuel Goodman, *"On Power Sums and the
Kummer Congruences"* (`arXiv:2305.05522`).

## Main declarations

* `Papers.arxiv_2305_05522.residueMultiset_map_val_eq_sum`,
  `Papers.arxiv_2305_05522.residueMultiset_card`:
  decomposition of $\mathfrak{S}$ into $\sum_{x=1}^{p-1} \mathfrak{S}_x$ and $|\mathfrak{S}| =
  p^a(p - 1)$.
* `Papers.arxiv_2305_05522.isJBalanced_card_dvd`,
  `Papers.arxiv_2305_05522.residueMultiset_not_isJBalanced_succ`:
  $p^j \mid |T|$ for $j$-balanced multisets, implying $\mathfrak{S}$ is never $(a + 1)$-balanced.
* `Papers.arxiv_2305_05522.cosetResidueMultiset_isJBalanced_of_lt`,
  `Papers.arxiv_2305_05522.residueMultiset_isJBalanced_of_lt`:
  $a$-balancedness of $\mathfrak{S}_x$ and $\mathfrak{S}$ when $v < t$ and $a \ge 1$.
* `Papers.arxiv_2305_05522.cosetResidueMultiset_not_one_balanced_of_eq`,
  `Papers.arxiv_2305_05522.residueMultiset_not_one_balanced_of_eq`:
  failure of $1$-balancedness of $\mathfrak{S}_x$ and $\mathfrak{S}$ when $v = t$ and $a \ge 1$.

## Source correspondence

* `main.tex`:
  - Section "Theorem 3", setup and Case 1 ($v < t$):
    `residueMultiset_map_val_eq_sum`, `residueMultiset_card`, `isJBalanced_card_dvd`,
    `residueMultiset_not_isJBalanced_succ`, `cosetResidueMultiset_isJBalanced_of_lt`,
    `residueMultiset_isJBalanced_of_lt`.
  - Section "Theorem 3", Case 2 ($v = t$):
    `cosetResidueMultiset_not_one_balanced_of_eq`, `residueMultiset_not_one_balanced_of_eq`.
-/

public section

open Finset Nat Polynomial

namespace Papers.arxiv_2305_05522

/-! ### Shared Multiset, Interval Partition, and Modular Helpers -/

private lemma multiset_map_sum {ι α β : Type*} (I : Finset ι) (f : ι → Multiset α) (g : α → β) :
    (∑ i ∈ I, f i).map g = ∑ i ∈ I, (f i).map g := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Multiset.map_add, ih]

private lemma finset_val_partition {ι α : Type*} (I : Finset ι) (f : ι → Finset α)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (f i) (f j))
    (S : Finset α) (hmem : ∀ x, x ∈ S ↔ ∃ i ∈ I, x ∈ f i) :
    S.val = ∑ i ∈ I, (f i).val := by
  classical
  have hS : S = I.biUnion f := by ext x; rw [hmem, Finset.mem_biUnion]
  rw [hS]; clear hS hmem S
  induction I using Finset.induction with
  | empty => simp
  | insert i I hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hdb : Disjoint (f i) (I.biUnion f) := Finset.disjoint_left.mpr fun x hxi hxbi ↦ by
      obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hxbi
      exact Finset.disjoint_left.mp (hdisj i (Finset.mem_insert_self i I) j
        (Finset.mem_insert_of_mem hj) (fun h ↦ hi (h ▸ hj))) hxi hxj
    rw [← Finset.disjUnion_eq_union (f i) (I.biUnion f) hdb, Finset.disjUnion_val]
    congr 1
    exact ih fun a ha b hb hab ↦
      hdisj a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab

private lemma count_finset_val_map {α β : Type*} [DecidableEq β]
    (S : Finset α) (g : α → β) (u : β) :
    (S.val.map g).count u = (S.filter fun x ↦ g x = u).card := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.insert_val_of_notMem ha, Multiset.map_cons, Multiset.count_cons, ih,
      Finset.filter_insert]
    by_cases hga : g a = u
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hga.symm h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hga h), Finset.card_insert_of_notMem (by simp [ha])]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hga),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hga), add_zero]

private lemma filterMap_units_map_val {α R : Type*} [CommRing R] (m : Multiset α) (g : α → R)
    (P : α → Prop) [DecidablePred P] (hiff : ∀ n, IsUnit (g n) ↔ P n) :
    (by classical
      exact (m.filterMap fun n ↦ if h : IsUnit (g n) then some h.unit else none).map
        Units.val) = (m.filter P).map g := by
  classical
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    by_cases ha : P a
    · have hua : IsUnit (g a) := (hiff a).mpr ha; simp [ha, hua, ih]
    · have hua : ¬ IsUnit (g a) := fun h ↦ ha ((hiff a).mp h); simp [ha, hua, ih]

private lemma icc_eq_of_modEq {P x y : ℕ} (hP : 0 < P)
    (hx : x ∈ Finset.Icc 1 P) (hy : y ∈ Finset.Icc 1 P) (h : x ≡ y [MOD P]) : x = y := by
  have : NeZero P := ⟨hP.ne'⟩
  rw [Finset.mem_Icc] at hx hy
  have hsub : x - 1 ≡ y - 1 [MOD P] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_sub hx.1, Nat.cast_sub hy.1,
      (ZMod.natCast_eq_natCast_iff x y P).mpr h]
  have heq := Nat.ModEq.eq_of_lt_of_lt hsub (by omega) (by omega)
  omega

private lemma pred_mod_add_one_modEq_of_dvd {p P x : ℕ} (hpP : p ∣ P) (hx : 1 ≤ x) :
    (x - 1) % P + 1 ≡ x [MOD p] := by
  have h1 := ((Nat.mod_modEq (x - 1) P).of_dvd hpP).add_right 1
  rwa [Nat.sub_add_cancel hx] at h1

private lemma icc_decomp_div_mod {P Q n : ℕ} (hP : 0 < P) (hn : n ∈ Finset.Icc 1 (P * Q)) :
    (n - 1) % P + 1 ∈ Finset.Icc 1 P ∧ (n - 1) / P < Q ∧
      n = ((n - 1) % P + 1) + P * ((n - 1) / P) := by
  rw [Finset.mem_Icc] at hn
  have h1 := Nat.mod_lt (n - 1) hP
  have h2 := Nat.div_add_mod (n - 1) P
  have h3 : (n - 1) / P < Q := (Nat.div_lt_iff_lt_mul hP).mpr (by rw [mul_comm]; omega)
  exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h3, by omega⟩

private lemma add_mul_mem_icc {P Q z y : ℕ} (hQ : 0 < Q)
    (hz : z ∈ Finset.Icc 1 P) (hy : y < Q) :
    z + P * y ∈ Finset.Icc 1 (P * Q) := by
  rw [Finset.mem_Icc] at hz ⊢
  have h1 : P * y ≤ P * (Q - 1) := Nat.mul_le_mul_left P (by omega)
  have h2 : P + P * (Q - 1) = P * Q := by zify [hQ]; ring
  exact ⟨by omega, by omega⟩

private lemma add_mul_pow_modEq {p m m' z y : ℕ} (hm : m ≤ m') :
    z + p ^ m' * y ≡ z [MOD p ^ m] := by
  rw [Nat.modEq_iff_dvd]
  refine ⟨-(p : ℤ) ^ (m' - m) * (y : ℤ), ?_⟩
  have hpow : (p : ℤ) ^ m' = (p : ℤ) ^ m * (p : ℤ) ^ (m' - m) := by
    rw [← pow_add, Nat.add_sub_of_le hm]
  push_cast; rw [hpow]; ring

private lemma zmod_castHom_intCast {p a b : ℕ} (hab : a ≤ b) (z : ℤ) :
    ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ a)) (z : ZMod (p ^ b)) = (z : ZMod (p ^ a)) :=
  DFunLike.congr_fun
    (Subsingleton.elim
      ((ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ a))).comp (Int.castRingHom (ZMod (p ^ b))))
      (Int.castRingHom (ZMod (p ^ a)))) z

private lemma zmod_castHom_comp {p a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (x : ZMod (p ^ c)) :
    ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ a))
      (ZMod.castHom (pow_dvd_pow p hbc) (ZMod (p ^ b)) x) =
    ZMod.castHom (pow_dvd_pow p (le_trans hab hbc)) (ZMod (p ^ a)) x :=
  DFunLike.congr_fun
    (Subsingleton.elim
      ((ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ a))).comp
        (ZMod.castHom (pow_dvd_pow p hbc) (ZMod (p ^ b))))
      (ZMod.castHom (pow_dvd_pow p (le_trans hab hbc)) (ZMod (p ^ a)))) x

private lemma zmod_intCast_eq_castHom_iff {p A B : ℕ} (hAB : A = B) (x : ℤ) (y : ZMod (p ^ B)) :
    ((x : ZMod (p ^ A)) = ZMod.castHom (pow_dvd_pow p hAB.le) (ZMod (p ^ A)) y) ↔
      (x : ZMod (p ^ B)) = y := by
  subst hAB; simp [ZMod.castHom_self]

private lemma intCast_zmod_eq_iff_pow_dvd {p E : ℕ} (a b : ℤ) :
    (a : ZMod (p ^ E)) = (b : ZMod (p ^ E)) ↔ ((p : ℤ) ^ E) ∣ a - b := by
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]

private lemma not_dvd_two_int {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) : ¬ (p : ℤ) ∣ 2 := by
  have := hp.two_le; obtain ⟨q, rfl⟩ := hp_odd
  intro h; have := Nat.le_of_dvd (by decide : 0 < 2) (Int.natCast_dvd_natCast.mp h); omega

/-! ### Multiset Decomposition and Cardinality Divisibility -/

/-- Modulo $p$, `goodmanPoly p a t k` evaluates on $n \perp p$ to $2 n^{k'}$ where
$k' = k / p^{v_p(k)}$. -/
theorem goodmanPoly_eval_zmod_prime {p a t k : ℕ} (hp : p.Prime) (hk_pos : 0 < k)
    (hk_dvd : p ^ (2 * a + 1) ∣ k) {n : ℕ} (hn : ¬ p ∣ n) :
    (((goodmanPoly p a t k).eval (n : ℤ) : ℤ) : ZMod p) =
      2 * (n : ZMod p) ^ (k / p ^ padicValNat p k) := by
  have : Fact p.Prime := ⟨hp⟩
  set r := padicValNat p k
  set k' := k / p ^ r
  have hk_eq := (pow_padicValNat_mul_div_and_coprime hp hk_pos.ne').1
  have hlt : p ^ a * (p - 1) < k := pow_mul_pred_lt_of_pow_dvd hp hk_pos hk_dvd
  have hn0 : (n : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hflt : (n : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hn0
  have hpt : (n : ZMod p) ^ (p ^ t) = (n : ZMod p) := ZMod.pow_card_pow (n : ZMod p)
  have hpr : (n : ZMod p) ^ (p ^ r) = (n : ZMod p) := ZMod.pow_card_pow (n : ZMod p)
  have he1 : (n : ZMod p) ^ ((k + p ^ a * (p - 1)) * p ^ t) = (n : ZMod p) ^ k' := by
    rw [mul_comm, pow_mul, hpt, pow_add, ← hk_eq, pow_mul, hpr,
      mul_comm (p ^ a) (p - 1), pow_mul, hflt, one_pow, mul_one]
  have he2_eq : (k + p ^ a * (p - 1)) * p ^ t =
      (k - p ^ a * (p - 1)) * p ^ t + (p - 1) * (2 * p ^ (a + t)) := by
    zify [hlt.le, hp.pos]; rw [pow_add]; ring
  have he2 : (n : ZMod p) ^ ((k - p ^ a * (p - 1)) * p ^ t) = (n : ZMod p) ^ k' := by
    have hpow := congrArg (fun m ↦ (n : ZMod p) ^ m) he2_eq
    rw [he1, pow_add, pow_mul (n : ZMod p) (p - 1), hflt, one_pow, mul_one] at hpow
    exact hpow.symm
  rw [goodmanPoly_eval]; push_cast; rw [he1, he2, two_mul]

/-- An integer $n \in \mathbb{N}$ produces an invertible value of `goodmanPoly p a t k` modulo
$p^{3a+t+v+2}$ if and only if $p \nmid n$. -/
theorem isUnit_goodmanPoly_eval_iff {p a t k : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k) (n : ℕ) :
    IsUnit (((goodmanPoly p a t k).eval (n : ℤ) : ℤ) :
      ZMod (p ^ modulusExp a t (vParam p a t k))) ↔ ¬ p ∣ n := by
  have : Fact p.Prime := ⟨hp⟩
  have hM : 1 ≤ modulusExp a t (vParam p a t k) := by rw [modulusExp_def]; omega
  rw [isUnit_intCast_zmod_prime_pow_iff hp hM, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  by_cases hpn : p ∣ n
  · have hlt := pow_mul_pred_lt_of_pow_dvd hp hk_pos hk_dvd
    have he1 : 0 < (k + p ^ a * (p - 1)) * p ^ t := Nat.mul_pos (by omega) (pow_pos hp.pos t)
    have he2 : 0 < (k - p ^ a * (p - 1)) * p ^ t := Nat.mul_pos (by omega) (pow_pos hp.pos t)
    have hn0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hpn
    simp [goodmanPoly_eval, hn0, zero_pow he1.ne', zero_pow he2.ne', hpn]
  · simp only [hpn, not_false_eq_true, iff_true]
    rw [goodmanPoly_eval_zmod_prime hp hk_pos hk_dvd hpn]
    have h2 : (2 : ZMod p) ≠ 0 := fun h0 ↦
      not_dvd_two_int hp hp_odd ((ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp (by simpa using h0))
    have hn0 : (n : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
    exact mul_ne_zero h2 (pow_ne_zero _ hn0)

private lemma residueMultiset_map_val_eq_filter {p a t k : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k) :
    (residueMultiset p a t k).map Units.val =
      ((Finset.Icc 1 (p ^ (a + 1))).filter (fun n ↦ ¬ p ∣ n)).val.map fun (n : ℕ) ↦
        (((goodmanPoly p a t k).eval (n : ℤ) : ℤ) :
          ZMod (p ^ modulusExp a t (vParam p a t k))) := by
  classical
  rw [residueMultiset_def]
  exact filterMap_units_map_val (Finset.Icc 1 (p ^ (a + 1))).val _
    (fun n ↦ ¬ p ∣ n) (isUnit_goodmanPoly_eval_iff hp hp_odd hk_pos hk_dvd)

/-- Decomposition of $\mathfrak{S}$ into the sum of coset residue multisets $\mathfrak{S}_x$
over $x \in \{1, \dots, p - 1\}$. -/
theorem residueMultiset_map_val_eq_sum {p a t k : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k) :
    (residueMultiset p a t k).map Units.val =
      ∑ x ∈ Finset.Icc 1 (p - 1), cosetResidueMultiset p a t k x := by
  classical
  have hpart : ((Finset.Icc 1 (p ^ (a + 1))).filter (fun n ↦ ¬ p ∣ n)).val =
      ∑ x ∈ Finset.Icc 1 (p - 1),
        ((Finset.Icc 1 (p ^ (a + 1))).filter (fun n ↦ n ≡ x [MOD p])).val := by
    refine finset_val_partition (Finset.Icc 1 (p - 1))
      (fun x ↦ (Finset.Icc 1 (p ^ (a + 1))).filter (fun n ↦ n ≡ x [MOD p])) ?_ _ ?_
    · intro x hx y hy hxy
      rw [Finset.disjoint_left]; intro n hnx hny
      rw [Finset.mem_filter] at hnx hny; rw [Finset.mem_Icc] at hx hy
      exact hxy (Nat.ModEq.eq_of_lt_of_lt (hnx.2.symm.trans hny.2) (by omega) (by omega))
    · intro n; rw [Finset.mem_filter, Finset.mem_Icc]; constructor
      · rintro ⟨⟨hn1, hn_le⟩, hnp⟩
        refine ⟨n % p, Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 ↦
          hnp (Nat.dvd_of_mod_eq_zero h0), by have := Nat.mod_lt n hp.pos; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hn_le⟩, (Nat.mod_modEq n p).symm⟩⟩
      · rintro ⟨x, hx, hn⟩; rw [Finset.mem_Icc] at hx; rw [Finset.mem_filter] at hn
        exact ⟨Finset.mem_Icc.mp hn.1,
          fun hpn ↦ by have := Nat.le_of_dvd hx.1 ((hn.2.dvd_iff dvd_rfl).mp hpn); omega⟩
  rw [residueMultiset_map_val_eq_filter hp hp_odd hk_pos hk_dvd, hpart, multiset_map_sum]
  exact Finset.sum_congr rfl fun x _ ↦ (cosetResidueMultiset_def p a t k x).symm

/-- Cardinality of the invertible residue multiset: $|\mathfrak{S}| = p^a (p - 1)$. -/
theorem residueMultiset_card {p a t k : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k) :
    (residueMultiset p a t k).card = p ^ a * (p - 1) := by
  classical
  rw [← Multiset.card_map Units.val, residueMultiset_map_val_eq_filter hp hp_odd hk_pos hk_dvd,
    Multiset.card_map, Finset.card_val]
  set S := Finset.Icc 1 (p ^ (a + 1))
  have hsum := Finset.card_filter_add_card_filter_not (s := S) (p := fun n ↦ p ∣ n)
  have hS_card : S.card = p ^ (a + 1) := by dsimp only [S]; rw [Nat.card_Icc]; omega
  have hdvd_card : (S.filter (fun n ↦ p ∣ n)).card = p ^ a := by
    have hpa : (Finset.Icc 1 (p ^ a)).card = p ^ a := by rw [Nat.card_Icc]; omega
    rw [← hpa]
    refine (Finset.card_bij (fun m _ ↦ p * m) ?_ ?_ ?_).symm
    · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨Nat.mul_pos hp.pos hm.1, ?_⟩, dvd_mul_right p m⟩
      calc p * m ≤ p * p ^ a := Nat.mul_le_mul_left p hm.2
        _ = p ^ (a + 1) := by rw [pow_succ']
    · exact fun _ _ _ _ h ↦ mul_left_cancel₀ hp.ne_zero h
    · rintro n hn; rw [Finset.mem_filter, Finset.mem_Icc] at hn
      obtain ⟨⟨hn1, hn_le⟩, ⟨m, rfl⟩⟩ := hn
      rw [pow_succ'] at hn_le
      exact ⟨m, Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hn1,
        Nat.le_of_mul_le_mul_left hn_le hp.pos⟩, rfl⟩
  have hsub : p ^ (a + 1) = p ^ a * (p - 1) + p ^ a := by rw [pow_succ]; zify [hp.pos]; ring
  omega

/-- If $T \subseteq \mathbb{Z}/p^m\mathbb{Z}$ is $j$-balanced ($j \le m$), then $p^j \mid |T|$. -/
theorem isJBalanced_card_dvd {p m j : ℕ} (hp : p.Prime) (hj : j ≤ m)
    {T : Multiset (ZMod (p ^ m))} (hT : IsJBalanced p m j T) :
    p ^ j ∣ T.card := by
  classical
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have : NeZero (p ^ (m - j)) := ⟨pow_ne_zero (m - j) hp.ne_zero⟩
  set π := ZMod.castHom (pow_dvd_pow p (Nat.sub_le m j)) (ZMod (p ^ (m - j)))
  have hpi_val : ∀ y : ZMod (p ^ (m - j)), π (y.val : ZMod (p ^ m)) = y := fun y ↦ by
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hfib_card : ∀ y : ZMod (p ^ (m - j)),
      (Finset.univ.filter fun s : ZMod (p ^ m) ↦ π s = y).card =
        (Finset.univ.filter fun z : ZMod (p ^ m) ↦ π z = 0).card := fun y ↦
    Finset.card_bij (fun s _ ↦ s - (y.val : ZMod (p ^ m)))
      (fun s hs ↦ by
        rw [Finset.mem_filter] at hs ⊢
        exact ⟨Finset.mem_univ _, by rw [map_sub, hs.2, hpi_val, sub_self]⟩)
      (fun _ _ _ _ h ↦ sub_left_inj.mp h)
      (fun z hz ↦ by
        rw [Finset.mem_filter] at hz
        exact ⟨(y.val : ZMod (p ^ m)) + z,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [map_add, hpi_val, hz.2, add_zero]⟩,
          add_sub_cancel_left _ _⟩)
  set c := (Finset.univ.filter fun z : ZMod (p ^ m) ↦ π z = 0).card
  have hc_eq : c = p ^ j := by
    have hsum1 := Finset.sum_fiberwise (Finset.univ : Finset (ZMod (p ^ m))) π (fun _ ↦ 1)
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, mul_one,
      hfib_card] at hsum1
    have hpow : p ^ m = p ^ (m - j) * p ^ j := by rw [← pow_add, Nat.sub_add_cancel hj]
    exact mul_left_cancel₀ (pow_ne_zero (m - j) hp.ne_zero) (hsum1.trans hpow)
  have hcard : T.card = ∑ s : ZMod (p ^ m), T.count s := by
    rw [← Multiset.toFinset_sum_count_eq T]
    exact Finset.sum_subset (Finset.subset_univ _) fun _ _ h ↦
      Multiset.count_eq_zero.mpr (by simpa using h)
  rw [hcard, ← Finset.sum_fiberwise (Finset.univ : Finset (ZMod (p ^ m))) π T.count]
  rw [isJBalanced_iff] at hT
  have hterm : ∀ y : ZMod (p ^ (m - j)),
      (∑ s ∈ Finset.univ.filter (fun s ↦ π s = y), T.count s) =
        p ^ j * T.count (y.val : ZMod (p ^ m)) := fun y ↦ by
    have hconst : ∀ s ∈ Finset.univ.filter (fun s ↦ π s = y),
        T.count s = T.count (y.val : ZMod (p ^ m)) := fun s hs ↦ by
      rw [Finset.mem_filter] at hs
      exact hT.2 (y.val : ZMod (p ^ m)) s (hs.2.trans (hpi_val y).symm)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hfib_card, hc_eq, smul_eq_mul]
  simp_rw [hterm, ← Finset.mul_sum]
  exact dvd_mul_right _ _

/-- The multiset $\mathfrak{S}$ is never $(a + 1)$-balanced. -/
theorem residueMultiset_not_isJBalanced_succ {p a t k : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k) :
    ¬ IsJBalanced p (modulusExp a t (vParam p a t k)) (a + 1)
        ((residueMultiset p a t k).map Units.val) := by
  intro hbal
  have hdvd := isJBalanced_card_dvd hp (by rw [modulusExp_def]; omega) hbal
  rw [Multiset.card_map, residueMultiset_card hp hp_odd hk_pos hk_dvd, pow_succ] at hdvd
  have hpdvd : p ∣ p - 1 := (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos a)).mp hdvd
  have hp2 := hp.two_le
  have := Nat.le_of_dvd (by omega) hpdvd
  omega

/-! ### Case 1: $v < t$ ($a$-Balancedness of $\mathfrak{S}_x$ and $\mathfrak{S}$) -/

private def stepExp (a : ℕ) : ℕ → ℕ
  | 0 => a + 1
  | n + 1 => (stepExp a n + 1) / 2

private lemma stepExp_pos (a n : ℕ) : 1 ≤ stepExp a n := by
  induction n with
  | zero => simp [stepExp]
  | succ n ih => simp [stepExp]; omega

private lemma stepExp_le (a n : ℕ) : stepExp a n ≤ a + 1 := by
  induction n with
  | zero => simp [stepExp]
  | succ n ih => simp [stepExp]; omega

private lemma stepExp_le_two_mul_succ (a n : ℕ) : stepExp a n ≤ 2 * stepExp a (n + 1) := by
  simp [stepExp]; omega

private lemma stepExp_self (a : ℕ) : stepExp a a = 1 := by
  have hbound : ∀ n : ℕ, stepExp a n ≤ max 1 (a + 1 - n) := fun n ↦ by
    induction n with
    | zero => simp [stepExp]
    | succ n ih => simp only [stepExp]; omega
  have h1 := stepExp_pos a a; have h2 := hbound a; omega

private lemma exists_unique_coset_lift_of_lt {p a t k x : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (ha : 1 ≤ a) (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k) (hvt : vParam p a t k < t)
    (hx : ¬ p ∣ x) (u : ZMod (p ^ modulusExp a t (vParam p a t k)))
    (hu : ZMod.castHom (pow_dvd_pow p (Nat.sub_le (modulusExp a t (vParam p a t k)) a))
        (ZMod (p ^ (modulusExp a t (vParam p a t k) - a))) u =
      (((goodmanPoly p a t k).eval (((x - 1) % p + 1 : ℕ) : ℤ) : ℤ) :
        ZMod (p ^ (modulusExp a t (vParam p a t k) - a)))) :
    ∀ d : ℕ, d ≤ a → ∀ r : ℕ, r + d = a →
      ∃! s ∈ Finset.Icc 1 (p ^ stepExp a r),
        s ≡ x [MOD p] ∧
        (((goodmanPoly p a t k).eval (s : ℤ) : ℤ) :
          ZMod (p ^ (2 * a + t + vParam p a t k + stepExp a r + 1))) =
        ZMod.castHom
          (pow_dvd_pow p (by
            rw [modulusExp_def]; have := stepExp_le a r
            omega : 2 * a + t + vParam p a t k + stepExp a r + 1 ≤
              modulusExp a t (vParam p a t k)))
          (ZMod (p ^ (2 * a + t + vParam p a t k + stepExp a r + 1))) u := by
  have : Fact p.Prime := ⟨hp⟩
  let v := vParam p a t k
  let M := modulusExp a t v
  have hM_def : M = 3 * a + t + v + 2 := modulusExp_def a t v
  have hx_pos : 1 ≤ x := Nat.pos_of_ne_zero fun h0 ↦ hx (h0 ▸ dvd_zero p)
  set x₀ : ℕ := (x - 1) % p + 1
  have hx₀_mod : x₀ ≡ x [MOD p] := pred_mod_add_one_modEq_of_dvd dvd_rfl hx_pos
  have hM_sub : M - a = 2 * a + t + v + 2 := by omega
  intro d
  induction d with
  | zero =>
    intro _ r hr; have hra : r = a := by omega
    rw [hra]
    have hstep_a : stepExp a a = 1 := stepExp_self a
    have hx₀_mem : x₀ ∈ Finset.Icc 1 (p ^ stepExp a a) := by
      rw [hstep_a, pow_one]; exact Finset.mem_Icc.mpr ⟨by omega, Nat.mod_lt _ hp.pos⟩
    have hE_le : 2 * a + t + vParam p a t k + stepExp a a + 1 ≤ M - a := by rw [hstep_a]; omega
    have hu' := congrArg (ZMod.castHom (pow_dvd_pow p hE_le)
      (ZMod (p ^ (2 * a + t + vParam p a t k + stepExp a a + 1)))) hu
    rw [zmod_castHom_comp hE_le (Nat.sub_le M a), zmod_castHom_intCast hE_le] at hu'
    refine ⟨x₀, ⟨hx₀_mem, hx₀_mod, hu'.symm⟩, ?_⟩
    rintro s ⟨hs_mem, hs_mod, _⟩
    exact icc_eq_of_modEq (pow_pos hp.pos _) hs_mem hx₀_mem
      (by rw [hstep_a, pow_one]; exact hs_mod.trans hx₀_mod.symm)
  | succ d ih =>
    intro hda r hr
    obtain ⟨s₁, ⟨hs₁_mem, hs₁_mod, hs₁_eq⟩, hs₁_uniq⟩ := ih (by omega) (r + 1) (by omega)
    rw [Finset.mem_Icc] at hs₁_mem
    let m' := stepExp a (r + 1); let m := stepExp a r
    let E' := 2 * a + t + v + m' + 1; let E := 2 * a + t + v + m + 1
    have hm'_pos : 1 ≤ m' := stepExp_pos a (r + 1)
    have hm'_ne : m' ≠ 0 := by omega
    have hm_le : m ≤ a + 1 := stepExp_le a r
    have hm'_le_m : m' ≤ m := by dsimp only [m, m']; simp [stepExp]; omega
    have hm_le_2m' : m ≤ 2 * m' := stepExp_le_two_mul_succ a r
    have hs₁_ndvd : ¬ (p : ℤ) ∣ (s₁ : ℤ) := by
      rw [Int.natCast_dvd]; exact fun hps ↦ hx ((hs₁_mod.dvd_iff dvd_rfl).mp hps)
    have hval1 := lemma4_deriv1_padicValInt_of_lt hp hp_odd hk_pos hk_dvd hvt (s₁ : ℤ) hs₁_ndvd
    have hderiv_ne : (goodmanPoly p a t k).derivative.eval (s₁ : ℤ) ≠ 0 := fun h0 ↦ by
      rw [h0, padicValInt.zero] at hval1; omega
    obtain ⟨B, hB⟩ : ((p : ℤ) ^ (2 * a + t + 1 + v)) ∣
        (goodmanPoly p a t k).derivative.eval (s₁ : ℤ) := by
      rw [← hval1]; exact padicValInt_dvd _
    have hB_ndvd : ¬ (p : ℤ) ∣ B := fun ⟨q, hq⟩ ↦ by
      have hd : ((p : ℤ) ^ (2 * a + t + 1 + v + 1)) ∣
          (goodmanPoly p a t k).derivative.eval (s₁ : ℤ) :=
        ⟨q, by rw [hB, hq, _root_.pow_succ]; ring⟩
      have hle := (padicValInt_dvd_iff (2 * a + t + 1 + v + 1) _).mp hd |>.resolve_left hderiv_ne
      omega
    have hE_le_M : E ≤ M := by dsimp only [E, M]; omega
    have hE'_le_E : E' ≤ E := by dsimp only [E', E]; omega
    have hE'_le_M : E' ≤ M := le_trans hE'_le_E hE_le_M
    let uE := ZMod.castHom (pow_dvd_pow p hE_le_M) (ZMod (p ^ E)) u
    let u_Z : ℤ := (uE.val : ℤ)
    have hu_cast : (u_Z : ZMod (p ^ E)) = uE := by
      dsimp only [u_Z]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have hdiff_E' : ((p : ℤ) ^ E') ∣ u_Z - (goodmanPoly p a t k).eval (s₁ : ℤ) := by
      rw [← intCast_zmod_eq_iff_pow_dvd]
      have hu_E' : (u_Z : ZMod (p ^ E')) =
          ZMod.castHom (pow_dvd_pow p hE'_le_M) (ZMod (p ^ E')) u := by
        rw [← zmod_castHom_intCast hE'_le_E, hu_cast]
        exact zmod_castHom_comp hE'_le_E hE_le_M u
      rw [hu_E']; exact hs₁_eq.symm
    obtain ⟨A, hA⟩ := hdiff_E'
    have htay : ∀ y : ℤ, ((p : ℤ) ^ E) ∣
        (goodmanPoly p a t k).eval ((s₁ : ℤ) + (p : ℤ) ^ m' * y) -
          ((goodmanPoly p a t k).eval (s₁ : ℤ) +
            (goodmanPoly p a t k).derivative.eval (s₁ : ℤ) * ((p : ℤ) ^ m' * y)) := fun y ↦
      dvd_trans (pow_dvd_pow (p : ℤ) (by dsimp only [E]; omega : E ≤ 2 * a + t + v + 2 * m' + 1))
        (corollary3_taylor_of_lt hp hp_odd hk_pos hk_dvd hm'_pos hvt (s₁ : ℤ) y hs₁_ndvd)
    have hE_split : E = E' + (m - m') := by dsimp only [E, E']; omega
    have hpE'_ne : ((p : ℤ) ^ E') ≠ 0 := pow_ne_zero E' (Int.natCast_ne_zero.mpr hp.ne_zero)
    set K := m - m'
    have : NeZero (p ^ K) := ⟨pow_ne_zero K hp.ne_zero⟩
    have hB_unit : IsUnit (B : ZMod (p ^ K)) := by
      rcases eq_or_ne K 0 with hK0 | hK0
      · rw [hK0, pow_zero, Subsingleton.elim (B : ZMod 1) 1]; exact isUnit_one
      · exact (isUnit_intCast_zmod_prime_pow_iff hp (Nat.pos_of_ne_zero hK0) B).mpr hB_ndvd
    set y₀_mod : ZMod (p ^ K) := hB_unit.unit⁻¹ * (A : ZMod (p ^ K))
    set y₀ : ℕ := y₀_mod.val
    have hiff_sol : ∀ y : ℤ,
        (((goodmanPoly p a t k).eval ((s₁ : ℤ) + (p : ℤ) ^ m' * y) : ℤ) : ZMod (p ^ E)) = uE ↔
          (B : ZMod (p ^ K)) * (y : ZMod (p ^ K)) = (A : ZMod (p ^ K)) := fun y ↦ by
      rw [← hu_cast, intCast_zmod_eq_iff_pow_dvd]
      have hlin : (goodmanPoly p a t k).eval (s₁ : ℤ) +
            (goodmanPoly p a t k).derivative.eval (s₁ : ℤ) * ((p : ℤ) ^ m' * y) - u_Z =
          (p : ℤ) ^ E' * (B * y - A) := by
        rw [hB, show u_Z = (goodmanPoly p a t k).eval (s₁ : ℤ) + (p : ℤ) ^ E' * A by linarith,
          show E' = (2 * a + t + 1 + v) + m' by dsimp only [E']; omega, pow_add]; ring
      have hrew : (goodmanPoly p a t k).eval ((s₁ : ℤ) + (p : ℤ) ^ m' * y) - u_Z =
          ((goodmanPoly p a t k).eval ((s₁ : ℤ) + (p : ℤ) ^ m' * y) -
            ((goodmanPoly p a t k).eval (s₁ : ℤ) +
              (goodmanPoly p a t k).derivative.eval (s₁ : ℤ) * ((p : ℤ) ^ m' * y))) +
          (p : ℤ) ^ E' * (B * y - A) := by rw [← hlin]; ring
      have htay' := htay y
      rw [hE_split, pow_add] at htay'
      have hdvd_iff : ((p : ℤ) ^ E) ∣
          (goodmanPoly p a t k).eval ((s₁ : ℤ) + (p : ℤ) ^ m' * y) - u_Z ↔
            ((p : ℤ) ^ K) ∣ B * y - A := by
        rw [hrew, hE_split, pow_add]
        exact ⟨fun h ↦ (mul_dvd_mul_iff_left hpE'_ne).mp
          (by simpa [add_sub_cancel_left] using _root_.dvd_sub h htay'),
          fun h ↦ dvd_add htay' (mul_dvd_mul_left _ h)⟩
      rw [hdvd_iff, ← intCast_zmod_eq_iff_pow_dvd, Int.cast_mul]
    set s₀ : ℕ := s₁ + p ^ m' * y₀
    have hp_m : p ^ m = p ^ m' * p ^ K := by
      rw [← pow_add, show m' + K = m by dsimp only [K]; omega]
    have hs₀_mem : s₀ ∈ Finset.Icc 1 (p ^ m) := by
      rw [hp_m]
      exact add_mul_mem_icc (pow_pos hp.pos K) (Finset.mem_Icc.mpr hs₁_mem) (ZMod.val_lt y₀_mod)
    have hs₀_mod : s₀ ≡ x [MOD p] :=
      (Nat.ModEq.of_dvd (dvd_pow_self p hm'_ne) (add_mul_pow_modEq le_rfl)).trans hs₁_mod
    have hs₀_eq : (((goodmanPoly p a t k).eval (s₀ : ℤ) : ℤ) : ZMod (p ^ E)) = uE := by
      have hcast : (s₀ : ℤ) = (s₁ : ℤ) + (p : ℤ) ^ m' * (y₀ : ℤ) := by
        dsimp only [s₀]; push_cast; rfl
      rw [hcast, hiff_sol]
      simp only [Int.cast_natCast, y₀, y₀_mod, ZMod.natCast_zmod_val, ← mul_assoc,
        hB_unit.mul_val_inv, one_mul]
    refine ⟨s₀, ⟨hs₀_mem, hs₀_mod, hs₀_eq⟩, ?_⟩
    rintro w ⟨hw_mem, hw_mod, hw_eq⟩
    rw [hp_m] at hw_mem
    obtain ⟨hw'_mem, hy_lt, hw_eq_decomp⟩ := icc_decomp_div_mod (pow_pos hp.pos m') hw_mem
    set w' := (w - 1) % p ^ m' + 1; set y := (w - 1) / p ^ m'
    have hw'_mod : w' ≡ x [MOD p] := by
      have hw1 : 1 ≤ w := (Finset.mem_Icc.mp hw_mem).1
      exact (pred_mod_add_one_modEq_of_dvd (dvd_pow_self p hm'_ne) hw1).trans hw_mod
    have hw'_ndvd : ¬ (p : ℤ) ∣ (w' : ℤ) := by
      rw [Int.natCast_dvd]; exact fun hpw ↦ hx ((hw'_mod.dvd_iff dvd_rfl).mp hpw)
    have hw'_eq_u : (((goodmanPoly p a t k).eval (w' : ℤ) : ℤ) : ZMod (p ^ E')) =
        ZMod.castHom (pow_dvd_pow p hE'_le_M) (ZMod (p ^ E')) u := by
      have htay_w := dvd_trans
        (pow_dvd_pow (p : ℤ) (by dsimp only [E']; omega : E' ≤ 2 * a + t + v + 2 * m' + 1))
        (corollary3_taylor_of_lt hp hp_odd hk_pos hk_dvd hm'_pos hvt (w' : ℤ) (y : ℤ) hw'_ndvd)
      have hderiv_w : ((p : ℤ) ^ E') ∣
          (goodmanPoly p a t k).derivative.eval (w' : ℤ) * ((p : ℤ) ^ m' * (y : ℤ)) := by
        rw [show E' = (2 * a + t + 1 + v) + m' by dsimp only [E']; omega, pow_add]
        exact mul_dvd_mul (lemma4_deriv1_pow_dvd hp hk_pos hk_dvd (w' : ℤ) hw'_ndvd)
          (dvd_mul_right _ _)
      have hdiff_w : (((goodmanPoly p a t k).eval (w : ℤ) : ℤ) : ZMod (p ^ E')) =
          (((goodmanPoly p a t k).eval (w' : ℤ) : ℤ) : ZMod (p ^ E')) := by
        rw [intCast_zmod_eq_iff_pow_dvd, show (w : ℤ) = (w' : ℤ) + (p : ℤ) ^ m' * (y : ℤ) by
          exact_mod_cast hw_eq_decomp]
        have hsum := dvd_add htay_w hderiv_w
        rwa [show (goodmanPoly p a t k).eval ((w' : ℤ) + (p : ℤ) ^ m' * (y : ℤ)) -
            ((goodmanPoly p a t k).eval (w' : ℤ) +
              (goodmanPoly p a t k).derivative.eval (w' : ℤ) * ((p : ℤ) ^ m' * (y : ℤ))) +
            (goodmanPoly p a t k).derivative.eval (w' : ℤ) * ((p : ℤ) ^ m' * (y : ℤ)) =
            (goodmanPoly p a t k).eval ((w' : ℤ) + (p : ℤ) ^ m' * (y : ℤ)) -
              (goodmanPoly p a t k).eval (w' : ℤ) by ring] at hsum
      have hw_proj := congrArg (ZMod.castHom (pow_dvd_pow p hE'_le_E) (ZMod (p ^ E'))) hw_eq
      rw [zmod_castHom_intCast hE'_le_E, zmod_castHom_comp hE'_le_E hE_le_M] at hw_proj
      exact hdiff_w.symm.trans hw_proj
    have hw'_eq : w' = s₁ := hs₁_uniq w' ⟨hw'_mem, hw'_mod, hw'_eq_u⟩
    have hw_cast2 : (w : ℤ) = (s₁ : ℤ) + (p : ℤ) ^ m' * (y : ℤ) := by
      rw [← hw'_eq]; exact_mod_cast hw_eq_decomp
    have hy_sol := (hiff_sol (y : ℤ)).mp (hw_cast2 ▸ hw_eq)
    have hy_mod_eq : (y : ZMod (p ^ K)) = y₀_mod := hB_unit.mul_left_cancel (by
      rw [show (y : ZMod (p ^ K)) = ((y : ℤ) : ZMod (p ^ K)) by simp, hy_sol]
      dsimp only [y₀_mod]; rw [← mul_assoc, hB_unit.mul_val_inv, one_mul])
    have hy_eq : y = y₀ := by
      have hv := congrArg ZMod.val hy_mod_eq; rwa [ZMod.val_natCast_of_lt hy_lt] at hv
    rw [hw_eq_decomp, hw'_eq, hy_eq]

/-- **Case 1 of Theorem 3 (Coset Balancedness)**: When $v < t$ and $a \ge 1$, every coset
residue multiset $\mathfrak{S}_x$ ($p \nmid x$) is $a$-balanced. -/
theorem cosetResidueMultiset_isJBalanced_of_lt {p a t k x : ℕ} (hp : p.Prime)
    (hp_odd : Odd p) (ha : 1 ≤ a) (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k)
    (hvt : vParam p a t k < t) (hx : ¬ p ∣ x) :
    IsJBalanced p (modulusExp a t (vParam p a t k)) a (cosetResidueMultiset p a t k x) := by
  classical
  let v := vParam p a t k; let M := modulusExp a t v
  have hM_def : M = 3 * a + t + v + 2 := modulusExp_def a t v
  have haM : a ≤ M := by dsimp only [M, v]; rw [modulusExp_def]; omega
  rw [isJBalanced_iff]; refine ⟨haM, ?_⟩
  set x₀ : ℕ := (x - 1) % p + 1
  have hx_pos : 1 ≤ x := Nat.pos_of_ne_zero fun h0 ↦ hx (h0 ▸ dvd_zero p)
  have hx₀_mod : x₀ ≡ x [MOD p] := pred_mod_add_one_modEq_of_dvd dvd_rfl hx_pos
  have hx₀_ndvd : ¬ (p : ℤ) ∣ (x₀ : ℤ) := by
    rw [Int.natCast_dvd]; exact fun hpx ↦ hx ((hx₀_mod.dvd_iff dvd_rfl).mp hpx)
  let π := ZMod.castHom (pow_dvd_pow p (Nat.sub_le M a)) (ZMod (p ^ (M - a)))
  let f := goodmanPoly p a t k
  have hM_sub : M - a = 2 * a + t + v + 2 := by omega
  have hcount : ∀ u : ZMod (p ^ M),
      (cosetResidueMultiset p a t k x).count u =
        if π u = ((f.eval (x₀ : ℤ) : ℤ) : ZMod (p ^ (M - a))) then 1 else 0 := by
    intro u; rw [cosetResidueMultiset_def, count_finset_val_map]
    split_ifs with hu
    · obtain ⟨s, hs, hs_uniq⟩ := exists_unique_coset_lift_of_lt hp hp_odd ha hk_pos hk_dvd hvt
        hx u hu a le_rfl 0 (zero_add a)
      have hE0 : 2 * a + t + vParam p a t k + stepExp a 0 + 1 = M := by
        change 2 * a + t + v + (a + 1) + 1 = M; omega
      have hs_fil : ((Finset.Icc 1 (p ^ (a + 1))).filter (fun n ↦ n ≡ x [MOD p])).filter
          (fun (n : ℕ) ↦ (((f.eval (n : ℤ) : ℤ) : ZMod (p ^ M)) = u)) = ({s} : Finset ℕ) := by
        ext n; rw [Finset.mem_singleton, Finset.mem_filter, Finset.mem_filter]; constructor
        · rintro ⟨⟨hn_mem, hn_mod⟩, hn_eq⟩
          exact hs_uniq n ⟨hn_mem, hn_mod,
            (zmod_intCast_eq_castHom_iff hE0 (f.eval (n : ℤ)) u).mpr hn_eq⟩
        · rintro rfl
          exact ⟨⟨hs.1, hs.2.1⟩, (zmod_intCast_eq_castHom_iff hE0 _ u).mp hs.2.2⟩
      rw [hs_fil, Finset.card_singleton]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro n hn heq; rw [Finset.mem_filter] at hn
      obtain ⟨y, hy⟩ : (p : ℤ) ∣ (n : ℤ) - (x₀ : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
          Int.cast_natCast, sub_eq_zero, ZMod.natCast_eq_natCast_iff]
        exact hn.2.trans hx₀_mod.symm
      have hn_eq : (n : ℤ) = (x₀ : ℤ) + (p : ℤ) ^ 1 * y := by linarith
      have htay := corollary3_taylor (t := t) (m := 1) hp hp_odd hk_pos hk_dvd le_rfl
        (x₀ : ℤ) y hx₀_ndvd
      have hderiv : ((p : ℤ) ^ (2 * a + t + v + 2)) ∣
          f.derivative.eval (x₀ : ℤ) * ((p : ℤ) ^ 1 * y) := by
        rw [show 2 * a + t + v + 2 = (2 * a + t + 1 + v) + 1 by omega, pow_add, pow_one]
        exact mul_dvd_mul (lemma4_deriv1_pow_dvd hp hk_pos hk_dvd (x₀ : ℤ) hx₀_ndvd)
          (dvd_mul_right _ _)
      have hdiff : ((f.eval (n : ℤ) : ℤ) : ZMod (p ^ (M - a))) =
          ((f.eval (x₀ : ℤ) : ℤ) : ZMod (p ^ (M - a))) := by
        rw [intCast_zmod_eq_iff_pow_dvd, hM_sub, hn_eq]
        have hsum := dvd_add htay hderiv
        dsimp only [f] at hsum ⊢
        rwa [show (goodmanPoly p a t k).eval ((x₀ : ℤ) + (p : ℤ) ^ 1 * y) -
            ((goodmanPoly p a t k).eval (x₀ : ℤ) +
              (goodmanPoly p a t k).derivative.eval (x₀ : ℤ) * ((p : ℤ) ^ 1 * y)) +
            (goodmanPoly p a t k).derivative.eval (x₀ : ℤ) * ((p : ℤ) ^ 1 * y) =
            (goodmanPoly p a t k).eval ((x₀ : ℤ) + (p : ℤ) ^ 1 * y) -
              (goodmanPoly p a t k).eval (x₀ : ℤ) by ring] at hsum
      apply hu; rw [← heq, zmod_castHom_intCast (Nat.sub_le M a)]; exact hdiff
  intro s s' hcast; rw [hcount s', hcount s, hcast]

/-- **Case 1 of Theorem 3 ($\mathfrak{S}$ is $a$-balanced)**: When $v < t$ and $a \ge 1$, the
entire invertible residue multiset $\mathfrak{S}$ is $a$-balanced. -/
theorem residueMultiset_isJBalanced_of_lt {p a t k : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (ha : 1 ≤ a) (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k)
    (hvt : vParam p a t k < t) :
    IsJBalanced p (modulusExp a t (vParam p a t k)) a
      ((residueMultiset p a t k).map Units.val) := by
  rw [residueMultiset_map_val_eq_sum hp hp_odd hk_pos hk_dvd]
  refine isJBalanced_sum (by rw [modulusExp_def]; omega) (Finset.Icc 1 (p - 1)) _ fun x hx ↦ ?_
  rw [Finset.mem_Icc] at hx
  exact cosetResidueMultiset_isJBalanced_of_lt hp hp_odd ha hk_pos hk_dvd hvt
    (fun h ↦ by have := Nat.le_of_dvd hx.1 h; omega)

/-! ### Case 2: $v = t$ and $a \ge 1$ (Failure of $1$-Balancedness) -/

private lemma polynomial_taylor_first_order (g : Polynomial ℤ) (s h : ℤ) :
    g.eval (s + h) - g.eval s =
      ∑ i ∈ Finset.range g.natDegree, (hasseDeriv (i + 1) g).eval s * h ^ (i + 1) := by
  have hdeg : (taylor s g).natDegree < g.natDegree + 1 := by rw [natDegree_taylor]; omega
  have heval := (taylor s g).eval_eq_sum_range' hdeg h
  rw [taylor_eval, add_comm h s, Finset.sum_range_succ',
    taylor_coeff_zero, pow_zero, mul_one] at heval
  have hsum : (∑ x ∈ Finset.range g.natDegree, (taylor s g).coeff (x + 1) * h ^ (x + 1)) =
      ∑ i ∈ Finset.range g.natDegree, (hasseDeriv (i + 1) g).eval s * h ^ (i + 1) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [taylor_coeff]
  linarith

private lemma polynomial_taylor_third_order (g : Polynomial ℤ) (s h : ℤ) :
    g.eval (s + h) - (g.eval s + g.derivative.eval s * h +
        (hasseDeriv 2 g).eval s * h ^ 2) =
      ∑ i ∈ Finset.range g.natDegree, (hasseDeriv (i + 3) g).eval s * h ^ (i + 3) := by
  have hdeg : (taylor s g).natDegree < g.natDegree + 3 := by rw [natDegree_taylor]; omega
  have heval := (taylor s g).eval_eq_sum_range' hdeg h
  rw [taylor_eval, add_comm h s, Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_range_succ', taylor_coeff_zero, taylor_coeff_one, taylor_coeff,
    pow_zero, mul_one, pow_one] at heval
  simp only [Nat.zero_add, Nat.reduceAdd] at heval
  have hsum : (∑ x ∈ Finset.range g.natDegree, (taylor s g).coeff (x + 3) * h ^ (x + 3)) =
      ∑ i ∈ Finset.range g.natDegree, (hasseDeriv (i + 3) g).eval s * h ^ (i + 3) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [taylor_coeff]
  linarith

private lemma pow_dvd_hasseDeriv_mul_pow {p m n A C : ℕ} (hp : p.Prime)
    (g : Polynomial ℤ) (s x : ℤ)
    (hderiv : ((p : ℤ) ^ A) ∣ (Polynomial.derivative^[n] g).eval s)
    (hv_le : padicValNat p (n !) ≤ m * n) (hC : C ≤ A + (m * n - padicValNat p (n !))) :
    ((p : ℤ) ^ C) ∣ (hasseDeriv n g).eval s * ((p : ℤ) ^ m * x) ^ n := by
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p (n !)
  have hv_dvd : p ^ v ∣ n ! := by
    dsimp only [v]; rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd p (n !)
  set q : ℕ := (n !) / p ^ v
  have hq_cop : q.Coprime p := by
    dsimp only [v, q]; rw [Nat.padicValNat_def, ← Nat.factorization_def (n !) hp]
    exact (Nat.coprime_ordCompl hp (Nat.factorial_ne_zero n)).symm
  have hhasse : (n ! : ℤ) * (hasseDeriv n g).eval s = (Polynomial.derivative^[n] g).eval s := by
    simpa [smul_eq_mul] using
      congrArg (eval s) (congrFun (factorial_smul_hasseDeriv (R := ℤ) n) g)
  have hmul_eq : (q : ℤ) * ((hasseDeriv n g).eval s * ((p : ℤ) ^ m * x) ^ n) =
      (Polynomial.derivative^[n] g).eval s * (p : ℤ) ^ (m * n - v) * x ^ n := by
    have hfact_z : (n ! : ℤ) = (p : ℤ) ^ v * (q : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' hv_dvd).symm
    have hpow_mn : (p : ℤ) ^ (m * n) = (p : ℤ) ^ v * (p : ℤ) ^ (m * n - v) := by
      rw [← pow_add, Nat.add_sub_of_le hv_le]
    rw [mul_pow, ← pow_mul, hpow_mn]
    calc (q : ℤ) * ((hasseDeriv n g).eval s * ((p : ℤ) ^ v * (p : ℤ) ^ (m * n - v) * x ^ n))
        = ((p : ℤ) ^ v * (q : ℤ) * (hasseDeriv n g).eval s) * (p : ℤ) ^ (m * n - v) * x ^ n := by
            ring
      _ = (Polynomial.derivative^[n] g).eval s * (p : ℤ) ^ (m * n - v) * x ^ n := by
            rw [← hfact_z, hhasse]
  have hdvd_prod : ((p : ℤ) ^ C) ∣
      (q : ℤ) * ((hasseDeriv n g).eval s * ((p : ℤ) ^ m * x) ^ n) := by
    rw [hmul_eq]
    exact dvd_trans (pow_dvd_pow (p : ℤ) hC)
      (dvd_mul_of_dvd_left (by rw [pow_add]; exact mul_dvd_mul hderiv dvd_rfl) _)
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hnq : ¬ (p : ℤ) ∣ (q : ℤ) := by
    rw [Int.natCast_dvd]; exact hp.coprime_iff_not_dvd.mp hq_cop.symm
  exact (hp_int.coprime_iff_not_dvd.mpr hnq).pow_left.dvd_of_dvd_mul_left hdvd_prod

private lemma deriv_goodmanPoly_modEq_of_modEq {p a t k m : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k) (hvt : vParam p a t k = t)
    (hm : 1 ≤ m) {u₁ u₂ : ℤ} (hu₁ : ¬ (p : ℤ) ∣ u₁) (hmod : ((p : ℤ) ^ m) ∣ u₂ - u₁) :
    ((p : ℤ) ^ (2 * a + 2 * t + m)) ∣
      (goodmanPoly p a t k).derivative.eval u₂ - (goodmanPoly p a t k).derivative.eval u₁ := by
  obtain ⟨x, hx⟩ := hmod
  rw [show u₂ = u₁ + (p : ℤ) ^ m * x by linarith, polynomial_taylor_first_order]
  refine Finset.dvd_sum fun i _ ↦ ?_
  set n : ℕ := i + 1
  have hderiv : ((p : ℤ) ^ (2 * a + 2 * t)) ∣
      (Polynomial.derivative^[n] (goodmanPoly p a t k).derivative).eval u₁ := by
    rw [← Function.iterate_succ_apply]
    have h := lemma4_deriv_pow_dvd (t := t) hp hp_odd hk_pos hk_dvd (by omega : 1 ≤ n + 1) u₁ hu₁
    rwa [hvt, show 2 * a + t + t = 2 * a + 2 * t by omega] at h
  have hv_lt := two_mul_padicValNat_factorial_add_one_le hp hp_odd (by omega : 1 ≤ n)
  have hmn : m + (n - 1) ≤ m * n := by
    have h2 : 1 * (n - 1) ≤ m * (n - 1) := Nat.mul_le_mul_right (n - 1) hm
    nlinarith [show n = (n - 1) + 1 by omega]
  exact pow_dvd_hasseDeriv_mul_pow hp (goodmanPoly p a t k).derivative u₁ x hderiv
    (le_trans (by omega) (Nat.le_mul_of_pos_left n hm)) (by omega)

private lemma deriv_goodmanPoly_pos {p a t k u : ℕ} (hp : p.Prime)
    (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k) (hu : 1 ≤ u) :
    0 < (goodmanPoly p a t k).derivative.eval (u : ℤ) := by
  have hderiv : (goodmanPoly p a t k).derivative.eval (u : ℤ) =
      (Polynomial.derivative^[1] (goodmanPoly p a t k)).eval (u : ℤ) := rfl
  rw [hderiv, goodmanPoly_iterate_derivative_eval, Nat.descFactorial_one, Nat.descFactorial_one]
  have hDk := pow_mul_pred_lt_of_pow_dvd hp hk_pos hk_dvd
  have he₁ : 1 ≤ (k + p ^ a * (p - 1)) * p ^ t := Nat.mul_pos (by omega) (pow_pos hp.pos t)
  have he₂ : 1 ≤ (k - p ^ a * (p - 1)) * p ^ t := Nat.mul_pos (by omega) (pow_pos hp.pos t)
  have hu_pos : (0 : ℤ) < (u : ℤ) := by exact_mod_cast hu
  positivity

private lemma zmod_castHom_prime_pow_sub_one {p M : ℕ} :
    ZMod.castHom (pow_dvd_pow p (Nat.sub_le M 1)) (ZMod (p ^ (M - 1)))
      ((p : ZMod (p ^ M)) ^ (M - 1)) = 0 := by
  rw [map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self]

private lemma prime_pow_sub_one_mul_eq_zero_iff {p M : ℕ} (hp : p.Prime) (hM : 1 ≤ M) (z : ℤ) :
    (p : ZMod (p ^ M)) ^ (M - 1) * (z : ZMod (p ^ M)) = 0 ↔ (z : ZMod p) = 0 := by
  have hcast : (p : ZMod (p ^ M)) ^ (M - 1) * (z : ZMod (p ^ M)) =
      (((p : ℤ) ^ (M - 1) * z : ℤ) : ZMod (p ^ M)) := by push_cast; rfl
  rw [hcast, ← Nat.cast_pow, ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hM_eq : ((p ^ M : ℕ) : ℤ) = (p : ℤ) ^ (M - 1) * (p : ℤ) := by
    push_cast; rw [← _root_.pow_succ, Nat.sub_add_cancel hM]
  rw [hM_eq]
  exact mul_dvd_mul_iff_left (pow_ne_zero (M - 1) (Int.natCast_ne_zero.mpr hp.ne_zero))

private lemma fiber_isJBalanced_of_lt {p a t k x u : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (ha : 1 ≤ a) (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k) (hvt : vParam p a t k = t)
    (hx : ¬ p ∣ x)
    (hu_mem : u ∈ (Finset.Icc 1 (p ^ (a / 2 + 1))).filter (fun n ↦ n ≡ x [MOD p]))
    (hu_ndvd : ¬ ((p : ℤ) ^ (2 * a + 2 * t + (a / 2 + 1))) ∣
      (goodmanPoly p a t k).derivative.eval (u : ℤ)) :
    IsJBalanced p (modulusExp a t (vParam p a t k)) 1
      (((Finset.Icc 1 (p ^ (a + 1))).filter (fun n ↦ n ≡ u [MOD p ^ (a / 2 + 1)])).val.map
        fun (n : ℕ) ↦ (((goodmanPoly p a t k).eval (n : ℤ) : ℤ) :
          ZMod (p ^ modulusExp a t (vParam p a t k)))) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let v := vParam p a t k; let M := modulusExp a t v
  have hM_def : M = 3 * a + 2 * t + 2 := by dsimp only [M, v]; rw [modulusExp_def, hvt]; omega
  let m := a / 2 + 1
  have hm1 : 1 ≤ m := by omega
  rw [Finset.mem_filter, Finset.mem_Icc] at hu_mem
  have hu_px : ¬ (p : ℤ) ∣ (u : ℤ) := by
    rw [Int.natCast_dvd]; exact fun hpu ↦ hx ((hu_mem.2.dvd_iff dvd_rfl).mp hpu)
  have hderiv_pos := deriv_goodmanPoly_pos (t := t) hp hk_pos hk_dvd hu_mem.1.1
  have hderiv_dvd' : ((p : ℤ) ^ (2 * a + 2 * t + 1)) ∣
      (goodmanPoly p a t k).derivative.eval (u : ℤ) := by
    have h := lemma4_deriv1_pow_dvd (t := t) hp hk_pos hk_dvd (u : ℤ) hu_px
    rwa [hvt, show 2 * a + t + 1 + t = 2 * a + 2 * t + 1 by omega] at h
  set v_u := padicValInt p ((goodmanPoly p a t k).derivative.eval (u : ℤ))
  have hv_u_ge : 2 * a + 2 * t + 1 ≤ v_u :=
    (padicValInt_dvd_iff _ _).mp hderiv_dvd' |>.resolve_left hderiv_pos.ne'
  have hv_u_lt : v_u < 2 * a + 2 * t + m := by
    by_contra hge
    exact hu_ndvd ((padicValInt_dvd_iff _ _).mpr (Or.inr (by omega)))
  set w := v_u - (2 * a + 2 * t + 1); set k₀ := a - w
  have hk₀_ge_m : m ≤ k₀ := by omega
  have hkw : k₀ + (w + 1) = a + 1 := by omega
  let F_u := (Finset.Icc 1 (p ^ (a + 1))).filter (fun n ↦ n ≡ u [MOD p ^ m])
  let Z_u := (Finset.Icc 1 (p ^ k₀)).filter (fun z ↦ z ≡ u [MOD p ^ m])
  let f := goodmanPoly p a t k
  let f_M : ℕ → ZMod (p ^ M) := fun n ↦ ((f.eval (n : ℤ) : ℤ) : ZMod (p ^ M))
  let fib : ℕ → Finset ℕ := fun z ↦ (Finset.range (p ^ (w + 1))).image (fun y ↦ z + p ^ k₀ * y)
  have hP_pos : 0 < p ^ k₀ := pow_pos hp.pos k₀
  have hpow_a1 : p ^ (a + 1) = p ^ k₀ * p ^ (w + 1) := by rw [← pow_add, hkw]
  have hpart : F_u.val = ∑ z ∈ Z_u, (fib z).val := by
    refine finset_val_partition Z_u fib ?_ F_u ?_
    · intro z₁ hz₁ z₂ hz₂ hne; rw [Finset.disjoint_left]; intro n hn₁ hn₂
      rw [Finset.mem_image] at hn₁ hn₂; obtain ⟨y₁, _, rfl⟩ := hn₁; obtain ⟨y₂, _, heq⟩ := hn₂
      rw [Finset.mem_filter] at hz₁ hz₂
      have hmod : z₁ ≡ z₂ [MOD p ^ k₀] := by
        rw [Nat.modEq_iff_dvd]; refine ⟨(y₁ : ℤ) - (y₂ : ℤ), ?_⟩
        have h1 : (z₁ : ℤ) + (p : ℤ) ^ k₀ * (y₁ : ℤ) =
            (z₂ : ℤ) + (p : ℤ) ^ k₀ * (y₂ : ℤ) := by exact_mod_cast heq.symm
        push_cast; linarith
      exact hne (icc_eq_of_modEq hP_pos hz₁.1 hz₂.1 hmod)
    · intro n; rw [Finset.mem_filter]; constructor
      · rintro ⟨hn_icc, hn_mod⟩; rw [hpow_a1] at hn_icc
        obtain ⟨hz_mem, hy_lt, hn_eq⟩ := icc_decomp_div_mod hP_pos hn_icc
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn_icc).1
        have hz_mod := (pred_mod_add_one_modEq_of_dvd (pow_dvd_pow p hk₀_ge_m) hn1).trans hn_mod
        exact ⟨_, Finset.mem_filter.mpr ⟨hz_mem, hz_mod⟩,
          Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr hy_lt, hn_eq.symm⟩⟩
      · rintro ⟨z, hz, hn⟩; rw [Finset.mem_filter] at hz; rw [Finset.mem_image] at hn
        obtain ⟨y, hy_lt, rfl⟩ := hn; rw [Finset.mem_range] at hy_lt
        exact ⟨hpow_a1 ▸ add_mul_mem_icc (pow_pos hp.pos (w + 1)) hz.1 hy_lt,
          (add_mul_pow_modEq hk₀_ge_m).trans hz.2⟩
  have hfib_val : ∀ z : ℕ, (fib z).val =
      (Finset.range (p ^ (w + 1))).val.map (fun y ↦ z + p ^ k₀ * y) := fun z ↦
    Finset.image_val_of_injOn fun _ _ _ _ h ↦ mul_left_cancel₀ hP_pos.ne' (add_left_cancel h)
  rw [hpart, multiset_map_sum]
  refine isJBalanced_sum (by omega : 1 ≤ M) Z_u _ fun z hz ↦ ?_
  rw [hfib_val, Multiset.map_map]; rw [Finset.mem_filter, Finset.mem_Icc] at hz
  have hz_px : ¬ (p : ℤ) ∣ (z : ℤ) := by
    rw [Int.natCast_dvd]
    exact fun hpz ↦ hx (((Nat.ModEq.of_dvd (dvd_pow_self p (by omega : m ≠ 0)) hz.2).trans
      hu_mem.2).dvd_iff dvd_rfl |>.mp hpz)
  have hz_mod_pm : ((p : ℤ) ^ m) ∣ (z : ℤ) - (u : ℤ) := by
    rw [← intCast_zmod_eq_iff_pow_dvd]
    exact_mod_cast (ZMod.natCast_eq_natCast_iff z u (p ^ m)).mpr hz.2
  have hdiff_vu1 := dvd_trans (pow_dvd_pow (p : ℤ) (by omega : v_u + 1 ≤ 2 * a + 2 * t + m))
    (deriv_goodmanPoly_modEq_of_modEq hp hp_odd hk_pos hk_dvd hvt hm1 hu_px hz_mod_pm)
  have hu_ndvd_vu1 : ¬ ((p : ℤ) ^ (v_u + 1)) ∣
      (goodmanPoly p a t k).derivative.eval (u : ℤ) := fun h ↦ by
    have hle := (padicValInt_dvd_iff (v_u + 1) _).mp h |>.resolve_left hderiv_pos.ne'
    change v_u + 1 ≤ v_u at hle; omega
  have hz_dvd_vu : ((p : ℤ) ^ v_u) ∣ (goodmanPoly p a t k).derivative.eval (z : ℤ) := by
    have h1 := dvd_add (dvd_trans (pow_dvd_pow (p : ℤ) (Nat.le_succ v_u)) hdiff_vu1)
      (padicValInt_dvd ((goodmanPoly p a t k).derivative.eval (u : ℤ)))
    rwa [sub_add_cancel] at h1
  have hz_ndvd_vu1 : ¬ ((p : ℤ) ^ (v_u + 1)) ∣
      (goodmanPoly p a t k).derivative.eval (z : ℤ) := fun h ↦
    hu_ndvd_vu1 (by have h1 := _root_.dvd_sub h hdiff_vu1; rwa [sub_sub_cancel] at h1)
  obtain ⟨B, hB⟩ := hz_dvd_vu
  have hB_ndvd : ¬ (p : ℤ) ∣ B := fun ⟨q, hq⟩ ↦
    hz_ndvd_vu1 ⟨q, by rw [hB, hq, _root_.pow_succ]; ring⟩
  have hvu_k0 : v_u + k₀ = M - 1 := by omega
  have hstep_eq : ∀ y : ℕ, f_M (z + p ^ k₀ * y) =
      f_M z + (p : ZMod (p ^ M)) ^ (M - 1) * (B : ZMod (p ^ M)) * (y : ZMod (p ^ M)) :=
    fun y ↦ by
      have htay := dvd_trans (pow_dvd_pow (p : ℤ) (by have : v = t := hvt; omega :
          M ≤ 2 * a + t + v + 2 * k₀))
        (corollary3_taylor hp hp_odd hk_pos hk_dvd (by omega : 1 ≤ k₀) (z : ℤ) (y : ℤ) hz_px)
      have hlin_z : (goodmanPoly p a t k).derivative.eval (z : ℤ) * ((p : ℤ) ^ k₀ * (y : ℤ)) =
          (p : ℤ) ^ (M - 1) * B * (y : ℤ) := by rw [hB, ← hvu_k0, pow_add]; ring
      have hdiff_M : ((p : ℤ) ^ M) ∣ (goodmanPoly p a t k).eval ((z + p ^ k₀ * y : ℕ) : ℤ) -
          ((goodmanPoly p a t k).eval (z : ℤ) + (p : ℤ) ^ (M - 1) * B * (y : ℤ)) := by
        push_cast; rwa [← hlin_z]
      rw [← intCast_zmod_eq_iff_pow_dvd, Int.cast_add, Int.cast_mul, Int.cast_mul,
        Int.cast_pow, Int.cast_natCast, Int.cast_natCast] at hdiff_M
      exact hdiff_M
  let π := ZMod.castHom (pow_dvd_pow p (Nat.sub_le M 1)) (ZMod (p ^ (M - 1)))
  have hcount : ∀ s : ZMod (p ^ M),
      (((Finset.range (p ^ (w + 1))).val.map fun y ↦ f_M (z + p ^ k₀ * y)).count s) =
        if π s = π (f_M z) then p ^ w else 0 := by
    intro s; rw [count_finset_val_map]
    split_ifs with hs
    · have hdiff_div : ((p : ℤ) ^ (M - 1)) ∣ (s.val : ℤ) - f.eval (z : ℤ) := by
        rw [← intCast_zmod_eq_iff_pow_dvd]
        have h1 : π s = (s.val : ZMod (p ^ (M - 1))) := by
          have := congrArg π (ZMod.natCast_zmod_val s).symm; rwa [map_natCast] at this
        have h2 : π (f_M z) = ((f.eval (z : ℤ) : ℤ) : ZMod (p ^ (M - 1))) :=
          zmod_castHom_intCast (Nat.sub_le M 1) _
        have hs' : ((s.val : ℤ) : ZMod (p ^ (M - 1))) =
            ((f.eval (z : ℤ) : ℤ) : ZMod (p ^ (M - 1))) := by
          rw [Int.cast_natCast, ← h1, ← h2, hs]
        exact hs'
      obtain ⟨A, hA⟩ := hdiff_div
      have hB_unit : IsUnit (B : ZMod p) := by
        have h := (isUnit_intCast_zmod_prime_pow_iff hp le_rfl B).mpr hB_ndvd
        rwa [pow_one] at h
      let r₀ : ZMod p := hB_unit.unit⁻¹ * (A : ZMod p)
      have hy_iff : ∀ y : ℕ, f_M (z + p ^ k₀ * y) = s ↔ y % p = r₀.val := fun y ↦ by
        have h1 : s = (((s.val : ℕ) : ℤ) : ZMod (p ^ M)) := by simp
        rw [hstep_eq y, h1, show (f_M z + (p : ZMod (p ^ M)) ^ (M - 1) * (B : ZMod (p ^ M)) *
            (y : ZMod (p ^ M))) =
            ((f.eval (z : ℤ) + (p : ℤ) ^ (M - 1) * B * (y : ℤ) : ℤ) : ZMod (p ^ M)) by
          dsimp only [f_M]; push_cast; rfl, intCast_zmod_eq_iff_pow_dvd,
          show f.eval (z : ℤ) + (p : ℤ) ^ (M - 1) * B * (y : ℤ) - (s.val : ℤ) =
            (p : ℤ) ^ (M - 1) * (B * (y : ℤ) - A) by linear_combination -hA]
        conv_lhs => lhs; rw [show M = (M - 1) + 1 by omega, pow_add, pow_one]
        rw [mul_dvd_mul_iff_left (pow_ne_zero (M - 1) (Int.natCast_ne_zero.mpr hp.ne_zero)),
          ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
          sub_eq_zero]
        constructor
        · intro heq
          have hy_p : (y : ZMod p) = r₀ := hB_unit.mul_left_cancel (by
            rw [heq]; dsimp only [r₀]; rw [← mul_assoc, hB_unit.mul_val_inv, one_mul])
          rw [← ZMod.val_natCast (n := p) y, hy_p]
        · intro hmod
          have hy_p : (y : ZMod p) = r₀ := ZMod.val_injective _ (by rwa [ZMod.val_natCast])
          rw [hy_p]; dsimp only [r₀]; rw [← mul_assoc, hB_unit.mul_val_inv, one_mul]
      have hfil_card : ((Finset.range (p ^ (w + 1))).filter
          (fun y ↦ f_M (z + p ^ k₀ * y) = s)).card = (Finset.range (p ^ w)).card := by
        refine Finset.card_bij (fun y _ ↦ y / p) ?_ ?_ ?_
        · intro y hy; rw [Finset.mem_filter, Finset.mem_range] at hy
          rw [Finset.mem_range, Nat.div_lt_iff_lt_mul hp.pos, mul_comm, ← _root_.pow_succ']
          exact hy.1
        · intro y₁ hy₁ y₂ hy₂ heq; rw [Finset.mem_filter] at hy₁ hy₂
          rw [← Nat.div_add_mod y₁ p, ← Nat.div_add_mod y₂ p, heq,
            (hy_iff y₁).mp hy₁.2, (hy_iff y₂).mp hy₂.2]
        · intro q hq; rw [Finset.mem_range] at hq
          have hr0 : r₀.val < p := ZMod.val_lt r₀
          have h1 : p * q + p ≤ p * p ^ w := by
            calc p * q + p = p * (q + 1) := by ring
              _ ≤ p * p ^ w := Nat.mul_le_mul_left p hq
          refine ⟨r₀.val + p * q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
            (by rw [_root_.pow_succ']; omega), ?_⟩, ?_⟩
          · rw [hy_iff, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr0]
          · rw [Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt hr0, zero_add]
      rw [hfil_card, Finset.card_range]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y _ hy_eq; apply hs
      rw [← hy_eq, hstep_eq y, map_add, mul_assoc, map_mul, zmod_castHom_prime_pow_sub_one,
        zero_mul, add_zero]
  rw [isJBalanced_iff]; refine ⟨by omega, fun s s' hcast ↦ ?_⟩
  change (((Finset.range (p ^ (w + 1))).val.map fun y ↦ f_M (z + p ^ k₀ * y)).count s') =
    (((Finset.range (p ^ (w + 1))).val.map fun y ↦ f_M (z + p ^ k₀ * y)).count s)
  rw [hcount s', hcount s, hcast]

private lemma exceptional_fiber_not_one_balanced {p a t k x s₀ : ℕ} (hp : p.Prime)
    (hp_odd : Odd p) (ha : 1 ≤ a) (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k)
    (hvt : vParam p a t k = t) (hx : ¬ p ∣ x)
    (hs₀_mem : s₀ ∈ Finset.Icc 1 (p ^ (a / 2 + 1))) (hs₀_mod : s₀ ≡ x [MOD p])
    (hs₀_dvd : ((p : ℤ) ^ (2 * a + 2 * t + (a / 2 + 1))) ∣
      (goodmanPoly p a t k).derivative.eval (s₀ : ℤ))
    (hs₀_uniq : ∀ w ∈ Finset.Icc 1 (p ^ (a / 2 + 1)), w ≡ x [MOD p] →
      ((p : ℤ) ^ (2 * a + 2 * t + (a / 2 + 1))) ∣
        (goodmanPoly p a t k).derivative.eval (w : ℤ) → w = s₀) :
    ¬ IsJBalanced p (modulusExp a t (vParam p a t k)) 1
      (((Finset.Icc 1 (p ^ (a + 1))).filter (fun n ↦ n ≡ s₀ [MOD p ^ (a / 2 + 1)])).val.map
        fun (n : ℕ) ↦ (((goodmanPoly p a t k).eval (n : ℤ) : ℤ) :
          ZMod (p ^ modulusExp a t (vParam p a t k)))) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let v := vParam p a t k; let M := modulusExp a t v
  have hM_def : M = 3 * a + 2 * t + 2 := by dsimp only [M, v]; rw [modulusExp_def, hvt]; omega
  let m := a / 2 + 1
  have hm1 : 1 ≤ m := by omega
  let f := goodmanPoly p a t k
  let f_M : ℕ → ZMod (p ^ M) := fun n ↦ ((f.eval (n : ℤ) : ℤ) : ZMod (p ^ M))
  let F_exc := (Finset.Icc 1 (p ^ (a + 1))).filter (fun n ↦ n ≡ s₀ [MOD p ^ m])
  let π := ZMod.castHom (pow_dvd_pow p (Nat.sub_le M 1)) (ZMod (p ^ (M - 1)))
  rw [Finset.mem_Icc] at hs₀_mem
  have hs₀_px : ¬ (p : ℤ) ∣ (s₀ : ℤ) := by
    rw [Int.natCast_dvd]; exact fun hps ↦ hx ((hs₀_mod.dvd_iff dvd_rfl).mp hps)
  have hpa_m : p ^ m ≤ p ^ (a + 1) := Nat.pow_le_pow_right hp.pos (by omega)
  have h2_ndvd := not_dvd_two_int hp hp_odd
  rcases Nat.even_or_odd a with ⟨b, hb_eq⟩ | ⟨b, hb_eq⟩
  · have hm_eq : 2 * m = a + 2 := by dsimp only [m]; omega
    have hconst : ∀ n ∈ F_exc, f_M n = f_M s₀ := fun n hn ↦ by
      rw [Finset.mem_filter] at hn
      obtain ⟨y, hy⟩ : ((p : ℤ) ^ m) ∣ (n : ℤ) - (s₀ : ℤ) := by
        simpa using Nat.modEq_iff_dvd.mp hn.2.symm
      have hn_eq : (n : ℤ) = (s₀ : ℤ) + (p : ℤ) ^ m * y := by linarith
      have htay := corollary3_taylor (t := t) hp hp_odd hk_pos hk_dvd hm1 (s₀ : ℤ) y hs₀_px
      rw [show 2 * a + t + v + 2 * m = M by omega] at htay
      have hlin : ((p : ℤ) ^ M) ∣ f.derivative.eval (s₀ : ℤ) * ((p : ℤ) ^ m * y) := by
        rw [← show 2 * a + 2 * t + m + m = M by omega, pow_add]
        exact mul_dvd_mul hs₀_dvd (dvd_mul_right _ _)
      have hdiff : ((p : ℤ) ^ M) ∣ f.eval (n : ℤ) - f.eval (s₀ : ℤ) := by
        rw [hn_eq]
        have hsum := dvd_add htay hlin
        dsimp only [f] at hsum ⊢
        rwa [show (goodmanPoly p a t k).eval ((s₀ : ℤ) + (p : ℤ) ^ m * y) -
            ((goodmanPoly p a t k).eval (s₀ : ℤ) +
              (goodmanPoly p a t k).derivative.eval (s₀ : ℤ) * ((p : ℤ) ^ m * y)) +
            (goodmanPoly p a t k).derivative.eval (s₀ : ℤ) * ((p : ℤ) ^ m * y) =
            (goodmanPoly p a t k).eval ((s₀ : ℤ) + (p : ℤ) ^ m * y) -
              (goodmanPoly p a t k).eval (s₀ : ℤ) by ring] at hsum
      exact (intCast_zmod_eq_iff_pow_dvd (f.eval (n : ℤ)) (f.eval (s₀ : ℤ))).mpr hdiff
    have hs₀_F : s₀ ∈ F_exc := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hs₀_mem.1, le_trans hs₀_mem.2 hpa_m⟩, Nat.ModEq.refl s₀⟩
    intro hbal; rw [isJBalanced_iff] at hbal
    let s₁ := f_M s₀; let s₂ := f_M s₀ + (p : ZMod (p ^ M)) ^ (M - 1)
    have hcnt_eq := hbal.2 s₁ s₂ (by
      dsimp only [s₁, s₂]; rw [map_add, zmod_castHom_prime_pow_sub_one, add_zero])
    change (F_exc.val.map f_M).count s₂ = (F_exc.val.map f_M).count s₁ at hcnt_eq
    have hcnt1 : 0 < (F_exc.val.map f_M).count s₁ := by
      rw [count_finset_val_map, Finset.card_pos]; exact ⟨s₀, Finset.mem_filter.mpr ⟨hs₀_F, rfl⟩⟩
    have hcnt2 : (F_exc.val.map f_M).count s₂ = 0 := by
      rw [count_finset_val_map, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro n hn heq; rw [hconst n hn] at heq
      have h0 : (p : ZMod (p ^ M)) ^ (M - 1) * ((1 : ℤ) : ZMod (p ^ M)) = 0 := by
        dsimp only [s₂] at heq; push_cast; linear_combination -heq
      rw [prime_pow_sub_one_mul_eq_zero_iff hp (by omega : 1 ≤ M), Int.cast_one] at h0
      exact hp.not_dvd_one ((ZMod.natCast_eq_zero_iff 1 p).mp (by simp [h0]))
    omega
  · have hm_eq : 2 * m = a + 1 := by dsimp only [m]; omega
    obtain ⟨s', ⟨hs'_mem, hs'_mod, hs'_dvd⟩, _⟩ :=
      lemma5_exists_unique_mod_pow hp hp_odd hk_pos hk_dvd hvt m x hx
    rw [Finset.mem_Icc] at hs'_mem
    have hs'_ndvd : ¬ (p : ℤ) ∣ (s' : ℤ) := by
      rw [Int.natCast_dvd]; exact fun hps ↦ hx ((hs'_mod.dvd_iff dvd_rfl).mp hps)
    have hs'_s₀ : s' ≡ s₀ [MOD p ^ m] := by
      set s'' := (s' - 1) % p ^ m + 1
      have hs''_mem : s'' ∈ Finset.Icc 1 (p ^ m) :=
        Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Nat.succ_le_of_lt (Nat.mod_lt _ (pow_pos hp.pos m))⟩
      have hs''_mod : s'' ≡ x [MOD p] :=
        (pred_mod_add_one_modEq_of_dvd (dvd_pow_self p (by omega : m ≠ 0))
          hs'_mem.1).trans hs'_mod
      have hs''_ndvd : ¬ (p : ℤ) ∣ (s'' : ℤ) := by
        rw [Int.natCast_dvd]; exact fun hps ↦ hx ((hs''_mod.dvd_iff dvd_rfl).mp hps)
      have hs'_s''_m : ((p : ℤ) ^ m) ∣ (s' : ℤ) - (s'' : ℤ) := by
        have hmod_m := pred_mod_add_one_modEq_of_dvd (dvd_refl (p ^ m)) hs'_mem.1
        rw [← intCast_zmod_eq_iff_pow_dvd]
        exact_mod_cast (ZMod.natCast_eq_natCast_iff s' s'' (p ^ m)).mpr hmod_m.symm
      have hdiff :=
        deriv_goodmanPoly_modEq_of_modEq hp hp_odd hk_pos hk_dvd hvt hm1 hs''_ndvd hs'_s''_m
      have hs''_dvd : ((p : ℤ) ^ (2 * a + 2 * t + m)) ∣ f.derivative.eval (s'' : ℤ) := by
        have h1 := _root_.dvd_sub (dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) hs'_dvd) hdiff
        rwa [sub_sub_cancel] at h1
      rw [← hs₀_uniq s'' hs''_mem hs''_mod hs''_dvd]
      exact (pred_mod_add_one_modEq_of_dvd (dvd_refl (p ^ m)) hs'_mem.1).symm
    have h2m_dvd_2d : ((p : ℤ) ^ (2 * a + 2 * t)) ∣
        (Polynomial.derivative^[2] f).eval (s' : ℤ) := by
      have h := lemma4_deriv_pow_dvd (t := t) hp hp_odd hk_pos hk_dvd (by decide : 1 ≤ 2)
        (s' : ℤ) hs'_ndvd
      rwa [hvt, show 2 * a + t + t = 2 * a + 2 * t by omega] at h
    have h2_hasse : (2 : ℤ) * (hasseDeriv 2 f).eval (s' : ℤ) =
        (Polynomial.derivative^[2] f).eval (s' : ℤ) := by
      simpa [smul_eq_mul] using
        congrArg (eval (s' : ℤ)) (congrFun (factorial_smul_hasseDeriv (R := ℤ) 2) f)
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    obtain ⟨b₀, hb₀⟩ : ((p : ℤ) ^ (2 * a + 2 * t)) ∣ (hasseDeriv 2 f).eval (s' : ℤ) :=
      (hp_int.coprime_iff_not_dvd.mpr h2_ndvd).pow_left.dvd_of_dvd_mul_left
        (h2_hasse.symm ▸ h2m_dvd_2d)
    have hM_sub1 : 2 * a + 2 * t + 2 * m = M - 1 := by omega
    have hquad_exp : ∀ n ∈ F_exc, ∃ y' : ℤ,
        f_M n = f_M s' + (p : ZMod (p ^ M)) ^ (M - 1) * (b₀ : ZMod (p ^ M)) *
          (y' : ZMod (p ^ M)) ^ 2 := by
      intro n hn; rw [Finset.mem_filter] at hn
      obtain ⟨y', hy'⟩ : ((p : ℤ) ^ m) ∣ (n : ℤ) - (s' : ℤ) := by
        simpa using Nat.modEq_iff_dvd.mp (hn.2.trans hs'_s₀.symm).symm
      have hn_eq : (n : ℤ) = (s' : ℤ) + (p : ℤ) ^ m * y' := by linarith
      have hlin_dvd : ((p : ℤ) ^ M) ∣ f.derivative.eval (s' : ℤ) * ((p : ℤ) ^ m * y') := by
        rw [← show 2 * a + 2 * t + m + 1 + m = M by omega, pow_add]
        exact mul_dvd_mul hs'_dvd (dvd_mul_right _ _)
      have hrem_dvd : ((p : ℤ) ^ M) ∣
          f.eval (n : ℤ) - (f.eval (s' : ℤ) + f.derivative.eval (s' : ℤ) * ((p : ℤ) ^ m * y') +
            (hasseDeriv 2 f).eval (s' : ℤ) * ((p : ℤ) ^ m * y') ^ 2) := by
        rw [hn_eq, polynomial_taylor_third_order]; refine Finset.dvd_sum fun i _ ↦ ?_
        set n_deg : ℕ := i + 3
        rcases eq_or_ne n_deg 3 with hn3 | hn3
        · rw [hn3]; rcases eq_or_ne p 3 with rfl | hp3
          · have hv3 : padicValNat 3 (3 !) = 1 := by
              rw [Nat.padicValNat_def]
              have h1 :=
                (multiplicity_dvd_iff_le (by decide : 3 ! ≠ 0)).mp (by decide : 3 ^ 1 ∣ 3 !)
              have h2 : ¬ 2 ≤ multiplicity 3 (3 !) :=
                fun h ↦ absurd ((multiplicity_dvd_iff_le (by decide : 3 ! ≠ 0)).mpr h) (by decide)
              omega
            exact pow_dvd_hasseDeriv_mul_pow hp f (s' : ℤ) y'
              (lemma4_deriv3_pow_dvd_of_eq_three hp rfl hk_pos hk_dvd hvt (s' : ℤ) hs'_ndvd)
              (by rw [hv3]; omega) (by rw [hv3]; omega)
          · have hderiv :=
              lemma4_deriv_pow_dvd (t := t) hp hp_odd hk_pos hk_dvd (by decide : 1 ≤ 3)
              (s' : ℤ) hs'_ndvd
            rw [hvt, show 2 * a + t + t = 2 * a + 2 * t by omega] at hderiv
            have hv0 : padicValNat p (3 !) = 0 := by
              rw [Nat.padicValNat_def]; refine multiplicity_eq_zero_of_not_dvd fun h6 ↦ ?_
              have hp5 : 5 ≤ p := by obtain ⟨q, rfl⟩ := hp_odd; have := hp.two_le; omega
              change p ∣ 6 at h6
              have hle := Nat.le_of_dvd (by decide) h6
              have hne5 : p ≠ 5 := fun h5 ↦ by subst h5; exact absurd h6 (by decide)
              have hne6 : p ≠ 6 := fun h6' ↦ by subst h6'; exact absurd hp (by decide)
              omega
            exact pow_dvd_hasseDeriv_mul_pow hp f (s' : ℤ) y' hderiv
              (by rw [hv0]; omega) (by rw [hv0]; omega)
        · have hderiv := lemma4_deriv_pow_dvd (t := t) hp hp_odd hk_pos hk_dvd
            (by omega : 1 ≤ n_deg) (s' : ℤ) hs'_ndvd
          rw [hvt, show 2 * a + t + t = 2 * a + 2 * t by omega] at hderiv
          have hv_lt := two_mul_padicValNat_factorial_add_one_le hp hp_odd (by omega : 1 ≤ n_deg)
          have h2mn : 2 * (m * n_deg) = (a + 1) * n_deg := by rw [← mul_assoc, hm_eq]
          have h2le : 2 * padicValNat p (n_deg !) + 2 * a + 3 ≤ 2 * (m * n_deg) := by
            have : 4 ≤ n_deg := by omega
            nlinarith
          exact pow_dvd_hasseDeriv_mul_pow hp f (s' : ℤ) y' hderiv (by omega) (by omega)
      have hquad_eq : (hasseDeriv 2 f).eval (s' : ℤ) * ((p : ℤ) ^ m * y') ^ 2 =
          (p : ℤ) ^ (M - 1) * b₀ * y' ^ 2 := by
        rw [hb₀, mul_pow, ← pow_mul, ← hM_sub1, pow_add]; ring
      have hdiff_M : ((p : ℤ) ^ M) ∣
          f.eval (n : ℤ) - (f.eval (s' : ℤ) + (p : ℤ) ^ (M - 1) * b₀ * y' ^ 2) := by
        have h1 := dvd_add hrem_dvd hlin_dvd
        rw [show f.eval (n : ℤ) - (f.eval (s' : ℤ) + f.derivative.eval (s' : ℤ) *
              ((p : ℤ) ^ m * y') + (hasseDeriv 2 f).eval (s' : ℤ) * ((p : ℤ) ^ m * y') ^ 2) +
            f.derivative.eval (s' : ℤ) * ((p : ℤ) ^ m * y') =
            f.eval (n : ℤ) - (f.eval (s' : ℤ) + (hasseDeriv 2 f).eval (s' : ℤ) *
              ((p : ℤ) ^ m * y') ^ 2) by ring, hquad_eq] at h1
        exact h1
      rw [← intCast_zmod_eq_iff_pow_dvd] at hdiff_M; exact ⟨y', by simpa [f_M] using hdiff_M⟩
    let q : ZMod p → ZMod p := fun z ↦ (b₀ : ZMod p) * z ^ 2
    have hq_not_inj : ¬ Function.Injective q := fun hinj ↦ by
      have heq1 : (1 : ZMod p) = -1 := hinj (by dsimp only [q]; ring)
      have h2_0 : ((2 : ℤ) : ZMod p) = 0 := by push_cast; linear_combination heq1
      exact h2_ndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp h2_0)
    obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ZMod p, ∀ z : ZMod p, q z ≠ c₀ := by
      simpa [Function.Surjective] using
        fun hsurj ↦ hq_not_inj (Finite.injective_iff_surjective.mpr hsurj)
    let s₁ := f_M s'; let s₂ := f_M s' + (p : ZMod (p ^ M)) ^ (M - 1) * (c₀.val : ZMod (p ^ M))
    have hs'_F : s' ∈ F_exc := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs'_mem.1,
      le_trans hs'_mem.2 (Nat.pow_le_pow_right hp.pos (by dsimp only [m]; omega))⟩, hs'_s₀⟩
    intro hbal; rw [isJBalanced_iff] at hbal
    have hcnt_eq := hbal.2 s₁ s₂ (by
      dsimp only [s₁, s₂]
      rw [map_add, map_mul, zmod_castHom_prime_pow_sub_one, zero_mul, add_zero])
    change (F_exc.val.map f_M).count s₂ = (F_exc.val.map f_M).count s₁ at hcnt_eq
    have hcnt1 : 0 < (F_exc.val.map f_M).count s₁ := by
      rw [count_finset_val_map, Finset.card_pos]; exact ⟨s', Finset.mem_filter.mpr ⟨hs'_F, rfl⟩⟩
    have hcnt2 : (F_exc.val.map f_M).count s₂ = 0 := by
      rw [count_finset_val_map, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro n hn heq; obtain ⟨y', hy'⟩ := hquad_exp n hn; rw [hy'] at heq
      have h0 : (p : ZMod (p ^ M)) ^ (M - 1) *
          ((b₀ * y' ^ 2 - (c₀.val : ℤ) : ℤ) : ZMod (p ^ M)) = 0 := by
        push_cast; dsimp only [s₂] at heq; linear_combination heq
      rw [prime_pow_sub_one_mul_eq_zero_iff hp (by omega : 1 ≤ M)] at h0
      push_cast at h0
      exact hc₀ (y' : ZMod p) (by
        dsimp only [q]; rw [ZMod.natCast_zmod_val] at h0; exact sub_eq_zero.mp h0)
    omega

/-- **Case 2 of Theorem 3 (Coset Unbalancedness)**: When $v = t$ and $a \ge 1$, every coset
residue multiset $\mathfrak{S}_x$ ($p \nmid x$) fails to be $1$-balanced. -/
theorem cosetResidueMultiset_not_one_balanced_of_eq {p a t k x : ℕ} (hp : p.Prime)
    (hp_odd : Odd p) (ha : 1 ≤ a) (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k)
    (hvt : vParam p a t k = t) (hx : ¬ p ∣ x) :
    ¬ IsJBalanced p (modulusExp a t (vParam p a t k)) 1 (cosetResidueMultiset p a t k x) := by
  classical
  let m := a / 2 + 1
  have hm1 : 1 ≤ m := by omega
  have hma1 : m ≤ a + 1 := by omega
  obtain ⟨s₀, ⟨hs₀_mem, hs₀_mod, hs₀_dvd⟩, hs₀_uniq⟩ :=
    lemma5_exists_unique_mod_pow hp hp_odd hk_pos hk_dvd hvt (m - 1) x hx
  have hm_sub : m - 1 + 1 = m := by omega
  have hE_eq : 2 * a + 2 * t + (m - 1) + 1 = 2 * a + 2 * t + m := by omega
  rw [hm_sub] at hs₀_mem; rw [hE_eq] at hs₀_dvd
  have hs₀_uniq' : ∀ w ∈ Finset.Icc 1 (p ^ m), w ≡ x [MOD p] →
      ((p : ℤ) ^ (2 * a + 2 * t + m)) ∣ (goodmanPoly p a t k).derivative.eval (w : ℤ) →
      w = s₀ := fun w hw1 hw2 hw3 ↦ hs₀_uniq w ⟨by rwa [hm_sub], hw2, by rwa [hE_eq]⟩
  let U := (Finset.Icc 1 (p ^ m)).filter (fun u ↦ u ≡ x [MOD p])
  let fib : ℕ → Finset ℕ := fun u ↦
    (Finset.Icc 1 (p ^ (a + 1))).filter (fun n ↦ n ≡ u [MOD p ^ m])
  have hP_pos : 0 < p ^ m := pow_pos hp.pos m
  have hpart : ((Finset.Icc 1 (p ^ (a + 1))).filter (fun n ↦ n ≡ x [MOD p])).val =
      ∑ u ∈ U, (fib u).val := by
    refine finset_val_partition U fib ?_ _ ?_
    · intro u₁ hu₁ u₂ hu₂ hne; rw [Finset.disjoint_left]; intro n hn₁ hn₂
      rw [Finset.mem_filter] at hu₁ hu₂ hn₁ hn₂
      exact hne (icc_eq_of_modEq hP_pos hu₁.1 hu₂.1 (hn₁.2.symm.trans hn₂.2))
    · intro n; rw [Finset.mem_filter, Finset.mem_Icc]; constructor
      · rintro ⟨⟨hn1, hn_le⟩, hn_mod⟩; set u := (n - 1) % p ^ m + 1
        have hu_n : u ≡ n [MOD p ^ m] := pred_mod_add_one_modEq_of_dvd dvd_rfl hn1
        have hu_x : u ≡ x [MOD p] :=
          (hu_n.of_dvd (dvd_pow_self p (by omega : m ≠ 0))).trans hn_mod
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨Nat.succ_pos _, Nat.succ_le_of_lt (Nat.mod_lt _ hP_pos)⟩, hu_x⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hn_le⟩, hu_n.symm⟩⟩
      · rintro ⟨u, hu, hn⟩; rw [Finset.mem_filter, Finset.mem_Icc] at hu hn
        exact ⟨hn.1, (hn.2.of_dvd (dvd_pow_self p (by omega : m ≠ 0))).trans hu.2⟩
  let M := modulusExp a t (vParam p a t k)
  let f_M : ℕ → ZMod (p ^ M) := fun n ↦ (((goodmanPoly p a t k).eval (n : ℤ) : ℤ) : ZMod (p ^ M))
  have hsum : cosetResidueMultiset p a t k x =
      (fib s₀).val.map f_M + ∑ u ∈ U.erase s₀, ((fib u).val.map f_M) := by
    rw [cosetResidueMultiset_def, hpart, multiset_map_sum,
      ← Finset.add_sum_erase _ _ (Finset.mem_filter.mpr ⟨hs₀_mem, hs₀_mod⟩), add_comm]
  have hM1 : 1 ≤ M := by dsimp only [M]; rw [modulusExp_def]; omega
  have hrem_bal : IsJBalanced p M 1 (∑ u ∈ U.erase s₀, ((fib u).val.map f_M)) := by
    refine isJBalanced_sum hM1 (U.erase s₀) _ fun u hu ↦ ?_
    obtain ⟨hne, hu_U⟩ := Finset.mem_erase.mp hu
    have hu_U' := Finset.mem_filter.mp hu_U
    exact fiber_isJBalanced_of_lt hp hp_odd ha hk_pos hk_dvd hvt hx hu_U
      fun hdvd ↦ hne (hs₀_uniq' u hu_U'.1 hu_U'.2 hdvd)
  rw [hsum, add_comm, isJBalanced_add_iff_right hrem_bal]
  exact exceptional_fiber_not_one_balanced hp hp_odd ha hk_pos hk_dvd hvt hx
    hs₀_mem hs₀_mod hs₀_dvd hs₀_uniq'

/-- **Case 2 of Theorem 3 ($\mathfrak{S}$ is not $1$-balanced)**: When $v = t$ and $a \ge 1$,
the invertible residue multiset $\mathfrak{S}$ fails to be $1$-balanced. -/
theorem residueMultiset_not_one_balanced_of_eq {p a t k : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (ha : 1 ≤ a) (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k) (hvt : vParam p a t k = t) :
    ¬ IsJBalanced p (modulusExp a t (vParam p a t k)) 1
        ((residueMultiset p a t k).map Units.val) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let v := vParam p a t k; let M := modulusExp a t v
  have hM_def : M = 3 * a + t + v + 2 := modulusExp_def a t v
  have hM1 : 1 ≤ M := by omega
  have hcoset1 := cosetResidueMultiset_not_one_balanced_of_eq hp hp_odd ha hk_pos hk_dvd hvt
    (x := 1) hp.not_dvd_one
  rw [isJBalanced_iff] at hcoset1; push Not at hcoset1
  obtain ⟨u₁, u₂, hcast, hne⟩ := hcoset1 hM1
  let π₁ := ZMod.castHom (pow_dvd_pow p (Nat.sub_le M 1)) (ZMod (p ^ (M - 1)))
  let π_p := ZMod.castHom (dvd_pow_self p (by omega : M ≠ 0)) (ZMod p)
  have hπ_p_eq : π_p u₁ = π_p u₂ := by
    have hcomp : (ZMod.castHom (dvd_pow_self p (by omega : M - 1 ≠ 0)) (ZMod p)).comp π₁ =
        π_p := Subsingleton.elim _ _
    rw [← DFunLike.congr_fun hcomp u₁, ← DFunLike.congr_fun hcomp u₂]
    dsimp only [RingHom.comp_apply]
    rw [hcast]
  have hmod_p_of_mem : ∀ {y : ℕ} {u : ZMod (p ^ M)},
      0 < (cosetResidueMultiset p a t k y).count u → ¬ p ∣ y →
      π_p u = 2 * (y : ZMod p) ^ (k / p ^ padicValNat p k) := by
    intro y u hpos hny
    rw [cosetResidueMultiset_def, count_finset_val_map, Finset.card_pos] at hpos
    obtain ⟨n, hn⟩ := hpos; rw [Finset.mem_filter, Finset.mem_filter] at hn
    have heval := goodmanPoly_eval_zmod_prime (a := a) (t := t) hp hk_pos hk_dvd
      (fun hpn ↦ hny ((hn.1.2.dvd_iff dvd_rfl).mp hpn))
    have h1 := DFunLike.congr_fun
      (Subsingleton.elim (π_p.comp (Int.castRingHom (ZMod (p ^ M)))) (Int.castRingHom (ZMod p)))
      ((goodmanPoly p a t k).eval (n : ℤ))
    dsimp only [RingHom.comp_apply, Int.coe_castRingHom] at h1
    rw [← hn.2]; change π_p (((goodmanPoly p a t k).eval (n : ℤ) : ℤ) : ZMod (p ^ M)) = _
    rw [h1, heval, (ZMod.natCast_eq_natCast_iff n y p).mpr hn.1.2]
  have hu₁_p : π_p u₁ = 2 := by
    by_cases h1 : 0 < (cosetResidueMultiset p a t k 1).count u₁
    · simpa using hmod_p_of_mem h1 hp.not_dvd_one
    · exact hπ_p_eq.trans (by simpa using hmod_p_of_mem (by omega) hp.not_dvd_one)
  have hu₂_p : π_p u₂ = 2 := hπ_p_eq.symm.trans hu₁_p
  let g := Nat.gcd k (p - 1); let I := Finset.Icc 1 (p - 1)
  let C := I.filter (fun y ↦ y ^ g ≡ 1 [MOD p])
  have hsum_eq : ∀ u : ZMod (p ^ M), π_p u = 2 →
      ((residueMultiset p a t k).map Units.val).count u =
        C.card * (cosetResidueMultiset p a t k 1).count u := by
    intro u hu_p
    rw [residueMultiset_map_val_eq_sum hp hp_odd hk_pos hk_dvd, Multiset.count_sum',
      ← Finset.sum_filter_add_sum_filter_not I (fun y ↦ y ^ g ≡ 1 [MOD p])]
    have hC_term : ∀ y ∈ C,
        (cosetResidueMultiset p a t k y).count u = (cosetResidueMultiset p a t k 1).count u :=
      fun y hy ↦ by
        rw [Finset.mem_filter] at hy
        rw [corollary1_coset_eq hp hp_odd hk_pos hk_dvd y hy.2
          (by rw [one_mul] : y ≡ 1 * y [MOD p])]
    have hD_term : ∀ y ∈ I.filter (fun y ↦ ¬ (y ^ g ≡ 1 [MOD p])),
        (cosetResidueMultiset p a t k y).count u = 0 := fun y hy ↦ by
      rw [Finset.mem_filter, Finset.mem_Icc] at hy
      have hny : ¬ p ∣ y := fun h ↦ by have := Nat.le_of_dvd hy.1.1 h; omega
      by_contra hpos
      have hmod := hmod_p_of_mem (Nat.pos_of_ne_zero hpos) hny
      rw [hu_p] at hmod
      have h2_ne : (2 : ZMod p) ≠ 0 := fun h0 ↦
        not_dvd_two_int hp hp_odd ((ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp (by simpa using h0))
      have hyk' : (y : ZMod p) ^ (k / p ^ padicValNat p k) = 1 :=
        mul_left_cancel₀ h2_ne (by simpa using hmod.symm)
      have hy_flt : (y : ZMod p) ^ (p - 1) = 1 :=
        ZMod.pow_card_sub_one_eq_one (by rwa [Ne, ZMod.natCast_eq_zero_iff])
      have hord_gcd : orderOf (y : ZMod p) ∣ g := by
        dsimp only [g]; rw [← gcd_div_pow_padicValNat hp hk_pos]
        exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hyk') (orderOf_dvd_of_pow_eq_one hy_flt)
      apply hy.2; rw [← ZMod.natCast_eq_natCast_iff]
      simpa using orderOf_dvd_iff_pow_eq_one.mp hord_gcd
    rw [Finset.sum_congr rfl hC_term, Finset.sum_congr rfl hD_term, Finset.sum_const,
      Finset.sum_const_zero, add_zero, smul_eq_mul]
  have h1_C : 1 ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,
    by obtain ⟨q, rfl⟩ := hp_odd; have := hp.two_le; omega⟩, by simp [Nat.ModEq]⟩
  intro hbal; rw [isJBalanced_iff] at hbal
  have hcnt := hbal.2 u₁ u₂ hcast
  rw [hsum_eq u₁ hu₁_p, hsum_eq u₂ hu₂_p] at hcnt
  exact hne (Nat.mul_left_cancel (Finset.card_pos.mpr ⟨1, h1_C⟩) hcnt)

end Papers.arxiv_2305_05522
