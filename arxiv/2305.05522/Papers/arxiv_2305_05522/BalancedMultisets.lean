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
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $j$-Balanced Multisets and Stabilizer Equivalence (`arXiv:2305.05522`)

Definition of $j$-balanced multisets modulo $p^m$, closure under addition and projection, and
equivalence with $p^j$-order elements in the multiplicative stabilizer for Samuel Goodman,
*"On Power Sums and the Kummer Congruences"* (`arXiv:2305.05522`).

## Main declarations

* `Papers.arxiv_2305_05522.IsJBalanced`:
  $j$-balanced multisets modulo $p^m$, together with `isJBalanced_def` and `isJBalanced_iff`.
* `Papers.arxiv_2305_05522.isJBalanced_zero`,
  `Papers.arxiv_2305_05522.isJBalanced_add`,
  `Papers.arxiv_2305_05522.isJBalanced_add_iff_right`,
  `Papers.arxiv_2305_05522.isJBalanced_sum`,
  `Papers.arxiv_2305_05522.isJBalanced_map_castHom`:
  closure of $j$-balanced multisets under addition, subtraction, finite sums, and reduction.
* `Papers.arxiv_2305_05522.isJBalanced_of_dvd_stabilizer`,
  `Papers.arxiv_2305_05522.mul_mem_stabilizer_of_isJBalanced`,
  `Papers.arxiv_2305_05522.exists_orderOf_mem_stabilizer_of_isJBalanced`:
  equivalence between $j$-balancedness of `S.map Units.val` and $p^j$-torsion / divisibility in
  the stabilizer of `S`.

## Source correspondence

* `main.tex`:
  - Section "The proof of the congruences", Theorem 3 setup: `IsJBalanced`,
    `isJBalanced_def`, `isJBalanced_iff`, `isJBalanced_zero`, `isJBalanced_add`,
    `isJBalanced_add_iff_right`, `isJBalanced_sum`, `isJBalanced_map_castHom`,
    `isJBalanced_of_dvd_stabilizer`, `mul_mem_stabilizer_of_isJBalanced`,
    `exists_orderOf_mem_stabilizer_of_isJBalanced`.
-/

public section

open Finset Nat

namespace Papers.arxiv_2305_05522

/-! ### $j$-Balanced Multisets and Closure Properties -/

/-- A multiset $T$ of residues modulo $p^m$ is **$j$-balanced** if $j \le m$ and for every
residue $s \in \mathbb{Z}/p^m\mathbb{Z}$, all lifts $s' \in \mathbb{Z}/p^m\mathbb{Z}$ with the
same reduction modulo $p^{m - j}$ appear with equal multiplicity in $T$. -/
def IsJBalanced (p m j : ℕ) (T : Multiset (ZMod (p ^ m))) : Prop :=
  j ≤ m ∧ ∀ s s' : ZMod (p ^ m),
    ZMod.castHom (pow_dvd_pow p (Nat.sub_le m j)) (ZMod (p ^ (m - j))) s' =
      ZMod.castHom (pow_dvd_pow p (Nat.sub_le m j)) (ZMod (p ^ (m - j))) s →
    T.count s' = T.count s

/-- Definitional unfolding of `IsJBalanced`. -/
theorem isJBalanced_def (p m j : ℕ) (T : Multiset (ZMod (p ^ m))) :
    IsJBalanced p m j T ↔
      j ≤ m ∧ ∀ s s' : ZMod (p ^ m),
        ZMod.castHom (pow_dvd_pow p (Nat.sub_le m j)) (ZMod (p ^ (m - j))) s' =
          ZMod.castHom (pow_dvd_pow p (Nat.sub_le m j)) (ZMod (p ^ (m - j))) s →
        T.count s' = T.count s :=
  Iff.rfl

/-- Characterization of `IsJBalanced` in terms of `ZMod.castHom` fiber multiplicities. -/
@[simp, grind =]
theorem isJBalanced_iff (p m j : ℕ) (T : Multiset (ZMod (p ^ m))) :
    IsJBalanced p m j T ↔
      j ≤ m ∧ ∀ s s' : ZMod (p ^ m),
        ZMod.castHom (pow_dvd_pow p (Nat.sub_le m j)) (ZMod (p ^ (m - j))) s' =
          ZMod.castHom (pow_dvd_pow p (Nat.sub_le m j)) (ZMod (p ^ (m - j))) s →
        T.count s' = T.count s :=
  Iff.rfl

/-- The empty multiset is $j$-balanced for any $j \le m$. -/
theorem isJBalanced_zero (p m j : ℕ) (hj : j ≤ m) :
    IsJBalanced p m j 0 :=
  ⟨hj, fun _ _ _ ↦ by simp⟩

/-- The sum of two $j$-balanced multisets is $j$-balanced. -/
theorem isJBalanced_add {p m j : ℕ} {T₁ T₂ : Multiset (ZMod (p ^ m))}
    (h₁ : IsJBalanced p m j T₁) (h₂ : IsJBalanced p m j T₂) :
    IsJBalanced p m j (T₁ + T₂) := by
  refine ⟨h₁.1, fun s s' hcast ↦ ?_⟩
  rw [Multiset.count_add, Multiset.count_add, h₁.2 s s' hcast, h₂.2 s s' hcast]

/-- Deleting a $j$-balanced submultiset preserves $j$-balancedness. -/
theorem isJBalanced_add_iff_right {p m j : ℕ} {T₁ T₂ : Multiset (ZMod (p ^ m))}
    (h₁ : IsJBalanced p m j T₁) :
    IsJBalanced p m j (T₁ + T₂) ↔ IsJBalanced p m j T₂ := by
  refine ⟨fun h ↦ ⟨h₁.1, fun s s' hcast ↦ ?_⟩, fun h₂ ↦ isJBalanced_add h₁ h₂⟩
  have h12 := h.2 s s' hcast
  have h1 := h₁.2 s s' hcast
  rw [Multiset.count_add, Multiset.count_add] at h12
  omega

/-- A finite sum of $j$-balanced multisets is $j$-balanced. -/
theorem isJBalanced_sum {ι : Type*} {p m j : ℕ} (hj : j ≤ m)
    (I : Finset ι) (f : ι → Multiset (ZMod (p ^ m)))
    (hf : ∀ i ∈ I, IsJBalanced p m j (f i)) :
    IsJBalanced p m j (∑ i ∈ I, f i) := by
  classical
  induction I using Finset.induction with
  | empty =>
    rw [Finset.sum_empty]
    exact isJBalanced_zero p m j hj
  | insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact isJBalanced_add (hf i (Finset.mem_insert_self i I))
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

/-- Fibre-count identity for mapping a multiset by a function into a finite type. -/
private lemma count_map_eq_sum_filter {α β : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq β] (fn : α → β) (T : Multiset α) (y : β) :
    (T.map fn).count y = ∑ x ∈ Finset.univ.filter (fun z ↦ fn z = y), T.count x := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a T ih =>
    rw [Multiset.map_cons, Multiset.count_cons, ih]
    have h1 : (if y = fn a then 1 else 0) =
        ∑ x ∈ Finset.univ.filter (fun z ↦ fn z = y), (if x = a then 1 else 0) := by
      rw [Finset.sum_ite_eq' _ a (fun _ ↦ (1 : ℕ))]
      by_cases h : fn a = y <;> simp [Finset.mem_filter, h, eq_comm]
    rw [h1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [Multiset.count_cons, add_comm]

/-- Reducing a $j$-balanced multiset modulo $p^{m - q}$ ($q \le j$) yields a
$(j - q)$-balanced multiset. -/
theorem isJBalanced_map_castHom {p m j q : ℕ} (hp : p.Prime) (hqj : q ≤ j) (hjm : j ≤ m)
    (T : Multiset (ZMod (p ^ m))) (hT : IsJBalanced p m j T) :
    IsJBalanced p (m - q) (j - q)
      (T.map (ZMod.castHom (pow_dvd_pow p (Nat.sub_le m q)) (ZMod (p ^ (m - q))))) := by
  classical
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have : NeZero (p ^ (m - q)) := ⟨pow_ne_zero (m - q) hp.ne_zero⟩
  refine ⟨by omega, fun y y' hy' ↦ ?_⟩
  set fn := ZMod.castHom (pow_dvd_pow p (Nat.sub_le m q)) (ZMod (p ^ (m - q)))
  set ψ := ZMod.castHom (pow_dvd_pow p (Nat.sub_le (m - q) (j - q)))
    (ZMod (p ^ ((m - q) - (j - q))))
  set π := ZMod.castHom (pow_dvd_pow p (Nat.sub_le m j)) (ZMod (p ^ (m - j)))
  obtain ⟨s, rfl⟩ := ZMod.ringHom_surjective fn y
  obtain ⟨s', rfl⟩ := ZMod.ringHom_surjective fn y'
  rw [count_map_eq_sum_filter, count_map_eq_sum_filter]
  set K := Finset.univ.filter (fun z : ZMod (p ^ m) ↦ fn z = 0)
  have hsum_ker : ∀ a : ZMod (p ^ m),
      (∑ x ∈ Finset.univ.filter (fun z ↦ fn z = fn a), T.count x) =
        ∑ z ∈ K, T.count (a + z) := fun a ↦
    (Finset.sum_bij (fun z _ ↦ a + z)
      (fun z hz ↦ by
        rw [Finset.mem_filter] at hz ⊢
        exact ⟨Finset.mem_univ _, by rw [map_add, hz.2, add_zero]⟩)
      (fun _ _ _ _ h ↦ add_left_cancel h)
      (fun x hx ↦ by
        rw [Finset.mem_filter] at hx
        exact ⟨x - a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [map_sub, hx.2, sub_self]⟩,
          add_sub_cancel a x⟩)
      (fun _ _ ↦ rfl)).symm
  rw [hsum_ker s', hsum_ker s]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [Finset.mem_filter] at hz
  refine hT.2 (s + z) (s' + z) ?_
  have hsub : m - j ≤ (m - q) - (j - q) := by omega
  let ψ' := ZMod.castHom (pow_dvd_pow p hsub) (ZMod (p ^ (m - j)))
  have hcomp : (ψ'.comp ψ).comp fn = π := Subsingleton.elim _ _
  have h1 := congrArg (fun f : ZMod (p ^ m) →+* ZMod (p ^ (m - j)) ↦ f (s' + z)) hcomp
  have h2 := congrArg (fun f : ZMod (p ^ m) →+* ZMod (p ^ (m - j)) ↦ f (s + z)) hcomp
  dsimp only [RingHom.comp_apply] at h1 h2
  rw [← h1, ← h2]
  simp only [map_add, hz.2, add_zero, hy']

/-! ### Stabilizer Equivalence -/

/-- Exact lifting-the-exponent valuation for $(1 + p^r c)^{p^k} - 1$ ($r \ge 1$, $p$ odd,
$p \nmid c$). -/
private lemma exact_lte_one_add_prime_pow {p r : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hr : 1 ≤ r) {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) (k : ℕ) :
    ((p : ℤ) ^ (r + k)) ∣ (1 + (p : ℤ) ^ r * c) ^ (p ^ k) - 1 ∧
      ¬ ((p : ℤ) ^ (r + k + 1)) ∣ (1 + (p : ℤ) ^ r * c) ^ (p ^ k) - 1 := by
  have hp3 : 3 ≤ p := by obtain ⟨q, rfl⟩ := hp_odd; have := hp.two_le; omega
  have hp_ne : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  induction k with
  | zero =>
    simp only [add_zero, pow_zero, pow_one, add_sub_cancel_left]
    exact ⟨⟨c, rfl⟩, fun ⟨q, hq⟩ ↦
      hc ⟨q, mul_left_cancel₀ (pow_ne_zero r hp_ne) (by rw [hq, _root_.pow_succ']; ring)⟩⟩
  | succ k ih =>
    obtain ⟨⟨c_k, hc_k⟩, hndvd_k⟩ := ih
    have hc_k_ndvd : ¬ (p : ℤ) ∣ c_k := fun ⟨q, hq⟩ ↦
      hndvd_k ⟨q, by rw [hc_k, hq, _root_.pow_succ']; ring⟩
    have hpow_k : (1 + (p : ℤ) ^ r * c) ^ (p ^ k) = (p : ℤ) ^ (r + k) * c_k + 1 := by linarith
    have hpow_succ : (1 + (p : ℤ) ^ r * c) ^ (p ^ (k + 1)) - 1 =
        ((p : ℤ) ^ (r + k) * c_k + 1) ^ p - 1 := by rw [pow_succ, pow_mul, hpow_k]
    rw [hpow_succ, add_pow]
    have hp_sub1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.pos).symm
    set S : ℤ := ∑ i ∈ Finset.range (p - 1),
      ((p : ℤ) ^ (r + k) * c_k) ^ (i + 2) * 1 ^ (p - (i + 2)) * (p.choose (i + 2) : ℤ)
    have hsum_split : (∑ x ∈ Finset.range (p + 1),
          ((p : ℤ) ^ (r + k) * c_k) ^ x * 1 ^ (p - x) * (p.choose x : ℤ)) =
        S + (p : ℤ) ^ (r + k) * c_k * (p : ℤ) + 1 := by
      rw [Finset.sum_range_succ']
      conv_lhs => arg 1; arg 1; rw [hp_sub1]
      rw [Finset.sum_range_succ']
      simp [S]
    rw [hsum_split, show (S + (p : ℤ) ^ (r + k) * c_k * (p : ℤ) + 1) - 1 =
      (p : ℤ) ^ (r + k + 1) * c_k + S by rw [_root_.pow_succ']; ring]
    have hS_dvd : ((p : ℤ) ^ (r + k + 2)) ∣ S := by
      refine Finset.dvd_sum fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      set m := i + 2
      have hm2 : 2 ≤ m := by omega
      have hmp : m ≤ p := by omega
      rw [one_pow, mul_one, mul_pow]
      rcases eq_or_lt_of_le hmp with hmp_eq | hlt
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (by rw [← pow_mul]; exact pow_dvd_pow (p : ℤ) (by nlinarith)) _) _
      · have hch : p ∣ p.choose m := hp.dvd_choose_self (by omega) hlt
        have h1 : ((p : ℤ) ^ (r + k + 1)) ∣ ((p : ℤ) ^ (r + k)) ^ m := by
          rw [← pow_mul]; exact pow_dvd_pow (p : ℤ) (by nlinarith)
        rw [show r + k + 2 = (r + k + 1) + 1 by omega, _root_.pow_succ]
        exact mul_dvd_mul (dvd_mul_of_dvd_left h1 _) (Int.natCast_dvd_natCast.mpr hch)
    refine ⟨dvd_add ⟨c_k, rfl⟩ (dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) hS_dvd), ?_⟩
    intro hdiv
    obtain ⟨q, hq⟩ := _root_.dvd_sub hdiv hS_dvd
    rw [add_sub_cancel_right] at hq
    exact hc_k_ndvd ⟨q, mul_left_cancel₀ (pow_ne_zero _ hp_ne)
      (by rw [hq, _root_.pow_succ']; ring)⟩

/-- Equality under `ZMod.castHom` modulo $p^K$ ($K \le M$) in terms of integer divisibility. -/
private lemma zmod_castHom_eq_iff_pow_dvd {p M K : ℕ} (hp : p.Prime) (hKM : K ≤ M)
    (a b : ZMod (p ^ M)) :
    ZMod.castHom (pow_dvd_pow p hKM) (ZMod (p ^ K)) a =
      ZMod.castHom (pow_dvd_pow p hKM) (ZMod (p ^ K)) b ↔
    ((p : ℤ) ^ K) ∣ (a.val : ℤ) - (b.val : ℤ) := by
  have : NeZero (p ^ M) := ⟨pow_ne_zero M hp.ne_zero⟩
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
  set π := ZMod.castHom (pow_dvd_pow p hKM) (ZMod (p ^ K))
  have hcomp : π.comp (Int.castRingHom (ZMod (p ^ M))) =
      Int.castRingHom (ZMod (p ^ K)) := Subsingleton.elim _ _
  have ha := congrArg (fun f : ℤ →+* ZMod (p ^ K) ↦ f (a.val : ℤ)) hcomp
  have hb := congrArg (fun f : ℤ →+* ZMod (p ^ K) ↦ f (b.val : ℤ)) hcomp
  dsimp only [RingHom.comp_apply, Int.coe_castRingHom] at ha hb
  rw [Int.cast_natCast, ZMod.natCast_zmod_val] at ha hb
  rw [ha, hb]

/-- Any element $g \in (\mathbb{Z}/p^M\mathbb{Z})^\times$ with $g^{p^j} = 1$ ($1 \le j < M$)
reduces to $1$ modulo $p^{M - j}$. -/
private lemma zmod_castHom_eq_one_of_pow_prime_pow {p M j : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hj1 : 1 ≤ j) (hjM : j < M) (g : (ZMod (p ^ M))ˣ) (hg : g ^ (p ^ j) = 1) :
    ZMod.castHom (pow_dvd_pow p (Nat.sub_le M j)) (ZMod (p ^ (M - j)))
      (g : ZMod (p ^ M)) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hpM_gt1 : 1 < p ^ M := one_lt_pow₀ hp.one_lt (by omega)
  have : Fact (1 < p ^ M) := ⟨hpM_gt1⟩
  have : NeZero (p ^ M) := ⟨pow_ne_zero M hp.ne_zero⟩
  have : NeZero (p ^ (M - j)) := ⟨pow_ne_zero (M - j) hp.ne_zero⟩
  set π₁ := ZMod.castHom (by simpa using pow_dvd_pow p (by omega : 1 ≤ M) : p ∣ p ^ M) (ZMod p)
  have h1_pj : (π₁ (g : ZMod (p ^ M))) ^ (p ^ j) = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hg, Units.val_one, map_one]
  have h1_flt : (π₁ (g : ZMod (p ^ M))) ^ (p - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one (Units.map π₁.toMonoidHom g).isUnit.ne_zero
  have h1_eq : π₁ (g : ZMod (p ^ M)) = 1 := by
    have hcop : Nat.Coprime (p ^ j) (p - 1) :=
      ((Nat.coprime_self_sub_right hp.pos).mpr (Nat.coprime_one_right p)).pow_left j
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd
      (orderOf_dvd_of_pow_eq_one h1_pj) (orderOf_dvd_of_pow_eq_one h1_flt)))
  set G : ℤ := ((g : ZMod (p ^ M)).val : ℤ)
  have hG_cast : (G : ZMod (p ^ M)) = (g : ZMod (p ^ M)) := by simp [G]
  have hp_dvd_G : (p : ℤ) ∣ G - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one, sub_eq_zero]
    have hcomp : π₁.comp (Int.castRingHom (ZMod (p ^ M))) = Int.castRingHom (ZMod p) :=
      Subsingleton.elim _ _
    have hG1 := congrArg (fun f : ℤ →+* ZMod p ↦ f G) hcomp
    dsimp only [RingHom.comp_apply, Int.coe_castRingHom] at hG1
    rw [← hG1, hG_cast, h1_eq]
  have hMj_dvd : ((p : ℤ) ^ (M - j)) ∣ G - 1 := by
    rcases eq_or_ne (G - 1) 0 with h0 | hne
    · simp [h0]
    set r := padicValInt p (G - 1)
    have hr1 : 1 ≤ r :=
      (padicValInt_dvd_iff 1 (G - 1)).mp (by simpa using hp_dvd_G) |>.resolve_left hne
    obtain ⟨c, hc⟩ := padicValInt_dvd (G - 1)
    have hc_ndvd : ¬ (p : ℤ) ∣ c := fun ⟨q, hq⟩ ↦ by
      have hd : ((p : ℤ) ^ (r + 1)) ∣ G - 1 := ⟨q, by rw [hc, hq, _root_.pow_succ']; ring⟩
      have hle := (padicValInt_dvd_iff (r + 1) (G - 1)).mp hd |>.resolve_left hne
      omega
    have hG_eq : G = 1 + (p : ℤ) ^ r * c := by linarith
    have hM_dvd : ((p : ℤ) ^ M) ∣ G ^ (p ^ j) - 1 := by
      rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow,
        Int.cast_one, hG_cast, ← Units.val_pow_eq_pow_val, hg, Units.val_one, sub_self]
    have hlte := exact_lte_one_add_prime_pow hp hp_odd hr1 hc_ndvd j
    rw [← hG_eq] at hlte
    have hlt : M < r + j + 1 := by
      by_contra hle; exact hlte.2 (dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) hM_dvd)
    exact dvd_trans (pow_dvd_pow (p : ℤ) (by omega : M - j ≤ r)) ⟨c, hc⟩
  rw [← map_one (ZMod.castHom (pow_dvd_pow p (Nat.sub_le M j)) (ZMod (p ^ (M - j)))),
    zmod_castHom_eq_iff_pow_dvd hp (Nat.sub_le M j) (g : ZMod (p ^ M)) 1, ZMod.val_one (p ^ M)]
  exact hMj_dvd

/-- If an element $g$ of the stabilizer of $S \subseteq (\mathbb{Z}/p^M\mathbb{Z})^\times$ has
order divisible by $p^j$ ($1 \le j < M$), then `S.map Units.val` is $j$-balanced. -/
theorem isJBalanced_of_dvd_stabilizer {p M j : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hj1 : 1 ≤ j) (hjM : j < M) (S : Multiset (ZMod (p ^ M))ˣ)
    {g : (ZMod (p ^ M))ˣ} (hg_stab : g ∈ MulAction.stabilizer (ZMod (p ^ M))ˣ S)
    (hg_dvd : p ^ j ∣ orderOf g) :
    IsJBalanced p M j (S.map Units.val) := by
  classical
  have : NeZero (p ^ M) := ⟨pow_ne_zero M hp.ne_zero⟩
  refine ⟨by omega, fun s₀ s' hcast ↦ ?_⟩
  set π := ZMod.castHom (pow_dvd_pow p (Nat.sub_le M j)) (ZMod (p ^ (M - j)))
  have hdvd_s : ((p : ℤ) ^ (M - j)) ∣ (s'.val : ℤ) - (s₀.val : ℤ) :=
    (zmod_castHom_eq_iff_pow_dvd hp (Nat.sub_le M j) s' s₀).mp hcast
  have hunit_iff : IsUnit s' ↔ IsUnit s₀ := by
    rw [← ZMod.natCast_zmod_val s', ← ZMod.natCast_zmod_val s₀,
      ← Int.cast_natCast s'.val, ← Int.cast_natCast s₀.val,
      isUnit_intCast_zmod_prime_pow_iff hp (by omega : 1 ≤ M),
      isUnit_intCast_zmod_prime_pow_iff hp (by omega : 1 ≤ M)]
    have hp_dvd : (p : ℤ) ∣ (s'.val : ℤ) - (s₀.val : ℤ) :=
      dvd_trans (by simpa using pow_dvd_pow (p : ℤ) (by omega : 1 ≤ M - j)) hdvd_s
    exact not_congr ⟨fun h ↦ by have := _root_.dvd_sub h hp_dvd; rwa [sub_sub_cancel] at this,
      fun h ↦ by have := dvd_add h hp_dvd; rwa [add_sub_cancel] at this⟩
  by_cases hs₀ : IsUnit s₀
  · set u₀ := hs₀.unit
    obtain ⟨q, hq⟩ := hg_dvd
    set g₁ := g ^ q
    have hg₁_stab : g₁ ∈ MulAction.stabilizer (ZMod (p ^ M))ˣ S :=
      (MulAction.stabilizer (ZMod (p ^ M))ˣ S).pow_mem hg_stab q
    have hord_pos : 0 < orderOf g := orderOf_pos g
    have hq_pos : 0 < q :=
      Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hq; exact hord_pos.ne' hq
    have hord_g₁ : orderOf g₁ = p ^ j := by
      rw [orderOf_pow, hq, Nat.gcd_mul_left_left, Nat.mul_div_cancel _ hq_pos]
    have hg₁_cast : π (g₁ : ZMod (p ^ M)) = 1 :=
      zmod_castHom_eq_one_of_pow_prime_pow hp hp_odd hj1 hjM g₁ (hord_g₁ ▸ pow_orderOf_eq_one g₁)
    let orb : ℕ → ZMod (p ^ M) := fun m ↦ ((g₁ ^ m * u₀ : (ZMod (p ^ M))ˣ) : ZMod (p ^ M))
    set F : Finset (ZMod (p ^ M)) := Finset.univ.filter (fun z ↦ π z = π s₀)
    have himg_sub : (Finset.range (p ^ j)).image orb ⊆ F := fun z hz ↦ by
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hz
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [orb]
      rw [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, hg₁_cast, one_pow, one_mul,
        IsUnit.unit_spec]
    have hinj : Set.InjOn orb (Finset.range (p ^ j)) := fun m₁ hm₁ m₂ hm₂ heq ↦ by
      rw [Finset.mem_coe, Finset.mem_range] at hm₁ hm₂
      have heq_u := mul_right_cancel (Units.ext heq)
      exact pow_injOn_Iio_orderOf (hord_g₁ ▸ hm₁) (hord_g₁ ▸ hm₂) heq_u
    have hF_le : F.card ≤ p ^ j := by
      let liftMap : ℕ → ZMod (p ^ M) :=
        fun k ↦ s₀ + (p : ZMod (p ^ M)) ^ (M - j) * (k : ZMod (p ^ M))
      have hF_sub : F ⊆ (Finset.range (p ^ j)).image liftMap := fun z hz ↦ by
        rw [Finset.mem_filter] at hz
        obtain ⟨c, hc⟩ := (zmod_castHom_eq_iff_pow_dvd hp (Nat.sub_le M j) z s₀).mp hz.2
        have hpj_pos : (0 : ℤ) < (p : ℤ) ^ j := pow_pos (by exact_mod_cast hp.pos) j
        set k : ℕ := c.natMod (p ^ j)
        have hk_lt : k < p ^ j := Int.natMod_lt (pow_ne_zero j hp.ne_zero)
        have hk_eq : (k : ℤ) = c % ((p : ℤ) ^ j) := by
          have := Int.toNat_of_nonneg (Int.emod_nonneg c hpj_pos.ne')
          simpa [k, Int.natMod] using this
        have hk_dvd : ((p : ℤ) ^ j) ∣ c - (k : ℤ) :=
          ⟨c / (p : ℤ) ^ j, by
            have hdiv := Int.mul_ediv_add_emod c ((p : ℤ) ^ j)
            linarith⟩
        have hM_dvd : ((p : ℤ) ^ M) ∣
            (z.val : ℤ) - ((s₀.val : ℤ) + (p : ℤ) ^ (M - j) * (k : ℤ)) := by
          have hid : (z.val : ℤ) - ((s₀.val : ℤ) + (p : ℤ) ^ (M - j) * (k : ℤ)) =
              (p : ℤ) ^ (M - j) * (c - (k : ℤ)) := by linear_combination hc
          rw [hid]
          conv_lhs => rw [show M = (M - j) + j by omega, pow_add]
          exact mul_dvd_mul_left ((p : ℤ) ^ (M - j)) hk_dvd
        rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hM_dvd
        simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
          ZMod.natCast_zmod_val, sub_eq_zero] at hM_dvd
        have hlift : liftMap k = z := hM_dvd.symm
        exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk_lt, hlift⟩
      exact le_trans (Finset.card_le_card hF_sub)
        (le_trans Finset.card_image_le (by rw [Finset.card_range]))
    have himg_eq : (Finset.range (p ^ j)).image orb = F :=
      Finset.eq_of_subset_of_card_le himg_sub
        (by rw [Finset.card_image_of_injOn hinj, Finset.card_range]; exact hF_le)
    have hs'_F : s' ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ s', hcast⟩
    rw [← himg_eq] at hs'_F
    obtain ⟨m, _, hm_eq⟩ := Finset.mem_image.mp hs'_F
    have hgm_stab : g₁ ^ m • S = S :=
      (MulAction.stabilizer (ZMod (p ^ M))ˣ S).pow_mem hg₁_stab m
    rw [← hm_eq]
    dsimp only [orb]
    have hsmul : (g₁ ^ m * ·) = fun x : (ZMod (p ^ M))ˣ ↦ g₁ ^ m • x := rfl
    rw [Multiset.count_map_eq_count' Units.val S Units.val_injective,
      ← show (u₀ : ZMod (p ^ M)) = s₀ from IsUnit.unit_spec hs₀,
      Multiset.count_map_eq_count' Units.val S Units.val_injective,
      (Multiset.count_map_eq_count' (g₁ ^ m * ·) S (mul_right_injective (g₁ ^ m)) u₀).symm,
      hsmul, ← smul_multiset_eq_map, hgm_stab]
  · have hs' : ¬ IsUnit s' := fun h ↦ hs₀ (hunit_iff.mp h)
    have hzero : ∀ z : ZMod (p ^ M), ¬ IsUnit z → (S.map Units.val).count z = 0 := fun z hz ↦
      Multiset.count_eq_zero.mpr fun hmem ↦ by
        obtain ⟨u, _, rfl⟩ := Multiset.mem_map.mp hmem
        exact hz u.isUnit
    rw [hzero s' hs', hzero s₀ hs₀]

/-- If `S.map Units.val` is $j$-balanced ($1 \le j < M$), then every
$g \in (\mathbb{Z}/p^M\mathbb{Z})^\times$ with $g^{p^j} = 1$ lies in the stabilizer of $S$. -/
theorem mul_mem_stabilizer_of_isJBalanced {p M j : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hj1 : 1 ≤ j) (hjM : j < M) (S : Multiset (ZMod (p ^ M))ˣ)
    (hS : IsJBalanced p M j (S.map Units.val))
    {g : (ZMod (p ^ M))ˣ} (hg : g ^ (p ^ j) = 1) :
    g ∈ MulAction.stabilizer (ZMod (p ^ M))ˣ S := by
  have hg_cast := zmod_castHom_eq_one_of_pow_prime_pow hp hp_odd hj1 hjM g hg
  change g • S = S
  ext u
  have hinj : Function.Injective (g * ·) := mul_right_injective g
  have hsmul : (fun x : (ZMod (p ^ M))ˣ ↦ g • x) = (g * ·) := rfl
  rw [smul_multiset_eq_map, hsmul]
  conv_lhs => rw [show u = g * (g⁻¹ * u) by simp]
  rw [Multiset.count_map_eq_count' (g * ·) S hinj (g⁻¹ * u),
    ← Multiset.count_map_eq_count' Units.val S Units.val_injective (g⁻¹ * u),
    ← Multiset.count_map_eq_count' Units.val S Units.val_injective u]
  refine hS.2 (u : ZMod (p ^ M)) ((g⁻¹ * u : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)) ?_
  set π := ZMod.castHom (pow_dvd_pow p (Nat.sub_le M j)) (ZMod (p ^ (M - j)))
  have hginv : π (g⁻¹ : (ZMod (p ^ M))ˣ) = 1 := by
    calc π (g⁻¹ : (ZMod (p ^ M))ˣ)
        = π (g⁻¹ : (ZMod (p ^ M))ˣ) * π (g : (ZMod (p ^ M))ˣ) := by rw [hg_cast, mul_one]
      _ = π ((g⁻¹ * g : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)) := by rw [← map_mul, ← Units.val_mul]
      _ = 1 := by simp
  rw [Units.val_mul, map_mul, hginv, one_mul]

/-- If `S.map Units.val` is $j$-balanced ($1 \le j < M$), then there exists an element
$g \in \mathrm{Stab}(S)$ of exact order $p^j$. -/
theorem exists_orderOf_mem_stabilizer_of_isJBalanced {p M j : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hj1 : 1 ≤ j) (hjM : j < M) (S : Multiset (ZMod (p ^ M))ˣ)
    (hS : IsJBalanced p M j (S.map Units.val)) :
    ∃ g ∈ MulAction.stabilizer (ZMod (p ^ M))ˣ S, orderOf g = p ^ j := by
  have hcop : (1 + p ^ (M - j)).Coprime (p ^ M) := by
    rw [Nat.coprime_pow_right_iff (by omega : 0 < M), Nat.coprime_comm, hp.coprime_iff_not_dvd]
    rintro ⟨q, hq⟩
    have hsub := Nat.dvd_sub ⟨q, hq⟩ (dvd_pow_self p (by omega : M - j ≠ 0))
    rw [Nat.add_sub_cancel] at hsub
    exact hp.not_dvd_one hsub
  set g : (ZMod (p ^ M))ˣ := ZMod.unitOfCoprime (1 + p ^ (M - j)) hcop
  have hg_val : (g : ZMod (p ^ M)) = 1 + (p : ZMod (p ^ M)) ^ (M - j) := by simp [g]
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hg_pow : g ^ (p ^ j) = 1 := by
    ext
    rw [Units.val_pow_eq_pow_val, Units.val_one, hg_val]
    have hlte := (exact_lte_one_add_prime_pow hp hp_odd (by omega : 1 ≤ M - j)
      (by simpa using hp_int.not_dvd_one) j).1
    rw [mul_one, show M - j + j = M by omega, ← Nat.cast_pow,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hlte
    push_cast at hlte
    exact sub_eq_zero.mp hlte
  have hg_prev : g ^ (p ^ (j - 1)) ≠ 1 := by
    intro heq
    have hval_eq := congrArg Units.val heq
    rw [Units.val_pow_eq_pow_val, Units.val_one, hg_val] at hval_eq
    have hlte := (exact_lte_one_add_prime_pow hp hp_odd (by omega : 1 ≤ M - j)
      (by simpa using hp_int.not_dvd_one) (j - 1)).2
    rw [mul_one, show M - j + (j - 1) + 1 = M by omega] at hlte
    apply hlte
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.mpr hval_eq
  have hord : orderOf g = p ^ j := by
    obtain ⟨i, hi_le, hi_eq⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hg_pow)
    rcases eq_or_lt_of_le hi_le with rfl | hi_lt
    · exact hi_eq
    · exfalso; apply hg_prev
      exact orderOf_dvd_iff_pow_eq_one.mp (hi_eq ▸ pow_dvd_pow p (by omega))
  exact ⟨g, mul_mem_stabilizer_of_isJBalanced hp hp_odd hj1 hjM S hS hg_pow, hord⟩

end Papers.arxiv_2305_05522
