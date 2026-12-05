module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Gaitanas, "On subset sums of
   $\mathbb{Z}_n^{\times}$ which are equally distributed modulo $n$", arXiv:2304.14141 (v1),
   https://arxiv.org/abs/2304.14141, DOI: https://doi.org/10.1007/s00013-023-01853-2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Papers.arxiv_2304_14141.ChatterjeeDhillonPart2Analytic

import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Group-Theoretic and Quadratic-Reciprocity Helpers for Theorem 2.2, Part 2

This module provides the finite abelian group theory, Chinese Remainder Theorem, cyclic
prime-power unit group, and Legendre-symbol infrastructure needed to classify odd integers $q \ge 3$
satisfying `AllPrimeComplementsGenerated q` in `ChatterjeeDhillonPart2.lean`.

## Main declarations

- `Papers.arxiv_2304_14141.totient_prime_pow_div_two_odd_iff`
- `Papers.arxiv_2304_14141.legendreSym_of_isPrimitiveRootMod`
- `Papers.arxiv_2304_14141.legendreSym_of_isSemiPrimitiveRootMod`
- `Papers.arxiv_2304_14141.closure_primePow_eq_top_iff`
- `Papers.arxiv_2304_14141.unitsProdEquiv_closure_top_iff`
- `Papers.arxiv_2304_14141.closure_prod_primePow_imp`
- `Papers.arxiv_2304_14141.closure_prod_primePow_of_three_mod_four`
- `Papers.arxiv_2304_14141.primeFactors_card_le_three_of_allPrimeComplementsGenerated`

## Source correspondence

- `main.tex` (`arXiv:2304.14141v1`), lines 102–110
  (Theorem 2.2, Part 2): group-theoretic and Legendre-symbol lemmas underlying the
  repaired classification.
-/

public section

open PaperLib

namespace Papers.arxiv_2304_14141

section GroupTheoryHelpers

private lemma card_closure_pair_le_two_mul_orderOf {G : Type*} [CommGroup G] [Finite G]
    (s x : G) (hs : s ^ 2 = 1) :
    Nat.card (Subgroup.closure ({s, x} : Set G)) ≤ 2 * orderOf x := by
  classical
  let f : Bool × Fin (orderOf x) → G := fun p ↦ if p.1 then s * x ^ (p.2 : ℕ) else x ^ (p.2 : ℕ)
  have hsub : (Subgroup.closure ({s, x} : Set G) : Set G) ⊆ Set.range f := by
    let K : Subgroup G :=
      { carrier := Set.range f
        mul_mem' := by
          rintro _ _ ⟨⟨b₁, k₁⟩, rfl⟩ ⟨⟨b₂, k₂⟩, rfl⟩
          have hord_pos : 0 < orderOf x := orderOf_pos x
          let k : Fin (orderOf x) := ⟨((k₁ : ℕ) + (k₂ : ℕ)) % orderOf x, Nat.mod_lt _ hord_pos⟩
          have hpow : x ^ (k₁ : ℕ) * x ^ (k₂ : ℕ) = x ^ (k : ℕ) := by
            rw [← pow_add, ← pow_mod_orderOf]
          refine ⟨(xor b₁ b₂, k), ?_⟩
          cases b₁ <;> cases b₂ <;> dsimp only [f]
          · simp only [Bool.xor_false, Bool.false_eq_true, ↓reduceIte, hpow]
          · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte, ← hpow, mul_left_comm]
          · simp only [Bool.true_xor, Bool.not_false, Bool.false_eq_true, ↓reduceIte, ← hpow,
              mul_assoc]
          · simp only [Bool.xor_self, Bool.false_eq_true, ↓reduceIte]
            calc x ^ (k : ℕ) = 1 * (x ^ (k₁ : ℕ) * x ^ (k₂ : ℕ)) := by rw [one_mul, hpow]
              _ = s ^ 2 * (x ^ (k₁ : ℕ) * x ^ (k₂ : ℕ)) := by rw [hs]
              _ = s * x ^ (k₁ : ℕ) * (s * x ^ (k₂ : ℕ)) := by rw [sq]; ac_rfl
        one_mem' := ⟨(false, ⟨0, orderOf_pos x⟩), by simp [f]⟩
        inv_mem' := by
          rintro _ ⟨⟨b, k⟩, rfl⟩
          have hord_pos : 0 < orderOf x := orderOf_pos x
          let k' : Fin (orderOf x) := ⟨(orderOf x - (k : ℕ)) % orderOf x, Nat.mod_lt _ hord_pos⟩
          have hpow : x ^ (k : ℕ) * x ^ (k' : ℕ) = 1 := by
            rw [← pow_add, ← pow_mod_orderOf]
            have hmod : ((k : ℕ) + (orderOf x - (k : ℕ)) % orderOf x) % orderOf x = 0 := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_sub_of_le k.isLt.le,
                Nat.mod_self]
            rw [hmod, pow_zero]
          have hinv_x : (x ^ (k : ℕ))⁻¹ = x ^ (k' : ℕ) := inv_eq_of_mul_eq_one_right hpow
          have hinv_s : s⁻¹ = s := inv_eq_of_mul_eq_one_right (by simpa [sq] using hs)
          refine ⟨(b, k'), ?_⟩
          cases b <;> dsimp only [f]
          · simp only [Bool.false_eq_true, ↓reduceIte, hinv_x]
          · simp only [↓reduceIte, mul_inv, hinv_s, hinv_x] }
    change (Subgroup.closure ({s, x} : Set G) : Set G) ⊆ K
    rw [SetLike.coe_subset_coe, Subgroup.closure_le]
    rintro y (hy | hy)
    · rw [hy]; exact ⟨(true, ⟨0, orderOf_pos x⟩), by simp [f]⟩
    · rw [hy]
      refine ⟨(false, ⟨1 % orderOf x, Nat.mod_lt _ (orderOf_pos x)⟩), ?_⟩
      dsimp only [f]
      have hpow1 : x ^ (1 % orderOf x) = x := by rw [pow_mod_orderOf, pow_one]
      simp only [Bool.false_eq_true, ↓reduceIte, hpow1]
  calc Nat.card (Subgroup.closure ({s, x} : Set G))
      ≤ Nat.card (Set.range f) := Nat.card_mono (Set.toFinite _) hsub
    _ ≤ Nat.card (Bool × Fin (orderOf x)) := Finite.card_range_le f
    _ = 2 * orderOf x := by simp

private lemma card_closure_pair_eq_two_mul_orderOf {G : Type*} [CommGroup G] [Finite G]
    (s x : G) (hs : s ^ 2 = 1) (hs_not : s ∉ Subgroup.zpowers x) :
    Nat.card (Subgroup.closure ({s, x} : Set G)) = 2 * orderOf x := by
  classical
  refine le_antisymm (card_closure_pair_le_two_mul_orderOf s x hs) ?_
  let f : Bool × Fin (orderOf x) → Subgroup.closure ({s, x} : Set G) := fun p ↦
    if p.1 then
      ⟨s * x ^ (p.2 : ℕ), Subgroup.mul_mem _ (Subgroup.subset_closure (Set.mem_insert _ _))
        (Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)) _)⟩
    else
      ⟨x ^ (p.2 : ℕ),
        Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)) _⟩
  have hinj : Function.Injective f := by
    rintro ⟨b₁, k₁⟩ ⟨b₂, k₂⟩ h
    have hval := congrArg Subtype.val h
    cases b₁ <;> cases b₂ <;> dsimp only [f] at hval
    · simp only [Bool.false_eq_true, ↓reduceIte] at hval
      exact Prod.ext rfl (Fin.ext (pow_injOn_Iio_orderOf k₁.isLt k₂.isLt hval))
    · simp only [Bool.false_eq_true, ↓reduceIte] at hval
      exfalso
      have hs_eq : s = x ^ ((k₁ : ℤ) - (k₂ : ℤ)) := by
        rw [zpow_sub, zpow_natCast, zpow_natCast, hval]; group
      exact hs_not ⟨(k₁ : ℤ) - (k₂ : ℤ), hs_eq.symm⟩
    · simp only [Bool.false_eq_true, ↓reduceIte] at hval
      exfalso
      have hs_eq : s = x ^ ((k₂ : ℤ) - (k₁ : ℤ)) := by
        rw [zpow_sub, zpow_natCast, zpow_natCast, ← hval]; group
      exact hs_not ⟨(k₂ : ℤ) - (k₁ : ℤ), hs_eq.symm⟩
    · simp only [↓reduceIte] at hval
      exact Prod.ext rfl (Fin.ext (pow_injOn_Iio_orderOf k₁.isLt k₂.isLt (mul_left_cancel hval)))
  calc 2 * orderOf x = Nat.card (Bool × Fin (orderOf x)) := by simp
    _ ≤ Nat.card (Subgroup.closure ({s, x} : Set G)) := Nat.card_le_card_of_injective f hinj

private lemma closure_pair_eq_top_of_card {G : Type*} [CommGroup G] [Finite G]
    (s x : G) (hs : s ^ 2 = 1) (hs_not : s ∉ Subgroup.zpowers x)
    (hcard : 2 * orderOf x = Nat.card G) :
    Subgroup.closure ({s, x} : Set G) = ⊤ := by
  have : Fintype G := Fintype.ofFinite G
  have h := card_closure_pair_eq_two_mul_orderOf s x hs hs_not
  rw [hcard] at h
  exact Subgroup.eq_top_of_card_eq _ (by simpa [Nat.card_eq_fintype_card] using h)

private lemma orderOf_zpow_dvd_self {G : Type*} [Group G] (x : G) (k : ℤ) :
    orderOf (x ^ k) ∣ orderOf x := by
  refine orderOf_dvd_of_pow_eq_one ?_
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]

private lemma neg_one_pow_two_units (n : ℕ) : (-1 : (ZMod n)ˣ) ^ 2 = 1 := by
  apply Units.ext; simp

private lemma neg_one_ne_one_units {n : ℕ} (hn : 3 ≤ n) : (-1 : (ZMod n)ˣ) ≠ 1 := by
  intro h
  have h1 : (-1 : ZMod n) = (1 : ZMod n) := congrArg Units.val h
  have h2 : (2 : ZMod n) = 0 := by linear_combination -h1
  have hndvd : ¬ n ∣ 2 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  exact hndvd ((ZMod.natCast_eq_zero_iff 2 n).mp h2)

private lemma orderOf_neg_one_units {n : ℕ} (hn : 3 ≤ n) : orderOf (-1 : (ZMod n)ˣ) = 2 := by
  rw [orderOf_eq_iff (by omega : 0 < 2)]
  refine ⟨neg_one_pow_two_units n, ?_⟩
  intro m hm2 hm0
  have hm1 : m = 1 := by omega
  subst hm1; rw [pow_one]; exact neg_one_ne_one_units hn

private lemma prime_pow_three_le {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : 1 ≤ a) :
    3 ≤ p ^ a := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  calc 3 ≤ p := hp3
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha

/-- For an odd prime $p$ and $a \ge 1$, the half-totient $\varphi(p^a)/2$ is odd iff
$p \equiv 3 \pmod{4}$. -/
theorem totient_prime_pow_div_two_odd_iff {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : 1 ≤ a) :
    Odd ((p ^ a).totient / 2) ↔ p % 4 = 3 := by
  rw [Nat.totient_prime_pow hp (by omega)]
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hpow_odd : Odd (p ^ (a - 1)) := Odd.pow (hp.odd_of_ne_two hp2)
  have hdiv : p ^ (a - 1) * (p - 1) / 2 = p ^ (a - 1) * ((p - 1) / 2) := by
    rw [Nat.mul_div_assoc _ (by omega : 2 ∣ p - 1)]
  rw [hdiv, Nat.odd_mul]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨hpow_odd, ?_⟩⟩
  · have h2 : ((p - 1) / 2) % 2 = 1 := Nat.odd_iff.mp h.2; omega
  · rw [Nat.odd_iff]; omega

private lemma isSquare_iff_orderOf_dvd_half_of_isCyclic {G : Type*} [CommGroup G] [Fintype G]
    [IsCyclic G] {m : ℕ} (hm : 0 < m) (hcard : Fintype.card G = 2 * m) (x : G) :
    IsSquare x ↔ orderOf x ∣ m := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hord_g : orderOf g = 2 * m := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard]
  constructor
  · rintro ⟨y, rfl⟩
    rw [orderOf_dvd_iff_pow_eq_one, ← sq, ← pow_mul, ← hcard]
    exact pow_card_eq_one
  · intro hdvd
    obtain ⟨k, hk⟩ := hg x
    dsimp only at hk
    have hk_pow : g ^ (k * (m : ℤ)) = 1 := by
      rw [zpow_mul, hk, zpow_natCast, orderOf_dvd_iff_pow_eq_one.mp hdvd]
    have h2m_dvd : ((2 * m : ℕ) : ℤ) ∣ k * (m : ℤ) := by
      rw [← hord_g]; exact orderOf_dvd_iff_zpow_eq_one.mpr hk_pow
    have h2_dvd : (2 : ℤ) ∣ k := by
      rcases h2m_dvd with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have hm_ne : (m : ℤ) ≠ 0 := by omega
      apply mul_right_cancel₀ hm_ne
      calc k * (m : ℤ) = (2 * m : ℕ) * t := ht
        _ = (2 * t) * (m : ℤ) := by push_cast; ring
    rcases h2_dvd with ⟨r, rfl⟩
    exact ⟨g ^ r, by rw [← hk, mul_comm, zpow_mul, zpow_two]⟩

private lemma neg_one_pow_eq_of_isCyclic_primePow {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : 1 ≤ a) (x : (ZMod (p ^ a))ˣ) (hord : orderOf x = (p ^ a).totient) :
    x ^ ((p ^ a).totient / 2) = -1 := by
  have : IsCyclic (ZMod (p ^ a))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 a
  have hpa3 : 3 ≤ p ^ a := prime_pow_three_le hp hp2 ha
  have : NeZero (p ^ a) := ⟨by omega⟩
  obtain ⟨m, hm⟩ := Nat.totient_even (by omega : 2 < p ^ a)
  have hm_eq : (p ^ a).totient / 2 = m := by omega
  have hx_gen : ∀ y : (ZMod (p ^ a))ˣ, y ∈ Subgroup.zpowers x := by
    have htop : Subgroup.zpowers x = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by
        rw [Nat.card_zpowers, hord, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient])
    intro y; rw [htop]; exact Subgroup.mem_top y
  obtain ⟨k, hk⟩ := hx_gen (-1 : (ZMod (p ^ a))ˣ)
  dsimp only at hk
  have hk2 : x ^ (k * 2) = 1 := by
    rw [zpow_mul, hk, zpow_two, neg_one_mul, neg_neg]
  have hord_dvd : ((2 * m : ℕ) : ℤ) ∣ k * 2 := by
    rw [show 2 * m = orderOf x by omega]; exact orderOf_dvd_iff_zpow_eq_one.mpr hk2
  have hm_dvd : (m : ℤ) ∣ k := by
    rcases hord_dvd with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have h2m : ((2 * m : ℕ) : ℤ) = 2 * (m : ℤ) := by push_cast; ring
    rw [h2m] at ht
    linarith
  rcases hm_dvd with ⟨t, rfl⟩
  have ht_odd : t % 2 = 1 := by
    by_contra ht_ev
    have h2t : (2 : ℤ) ∣ t := by omega
    rcases h2t with ⟨r, rfl⟩
    have h1 : (-1 : (ZMod (p ^ a))ˣ) = 1 := by
      rw [← hk, show (m : ℤ) * (2 * r) = ((2 * m : ℕ) : ℤ) * r by push_cast; ring,
        zpow_mul, zpow_natCast, show 2 * m = orderOf x by omega, pow_orderOf_eq_one, one_zpow]
    exact neg_one_ne_one_units hpa3 h1
  rw [hm_eq, ← hk]
  have ht_split : t = 2 * (t / 2) + 1 := by omega
  conv_rhs => rw [ht_split]
  rw [mul_add, mul_one, zpow_add,
    show (m : ℤ) * (2 * (t / 2)) = ((2 * m : ℕ) : ℤ) * (t / 2) by push_cast; ring,
    zpow_mul, zpow_natCast, show 2 * m = orderOf x by omega, pow_orderOf_eq_one, one_zpow,
    one_mul, zpow_natCast]

private lemma isSquare_unit_primePow_iff_isSquare_prime {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : 1 ≤ a) (u : (ZMod (p ^ a))ˣ) :
    IsSquare u ↔ IsSquare (((u : ZMod (p ^ a)).val : ℕ) : ZMod p) := by
  have : NeZero (p ^ a) := ⟨(pow_pos hp.pos a).ne'⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have hdvd : p ∣ p ^ a := dvd_pow_self p (by omega)
  have hmap_val : (ZMod.unitsMap hdvd u : ZMod p) = ((u : ZMod (p ^ a)).val : ZMod p) := by
    change ZMod.castHom hdvd (ZMod p) (u : ZMod (p ^ a)) = _
    have h1 : ZMod.castHom hdvd (ZMod p) (((u : ZMod (p ^ a)).val : ℕ) : ZMod (p ^ a)) =
        ((u : ZMod (p ^ a)).val : ZMod p) := map_natCast _ _
    rwa [ZMod.natCast_zmod_val] at h1
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨(ZMod.unitsMap hdvd v : ZMod p), by rw [← hmap_val, map_mul, Units.val_mul]⟩
  · intro hsq
    have hsq_u : IsSquare (ZMod.unitsMap hdvd u) := by
      rcases hsq with ⟨y, hy⟩
      have hy_ne : y ≠ 0 := fun hy0 ↦ by
        rw [hy0, mul_zero] at hy; exact (ZMod.unitsMap hdvd u).ne_zero (hmap_val.trans hy)
      rcases isUnit_iff_ne_zero.mpr hy_ne with ⟨vy, rfl⟩
      exact ⟨vy, Units.ext (by rw [Units.val_mul, hmap_val, hy])⟩
    have : IsCyclic (ZMod (p ^ a))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 a
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod (p ^ a))ˣ)
    obtain ⟨k, hk⟩ := hg u
    dsimp only at hk
    have hgp_gen : ∀ y : (ZMod p)ˣ, y ∈ Subgroup.zpowers (ZMod.unitsMap hdvd g) := by
      intro y
      obtain ⟨w, rfl⟩ := ZMod.unitsMap_surjective hdvd y
      obtain ⟨j, hj⟩ := hg w
      dsimp only at hj
      exact ⟨j, by dsimp only; rw [← map_zpow, hj]⟩
    have hord_gp : orderOf (ZMod.unitsMap hdvd g) = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hgp_gen, Nat.card_eq_fintype_card,
        ZMod.card_units_eq_totient, Nat.totient_prime hp]
    rcases hsq_u with ⟨w, hw⟩
    obtain ⟨j, hj⟩ := hgp_gen w
    dsimp only at hj
    have heq : (ZMod.unitsMap hdvd g) ^ (k - 2 * j) = 1 := by
      rw [zpow_sub, show (2 : ℤ) * j = j * 2 by ring, zpow_mul, hj, zpow_two, ← map_zpow, hk,
        hw, mul_inv_cancel]
    have hdiv : ((p - 1 : ℕ) : ℤ) ∣ k - 2 * j := by
      rw [← hord_gp]; exact orderOf_dvd_iff_zpow_eq_one.mpr heq
    have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    have h2_dvd_pm1 : (2 : ℤ) ∣ ((p - 1 : ℕ) : ℤ) := by
      have : 2 ∣ p - 1 := by omega
      exact_mod_cast this
    have h2_dvd_k : (2 : ℤ) ∣ k := by
      rcases h2_dvd_pm1.trans hdiv with ⟨t, ht⟩
      exact ⟨t + j, by linarith⟩
    rcases h2_dvd_k with ⟨r, rfl⟩
    exact ⟨g ^ r, by rw [← hk, mul_comm, zpow_mul, zpow_two]⟩

private lemma legendreSym_eq_one_iff_orderOf_dvd_half {p q a : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (ha : 1 ≤ a) (hcop : q.Coprime (p ^ a)) :
    legendreSym p (q : ℤ) = 1 ↔ orderOf (ZMod.unitOfCoprime q hcop) ∣ (p ^ a).totient / 2 := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ a) := ⟨(pow_pos hp.pos a).ne'⟩
  have : IsCyclic (ZMod (p ^ a))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 a
  have hpa3 : 3 ≤ p ^ a := prime_pow_three_le hp hp2 ha
  obtain ⟨m, hm⟩ := Nat.totient_even (by omega : 2 < p ^ a)
  have hm_pos : 0 < m := by have := Nat.totient_pos.mpr (by omega : 0 < p ^ a); omega
  have hm_eq : (p ^ a).totient / 2 = m := by omega
  have hcard : Fintype.card (ZMod (p ^ a))ˣ = 2 * m := by
    rw [ZMod.card_units_eq_totient]; omega
  have hcop_p : q.Coprime p := (Nat.coprime_pow_right_iff (by omega : 0 < a) q p).mp hcop
  have hq_ne0 : ((q : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
    exact fun hdvd ↦ hp.not_dvd_one (hcop_p ▸ Nat.dvd_gcd hdvd dvd_rfl)
  rw [legendreSym.eq_one_iff p hq_ne0, Int.cast_natCast, hm_eq,
    ← isSquare_iff_orderOf_dvd_half_of_isCyclic hm_pos hcard,
    isSquare_unit_primePow_iff_isSquare_prime hp hp2 ha]
  have hval_mod : (((ZMod.unitOfCoprime q hcop : (ZMod (p ^ a))ˣ) : ZMod (p ^ a)).val : ZMod p) =
      (q : ZMod p) := by
    have hdvd : p ∣ p ^ a := dvd_pow_self p (by omega)
    rw [ZMod.coe_unitOfCoprime]
    have hcast : ZMod.castHom hdvd (ZMod p) ((q : ZMod (p ^ a)).val : ZMod (p ^ a)) =
        ZMod.castHom hdvd (ZMod p) (q : ZMod (p ^ a)) := by rw [ZMod.natCast_zmod_val]
    simpa only [map_natCast] using hcast
  rw [hval_mod]

private lemma orderOf_unitOfCoprime_eq_orderOf_nat {q n : ℕ} (hcop : q.Coprime n) :
    orderOf (ZMod.unitOfCoprime q hcop) = orderOf (q : ZMod n) := by
  rw [← orderOf_units (y := ZMod.unitOfCoprime q hcop), ZMod.coe_unitOfCoprime]

private lemma isPrimitiveRootMod_nat_iff {q n : ℕ} (hcop : q.Coprime n) :
    IsPrimitiveRootMod q n ↔ orderOf (ZMod.unitOfCoprime q hcop) = n.totient := by
  rw [isPrimitiveRootMod_iff, orderOf_unitOfCoprime_eq_orderOf_nat hcop]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hcop, h⟩⟩

private lemma isSemiPrimitiveRootMod_nat_iff {q n : ℕ} (hn : 3 ≤ n) (hcop : q.Coprime n) :
    ZMod.IsSemiPrimitiveRootMod (q : ℤ) n ↔
      orderOf (ZMod.unitOfCoprime q hcop) = n.totient / 2 := by
  rw [ZMod.isSemiPrimitiveRootMod_iff_orderOf_eq hn, Int.cast_natCast,
    orderOf_unitOfCoprime_eq_orderOf_nat hcop]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Nat.isCoprime_iff_coprime.mpr hcop, h⟩⟩

/-- A primitive root modulo $p^a$ (for odd prime $p$ and $a \ge 1$) is a quadratic non-residue
modulo $p$. -/
theorem legendreSym_of_isPrimitiveRootMod {p q a : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (ha : 1 ≤ a) (hcop : q.Coprime (p ^ a)) (hprim : IsPrimitiveRootMod q (p ^ a)) :
    legendreSym p (q : ℤ) = -1 := by
  have hp : p.Prime := Fact.out
  have hcop_p : q.Coprime p := (Nat.coprime_pow_right_iff (by omega : 0 < a) q p).mp hcop
  have hq_ne0 : ((q : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
    exact fun hdvd ↦ hp.not_dvd_one (hcop_p ▸ Nat.dvd_gcd hdvd dvd_rfl)
  rw [legendreSym.eq_neg_one_iff_not_one p hq_ne0,
    legendreSym_eq_one_iff_orderOf_dvd_half hp2 ha hcop,
    (isPrimitiveRootMod_nat_iff hcop).mp hprim]
  intro hdvd
  have hpa3 : 3 ≤ p ^ a := prime_pow_three_le hp hp2 ha
  have htot_pos : 0 < (p ^ a).totient := Nat.totient_pos.mpr (by omega)
  obtain ⟨m, hm⟩ := Nat.totient_even (by omega : 2 < p ^ a)
  have hle := Nat.le_of_dvd (by omega) hdvd
  omega

/-- A semi-primitive root modulo $p^a$ (for odd prime $p$ and $a \ge 1$) is a quadratic residue
modulo $p$. -/
theorem legendreSym_of_isSemiPrimitiveRootMod {p q a : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (ha : 1 ≤ a) (hcop : q.Coprime (p ^ a))
    (hsemi : ZMod.IsSemiPrimitiveRootMod (q : ℤ) (p ^ a)) :
    legendreSym p (q : ℤ) = 1 := by
  have hp : p.Prime := Fact.out
  rw [legendreSym_eq_one_iff_orderOf_dvd_half hp2 ha hcop,
    (isSemiPrimitiveRootMod_nat_iff (prime_pow_three_le hp hp2 ha) hcop).mp hsemi]

/-- For an odd prime power $p^a$ ($a \ge 1$), the subgroup $\langle -1, q \rangle$ equals
$(\mathbb{Z}/p^a\mathbb{Z})^{\times}$ iff $q$ is a primitive root modulo $p^a$, or
$p \equiv 3 \pmod 4$ and $q$ is a semi-primitive root modulo $p^a$. -/
theorem closure_primePow_eq_top_iff {p q a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : 1 ≤ a)
    (hcop : q.Coprime (p ^ a)) :
    Subgroup.closure ({(-1 : (ZMod (p ^ a))ˣ), ZMod.unitOfCoprime q hcop} :
      Set (ZMod (p ^ a))ˣ) = ⊤ ↔
      IsPrimitiveRootMod q (p ^ a) ∨
        (p % 4 = 3 ∧ ZMod.IsSemiPrimitiveRootMod (q : ℤ) (p ^ a)) := by
  have : NeZero (p ^ a) := ⟨(pow_pos hp.pos a).ne'⟩
  have hpa3 : 3 ≤ p ^ a := prime_pow_three_le hp hp2 ha
  set u : (ZMod (p ^ a))ˣ := ZMod.unitOfCoprime q hcop
  have hcard : Nat.card (ZMod (p ^ a))ˣ = (p ^ a).totient := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  obtain ⟨m, hm⟩ := Nat.totient_even (by omega : 2 < p ^ a)
  have hm_eq : (p ^ a).totient / 2 = m := by omega
  have hord_dvd : orderOf u ∣ 2 * m := by
    rw [show 2 * m = Fintype.card (ZMod (p ^ a))ˣ by rw [ZMod.card_units_eq_totient]; omega]
    exact orderOf_dvd_card
  constructor
  · intro htop
    have hle := card_closure_pair_le_two_mul_orderOf (-1 : (ZMod (p ^ a))ˣ) u
      (neg_one_pow_two_units (p ^ a))
    rw [htop, Subgroup.card_top, hcard] at hle
    rcases hord_dvd with ⟨k, hk⟩
    have hk_le : k ≤ 2 := by nlinarith [orderOf_pos u]
    have hk_pos : 0 < k := by
      by_contra hk0; have : k = 0 := by omega
      rw [this, mul_zero] at hk
      have := Nat.totient_pos.mpr (by omega : 0 < p ^ a); omega
    interval_cases k
    · left; rw [isPrimitiveRootMod_nat_iff hcop]; change orderOf u = (p ^ a).totient; omega
    · right
      have hord_m : orderOf u = m := by omega
      have hsemi : ZMod.IsSemiPrimitiveRootMod (q : ℤ) (p ^ a) := by
        rw [isSemiPrimitiveRootMod_nat_iff hpa3 hcop]; change orderOf u = _; omega
      have hnot_mem : (-1 : (ZMod (p ^ a))ˣ) ∉ Subgroup.zpowers u := by
        intro hmem
        have hsub : Subgroup.closure ({(-1 : (ZMod (p ^ a))ˣ), u} : Set (ZMod (p ^ a))ˣ) ≤
            Subgroup.zpowers u := by
          rw [Subgroup.closure_le]
          rintro y (rfl | rfl)
          · exact hmem
          · exact Subgroup.mem_zpowers u
        rw [htop, top_le_iff] at hsub
        have hc : Nat.card (Subgroup.zpowers u) = Nat.card (ZMod (p ^ a))ˣ := by
          rw [hsub, Subgroup.card_top]
        rw [Nat.card_zpowers, hord_m, hcard] at hc
        have := Nat.totient_pos.mpr (by omega : 0 < p ^ a); omega
      have hm_odd : Odd m := by
        by_contra hnot_odd
        rw [Nat.not_odd_iff_even] at hnot_odd
        rcases hnot_odd with ⟨r, hr⟩
        have : IsCyclic (ZMod (p ^ a))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 a
        have hsq : (u ^ r) ^ 2 = 1 := by
          rw [← pow_mul, show r * 2 = orderOf u by omega, pow_orderOf_eq_one]
        have hne1 : u ^ r ≠ 1 := by
          intro h1
          have hdvd := orderOf_dvd_of_pow_eq_one h1
          have hr_pos : 0 < r := by have := orderOf_pos u; omega
          have := Nat.le_of_dvd hr_pos hdvd; omega
        obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod (p ^ a))ˣ)
        have hord_g : orderOf g = (p ^ a).totient := by
          rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
            ZMod.card_units_eq_totient]
        have hgm : g ^ m = -1 := by
          rw [← hm_eq]; exact neg_one_pow_eq_of_isCyclic_primePow hp hp2 ha g hord_g
        obtain ⟨j, hj⟩ := hg (u ^ r)
        dsimp only at hj
        have hj2 : g ^ (j * 2) = 1 := by rw [zpow_mul, hj, zpow_two, ← sq, hsq]
        have hdvd_j : ((2 * m : ℕ) : ℤ) ∣ j * 2 := by
          rw [show 2 * m = orderOf g by omega]; exact orderOf_dvd_iff_zpow_eq_one.mpr hj2
        have hm_dvd_j : (m : ℤ) ∣ j := by
          rcases hdvd_j with ⟨t, ht⟩
          refine ⟨t, ?_⟩
          have h2m : ((2 * m : ℕ) : ℤ) = 2 * (m : ℤ) := by push_cast; ring
          rw [h2m] at ht; linarith
        rcases hm_dvd_j with ⟨t, rfl⟩
        have ht_odd : t % 2 = 1 := by
          by_contra ht_ev
          have h2t : (2 : ℤ) ∣ t := by omega
          rcases h2t with ⟨s, rfl⟩
          have : u ^ r = 1 := by
            rw [← hj, show (m : ℤ) * (2 * s) = ((2 * m : ℕ) : ℤ) * s by push_cast; ring,
              zpow_mul, zpow_natCast, show 2 * m = orderOf g by omega, pow_orderOf_eq_one,
              one_zpow]
          exact hne1 this
        have hur_eq : u ^ r = -1 := by
          rw [← hj, ← hgm]
          have ht_split : t = 2 * (t / 2) + 1 := by omega
          conv_lhs => rw [ht_split]
          rw [mul_add, mul_one, zpow_add,
            show (m : ℤ) * (2 * (t / 2)) = ((2 * m : ℕ) : ℤ) * (t / 2) by push_cast; ring,
            zpow_mul, zpow_natCast, show 2 * m = orderOf g by omega, pow_orderOf_eq_one,
            one_zpow, one_mul, zpow_natCast]
        exact hnot_mem ⟨(r : ℤ), by dsimp only; rw [zpow_natCast, hur_eq]⟩
      exact ⟨(totient_prime_pow_div_two_odd_iff hp hp2 ha).mp (hm_eq.symm ▸ hm_odd), hsemi⟩
  · rintro (hprim | ⟨hp3, hsemi⟩)
    · have hord_u : orderOf u = (p ^ a).totient := (isPrimitiveRootMod_nat_iff hcop).mp hprim
      have hztop : Subgroup.zpowers u = ⊤ :=
        Subgroup.eq_top_of_card_eq _ (by
          rw [Nat.card_zpowers, hord_u, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient])
      rw [eq_top_iff, ← hztop, Subgroup.zpowers_eq_closure]
      exact Subgroup.closure_mono (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ rfl))
    · have hord_u : orderOf u = m := by
        rw [← hm_eq]; exact (isSemiPrimitiveRootMod_nat_iff hpa3 hcop).mp hsemi
      have hm_odd : Odd m := hm_eq ▸ (totient_prime_pow_div_two_odd_iff hp hp2 ha).mpr hp3
      have hnot_mem : (-1 : (ZMod (p ^ a))ˣ) ∉ Subgroup.zpowers u := by
        rintro ⟨k, hk⟩
        dsimp only at hk
        have hord_neg : orderOf (-1 : (ZMod (p ^ a))ˣ) ∣ orderOf u := by
          rw [← hk]; exact orderOf_zpow_dvd_self u k
        rw [orderOf_neg_one_units hpa3, hord_u] at hord_neg
        exact Nat.not_even_iff_odd.mpr hm_odd (even_iff_two_dvd.mpr hord_neg)
      exact closure_pair_eq_top_of_card (-1 : (ZMod (p ^ a))ˣ) u (neg_one_pow_two_units (p ^ a))
        hnot_mem (by rw [hcard, hord_u]; omega)

/-- CRT transfer of $\langle -1, p \rangle = \top$ from $(\mathbb{Z}/(n_1 n_2)\mathbb{Z})^{\times}$
to $(\mathbb{Z}/n_1\mathbb{Z})^{\times} \times (\mathbb{Z}/n_2\mathbb{Z})^{\times}$. -/
theorem unitsProdEquiv_closure_top_iff {n₁ n₂ : ℕ} (hcop : n₁.Coprime n₂)
    {p : ℕ} (hp : p.Coprime (n₁ * n₂)) :
    Subgroup.closure ({(-1 : (ZMod (n₁ * n₂))ˣ), ZMod.unitOfCoprime p hp} :
      Set (ZMod (n₁ * n₂))ˣ) = ⊤ ↔
      Subgroup.closure
        ({((-1 : (ZMod n₁)ˣ), (-1 : (ZMod n₂)ˣ)),
          (ZMod.unitOfCoprime p (Nat.coprime_mul_iff_right.mp hp).1,
           ZMod.unitOfCoprime p (Nat.coprime_mul_iff_right.mp hp).2)} :
          Set ((ZMod n₁)ˣ × (ZMod n₂)ˣ)) = ⊤ := by
  let hp₁ : p.Coprime n₁ := (Nat.coprime_mul_iff_right.mp hp).1
  let hp₂ : p.Coprime n₂ := (Nat.coprime_mul_iff_right.mp hp).2
  let e : (ZMod (n₁ * n₂))ˣ ≃* (ZMod n₁)ˣ × (ZMod n₂)ˣ :=
    (Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv).trans MulEquiv.prodUnits
  have he_fst (u : (ZMod (n₁ * n₂))ˣ) :
      ((e u).1 : ZMod n₁) = (ZMod.chineseRemainder hcop (u : ZMod (n₁ * n₂))).1 := rfl
  have he_snd (u : (ZMod (n₁ * n₂))ˣ) :
      ((e u).2 : ZMod n₂) = (ZMod.chineseRemainder hcop (u : ZMod (n₁ * n₂))).2 := rfl
  have he_neg : e (-1 : (ZMod (n₁ * n₂))ˣ) = ((-1 : (ZMod n₁)ˣ), (-1 : (ZMod n₂)ˣ)) := by
    apply Prod.ext
    · apply Units.ext; rw [he_fst, Units.val_neg, Units.val_one, map_neg, map_one]; rfl
    · apply Units.ext; rw [he_snd, Units.val_neg, Units.val_one, map_neg, map_one]; rfl
  have he_p : e (ZMod.unitOfCoprime p hp) =
      (ZMod.unitOfCoprime p hp₁, ZMod.unitOfCoprime p hp₂) := by
    apply Prod.ext
    · apply Units.ext
      rw [he_fst, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime, map_natCast]; rfl
    · apply Units.ext
      rw [he_snd, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime, map_natCast]; rfl
  have himg : Subgroup.map e.toMonoidHom
      (Subgroup.closure ({(-1 : (ZMod (n₁ * n₂))ˣ), ZMod.unitOfCoprime p hp} :
        Set (ZMod (n₁ * n₂))ˣ)) =
      Subgroup.closure
        ({((-1 : (ZMod n₁)ˣ), (-1 : (ZMod n₂)ˣ)),
          (ZMod.unitOfCoprime p hp₁, ZMod.unitOfCoprime p hp₂)} :
          Set ((ZMod n₁)ˣ × (ZMod n₂)ˣ)) := by
    rw [MonoidHom.map_closure, Set.image_pair]
    change Subgroup.closure ({e (-1), e (ZMod.unitOfCoprime p hp)} : Set _) = _
    rw [he_neg, he_p]
  rw [← himg]
  constructor
  · intro htop; rw [htop, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top]; exact e.surjective
  · intro htop
    rw [eq_top_iff]
    intro x _
    have hx : e x ∈ Subgroup.map e.toMonoidHom
        (Subgroup.closure ({(-1 : (ZMod (n₁ * n₂))ˣ), ZMod.unitOfCoprime p hp} :
          Set (ZMod (n₁ * n₂))ˣ)) := htop ▸ Subgroup.mem_top (e x)
    rcases hx with ⟨y, hy, hey⟩
    exact (e.injective hey) ▸ hy

/-- Necessary arithmetic consequences of
$\langle (-1, -1), (r, r) \rangle = (\mathbb{Z}/p_1^{a_1}\mathbb{Z})^{\times} \times
(\mathbb{Z}/p_2^{a_2}\mathbb{Z})^{\times}$. -/
theorem closure_prod_primePow_imp {p₁ p₂ r a₁ a₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₁2 : p₁ ≠ 2) (ha₁ : 1 ≤ a₁)
    (hp₂ : p₂.Prime) (hp₂2 : p₂ ≠ 2) (ha₂ : 1 ≤ a₂)
    (hr₁ : r.Coprime (p₁ ^ a₁)) (hr₂ : r.Coprime (p₂ ^ a₂))
    (htop : Subgroup.closure
      ({((-1 : (ZMod (p₁ ^ a₁))ˣ), (-1 : (ZMod (p₂ ^ a₂))ˣ)),
        (ZMod.unitOfCoprime r hr₁, ZMod.unitOfCoprime r hr₂)} :
        Set ((ZMod (p₁ ^ a₁))ˣ × (ZMod (p₂ ^ a₂))ˣ)) = ⊤) :
    ((p₁ ^ a₁).totient / 2).Coprime ((p₂ ^ a₂).totient / 2) ∧
      (p₁ % 4 = 1 → IsPrimitiveRootMod r (p₁ ^ a₁)) ∧
      (p₂ % 4 = 1 → IsPrimitiveRootMod r (p₂ ^ a₂)) ∧
      (p₁ % 4 = 3 → p₂ % 4 = 3 →
        (IsPrimitiveRootMod r (p₁ ^ a₁) ∧
          ZMod.IsSemiPrimitiveRootMod (r : ℤ) (p₂ ^ a₂)) ∨
        (ZMod.IsSemiPrimitiveRootMod (r : ℤ) (p₁ ^ a₁) ∧
          IsPrimitiveRootMod r (p₂ ^ a₂))) := by
  set u₁ : (ZMod (p₁ ^ a₁))ˣ := ZMod.unitOfCoprime r hr₁
  set u₂ : (ZMod (p₂ ^ a₂))ˣ := ZMod.unitOfCoprime r hr₂
  have : NeZero (p₁ ^ a₁) := ⟨(pow_pos hp₁.pos a₁).ne'⟩
  have : NeZero (p₂ ^ a₂) := ⟨(pow_pos hp₂.pos a₂).ne'⟩
  have h1_3 : 3 ≤ p₁ ^ a₁ := prime_pow_three_le hp₁ hp₁2 ha₁
  have h2_3 : 3 ≤ p₂ ^ a₂ := prime_pow_three_le hp₂ hp₂2 ha₂
  obtain ⟨m₁, hm₁⟩ := Nat.totient_even (by omega : 2 < p₁ ^ a₁)
  obtain ⟨m₂, hm₂⟩ := Nat.totient_even (by omega : 2 < p₂ ^ a₂)
  have hm₁_eq : (p₁ ^ a₁).totient / 2 = m₁ := by omega
  have hm₂_eq : (p₂ ^ a₂).totient / 2 = m₂ := by omega
  have hm₁_pos : 0 < m₁ := by have := Nat.totient_pos.mpr (by omega : 0 < p₁ ^ a₁); omega
  have hm₂_pos : 0 < m₂ := by have := Nat.totient_pos.mpr (by omega : 0 < p₂ ^ a₂); omega
  have hcard : Nat.card ((ZMod (p₁ ^ a₁))ˣ × (ZMod (p₂ ^ a₂))ˣ) = 4 * (m₁ * m₂) := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, ZMod.card_units_eq_totient, hm₁, hm₂]
    ring
  have hs2 : ((-1 : (ZMod (p₁ ^ a₁))ˣ), (-1 : (ZMod (p₂ ^ a₂))ˣ)) ^ 2 = 1 := by ext <;> simp
  have hord1_dvd : orderOf u₁ ∣ 2 * m₁ := by
    rw [show 2 * m₁ = Fintype.card (ZMod (p₁ ^ a₁))ˣ by rw [ZMod.card_units_eq_totient]; omega]
    exact orderOf_dvd_card
  have hord2_dvd : orderOf u₂ ∣ 2 * m₂ := by
    rw [show 2 * m₂ = Fintype.card (ZMod (p₂ ^ a₂))ˣ by rw [ZMod.card_units_eq_totient]; omega]
    exact orderOf_dvd_card
  have hle := card_closure_pair_le_two_mul_orderOf
    ((-1 : (ZMod (p₁ ^ a₁))ˣ), (-1 : (ZMod (p₂ ^ a₂))ˣ)) (u₁, u₂) hs2
  rw [htop, Subgroup.card_top, hcard, Prod.orderOf_mk] at hle
  have hlcm_dvd : Nat.lcm (orderOf u₁) (orderOf u₂) ∣ 2 * Nat.lcm m₁ m₂ := by
    have h1 : Nat.lcm (orderOf u₁) (orderOf u₂) ∣ Nat.lcm (2 * m₁) (2 * m₂) :=
      Nat.lcm_dvd (hord1_dvd.trans (Nat.dvd_lcm_left _ _))
        (hord2_dvd.trans (Nat.dvd_lcm_right _ _))
    rwa [Nat.lcm_mul_left] at h1
  have hlcm_le : Nat.lcm (orderOf u₁) (orderOf u₂) ≤ 2 * Nat.lcm m₁ m₂ :=
    Nat.le_of_dvd (mul_pos two_pos (Nat.lcm_pos hm₁_pos hm₂_pos)) hlcm_dvd
  have hprod_gcd : Nat.gcd m₁ m₂ * Nat.lcm m₁ m₂ = m₁ * m₂ := Nat.gcd_mul_lcm m₁ m₂
  have hcop_m : m₁.Coprime m₂ := by
    rw [Nat.Coprime]
    have hge : m₁ * m₂ ≤ Nat.lcm m₁ m₂ := by omega
    have hlcm_pos : 0 < Nat.lcm m₁ m₂ := Nat.lcm_pos hm₁_pos hm₂_pos
    by_contra hne1
    have hgcd_pos : 0 < Nat.gcd m₁ m₂ := Nat.gcd_pos_of_pos_left m₂ hm₁_pos
    have hgcd_ge2 : 2 ≤ Nat.gcd m₁ m₂ := by omega
    have h2 : 2 * Nat.lcm m₁ m₂ ≤ Nat.gcd m₁ m₂ * Nat.lcm m₁ m₂ :=
      Nat.mul_le_mul_right _ hgcd_ge2
    omega
  have hlcm_eq : Nat.lcm (orderOf u₁) (orderOf u₂) = 2 * (m₁ * m₂) := by
    have : Nat.lcm m₁ m₂ = m₁ * m₂ := hcop_m.lcm_eq_mul; omega
  have hnot_mem : ((-1 : (ZMod (p₁ ^ a₁))ˣ), (-1 : (ZMod (p₂ ^ a₂))ˣ)) ∉
      Subgroup.zpowers (u₁, u₂) := by
    intro hmem
    have hsub : Subgroup.closure
        ({((-1 : (ZMod (p₁ ^ a₁))ˣ), (-1 : (ZMod (p₂ ^ a₂))ˣ)), (u₁, u₂)} :
          Set ((ZMod (p₁ ^ a₁))ˣ × (ZMod (p₂ ^ a₂))ˣ)) ≤ Subgroup.zpowers (u₁, u₂) := by
      rw [Subgroup.closure_le]
      rintro y (rfl | rfl)
      · exact hmem
      · exact Subgroup.mem_zpowers (u₁, u₂)
    rw [htop, top_le_iff] at hsub
    have hc : Nat.card (Subgroup.zpowers (u₁, u₂)) =
        Nat.card ((ZMod (p₁ ^ a₁))ˣ × (ZMod (p₂ ^ a₂))ˣ) := by
      rw [hsub, Subgroup.card_top]
    rw [Nat.card_zpowers, Prod.orderOf_mk, hlcm_eq, hcard] at hc
    have hpos : 0 < m₁ * m₂ := mul_pos hm₁_pos hm₂_pos
    omega
  have hord_mul_ge : 2 * (m₁ * m₂) ≤ orderOf u₁ * orderOf u₂ := by
    rw [← hlcm_eq]
    have h1 := Nat.gcd_mul_lcm (orderOf u₁) (orderOf u₂)
    have hgcd_pos : 1 ≤ Nat.gcd (orderOf u₁) (orderOf u₂) :=
      Nat.gcd_pos_of_pos_left _ (orderOf_pos u₁)
    calc Nat.lcm (orderOf u₁) (orderOf u₂)
        = 1 * Nat.lcm (orderOf u₁) (orderOf u₂) := (one_mul _).symm
      _ ≤ Nat.gcd (orderOf u₁) (orderOf u₂) * Nat.lcm (orderOf u₁) (orderOf u₂) :=
          Nat.mul_le_mul_right _ hgcd_pos
      _ = orderOf u₁ * orderOf u₂ := h1
  have hord1_cases : orderOf u₁ = m₁ ∨ orderOf u₁ = 2 * m₁ := by
    rcases hord1_dvd with ⟨k₁, hk₁⟩
    have hk1_pos : 0 < k₁ := by
      by_contra h0
      have hk10 : k₁ = 0 := by omega
      rw [hk10, mul_zero] at hk₁; omega
    have hord2_le : orderOf u₂ ≤ 2 * m₂ := Nat.le_of_dvd (by omega) hord2_dvd
    have hk1_le : k₁ ≤ 2 := by
      by_contra hgt
      have hk3 : 3 ≤ k₁ := by omega
      have h1 : 3 * orderOf u₁ ≤ 2 * m₁ := by
        calc 3 * orderOf u₁ ≤ k₁ * orderOf u₁ := Nat.mul_le_mul_right _ hk3
          _ = orderOf u₁ * k₁ := mul_comm _ _
          _ = 2 * m₁ := hk₁.symm
      have h2 : 3 * (orderOf u₁ * orderOf u₂) ≤ (2 * m₁) * (2 * m₂) := by
        calc 3 * (orderOf u₁ * orderOf u₂) = (3 * orderOf u₁) * orderOf u₂ := by ring
          _ ≤ (2 * m₁) * (2 * m₂) := Nat.mul_le_mul h1 hord2_le
      have h3 : 6 * (m₁ * m₂) ≤ 4 * (m₁ * m₂) := by
        calc 6 * (m₁ * m₂) = 3 * (2 * (m₁ * m₂)) := by ring
          _ ≤ 3 * (orderOf u₁ * orderOf u₂) := Nat.mul_le_mul_left 3 hord_mul_ge
          _ ≤ (2 * m₁) * (2 * m₂) := h2
          _ = 4 * (m₁ * m₂) := by ring
      have hpos : 0 < m₁ * m₂ := mul_pos hm₁_pos hm₂_pos
      omega
    interval_cases k₁
    · right; omega
    · left; omega
  have hord2_cases : orderOf u₂ = m₂ ∨ orderOf u₂ = 2 * m₂ := by
    rcases hord2_dvd with ⟨k₂, hk₂⟩
    have hk2_pos : 0 < k₂ := by
      by_contra h0
      have hk20 : k₂ = 0 := by omega
      rw [hk20, mul_zero] at hk₂; omega
    have hord1_le : orderOf u₁ ≤ 2 * m₁ := Nat.le_of_dvd (by omega) hord1_dvd
    have hk2_le : k₂ ≤ 2 := by
      by_contra hgt
      have hk3 : 3 ≤ k₂ := by omega
      have h1 : 3 * orderOf u₂ ≤ 2 * m₂ := by
        calc 3 * orderOf u₂ ≤ k₂ * orderOf u₂ := Nat.mul_le_mul_right _ hk3
          _ = orderOf u₂ * k₂ := mul_comm _ _
          _ = 2 * m₂ := hk₂.symm
      have h2 : 3 * (orderOf u₁ * orderOf u₂) ≤ (2 * m₁) * (2 * m₂) := by
        calc 3 * (orderOf u₁ * orderOf u₂) = orderOf u₁ * (3 * orderOf u₂) := by ring
          _ ≤ (2 * m₁) * (2 * m₂) := Nat.mul_le_mul hord1_le h1
      have h3 : 6 * (m₁ * m₂) ≤ 4 * (m₁ * m₂) := by
        calc 6 * (m₁ * m₂) = 3 * (2 * (m₁ * m₂)) := by ring
          _ ≤ 3 * (orderOf u₁ * orderOf u₂) := Nat.mul_le_mul_left 3 hord_mul_ge
          _ ≤ (2 * m₁) * (2 * m₂) := h2
          _ = 4 * (m₁ * m₂) := by ring
      have hpos : 0 < m₁ * m₂ := mul_pos hm₁_pos hm₂_pos
      omega
    interval_cases k₂
    · right; omega
    · left; omega
  refine ⟨hm₁_eq.symm ▸ hm₂_eq.symm ▸ hcop_m, ?_, ?_, ?_⟩
  · intro hp1_1
    have hm1_ev : Even m₁ := Nat.not_odd_iff_even.mp fun h ↦ by
      have := (totient_prime_pow_div_two_odd_iff hp₁ hp₁2 ha₁).mp (hm₁_eq.symm ▸ h); omega
    rw [isPrimitiveRootMod_nat_iff hr₁]; change orderOf u₁ = (p₁ ^ a₁).totient
    rcases hord1_cases with h1 | h1
    · exfalso
      have hdiv : Nat.lcm (orderOf u₁) (orderOf u₂) ∣ m₁ * m₂ := by
        rw [h1]; refine Nat.lcm_dvd (dvd_mul_right m₁ m₂) ?_
        rcases hord2_cases with h2 | h2
        · rw [h2]; exact dvd_mul_left m₂ m₁
        · rw [h2]; rcases hm1_ev with ⟨r₁, hr₁'⟩; exact ⟨r₁, by rw [hr₁']; ring⟩
      have hpos : 0 < m₁ * m₂ := mul_pos hm₁_pos hm₂_pos
      have hle' := Nat.le_of_dvd hpos hdiv
      rw [hlcm_eq] at hle'; omega
    · omega
  · intro hp2_1
    have hm2_ev : Even m₂ := Nat.not_odd_iff_even.mp fun h ↦ by
      have := (totient_prime_pow_div_two_odd_iff hp₂ hp₂2 ha₂).mp (hm₂_eq.symm ▸ h); omega
    rw [isPrimitiveRootMod_nat_iff hr₂]; change orderOf u₂ = (p₂ ^ a₂).totient
    rcases hord2_cases with h2 | h2
    · exfalso
      have hdiv : Nat.lcm (orderOf u₁) (orderOf u₂) ∣ m₁ * m₂ := by
        rw [h2]; refine Nat.lcm_dvd ?_ (dvd_mul_left m₂ m₁)
        rcases hord1_cases with h1 | h1
        · rw [h1]; exact dvd_mul_right m₁ m₂
        · rw [h1]; rcases hm2_ev with ⟨r₂, hr₂'⟩; exact ⟨r₂, by rw [hr₂']; ring⟩
      have hpos : 0 < m₁ * m₂ := mul_pos hm₁_pos hm₂_pos
      have hle' := Nat.le_of_dvd hpos hdiv
      rw [hlcm_eq] at hle'; omega
    · omega
  · intro hp1_3 hp2_3
    have hm1_odd : Odd m₁ := hm₁_eq ▸ (totient_prime_pow_div_two_odd_iff hp₁ hp₁2 ha₁).mpr hp1_3
    have hm2_odd : Odd m₂ := hm₂_eq ▸ (totient_prime_pow_div_two_odd_iff hp₂ hp₂2 ha₂).mpr hp2_3
    rcases hord1_cases with h1 | h1 <;> rcases hord2_cases with h2 | h2
    · exfalso
      have : Nat.lcm (orderOf u₁) (orderOf u₂) = m₁ * m₂ := by rw [h1, h2, hcop_m.lcm_eq_mul]
      have hpos : 0 < m₁ * m₂ := mul_pos hm₁_pos hm₂_pos
      rw [hlcm_eq] at this; omega
    · right
      refine ⟨(isSemiPrimitiveRootMod_nat_iff h1_3 hr₁).mpr ?_,
        (isPrimitiveRootMod_nat_iff hr₂).mpr ?_⟩
      · change orderOf u₁ = _; omega
      · change orderOf u₂ = _; omega
    · left
      refine ⟨(isPrimitiveRootMod_nat_iff hr₁).mpr ?_,
        (isSemiPrimitiveRootMod_nat_iff h2_3 hr₂).mpr ?_⟩
      · change orderOf u₁ = _; omega
      · change orderOf u₂ = _; omega
    · exfalso
      have hu1 : u₁ ^ m₁ = -1 := by
        rw [← hm₁_eq]; exact neg_one_pow_eq_of_isCyclic_primePow hp₁ hp₁2 ha₁ u₁ (by omega)
      have hu2 : u₂ ^ m₂ = -1 := by
        rw [← hm₂_eq]; exact neg_one_pow_eq_of_isCyclic_primePow hp₂ hp₂2 ha₂ u₂ (by omega)
      have hpow : (u₁, u₂) ^ (m₁ * m₂) =
          ((-1 : (ZMod (p₁ ^ a₁))ˣ), (-1 : (ZMod (p₂ ^ a₂))ˣ)) := by
        ext
        · change ((u₁ ^ (m₁ * m₂) : (ZMod (p₁ ^ a₁))ˣ) : ZMod (p₁ ^ a₁)) = -1
          rw [pow_mul, hu1, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
            Odd.neg_one_pow hm2_odd]
        · change ((u₂ ^ (m₁ * m₂) : (ZMod (p₂ ^ a₂))ˣ) : ZMod (p₂ ^ a₂)) = -1
          rw [mul_comm, pow_mul, hu2, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
            Odd.neg_one_pow hm1_odd]
      exact hnot_mem ⟨(m₁ * m₂ : ℕ), by dsimp only; rw [zpow_natCast, hpow]⟩

/-- Sufficient condition for $\langle (-1, -1), (r, r) \rangle = \top$ in
$(\mathbb{Z}/p_1^{a_1}\mathbb{Z})^{\times} \times (\mathbb{Z}/p_2^{a_2}\mathbb{Z})^{\times}$ when
$p_1 \equiv p_2 \equiv 3 \pmod{4}$. -/
theorem closure_prod_primePow_of_three_mod_four {p₁ p₂ r a₁ a₂ : ℕ}
    (hp₁ : p₁.Prime) (ha₁ : 1 ≤ a₁) (hp₁3 : p₁ % 4 = 3)
    (hp₂ : p₂.Prime) (ha₂ : 1 ≤ a₂) (hp₂3 : p₂ % 4 = 3)
    (hr₁ : r.Coprime (p₁ ^ a₁)) (hr₂ : r.Coprime (p₂ ^ a₂))
    (hcop_m : ((p₁ ^ a₁).totient / 2).Coprime ((p₂ ^ a₂).totient / 2))
    (hprim : IsPrimitiveRootMod r (p₁ ^ a₁))
    (hsemi : ZMod.IsSemiPrimitiveRootMod (r : ℤ) (p₂ ^ a₂)) :
    Subgroup.closure
      ({((-1 : (ZMod (p₁ ^ a₁))ˣ), (-1 : (ZMod (p₂ ^ a₂))ˣ)),
        (ZMod.unitOfCoprime r hr₁, ZMod.unitOfCoprime r hr₂)} :
        Set ((ZMod (p₁ ^ a₁))ˣ × (ZMod (p₂ ^ a₂))ˣ)) = ⊤ := by
  set u₁ : (ZMod (p₁ ^ a₁))ˣ := ZMod.unitOfCoprime r hr₁
  set u₂ : (ZMod (p₂ ^ a₂))ˣ := ZMod.unitOfCoprime r hr₂
  have hp₁2 : p₁ ≠ 2 := by omega
  have hp₂2 : p₂ ≠ 2 := by omega
  have : NeZero (p₁ ^ a₁) := ⟨(pow_pos hp₁.pos a₁).ne'⟩
  have : NeZero (p₂ ^ a₂) := ⟨(pow_pos hp₂.pos a₂).ne'⟩
  have h1_3 : 3 ≤ p₁ ^ a₁ := prime_pow_three_le hp₁ hp₁2 ha₁
  have h2_3 : 3 ≤ p₂ ^ a₂ := prime_pow_three_le hp₂ hp₂2 ha₂
  obtain ⟨m₁, hm₁⟩ := Nat.totient_even (by omega : 2 < p₁ ^ a₁)
  obtain ⟨m₂, hm₂⟩ := Nat.totient_even (by omega : 2 < p₂ ^ a₂)
  have hm₁_eq : (p₁ ^ a₁).totient / 2 = m₁ := by omega
  have hm₂_eq : (p₂ ^ a₂).totient / 2 = m₂ := by omega
  rw [hm₁_eq, hm₂_eq] at hcop_m
  have hm₂_odd : Odd m₂ := hm₂_eq ▸ (totient_prime_pow_div_two_odd_iff hp₂ hp₂2 ha₂).mpr hp₂3
  have hord1 : orderOf u₁ = 2 * m₁ := by
    have h : orderOf u₁ = (p₁ ^ a₁).totient := (isPrimitiveRootMod_nat_iff hr₁).mp hprim; omega
  have hord2 : orderOf u₂ = m₂ := by
    have h : orderOf u₂ = (p₂ ^ a₂).totient / 2 :=
      (isSemiPrimitiveRootMod_nat_iff h2_3 hr₂).mp hsemi
    omega
  have hcop_2m : (2 * m₁).Coprime m₂ :=
    (Nat.coprime_two_left.mpr hm₂_odd).mul_left hcop_m
  have hord_pair : orderOf (u₁, u₂) = 2 * m₁ * m₂ := by
    rw [Prod.orderOf_mk, hord1, hord2, hcop_2m.lcm_eq_mul]
  have hnot_mem : ((-1 : (ZMod (p₁ ^ a₁))ˣ), (-1 : (ZMod (p₂ ^ a₂))ˣ)) ∉
      Subgroup.zpowers (u₁, u₂) := by
    rintro ⟨k, hk⟩
    dsimp only at hk
    have hk2 : u₂ ^ k = -1 := congrArg Prod.snd hk
    have hdvd : orderOf (-1 : (ZMod (p₂ ^ a₂))ˣ) ∣ orderOf u₂ := by
      rw [← hk2]; exact orderOf_zpow_dvd_self u₂ k
    rw [orderOf_neg_one_units h2_3, hord2] at hdvd
    exact Nat.not_even_iff_odd.mpr hm₂_odd (even_iff_two_dvd.mpr hdvd)
  have hcard : Nat.card ((ZMod (p₁ ^ a₁))ˣ × (ZMod (p₂ ^ a₂))ˣ) = 4 * (m₁ * m₂) := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, ZMod.card_units_eq_totient, hm₁, hm₂]
    ring
  exact closure_pair_eq_top_of_card ((-1 : (ZMod (p₁ ^ a₁))ˣ), (-1 : (ZMod (p₂ ^ a₂))ˣ)) (u₁, u₂)
    (by ext <;> simp) hnot_mem (by rw [hord_pair, hcard]; ring)

/-- Any odd integer $q \ge 3$ satisfying `AllPrimeComplementsGenerated q` has at most three
distinct prime factors. -/
theorem primeFactors_card_le_three_of_allPrimeComplementsGenerated {q : ℕ} (hq : 3 ≤ q)
    (hodd : Odd q) (hgen : AllPrimeComplementsGenerated q) :
    q.primeFactors.card ≤ 3 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hgt
  rw [Finset.card_eq_succ] at hS_card
  rcases hS_card with ⟨p₄, S₃, hp₄_not, rfl, hS₃_card⟩
  rw [Finset.card_eq_three] at hS₃_card
  rcases hS₃_card with ⟨p₁, p₂, p₃, h12, h13, h23, rfl⟩
  have hmem (p : ℕ) (hp : p ∈ ({p₄, p₁, p₂, p₃} : Finset ℕ)) : p.Prime ∧ p ∣ q ∧ p ≠ 2 := by
    have hpf := hS_sub (by simpa using hp)
    have hprime := Nat.prime_of_mem_primeFactors hpf
    have hdvd := Nat.dvd_of_mem_primeFactors hpf
    have hne2 : p ≠ 2 := fun h2 ↦
      Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr (h2 ▸ hdvd))
    exact ⟨hprime, hdvd, hne2⟩
  obtain ⟨hp₁, hp₁q, hp₁2⟩ := hmem p₁ (by simp)
  obtain ⟨hp₂, hp₂q, hp₂2⟩ := hmem p₂ (by simp)
  obtain ⟨hp₃, hp₃q, hp₃2⟩ := hmem p₃ (by simp)
  obtain ⟨hp₄, hp₄q, hp₄2⟩ := hmem p₄ (by simp)
  have h41 : p₄ ≠ p₁ := fun h ↦ hp₄_not (by simp [h])
  have h42 : p₄ ≠ p₂ := fun h ↦ hp₄_not (by simp [h])
  have h43 : p₄ ≠ p₃ := fun h ↦ hp₄_not (by simp [h])
  let a₄ : ℕ := q.factorization p₄
  have ha₄ : 1 ≤ a₄ := (hp₄.dvd_iff_one_le_factorization (by omega : q ≠ 0)).mp hp₄q
  let d : ℕ := q / p₄ ^ a₄
  have hd_mul : d * p₄ ^ a₄ = q := Nat.div_mul_cancel (Nat.ordProj_dvd q p₄)
  have hcop₄ : d.Coprime p₄ := (Nat.coprime_ordCompl hp₄ (by omega : q ≠ 0)).symm
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ by rw [hd0, zero_mul] at hd_mul; omega
  have : NeZero d := ⟨hd_pos.ne'⟩
  have : NeZero p₁ := ⟨hp₁.ne_zero⟩
  have : NeZero p₂ := ⟨hp₂.ne_zero⟩
  have : NeZero p₃ := ⟨hp₃.ne_zero⟩
  have hdvd_d (p : ℕ) (hp : p.Prime) (hpq : p ∣ q) (hne : p₄ ≠ p) : p ∣ d := by
    have hcop_p : p.Coprime (p₄ ^ a₄) := ((Nat.coprime_primes hp hp₄).mpr hne.symm).pow_right a₄
    exact hcop_p.dvd_of_dvd_mul_right (hd_mul.symm ▸ hpq)
  have hd1 : p₁ ∣ d := hdvd_d p₁ hp₁ hp₁q h41
  have hd2 : p₂ ∣ d := hdvd_d p₂ hp₂ hp₂q h42
  have hd3 : p₃ ∣ d := hdvd_d p₃ hp₃ hp₃q h43
  have hcop12 : p₁.Coprime p₂ := (Nat.coprime_primes hp₁ hp₂).mpr h12
  have hcop12_3 : (p₁ * p₂).Coprime p₃ :=
    ((Nat.coprime_primes hp₁ hp₃).mpr h13).mul_left ((Nat.coprime_primes hp₂ hp₃).mpr h23)
  have hd123 : p₁ * p₂ * p₃ ∣ d :=
    hcop12_3.mul_dvd_of_dvd_of_dvd (hcop12.mul_dvd_of_dvd_of_dvd hd1 hd2) hd3
  let φ₁ : (ZMod d)ˣ →* (ZMod p₁)ˣ := (powMonoidHom ((p₁ - 1) / 2)).comp (ZMod.unitsMap hd1)
  let φ₂ : (ZMod d)ˣ →* (ZMod p₂)ˣ := (powMonoidHom ((p₂ - 1) / 2)).comp (ZMod.unitsMap hd2)
  let φ₃ : (ZMod d)ˣ →* (ZMod p₃)ˣ := (powMonoidHom ((p₃ - 1) / 2)).comp (ZMod.unitsMap hd3)
  let Φ : (ZMod d)ˣ →* (ZMod p₁)ˣ × (ZMod p₂)ˣ × (ZMod p₃)ˣ := φ₁.prod (φ₂.prod φ₃)
  have hsq_p (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (u : (ZMod p)ˣ) :
      (u ^ ((p - 1) / 2)) ^ 2 = 1 := by
    have : NeZero p := ⟨hp.ne_zero⟩
    have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    rw [← pow_mul, show (p - 1) / 2 * 2 = Fintype.card (ZMod p)ˣ by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]; omega]
    exact pow_card_eq_one
  have hΦ_sq (u : (ZMod d)ˣ) : (Φ u) ^ 2 = 1 := by
    ext
    · exact congrArg Units.val (hsq_p p₁ hp₁ hp₁2 (ZMod.unitsMap hd1 u))
    · exact congrArg Units.val (hsq_p p₂ hp₂ hp₂2 (ZMod.unitsMap hd2 u))
    · exact congrArg Units.val (hsq_p p₃ hp₃ hp₃2 (ZMod.unitsMap hd3 u))
  have hneg_hit (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
      ∃ g : (ZMod p)ˣ, g ^ ((p - 1) / 2) = -1 := by
    have : IsCyclic (ZMod (p ^ 1))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 1
    have : NeZero (p ^ 1) := ⟨by rw [pow_one]; exact hp.ne_zero⟩
    obtain ⟨g₁, hg₁⟩ := IsCyclic.exists_generator (α := (ZMod (p ^ 1))ˣ)
    have hord : orderOf g₁ = (p ^ 1).totient := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg₁, Nat.card_eq_fintype_card,
        ZMod.card_units_eq_totient]
    have h1 := neg_one_pow_eq_of_isCyclic_primePow hp hp2 (le_refl 1) g₁ hord
    have hdiv1 : p ∣ p ^ 1 := by rw [pow_one]
    let f : (ZMod (p ^ 1))ˣ →* (ZMod p)ˣ := ZMod.unitsMap hdiv1
    refine ⟨f g₁, ?_⟩
    have htot : (p ^ 1).totient / 2 = (p - 1) / 2 := by rw [pow_one, Nat.totient_prime hp]
    rw [← htot, ← map_pow, h1]
    apply Units.ext; change ZMod.castHom hdiv1 (ZMod p) (-1 : ZMod (p ^ 1)) = -1
    rw [map_neg, map_one]
  obtain ⟨g₁, hg₁⟩ := hneg_hit p₁ hp₁ hp₁2
  obtain ⟨g₂, hg₂⟩ := hneg_hit p₂ hp₂ hp₂2
  obtain ⟨g₃, hg₃⟩ := hneg_hit p₃ hp₃ hp₃2
  let e12 : (ZMod (p₁ * p₂))ˣ ≃* (ZMod p₁)ˣ × (ZMod p₂)ˣ :=
    (Units.mapEquiv (ZMod.chineseRemainder hcop12).toMulEquiv).trans MulEquiv.prodUnits
  let e123 : (ZMod (p₁ * p₂ * p₃))ˣ ≃* (ZMod (p₁ * p₂))ˣ × (ZMod p₃)ˣ :=
    (Units.mapEquiv (ZMod.chineseRemainder hcop12_3).toMulEquiv).trans MulEquiv.prodUnits
  let signTrip : Bool × Bool × Bool → (ZMod p₁)ˣ × (ZMod p₂)ˣ × (ZMod p₃)ˣ :=
    fun ⟨b₁, b₂, b₃⟩ ↦ (if b₁ then -1 else 1, if b₂ then -1 else 1, if b₃ then -1 else 1)
  have hsign_mem (t : Bool × Bool × Bool) : signTrip t ∈ Φ.range := by
    rcases t with ⟨b₁, b₂, b₃⟩
    let w₁ : (ZMod p₁)ˣ := if b₁ then g₁ else 1
    let w₂ : (ZMod p₂)ˣ := if b₂ then g₂ else 1
    let w₃ : (ZMod p₃)ˣ := if b₃ then g₃ else 1
    let w12 : (ZMod (p₁ * p₂))ˣ := e12.symm (w₁, w₂)
    let w123 : (ZMod (p₁ * p₂ * p₃))ˣ := e123.symm (w12, w₃)
    obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hd123 w123
    have : NeZero (p₁ * p₂) := ⟨(mul_pos hp₁.pos hp₂.pos).ne'⟩
    have : NeZero (p₁ * p₂ * p₃) := ⟨(mul_pos (mul_pos hp₁.pos hp₂.pos) hp₃.pos).ne'⟩
    have h12_eq : ZMod.unitsMap (dvd_mul_right (p₁ * p₂) p₃) w123 = w12 := by
      have h : (e123 w123).1 = w12 := congrArg Prod.fst (e123.apply_symm_apply (w12, w₃))
      rw [← h]
      apply Units.ext
      change ZMod.castHom (dvd_mul_right (p₁ * p₂) p₃) (ZMod (p₁ * p₂)) w123.1 =
        (ZMod.chineseRemainder hcop12_3 w123.1).1
      rw [← ZMod.natCast_zmod_val w123.1, map_natCast, map_natCast]; rfl
    have h1_eq : ZMod.unitsMap (dvd_mul_right p₁ p₂) w12 = w₁ := by
      have h : (e12 w12).1 = w₁ := congrArg Prod.fst (e12.apply_symm_apply (w₁, w₂))
      rw [← h]
      apply Units.ext
      change ZMod.castHom (dvd_mul_right p₁ p₂) (ZMod p₁) w12.1 =
        (ZMod.chineseRemainder hcop12 w12.1).1
      rw [← ZMod.natCast_zmod_val w12.1, map_natCast, map_natCast]; rfl
    have h2_eq : ZMod.unitsMap (dvd_mul_left p₂ p₁) w12 = w₂ := by
      have h : (e12 w12).2 = w₂ := congrArg Prod.snd (e12.apply_symm_apply (w₁, w₂))
      rw [← h]
      apply Units.ext
      change ZMod.castHom (dvd_mul_left p₂ p₁) (ZMod p₂) w12.1 =
        (ZMod.chineseRemainder hcop12 w12.1).2
      rw [← ZMod.natCast_zmod_val w12.1, map_natCast, map_natCast]; rfl
    have h3_eq : ZMod.unitsMap (dvd_mul_left p₃ (p₁ * p₂)) w123 = w₃ := by
      have h : (e123 w123).2 = w₃ := congrArg Prod.snd (e123.apply_symm_apply (w12, w₃))
      rw [← h]
      apply Units.ext
      change ZMod.castHom (dvd_mul_left p₃ (p₁ * p₂)) (ZMod p₃) w123.1 =
        (ZMod.chineseRemainder hcop12_3 w123.1).2
      rw [← ZMod.natCast_zmod_val w123.1, map_natCast, map_natCast]; rfl
    have hmap1 : ZMod.unitsMap hd1 u = w₁ := by
      rw [← h1_eq, ← h12_eq, ← hu]
      apply Units.ext
      change ZMod.castHom hd1 (ZMod p₁) (u : ZMod d) =
        ZMod.castHom (dvd_mul_right p₁ p₂) (ZMod p₁)
          (ZMod.castHom (dvd_mul_right (p₁ * p₂) p₃) (ZMod (p₁ * p₂))
            (ZMod.castHom hd123 (ZMod (p₁ * p₂ * p₃)) (u : ZMod d)))
      rw [← RingHom.comp_apply, ZMod.castHom_comp, ← RingHom.comp_apply, ZMod.castHom_comp]
    have hmap2 : ZMod.unitsMap hd2 u = w₂ := by
      rw [← h2_eq, ← h12_eq, ← hu]
      apply Units.ext
      change ZMod.castHom hd2 (ZMod p₂) (u : ZMod d) =
        ZMod.castHom (dvd_mul_left p₂ p₁) (ZMod p₂)
          (ZMod.castHom (dvd_mul_right (p₁ * p₂) p₃) (ZMod (p₁ * p₂))
            (ZMod.castHom hd123 (ZMod (p₁ * p₂ * p₃)) (u : ZMod d)))
      rw [← RingHom.comp_apply, ZMod.castHom_comp, ← RingHom.comp_apply, ZMod.castHom_comp]
    have hmap3 : ZMod.unitsMap hd3 u = w₃ := by
      rw [← h3_eq, ← hu]
      apply Units.ext
      change ZMod.castHom hd3 (ZMod p₃) (u : ZMod d) =
        ZMod.castHom (dvd_mul_left p₃ (p₁ * p₂)) (ZMod p₃)
          (ZMod.castHom hd123 (ZMod (p₁ * p₂ * p₃)) (u : ZMod d))
      rw [← RingHom.comp_apply, ZMod.castHom_comp]
    refine ⟨u, ?_⟩
    dsimp only [Φ, φ₁, φ₂, φ₃, signTrip]
    simp only [MonoidHom.prod_apply, MonoidHom.comp_apply, powMonoidHom_apply, hmap1, hmap2, hmap3]
    apply Prod.ext
    · cases b₁ <;> simp [w₁, hg₁]
    · apply Prod.ext
      · cases b₂ <;> simp [w₂, hg₂]
      · cases b₃ <;> simp [w₃, hg₃]
  have hsign_inj : Function.Injective signTrip := by
    have h1ne : (-1 : (ZMod p₁)ˣ) ≠ 1 := neg_one_ne_one_units (by have := hp₁.two_le; omega)
    have h2ne : (-1 : (ZMod p₂)ˣ) ≠ 1 := neg_one_ne_one_units (by have := hp₂.two_le; omega)
    have h3ne : (-1 : (ZMod p₃)ˣ) ≠ 1 := neg_one_ne_one_units (by have := hp₃.two_le; omega)
    rintro ⟨a₁, a₂, a₃⟩ ⟨b₁, b₂, b₃⟩ h
    simp only [signTrip, Prod.mk.injEq] at h
    rcases h with ⟨h1, h2, h3⟩
    have hb1 : a₁ = b₁ := by cases a₁ <;> cases b₁ <;> simp_all [h1ne.symm]
    have hb2 : a₂ = b₂ := by cases a₂ <;> cases b₂ <;> simp_all [h2ne.symm]
    have hb3 : a₃ = b₃ := by cases a₃ <;> cases b₃ <;> simp_all [h3ne.symm]
    simp [hb1, hb2, hb3]
  have hcard_ge8 : 8 ≤ Nat.card Φ.range := by
    let f : Bool × Bool × Bool → Φ.range := fun t ↦ ⟨signTrip t, hsign_mem t⟩
    have hfinj : Function.Injective f := fun t₁ t₂ h ↦ hsign_inj (congrArg Subtype.val h)
    calc 8 = Nat.card (Bool × Bool × Bool) := by simp
      _ ≤ Nat.card Φ.range := Nat.card_le_card_of_injective f hfinj
  have htop := (allPrimeComplementsGenerated_def q).mp hgen p₄ a₄ d hp₄ ha₄ hcop₄ hd_mul.symm
  have hrange_eq : Φ.range =
      Subgroup.closure ({Φ (-1 : (ZMod d)ˣ), Φ (ZMod.unitOfCoprime p₄ hcop₄.symm)} :
        Set ((ZMod p₁)ˣ × (ZMod p₂)ˣ × (ZMod p₃)ˣ)) := by
    rw [MonoidHom.range_eq_map, ← htop, MonoidHom.map_closure, Set.image_pair]
  have hord_le2 : orderOf (Φ (ZMod.unitOfCoprime p₄ hcop₄.symm)) ≤ 2 :=
    Nat.le_of_dvd two_pos (orderOf_dvd_of_pow_eq_one (hΦ_sq _))
  have hcard_le4 : Nat.card Φ.range ≤ 4 := by
    rw [hrange_eq]
    calc Nat.card (Subgroup.closure
          ({Φ (-1 : (ZMod d)ˣ), Φ (ZMod.unitOfCoprime p₄ hcop₄.symm)} : Set _))
        ≤ 2 * orderOf (Φ (ZMod.unitOfCoprime p₄ hcop₄.symm)) :=
          card_closure_pair_le_two_mul_orderOf _ _ (hΦ_sq _)
      _ ≤ 2 * 2 := Nat.mul_le_mul_left 2 hord_le2
      _ = 4 := rfl
  omega

end GroupTheoryHelpers

end Papers.arxiv_2304_14141
