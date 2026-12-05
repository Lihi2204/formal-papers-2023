module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios Chatzakos, Gergely Harcos, Ikuya
   Kaneko, "The Prime Geodesic Theorem in Arithmetic Progressions", arXiv:2309.04186 (v1),
   https://arxiv.org/abs/2309.04186v1 (DOI: https://doi.org/10.1093/imrn/rnae198). Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.NumberTheory.Sieve.Kloosterman
public import Papers.arxiv_2309_04186.ZagierLSeries

import Mathlib.Data.Finset.NatDivisors
import TauCeti.Data.ZMod.Count
import TauCeti.Data.ZMod.UnitSquare
import TauCeti.NumberTheory.LegendreSymbol.QuadraticCongruence

/-!
# Kloosterman Average Identity for Zagier Coefficients $\lambda_q(t^2 - 4)$

Formalizes the Soundararajan–Young Kloosterman average identity expressing the Zagier
coefficient $\lambda_q(t^2 - 4)$ for $t \ge 3$ and $q \ge 1$ as a divisor sum of
quadratic Kloosterman sums via quadratic root counting in $\mathbb{Z}/m\mathbb{Z}$.

## Main declarations

- `Papers.arxiv_2309_04186.zagierCoeff_sq_sub_four_eq_kloostermanSum`.

## Source correspondence

- arXiv:2309.04186v1: line 229.
-/

@[expose] public section

namespace Papers.arxiv_2309_04186

open Finset ArithmeticFunction
open TauCeti.Multiquadratic
open scoped Moebius

private lemma four_mul_factorization_two {D m : ℤ} (hm : D = 4 * m) (hm0 : m ≠ 0) :
    D.natAbs.factorization 2 = 2 + m.natAbs.factorization 2 := by
  have hm0' : m.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm0
  have h4m : D.natAbs = 4 * m.natAbs := by
    have := congrArg Int.natAbs hm; simpa [Int.natAbs_mul] using this
  rw [h4m, Nat.factorization_mul (by decide) hm0', Finsupp.add_apply,
    show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.Prime.factorization_pow Nat.prime_two,
    Finsupp.single_apply]; simp

private lemma sum_divisors_mul_coprime {R : Type*} [AddCommMonoid R] {n₁ n₂ : ℕ}
    (hn₁ : n₁ ≠ 0) (hcop : n₁.Coprime n₂) (f : ℕ → R) (g : ℕ × ℕ → R)
    (hg : ∀ d₁ ∈ n₁.divisors, ∀ d₂ ∈ n₂.divisors, g (d₁, d₂) = f (d₁ * d₂)) :
    ∑ d ∈ (n₁ * n₂).divisors, f d = ∑ p ∈ n₁.divisors ×ˢ n₂.divisors, g p := by
  classical
  rw [Nat.divisors_mul]
  refine (sum_bij (fun (p : ℕ × ℕ) _ ↦ p.1 * p.2) ?_ ?_ ?_ ?_).symm
  · rintro ⟨d₁, d₂⟩ hp; rw [mem_product] at hp; exact mem_mul.mpr ⟨d₁, hp.1, d₂, hp.2, rfl⟩
  · rintro ⟨d₁, d₂⟩ hp ⟨e₁, e₂⟩ hq heq; rw [mem_product] at hp hq; dsimp only at heq
    have hd₁ := (Nat.mem_divisors.mp hp.1).1; have hd₂ := (Nat.mem_divisors.mp hp.2).1
    have he₁ := (Nat.mem_divisors.mp hq.1).1; have he₂ := (Nat.mem_divisors.mp hq.2).1
    have h1 : d₁ = e₁ := Nat.dvd_antisymm
      ((hcop.coprime_dvd_left hd₁ |>.coprime_dvd_right he₂).dvd_of_dvd_mul_right
        (heq ▸ dvd_mul_right d₁ d₂))
      ((hcop.coprime_dvd_left he₁ |>.coprime_dvd_right hd₂).dvd_of_dvd_mul_right
        (heq.symm ▸ dvd_mul_right e₁ e₂))
    exact Prod.ext h1 (Nat.eq_of_mul_eq_mul_left
      (Nat.pos_of_dvd_of_pos hd₁ (Nat.pos_of_ne_zero hn₁)) (by simpa [h1] using heq))
  · intro d hd; obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := mem_mul.mp hd
    exact ⟨(d₁, d₂), mem_product.mpr ⟨hd₁, hd₂⟩, rfl⟩
  · rintro ⟨d₁, d₂⟩ hp; rw [mem_product] at hp; exact hg d₁ hp.1 d₂ hp.2

private lemma div_mul_coprime_eq {n₁ n₂ d₁ d₂ : ℕ} (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0)
    (hd₁ : d₁ ∣ n₁) (hd₂ : d₂ ∣ n₂) : (n₁ * n₂) / (d₁ * d₂) = (n₁ / d₁) * (n₂ / d₂) := by
  conv_lhs => rw [(Nat.mul_div_cancel' hd₁).symm, (Nat.mul_div_cancel' hd₂).symm]
  rw [show d₁ * (n₁ / d₁) * (d₂ * (n₂ / d₂)) = (d₁ * d₂) * ((n₁ / d₁) * (n₂ / d₂)) by ring]
  exact Nat.mul_div_cancel_left _ (Nat.mul_pos
    (Nat.pos_of_dvd_of_pos hd₁ (Nat.pos_of_ne_zero hn₁))
    (Nat.pos_of_dvd_of_pos hd₂ (Nat.pos_of_ne_zero hn₂)))

/-! ### Section 5: Kloosterman Identity for $\lambda_q(t^2 - 4)$ -/

private noncomputable def quadRootCount (m t : ℕ) : ℕ :=
  Nat.card {y : ZMod m // y ^ 2 + (t : ZMod m) * y + 1 = 0}

private noncomputable def kloostermanTerm (d t : ℕ) : ℝ :=
  ∑ m ∈ d.divisors, (μ (d / m) : ℝ) * (quadRootCount m t : ℝ)

private noncomputable def syCoeff (q t : ℕ) : ℝ :=
  ∑ d ∈ q.divisors with (∃ q₁ ≤ q, q₁ ^ 2 * d = q), kloostermanTerm d t

private lemma kloosterman_avg_eq_kloostermanTerm {d : ℕ} (hd : 1 ≤ d) (t : ℕ) :
    (1 / (d : ℂ)) * ∑ k ∈ range d,
        CircleMethod.stdExp (((k : ℝ) * (t : ℝ)) / (d : ℝ)) *
          Int.kloostermanSum ((k : ℤ) ^ 2) 1 d =
      (kloostermanTerm d t : ℂ) := by
  classical
  have : NeZero d := ⟨by omega⟩
  have hrange : (∑ k ∈ range d,
      CircleMethod.stdExp (((k : ℝ) * (t : ℝ)) / (d : ℝ)) *
        Int.kloostermanSum ((k : ℤ) ^ 2) 1 d) =
      ∑ k : ZMod d, ZMod.stdExpChar d (k * (t : ZMod d)) *
        ∑ u : (ZMod d)ˣ, ZMod.stdExpChar d (k ^ 2 * (u : ZMod d) + (↑u⁻¹ : ZMod d)) := by
    rw [← ZMod.sum_val_eq_sum_range]
    refine sum_congr rfl fun k _ ↦ ?_
    have h1 : CircleMethod.stdExp (((k.val : ℝ) * (t : ℝ)) / (d : ℝ)) =
        ZMod.stdExpChar d (k * (t : ZMod d)) := by
      rw [show ((k.val : ℝ) * (t : ℝ)) / (d : ℝ) = ((k.val * t : ℕ) : ℝ) / (d : ℝ) by
            push_cast; rfl, ← ZMod.stdExpChar_natCast d (k.val * t)]; simp
    have h2 : Int.kloostermanSum ((k.val : ℤ) ^ 2) 1 d =
        ∑ u : (ZMod d)ˣ, ZMod.stdExpChar d (k ^ 2 * (u : ZMod d) + (↑u⁻¹ : ZMod d)) := by
      rw [Int.kloostermanSum_eq_sum]; refine sum_congr rfl fun u _ ↦ ?_; simp
    rw [h1, h2]
  have hswap : (∑ k : ZMod d, ZMod.stdExpChar d (k * (t : ZMod d)) *
      ∑ u : (ZMod d)ˣ, ZMod.stdExpChar d (k ^ 2 * (u : ZMod d) + (↑u⁻¹ : ZMod d))) =
      ∑ y : ZMod d, ∑ u : (ZMod d)ˣ,
        ZMod.stdExpChar d ((y ^ 2 + (t : ZMod d) * y + 1) * (u : ZMod d)) := by
    simp_rw [mul_sum, ← ZMod.stdExpChar_add]; rw [sum_comm]
    let mulU (u : (ZMod d)ˣ) : ZMod d ≃ ZMod d :=
      ⟨fun k ↦ k * (u : ZMod d), fun y ↦ y * (↑u⁻¹ : ZMod d),
        fun k ↦ by dsimp only; rw [mul_assoc, Units.mul_inv, mul_one],
        fun y ↦ by dsimp only; rw [mul_assoc, Units.inv_mul, mul_one]⟩
    calc ∑ u : (ZMod d)ˣ, ∑ k : ZMod d,
          ZMod.stdExpChar d (k * (t : ZMod d) + (k ^ 2 * (u : ZMod d) + (↑u⁻¹ : ZMod d)))
        = ∑ u : (ZMod d)ˣ, ∑ y : ZMod d,
            ZMod.stdExpChar d ((y ^ 2 + (t : ZMod d) * y + 1) * (↑u⁻¹ : ZMod d)) := by
          refine sum_congr rfl fun u _ ↦ Fintype.sum_equiv (mulU u) _ _ fun k ↦ ?_
          congr 1; dsimp only [mulU]
          have hu : (u : ZMod d) * (↑u⁻¹ : ZMod d) = 1 := Units.mul_inv u
          calc k * (t : ZMod d) + (k ^ 2 * (u : ZMod d) + (↑u⁻¹ : ZMod d))
              = k ^ 2 * (u : ZMod d) * ((u : ZMod d) * (↑u⁻¹ : ZMod d)) +
                  k * (t : ZMod d) * ((u : ZMod d) * (↑u⁻¹ : ZMod d)) + (↑u⁻¹ : ZMod d) := by
                rw [hu]; ring
            _ = ((k * (u : ZMod d)) ^ 2 + (t : ZMod d) * (k * (u : ZMod d)) + 1) *
                  (↑u⁻¹ : ZMod d) := by ring
      _ = ∑ y : ZMod d, ∑ u : (ZMod d)ˣ,
            ZMod.stdExpChar d ((y ^ 2 + (t : ZMod d) * y + 1) * (↑u⁻¹ : ZMod d)) := sum_comm
      _ = ∑ y : ZMod d, ∑ u : (ZMod d)ˣ,
            ZMod.stdExpChar d ((y ^ 2 + (t : ZMod d) * y + 1) * (u : ZMod d)) :=
          sum_congr rfl fun y _ ↦ Fintype.sum_equiv (Equiv.inv (ZMod d)ˣ) _ _ fun _ ↦ by simp
  have hram : (∑ y : ZMod d, ∑ u : (ZMod d)ˣ,
      ZMod.stdExpChar d ((y ^ 2 + (t : ZMod d) * y + 1) * (u : ZMod d))) =
      ∑ m ∈ d.divisors, (μ (d / m) : ℂ) * ((d : ℂ) * (quadRootCount m t : ℂ)) := by
    have hinner : ∀ y : ZMod d, (∑ u : (ZMod d)ˣ,
        ZMod.stdExpChar d ((y ^ 2 + (t : ZMod d) * y + 1) * (u : ZMod d))) =
        ∑ m ∈ d.divisors with m ∣ (y ^ 2 + (t : ZMod d) * y + 1).val,
          (m : ℂ) * (μ (d / m) : ℂ) := fun y ↦ by
      set z := y ^ 2 + (t : ZMod d) * y + 1
      have h1 := Int.kloostermanSum_zero_right_eq_sum (z.val : ℤ) d
      have h2 := Int.kloostermanSum_natCast_zero_right_eq_ramanujanSum d z.val
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at h1 h2
      rw [← h1, h2, Nat.ramanujanSum_eq_sum_divisors_filter]; push_cast; rfl
    simp_rw [hinner, sum_filter]; rw [sum_comm]
    refine sum_congr rfl fun m hm ↦ ?_
    have : NeZero m := ⟨(Nat.pos_of_mem_divisors hm).ne'⟩
    have hmd : m ∣ d := Nat.dvd_of_mem_divisors hm
    have hiff : ∀ y : ZMod d, m ∣ (y ^ 2 + (t : ZMod d) * y + 1).val ↔
        (y.val : ZMod m) ^ 2 + (t : ZMod m) * (y.val : ZMod m) + 1 = 0 := fun y ↦ by
      rw [← ZMod.natCast_eq_zero_iff]
      have hc : ∀ x : ZMod d, (x.val : ZMod m) = ZMod.castHom hmd (ZMod m) x := fun x ↦ by
        rw [ZMod.castHom_apply, ZMod.natCast_val]
      rw [hc, map_add, map_add, map_pow, map_mul, map_one, map_natCast, ← hc y]
    have hsum_m : (∑ y : ZMod d, if m ∣ (y ^ 2 + (t : ZMod d) * y + 1).val then
        (m : ℂ) * (μ (d / m) : ℂ) else 0) =
        (μ (d / m) : ℂ) * ((m : ℂ) * (#{y : ZMod d |
          (y.val : ZMod m) ^ 2 + (t : ZMod m) * (y.val : ZMod m) + 1 = 0} : ℂ)) := by
      simp_rw [hiff]; rw [← sum_filter, sum_const, nsmul_eq_mul]; ring
    have hcard := congrArg (Nat.cast (R := ℂ))
      (ZMod.mul_card_filter_natCast_val hmd (fun w : ZMod m ↦ w ^ 2 + (t : ZMod m) * w + 1 = 0))
    push_cast at hcard
    have hqcard : quadRootCount m t = #{w : ZMod m | w ^ 2 + (t : ZMod m) * w + 1 = 0} := by
      rw [quadRootCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hsum_m, hcard, hqcard]
  rw [hrange, hswap, hram, mul_sum, kloostermanTerm]; push_cast
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine sum_congr rfl fun m _ ↦ ?_; field_simp

private lemma quadRootCount_mul_of_coprime {m₁ m₂ : ℕ} (hcop : m₁.Coprime m₂) (t : ℕ) :
    quadRootCount (m₁ * m₂) t = quadRootCount m₁ t * quadRootCount m₂ t := by
  let e := ZMod.chineseRemainder hcop
  let e' : {y : ZMod (m₁ * m₂) // y ^ 2 + (t : ZMod (m₁ * m₂)) * y + 1 = 0} ≃
      {y₁ : ZMod m₁ // y₁ ^ 2 + (t : ZMod m₁) * y₁ + 1 = 0} ×
        {y₂ : ZMod m₂ // y₂ ^ 2 + (t : ZMod m₂) * y₂ + 1 = 0} :=
    { toFun := fun ⟨y, hy⟩ ↦
        (⟨(e y).1, by simpa using congrArg Prod.fst (congrArg e hy)⟩,
         ⟨(e y).2, by simpa using congrArg Prod.snd (congrArg e hy)⟩)
      invFun := fun ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩ ↦
        ⟨e.symm (y₁, y₂), e.injective (by
          simp only [map_add, map_pow, map_mul, map_natCast, map_one, _root_.map_zero,
            RingEquiv.apply_symm_apply]
          exact Prod.ext (by simpa using hy₁) (by simpa using hy₂))⟩
      left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e.symm_apply_apply y)
      right_inv := fun ⟨⟨y₁, _⟩, ⟨y₂, _⟩⟩ ↦
        Prod.ext (Subtype.ext (congrArg Prod.fst (e.apply_symm_apply (y₁, y₂))))
          (Subtype.ext (congrArg Prod.snd (e.apply_symm_apply (y₁, y₂)))) }
  rw [quadRootCount, quadRootCount, quadRootCount, Nat.card_congr e', Nat.card_prod]

private lemma kloostermanTerm_mul_of_coprime {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (hcop : d₁.Coprime d₂) (t : ℕ) :
    kloostermanTerm (d₁ * d₂) t = kloostermanTerm d₁ t * kloostermanTerm d₂ t := by
  simp only [kloostermanTerm]; rw [sum_mul_sum, ← sum_product']
  refine sum_divisors_mul_coprime (by omega) hcop _ _ fun m₁ hm₁ m₂ hm₂ ↦ ?_
  have hd₁' := (Nat.mem_divisors.mp hm₁).1; have hd₂' := (Nat.mem_divisors.mp hm₂).1
  have hcop_d := (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hd₁')).coprime_dvd_right
    (Nat.div_dvd_of_dvd hd₂')
  rw [div_mul_coprime_eq (by omega) (by omega) hd₁' hd₂',
    isMultiplicative_moebius.map_mul_of_coprime hcop_d, Int.cast_mul,
    quadRootCount_mul_of_coprime ((hcop.coprime_dvd_left hd₁').coprime_dvd_right hd₂'),
    Nat.cast_mul]; ring

private lemma syCoeff_mul_of_coprime {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hcop : q₁.Coprime q₂) (t : ℕ) : syCoeff (q₁ * q₂) t = syCoeff q₁ t * syCoeff q₂ t := by
  simp only [syCoeff]; rw [sum_mul_sum, ← sum_product']
  refine (sum_bij (fun (p : ℕ × ℕ) _ ↦ p.1 * p.2) ?_ ?_ ?_ ?_).symm
  · rintro ⟨d₁, d₂⟩ hp; simp only [mem_product, mem_filter, Nat.mem_divisors] at hp ⊢
    obtain ⟨a₁, ha1_le, ha₁⟩ := hp.1.2; obtain ⟨a₂, ha2_le, ha₂⟩ := hp.2.2
    exact ⟨⟨mul_dvd_mul hp.1.1.1 hp.2.1.1, Nat.mul_ne_zero (by omega) (by omega)⟩,
      a₁ * a₂, Nat.mul_le_mul ha1_le ha2_le, by rw [mul_pow, ← ha₁, ← ha₂]; ring⟩
  · rintro ⟨d₁, d₂⟩ hp ⟨e₁, e₂⟩ hq heq
    simp only [mem_product, mem_filter, Nat.mem_divisors] at hp hq; dsimp only at heq
    have hd₁ := hp.1.1.1; have hd₂ := hp.2.1.1; have he₁ := hq.1.1.1; have he₂ := hq.2.1.1
    have h1 : d₁ = e₁ := Nat.dvd_antisymm
      ((hcop.coprime_dvd_left hd₁ |>.coprime_dvd_right he₂).dvd_of_dvd_mul_right
        (heq ▸ dvd_mul_right d₁ d₂))
      ((hcop.coprime_dvd_left he₁ |>.coprime_dvd_right hd₂).dvd_of_dvd_mul_right
        (heq.symm ▸ dvd_mul_right e₁ e₂))
    exact Prod.ext h1 (Nat.eq_of_mul_eq_mul_left
      (Nat.pos_of_dvd_of_pos hd₁ (by omega)) (by simpa [h1] using heq))
  · intro d hd; simp only [mem_filter, Nat.mem_divisors] at hd
    obtain ⟨a, _, ha⟩ := hd.2
    obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := _root_.exists_dvd_and_dvd_of_dvd_mul hd.1.1
    obtain ⟨a₁, a₂, ha₁, ha₂, rfl⟩ := _root_.exists_dvd_and_dvd_of_dvd_mul
      (dvd_trans (dvd_pow_self a (by decide)) ⟨d₁ * d₂, ha.symm⟩)
    have hX : (a₁ ^ 2 * d₁).Coprime q₂ :=
      ((hcop.coprime_dvd_left ha₁).pow_left 2).mul_left (hcop.coprime_dvd_left hd₁)
    have hY : (a₂ ^ 2 * d₂).Coprime q₁ :=
      ((hcop.coprime_dvd_right ha₂).symm.pow_left 2).mul_left (hcop.coprime_dvd_right hd₂).symm
    have hmul : (a₁ ^ 2 * d₁) * (a₂ ^ 2 * d₂) = q₁ * q₂ := by
      calc (a₁ ^ 2 * d₁) * (a₂ ^ 2 * d₂) = (a₁ * a₂) ^ 2 * (d₁ * d₂) := by ring
        _ = q₁ * q₂ := ha
    have hq₁_eq : a₁ ^ 2 * d₁ = q₁ := Nat.dvd_antisymm
      (hX.dvd_of_dvd_mul_right ⟨a₂ ^ 2 * d₂, by rw [hmul]⟩)
      (hY.symm.dvd_of_dvd_mul_right ⟨q₂, by rw [← hmul]⟩)
    have hq₂_eq : a₂ ^ 2 * d₂ = q₂ := Nat.eq_of_mul_eq_mul_left (by omega : 0 < q₁)
      (by rw [← hmul, hq₁_eq])
    exact ⟨(d₁, d₂), mem_product.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd₁, by omega⟩,
      ⟨a₁, by nlinarith [Nat.pos_of_dvd_of_pos hd₁ hq₁], hq₁_eq⟩⟩,
      mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd₂, by omega⟩,
        ⟨a₂, by nlinarith [Nat.pos_of_dvd_of_pos hd₂ hq₂], hq₂_eq⟩⟩⟩, rfl⟩
  · rintro ⟨d₁, d₂⟩ hp; simp only [mem_product, mem_filter, Nat.mem_divisors] at hp
    exact (kloostermanTerm_mul_of_coprime (Nat.pos_of_dvd_of_pos hp.1.1.1 hq₁)
      (Nat.pos_of_dvd_of_pos hp.2.1.1 hq₂)
      ((hcop.coprime_dvd_left hp.1.1.1).coprime_dvd_right hp.2.1.1) t).symm

private lemma natCard_zmod_sq_eq_zero {p : ℕ} (hp : p.Prime) (n : ℕ) :
    Nat.card {z : ZMod (p ^ n) // z ^ 2 = 0} = p ^ (n / 2) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have hpow : (n + 1) / 2 + n / 2 = n := by omega
  have hdvd_iff : ∀ z : ZMod (p ^ n), z ^ 2 = 0 ↔ p ^ ((n + 1) / 2) ∣ z.val := fun z ↦ by
    conv_lhs => rw [← ZMod.natCast_zmod_val z, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    rcases eq_or_ne z.val 0 with hz0 | hz0
    · simp [hz0]
    · rw [hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 hz0),
        hp.pow_dvd_iff_le_factorization hz0, Nat.factorization_pow, Finsupp.smul_apply,
        smul_eq_mul]; omega
  have hlt_mul : ∀ j : Fin (p ^ (n / 2)), j.1 * p ^ ((n + 1) / 2) < p ^ n := fun j ↦ by
    calc j.1 * p ^ ((n + 1) / 2) < p ^ (n / 2) * p ^ ((n + 1) / 2) :=
          Nat.mul_lt_mul_of_pos_right j.2 (pow_pos hp.pos _)
      _ = p ^ n := by rw [← pow_add, add_comm, hpow]
  let e : {z : ZMod (p ^ n) // z ^ 2 = 0} ≃ Fin (p ^ (n / 2)) :=
    { toFun := fun ⟨z, _⟩ ↦ ⟨z.val / p ^ ((n + 1) / 2),
        Nat.div_lt_of_lt_mul (by rw [← pow_add, hpow]; exact z.val_lt)⟩
      invFun := fun j ↦ ⟨((j.1 * p ^ ((n + 1) / 2) : ℕ) : ZMod (p ^ n)), (hdvd_iff _).mpr (by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt_mul j)]; exact dvd_mul_left _ _)⟩
      left_inv := fun ⟨z, hz⟩ ↦ Subtype.ext <| by
        have hdv := (hdvd_iff z).mp hz; apply ZMod.val_injective
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by rw [Nat.div_mul_cancel hdv]; exact z.val_lt),
          Nat.div_mul_cancel hdv]
      right_inv := fun j ↦ Fin.ext <| by
        dsimp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt_mul j),
          Nat.mul_div_cancel _ (pow_pos hp.pos _)] }
  rw [Nat.card_congr e, Nat.card_fin]

private lemma natCard_zmod_sq_eq_mul_sq {p : ℕ} (hp : p.Prime) (w r : ℕ) (E : ℤ) :
    Nat.card {z : ZMod (p ^ (2 * w + r)) //
        z ^ 2 = (p : ZMod (p ^ (2 * w + r))) ^ (2 * w) * (E : ZMod (p ^ (2 * w + r)))} =
      p ^ w * Nat.card {y : ZMod (p ^ r) // y ^ 2 = (E : ZMod (p ^ r))} := by
  have : NeZero (p ^ (2 * w + r)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hpow : p ^ (2 * w + r) = p ^ (2 * w) * p ^ r := pow_add p (2 * w) r
  have hpow2 : p ^ (2 * w) = p ^ w * p ^ w := by rw [← pow_add, two_mul]
  have hdvd_z : ∀ z : ZMod (p ^ (2 * w + r)),
      z ^ 2 = (p : ZMod (p ^ (2 * w + r))) ^ (2 * w) * (E : ZMod (p ^ (2 * w + r))) →
      p ^ w ∣ z.val := fun z hz ↦ by
    have hz' : (((z.val : ℤ) ^ 2 - (p : ℤ) ^ (2 * w) * E : ℤ) : ZMod (p ^ (2 * w + r))) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val, hz, sub_self]
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz'
    have h2w : (p : ℤ) ^ (2 * w) ∣ (z.val : ℤ) ^ 2 := (dvd_sub_left (dvd_mul_right _ E)).mp
      (dvd_trans (by rw [hpow, Nat.cast_mul]; exact dvd_mul_right _ _) ⟨c, hc⟩)
    have h2w_nat : p ^ (2 * w) ∣ z.val ^ 2 := Int.natCast_dvd_natCast.mp (by push_cast; exact h2w)
    rcases eq_or_ne z.val 0 with hz0 | hz0
    · simp [hz0]
    · rw [hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 hz0), Nat.factorization_pow,
        Finsupp.smul_apply, smul_eq_mul] at h2w_nat
      exact (hp.pow_dvd_iff_le_factorization hz0).mpr (by omega)
  have hcond : ∀ y₀ : ℕ,
      (((p ^ w * y₀ : ℕ) : ZMod (p ^ (2 * w + r))) ^ 2 =
        (p : ZMod (p ^ (2 * w + r))) ^ (2 * w) * (E : ZMod (p ^ (2 * w + r)))) ↔
      (y₀ : ZMod (p ^ r)) ^ 2 = (E : ZMod (p ^ r)) := fun y₀ ↦ by
    rw [← sub_eq_zero, ← sub_eq_zero (a := (y₀ : ZMod (p ^ r)) ^ 2)]
    have hL : ((p ^ w * y₀ : ℕ) : ZMod (p ^ (2 * w + r))) ^ 2 -
        (p : ZMod (p ^ (2 * w + r))) ^ (2 * w) * (E : ZMod (p ^ (2 * w + r))) =
        ((((p : ℤ) ^ (2 * w) * ((y₀ : ℤ) ^ 2 - E)) : ℤ) : ZMod (p ^ (2 * w + r))) := by
      push_cast; ring
    have hR : (y₀ : ZMod (p ^ r)) ^ 2 - (E : ZMod (p ^ r)) =
        (((y₀ : ℤ) ^ 2 - E : ℤ) : ZMod (p ^ r)) := by push_cast; rfl
    rw [hL, hR, ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd,
      hpow, Nat.cast_mul, Nat.cast_pow]
    exact mul_dvd_mul_iff_left (pow_ne_zero (2 * w) (Int.natCast_ne_zero.mpr hp.ne_zero))
  let e : {z : ZMod (p ^ (2 * w + r)) //
      z ^ 2 = (p : ZMod (p ^ (2 * w + r))) ^ (2 * w) * (E : ZMod (p ^ (2 * w + r)))} ≃
      {y : ZMod (p ^ r) // y ^ 2 = (E : ZMod (p ^ r))} × Fin (p ^ w) :=
    { toFun := fun ⟨z, hz⟩ ↦
        let y₀ := z.val / p ^ w
        have hy₀_lt : y₀ < p ^ r * p ^ w := Nat.div_lt_of_lt_mul (calc
          z.val < p ^ (2 * w + r) := z.val_lt
          _ = p ^ w * (p ^ r * p ^ w) := by rw [hpow, hpow2]; ring)
        (⟨(y₀ : ZMod (p ^ r)), (hcond y₀).mp
          (by rwa [Nat.mul_div_cancel' (hdvd_z z hz), ZMod.natCast_zmod_val])⟩,
         ⟨y₀ / p ^ r, Nat.div_lt_of_lt_mul hy₀_lt⟩)
      invFun := fun ⟨⟨y, hy⟩, b⟩ ↦
        let y₀ := y.val + p ^ r * b.1
        ⟨((p ^ w * y₀ : ℕ) : ZMod (p ^ (2 * w + r))),
          (hcond y₀).mpr (by rw [show (y₀ : ZMod (p ^ r)) = y by simp [y₀]]; exact hy)⟩
      left_inv := fun ⟨z, hz⟩ ↦ Subtype.ext <| by
        set y₀ := z.val / p ^ w
        have hy₀_eq : (y₀ : ZMod (p ^ r)).val + p ^ r * (y₀ / p ^ r) = y₀ := by
          rw [ZMod.val_natCast, Nat.mod_add_div]
        simp only; rw [hy₀_eq, Nat.mul_div_cancel' (hdvd_z z hz), ZMod.natCast_zmod_val]
      right_inv := fun ⟨⟨y, _⟩, b⟩ ↦ by
        have hlt : p ^ w * (y.val + p ^ r * b.1) < p ^ (2 * w + r) := by
          have hy_lt := y.val_lt; have hb_le : b.1 + 1 ≤ p ^ w := b.2
          calc p ^ w * (y.val + p ^ r * b.1) < p ^ w * (p ^ r * p ^ w) :=
                Nat.mul_lt_mul_of_pos_left (by nlinarith) (pow_pos hp.pos w)
            _ = p ^ (2 * w + r) := by rw [hpow, hpow2]; ring
        have hy₀_eq : (p ^ w * (y.val + p ^ r * b.1) : ℕ) % p ^ (2 * w + r) / p ^ w =
            y.val + p ^ r * b.1 := by
          rw [Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel_left _ (pow_pos hp.pos w)]
        refine Prod.ext (Subtype.ext ?_) (Fin.ext ?_) <;> dsimp only <;>
          rw [ZMod.val_natCast, hy₀_eq]
        · simp
        · rw [Nat.add_mul_div_left _ _ (pow_pos hp.pos r), Nat.div_eq_of_lt y.val_lt, zero_add] }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_fin, mul_comm]

private lemma two_mul_quadRootCount_two_pow (k t : ℕ) :
    2 * quadRootCount (2 ^ k) t =
      Nat.card {z : ZMod (2 ^ (k + 2)) //
        z ^ 2 = (((t : ℤ) ^ 2 - 4 : ℤ) : ZMod (2 ^ (k + 2)))} := by
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k two_ne_zero⟩
  have : NeZero (2 ^ (k + 2)) := ⟨pow_ne_zero _ two_ne_zero⟩
  set N : ℕ := 2 ^ k; have hNpos : 0 < N := pow_pos two_pos k
  have h2k2_nat : 2 ^ (k + 2) = 4 * N := by simp [N, pow_add]; ring
  have h2k2 : ((2 ^ (k + 2) : ℕ) : ℤ) = 4 * (N : ℤ) := by exact_mod_cast h2k2_nat
  have hdvd_z : ∀ z : ZMod (2 ^ (k + 2)),
      z ^ 2 = (((t : ℤ) ^ 2 - 4 : ℤ) : ZMod (2 ^ (k + 2))) →
      (2 : ℤ) ∣ (z.val : ℤ) - (t : ℤ) := fun z hz ↦ by
    have hz' : (((z.val : ℤ) ^ 2 - ((t : ℤ) ^ 2 - 4) : ℤ) : ZMod (2 ^ (k + 2))) = 0 := by
      rw [Int.cast_sub, Int.cast_pow, Int.cast_natCast, ZMod.natCast_zmod_val, hz, sub_self]
    have h4 : (4 : ℤ) ∣ (z.val : ℤ) ^ 2 - ((t : ℤ) ^ 2 - 4) := dvd_trans
      (by rw [h2k2]; exact dvd_mul_right 4 _) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz')
    have hm := Int.emod_eq_zero_of_dvd (show (2 : ℤ) ∣ (z.val : ℤ) ^ 2 - (t : ℤ) ^ 2 by
      rw [show (z.val : ℤ) ^ 2 - (t : ℤ) ^ 2 = ((z.val : ℤ) ^ 2 - ((t : ℤ) ^ 2 - 4)) - 4 by ring]
      exact dvd_sub (dvd_trans (by decide) h4) (by decide))
    have hsq2 : ∀ a : ℤ, (a ^ 2) % 2 = a % 2 := fun a ↦ by
      rcases Int.emod_two_eq_zero_or_one a with h | h <;> rw [sq, Int.mul_emod, h] <;> norm_num
    rw [Int.sub_emod, hsq2, hsq2] at hm; exact Int.dvd_of_emod_eq_zero (by omega)
  have hcond : ∀ r : ℕ, (((2 * r + t : ℕ) : ZMod (2 ^ (k + 2))) ^ 2 =
      (((t : ℤ) ^ 2 - 4 : ℤ) : ZMod (2 ^ (k + 2)))) ↔
      (r : ZMod (2 ^ k)) ^ 2 + (t : ZMod (2 ^ k)) * (r : ZMod (2 ^ k)) + 1 = 0 := fun r ↦ by
    rw [← sub_eq_zero]
    have hL : ((2 * r + t : ℕ) : ZMod (2 ^ (k + 2))) ^ 2 -
        (((t : ℤ) ^ 2 - 4 : ℤ) : ZMod (2 ^ (k + 2))) =
        ((4 * ((r : ℤ) ^ 2 + (t : ℤ) * (r : ℤ) + 1) : ℤ) : ZMod (2 ^ (k + 2))) := by
      push_cast; ring
    have hR : (r : ZMod (2 ^ k)) ^ 2 + (t : ZMod (2 ^ k)) * (r : ZMod (2 ^ k)) + 1 =
        ((((r : ℤ) ^ 2 + (t : ℤ) * (r : ℤ) + 1) : ℤ) : ZMod (2 ^ k)) := by push_cast; rfl
    rw [hL, hR, ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd, h2k2]
    exact mul_dvd_mul_iff_left (by decide)
  have h2r_eq : ∀ z : ZMod (2 ^ (k + 2)),
      z ^ 2 = (((t : ℤ) ^ 2 - 4 : ℤ) : ZMod (2 ^ (k + 2))) →
      let r := (((z.val : ℤ) - (t : ℤ)) % (2 ^ (k + 2) : ℤ)).toNat / 2
      r < 2 * N ∧ ((2 * r + t : ℕ) : ZMod (2 ^ (k + 2))) = z := fun z hz ↦ by
    set diff := (((z.val : ℤ) - (t : ℤ)) % (2 ^ (k + 2) : ℤ)).toNat
    have hpos_m : 0 ≤ ((z.val : ℤ) - (t : ℤ)) % (2 ^ (k + 2) : ℤ) :=
      Int.emod_nonneg _ (by positivity)
    have hlt_m := Int.emod_lt_of_pos ((z.val : ℤ) - (t : ℤ)) (by positivity : (0 : ℤ) < 2 ^ (k + 2))
    have h2p : (2 : ℤ) ∣ (2 ^ (k + 2) : ℤ) := by
      have : ((2 ^ (k + 2) : ℕ) : ℤ) = (2 ^ (k + 2) : ℤ) := by push_cast; rfl
      rw [← this, h2k2]; exact ⟨2 * (N : ℤ), by ring⟩
    have hdiv : 2 ∣ diff := Int.natCast_dvd_natCast.mp (by
      rw [Int.toNat_of_nonneg hpos_m, Int.emod_def]
      exact dvd_sub (hdvd_z z hz) (dvd_mul_of_dvd_left h2p _))
    have h2r : (2 * (diff / 2) : ℤ) = ((z.val : ℤ) - (t : ℤ)) % (2 ^ (k + 2) : ℤ) := by
      have := Nat.mul_div_cancel' hdiv; have := Int.toNat_of_nonneg hpos_m; omega
    have hdiff_lt : diff < 4 * N := by
      have h1 : (diff : ℤ) < ((2 ^ (k + 2) : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg hpos_m]; push_cast; exact hlt_m
      rw [h2k2] at h1; exact_mod_cast h1
    refine ⟨by omega, ?_⟩
    rw [← ZMod.natCast_zmod_val z]
    refine (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Int.natCast_modEq_iff.mp ?_)
    rw [Int.ModEq]; push_cast; rw [h2r, Int.emod_add_emod, sub_add_cancel]
  let e : {y : ZMod (2 ^ k) // y ^ 2 + (t : ZMod (2 ^ k)) * y + 1 = 0} × Fin 2 ≃
      {z : ZMod (2 ^ (k + 2)) // z ^ 2 = (((t : ℤ) ^ 2 - 4 : ℤ) : ZMod (2 ^ (k + 2)))} :=
    { toFun := fun ⟨⟨y, hy⟩, b⟩ ↦
        ⟨((2 * (y.val + 2 ^ k * b.1) + t : ℕ) : ZMod (2 ^ (k + 2))),
          (hcond _).mpr (by rwa [show ((y.val + 2 ^ k * b.1 : ℕ) : ZMod (2 ^ k)) = y by simp])⟩
      invFun := fun ⟨z, hz⟩ ↦
        let r := (((z.val : ℤ) - (t : ℤ)) % (2 ^ (k + 2) : ℤ)).toNat / 2
        (⟨(r : ZMod (2 ^ k)), (hcond r).mp (by rwa [(h2r_eq z hz).2])⟩,
         ⟨r / 2 ^ k, Nat.div_lt_of_lt_mul (by change r < N * 2; have := (h2r_eq z hz).1; omega)⟩)
      left_inv := fun ⟨⟨y, _⟩, b⟩ ↦ by
        set r := y.val + 2 ^ k * b.1
        have hr_lt : r < 2 * N := by
          have : N * b.1 ≤ N := by rcases (by omega : b.1 = 0 ∨ b.1 = 1) with hb | hb <;> simp [hb]
          change y.val + N * b.1 < 2 * N; have := y.val_lt; omega
        have hdiff_eq : ((((2 * r + t : ℕ) : ZMod (2 ^ (k + 2))).val : ℤ) - (t : ℤ)) %
            (2 ^ (k + 2) : ℤ) = (2 * r : ℤ) := by
          rw [ZMod.val_natCast, Int.natCast_emod]
          have hcm : ((2 ^ (k + 2) : ℕ) : ℤ) = (2 ^ (k + 2) : ℤ) := by push_cast; rfl
          rw [hcm, Int.sub_emod, Int.emod_emod, ← Int.sub_emod,
            show (((2 * r + t : ℕ) : ℤ) - (t : ℤ)) = (2 * r : ℤ) by push_cast; ring,
            Int.emod_eq_of_lt (by positivity) (by rw [← hcm, h2k2]; omega)]
        have hr_rec : (((((2 * r + t : ℕ) : ZMod (2 ^ (k + 2))).val : ℤ) - (t : ℤ)) %
            (2 ^ (k + 2) : ℤ)).toNat / 2 = r := by rw [hdiff_eq]; omega
        refine Prod.ext (Subtype.ext ?_) (Fin.ext ?_)
        · dsimp only; rw [hr_rec]; simp [r]
        · change (((((2 * r + t : ℕ) : ZMod (2 ^ (k + 2))).val : ℤ) - (t : ℤ)) %
            (2 ^ (k + 2) : ℤ)).toNat / 2 / 2 ^ k = b.1
          rw [hr_rec, Nat.add_mul_div_left _ _ hNpos, Nat.div_eq_of_lt y.val_lt, zero_add]
      right_inv := fun ⟨z, hz⟩ ↦ Subtype.ext <| by
        set r := (((z.val : ℤ) - (t : ℤ)) % (2 ^ (k + 2) : ℤ)).toNat / 2
        have hy_eq : (r : ZMod (2 ^ k)).val + 2 ^ k * (r / 2 ^ k) = r := by
          rw [ZMod.val_natCast, Nat.mod_add_div]
        simp only; rw [hy_eq, (h2r_eq z hz).2] }
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_fin, mul_comm, quadRootCount]

private lemma natCard_zmod_two_pow_one {r : ℕ} (hr : 3 ≤ r) :
    Nat.card {y : ZMod (2 ^ r) // y ^ 2 = 1} = 4 := by
  have : NeZero (2 ^ r) := ⟨pow_ne_zero r two_ne_zero⟩
  set M : ℕ := 2 ^ (r - 2); have hM2 : 2 ≤ M := le_self_pow₀ (by decide) (by omega)
  have h2r : 2 ^ r = 4 * M := by rw [show r = (r - 2) + 2 by omega, pow_add]; ring
  have h2r_Z : ((2 ^ r : ℕ) : ℤ) = 4 * (M : ℤ) := by exact_mod_cast h2r
  have hsq : ∀ y : ZMod (2 ^ r), y ^ 2 = 1 ↔
      y.val = 1 ∨ y.val = 1 + 2 * M ∨ y.val = 2 * M - 1 ∨ y.val = 4 * M - 1 := fun y ↦ by
    constructor
    · intro hy
      have hdvd : (4 * (M : ℤ)) ∣ ((y.val : ℤ) - 1) * ((y.val : ℤ) + 1) := by
        have h0 : ((((y.val : ℤ) - 1) * ((y.val : ℤ) + 1) : ℤ) : ZMod (2 ^ r)) = 0 := by
          push_cast; rw [ZMod.natCast_zmod_val]; linear_combination hy
        rw [← h2r_Z]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
      have hodd : (y.val : ℤ) % 2 = 1 := by
        have h2m : (2 : ℤ) ∣ ((y.val : ℤ) - 1) * ((y.val : ℤ) + 1) :=
          dvd_trans (⟨2 * (M : ℤ), by ring⟩ : (2 : ℤ) ∣ 4 * (M : ℤ)) hdvd
        rcases Int.even_or_odd (y.val : ℤ) with ⟨b, hb⟩ | ⟨b, hb⟩
        · exfalso
          have h1 : ((y.val : ℤ) - 1) * ((y.val : ℤ) + 1) = 2 * (2 * b ^ 2) - 1 := by rw [hb]; ring
          omega
        · omega
      set a : ℤ := ((y.val : ℤ) - 1) / 2
      have hy1 : (y.val : ℤ) - 1 = 2 * a := by omega
      have hpow_dvd : (M : ℤ) ∣ a * (a + 1) := (mul_dvd_mul_iff_left (by decide : (4 : ℤ) ≠ 0)).mp
        (by convert hdvd using 1; rw [show (y.val : ℤ) + 1 = 2 * (a + 1) by omega, hy1]; ring)
      have hdiv_one : (M : ℤ) ∣ a ∨ (M : ℤ) ∣ (a + 1) := by
        rw [show (M : ℤ) = (2 : ℤ) ^ (r - 2) by simp [M]] at hpow_dvd ⊢
        rcases Int.even_or_odd a with ⟨m, hm⟩ | ⟨m, hm⟩
        · left; exact (IsCoprime.pow_left ⟨-m, 1, by rw [hm]; ring⟩).dvd_of_dvd_mul_right hpow_dvd
        · right; exact (IsCoprime.pow_left ⟨-m, 1, by rw [hm]; ring⟩).dvd_of_dvd_mul_left hpow_dvd
      have hylt : (y.val : ℤ) < 4 * (M : ℤ) := by
        calc (y.val : ℤ) < ((2 ^ r : ℕ) : ℤ) := by exact_mod_cast y.val_lt
          _ = 4 * (M : ℤ) := h2r_Z
      rcases hdiv_one with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hk0 : 0 ≤ k := by nlinarith
        have hk1 : k ≤ 1 := by nlinarith
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> [left; (right; left)] <;> omega
      · have hk1 : 1 ≤ k := by nlinarith
        have hk2 : k ≤ 2 := by nlinarith
        rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl <;>
          [(right; right; left); (right; right; right)] <;> omega
    · intro hy
      have hdvd : ((2 ^ r : ℕ) : ℤ) ∣ (y.val : ℤ) ^ 2 - 1 := by
        rw [h2r_Z]; rcases hy with h | h | h | h
        · rw [h]; norm_num
        · rw [show (y.val : ℤ) = 1 + 2 * (M : ℤ) by omega]; exact ⟨1 + (M : ℤ), by ring⟩
        · rw [show (y.val : ℤ) = 2 * (M : ℤ) - 1 by omega]; exact ⟨(M : ℤ) - 1, by ring⟩
        · rw [show (y.val : ℤ) = 4 * (M : ℤ) - 1 by omega]; exact ⟨4 * (M : ℤ) - 2, by ring⟩
      rw [← sub_eq_zero, ← ZMod.natCast_zmod_val y]
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ((y.val : ℤ) ^ 2 - 1) (2 ^ r)).mpr hdvd
      push_cast at h0; exact h0
  let vals : Fin 4 → ℕ := ![1, 1 + 2 * M, 2 * M - 1, 4 * M - 1]
  have hvals_lt : ∀ i : Fin 4, vals i < 2 ^ r := fun i ↦ by
    rw [h2r]; fin_cases i <;> dsimp [vals] <;> omega
  let e : Fin 4 ≃ {y : ZMod (2 ^ r) // y ^ 2 = 1} :=
    { toFun := fun i ↦ ⟨(vals i : ZMod (2 ^ r)), (hsq _).mpr (by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hvals_lt i)]; fin_cases i <;> simp [vals])⟩
      invFun := fun ⟨y, _⟩ ↦
        if y.val = 1 then 0 else if y.val = 1 + 2 * M then 1
        else if y.val = 2 * M - 1 then 2 else 3
      left_inv := fun ⟨i, hi⟩ ↦ Fin.ext <| by
        dsimp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hvals_lt ⟨i, hi⟩)]
        rw [apply_ite Fin.val, apply_ite Fin.val, apply_ite Fin.val]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue]
        have h1 : M ≠ 0 := by omega
        have h2 : 2 * M - 1 ≠ 1 := by omega
        have h3 : 2 * M - 1 ≠ 1 + 2 * M := by omega
        have h4 : 4 * M - 1 ≠ 1 := by omega
        have h5 : 4 * M - 1 ≠ 1 + 2 * M := by omega
        have h6 : 4 * M - 1 ≠ 2 * M - 1 := by omega
        interval_cases i <;> simp [vals, h1, h2, h3, h4, h5, h6]
      right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext <| by
        rcases (hsq y).mp hy with h | h | h | h <;> simp only [h] <;> split_ifs <;> try omega
        all_goals simp [vals, ← h] }
  rw [← Nat.card_congr e, Nat.card_fin]

private lemma card_zmod_sq_eq (n : ℕ) [NeZero n] (c : ZMod n) :
    Nat.card {y : ZMod n // y ^ 2 = c} = #{y : ZMod n | y ^ 2 = c} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma zmod_intCast_eq_of_dvd {a b : ℤ} {n : ℕ} (h : (n : ℤ) ∣ a - b) :
    (a : ZMod n) = (b : ZMod n) := by
  rw [← sub_eq_zero, ← Int.cast_sub]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) n).mpr h

private lemma zmod_two_pow_isEmpty_of_mod_eight {r' : ℕ} (hr' : 3 ≤ r') {E : ℤ} (hE : E % 8 = 5) :
    IsEmpty {y : ZMod (2 ^ (r' + 1)) // y ^ 2 = (E : ZMod (2 ^ (r' + 1)))} := ⟨fun ⟨y, hy⟩ ↦ by
  have h8r : (8 : ℕ) ∣ 2 ^ (r' + 1) :=
    ⟨2 ^ (r' - 2), by rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]; congr 1; omega⟩
  have h8 := congrArg (ZMod.castHom h8r (ZMod 8)) hy
  simp only [map_pow, map_intCast] at h8
  have hE8 : (E : ZMod 8) = 5 := by
    simpa using zmod_intCast_eq_of_dvd (n := 8) (b := 5) (by omega)
  rw [hE8] at h8; exact absurd h8 ((by decide : ∀ z : ZMod 8, z ^ 2 ≠ 5) _)⟩

private lemma zmod_two_pow_mod16_dvd {r' : ℕ} (hr' : 3 ≤ r') {E : ℤ}
    (y : ZMod (2 ^ (r' + 1))) (hy : y ^ 2 = (E : ZMod (2 ^ (r' + 1)))) :
    ∃ yv : ℤ, (16 : ℤ) ∣ yv ^ 2 - E := by
  have h16r : (16 : ℕ) ∣ 2 ^ (r' + 1) :=
    ⟨2 ^ (r' - 3), by rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]; congr 1; omega⟩
  have h16 := congrArg (ZMod.castHom h16r (ZMod 16)) hy
  simp only [map_pow, map_intCast] at h16
  refine ⟨((ZMod.castHom h16r (ZMod 16) y).val : ℤ), ?_⟩
  rw [show (16 : ℤ) = ((16 : ℕ) : ℤ) by norm_num, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
    Int.cast_sub, Int.cast_pow, Int.cast_natCast, ZMod.natCast_zmod_val, h16, sub_self]

private lemma zmod_two_pow_isEmpty_of_four_mul {r' : ℕ} (hr' : 3 ≤ r') {E m : ℤ} {l' : ℕ}
    (hEm : E = 4 * (m * (l' : ℤ) ^ 2)) (hm3 : m % 4 = 3) (hl'4 : (l' : ℤ) ^ 2 % 4 = 1) :
    IsEmpty {y : ZMod (2 ^ (r' + 1)) // y ^ 2 = (E : ZMod (2 ^ (r' + 1)))} := ⟨fun ⟨y, hy⟩ ↦ by
  obtain ⟨yv, hdvd16⟩ := zmod_two_pow_mod16_dvd hr' y hy
  have h2y : (2 : ℤ) ∣ yv := by
    have h4y2 : (4 : ℤ) ∣ yv ^ 2 := by rw [hEm] at hdvd16; omega
    rcases Int.even_or_odd yv with ⟨b, hb⟩ | ⟨b, hb⟩
    · exact ⟨b, by omega⟩
    · exfalso; have : yv ^ 2 = 4 * (b ^ 2 + b) + 1 := by rw [hb]; ring
      omega
  obtain ⟨b, hb⟩ := h2y
  have h4div : (4 : ℤ) ∣ b ^ 2 - m * (l' : ℤ) ^ 2 :=
    (mul_dvd_mul_iff_left (by decide : (4 : ℤ) ≠ 0)).mp
      (by convert hdvd16 using 1 <;> [norm_num; (rw [hb, hEm]; ring)])
  have hml : (m * (l' : ℤ) ^ 2) % 4 = 3 := by rw [Int.mul_emod, hm3, hl'4]; norm_num
  have hb4 : b ^ 2 % 4 = 0 ∨ b ^ 2 % 4 = 1 := by
    rcases (by omega : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3) with h | h | h | h <;>
      [left; right; left; right] <;> simp [sq, Int.mul_emod, h]
  omega⟩

private lemma zmod_two_pow_isEmpty_of_eight_dvd {r' : ℕ} (hr' : 3 ≤ r') {D E : ℤ} {l' : ℕ}
    (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D) (h8D : (8 : ℤ) ∣ D) (hpl' : ¬ 2 ∣ l')
    (hE : E = D * (l' : ℤ) ^ 2) :
    IsEmpty {y : ZMod (2 ^ (r' + 1)) // y ^ 2 = (E : ZMod (2 ^ (r' + 1)))} := ⟨fun ⟨y, hy⟩ ↦ by
  obtain ⟨yv, hdvd16⟩ := zmod_two_pow_mod16_dvd hr' y hy
  have h8E : (8 : ℤ) ∣ E := hE ▸ dvd_mul_of_dvd_left h8D _
  have h4y : (4 : ℤ) ∣ yv := by
    have h8y2 : (8 : ℤ) ∣ yv ^ 2 := by omega
    rcases (by omega : yv % 4 = 0 ∨ yv % 4 = 1 ∨ yv % 4 = 2 ∨ yv % 4 = 3) with h | h | h | h
    · exact Int.dvd_of_emod_eq_zero h
    · exfalso; have : yv ^ 2 % 8 = 1 := by
        rcases (by omega : yv % 8 = 1 ∨ yv % 8 = 5) with h' | h' <;> simp [sq, Int.mul_emod, h']
      omega
    · exfalso; have : yv ^ 2 % 8 = 4 := by
        rcases (by omega : yv % 8 = 2 ∨ yv % 8 = 6) with h' | h' <;> simp [sq, Int.mul_emod, h']
      omega
    · exfalso; have : yv ^ 2 % 8 = 1 := by
        rcases (by omega : yv % 8 = 3 ∨ yv % 8 = 7) with h' | h' <;> simp [sq, Int.mul_emod, h']
      omega
  have h16y2 : (16 : ℤ) ∣ yv ^ 2 := by obtain ⟨b, hb⟩ := h4y; rw [hb]; exact ⟨b ^ 2, by ring⟩
  have h16E : (16 : ℤ) ∣ E := by omega
  have h16_nat : 16 ∣ D.natAbs * l' ^ 2 := by
    have h1 : ((16 : ℕ) : ℤ) ∣ D * (l' : ℤ) ^ 2 := by norm_num; exact hE ▸ h16E
    simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natCast_dvd.mp h1
  have h16D : 16 ∣ D.natAbs := (Nat.Coprime.pow_left 4
    ((Nat.prime_two.coprime_iff_not_dvd.mpr hpl').pow_right 2)).dvd_of_dvd_mul_right h16_nat
  have h4le : 4 ≤ D.natAbs.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hDpos.ne')).mp
      (by simpa [show (16 : ℕ) = 2 ^ 4 by norm_num] using h16D)
  rcases fundDiscr_two_fac_cases hD hDpos with h | h | h <;> omega⟩

private lemma quadRootCount_two_pow {t : ℕ} (ht : 3 ≤ t) (k : ℕ) :
    let δ := (t : ℤ) ^ 2 - 4
    let D := fundDiscr δ
    let hD := isFundamentalDiscr_fundDiscr (sq_sub_four_pos ht) (sq_sub_four_emod_four t)
      (not_isSquare_sq_sub_four ht)
    let w := (conductor δ).factorization 2
    let χ₂ := fundamentalDiscriminantChar D hD (2 : ℤ)
    (k ≤ 2 * w → (quadRootCount (2 ^ k) t : ℤ) = (2 : ℤ) ^ (k / 2)) ∧
    (k = 2 * w + 1 → (quadRootCount (2 ^ k) t : ℤ) = (2 : ℤ) ^ w * (1 + χ₂)) ∧
    (2 * w + 2 ≤ k → (quadRootCount (2 ^ k) t : ℤ) = (2 : ℤ) ^ w * (χ₂ ^ 2 + χ₂)) := by
  have hpos := sq_sub_four_pos ht; have hmod := sq_sub_four_emod_four t
  have hnsq := not_isSquare_sq_sub_four ht
  set δ := (t : ℤ) ^ 2 - 4; set D := fundDiscr δ; have hD1 := one_lt_fundDiscr hpos hmod hnsq
  have hDpos : 0 < D := by dsimp [D]; linarith
  have hD := isFundamentalDiscr_fundDiscr hpos hmod hnsq
  set l := conductor δ; have hl1 := one_le_conductor hpos hmod hnsq
  have hδ : δ = D * (l : ℤ) ^ 2 := fundDiscr_mul_conductor_sq hpos hmod hnsq
  set w := l.factorization 2; set l' := l / 2 ^ w
  have hl_eq : l = 2 ^ w * l' := (Nat.mul_div_cancel' (Nat.ordProj_dvd l 2)).symm
  have hpl' : ¬ 2 ∣ l' := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
  set E : ℤ := D * (l' : ℤ) ^ 2
  have hδE : δ = (2 : ℤ) ^ (2 * w) * E := by
    calc δ = D * (l : ℤ) ^ 2 := hδ
      _ = D * ((2 ^ w * l' : ℕ) : ℤ) ^ 2 := by rw [← hl_eq]
      _ = (2 : ℤ) ^ (2 * w) * E := by push_cast; ring
  set χ₂ := fundamentalDiscriminantChar D hD (2 : ℤ)
  have h2l'_mod8 : (l' : ℤ) ^ 2 % 8 = 1 := by
    rcases (by omega : (l' : ℤ) % 8 = 1 ∨ (l' : ℤ) % 8 = 3 ∨
        (l' : ℤ) % 8 = 5 ∨ (l' : ℤ) % 8 = 7) with h | h | h | h <;> simp [sq, Int.mul_emod, h]
  have hl'4 : (l' : ℤ) ^ 2 % 4 = 1 := by
    rw [← Int.emod_emod_of_dvd ((l' : ℤ) ^ 2) (by decide : (4 : ℤ) ∣ 8), h2l'_mod8]; norm_num
  have hχ2 : χ₂ = ZMod.χ₈ D := by
    simp only [χ₂, fundamentalDiscriminantChar_intCast, TauCeti.kroneckerSym_two_right]
  have h2q := two_mul_quadRootCount_two_pow k t
  change 2 * quadRootCount (2 ^ k) t =
    Nat.card {z : ZMod (2 ^ (k + 2)) // z ^ 2 = (δ : ZMod (2 ^ (k + 2)))} at h2q
  rw [hδE, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at h2q
  have hDabs : (D.natAbs : ℤ) = D := Int.natAbs_of_nonneg hDpos.le
  have hD2_cases : (D % 4 = 1) ∨ (∃ m : ℤ, D = 4 * m ∧ m % 4 = 3) ∨ (8 : ℤ) ∣ D := by
    rcases fundDiscr_two_fac_cases hD hDpos with h0 | h2 | h3
    · left; rcases isFundamentalDiscr_pos_two_fac hD with ⟨h, _⟩ | ⟨m, hm, _, _⟩
      · exact h
      · exfalso
        have h2D : 2 ∣ D.natAbs := Int.natCast_dvd.mp ⟨2 * m, by dsimp [D, δ] at hm ⊢; omega⟩
        have hpos2 : 0 < D.natAbs.factorization 2 :=
          Nat.Prime.factorization_pos_of_dvd Nat.prime_two (Int.natAbs_ne_zero.mpr hDpos.ne') h2D
        rw [h0] at hpos2; exact absurd hpos2 (by decide)
    · right; left
      obtain ⟨m, hm, _, hm4⟩ := (isFundamentalDiscr_pos_two_fac hD).resolve_left fun ⟨h, _⟩ ↦ by
        have hndvd : ¬ 2 ∣ D.natAbs := fun hd ↦ by
          have h2D : (2 : ℤ) ∣ D := Int.natCast_dvd.mpr hd
          dsimp [D, δ] at h h2D; omega
        have hz : D.natAbs.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd
        exact absurd (hz.symm.trans h2) (by decide)
      refine ⟨m, hm, hm4.resolve_left fun hm2 ↦ ?_⟩
      have hm0 : m ≠ 0 := by rintro rfl; dsimp [D, δ] at hm; omega
      have h1 : 1 ≤ m.natAbs.factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hm0)).mp
          (by rw [pow_one]; exact Int.natCast_dvd.mp ⟨2 * (m / 4) + 1, by omega⟩)
      have hfac := four_mul_factorization_two hm hm0
      rw [h2] at hfac; omega
    · right; right
      have h3' : 3 ≤ D.natAbs.factorization 2 := h3 ▸ le_rfl
      have h8D : 8 ∣ D.natAbs := (Nat.prime_two.pow_dvd_iff_le_factorization
        (Int.natAbs_ne_zero.mpr hDpos.ne')).mpr h3'
      simpa using hDabs ▸ Int.natCast_dvd.mpr h8D
  refine ⟨fun hk ↦ ?_, fun hk ↦ ?_, fun hk ↦ ?_⟩
  · change k ≤ 2 * w at hk
    rcases lt_or_eq_of_le hk with hklt | rfl
    · rcases lt_or_eq_of_le (by omega : k + 1 ≤ 2 * w) with hk2 | hk2
      · have hzero : (2 : ZMod (2 ^ (k + 2))) ^ (2 * w) * (E : ZMod (2 ^ (k + 2))) = 0 := by
          have hz : (((2 : ℤ) ^ (2 * w) * E : ℤ) : ZMod (2 ^ (k + 2))) = 0 := by
            rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
            refine dvd_mul_of_dvd_left ⟨(2 : ℤ) ^ (2 * w - (k + 2)), ?_⟩ E
            exact_mod_cast (by rw [← pow_add, Nat.add_sub_cancel' hk2] :
              (2 : ℕ) ^ (2 * w) = 2 ^ (k + 2) * 2 ^ (2 * w - (k + 2)))
          simpa using hz
        rw [hzero, natCard_zmod_sq_eq_zero Nat.prime_two (k + 2),
          show (k + 2) / 2 = k / 2 + 1 by omega, pow_succ'] at h2q
        exact_mod_cast (by omega : quadRootCount (2 ^ k) t = 2 ^ (k / 2))
      · have h2q' : 2 * quadRootCount (2 ^ k) t =
            2 ^ w * Nat.card {y : ZMod 2 // y ^ 2 = (E : ZMod 2)} := by
          rw [show k + 2 = 2 * w + 1 by omega] at h2q
          simpa [pow_one] using h2q.trans (natCard_zmod_sq_eq_mul_sq Nat.prime_two w 1 E)
        have hmod2 : Nat.card {y : ZMod 2 // y ^ 2 = (E : ZMod 2)} = 1 := by
          rcases (by omega : E % 2 = 0 ∨ E % 2 = 1) with h0 | h1
          · rw [zmod_intCast_eq_of_dvd (b := 0) (by omega), Int.cast_zero, card_zmod_sq_eq]; decide
          · rw [zmod_intCast_eq_of_dvd (b := 1) (by omega), Int.cast_one, card_zmod_sq_eq]; decide
        rw [hmod2, mul_one] at h2q'
        have : 2 ^ w = 2 * 2 ^ (k / 2) := by
          rw [show k / 2 = w - 1 by omega, ← pow_succ']; congr 1; omega
        exact_mod_cast (by omega : quadRootCount (2 ^ k) t = 2 ^ (k / 2))
    · have h2q' : 2 * quadRootCount (2 ^ (2 * w)) t =
          2 ^ w * Nat.card {y : ZMod 4 // y ^ 2 = (E : ZMod 4)} := by
        simpa using h2q.trans (natCard_zmod_sq_eq_mul_sq Nat.prime_two w 2 E)
      have hmod4 : Nat.card {y : ZMod 4 // y ^ 2 = (E : ZMod 4)} = 2 := by
        rcases hD.emod_four_eq_zero_or_one with h0 | h1
        · rw [zmod_intCast_eq_of_dvd (b := 0)
              (by rw [sub_zero]; exact dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero h0) _),
            Int.cast_zero, card_zmod_sq_eq]; decide
        · have hE1 : E % 4 = 1 := by dsimp only [E]; rw [Int.mul_emod, h1, hl'4]; norm_num
          rw [zmod_intCast_eq_of_dvd (b := 1) (by omega), Int.cast_one, card_zmod_sq_eq]; decide
      rw [hmod4] at h2q'; rw [show 2 * w / 2 = w by omega]
      exact_mod_cast (by omega : quadRootCount (2 ^ (2 * w)) t = 2 ^ w)
  · change k = 2 * w + 1 at hk; subst hk; change _ = (2 : ℤ) ^ w * (1 + χ₂)
    have h2q' : 2 * quadRootCount (2 ^ (2 * w + 1)) t =
        2 ^ w * Nat.card {y : ZMod 8 // y ^ 2 = (E : ZMod 8)} := by
      rw [show 2 * w + 1 + 2 = 2 * w + 3 by omega] at h2q
      simpa [show (2 ^ 3 : ℕ) = 8 by norm_num] using
        h2q.trans (natCard_zmod_sq_eq_mul_sq Nat.prime_two w 3 E)
    rcases hD2_cases with hD4 | ⟨m, hm, _⟩ | h8D
    · have hE8 : E % 8 = D % 8 := by dsimp only [E]; rw [Int.mul_emod, h2l'_mod8]; simp
      rcases (by omega : D % 8 = 1 ∨ D % 8 = 5) with h1 | h5
      · have hEz : (E : ZMod 8) = 1 := by
          simpa using zmod_intCast_eq_of_dvd (n := 8) (b := 1) (by omega)
        have hc : Nat.card {y : ZMod 8 // y ^ 2 = (1 : ZMod 8)} = 4 := by
          rw [card_zmod_sq_eq]; decide
        have hχv : χ₂ = 1 := by
          rw [hχ2, zmod_intCast_eq_of_dvd (n := 8) (b := 1) (by omega)]; decide
        rw [hEz, hc] at h2q'; rw [hχv]
        exact_mod_cast (by omega : quadRootCount (2 ^ (2 * w + 1)) t = 2 ^ w * 2)
      · have hEz : (E : ZMod 8) = 5 := by
          simpa using zmod_intCast_eq_of_dvd (n := 8) (b := 5) (by omega)
        have hc : Nat.card {y : ZMod 8 // y ^ 2 = (5 : ZMod 8)} = 0 := by
          rw [card_zmod_sq_eq]; decide
        have hχv : χ₂ = -1 := by
          rw [hχ2, zmod_intCast_eq_of_dvd (n := 8) (b := 5) (by omega)]; decide
        rw [hEz, hc, mul_zero] at h2q'
        rw [hχv]; simp [show quadRootCount (2 ^ (2 * w + 1)) t = 0 by omega]
    · have hE8 : E % 8 = 4 := by
        have hml : (m * (l' : ℤ) ^ 2) % 2 = 1 := by
          rw [Int.mul_emod, show m % 2 = 1 by omega, show (l' : ℤ) ^ 2 % 2 = 1 by omega]; norm_num
        have hEm : E = 4 * (m * (l' : ℤ) ^ 2) := by dsimp only [E]; rw [hm]; ring
        omega
      have hEz : (E : ZMod 8) = 4 := by
        simpa using zmod_intCast_eq_of_dvd (n := 8) (b := 4) (by omega)
      have hc : Nat.card {y : ZMod 8 // y ^ 2 = (4 : ZMod 8)} = 2 := by
        rw [card_zmod_sq_eq]; decide
      have hχv : χ₂ = 0 := by rw [hχ2, zmod_intCast_eq_of_dvd (n := 8) (b := 4) (by omega)]; decide
      rw [hEz, hc] at h2q'; rw [hχv, add_zero, mul_one]
      exact_mod_cast (by omega : quadRootCount (2 ^ (2 * w + 1)) t = 2 ^ w)
    · have hEz : (E : ZMod 8) = 0 := by
        simpa using zmod_intCast_eq_of_dvd (n := 8) (b := 0)
          (by simpa using dvd_mul_of_dvd_left h8D ((l' : ℤ) ^ 2))
      have hc : Nat.card {y : ZMod 8 // y ^ 2 = (0 : ZMod 8)} = 2 := by
        rw [card_zmod_sq_eq]; decide
      have hχv : χ₂ = 0 := by
        rw [hχ2, zmod_intCast_eq_of_dvd (n := 8) (b := 0) (by simpa using h8D)]; decide
      rw [hEz, hc] at h2q'; rw [hχv, add_zero, mul_one]
      exact_mod_cast (by omega : quadRootCount (2 ^ (2 * w + 1)) t = 2 ^ w)
  · change 2 * w + 2 ≤ k at hk; change _ = (2 : ℤ) ^ w * (χ₂ ^ 2 + χ₂)
    set r' := k + 1 - 2 * w; have hr'3 : 3 ≤ r' := by omega
    have h2q' : 2 * quadRootCount (2 ^ k) t =
        2 ^ w * Nat.card {y : ZMod (2 ^ (r' + 1)) // y ^ 2 = (E : ZMod (2 ^ (r' + 1)))} := by
      rw [show k + 2 = 2 * w + (r' + 1) by omega] at h2q
      exact h2q.trans (natCard_zmod_sq_eq_mul_sq Nat.prime_two w (r' + 1) E)
    rcases hD2_cases with hD4 | ⟨m, hm, hm3⟩ | h8D
    · have hE8 : E % 8 = D % 8 := by dsimp only [E]; rw [Int.mul_emod, h2l'_mod8]; simp
      rcases (by omega : D % 8 = 1 ∨ D % 8 = 5) with h1 | h5
      · obtain ⟨c, hc⟩ : ∃ c : ℤ, E = 1 + 8 * c := ⟨E / 8, by omega⟩
        obtain ⟨u, hu⟩ :=
          ZMod.exists_unit_sq_eq_one_add_eight_mul (k := r') (c : ZMod (2 ^ (r' + 1)))
        have hu' : (u : ZMod (2 ^ (r' + 1))) ^ 2 = (E : ZMod (2 ^ (r' + 1))) := by
          rw [hu]; push_cast [hc]; ring
        let e1 : {y : ZMod (2 ^ (r' + 1)) // y ^ 2 = (E : ZMod (2 ^ (r' + 1)))} ≃
            {y : ZMod (2 ^ (r' + 1)) // y ^ 2 = 1} :=
          { toFun := fun ⟨y, hy⟩ ↦ ⟨y * (↑u⁻¹ : ZMod (2 ^ (r' + 1))), by
              rw [mul_pow, hy, ← hu', ← mul_pow, Units.mul_inv, one_pow]⟩
            invFun := fun ⟨y, hy⟩ ↦
              ⟨y * (u : ZMod (2 ^ (r' + 1))), by rw [mul_pow, hy, one_mul, hu']⟩
            left_inv := fun ⟨y, _⟩ ↦
              Subtype.ext (by dsimp only; rw [mul_assoc, Units.inv_mul, mul_one])
            right_inv := fun ⟨y, _⟩ ↦
              Subtype.ext (by dsimp only; rw [mul_assoc, Units.mul_inv, mul_one]) }
        have hcard4 :
            Nat.card {y : ZMod (2 ^ (r' + 1)) // y ^ 2 = (E : ZMod (2 ^ (r' + 1)))} = 4 := by
          rw [Nat.card_congr e1]; exact natCard_zmod_two_pow_one (by omega : 3 ≤ r' + 1)
        have hχv : χ₂ = 1 := by
          rw [hχ2, zmod_intCast_eq_of_dvd (n := 8) (b := 1) (by omega)]; decide
        rw [hcard4] at h2q'; rw [hχv]
        exact_mod_cast (by omega : quadRootCount (2 ^ k) t = 2 ^ w * 2)
      · have hEmpty := zmod_two_pow_isEmpty_of_mod_eight hr'3 (by omega : E % 8 = 5)
        have hχv : χ₂ = -1 := by
          rw [hχ2, zmod_intCast_eq_of_dvd (n := 8) (b := 5) (by omega)]; decide
        rw [@Nat.card_of_isEmpty _ hEmpty, mul_zero] at h2q'
        rw [hχv]; simp [show quadRootCount (2 ^ k) t = 0 by omega]
    · have hEm : E = 4 * (m * (l' : ℤ) ^ 2) := by dsimp only [E]; rw [hm]; ring
      have hEmpty := zmod_two_pow_isEmpty_of_four_mul hr'3 hEm hm3 hl'4
      have hχv : χ₂ = 0 := by rw [hχ2, zmod_intCast_eq_of_dvd (n := 8) (b := 4) (by omega)]; decide
      rw [@Nat.card_of_isEmpty _ hEmpty, mul_zero] at h2q'
      rw [hχv]; simp [show quadRootCount (2 ^ k) t = 0 by omega]
    · have hEmpty := zmod_two_pow_isEmpty_of_eight_dvd hr'3 hD hDpos h8D hpl' rfl
      have hχv : χ₂ = 0 := by
        rw [hχ2, zmod_intCast_eq_of_dvd (n := 8) (b := 0) (by simpa using h8D)]; decide
      rw [@Nat.card_of_isEmpty _ hEmpty, mul_zero] at h2q'
      rw [hχv]; simp [show quadRootCount (2 ^ k) t = 0 by omega]

private lemma quadRootCount_odd_prime_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {t : ℕ}
    (ht : 3 ≤ t) (k : ℕ) :
    let δ := (t : ℤ) ^ 2 - 4
    let D := fundDiscr δ
    let hD := isFundamentalDiscr_fundDiscr (sq_sub_four_pos ht) (sq_sub_four_emod_four t)
      (not_isSquare_sq_sub_four ht)
    let w := (conductor δ).factorization p
    let χp := fundamentalDiscriminantChar D hD (p : ℤ)
    (k ≤ 2 * w → (quadRootCount (p ^ k) t : ℤ) = (p : ℤ) ^ (k / 2)) ∧
    (k = 2 * w + 1 → (quadRootCount (p ^ k) t : ℤ) = (p : ℤ) ^ w * (1 + χp)) ∧
    (2 * w + 2 ≤ k → (quadRootCount (p ^ k) t : ℤ) = (p : ℤ) ^ w * (χp ^ 2 + χp)) := by
  have hpos := sq_sub_four_pos ht; have hmod := sq_sub_four_emod_four t
  have hnsq := not_isSquare_sq_sub_four ht
  set δ := (t : ℤ) ^ 2 - 4; set D := fundDiscr δ; have hD1 := one_lt_fundDiscr hpos hmod hnsq
  have hDpos : 0 < D := by dsimp [D]; linarith
  have hD := isFundamentalDiscr_fundDiscr hpos hmod hnsq
  set l := conductor δ; have hl1 := one_le_conductor hpos hmod hnsq
  have hδ : δ = D * (l : ℤ) ^ 2 := fundDiscr_mul_conductor_sq hpos hmod hnsq
  set w := l.factorization p; set l' := l / p ^ w
  have hl_eq : l = p ^ w * l' := (Nat.mul_div_cancel' (Nat.ordProj_dvd l p)).symm
  have hpl' : ¬ p ∣ l' := Nat.not_dvd_ordCompl hp (by omega)
  set E : ℤ := D * (l' : ℤ) ^ 2
  have hδE : δ = (p : ℤ) ^ (2 * w) * E := by
    calc δ = D * (l : ℤ) ^ 2 := hδ
      _ = D * ((p ^ w * l' : ℕ) : ℤ) ^ 2 := by rw [← hl_eq]
      _ = (p : ℤ) ^ (2 * w) * E := by push_cast; ring
  set χp := fundamentalDiscriminantChar D hD (p : ℤ)
  have hχp_mem : χp = 0 ∨ χp = 1 ∨ χp = -1 := fundamentalDiscriminantChar_isQuadratic hD (p : ℤ)
  have : Fact p.Prime := ⟨hp⟩
  have h2u : IsUnit (2 : ZMod (p ^ k)) := (ZMod.isUnit_iff_coprime 2 (p ^ k)).mpr
    ((Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left hp2))).pow_right k)
  have h2_mul : (2 : ZMod (p ^ k)) * (↑h2u.unit⁻¹ : ZMod (p ^ k)) = 1 := by
    simp
  have h2_inv : (↑h2u.unit⁻¹ : ZMod (p ^ k)) * (2 : ZMod (p ^ k)) = 1 := by
    simp
  have hq_eq : quadRootCount (p ^ k) t =
      Nat.card {z : ZMod (p ^ k) // z ^ 2 = (δ : ZMod (p ^ k))} := by
    let e : {y : ZMod (p ^ k) // y ^ 2 + (t : ZMod (p ^ k)) * y + 1 = 0} ≃
        {z : ZMod (p ^ k) // z ^ 2 = (δ : ZMod (p ^ k))} :=
      { toFun := fun ⟨y, hy⟩ ↦ ⟨2 * y + t, by push_cast [δ]; linear_combination 4 * hy⟩
        invFun := fun ⟨z, hz⟩ ↦ ⟨(↑h2u.unit⁻¹ : ZMod (p ^ k)) * (z - t), by
          set x : ZMod (p ^ k) := (↑h2u.unit⁻¹ : ZMod (p ^ k)) * (z - t)
          have h2x : 2 * x = z - t := by rw [← mul_assoc, h2_mul, one_mul]
          have h1 : 4 * (x ^ 2 + (t : ZMod (p ^ k)) * x + 1) =
              (2 * x) ^ 2 + 2 * (t : ZMod (p ^ k)) * (2 * x) + 4 := by ring
          rw [h2x, show (z - t) ^ 2 + 2 * (t : ZMod (p ^ k)) * (z - t) + 4 =
              z ^ 2 - (((t : ℤ) ^ 2 - 4 : ℤ) : ZMod (p ^ k)) by push_cast; ring,
            hz, sub_self] at h1
          have h4u : IsUnit (4 : ZMod (p ^ k)) := by convert h2u.mul h2u; norm_num
          exact h4u.mul_right_eq_zero.mp h1⟩
        left_inv := fun ⟨y, _⟩ ↦ Subtype.ext <| by
          calc (↑h2u.unit⁻¹ : ZMod (p ^ k)) * (2 * y + t - t)
              = ((↑h2u.unit⁻¹ : ZMod (p ^ k)) * 2) * y := by ring
            _ = y := by rw [h2_inv, one_mul]
        right_inv := fun ⟨z, _⟩ ↦ Subtype.ext <| by
          calc 2 * ((↑h2u.unit⁻¹ : ZMod (p ^ k)) * (z - t)) + t
              = (2 * (↑h2u.unit⁻¹ : ZMod (p ^ k))) * (z - t) + t := by ring
            _ = z := by rw [h2_mul, one_mul]; ring }
    exact Nat.card_congr e
  have hDfac : D.natAbs.factorization p ≤ 1 := fundDiscr_odd_fac_le_one hD hDpos hp hp2
  have hχ_leg : χp = legendreSym p D := by
    simp only [χp, fundamentalDiscriminantChar_intCast, TauCeti.kroneckerSym_eq_legendreSym D p hp2]
  have hE_leg : legendreSym p E = legendreSym p D := by
    have hl'p : ((l' : ℤ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast hpl'
    rw [show E = D * (l' : ℤ) ^ 2 by rfl, legendreSym.mul, sq, legendreSym.mul, ← sq,
      legendreSym.sq_one p hl'p, mul_one]
  have hE_nz_of : ¬ p ∣ D.natAbs → (E : ZMod p) ≠ 0 := fun hpD h ↦ hpD <| by
    have hpn : p ∣ D.natAbs * l' ^ 2 := by
      simpa [E, Int.natAbs_mul, Int.natAbs_pow] using Int.natCast_dvd.mp
        ((ZMod.intCast_zmod_eq_zero_iff_dvd E p).mp h)
    exact (hp.dvd_mul.mp hpn).resolve_right (fun h2 ↦ hpl' (hp.dvd_of_dvd_pow h2))
  have hχ0_of : p ∣ D.natAbs → χp = 0 := fun hpD ↦ by
    rw [hχ_leg, legendreSym.eq_zero_iff]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd D p).mpr (Int.natCast_dvd.mpr hpD)
  have hcard_mul : ∀ r,
      Nat.card {z : ZMod (p ^ (2 * w + r)) // z ^ 2 = (δ : ZMod (p ^ (2 * w + r)))} =
        p ^ w * Nat.card {y : ZMod (p ^ r) // y ^ 2 = (E : ZMod (p ^ r))} := fun r ↦ by
    rw [hδE, Int.cast_mul, Int.cast_pow, Int.cast_natCast]; exact natCard_zmod_sq_eq_mul_sq hp w r E
  refine ⟨fun hk ↦ ?_, fun hk ↦ ?_, fun hk ↦ ?_⟩
  · change k ≤ 2 * w at hk
    have hzero : (δ : ZMod (p ^ k)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, hδE]
      refine dvd_mul_of_dvd_left ⟨(p : ℤ) ^ (2 * w - k), ?_⟩ E
      rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul, ← pow_add, add_tsub_cancel_of_le hk]
    rw [hq_eq, hzero, natCard_zmod_sq_eq_zero hp k, Nat.cast_pow]
  · change k = 2 * w + 1 at hk; subst hk; change _ = (p : ℤ) ^ w * (1 + χp)
    by_cases hpD : p ∣ D.natAbs
    · have hzero : (δ : ZMod (p ^ (2 * w + 1))) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd, hδE, pow_succ]
        exact mul_dvd_mul_left _ (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr hpD) _)
      rw [hq_eq, hzero, natCard_zmod_sq_eq_zero hp (2 * w + 1), show (2 * w + 1) / 2 = w by omega,
        hχ0_of hpD, add_zero, mul_one]; push_cast; rfl
    · rw [hq_eq, hcard_mul 1, Nat.cast_mul, Nat.cast_pow,
        TauCeti.ZMod.natCard_sqrts_prime_pow_eq_legendreSym_add_one hp2 (by decide)
          (hE_nz_of hpD), hE_leg, ← hχ_leg, add_comm]
  · change 2 * w + 2 ≤ k at hk; change _ = (p : ℤ) ^ w * (χp ^ 2 + χp)
    set r := k - 2 * w; have hr2 : 2 ≤ r := by omega
    have hkr : k = 2 * w + r := by omega
    by_cases hpD : p ∣ D.natAbs
    · have hEmpty : IsEmpty {y : ZMod (p ^ r) // y ^ 2 = (E : ZMod (p ^ r))} := ⟨fun ⟨y, hy⟩ ↦ by
        have hp2E : ¬ p ^ 2 ∣ E.natAbs := fun h2 ↦ by
          have hD2 : p ^ 2 ∣ D.natAbs := (Nat.Coprime.pow_left 2
            ((hp.coprime_iff_not_dvd.mpr hpl').pow_right 2)).dvd_of_dvd_mul_right
              ((by simp [E, Int.natAbs_mul, Int.natAbs_pow] : E.natAbs = D.natAbs * l' ^ 2) ▸ h2)
          have := (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hDpos.ne')).mp hD2
          omega
        have hpr : (p ^ r : ℤ) ∣ (y.val : ℤ) ^ 2 - E := by
          simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd ((y.val : ℤ) ^ 2 - E) (p ^ r)).mp
            (by push_cast; rw [ZMod.natCast_zmod_val, hy, sub_self])
        have hp2_pr : (p ^ 2 : ℤ) ∣ (p ^ r : ℤ) := by exact_mod_cast Nat.pow_dvd_pow p hr2
        have hp_pr : (p : ℤ) ∣ (p ^ r : ℤ) := by
          exact_mod_cast dvd_trans (dvd_pow_self p (by decide)) (Nat.pow_dvd_pow p hr2)
        have hpy : p ∣ y.val := by
          have hpE : p ∣ E.natAbs := by
            have : E.natAbs = D.natAbs * l' ^ 2 := by simp [E, Int.natAbs_mul, Int.natAbs_pow]
            rw [this]; exact dvd_mul_of_dvd_left hpD _
          have : (p : ℤ) ∣ (y.val : ℤ) ^ 2 := by
            obtain ⟨a, ha⟩ := dvd_trans hp_pr hpr
            obtain ⟨b, hb⟩ := Int.natCast_dvd.mpr hpE
            exact ⟨a + b, by linear_combination ha + hb⟩
          exact hp.dvd_of_dvd_pow (by exact_mod_cast this)
        have hp2y2 : (p ^ 2 : ℤ) ∣ (y.val : ℤ) ^ 2 := by
          obtain ⟨b, hb⟩ := hpy; rw [hb]; push_cast; exact ⟨b ^ 2, by ring⟩
        have hp2_E : (p ^ 2 : ℤ) ∣ E := (dvd_sub_right hp2y2).mp (dvd_trans hp2_pr hpr)
        exact hp2E (Int.natCast_dvd.mp (by exact_mod_cast hp2_E))⟩
      rw [hq_eq, hkr, hcard_mul r, @Nat.card_of_isEmpty _ hEmpty, mul_zero, hχ0_of hpD]; simp
    · rw [hq_eq, hkr, hcard_mul r, Nat.cast_mul, Nat.cast_pow,
        TauCeti.ZMod.natCard_sqrts_prime_pow_eq_legendreSym_add_one hp2 (by omega)
          (hE_nz_of hpD), hE_leg, ← hχ_leg]
      rcases hχp_mem with h0 | h1 | hm1
      · have hzero : (D : ZMod p) = 0 := (legendreSym.eq_zero_iff p D).mp (hχ_leg ▸ h0)
        exact absurd (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp hzero)) hpD
      · rw [h1]; ring
      · rw [hm1]; ring

private lemma quadRootCount_prime_pow {p : ℕ} (hp : p.Prime) {t : ℕ} (ht : 3 ≤ t) (k : ℕ) :
    let δ := (t : ℤ) ^ 2 - 4; let D := fundDiscr δ
    let hD := isFundamentalDiscr_fundDiscr (sq_sub_four_pos ht) (sq_sub_four_emod_four t)
      (not_isSquare_sq_sub_four ht)
    let w := (conductor δ).factorization p; let χp := fundamentalDiscriminantChar D hD (p : ℤ)
    (k ≤ 2 * w → (quadRootCount (p ^ k) t : ℤ) = (p : ℤ) ^ (k / 2)) ∧
    (k = 2 * w + 1 → (quadRootCount (p ^ k) t : ℤ) = (p : ℤ) ^ w * (1 + χp)) ∧
    (2 * w + 2 ≤ k → (quadRootCount (p ^ k) t : ℤ) = (p : ℤ) ^ w * (χp ^ 2 + χp)) := by
  by_cases hp2 : p = 2
  · subst hp2; exact quadRootCount_two_pow ht k
  · exact quadRootCount_odd_prime_pow hp hp2 ht k

private lemma kloostermanTerm_prime_pow {p : ℕ} (hp : p.Prime) {t : ℕ} (ht : 3 ≤ t) (k : ℕ) :
    kloostermanTerm (p ^ k) t =
      if k = 0 then 1
      else if k ≤ 2 * (conductor ((t : ℤ) ^ 2 - 4)).factorization p then
        if Even k then (p : ℝ) ^ (k / 2) - (p : ℝ) ^ (k / 2 - 1) else 0
      else if k = 2 * (conductor ((t : ℤ) ^ 2 - 4)).factorization p + 1 then
        (p : ℝ) ^ (conductor ((t : ℤ) ^ 2 - 4)).factorization p *
          (fundamentalDiscriminantChar (fundDiscr ((t : ℤ) ^ 2 - 4))
            (isFundamentalDiscr_fundDiscr (sq_sub_four_pos ht) (sq_sub_four_emod_four t)
              (not_isSquare_sq_sub_four ht)) (p : ℤ) : ℝ)
      else if k = 2 * (conductor ((t : ℤ) ^ 2 - 4)).factorization p + 2 then
        (p : ℝ) ^ (conductor ((t : ℤ) ^ 2 - 4)).factorization p *
          ((fundamentalDiscriminantChar (fundDiscr ((t : ℤ) ^ 2 - 4))
            (isFundamentalDiscr_fundDiscr (sq_sub_four_pos ht) (sq_sub_four_emod_four t)
              (not_isSquare_sq_sub_four ht)) (p : ℤ) : ℝ) ^ 2 - 1)
      else 0 := by
  set δ := (t : ℤ) ^ 2 - 4; set D := fundDiscr δ
  have hD := isFundamentalDiscr_fundDiscr (sq_sub_four_pos ht) (sq_sub_four_emod_four t)
    (not_isSquare_sq_sub_four ht)
  set w := (conductor δ).factorization p
  set χp : ℝ := (fundamentalDiscriminantChar D hD (p : ℤ) : ℝ)
  have hR : ∀ j : ℕ, (quadRootCount (p ^ j) t : ℝ) =
      if j ≤ 2 * w then (p : ℝ) ^ (j / 2)
      else if j = 2 * w + 1 then (p : ℝ) ^ w * (1 + χp)
      else (p : ℝ) ^ w * (χp ^ 2 + χp) := fun j ↦ by
    have h := quadRootCount_prime_pow hp ht j; dsimp only at h
    change (j ≤ 2 * w → _) ∧ (j = 2 * w + 1 → _) ∧ (2 * w + 2 ≤ j → _) at h
    split_ifs with h1 h2
    · simpa using congrArg (Int.cast (R := ℝ)) (h.1 h1)
    · simpa [χp] using congrArg (Int.cast (R := ℝ)) (h.2.1 h2)
    · simpa [χp] using congrArg (Int.cast (R := ℝ)) (h.2.2 (by omega))
  rcases eq_or_ne k 0 with rfl | hk0
  · have : Unique {y : ZMod 1 // y ^ 2 + (t : ZMod 1) * y + 1 = 0} :=
      ⟨⟨⟨0, Subsingleton.elim _ _⟩⟩, fun _ ↦ Subtype.ext (Subsingleton.elim _ _)⟩
    have hq1 : quadRootCount 1 t = 1 := Nat.card_unique; simp [kloostermanTerm, hq1]
  · have hK : kloostermanTerm (p ^ k) t = (quadRootCount (p ^ k) t : ℝ) -
        (quadRootCount (p ^ (k - 1)) t : ℝ) := by
      simp only [kloostermanTerm, Nat.divisors_prime_pow hp, sum_map, Function.Embedding.coeFn_mk]
      have hsplit : range (k + 1) = insert k (insert (k - 1) (range (k - 1))) := by
        ext j; simp only [mem_range, mem_insert]; omega
      rw [hsplit, sum_insert (by simp; omega), sum_insert (by simp)]
      have hrest : ∑ x ∈ range (k - 1),
          (μ (p ^ k / p ^ x) : ℝ) * (quadRootCount (p ^ x) t : ℝ) = 0 := sum_eq_zero fun j hj ↦ by
        rw [mem_range] at hj
        rw [Nat.pow_div (by omega) hp.pos, moebius_apply_prime_pow hp (by omega),
          ite_eq_right_iff.mpr (by omega), Int.cast_zero, zero_mul]
      rw [hrest, add_zero, Nat.div_self (pow_pos hp.pos k), moebius_apply_one, Int.cast_one,
        one_mul, Nat.pow_div (by omega) hp.pos, show k - (k - 1) = 1 by omega, pow_one,
        moebius_apply_prime hp]; push_cast; ring
    rw [hK, hR k, hR (k - 1)]
    change _ = if k = 0 then 1 else if k ≤ 2 * w then
        if Even k then (p : ℝ) ^ (k / 2) - (p : ℝ) ^ (k / 2 - 1) else 0
      else if k = 2 * w + 1 then (p : ℝ) ^ w * χp
      else if k = 2 * w + 2 then (p : ℝ) ^ w * (χp ^ 2 - 1) else 0
    by_cases hk2w : k ≤ 2 * w
    · have hkm1 : k - 1 ≤ 2 * w := by omega
      simp only [hk0, ↓reduceIte, hk2w, hkm1]
      by_cases he : Even k
      · simp [he, show (k - 1) / 2 = k / 2 - 1 by rw [Nat.even_iff] at he; omega]
      · simp [he, show (k - 1) / 2 = k / 2 by rw [Nat.even_iff] at he; omega]
    · by_cases hk2w1 : k = 2 * w + 1
      · subst hk2w1; simp only [hk0, ↓reduceIte, hk2w, show 2 * w + 1 - 1 ≤ 2 * w by omega]
        rw [show 2 * w + 1 - 1 = 2 * w by omega, show 2 * w / 2 = w by omega]; ring
      · by_cases hk2w2 : k = 2 * w + 2
        · subst hk2w2; rw [show 2 * w + 2 - 1 = 2 * w + 1 by omega]
          simp only [hk0, ↓reduceIte, hk2w, hk2w1, show ¬ 2 * w + 1 ≤ 2 * w by omega]; ring
        · simp [hk0, hk2w, hk2w1, hk2w2, show ¬ (k - 1 ≤ 2 * w) by omega,
            show k - 1 ≠ 2 * w + 1 by omega]

private lemma kloostermanTerm_even_sum {p : ℕ} (hp : p.Prime) {t : ℕ} (ht : 3 ≤ t) (m : ℕ)
    (hm : m ≤ (conductor ((t : ℤ) ^ 2 - 4)).factorization p) :
    ∑ d ∈ range (m + 1), kloostermanTerm (p ^ (2 * d)) t = (p : ℝ) ^ m := by
  rw [sum_range_succ']
  have hk0 : kloostermanTerm (p ^ (2 * 0)) t = 1 := by
    rw [mul_zero]; simpa using kloostermanTerm_prime_pow hp ht 0
  have hk2 : ∀ d ∈ range m, kloostermanTerm (p ^ (2 * (d + 1))) t =
      (p : ℝ) ^ (d + 1) - (p : ℝ) ^ d := fun d hd ↦ by
    rw [mem_range] at hd
    have h := kloostermanTerm_prime_pow hp ht (2 * (d + 1))
    have hev : Even (2 * (d + 1)) := ⟨d + 1, by ring⟩
    simp only [show 2 * (d + 1) ≠ 0 by omega, ↓reduceIte,
      show 2 * (d + 1) ≤ 2 * (conductor ((t : ℤ) ^ 2 - 4)).factorization p by omega, hev] at h
    simpa [show 2 * (d + 1) / 2 = d + 1 by omega] using h
  rw [hk0, sum_congr rfl hk2, sum_range_sub (fun d ↦ (p : ℝ) ^ d) m]; simp

private lemma zagierCoeff_prime_pow_eq_sum {p : ℕ} (hp : p.Prime) {t : ℕ} (ht : 3 ≤ t) (a : ℕ) :
    let δ := (t : ℤ) ^ 2 - 4
    let D := fundDiscr δ
    let hD := isFundamentalDiscr_fundDiscr (sq_sub_four_pos ht) (sq_sub_four_emod_four t)
      (not_isSquare_sq_sub_four ht)
    let w := (conductor δ).factorization p
    let χp : ℝ := (fundamentalDiscriminantChar D hD (p : ℤ) : ℝ)
    zagierCoeff (p ^ a) δ = ∑ j ∈ range (min w (a / 2) + 1), (p : ℝ) ^ j *
      if a - 2 * j = 0 ∨ w - j = 0 then χp ^ (a - 2 * j) else 0 := by
  have hpos := sq_sub_four_pos ht; have hmod := sq_sub_four_emod_four t
  have hnsq := not_isSquare_sq_sub_four ht
  set δ := (t : ℤ) ^ 2 - 4; set D := fundDiscr δ; have hD1 := one_lt_fundDiscr hpos hmod hnsq
  have hD := isFundamentalDiscr_fundDiscr hpos hmod hnsq
  set l := conductor δ; have hl1 := one_le_conductor hpos hmod hnsq
  have hδ := fundDiscr_mul_conductor_sq hpos hmod hnsq
  set w := l.factorization p; set χp : ℝ := (fundamentalDiscriminantChar D hD (p : ℤ) : ℝ)
  have hχ_pow : ∀ m : ℕ, (fundamentalDiscriminantChar D hD (p ^ m : ℕ) : ℝ) = χp ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, Nat.cast_mul, map_mul, Int.cast_mul, ih, pow_succ,
        ← Int.cast_natCast p]
  dsimp only; rw [zagierCoeff_eq_of_eq_mul_sq hD1 hD hl1 hδ]
  have hdiv_iff : ∀ u : ℕ, (u ∈ l.divisors ∧ u ^ 2 ∣ p ^ a) ↔
      ∃ j ∈ range (min w (a / 2) + 1), u = p ^ j := fun u ↦ by
    rw [Nat.mem_divisors]; constructor
    · rintro ⟨⟨hu_dvd, _⟩, hu2⟩
      obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp (dvd_trans (dvd_pow_self u (by decide)) hu2)
      have hja : 2 * j ≤ a := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
        (by simpa [← pow_mul, mul_comm j 2] using hu2)
      have hjw : j ≤ w := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp <|
        ((Nat.coprime_ordCompl hp (by omega)).pow_left j).dvd_of_dvd_mul_right
          (((Nat.mul_div_cancel' (Nat.ordProj_dvd l p)).symm) ▸ hu_dvd)
      have hjw' : j ≤ (conductor ((t : ℤ) ^ 2 - 4)).factorization p := hjw
      exact ⟨j, mem_range.mpr (by omega), rfl⟩
    · rintro ⟨j, hj, rfl⟩; rw [mem_range] at hj
      have hjw : j ≤ w := by dsimp only [w, l, δ] at hj ⊢; omega
      have h2j : j * 2 ≤ a := by omega
      exact ⟨⟨dvd_trans (Nat.pow_dvd_pow p hjw) (Nat.ordProj_dvd l p), by omega⟩,
        by rw [← pow_mul]; exact Nat.pow_dvd_pow p h2j⟩
  refine (sum_bij (fun (p' : ℕ) _ ↦ p ^ p') ?_ ?_ ?_ ?_).symm
  · intro j hj; rw [mem_filter]; exact (hdiv_iff (p ^ j)).mpr ⟨j, hj, rfl⟩
  · intro j₁ _ j₂ _ heq; exact Nat.pow_right_injective hp.one_lt heq
  · intro u hu; rw [mem_filter] at hu
    obtain ⟨j, hj, rfl⟩ := (hdiv_iff u).mp hu; exact ⟨j, hj, rfl⟩
  · intro j hj; rw [mem_range] at hj
    have hjw : j ≤ w := by dsimp only [w, l, δ] at hj ⊢; omega
    have hl_div_ne : l / p ^ j ≠ 0 :=
      (Nat.div_ne_zero_iff_of_dvd (dvd_trans (Nat.pow_dvd_pow p hjw) (Nat.ordProj_dvd l p))).mpr
        ⟨by omega, pow_ne_zero j hp.ne_zero⟩
    have hq : p ^ a / (p ^ j) ^ 2 = p ^ (a - 2 * j) := by
      rw [← pow_mul, mul_comm j 2, Nat.pow_div (by omega) hp.pos]
    have hl_j : (l / p ^ j).factorization p = w - j := by
      have h1 : p ^ j * (l / p ^ j) = l := Nat.mul_div_cancel'
        (dvd_trans (Nat.pow_dvd_pow p hjw) (Nat.ordProj_dvd l p))
      have h2 := congrArg (fun n : ℕ ↦ n.factorization p) h1
      rw [Nat.factorization_mul (pow_ne_zero j hp.ne_zero) hl_div_ne, Finsupp.add_apply,
        hp.factorization_pow, Finsupp.single_eq_same] at h2; omega
    have hcop_iff : (p ^ (a - 2 * j)).Coprime (l / p ^ j) ↔ a - 2 * j = 0 ∨ w - j = 0 := by
      constructor
      · intro hc; by_contra! hne
        have hpd2 : p ∣ l / p ^ j := (hp.dvd_iff_one_le_factorization hl_div_ne).mpr (by omega)
        exact hp.not_dvd_one (hc ▸ Nat.dvd_gcd (dvd_pow_self p hne.1) hpd2)
      · rintro (h0 | h0)
        · rw [h0, pow_zero]; exact Nat.coprime_one_left _
        · have hnd : ¬ p ∣ l / p ^ j := by
            rw [hp.dvd_iff_one_le_factorization hl_div_ne]; omega
          exact (hp.coprime_iff_not_dvd.mpr hnd).pow_left _
    rw [hq, Nat.cast_pow]; dsimp only [l] at hcop_iff; simp only [hcop_iff]
    rw [← hχ_pow (a - 2 * j)]

private lemma syCoeff_prime_pow_eq_sum {p : ℕ} (hp : p.Prime) (t a : ℕ) :
    syCoeff (p ^ a) t = ∑ j ∈ range (a / 2 + 1), kloostermanTerm (p ^ (a - 2 * j)) t := by
  rw [syCoeff]
  refine (sum_bij (fun j _ ↦ p ^ (a - 2 * j)) ?_ ?_ ?_ ?_).symm
  · intro j hj; rw [mem_range] at hj; rw [mem_filter, Nat.mem_divisors]
    exact ⟨⟨Nat.pow_dvd_pow p (by omega), pow_ne_zero a hp.ne_zero⟩, p ^ j,
      Nat.pow_le_pow_right hp.pos (by omega), by rw [← pow_mul, ← pow_add]; congr 1; omega⟩
  · intro j₁ hj₁ j₂ hj₂ heq; rw [mem_range] at hj₁ hj₂
    have := Nat.pow_right_injective hp.one_lt heq; omega
  · intro d hd; rw [mem_filter, Nat.mem_divisors] at hd
    obtain ⟨q₁, _, hq₁⟩ := hd.2; obtain ⟨m, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd.1.1
    obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp
      (dvd_trans (dvd_pow_self q₁ (by decide)) ⟨p ^ m, hq₁.symm⟩)
    have hj2m : 2 * j + m = a := Nat.pow_right_injective hp.one_lt
      (by dsimp only; rw [pow_add, mul_comm 2 j, pow_mul]; exact hq₁)
    exact ⟨j, mem_range.mpr (by omega), by congr 1; omega⟩
  · intro _ _; rfl

private lemma syCoeff_prime_pow_eq_zagierCoeff {p : ℕ} (hp : p.Prime) {t : ℕ} (ht : 3 ≤ t)
    (a : ℕ) : syCoeff (p ^ a) t = zagierCoeff (p ^ a) ((t : ℤ) ^ 2 - 4) := by
  have hpos := sq_sub_four_pos ht; have hmod := sq_sub_four_emod_four t
  have hnsq := not_isSquare_sq_sub_four ht
  set δ := (t : ℤ) ^ 2 - 4; set D := fundDiscr δ
  have hD := isFundamentalDiscr_fundDiscr hpos hmod hnsq
  set w := (conductor δ).factorization p
  set χp : ℝ := (fundamentalDiscriminantChar D hD (p : ℤ) : ℝ)
  have hχ_even_odd : ∀ m : ℕ, 1 ≤ m → χp ^ m = if Even m then χp ^ 2 else χp := fun m hm ↦ by
    rcases fundamentalDiscriminantChar_isQuadratic hD (p : ℤ) with h0 | h1 | hm1
    · have : χp = 0 := by dsimp [χp]; rw [h0]; simp
      rw [this, zero_pow (by omega)]; split_ifs <;> norm_num
    · have : χp = 1 := by dsimp [χp]; rw [h1]; simp
      rw [this, one_pow]; split_ifs <;> norm_num
    · have : χp = -1 := by dsimp [χp]; rw [hm1]; simp
      rw [this]; split_ifs with he
      · rw [he.neg_one_pow]; norm_num
      · exact (Nat.not_even_iff_odd.mp he).neg_one_pow
  have hzag := zagierCoeff_prime_pow_eq_sum hp ht a; dsimp only at hzag
  have hsy := syCoeff_prime_pow_eq_sum hp t a
  have hkt := kloostermanTerm_prime_pow hp ht
  rw [hzag, hsy]
  by_cases ha : a ≤ 2 * w
  · have ha' : a ≤ 2 * (conductor ((t : ℤ) ^ 2 - 4)).factorization p := ha
    rw [Nat.min_eq_right (by omega)]
    by_cases hae : Even a
    · obtain ⟨m, rfl⟩ := hae; rw [show (m + m) / 2 = m by omega]
      have hbij : ∑ j ∈ range (m + 1), kloostermanTerm (p ^ (m + m - 2 * j)) t =
          ∑ d ∈ range (m + 1), kloostermanTerm (p ^ (2 * d)) t :=
        sum_bij (fun j _ ↦ m - j) (fun j hj ↦ mem_range.mpr (by rw [mem_range] at hj; omega))
          (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [mem_range] at hj₁ hj₂; omega)
          (fun d hd ↦ by rw [mem_range] at hd; exact ⟨m - d, mem_range.mpr (by omega), by omega⟩)
          (fun j hj ↦ by rw [mem_range] at hj; congr 2; omega)
      rw [hbij, kloostermanTerm_even_sum hp ht m (by omega), sum_eq_single m]
      · simp [show m + m - 2 * m = 0 by omega]
      · intro j hj hjm; rw [mem_range] at hj
        rw [ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero]
      · intro h; exact absurd (mem_range.mpr (by omega)) h
    · have hL : ∑ j ∈ range (a / 2 + 1), kloostermanTerm (p ^ (a - 2 * j)) t = 0 :=
        sum_eq_zero fun j hj ↦ by
          rw [mem_range] at hj; rw [Nat.even_iff] at hae
          have h := hkt (a - 2 * j)
          change _ = if a - 2 * j = 0 then 1 else if a - 2 * j ≤ 2 * w then
              if Even (a - 2 * j) then (p : ℝ) ^ ((a - 2 * j) / 2) -
                (p : ℝ) ^ ((a - 2 * j) / 2 - 1) else 0
            else _ at h
          rw [ite_eq_right_iff.mpr (fun h0 ↦ by omega), ite_eq_left_iff.mpr (fun h0 ↦ by omega),
            ite_eq_right_iff.mpr (fun he ↦ by rw [Nat.even_iff] at he; omega)] at h; exact h
      have hR : ∑ j ∈ range (a / 2 + 1), (p : ℝ) ^ j *
          (if a - 2 * j = 0 ∨
              (conductor ((t : ℤ) ^ 2 - 4)).factorization p - j = 0 then
            χp ^ (a - 2 * j) else 0) = 0 :=
        sum_eq_zero fun j hj ↦ by
          rw [mem_range] at hj; rw [Nat.even_iff] at hae
          change (p : ℝ) ^ j * (if a - 2 * j = 0 ∨ w - j = 0 then _ else _) = 0
          rw [ite_eq_right_iff.mpr (fun h0 ↦ by omega), mul_zero]
      exact hL.trans hR.symm
  · have ha' : ¬ a ≤ 2 * (conductor ((t : ℤ) ^ 2 - 4)).factorization p := ha
    rw [Nat.min_eq_left (by omega)]
    have hR : (∑ j ∈ range ((conductor ((t : ℤ) ^ 2 - 4)).factorization p + 1), (p : ℝ) ^ j *
        if a - 2 * j = 0 ∨ (conductor ((t : ℤ) ^ 2 - 4)).factorization p - j = 0 then
          ((fundamentalDiscriminantChar (fundDiscr ((t : ℤ) ^ 2 - 4)) hD (p : ℤ) : ℝ) ^
            (a - 2 * j))
        else 0) = (p : ℝ) ^ w * χp ^ (a - 2 * w) := by
      change (∑ j ∈ range (w + 1), (p : ℝ) ^ j *
        if a - 2 * j = 0 ∨ w - j = 0 then χp ^ (a - 2 * j) else 0) = _
      rw [sum_eq_single w]
      · simp
      · intro j hj hjw; rw [mem_range] at hj
        rw [ite_eq_right_iff.mpr (fun h0 ↦ by omega), mul_zero]
      · intro h; exact absurd (mem_range.mpr (by omega)) h
    rw [hR]
    by_cases hae : Even a
    · have h1 : range (a / 2 + 1) = range (a / 2 - w) ∪ Ico (a / 2 - w) (a / 2 + 1) := by
        rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
          Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (by omega)]
      have hsub : a / 2 - w = (a / 2 - w - 1) + 1 := by rw [Nat.even_iff] at hae; omega
      have hsum_split : (∑ j ∈ range (a / 2 + 1), kloostermanTerm (p ^ (a - 2 * j)) t) =
          (∑ j ∈ range (a / 2 - w - 1), kloostermanTerm (p ^ (a - 2 * j)) t) +
          kloostermanTerm (p ^ (a - 2 * (a / 2 - w - 1))) t +
          ∑ j ∈ Ico (a / 2 - w) (a / 2 + 1), kloostermanTerm (p ^ (a - 2 * j)) t := by
        rw [h1, sum_union (Finset.disjoint_left.mpr fun x hx hy ↦ by
          rw [mem_range] at hx; rw [mem_Ico] at hy; omega)]
        conv_lhs => lhs; rw [hsub, sum_range_succ]
      have hhead : ∑ j ∈ range (a / 2 - w - 1), kloostermanTerm (p ^ (a - 2 * j)) t = 0 :=
        sum_eq_zero fun j hj ↦ by
          rw [mem_range] at hj; rw [Nat.even_iff] at hae
          have h := hkt (a - 2 * j)
          change _ = if a - 2 * j = 0 then 1 else if a - 2 * j ≤ 2 * w then _
            else if a - 2 * j = 2 * w + 1 then _ else if a - 2 * j = 2 * w + 2 then _ else 0 at h
          rw [ite_eq_right_iff.mpr (fun h0 ↦ by omega), ite_eq_right_iff.mpr (fun h0 ↦ by omega),
            ite_eq_right_iff.mpr (fun h0 ↦ by omega), ite_eq_right_iff.mpr (fun h0 ↦ by omega)] at h
          exact h
      have hmid :
          kloostermanTerm (p ^ (a - 2 * (a / 2 - w - 1))) t = (p : ℝ) ^ w * (χp ^ 2 - 1) := by
        rw [show a - 2 * (a / 2 - w - 1) = 2 * w + 2 by rw [Nat.even_iff] at hae; omega]
        have h := hkt (2 * w + 2)
        change _ = if 2 * w + 2 = 0 then 1 else if 2 * w + 2 ≤ 2 * w then _
          else if 2 * w + 2 = 2 * w + 1 then _ else if 2 * w + 2 = 2 * w + 2 then
            (p : ℝ) ^ w * (χp ^ 2 - 1) else 0 at h
        rw [ite_eq_right_iff.mpr (fun h0 ↦ by omega), ite_eq_right_iff.mpr (fun h0 ↦ by omega),
          ite_eq_right_iff.mpr (fun h0 ↦ by omega), ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0)]
          at h
        exact h
      have hbij : ∑ j ∈ Ico (a / 2 - w) (a / 2 + 1), kloostermanTerm (p ^ (a - 2 * j)) t =
          ∑ d ∈ range (w + 1), kloostermanTerm (p ^ (2 * d)) t :=
        sum_bij (fun j _ ↦ a / 2 - j)
          (fun j hj ↦ mem_range.mpr (by rw [mem_Ico] at hj; omega))
          (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [mem_Ico] at hj₁ hj₂; omega)
          (fun d hd ↦ by
            rw [mem_range] at hd; exact ⟨a / 2 - d, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
          (fun j hj ↦ by rw [mem_Ico] at hj; rw [Nat.even_iff] at hae; congr 2; omega)
      have hev_sub : Even (a - 2 * w) := (Nat.even_sub (by omega)).mpr (by simp [hae])
      rw [hsum_split, hhead, hmid, hbij, kloostermanTerm_even_sum hp ht w le_rfl,
        hχ_even_odd (a - 2 * w) (by omega), ite_eq_left_iff.mpr (fun h ↦ absurd hev_sub h)]; ring
    · have hL :
          ∑ j ∈ range (a / 2 + 1), kloostermanTerm (p ^ (a - 2 * j)) t = (p : ℝ) ^ w * χp := by
        rw [sum_eq_single (a / 2 - w)]
        · rw [show a - 2 * (a / 2 - w) = 2 * w + 1 by rw [Nat.even_iff] at hae; omega]
          have h := hkt (2 * w + 1)
          change _ = if 2 * w + 1 = 0 then 1 else if 2 * w + 1 ≤ 2 * w then _
            else if 2 * w + 1 = 2 * w + 1 then (p : ℝ) ^ w * χp else _ at h
          rw [ite_eq_right_iff.mpr (fun h0 ↦ by omega), ite_eq_right_iff.mpr (fun h0 ↦ by omega),
            ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0)] at h
          exact h
        · intro j hj hne; rw [mem_range] at hj; rw [Nat.even_iff] at hae
          have h := hkt (a - 2 * j)
          change _ = if a - 2 * j = 0 then 1 else if a - 2 * j ≤ 2 * w then
              if Even (a - 2 * j) then _ else 0
            else if a - 2 * j = 2 * w + 1 then _ else if a - 2 * j = 2 * w + 2 then _ else 0 at h
          by_cases hlt : j < a / 2 - w
          · rw [ite_eq_right_iff.mpr (fun h0 ↦ by omega),
              ite_eq_right_iff.mpr (fun h0 ↦ by omega),
              ite_eq_right_iff.mpr (fun h0 ↦ by omega),
              ite_eq_right_iff.mpr (fun h0 ↦ by omega)] at h
            exact h
          · rw [ite_eq_right_iff.mpr (fun h0 ↦ by omega),
              ite_eq_left_iff.mpr (fun h0 ↦ by omega),
              ite_eq_right_iff.mpr (fun he ↦ by rw [Nat.even_iff] at he; omega)] at h
            exact h
        · intro h; exact absurd (mem_range.mpr (by omega)) h
      have hodd : ¬ Even (a - 2 * w) := by rw [Nat.even_iff] at hae ⊢; omega
      rw [hL, hχ_even_odd (a - 2 * w) (by omega), ite_eq_right_iff.mpr (fun h ↦ absurd h hodd)]

private lemma syCoeff_eq_zagierCoeff {t : ℕ} (ht : 3 ≤ t) (q : ℕ) (hq : 1 ≤ q) :
    syCoeff q t = zagierCoeff q ((t : ℤ) ^ 2 - 4) := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    rcases eq_or_ne q 1 with rfl | hq1
    · have hsy1 : syCoeff 1 t = 1 := by
        have hfilt : (1 : ℕ).divisors.filter (fun d ↦ ∃ q₁ ≤ 1, q₁ ^ 2 * d = 1) = {1} := by
          ext d; simp only [mem_filter, Nat.mem_divisors, mem_singleton, Nat.dvd_one]
          exact ⟨fun ⟨hd, _⟩ ↦ hd.1, fun hd ↦ by
            subst hd; exact ⟨⟨rfl, by omega⟩, 1, le_rfl, by norm_num⟩⟩
        rw [syCoeff, hfilt, sum_singleton]; simpa using kloostermanTerm_prime_pow Nat.prime_two ht 0
      rw [hsy1, zagierCoeff_one (sq_sub_four_pos ht) (sq_sub_four_emod_four t)
        (not_isSquare_sq_sub_four ht)]
    · have hq2 : 2 ≤ q := by omega
      set p := q.minFac; have hp : p.Prime := Nat.minFac_prime (by omega)
      set a := q.factorization p
      have ha1 : 1 ≤ a := hp.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd q)
      set m := q / p ^ a
      have hm_eq : q = p ^ a * m := (Nat.mul_div_cancel' (Nat.ordProj_dvd q p)).symm
      have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd q p))
        (pow_pos hp.pos a)
      have hcop : (p ^ a).Coprime m := (Nat.coprime_ordCompl hp (by omega)).pow_left a
      rcases eq_or_ne m 1 with hm1' | _
      · rw [show q = p ^ a by rw [hm_eq, hm1', mul_one]]
        exact syCoeff_prime_pow_eq_zagierCoeff hp ht a
      · have hmlt : m < q := by
          calc m = 1 * m := (one_mul m).symm
            _ < p ^ a * m := Nat.mul_lt_mul_of_pos_right (one_lt_pow₀ hp.one_lt (by omega)) hm1
            _ = q := hm_eq.symm
        rw [hm_eq, syCoeff_mul_of_coprime (pow_pos hp.pos a) hm1 hcop t,
          zagierCoeff_mul_of_coprime hcop, syCoeff_prime_pow_eq_zagierCoeff hp ht a, ih m hmlt hm1]

/-- Kloosterman average identity expressing $\lambda_q(t^2 - 4)$ in terms of quadratic
Kloosterman sums (arXiv:2309.04186v1, Section 2). -/
theorem zagierCoeff_sq_sub_four_eq_kloostermanSum {t q : ℕ} (ht : 3 ≤ t) (hq : 1 ≤ q) :
    (zagierCoeff q ((t : ℤ) ^ 2 - 4) : ℂ) =
      ∑ d ∈ q.divisors with (∃ q₁ ≤ q, q₁ ^ 2 * d = q),
        (1 / (d : ℂ)) * ∑ k ∈ range d,
          CircleMethod.stdExp (((k : ℝ) * (t : ℝ)) / (d : ℝ)) *
            Int.kloostermanSum ((k : ℤ) ^ 2) 1 d := by
  rw [← syCoeff_eq_zagierCoeff ht q hq, syCoeff, Complex.ofReal_sum]
  refine sum_congr rfl fun d hd ↦ ?_
  exact (kloosterman_avg_eq_kloostermanTerm (Nat.pos_of_mem_divisors (mem_filter.mp hd).1) t).symm

end Papers.arxiv_2309_04186
