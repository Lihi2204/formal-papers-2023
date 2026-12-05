module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiru Chen, Zhixiong Chen, Jakob Obrovsky,
   Arne Winterhof, "Maximum-Order Complexity and 2-Adic Complexity", arXiv:2309.12769,
   https://arxiv.org/abs/2309.12769, DOI: https://doi.org/10.1109/tit.2024.3405946. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Papers.arxiv_2309_12769.CorrelationBound
public import Papers.arxiv_2309_12769.Defs

/-!
# 2-Adic Complexity of Classical Legendre Sequences

This module formalizes the exact 2-adic complexity formula for classical $p$-periodic binary
Legendre sequences `legendreSeq p` (`p` prime) from Zhiru Chen, Zhixiong Chen, Jakob Obrovsky,
and Arne Winterhof, *Maximum-Order Complexity and 2-Adic Complexity* (`arXiv:2309.12769`).

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `coprime_two_pow_sub_one_prefixDyadicSum_legendreSeq`: for every prime `p`, `2 ^ p - 1` is
  coprime to the period dyadic sum `prefixDyadicSum (legendreSeq p) p`.
- `connectionInt_legendreSeq`: the minimal connection integer `connectionInt (legendreSeq p)`
  equals `2 ^ p - 1`.
- `twoAdicComplexity_legendreSeq`: the periodic $2$-adic complexity
  `twoAdicComplexity (legendreSeq p)` equals $\log_2(2^p - 1)$.

## Source correspondence

- Legendre sequence $2$-adic complexity formula $\Phi_2(\mathcal{L}) = \log_2(2^p - 1)$
  (`\cite{HW2018,XQL2014,H2014}`), Section 2 of `arXiv:2309.12769` (`main.tex`, line 413).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_12769

/-! ## Base Case `p = 2` -/

private lemma coprime_two_pow_sub_one_prefixDyadicSum_legendreSeq_two :
    Nat.Coprime (2 ^ 2 - 1) (prefixDyadicSum (legendreSeq 2) 2) := by
  have h0 : legendreSeq 2 0 = 0 := by
    rw [legendreSeq_apply, Nat.cast_zero, legendreSym.at_zero, ite_eq_right_iff]
    intro h; omega
  have h1 : legendreSeq 2 1 = 1 := by
    rw [legendreSeq_apply, Nat.cast_one, legendreSym.at_one, ite_eq_left_iff]
    intro h; exact absurd rfl h
  rw [prefixDyadicSum_def, Finset.sum_range_succ, Finset.sum_range_one, h0, h1]
  decide

/-! ## Order of `2` Modulo a Prime Divisor of `2 ^ p - 1` -/

private lemma two_ne_zero_zmod_of_prime_ne_two {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) :
    (2 : ZMod r) ≠ 0 := fun h0 ↦ by
  have h2 : ((2 : ℕ) : ZMod r) = 0 := by simpa using h0
  rw [ZMod.natCast_eq_zero_iff] at h2
  have := Nat.le_of_dvd (by decide) h2
  have := hr.two_le; omega

private lemma two_ne_one_zmod_of_prime {r : ℕ} (hr : r.Prime) : (2 : ZMod r) ≠ 1 := fun h1 ↦ by
  have h10 : ((1 : ℕ) : ZMod r) = 0 := by
    simpa [show (2 : ZMod r) - 1 = 1 by ring] using sub_eq_zero.mpr h1
  rw [ZMod.natCast_eq_zero_iff] at h10
  exact hr.not_dvd_one h10

private lemma two_pow_eq_one_of_dvd_two_pow_sub_one {p r : ℕ} (hdvd : r ∣ 2 ^ p - 1) :
    (2 : ZMod r) ^ p = 1 := by
  have hpow : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by omega)
  have hz : ((2 ^ p - 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff (2 ^ p - 1) r).mpr hdvd
  rw [Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at hz
  exact hz

private lemma prime_dvd_two_pow_sub_one_ne_two {p r : ℕ} (hp : 1 ≤ p)
    (hdvd : r ∣ 2 ^ p - 1) : r ≠ 2 := by
  rintro rfl
  have hodd : Odd (2 ^ p - 1) := ⟨2 ^ (p - 1) - 1, by
    have hpow : 2 ^ p = 2 * 2 ^ (p - 1) := by
      conv_lhs => rw [show p = 1 + (p - 1) by omega, Nat.pow_add, pow_one]
    have := Nat.one_le_pow (p - 1) 2 (by omega); omega⟩
  exact hodd.not_two_dvd_nat hdvd

private lemma orderOf_two_eq_prime_of_dvd {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hdvd : r ∣ 2 ^ p - 1) : orderOf (2 : ZMod r) = p := by
  have h2p : (2 : ZMod r) ^ p = 1 := two_pow_eq_one_of_dvd_two_pow_sub_one hdvd
  rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one h2p) with h1 | hp_eq
  · have hpow := pow_orderOf_eq_one (2 : ZMod r)
    rw [h1, pow_one] at hpow
    exact absurd hpow (two_ne_one_zmod_of_prime hr)
  · exact hp_eq

private lemma two_mul_add_one_le_of_dvd_two_pow_sub_one {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hr : r.Prime) (hdvd : r ∣ 2 ^ p - 1) : 2 * p + 1 ≤ r := by
  have hr2 : r ≠ 2 := prime_dvd_two_pow_sub_one_ne_two hp.one_le hdvd
  have hr2' := hr.two_le
  have : Fact r.Prime := ⟨hr⟩
  have hfermat : (2 : ZMod r) ^ (r - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one (two_ne_zero_zmod_of_prime_ne_two hr hr2)
  have hp_dvd_r1 : p ∣ r - 1 := by
    rw [← orderOf_two_eq_prime_of_dvd hp hr hdvd]
    exact orderOf_dvd_of_pow_eq_one hfermat
  have h2_dvd_r1 : 2 ∣ r - 1 := by
    rcases (hr.eq_two_or_odd').resolve_left hr2 with ⟨k, rfl⟩
    exact ⟨k, by omega⟩
  have hcop : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr fun h2p ↦
    hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p).symm
  have h2p_le : 2 * p ≤ r - 1 :=
    Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd h2_dvd_r1 hp_dvd_r1)
  omega

/-! ## Geometric Sum and Gauss Sum Identity in `ZMod r` -/

private lemma geom_sum_two_zmod_eq_zero {p r : ℕ} (hr : r.Prime)
    (h2p : (2 : ZMod r) ^ p = 1) :
    ∑ n ∈ Finset.range p, (2 : ZMod r) ^ n = 0 := by
  have : Fact r.Prime := ⟨hr⟩
  have hmul : ∀ k : ℕ,
      ((2 : ZMod r) - 1) * ∑ n ∈ Finset.range k, (2 : ZMod r) ^ n = (2 : ZMod r) ^ k - 1 := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have hmul_p := hmul p
  rw [h2p, sub_self] at hmul_p
  exact (mul_eq_zero.mp hmul_p).resolve_left (sub_ne_zero.mpr (two_ne_one_zmod_of_prime hr))

private lemma sum_zmod_eq_sum_range {M : Type*} [AddCommMonoid M] (p : ℕ) [NeZero p]
    (f : ZMod p → ℕ → M) :
    ∑ a : ZMod p, f a a.val = ∑ n ∈ Finset.range p, f (n : ZMod p) n := by
  let e : Fin p ≃ ZMod p :=
    { toFun := fun k ↦ (k.val : ZMod p)
      invFun := fun a ↦ ⟨a.val, ZMod.val_lt a⟩
      left_inv := fun k ↦ Fin.ext (ZMod.val_natCast_of_lt k.isLt)
      right_inv := fun a ↦ ZMod.natCast_zmod_val a }
  have he : ∀ i : Fin p, e i = (i.val : ZMod p) := fun _ ↦ rfl
  have hcongr : ∑ i : Fin p, f (e i) (e i).val = ∑ i : Fin p, f (i.val : ZMod p) i.val :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [he i, ZMod.val_natCast_of_lt i.isLt]
  rw [← Equiv.sum_comp e fun a ↦ f a a.val, hcongr,
    Fin.sum_univ_eq_sum_range (fun n ↦ f (n : ZMod p) n)]

private lemma sum_zmod_two_pow_val_eq_zero {p r : ℕ} [NeZero p] (hr : r.Prime)
    (h2p : (2 : ZMod r) ^ p = 1) :
    ∑ a : ZMod p, (2 : ZMod r) ^ a.val = 0 := by
  rw [sum_zmod_eq_sum_range p (fun _ k ↦ (2 : ZMod r) ^ k)]
  exact geom_sum_two_zmod_eq_zero hr h2p

private lemma one_add_quadraticChar_eq_two_mul_legendreSeq {p : ℕ} [Fact p.Prime]
    {n : ℕ} (hn : n < p) :
    (1 : ℤ) + quadraticChar (ZMod p) (n : ZMod p) =
      2 * ((legendreSeq p n).val : ℤ) + if n = 0 then 1 else 0 := by
  have hchar : legendreSym p (n : ℤ) = quadraticChar (ZMod p) (n : ZMod p) := by
    simp [legendreSym]
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [Nat.cast_zero, legendreSeq_apply, Nat.cast_zero, legendreSym.at_zero, quadraticChar_zero]
    simp
  · have hnz : (n : ZMod p) ≠ 0 := fun hz ↦ by
      rw [ZMod.natCast_eq_zero_iff] at hz
      have hle : p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hz
      omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn0), add_zero, legendreSeq_apply, hchar]
    rcases quadraticChar_dichotomy hnz with h1 | hm1
    · rw [h1, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; decide
    · rw [hm1]; norm_num

private noncomputable def legendreGaussSum (p r : ℕ) [Fact p.Prime] : ZMod r :=
  ∑ a : ZMod p, (quadraticChar (ZMod p) a : ZMod r) * (2 : ZMod r) ^ a.val

private lemma legendreGaussSum_eq_one_of_dvd {p r : ℕ} [Fact p.Prime] (hr : r.Prime)
    (hdvd_pow : r ∣ 2 ^ p - 1) (hdvd_sum : r ∣ prefixDyadicSum (legendreSeq p) p) :
    legendreGaussSum p r = 1 := by
  have hp_prime : p.Prime := Fact.out
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  have h2p : (2 : ZMod r) ^ p = 1 := two_pow_eq_one_of_dvd_two_pow_sub_one hdvd_pow
  have hgeom : ∑ n ∈ Finset.range p, (2 : ZMod r) ^ n = 0 := geom_sum_two_zmod_eq_zero hr h2p
  have hG_range : legendreGaussSum p r =
      ∑ n ∈ Finset.range p, (quadraticChar (ZMod p) (n : ZMod p) : ZMod r) * (2 : ZMod r) ^ n :=
    sum_zmod_eq_sum_range p (fun a k ↦ (quadraticChar (ZMod p) a : ZMod r) * (2 : ZMod r) ^ k)
  have hpt : ∀ n ∈ Finset.range p,
      (1 + (quadraticChar (ZMod p) (n : ZMod p) : ZMod r)) * (2 : ZMod r) ^ n =
      2 * (((legendreSeq p n).val : ZMod r) * (2 : ZMod r) ^ n) +
        (if n = 0 then (1 : ZMod r) else 0) := fun n hn ↦ by
    have hid : 1 + (quadraticChar (ZMod p) (n : ZMod p) : ZMod r) =
        2 * ((legendreSeq p n).val : ZMod r) + if n = 0 then 1 else 0 := by
      simpa using congr_arg (Int.cast : ℤ → ZMod r)
        (one_add_quadraticChar_eq_two_mul_legendreSeq (Finset.mem_range.mp hn))
    rw [hid]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · simp [hn0]; ring
  have hsum_id :
      (∑ n ∈ Finset.range p,
        (1 + (quadraticChar (ZMod p) (n : ZMod p) : ZMod r)) * (2 : ZMod r) ^ n) =
      2 * (prefixDyadicSum (legendreSeq p) p : ZMod r) + 1 := by
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum,
      show (prefixDyadicSum (legendreSeq p) p : ZMod r) =
        ∑ n ∈ Finset.range p, ((legendreSeq p n).val : ZMod r) * (2 : ZMod r) ^ n from by
        rw [prefixDyadicSum_def]; push_cast; rfl,
      Finset.sum_ite_eq',
      ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_range.mpr hp_prime.pos) h)]
  have hsplit :
      (∑ n ∈ Finset.range p,
        (1 + (quadraticChar (ZMod p) (n : ZMod p) : ZMod r)) * (2 : ZMod r) ^ n) =
      (∑ n ∈ Finset.range p, (2 : ZMod r) ^ n) + legendreGaussSum p r := by
    rw [hG_range, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit, hgeom, zero_add, (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_sum,
    mul_zero, zero_add] at hsum_id
  exact hsum_id

/-! ## Evaluation of `G ^ 2` and Contradiction -/

private lemma two_pow_val_add {p r : ℕ} [NeZero p] (h2p : (2 : ZMod r) ^ p = 1)
    (a b : ZMod p) :
    (2 : ZMod r) ^ (a.val + b.val) = (2 : ZMod r) ^ (a + b).val := by
  have hdiv := Nat.div_add_mod (a.val + b.val) p
  rw [← ZMod.val_add a b] at hdiv
  conv_lhs => rw [← hdiv, pow_add, pow_mul, h2p, one_pow, one_mul]

private lemma inner_sum_erase_zero {p r : ℕ} [Fact p.Prime] (hr : r.Prime)
    (h2p : (2 : ZMod r) ^ p = 1) (t : ZMod p) :
    ∑ a ∈ Finset.univ.erase (0 : ZMod p), (2 : ZMod r) ^ (a * (1 + t)).val =
      (if t = -1 then (p : ZMod r) else 0) - 1 := by
  have hp_prime : p.Prime := Fact.out
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  by_cases ht : t = -1
  · subst ht
    have hcard : (Finset.univ.erase (0 : ZMod p)).card = p - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card p]
    simp [add_neg_cancel, hcard, Nat.cast_sub hp_prime.one_le]
  · have hu : 1 + t ≠ 0 := fun h ↦ ht (add_eq_zero_iff_eq_neg'.mp h)
    have hsum := Finset.sum_erase_eq_sub (Finset.mem_univ (0 : ZMod p))
      (f := fun a : ZMod p ↦ (2 : ZMod r) ^ (a * (1 + t)).val)
    have hperm :
        ∑ a : ZMod p, (2 : ZMod r) ^ (a * (1 + t)).val = ∑ x : ZMod p, (2 : ZMod r) ^ x.val :=
      Equiv.sum_comp (Equiv.mulRight₀ (1 + t) hu) fun x ↦ (2 : ZMod r) ^ x.val
    rw [hsum, hperm, sum_zmod_two_pow_val_eq_zero hr h2p, zero_mul, ZMod.val_zero, pow_zero,
      ite_eq_right_iff.mpr (fun h ↦ absurd h ht)]

private lemma legendreGaussSum_sq_eq {p r : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hr : r.Prime)
    (hdvd_pow : r ∣ 2 ^ p - 1) :
    legendreGaussSum p r ^ 2 = (quadraticChar (ZMod p) (-1) : ZMod r) * (p : ZMod r) := by
  have hp_prime : p.Prime := Fact.out
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  have h2p : (2 : ZMod r) ^ p = 1 := two_pow_eq_one_of_dvd_two_pow_sub_one hdvd_pow
  have hrc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hsum_zero : ∑ t : ZMod p, (quadraticChar (ZMod p) t : ZMod r) = 0 := by
    simpa using congr_arg (Int.cast : ℤ → ZMod r) (quadraticChar_sum_zero hrc)
  calc
    legendreGaussSum p r ^ 2
      = ∑ a : ZMod p, ∑ b : ZMod p,
          (quadraticChar (ZMod p) a : ZMod r) * (2 : ZMod r) ^ a.val *
            ((quadraticChar (ZMod p) b : ZMod r) * (2 : ZMod r) ^ b.val) := by
        rw [sq, legendreGaussSum, Finset.sum_mul_sum]
    _ = ∑ a ∈ Finset.univ.erase (0 : ZMod p), ∑ b : ZMod p,
          (quadraticChar (ZMod p) a : ZMod r) * (2 : ZMod r) ^ a.val *
            ((quadraticChar (ZMod p) b : ZMod r) * (2 : ZMod r) ^ b.val) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))]; simp
    _ = ∑ a ∈ Finset.univ.erase (0 : ZMod p), ∑ t : ZMod p,
          (quadraticChar (ZMod p) t : ZMod r) * (2 : ZMod r) ^ (a * (1 + t)).val := by
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
        rw [← Equiv.sum_comp (Equiv.mulLeft₀ a ha0)]
        simp only [Equiv.mulLeft₀_apply]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hmul_c : quadraticChar (ZMod p) a * quadraticChar (ZMod p) (a * t) =
            quadraticChar (ZMod p) t := by
          rw [map_mul, ← mul_assoc, ← sq, quadraticChar_sq_one ha0, one_mul]
        rw [show (quadraticChar (ZMod p) a : ZMod r) * (2 : ZMod r) ^ a.val *
            ((quadraticChar (ZMod p) (a * t) : ZMod r) * (2 : ZMod r) ^ (a * t).val) =
          ((quadraticChar (ZMod p) a * quadraticChar (ZMod p) (a * t) : ℤ) : ZMod r) *
            (2 : ZMod r) ^ (a.val + (a * t).val) by push_cast; rw [pow_add]; ring,
          hmul_c, two_pow_val_add h2p a (a * t), mul_one_add]
    _ = ∑ t : ZMod p, (quadraticChar (ZMod p) t : ZMod r) *
          ((if t = -1 then (p : ZMod r) else 0) - 1) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ ↦ by
          rw [← Finset.mul_sum, inner_sum_erase_zero hr h2p t]
    _ = (∑ t : ZMod p,
          (if t = -1 then (quadraticChar (ZMod p) t : ZMod r) * (p : ZMod r) else 0)) -
          ∑ t : ZMod p, (quadraticChar (ZMod p) t : ZMod r) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun t _ ↦ by by_cases ht : t = -1 <;> simp [ht, mul_sub]
    _ = (quadraticChar (ZMod p) (-1) : ZMod r) * (p : ZMod r) := by
        rw [Finset.sum_ite_eq',
          ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ (-1 : ZMod p)) h),
          hsum_zero, sub_zero]

private lemma coprime_two_pow_sub_one_prefixDyadicSum_legendreSeq_odd {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) :
    Nat.Coprime (2 ^ p - 1) (prefixDyadicSum (legendreSeq p) p) := by
  have hp_prime : p.Prime := Fact.out
  have hp2' := hp_prime.two_le
  by_contra hncop
  set d := Nat.gcd (2 ^ p - 1) (prefixDyadicSum (legendreSeq p) p)
  set r := d.minFac
  have hr_prime : r.Prime := Nat.minFac_prime hncop
  have hdvd_pow : r ∣ 2 ^ p - 1 := (Nat.minFac_dvd d).trans (Nat.gcd_dvd_left _ _)
  have hdvd_sum : r ∣ prefixDyadicSum (legendreSeq p) p :=
    (Nat.minFac_dvd d).trans (Nat.gcd_dvd_right _ _)
  have hr_ge : 2 * p + 1 ≤ r :=
    two_mul_add_one_le_of_dvd_two_pow_sub_one hp_prime hp2 hr_prime hdvd_pow
  have hG1 : legendreGaussSum p r = 1 :=
    legendreGaussSum_eq_one_of_dvd hr_prime hdvd_pow hdvd_sum
  have hG2 := legendreGaussSum_sq_eq hp2 hr_prime hdvd_pow
  rw [hG1, one_pow] at hG2
  have hneg1_ne0 : (-1 : ZMod p) ≠ 0 := fun h0 ↦ by
    rw [neg_eq_zero, ZMod.one_eq_zero_iff] at h0; omega
  have hr_le : r ≤ p + 1 := by
    rcases quadraticChar_dichotomy hneg1_ne0 with h1 | hm1
    · rw [h1, Int.cast_one, one_mul] at hG2
      have hz : ((p - 1 : ℕ) : ZMod r) = 0 := by
        rw [Nat.cast_sub hp_prime.one_le, Nat.cast_one, ← hG2, sub_self]
      rw [ZMod.natCast_eq_zero_iff] at hz
      have hle : r ≤ p - 1 := Nat.le_of_dvd (by omega) hz
      omega
    · rw [hm1, Int.cast_neg, Int.cast_one, neg_one_mul] at hG2
      have hz : ((p + 1 : ℕ) : ZMod r) = 0 := by
        rw [Nat.cast_add, Nat.cast_one, neg_eq_iff_add_eq_zero.mp hG2.symm]
      rw [ZMod.natCast_eq_zero_iff] at hz
      exact Nat.le_of_dvd (by omega) hz
  omega

/-! ## Main Theorems -/

/-- For every prime `p`, `2 ^ p - 1` is coprime to the period dyadic sum
`prefixDyadicSum (legendreSeq p) p`. -/
theorem coprime_two_pow_sub_one_prefixDyadicSum_legendreSeq (p : ℕ) [Fact p.Prime] :
    Nat.Coprime (2 ^ p - 1) (prefixDyadicSum (legendreSeq p) p) := by
  rcases eq_or_ne p 2 with rfl | hp2
  · exact coprime_two_pow_sub_one_prefixDyadicSum_legendreSeq_two
  · exact coprime_two_pow_sub_one_prefixDyadicSum_legendreSeq_odd hp2

/-- For every prime `p`, the minimal connection integer of the classical Legendre sequence
`legendreSeq p` equals `2 ^ p - 1`. -/
theorem connectionInt_legendreSeq (p : ℕ) [Fact p.Prime] :
    connectionInt (legendreSeq p) = 2 ^ p - 1 := by
  rw [connectionInt_def, minimalPeriodOf_legendreSeq p,
    (coprime_two_pow_sub_one_prefixDyadicSum_legendreSeq p).gcd_eq_one, Nat.div_one]

/-- For every prime `p`, the periodic $2$-adic complexity of the classical Legendre sequence
`legendreSeq p` equals $\log_2(2^p - 1)$. -/
theorem twoAdicComplexity_legendreSeq (p : ℕ) [Fact p.Prime] :
    twoAdicComplexity (legendreSeq p) = Real.logb 2 ((2 ^ p - 1 : ℕ) : ℝ) := by
  rw [twoAdicComplexity_def, connectionInt_legendreSeq p]

end Papers.arxiv_2309_12769
