module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Carofiglio, Luigi De Filpo,
   Alessandro Gambini, "$p$-adic valuation of harmonic sums and their connections with
   Wolstenholme primes", arXiv:2303.15010, https://arxiv.org/abs/2303.15010, DOI:
   https://doi.org/10.1007/s13226-023-00387-1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_15010.PowerSumFormula

import PaperLib.NumberTheory.Supercongruence.Wolstenholme
import Mathlib.Tactic.NormNum.Prime

/-!
# Wolstenholme Prime Benchmark $(p = 16843, n = 16842)$

Exact $16843$-adic evaluation of the Wolstenholme prime benchmark $(p, n) = (16843, 16842)$
cited in Section 1 (line 136) of Leonardo Carofiglio, Luigi De Filpo, and Alessandro Gambini,
*$p$-adic valuation of harmonic sums and their connections with Wolstenholme primes*
(`arXiv:2303.15010v1`, `main.tex`), formalized in Lean with
standard Lean axioms:

1. **Primality of $p = 16843$** (`Papers.«arxiv-2303.15010».prime_16843`):
   verified directly via `norm_num`.
2. **Exact $16843$-adic valuation $\nu_{16843}(H(16842)) = 3$**
   (`Papers.«arxiv-2303.15010».padicValRat_16843_harmonic_16842`):
   uses symmetric pairing `NumberTheory.harmonic_two_mul_eq_mul_sum 8421` to write
   $H(16842) = 16843 \cdot S$ with $S = \sum_{i=0}^{8420} ((i+1)(16842-i))^{-1}$, evaluates
   $S \bmod 16843^3$ via depth-$14$ binary splitting (`pairFracMod`), deduces
   $S \equiv 0 \pmod{16843^2}$ and $S \not\equiv 0 \pmod{16843^3}$, and concludes
   $\nu_{16843}(S) = 2$ and $\nu_{16843}(H(16842)) = 3$.
3. **Wolstenholme primality and hypothesis witness**
   (`Papers.«arxiv-2303.15010».isWolstenholmePrime_16843`,
   `Papers.«arxiv-2303.15010».wolstenholme_16843_16842_satisfies_hypotheses`):
   deduces `IsWolstenholmePrime 16843` from $\nu_{16843}(H(16842)) = 3$ via
   `isWolstenholmePrime_iff_three_le_padicValRat_harmonic` and packages the benchmark witness.

## Main declarations

* `Papers.«arxiv-2303.15010».prime_16843`
* `Papers.«arxiv-2303.15010».padicValRat_16843_harmonic_16842`
* `Papers.«arxiv-2303.15010».isWolstenholmePrime_16843`
* `Papers.«arxiv-2303.15010».wolstenholme_16843_16842_satisfies_hypotheses`

## Source correspondence

* `main.tex`, Section 1 (line 136):
  the first Wolstenholme prime $p = 16843$ with $\nu_{16843}(H(16842)) = 3$.
-/

public section

namespace Papers.arxiv_2303_15010

/-! ### Divide-and-Conquer Modular Fraction Reduction -/

/-- Structural binary-splitting numerator/denominator reduction modulo `M` of recursion depth
`fuel` for $\sum_{j=0}^{\mathrm{len}-1} ((\mathrm{lo} + j + 1)(p - 1 - (\mathrm{lo} + j)))^{-1}$. -/
private def pairFracMod (M p : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, lo, len =>
    if len = 0 then (0, 1) else (1, ((lo + 1) * (p - 1 - lo)) % M)
  | fuel + 1, lo, len =>
    if len ≤ 1 then
      if len = 0 then (0, 1) else (1, ((lo + 1) * (p - 1 - lo)) % M)
    else
      let half := len / 2
      let r1 := pairFracMod M p fuel lo half
      let r2 := pairFracMod M p fuel (lo + half) (len - half)
      ((r1.1 * r2.2 + r2.1 * r1.2) % M, (r1.2 * r2.2) % M)

private lemma coprime_mod_of_dvd {a M p : ℕ} (ha : a.Coprime p) (hpM : p ∣ M) :
    (a % M).Coprime p := by
  refine Nat.coprime_iff_gcd_eq_one.mpr ?_
  have hDvd1 : Nat.gcd (a % M) p ∣ a % M := Nat.gcd_dvd_left _ _
  have hDvd2 : Nat.gcd (a % M) p ∣ p := Nat.gcd_dvd_right _ _
  have hDvdA : Nat.gcd (a % M) p ∣ a := (Nat.dvd_mod_iff (dvd_trans hDvd2 hpM)).mp hDvd1
  exact Nat.dvd_one.mp (ha.gcd_eq_one ▸ Nat.dvd_gcd hDvdA hDvd2)

private lemma natCast_inv_mul_self_zmod {d M : ℕ} (hd : d.Coprime M) :
    (d : ZMod M) * (d : ZMod M)⁻¹ = 1 := by
  have hu : IsUnit (d : ZMod M) := by
    rw [← ZMod.coe_unitOfCoprime d hd]
    exact Units.isUnit _
  exact ZMod.mul_inv_of_unit _ hu

private lemma zmod_inv_cancel_left {M : ℕ} {a x y : ZMod M} (ha : a * a⁻¹ = 1) (h : a * x = y) :
    x = a⁻¹ * y := by
  calc
    x = 1 * x := (one_mul x).symm
    _ = (a⁻¹ * a) * x := by rw [mul_comm a⁻¹, ha]
    _ = a⁻¹ * (a * x) := by ring
    _ = a⁻¹ * y := by rw [h]

private lemma pairFracMod_base_spec {p : ℕ} (hp : p.Prime) {lo len : ℕ} (hlen : len ≤ 1)
    (hBound : lo + len ≤ (p - 1) / 2) :
    (if len = 0 then (0, 1) else (1, ((lo + 1) * (p - 1 - lo)) % p ^ 3)).2.Coprime p ∧
      (((if len = 0 then (0, 1) else (1, ((lo + 1) * (p - 1 - lo)) % p ^ 3)).2 : ℕ) :
          ZMod (p ^ 3)) *
        (∑ j ∈ Finset.range len,
          ((((lo + j + 1) * (p - 1 - (lo + j)) : ℕ) : ZMod (p ^ 3)))⁻¹) =
        (((if len = 0 then (0, 1) else (1, ((lo + 1) * (p - 1 - lo)) % p ^ 3)).1 : ℕ) :
          ZMod (p ^ 3)) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hlen with rfl | rfl
  · exact ⟨Nat.coprime_one_left p, by simp⟩
  · simp only [one_ne_zero, ↓reduceIte, Finset.range_one, Finset.sum_singleton, add_zero]
    have hCop1 : (lo + 1).Coprime p :=
      (hp.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (by omega : 0 < lo + 1) (by omega : lo + 1 < p))).symm
    have hCop2 : (p - 1 - lo).Coprime p :=
      (hp.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt
          (by omega : 0 < p - 1 - lo) (by omega : p - 1 - lo < p))).symm
    have hCop : ((lo + 1) * (p - 1 - lo)).Coprime p := Nat.Coprime.mul_left hCop1 hCop2
    refine ⟨coprime_mod_of_dvd hCop (dvd_pow_self p (by decide)), ?_⟩
    rw [ZMod.natCast_mod, Nat.cast_one]
    exact natCast_inv_mul_self_zmod (Nat.Coprime.pow_right 3 hCop)

private lemma pairFracMod_spec (p : ℕ) (hp : p.Prime) :
    ∀ (fuel lo len : ℕ), len ≤ 2 ^ fuel → lo + len ≤ (p - 1) / 2 →
      (pairFracMod (p ^ 3) p fuel lo len).2.Coprime p ∧
        ((pairFracMod (p ^ 3) p fuel lo len).2 : ZMod (p ^ 3)) *
          (∑ j ∈ Finset.range len,
            ((((lo + j + 1) * (p - 1 - (lo + j)) : ℕ) : ZMod (p ^ 3)))⁻¹) =
          ((pairFracMod (p ^ 3) p fuel lo len).1 : ZMod (p ^ 3)) := by
  have hpCube : p ∣ p ^ 3 := dvd_pow_self p (by decide)
  intro fuel
  induction fuel with
  | zero =>
    intro lo len hFuel hBound
    simp only [pairFracMod]
    exact pairFracMod_base_spec hp (by simpa using hFuel) hBound
  | succ fuel ih =>
    intro lo len hFuel hBound
    simp only [pairFracMod]
    by_cases hLe1 : len ≤ 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hLe1).elim)]
      exact pairFracMod_base_spec hp hLe1 hBound
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hLe1 h).elim)]
      set half := len / 2
      have hPow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
      obtain ⟨hc1, he1⟩ := ih lo half (by omega) (by omega)
      obtain ⟨hc2, he2⟩ := ih (lo + half) (len - half) (by omega) (by omega)
      set r1 := pairFracMod (p ^ 3) p fuel lo half
      set r2 := pairFracMod (p ^ 3) p fuel (lo + half) (len - half)
      set S1 : ZMod (p ^ 3) :=
        ∑ j ∈ Finset.range half,
          ((((lo + j + 1) * (p - 1 - (lo + j)) : ℕ) : ZMod (p ^ 3)))⁻¹
      set S2 : ZMod (p ^ 3) :=
        ∑ j ∈ Finset.range (len - half),
          ((((lo + half + j + 1) * (p - 1 - (lo + half + j)) : ℕ) : ZMod (p ^ 3)))⁻¹
      refine ⟨coprime_mod_of_dvd (Nat.Coprime.mul_left hc1 hc2) hpCube, ?_⟩
      have hSplit :
          (∑ j ∈ Finset.range len,
            ((((lo + j + 1) * (p - 1 - (lo + j)) : ℕ) : ZMod (p ^ 3)))⁻¹) = S1 + S2 := by
        have hAdd : half + (len - half) = len := by omega
        conv_lhs => rw [← hAdd, Finset.sum_range_add]
        dsimp only [S1, S2]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hIdx : lo + (half + j) = lo + half + j := by omega
        exact congrArg (fun k : ℕ ↦ ((((k + 1) * (p - 1 - k) : ℕ) : ZMod (p ^ 3)))⁻¹) hIdx
      rw [hSplit, ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add,
        Nat.cast_mul, Nat.cast_mul]
      calc
        ((r1.2 : ZMod (p ^ 3)) * (r2.2 : ZMod (p ^ 3))) * (S1 + S2)
          = (r2.2 : ZMod (p ^ 3)) * ((r1.2 : ZMod (p ^ 3)) * S1) +
              (r1.2 : ZMod (p ^ 3)) * ((r2.2 : ZMod (p ^ 3)) * S2) := by ring
        _ = (r1.1 : ZMod (p ^ 3)) * (r2.2 : ZMod (p ^ 3)) +
              (r2.1 : ZMod (p ^ 3)) * (r1.2 : ZMod (p ^ 3)) := by rw [he1, he2]; ring

private lemma pairFracMod_16843_fst :
    (pairFracMod (16843 ^ 3) 16843 14 0 8421).1 = 1917721747240 :=
  rfl

/-! ### Public Benchmark Theorems for $(p, n) = (16843, 16842)$ -/

/-- The first Wolstenholme prime $p = 16843$ is prime. -/
theorem prime_16843 : Nat.Prime 16843 := by
  norm_num

/-- Exact $16843$-adic valuation of the harmonic number $H(16842)$:
$\nu_{16843}(H(16842)) = 3$. -/
theorem padicValRat_16843_harmonic_16842 : padicValRat 16843 (harmonic 16842) = 3 := by
  have : Fact (Nat.Prime 16843) := ⟨prime_16843⟩
  set d : ℕ → ℕ := fun i ↦ (i + 1) * (16842 - i)
  set S : ℚ := ∑ i ∈ Finset.range 8421, ((d i : ℕ) : ℚ)⁻¹
  have hHarmEq : harmonic 16842 = (16843 : ℚ) * S := by
    simpa only [Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat, d, S] using
      NumberTheory.harmonic_two_mul_eq_mul_sum 8421
  have hSNe : S ≠ 0 := by
    refine ne_of_gt (Finset.sum_pos (fun i hi ↦ ?_) ⟨0, Finset.mem_range.mpr (by decide)⟩)
    have hiLt : i < 8421 := Finset.mem_range.mp hi
    exact inv_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega)))
  have hdCop : ∀ i ∈ Finset.range 8421, (d i).Coprime 16843 := by
    intro i hi
    have hiLt : i < 8421 := Finset.mem_range.mp hi
    have hc1 : (i + 1).Coprime 16843 :=
      (prime_16843.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (by omega : 0 < i + 1) (by omega : i + 1 < 16843))).symm
    have hc2 : (16842 - i).Coprime 16843 :=
      (prime_16843.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt
          (by omega : 0 < 16842 - i) (by omega : 16842 - i < 16843))).symm
    exact Nat.Coprime.mul_left hc1 hc2
  have hdNe : ∀ i ∈ Finset.range 8421, d i ≠ 0 := fun i hi ↦ by
    have hiLt : i < 8421 := Finset.mem_range.mp hi
    exact Nat.mul_ne_zero (by omega) (by omega)
  have hIntTerm : ∀ k i, i ∈ Finset.range 8421 →
    Rat.IsModIntegral (16843 ^ k) (((d i : ℕ) : ℚ)⁻¹) :=
    fun k i hi ↦ Rat.isModIntegral_inv_of_coprime (Nat.cast_ne_zero.mpr (hdNe i hi))
      (by simpa using Nat.Coprime.pow_right k (hdCop i hi))
  have hIntPow : ∀ k : ℕ, Rat.IsModIntegral (16843 ^ k) S := fun k ↦
    Rat.isModIntegral_sum (Finset.range 8421) _ (hIntTerm k)
  have hZmodS : ∀ k : ℕ,
      Rat.zmodOf (16843 ^ k) S = ∑ i ∈ Finset.range 8421, ((d i : ZMod (16843 ^ k)))⁻¹ := by
    intro k
    rw [Rat.zmodOf_sum (Finset.range 8421) _ (hIntTerm k)]
    exact Finset.sum_congr rfl fun i hi ↦
      Rat.zmodOf_natCast_inv (hdNe i hi) (Nat.Coprime.pow_right k (hdCop i hi))
  obtain ⟨hDenCop, hSpec⟩ :=
    pairFracMod_spec 16843 prime_16843 14 0 8421 (by decide) (by decide)
  have hRes1 : (pairFracMod (16843 ^ 3) 16843 14 0 8421).1 = 1917721747240 :=
    pairFracMod_16843_fst
  generalize pairFracMod (16843 ^ 3) 16843 14 0 8421 = res at hDenCop hSpec hRes1
  have hSumAlign :
      (∑ j ∈ Finset.range 8421,
        ((((0 + j + 1) * (16843 - 1 - (0 + j)) : ℕ) : ZMod (16843 ^ 3)))⁻¹) =
        Rat.zmodOf (16843 ^ 3) S := by
    rw [hZmodS 3]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact congrArg (fun n : ℕ ↦ ((n : ZMod (16843 ^ 3)))⁻¹)
      (congrArg₂ (· * ·) (by omega) (by omega) : (0 + j + 1) * (16843 - 1 - (0 + j)) = d j)
  rw [hSumAlign] at hSpec
  have hValLt3 : padicValRat 16843 S < 3 := by
    have hRes1Ne : (res.1 : ZMod (16843 ^ 3)) ≠ 0 := by
      rw [hRes1, Ne, ZMod.natCast_eq_zero_iff]; decide
    have hZ3Ne : Rat.zmodOf (16843 ^ 3) S ≠ 0 := fun h0 ↦
      hRes1Ne (by rw [← hSpec, h0, mul_zero])
    have hNotMod3 : ¬ Rat.QModEq (16843 ^ 3) S 0 := by
      rw [Rat.qModEq_iff_zmodOf_eq (hIntPow 3) (Rat.isModIntegral_zero _),
        show Rat.zmodOf (16843 ^ 3) 0 = 0 by simp [Rat.zmodOf_def]]
      exact hZ3Ne
    have hIff3 :=
      (Rat.qModEq_prime_pow_iff_padicValRat (p := 16843) (m := 3) (by decide) (x := S) (y := 0)).not
    rw [sub_zero, not_or] at hIff3
    have hNotGe3 : ¬ (3 : ℤ) ≤ padicValRat 16843 S := (hIff3.mp hNotMod3).2
    omega
  have hValGe2 : (2 : ℤ) ≤ padicValRat 16843 S := by
    let proj := ZMod.castHom (show 16843 ^ 2 ∣ 16843 ^ 3 from ⟨16843, by ring⟩) (ZMod (16843 ^ 2))
    have hProj := congrArg proj hSpec
    have hProjRhs : proj (res.1 : ZMod (16843 ^ 3)) = 0 := by
      rw [map_natCast, hRes1, ZMod.natCast_eq_zero_iff]; decide
    have hProjSum : proj (Rat.zmodOf (16843 ^ 3) S) = Rat.zmodOf (16843 ^ 2) S := by
      rw [hZmodS 3, hZmodS 2, map_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hMapInv := congrArg proj
        (natCast_inv_mul_self_zmod (Nat.Coprime.pow_right 3 (hdCop i hi)))
      rw [map_mul, map_natCast, map_one] at hMapInv
      rw [zmod_inv_cancel_left (natCast_inv_mul_self_zmod (Nat.Coprime.pow_right 2 (hdCop i hi)))
        hMapInv, mul_one]
    rw [map_mul, map_natCast, hProjSum, hProjRhs] at hProj
    have hZ2Zero : Rat.zmodOf (16843 ^ 2) S = 0 := by
      rw [zmod_inv_cancel_left (natCast_inv_mul_self_zmod (Nat.Coprime.pow_right 2 hDenCop)) hProj,
        mul_zero]
    have hMod2 : Rat.QModEq (16843 ^ 2) S 0 := by
      rw [Rat.qModEq_iff_zmodOf_eq (hIntPow 2) (Rat.isModIntegral_zero _),
        show Rat.zmodOf (16843 ^ 2) 0 = 0 by simp [Rat.zmodOf_def]]
      exact hZ2Zero
    have hIff2 :=
      (Rat.qModEq_prime_pow_iff_padicValRat (p := 16843) (m := 2) (by decide) (x := S) (y := 0)).mp
        hMod2
    rw [sub_zero] at hIff2
    exact hIff2.resolve_left hSNe
  have hValS : padicValRat 16843 S = 2 := by omega
  have hCast16843 : (16843 : ℚ) = ((16843 : ℕ) : ℚ) := by norm_num
  rw [hHarmEq, padicValRat.mul (by norm_num) hSNe, hCast16843, padicValRat.self (by norm_num),
    hValS]
  norm_num

/-- The prime $p = 16843$ is a Wolstenholme prime. -/
theorem isWolstenholmePrime_16843 : IsWolstenholmePrime 16843 :=
  (isWolstenholmePrime_iff_three_le_padicValRat_harmonic prime_16843).mpr
    (by rw [padicValRat_16843_harmonic_16842])

/-- Joint benchmark verification that $(p, n) = (16843, 16842)$ satisfies the Wolstenholme-prime
valuation-$3$ hypotheses of Section 1 (line 136). -/
theorem wolstenholme_16843_16842_satisfies_hypotheses :
    IsWolstenholmePrime 16843 ∧ ¬ 16843 ∣ 16842 ∧ padicValRat 16843 (harmonic 16842) = 3 :=
  ⟨isWolstenholmePrime_16843, by decide, padicValRat_16843_harmonic_16842⟩

end Papers.arxiv_2303_15010
