module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Jakhar, Sumandeep Kaur, Surender
   Kumar, "On common index divisor of the number fields defined by $x^7+ax+b$",
   arXiv:2301.00365, https://arxiv.org/abs/2301.00365. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.NumberField.Basic
public import Papers.arxiv_2301_00365.Defs
public import TauCeti.NumberTheory.NumberField.Index.CommonIndexDivisor
public import TauCeti.NumberTheory.NumberField.Monogenic

import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Papers.arxiv_2301_00365.NonMonogenicTwo

/-!
# Corollaries 2, 3, and 4 for $x^7 + ax + b$

This module proves Corollaries 2, 3, and 4 of arXiv:2301.00365 for degree-$7$ number fields
$K = \mathbb{Q}(\theta)$ defined by an irreducible septic trinomial
$f(x) = x^7 + ax + b \in \mathbb{Z}[x]$, under standard Lean axioms.

## Main results

* `isCommonIndexDivisor_two_of_thirtytwo_dvd` and `corollary_2` — if $32 \mid (a + 4)$ and
  $32 \mid b$, then $2 \mid i(K)$ and $K$ is not monogenic.
* `isCommonIndexDivisor_two_of_onetwentyeight_dvd` and `corollary_3` — if $128 \mid (a + 16)$
  and $128 \mid b$, then $2 \mid i(K)$ and $K$ is not monogenic.
* `isCommonIndexDivisor_three_of_mod_nine` and `corollary_4` — if $a \equiv 5 \pmod{9}$ and
  $b \equiv 3 \text{ or } 6 \pmod{9}$, then $3 \mid i(K)$ and $K$ is not monogenic.
-/

public section

namespace Papers.arxiv_2301_00365

open Polynomial
open scoped NumberField

private theorem span_prime_isMaximal (p : ℕ) [Fact p.Prime] :
    (Ideal.span {(p : ℤ)}).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible
    (Int.prime_iff_natAbs_prime.mpr (by simpa using (Fact.out : p.Prime))).irreducible

private theorem padicValInt_neg (p : ℕ) (n : ℤ) : padicValInt p (-n) = padicValInt p n := by
  simp [padicValInt]

private theorem padicValInt_two : padicValInt 2 2 = 1 := by
  simp [padicValInt]

/-! ### Section 3: Corollaries 2 and 3 ($32 \mid (a + 4), b$ and $128 \mid (a + 16), b$) -/

section Corollaries2And3

variable {K : Type*} [Field K] [NumberField K]

private noncomputable def cor23AuxPoly (u t : ℤ) : ℤ[X] :=
  X ^ 7 +
    (C (24 * u - 3) * X ^ 6 + C (240 * u ^ 2 - 54 * u + 3) * X ^ 5 +
      C (1280 * u ^ 3 - 384 * u ^ 2 + 36 * u - 1) * X ^ 4 +
      C (3840 * u ^ 4 - 1344 * u ^ 3 + 156 * u ^ 2 - 6 * u + 56 * t) * X ^ 3 +
      C (6144 * u ^ 5 - 2304 * u ^ 4 + 288 * u ^ 3 - 12 * u ^ 2 + 480 * u * t - 4 * t) * X ^ 2 +
      C (4096 * u ^ 6 - 1536 * u ^ 5 + 192 * u ^ 4 - 8 * u ^ 3 + 1152 * u ^ 2 * t -
        48 * u * t + 2 * t) * X +
      C (512 * u ^ 3 * t - 128 * t ^ 2))

private theorem cor23AuxPoly_monic (u t : ℤ) : (cor23AuxPoly u t).Monic :=
  monic_X_pow_add (by compute_degree!)

private theorem cor23AuxPoly_natDegree (u t : ℤ) : (cor23AuxPoly u t).natDegree = 7 := by
  unfold cor23AuxPoly; compute_degree!

private theorem cor23AuxPoly_coeff_zero (u t : ℤ) :
    (cor23AuxPoly u t).coeff 0 = 512 * u ^ 3 * t - 128 * t ^ 2 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]; unfold cor23AuxPoly; simp

private theorem cor23AuxPoly_eval_one_even (u t : ℤ) : (2 : ℤ) ∣ (cor23AuxPoly u t).eval 1 := by
  unfold cor23AuxPoly
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, one_pow, mul_one]
  refine ⟨12 * u + 120 * u ^ 2 - 27 * u + 640 * u ^ 3 - 192 * u ^ 2 + 18 * u +
    1920 * u ^ 4 - 672 * u ^ 3 + 78 * u ^ 2 - 3 * u + 28 * t +
    3072 * u ^ 5 - 1152 * u ^ 4 + 144 * u ^ 3 - 6 * u ^ 2 + 240 * u * t - 2 * t +
    2048 * u ^ 6 - 768 * u ^ 5 + 96 * u ^ 4 - 4 * u ^ 3 + 576 * u ^ 2 * t -
    24 * u * t + t + 256 * u ^ 3 * t - 64 * t ^ 2, ?_⟩
  ring

private theorem cor23AuxPoly_aeval_zero {u t : ℤ} {y β : K}
    (hy1 : y ^ 2 + y - 2 * β = 0)
    (hy2 : y * (y ^ 2 - 1 + 8 * (u : K)) ^ 3 + 128 * (t : K) = 0) :
    Polynomial.aeval β (cor23AuxPoly u t) = 0 := by
  unfold cor23AuxPoly
  simp only [Polynomial.aeval_def, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X]
  simp only [eq_intCast]
  push_cast
  set U : K := (u : K)
  set T : K := (t : K)
  let A : K := 2 * (4 * β ^ 3 + 48 * β ^ 2 * U + 6 * β ^ 2 + 192 * β * U ^ 2 +
    24 * β * U - β + 256 * U ^ 3)
  let C0 : K := 2 * (-12 * β ^ 3 - 96 * β ^ 2 * U + 4 * β ^ 2 - 192 * β * U ^ 2 +
    24 * β * U - β + 64 * T)
  have hlin : A * y + C0 = 0 := by
    dsimp only [A, C0]
    linear_combination hy2 -
      (-12 * β ^ 2 - 96 * β * U + 4 * β - 192 * U ^ 2 + 24 * U + y ^ 5 - y ^ 4 +
        y ^ 3 * (2 * β + 24 * U - 2) + y ^ 2 * (-4 * β - 24 * U + 2) +
        y * (4 * β ^ 2 + 48 * β * U + 192 * U ^ 2 - 24 * U + 1) - 1) * hy1
  have helim : C0 ^ 2 - A * C0 - 2 * β * A ^ 2 = 0 := by
    linear_combination (C0 - A * y - A) * hlin + A ^ 2 * hy1
  have h128 : (-128 : K) *
      (β ^ 7 + ((24 * U - 3) * β ^ 6 + (240 * U ^ 2 - 54 * U + 3) * β ^ 5 +
        (1280 * U ^ 3 - 384 * U ^ 2 + 36 * U - 1) * β ^ 4 +
        (3840 * U ^ 4 - 1344 * U ^ 3 + 156 * U ^ 2 - 6 * U + 56 * T) * β ^ 3 +
        (6144 * U ^ 5 - 2304 * U ^ 4 + 288 * U ^ 3 - 12 * U ^ 2 + 480 * U * T - 4 * T) * β ^ 2 +
        (4096 * U ^ 6 - 1536 * U ^ 5 + 192 * U ^ 4 - 8 * U ^ 3 + 1152 * U ^ 2 * T -
          48 * U * T + 2 * T) * β +
        (512 * U ^ 3 * T - 128 * T ^ 2))) = 0 := by
    dsimp only [A, C0] at helim; linear_combination helim
  exact (mul_eq_zero.mp h128).resolve_left (by norm_num)

private theorem cor23_extract_Q0 {a b u v : ℤ}
    {θ : TauCeti.NumberField.IntegralPrimitiveElement K}
    (hmin : minpoly ℤ θ.1 = trinomial a b) {r : ℕ} (hr : r = 1 ∨ r = 2)
    (ha_eq : a = -((2 : ℤ) ^ (2 * r)) + (2 : ℤ) ^ (2 * r + 3) * u)
    (hv : b = (2 : ℤ) ^ (2 * r + 3) * v) :
    ∃ Q₀ ∈ (Ideal.span {((2 : ℕ) : ℤ)}).primesOver (𝓞 K),
      Q₀.ramificationIdx ℤ = 1 ∧ Q₀.inertiaDeg ℤ = 1 ∧
      primeVal Q₀ θ.1 = padicValInt 2 b - 2 * r ∧
      (∀ Q ∈ (Ideal.span {((2 : ℕ) : ℤ)}).primesOver (𝓞 K), Q ≠ Q₀ → 3 ≤ Q.ramificationIdx ℤ) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : (Ideal.span {((2 : ℕ) : ℤ)}).IsMaximal := span_prime_isMaximal 2
  have hθ_eq : θ.1 ^ 7 + (a : 𝓞 K) * θ.1 + (b : 𝓞 K) = 0 := theta_eq_zero hmin
  have hθ_ne : θ.1 ≠ 0 := theta_ne_zero hmin
  have hb_ne : b ≠ 0 := b_ne_zero_of_minpoly hmin
  have hv_ne : v ≠ 0 := fun h0 ↦ hb_ne (by rw [hv, h0, mul_zero])
  have ha_fac : a = (2 : ℤ) ^ (2 * r) * (8 * u - 1) := by rw [ha_eq, pow_add]; ring
  have ha_ne : a ≠ 0 := by rw [ha_fac]; exact mul_ne_zero (by positivity) (by omega)
  have hva : padicValInt 2 a = 2 * r := by
    refine padicValInt_eq_of_dvd_not_dvd ⟨8 * u - 1, ha_fac⟩ ?_
    rintro ⟨m, hm⟩
    rw [ha_fac, pow_succ] at hm; push_cast at hm
    have := mul_left_cancel₀ (by positivity : (2 : ℤ) ^ (2 * r) ≠ 0)
      (by linarith : (2 : ℤ) ^ (2 * r) * (8 * u - 1) = (2 : ℤ) ^ (2 * r) * (2 * m))
    omega
  have hvb_ge : 2 * r + 3 ≤ padicValInt 2 b := by
    rw [hv, padicValInt.mul (by positivity) hv_ne, padicValInt_pow (by norm_num) (2 * r + 3),
      padicValInt_two, mul_one]; omega
  set P2 := ((Ideal.span {((2 : ℕ) : ℤ)}).primesOver (𝓞 K)).toFinset
  have hdich : ∀ Q ∈ P2, 3 * primeVal Q θ.1 = r * Q.ramificationIdx ℤ ∨
      primeVal Q θ.1 = (padicValInt 2 b - 2 * r) * Q.ramificationIdx ℤ := by
    intro Q hQP
    have hQover := Set.mem_toFinset.mp hQP
    have : Q.IsPrime := hQover.1
    have : Q.LiesOver (Ideal.span {((2 : ℕ) : ℤ)}) := hQover.2
    have hQne := primeOver_ne_bot hQover
    set e := Q.ramificationIdx ℤ
    have he_pos : 0 < e := ramificationIdx_pos_of_primeOver hQover
    have hv1 : primeVal Q (θ.1 ^ 7) = 7 * primeVal Q θ.1 := primeVal_pow hθ_ne 7
    have hv2 : primeVal Q ((a : 𝓞 K) * θ.1) = 2 * r * e + primeVal Q θ.1 := by
      rw [primeVal_mul (Int.cast_ne_zero.mpr ha_ne) hθ_ne,
        primeVal_intCast (p := 2) ha_ne, hva]
    have hv3 : primeVal Q (b : 𝓞 K) = padicValInt 2 b * e := primeVal_intCast (p := 2) hb_ne
    have h3 := primeVal_three_sum_zero hQne (pow_ne_zero 7 hθ_ne)
      (mul_ne_zero (Int.cast_ne_zero.mpr ha_ne) hθ_ne) (Int.cast_ne_zero.mpr hb_ne) hθ_eq
    rw [hv1, hv2, hv3] at h3
    rcases h3 with ⟨h12, _⟩ | ⟨h23, _⟩ | ⟨h13, hle⟩
    · exact Or.inl (by rcases hr with rfl | rfl <;> omega)
    · refine Or.inr ?_
      have hsub : padicValInt 2 b = (padicValInt 2 b - 2 * r) + 2 * r := by omega
      rw [hsub, add_mul] at h23; omega
    · exfalso; rcases hr with rfl | rfl <;> nlinarith only [h13, hle, hvb_ge, he_pos]
  let SI := P2.filter fun Q ↦ 3 * primeVal Q θ.1 = r * Q.ramificationIdx ℤ
  let SII := P2.filter fun Q ↦ primeVal Q θ.1 = (padicValInt 2 b - 2 * r) * Q.ramificationIdx ℤ
  have hdisj : Disjoint SI SII := by
    rw [Finset.disjoint_left]
    intro Q hQI hQII
    have he := ramificationIdx_pos_of_primeOver
      (Set.mem_toFinset.mp (Finset.mem_of_mem_filter Q hQI))
    have h1 := (Finset.mem_filter.mp hQI).2
    have h2 := (Finset.mem_filter.mp hQII).2
    have hsub : (padicValInt 2 b - 2 * r) + 2 * r = padicValInt 2 b := by omega
    rcases hr with rfl | rfl <;> nlinarith only [h1, h2, he, hvb_ge, hsub]
  have hunion : SI ∪ SII = P2 := by
    ext Q; simp only [Finset.mem_union, Finset.mem_filter, SI, SII]
    exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦ (hdich Q h).elim (fun h1 ↦ Or.inl ⟨h, h1⟩)
      (fun h2 ↦ Or.inr ⟨h, h2⟩)⟩
  set sumI := ∑ Q ∈ SI, Q.ramificationIdx ℤ * Q.inertiaDeg ℤ
  set sumII := ∑ Q ∈ SII, Q.ramificationIdx ℤ * Q.inertiaDeg ℤ
  have hsum7 : sumI + sumII = 7 := by
    have h : ∑ Q ∈ P2, Q.ramificationIdx ℤ * Q.inertiaDeg ℤ = 7 := by
      convert sum_ramification_inertia_eq_seven 2 hmin
    rw [← hunion, Finset.sum_union hdisj] at h; exact h
  have hnorm3 : 3 * padicValInt 2 b = r * sumI + 3 * (padicValInt 2 b - 2 * r) * sumII := by
    have hnorm : padicValInt 2 b = ∑ Q ∈ P2, Q.inertiaDeg ℤ * primeVal Q θ.1 := by
      have h := padicValInt_norm_eq_sum (p := 2) hθ_ne
      rw [norm_theta hmin, padicValInt_neg] at h
      convert h
    have h3 : 3 * padicValInt 2 b = ∑ Q ∈ P2, Q.inertiaDeg ℤ * (3 * primeVal Q θ.1) := by
      rw [hnorm, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [← hunion, Finset.sum_union hdisj] at h3
    have hI : ∑ Q ∈ SI, Q.inertiaDeg ℤ * (3 * primeVal Q θ.1) = r * sumI := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun Q hQ ↦ by rw [(Finset.mem_filter.mp hQ).2]; ring
    have hII : ∑ Q ∈ SII, Q.inertiaDeg ℤ * (3 * primeVal Q θ.1) =
        3 * (padicValInt 2 b - 2 * r) * sumII := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun Q hQ ↦ by rw [(Finset.mem_filter.mp hQ).2]; ring
    rw [hI, hII] at h3; exact h3
  have hsumII_eq : sumII = 1 := by
    have hsub : (padicValInt 2 b - 2 * r) + 2 * r = padicValInt 2 b := by omega
    rcases hr with rfl | rfl <;> nlinarith only [hsum7, hnorm3, hvb_ge, hsub]
  obtain ⟨Q₀, hQ₀_SII, hQ₀_ef, hQ₀_uniq⟩ := exists_unique_of_sum_eq_one
    (fun Q hQ ↦ by
      have hQover := Set.mem_toFinset.mp (Finset.mem_of_mem_filter Q hQ)
      exact Nat.mul_pos (ramificationIdx_pos_of_primeOver hQover)
        (inertiaDeg_pos_of_primeOver hQover))
    hsumII_eq
  have hQ₀_over := Set.mem_toFinset.mp (Finset.mem_of_mem_filter Q₀ hQ₀_SII)
  have he_pos := ramificationIdx_pos_of_primeOver hQ₀_over
  have hf_pos := inertiaDeg_pos_of_primeOver hQ₀_over
  have he_Q₀ : Q₀.ramificationIdx ℤ = 1 := by nlinarith only [hQ₀_ef, he_pos, hf_pos]
  have hf_Q₀ : Q₀.inertiaDeg ℤ = 1 := by nlinarith only [hQ₀_ef, he_pos, hf_pos]
  refine ⟨Q₀, hQ₀_over, he_Q₀, hf_Q₀, ?_, ?_⟩
  · have h := (Finset.mem_filter.mp hQ₀_SII).2; rwa [he_Q₀, mul_one] at h
  · intro Q hQover hne
    have hQP : Q ∈ P2 := Set.mem_toFinset.mpr hQover
    rcases hdich Q hQP with h1 | h2
    · have hpos := ramificationIdx_pos_of_primeOver hQover
      rcases hr with rfl | rfl <;> omega
    · exact absurd (hQ₀_uniq Q (Finset.mem_filter.mpr ⟨hQP, h2⟩)) hne

/-- Unified proof of Corollaries 2 ($r = 1$) and 3 ($r = 2$): if $2^{2r+3} \mid (a + 2^{2r})$ and
$2^{2r+3} \mid b$, then $2$ is a common index divisor of $K = \mathbb{Q}(\theta)$. -/
private theorem isCommonIndexDivisor_two_of_pow_dvd
    {a b : ℤ} {θ : TauCeti.NumberField.IntegralPrimitiveElement K}
    (hmin : minpoly ℤ θ.1 = trinomial a b) {r : ℕ} (hr : r = 1 ∨ r = 2)
    (ha : (2 : ℤ) ^ (2 * r + 3) ∣ a + (2 : ℤ) ^ (2 * r))
    (hb : (2 : ℤ) ^ (2 * r + 3) ∣ b) :
    TauCeti.NumberField.IsCommonIndexDivisor 2 K := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : (Ideal.span {((2 : ℕ) : ℤ)}).IsMaximal := span_prime_isMaximal 2
  have hK : Module.finrank ℚ K = 7 := finrank_eq_seven hmin
  have hθ_eq : θ.1 ^ 7 + (a : 𝓞 K) * θ.1 + (b : 𝓞 K) = 0 := theta_eq_zero hmin
  have hθ_ne : θ.1 ≠ 0 := theta_ne_zero hmin
  have hb_ne : b ≠ 0 := b_ne_zero_of_minpoly hmin
  obtain ⟨u, hu⟩ := ha
  have ha_eq : a = -((2 : ℤ) ^ (2 * r)) + (2 : ℤ) ^ (2 * r + 3) * u := by linarith
  obtain ⟨v, hv⟩ := hb
  have hv_ne : v ≠ 0 := fun h0 ↦ hb_ne (by rw [hv, h0, mul_zero])
  have hvb_eq : padicValInt 2 b = (2 * r + 3) + padicValInt 2 v := by
    rw [hv, padicValInt.mul (by positivity) hv_ne, padicValInt_pow (by norm_num) (2 * r + 3),
      padicValInt_two, mul_one]
  obtain ⟨Q₀, hQ₀_over, he_Q₀, hf_Q₀, hvθ_Q₀, hTypeI⟩ := cor23_extract_Q0 hmin hr ha_eq hv
  set P2 := ((Ideal.span {((2 : ℕ) : ℤ)}).primesOver (𝓞 K)).toFinset
  let t : ℤ := (2 : ℤ) ^ (2 - r) * v ^ 3
  let yK : K := (θ.1 : K) ^ 3 / (2 : K) ^ r
  let βK : K := yK * (yK + 1) / 2
  have hy1 : yK ^ 2 + yK - 2 * βK = 0 := by dsimp only [βK]; ring
  have hy2 : yK * (yK ^ 2 - 1 + 8 * (u : K)) ^ 3 + 128 * (t : K) = 0 := by
    have hθK : (θ.1 : K) ^ 7 + (a : K) * (θ.1 : K) + (b : K) = 0 := by
      have h := congrArg (algebraMap (𝓞 K) K) hθ_eq
      simp only [map_add, map_mul, map_pow, map_intCast, map_zero] at h; exact h
    have hmul : (θ.1 : K) * ((θ.1 : K) ^ 6 + (a : K)) = -(b : K) := by linear_combination hθK
    have hcube : (θ.1 : K) ^ 3 * ((θ.1 : K) ^ 6 + (a : K)) ^ 3 = (-(b : K)) ^ 3 := by
      calc (θ.1 : K) ^ 3 * ((θ.1 : K) ^ 6 + (a : K)) ^ 3
          = ((θ.1 : K) * ((θ.1 : K) ^ 6 + (a : K))) ^ 3 := by ring
        _ = (-(b : K)) ^ 3 := by rw [hmul]
    rw [ha_eq, hv] at hcube; dsimp only [yK, t]
    rcases hr with rfl | rfl
    · push_cast at hcube ⊢; linear_combination (1 / 128 : K) * hcube
    · push_cast at hcube ⊢; linear_combination (1 / 16384 : K) * hcube
  have hβK_root : Polynomial.aeval βK (cor23AuxPoly u t) = 0 := cor23AuxPoly_aeval_zero hy1 hy2
  let β : 𝓞 K := ⟨βK, cor23AuxPoly u t, cor23AuxPoly_monic u t,
    by rw [← Polynomial.aeval_def]; exact hβK_root⟩
  have hdβ : ((2 : ℤ) ^ (2 * r + 1) : 𝓞 K) * β = θ.1 ^ 3 * (θ.1 ^ 3 + ((2 : ℤ) ^ r : 𝓞 K)) := by
    apply Subtype.ext
    change ((2 : ℤ) ^ (2 * r + 1) : K) * βK = (θ.1 : K) ^ 3 * ((θ.1 : K) ^ 3 + ((2 : ℤ) ^ r : K))
    dsimp only [βK, yK]
    rcases hr with rfl | rfl <;> (push_cast; ring)
  have hβ_not_int : β ∉ Set.range (algebraMap ℤ (𝓞 K)) := by
    rintro ⟨m, hm⟩
    let Qp : ℤ[X] := X ^ 6 + C ((2 : ℤ) ^ r) * X ^ 3 - C ((2 : ℤ) ^ (2 * r + 1) * m)
    have hroot : Polynomial.aeval θ.1 Qp = 0 := by
      dsimp only [Qp]
      simp only [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_add,
        Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X]
      simp only [eq_intCast]
      have hdm : ((2 : ℤ) ^ (2 * r + 1) : 𝓞 K) * β = (((2 : ℤ) ^ (2 * r + 1) * m : ℤ) : 𝓞 K) := by
        rw [← hm]; simp
      push_cast at hdm ⊢; linear_combination hdm - hdβ
    have hdeg : Qp.natDegree = 6 := by dsimp only [Qp]; compute_degree!
    have hne : Qp ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hdeg; omega
    exact aeval_ne_zero_of_natDegree_lt_seven hmin hne (by omega) hroot
  have hβ_root : Polynomial.aeval β (cor23AuxPoly u t) = 0 := Subtype.ext (by
    change algebraMap (𝓞 K) K (Polynomial.aeval β (cor23AuxPoly u t)) = 0
    rw [← Polynomial.aeval_algebraMap_apply]; exact hβK_root)
  have hβ_ne : β ≠ 0 := fun h0 ↦ hβ_not_int ⟨0, by simp [h0]⟩
  have hβ_sub1_ne : β - 1 ≠ 0 := fun h0 ↦
    hβ_not_int ⟨1, by simpa using (sub_eq_zero.mp h0).symm⟩
  have : Q₀.IsPrime := hQ₀_over.1
  have : Q₀.LiesOver (Ideal.span {((2 : ℕ) : ℤ)}) := hQ₀_over.2
  have hQ₀_ne := primeOver_ne_bot hQ₀_over
  have hv_θ3 : primeVal Q₀ (θ.1 ^ 3) = 3 * (padicValInt 2 b - 2 * r) := by
    rw [primeVal_pow hθ_ne 3, hvθ_Q₀]
  have hv_2r : primeVal Q₀ (((2 : ℤ) ^ r : ℤ) : 𝓞 K) = r := by
    rw [primeVal_intCast (p := 2) (by positivity : (2 : ℤ) ^ r ≠ 0),
      padicValInt_pow (by norm_num) r, padicValInt_two, mul_one, he_Q₀, mul_one]
  have hθ3_add := primeVal_add_eq_left hQ₀_ne
    (Int.cast_ne_zero.mpr (by positivity : (2 : ℤ) ^ r ≠ 0)) (pow_ne_zero 3 hθ_ne) (by
      rw [hv_2r, hv_θ3]; rcases hr with rfl | rfl <;> omega)
  have hv_β_Q₀ : primeVal Q₀ β = 3 * padicValInt 2 b - 7 * r - 1 := by
    have hval := congrArg (primeVal Q₀) hdβ
    have hcast_d : ((2 : ℤ) ^ (2 * r + 1) : 𝓞 K) = (((2 : ℤ) ^ (2 * r + 1) : ℤ) : 𝓞 K) := by
      push_cast; rfl
    have hcast_r : ((2 : ℤ) ^ r : 𝓞 K) = (((2 : ℤ) ^ r : ℤ) : 𝓞 K) := by push_cast; rfl
    rw [hcast_d, hcast_r] at hval
    rw [primeVal_mul (Int.cast_ne_zero.mpr (by positivity)) hβ_ne,
      primeVal_mul (pow_ne_zero 3 hθ_ne) (by rw [add_comm]; exact hθ3_add.1),
      primeVal_intCast (p := 2) (by positivity : (2 : ℤ) ^ (2 * r + 1) ≠ 0),
      padicValInt_pow (by norm_num) (2 * r + 1), padicValInt_two, mul_one, he_Q₀, mul_one,
      hv_θ3, add_comm (θ.1 ^ 3), hθ3_add.2, hv_2r] at hval
    rcases hr with rfl | rfl <;> omega
  have hβ_Q₀ : β ∈ Q₀ := (primeVal_pos_iff hQ₀_ne hβ_ne).mp (by rcases hr with rfl | rfl <;> omega)
  have hβ_norm : Algebra.norm ℤ β = (2 : ℤ) ^ (9 - r) * v ^ 3 * (t - 4 * u ^ 3) := by
    have hn := norm_eq_neg_coeff_zero_of_aeval_eq_zero hK (cor23AuxPoly_monic u t)
      (cor23AuxPoly_natDegree u t) hβ_root hβ_not_int
    rw [cor23AuxPoly_coeff_zero] at hn; dsimp only [t] at hn ⊢
    rcases hr with rfl | rfl <;> linear_combination hn
  have hβ_norm_ne : Algebra.norm ℤ β ≠ 0 := fun h0 ↦
    hβ_ne ((Algebra.norm_eq_zero_iff (R := ℤ) (S := 𝓞 K)).mp h0)
  have hfac_ne : t - 4 * u ^ 3 ≠ 0 := fun h0 ↦
    hβ_norm_ne (by rw [hβ_norm, h0, mul_zero])
  have hβ_norm_gt : Q₀.inertiaDeg ℤ * primeVal Q₀ β < padicValInt 2 (Algebra.norm ℤ β) := by
    have hval_n : (9 - r) + 3 * padicValInt 2 v ≤ padicValInt 2 (Algebra.norm ℤ β) := by
      rw [hβ_norm,
        padicValInt.mul (mul_ne_zero (by positivity) (pow_ne_zero 3 hv_ne)) hfac_ne,
        padicValInt.mul (by positivity) (pow_ne_zero 3 hv_ne),
        padicValInt_pow (by norm_num) (9 - r), padicValInt_two, mul_one,
        padicValInt_pow hv_ne 3]
      omega
    rw [hf_Q₀, one_mul, hv_β_Q₀]; rcases hr with rfl | rfl <;> omega
  obtain ⟨Q₁, hQ₁_over, hβ1_Q₁⟩ := exists_primeOver_mem_of_dvd_norm (p := 2) hβ_sub1_ne (by
    rw [norm_sub_one_eq_neg_eval_one hK (cor23AuxPoly_monic u t) (cor23AuxPoly_natDegree u t)
      hβ_root hβ_not_int]
    exact dvd_neg.mpr (cor23AuxPoly_eval_one_even u t))
  have hQ₁_ne_Q₀ : Q₁ ≠ Q₀ := fun heq ↦ not_one_mem_prime hQ₀_over.1 (by
    rw [show (1 : 𝓞 K) = β - (β - 1) by ring]; exact Q₀.sub_mem hβ_Q₀ (heq ▸ hβ1_Q₁))
  have hQ₀_P2 : Q₀ ∈ P2 := Set.mem_toFinset.mpr hQ₀_over
  have hsum_β : padicValInt 2 (Algebra.norm ℤ β) = ∑ Q ∈ P2, Q.inertiaDeg ℤ * primeVal Q β := by
    convert padicValInt_norm_eq_sum (p := 2) hβ_ne
  rw [hsum_β] at hβ_norm_gt
  have hsplit := Finset.sum_erase_add P2 (fun Q ↦ Q.inertiaDeg ℤ * primeVal Q β) hQ₀_P2
  obtain ⟨Q₂, hQ₂_mem, hQ₂_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega :
    ∑ Q ∈ P2.erase Q₀, Q.inertiaDeg ℤ * primeVal Q β ≠ 0)
  have hQ₂_ne_Q₀ : Q₂ ≠ Q₀ := (Finset.mem_erase.mp hQ₂_mem).1
  have hQ₂_over := Set.mem_toFinset.mp (Finset.mem_erase.mp hQ₂_mem).2
  have : Q₂.IsPrime := hQ₂_over.1
  have hβ_Q₂ : β ∈ Q₂ :=
    (primeVal_pos_iff (primeOver_ne_bot hQ₂_over) hβ_ne).mp
      (Nat.pos_of_ne_zero (right_ne_zero_of_mul hQ₂_pos))
  have hQ₁_ne_Q₂ : Q₁ ≠ Q₂ := fun heq ↦ not_one_mem_prime hQ₂_over.1 (by
    rw [show (1 : 𝓞 K) = β - (β - 1) by ring]; exact Q₂.sub_mem hβ_Q₂ (heq ▸ hβ1_Q₁))
  have he1 : 3 ≤ Q₁.ramificationIdx ℤ := hTypeI Q₁ hQ₁_over hQ₁_ne_Q₀
  have he2 : 3 ≤ Q₂.ramificationIdx ℤ := hTypeI Q₂ hQ₂_over hQ₂_ne_Q₀
  have hf1_pos := inertiaDeg_pos_of_primeOver hQ₁_over
  have hf2_pos := inertiaDeg_pos_of_primeOver hQ₂_over
  let T : Finset (Ideal (𝓞 K)) := {Q₀, Q₁, Q₂}
  have hT_sub : T ⊆ P2 := by
    intro Q hQ; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hQ
    rcases hQ with rfl | rfl | rfl
    · exact hQ₀_P2
    · exact Set.mem_toFinset.mpr hQ₁_over
    · exact Set.mem_toFinset.mpr hQ₂_over
  have hle7 : ∑ Q ∈ T, Q.ramificationIdx ℤ * Q.inertiaDeg ℤ ≤ 7 := by
    have h7 : ∑ Q ∈ P2, Q.ramificationIdx ℤ * Q.inertiaDeg ℤ = 7 := by
      convert sum_ramification_inertia_eq_seven 2 hmin
    rw [← h7]; exact Finset.sum_le_sum_of_subset hT_sub
  have hT_sum : ∑ Q ∈ T, Q.ramificationIdx ℤ * Q.inertiaDeg ℤ =
      Q₀.ramificationIdx ℤ * Q₀.inertiaDeg ℤ +
      Q₁.ramificationIdx ℤ * Q₁.inertiaDeg ℤ +
      Q₂.ramificationIdx ℤ * Q₂.inertiaDeg ℤ := by
    simp [T, hQ₁_ne_Q₀.symm, hQ₂_ne_Q₀.symm, hQ₁_ne_Q₂, add_assoc]
  rw [hT_sum, he_Q₀, hf_Q₀, one_mul] at hle7
  exact isCommonIndexDivisor_two_of_three_primes hQ₀_over hQ₁_over hQ₂_over
    hf_Q₀ (by nlinarith only [hle7, he1, he2, hf1_pos, hf2_pos])
    (by nlinarith only [hle7, he1, he2, hf1_pos, hf2_pos])
    hQ₁_ne_Q₀.symm hQ₂_ne_Q₀.symm hQ₁_ne_Q₂

/-- If $32 \mid (a + 4)$ and $32 \mid b$, then $2$ is a common index divisor of
$K = \mathbb{Q}(\theta)$ where $\mathrm{minpoly}_{\mathbb{Z}}(\theta) = x^7 + ax + b$. -/
theorem isCommonIndexDivisor_two_of_thirtytwo_dvd
    {a b : ℤ} {θ : TauCeti.NumberField.IntegralPrimitiveElement K}
    (hmin : minpoly ℤ θ.1 = trinomial a b) (ha : (32 : ℤ) ∣ a + 4) (hb : (32 : ℤ) ∣ b) :
    TauCeti.NumberField.IsCommonIndexDivisor 2 K :=
  isCommonIndexDivisor_two_of_pow_dvd hmin (r := 1) (Or.inl rfl) (by simpa using ha)
    (by simpa using hb)

/-- Corollary 2 ($32 \mid (a + 4)$ and $32 \mid b$): the degree-$7$ number field defined by
$x^7 + ax + b$ is not monogenic. -/
theorem corollary_2
    {a b : ℤ} {θ : TauCeti.NumberField.IntegralPrimitiveElement K}
    (hmin : minpoly ℤ θ.1 = trinomial a b) (ha : (32 : ℤ) ∣ a + 4) (hb : (32 : ℤ) ∣ b) :
    ¬ TauCeti.NumberField.IsMonogenic K :=
  (isCommonIndexDivisor_two_of_thirtytwo_dvd hmin ha hb).not_isMonogenic (by decide)

/-- If $128 \mid (a + 16)$ and $128 \mid b$, then $2$ is a common index divisor of
$K = \mathbb{Q}(\theta)$ where $\mathrm{minpoly}_{\mathbb{Z}}(\theta) = x^7 + ax + b$. -/
theorem isCommonIndexDivisor_two_of_onetwentyeight_dvd
    {a b : ℤ} {θ : TauCeti.NumberField.IntegralPrimitiveElement K}
    (hmin : minpoly ℤ θ.1 = trinomial a b) (ha : (128 : ℤ) ∣ a + 16) (hb : (128 : ℤ) ∣ b) :
    TauCeti.NumberField.IsCommonIndexDivisor 2 K :=
  isCommonIndexDivisor_two_of_pow_dvd hmin (r := 2) (Or.inr rfl) (by simpa using ha)
    (by simpa using hb)

/-- Corollary 3 ($128 \mid (a + 16)$ and $128 \mid b$): the degree-$7$ number field defined by
$x^7 + ax + b$ is not monogenic. -/
theorem corollary_3
    {a b : ℤ} {θ : TauCeti.NumberField.IntegralPrimitiveElement K}
    (hmin : minpoly ℤ θ.1 = trinomial a b) (ha : (128 : ℤ) ∣ a + 16) (hb : (128 : ℤ) ∣ b) :
    ¬ TauCeti.NumberField.IsMonogenic K :=
  (isCommonIndexDivisor_two_of_onetwentyeight_dvd hmin ha hb).not_isMonogenic (by decide)

end Corollaries2And3

/-! ### Section 4: Corollary 4 ($a \equiv 5 \pmod{9}$ and $b \equiv 3 \text{ or } 6 \pmod{9}$) -/

section Corollary4

variable {K : Type*} [Field K] [NumberField K]

private theorem cor4_sp1_dichotomy {a b u v : ℤ}
    {θ : TauCeti.NumberField.IntegralPrimitiveElement K}
    (hmin : minpoly ℤ θ.1 = trinomial a b) (ha_eq : a = 5 + 9 * u) (hb_eq : b = 3 + 9 * v)
    {Q : Ideal (𝓞 K)} (hQover : Q ∈ (Ideal.span {((3 : ℕ) : ℤ)}).primesOver (𝓞 K))
    (hzQ : θ.1 - 1 ∈ Q) :
    2 * primeVal Q (θ.1 - 1) = Q.ramificationIdx ℤ ∨
    primeVal Q (θ.1 - 1) = (padicValInt 3 (1 + a + b) - 1) * Q.ramificationIdx ℤ := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Q.IsPrime := hQover.1
  have : Q.LiesOver (Ideal.span {((3 : ℕ) : ℤ)}) := hQover.2
  have hQne := primeOver_ne_bot hQover
  have hθ_eq : θ.1 ^ 7 + (a : 𝓞 K) * θ.1 + (b : 𝓞 K) = 0 := theta_eq_zero hmin
  set z : 𝓞 K := θ.1 - 1
  have hz_ne : z ≠ 0 := by simpa [z] using theta_sub_int_ne_zero hmin 1
  have hz_norm : Algebra.norm ℤ z = -(1 + a + b) := by simpa [z] using norm_theta_sub hmin 1
  have h1ab_ne : 1 + a + b ≠ 0 := fun h0 ↦
    hz_ne ((Algebra.norm_eq_zero_iff (R := ℤ) (S := 𝓞 K)).mp (by rw [hz_norm, h0, neg_zero]))
  set k : ℕ := padicValInt 3 (1 + a + b)
  have hk_ge : 2 ≤ k := le_padicValInt_of_dvd h1ab_ne ⟨u + v + 1, by omega⟩
  have ha7_ne : a + 7 ≠ 0 := by omega
  have hva7 : padicValInt 3 (a + 7) = 1 :=
    padicValInt_eq_of_dvd_not_dvd ⟨4 + 3 * u, by omega⟩ (by rintro ⟨m, hm⟩; omega)
  set e := Q.ramificationIdx ℤ
  have he_pos : 0 < e := ramificationIdx_pos_of_primeOver hQover
  have hz_pos : 0 < primeVal Q z := (primeVal_pos_iff hQne hz_ne).mpr hzQ
  let g : 𝓞 K := z ^ 4 + 7 * z ^ 3 + 21 * z ^ 2 + 35 * z + 35
  have hg_not : g ∉ Q := by
    intro hm
    have h35 : ((35 : ℤ) : 𝓞 K) ∈ Q := by
      have : ((35 : ℤ) : 𝓞 K) = g - z * (z ^ 3 + 7 * z ^ 2 + 21 * z + 35) := by
        dsimp only [g]; push_cast; ring
      rw [this]; exact Q.sub_mem hm (Ideal.mul_mem_right _ Q hzQ)
    rw [intCast_mem_primeOver_iff hQover] at h35; norm_num at h35
  have hg_ne : g ≠ 0 := fun h0 ↦ hg_not (h0 ▸ Q.zero_mem)
  have hz_poly : z ^ 3 * g + z * (((a + 7 : ℤ) : 𝓞 K) + 21 * z) +
      ((1 + a + b : ℤ) : 𝓞 K) = 0 := by
    dsimp only [g, z]; push_cast; linear_combination hθ_eq
  have hv_a7 : primeVal Q ((a + 7 : ℤ) : 𝓞 K) = e := by
    rw [primeVal_intCast (p := 3) ha7_ne, hva7, one_mul]
  have hv_21z : primeVal Q ((21 : 𝓞 K) * z) = e + primeVal Q z := by
    rw [primeVal_mul (by norm_num : (21 : 𝓞 K) ≠ 0) hz_ne,
      show (21 : 𝓞 K) = ((21 : ℤ) : 𝓞 K) by norm_num,
      primeVal_intCast (p := 3) (by norm_num : (21 : ℤ) ≠ 0),
      show padicValInt 3 21 = 1 from padicValInt_eq_of_dvd_not_dvd (by norm_num) (by norm_num),
      one_mul]
  have hlin := primeVal_add_eq_left hQne (Int.cast_ne_zero.mpr ha7_ne)
    (mul_ne_zero (by norm_num : (21 : 𝓞 K) ≠ 0) hz_ne) (by omega)
  have hv1 : primeVal Q (z ^ 3 * g) = 3 * primeVal Q z := by
    rw [primeVal_mul (pow_ne_zero 3 hz_ne) hg_ne, primeVal_pow hz_ne 3,
      primeVal_eq_zero_of_not_mem hQne hg_not, add_zero]
  have hv2 : primeVal Q (z * (((a + 7 : ℤ) : 𝓞 K) + 21 * z)) = primeVal Q z + e := by
    rw [primeVal_mul hz_ne hlin.1, hlin.2, hv_a7]
  have hv3 : primeVal Q ((1 + a + b : ℤ) : 𝓞 K) = k * e := primeVal_intCast (p := 3) h1ab_ne
  have h3 := primeVal_three_sum_zero hQne (mul_ne_zero (pow_ne_zero 3 hz_ne) hg_ne)
    (mul_ne_zero hz_ne hlin.1) (Int.cast_ne_zero.mpr h1ab_ne) hz_poly
  rw [hv1, hv2, hv3] at h3
  rcases h3 with ⟨h12, _⟩ | ⟨h23, _⟩ | ⟨h13, hle⟩
  · exact Or.inl (by omega)
  · refine Or.inr ?_
    have hk1 : k = (k - 1) + 1 := by omega
    rw [hk1, add_mul, one_mul] at h23; omega
  · exfalso; nlinarith only [h13, hle, hk_ge, he_pos]

private theorem isCommonIndexDivisor_three_of_mod_nine_three
    {a b : ℤ} {θ : TauCeti.NumberField.IntegralPrimitiveElement K}
    (hmin : minpoly ℤ θ.1 = trinomial a b) (ha : a ≡ 5 [ZMOD 9]) (hb : b ≡ 3 [ZMOD 9]) :
    TauCeti.NumberField.IsCommonIndexDivisor 3 K := by
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : (Ideal.span {((3 : ℕ) : ℤ)}).IsMaximal := span_prime_isMaximal 3
  have hθ_eq : θ.1 ^ 7 + (a : 𝓞 K) * θ.1 + (b : 𝓞 K) = 0 := theta_eq_zero hmin
  have hθ_ne : θ.1 ≠ 0 := theta_ne_zero hmin
  have hb_ne : b ≠ 0 := b_ne_zero_of_minpoly hmin
  obtain ⟨u, hu⟩ : (9 : ℤ) ∣ a - 5 := Int.modEq_iff_dvd.mp ha.symm
  have ha_eq : a = 5 + 9 * u := by omega
  obtain ⟨v, hv⟩ : (9 : ℤ) ∣ b - 3 := Int.modEq_iff_dvd.mp hb.symm
  have hb_eq : b = 3 + 9 * v := by omega
  have hvb : padicValInt 3 b = 1 :=
    padicValInt_eq_of_dvd_not_dvd ⟨1 + 3 * v, by omega⟩ (by rintro ⟨m, hm⟩; omega)
  have ha7_ne : a + 7 ≠ 0 := by omega
  have hva7 : padicValInt 3 (a + 7) = 1 :=
    padicValInt_eq_of_dvd_not_dvd ⟨4 + 3 * u, by omega⟩ (by rintro ⟨m, hm⟩; omega)
  have hba1_ne : b - a - 1 ≠ 0 := by omega
  have hvba1 : padicValInt 3 (b - a - 1) = 1 :=
    padicValInt_eq_of_dvd_not_dvd ⟨3 * v - 3 * u - 1, by omega⟩ (by rintro ⟨m, hm⟩; omega)
  set y : 𝓞 K := θ.1 + 1
  set z : 𝓞 K := θ.1 - 1
  have hy_ne : y ≠ 0 := by simpa [y, sub_neg_eq_add] using theta_sub_int_ne_zero hmin (-1)
  have hz_ne : z ≠ 0 := by simpa [z] using theta_sub_int_ne_zero hmin 1
  have hz_norm : Algebra.norm ℤ z = -(1 + a + b) := by simpa [z] using norm_theta_sub hmin 1
  have hy_norm : Algebra.norm ℤ y = -(b - a - 1) := by
    have h := norm_theta_add hmin 1
    rw [show (θ.1 + ((1 : ℤ) : 𝓞 K)) = y by simp [y]] at h; rw [h]; ring
  have h1ab_ne : 1 + a + b ≠ 0 := fun h0 ↦
    hz_ne ((Algebra.norm_eq_zero_iff (R := ℤ) (S := 𝓞 K)).mp (by rw [hz_norm, h0, neg_zero]))
  set k : ℕ := padicValInt 3 (1 + a + b)
  have hk_ge : 2 ≤ k := le_padicValInt_of_dvd h1ab_ne ⟨u + v + 1, by omega⟩
  have hk1 : (k - 1) + 1 = k := by omega
  set P3 := ((Ideal.span {((3 : ℕ) : ℤ)}).primesOver (𝓞 K)).toFinset
  let S0 := P3.filter fun Q ↦ θ.1 ∈ Q
  let Sm1 := P3.filter fun Q ↦ y ∈ Q
  let Sp1 := P3.filter fun Q ↦ z ∈ Q
  have hdisj_0_m1 : Disjoint S0 Sm1 := Finset.disjoint_left.mpr fun Q hQ0 hQm1 ↦
    not_one_mem_prime (Set.mem_toFinset.mp (Finset.mem_of_mem_filter Q hQ0)).1 (by
      have : (1 : 𝓞 K) = y - θ.1 := by dsimp only [y]; ring
      rw [this]; exact Q.sub_mem (Finset.mem_filter.mp hQm1).2 (Finset.mem_filter.mp hQ0).2)
  have hdisj_0_p1 : Disjoint S0 Sp1 := Finset.disjoint_left.mpr fun Q hQ0 hQp1 ↦
    not_one_mem_prime (Set.mem_toFinset.mp (Finset.mem_of_mem_filter Q hQ0)).1 (by
      have : (1 : 𝓞 K) = θ.1 - z := by dsimp only [z]; ring
      rw [this]; exact Q.sub_mem (Finset.mem_filter.mp hQ0).2 (Finset.mem_filter.mp hQp1).2)
  have hdisj_m1_p1 : Disjoint Sm1 Sp1 := Finset.disjoint_left.mpr fun Q hQm1 hQp1 ↦ by
    have hQover := Set.mem_toFinset.mp (Finset.mem_of_mem_filter Q hQm1)
    have h3 : (3 : 𝓞 K) ∈ Q := by simpa using natCast_mem_primeOver hQover
    have h2 : (2 : 𝓞 K) ∈ Q := by
      have : (2 : 𝓞 K) = y - z := by dsimp only [y, z]; ring
      rw [this]; exact Q.sub_mem (Finset.mem_filter.mp hQm1).2 (Finset.mem_filter.mp hQp1).2
    have h1 : (1 : 𝓞 K) ∈ Q := by
      rw [show (1 : 𝓞 K) = 3 - 2 by norm_num]; exact Q.sub_mem h3 h2
    exact not_one_mem_prime hQover.1 h1
  have hunion3 : S0 ∪ Sm1 ∪ Sp1 = P3 := by
    ext Q; simp only [Finset.mem_union, Finset.mem_filter, S0, Sm1, Sp1]
    constructor
    · rintro ((h | h) | h) <;> exact h.1
    · intro hQP
      have hQover := Set.mem_toFinset.mp hQP
      have h3 : (3 : 𝓞 K) ∈ Q := by simpa using natCast_mem_primeOver hQover
      have hfac : θ.1 * y ^ 3 * z ^ 3 =
          3 * (-(θ.1 ^ 5) + θ.1 ^ 3 - ((2 + 3 * u : ℤ) : 𝓞 K) * θ.1 -
            ((1 + 3 * v : ℤ) : 𝓞 K)) := by
        have ha' : (a : 𝓞 K) = 5 + 9 * (u : 𝓞 K) := by rw [ha_eq]; push_cast; ring
        have hb' : (b : 𝓞 K) = 3 + 9 * (v : 𝓞 K) := by rw [hb_eq]; push_cast; ring
        dsimp only [y, z]; push_cast; linear_combination hθ_eq - ha' * θ.1 - hb'
      have hmem : θ.1 * y ^ 3 * z ^ 3 ∈ Q := by rw [hfac]; exact Ideal.mul_mem_right _ Q h3
      rcases hQover.1.mem_or_mem hmem with h1 | hz3
      · rcases hQover.1.mem_or_mem h1 with hθQ | hy3
        · exact Or.inl (Or.inl ⟨hQP, hθQ⟩)
        · exact Or.inl (Or.inr ⟨hQP, hQover.1.mem_of_pow_mem 3 hy3⟩)
      · exact Or.inr ⟨hQP, hQover.1.mem_of_pow_mem 3 hz3⟩
  -- Part 1: S0 gives unique Q₀ with e = 1, f = 1
  have hS0_sum : ∑ Q ∈ S0, Q.ramificationIdx ℤ * Q.inertiaDeg ℤ = 1 := by
    have hnorm := padicValInt_norm_eq_sum (p := 3) hθ_ne
    rw [norm_theta hmin, padicValInt_neg, hvb] at hnorm
    have hsplit : ∑ Q ∈ P3, Q.inertiaDeg ℤ * primeVal Q θ.1 =
        ∑ Q ∈ S0, Q.ramificationIdx ℤ * Q.inertiaDeg ℤ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun Q hQP ↦ ?_
      have hQover := Set.mem_toFinset.mp hQP
      have : Q.IsPrime := hQover.1
      have : Q.LiesOver (Ideal.span {((3 : ℕ) : ℤ)}) := hQover.2
      have hQne := primeOver_ne_bot hQover
      split_ifs with hθQ
      · have hprod : θ.1 * (θ.1 ^ 6 + (a : 𝓞 K)) = -(b : 𝓞 K) := by linear_combination hθ_eq
        have ha_not : (a : 𝓞 K) ∉ Q := by rw [intCast_mem_primeOver_iff hQover]; norm_cast; omega
        have hfac_not : θ.1 ^ 6 + (a : 𝓞 K) ∉ Q := fun hm ↦
          ha_not (by simpa using Q.sub_mem hm (Ideal.pow_mem_of_mem Q hθQ 6 (by decide)))
        have hfac_ne : θ.1 ^ 6 + (a : 𝓞 K) ≠ 0 := fun h0 ↦ hfac_not (h0 ▸ Q.zero_mem)
        have h1 := congrArg (primeVal Q) hprod
        rw [primeVal_mul hθ_ne hfac_ne, primeVal_eq_zero_of_not_mem hQne hfac_not, add_zero,
          primeVal_neg, primeVal_intCast (p := 3) hb_ne, hvb, one_mul] at h1
        rw [h1, mul_comm]
      · rw [primeVal_eq_zero_of_not_mem hQne hθQ, mul_zero]
    rw [hsplit] at hnorm; exact hnorm.symm
  obtain ⟨Q₀, hQ₀_S0, hQ₀_ef, _⟩ := exists_unique_of_sum_eq_one
    (fun Q hQ ↦ by
      have hQover := Set.mem_toFinset.mp (Finset.mem_of_mem_filter Q hQ)
      exact Nat.mul_pos (ramificationIdx_pos_of_primeOver hQover)
        (inertiaDeg_pos_of_primeOver hQover))
    hS0_sum
  have hQ₀_over := Set.mem_toFinset.mp (Finset.mem_of_mem_filter Q₀ hQ₀_S0)
  have hf_Q₀ : Q₀.inertiaDeg ℤ = 1 := by
    have h1 := ramificationIdx_pos_of_primeOver hQ₀_over
    have h2 := inertiaDeg_pos_of_primeOver hQ₀_over; nlinarith only [hQ₀_ef, h1, h2]
  -- Part 2: Sm1 gives Q₁ with f = 1 and sum = 3
  have hy_val : ∀ Q ∈ Sm1, 3 * primeVal Q y = Q.ramificationIdx ℤ := by
    intro Q hQm1
    have hQP := Finset.mem_of_mem_filter Q hQm1
    have hyQ : y ∈ Q := (Finset.mem_filter.mp hQm1).2
    have hQover := Set.mem_toFinset.mp hQP
    have : Q.IsPrime := hQover.1
    have : Q.LiesOver (Ideal.span {((3 : ℕ) : ℤ)}) := hQover.2
    have hQne := primeOver_ne_bot hQover
    set e := Q.ramificationIdx ℤ
    have hy_pos : 0 < primeVal Q y := (primeVal_pos_iff hQne hy_ne).mpr hyQ
    let g : 𝓞 K := y ^ 4 - 7 * y ^ 3 + 21 * y ^ 2 - 35 * y + 35
    have hg_not : g ∉ Q := by
      intro hm
      have h35 : ((35 : ℤ) : 𝓞 K) ∈ Q := by
        have : ((35 : ℤ) : 𝓞 K) = g - y * (y ^ 3 - 7 * y ^ 2 + 21 * y - 35) := by
          dsimp only [g]; push_cast; ring
        rw [this]; exact Q.sub_mem hm (Ideal.mul_mem_right _ Q hyQ)
      rw [intCast_mem_primeOver_iff hQover] at h35; norm_num at h35
    have hg_ne : g ≠ 0 := fun h0 ↦ hg_not (h0 ▸ Q.zero_mem)
    have hy_poly : y ^ 3 * g + (-(21 : 𝓞 K) * y ^ 2 + ((a + 7 : ℤ) : 𝓞 K) * y +
        ((b - a - 1 : ℤ) : 𝓞 K)) = 0 := by
      dsimp only [g, y]; push_cast; linear_combination hθ_eq
    have hv_a7y : primeVal Q (((a + 7 : ℤ) : 𝓞 K) * y) = e + primeVal Q y := by
      rw [primeVal_mul (Int.cast_ne_zero.mpr ha7_ne) hy_ne,
        primeVal_intCast (p := 3) ha7_ne, hva7, one_mul]
    have hv_21y2 : primeVal Q (-(21 : 𝓞 K) * y ^ 2) = e + 2 * primeVal Q y := by
      rw [neg_mul, primeVal_neg, primeVal_mul (by norm_num) (pow_ne_zero 2 hy_ne),
        show (21 : 𝓞 K) = ((21 : ℤ) : 𝓞 K) by norm_num,
        primeVal_intCast (p := 3) (by norm_num : (21 : ℤ) ≠ 0),
        show padicValInt 3 21 = 1 from padicValInt_eq_of_dvd_not_dvd (by norm_num) (by norm_num),
        one_mul, primeVal_pow hy_ne 2]
    have hv_ba1 : primeVal Q ((b - a - 1 : ℤ) : 𝓞 K) = e := by
      rw [primeVal_intCast (p := 3) hba1_ne, hvba1, one_mul]
    have hstep1 := primeVal_add_eq_left hQne (Int.cast_ne_zero.mpr hba1_ne)
      (mul_ne_zero (Int.cast_ne_zero.mpr ha7_ne) hy_ne) (by omega)
    have hstep2 := primeVal_add_eq_left hQne hstep1.1
      (mul_ne_zero (by norm_num : -(21 : 𝓞 K) ≠ 0) (pow_ne_zero 2 hy_ne))
      (by rw [hstep1.2]; omega)
    have hrest_eq : -(21 : 𝓞 K) * y ^ 2 + ((a + 7 : ℤ) : 𝓞 K) * y + ((b - a - 1 : ℤ) : 𝓞 K) =
        ((b - a - 1 : ℤ) : 𝓞 K) + ((a + 7 : ℤ) : 𝓞 K) * y + -(21 : 𝓞 K) * y ^ 2 := by ring
    have hv_y3g : primeVal Q (y ^ 3 * g) = 3 * primeVal Q y := by
      rw [primeVal_mul (pow_ne_zero 3 hy_ne) hg_ne, primeVal_pow hy_ne 3,
        primeVal_eq_zero_of_not_mem hQne hg_not, add_zero]
    have hval_eq : primeVal Q (y ^ 3 * g) =
        primeVal Q (-(21 : 𝓞 K) * y ^ 2 + ((a + 7 : ℤ) : 𝓞 K) * y +
          ((b - a - 1 : ℤ) : 𝓞 K)) := by
      rw [eq_neg_of_add_eq_zero_left hy_poly, primeVal_neg]
    rw [hv_y3g, hrest_eq, hstep2.2, hstep1.2, hv_ba1] at hval_eq; exact hval_eq
  have hSm1_sum : ∑ Q ∈ Sm1, Q.ramificationIdx ℤ * Q.inertiaDeg ℤ = 3 := by
    have hnorm := padicValInt_norm_eq_sum (p := 3) hy_ne
    rw [hy_norm, padicValInt_neg, hvba1] at hnorm
    have h3 : 3 = ∑ Q ∈ P3, Q.inertiaDeg ℤ * (3 * primeVal Q y) := by
      calc 3 = 3 * 1 := by norm_num
        _ = 3 * ∑ Q ∈ P3, Q.inertiaDeg ℤ * primeVal Q y := by rw [← hnorm]
        _ = ∑ Q ∈ P3, Q.inertiaDeg ℤ * (3 * primeVal Q y) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsplit : ∑ Q ∈ P3, Q.inertiaDeg ℤ * (3 * primeVal Q y) =
        ∑ Q ∈ Sm1, Q.ramificationIdx ℤ * Q.inertiaDeg ℤ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun Q hQP ↦ ?_
      have hQover := Set.mem_toFinset.mp hQP
      have : Q.IsPrime := hQover.1
      split_ifs with hyQ
      · rw [hy_val Q (Finset.mem_filter.mpr ⟨hQP, hyQ⟩), mul_comm]
      · rw [primeVal_eq_zero_of_not_mem (primeOver_ne_bot hQover) hyQ, mul_zero, mul_zero]
    rw [hsplit] at h3; exact h3.symm
  obtain ⟨Q₁, hQ₁_Sm1⟩ : Sm1.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hSm1_sum; omega
  have hQ₁_over := Set.mem_toFinset.mp (Finset.mem_of_mem_filter Q₁ hQ₁_Sm1)
  have hf_Q₁ : Q₁.inertiaDeg ℤ = 1 := by
    have : Q₁.IsPrime := hQ₁_over.1
    have hp := (primeVal_pos_iff (primeOver_ne_bot hQ₁_over) hy_ne).mpr
      (Finset.mem_filter.mp hQ₁_Sm1).2
    have h := hy_val Q₁ hQ₁_Sm1
    have hle := Finset.single_le_sum (f := fun Q ↦ Q.ramificationIdx ℤ * Q.inertiaDeg ℤ)
      (fun _ _ ↦ Nat.zero_le _) hQ₁_Sm1
    have hf := inertiaDeg_pos_of_primeOver hQ₁_over
    nlinarith only [hp, h, hle, hSm1_sum, hf]
  -- Part 3: Sp1 splits into Type A (sum 2, e >= 2) and Type B (sum 1)
  have hSp1_sum : ∑ Q ∈ Sp1, Q.ramificationIdx ℤ * Q.inertiaDeg ℤ = 3 := by
    have h7 : ∑ Q ∈ P3, Q.ramificationIdx ℤ * Q.inertiaDeg ℤ = 7 := by
      convert sum_ramification_inertia_eq_seven 3 hmin
    have hdisj1 : Disjoint (S0 ∪ Sm1) Sp1 :=
      Finset.disjoint_union_left.mpr ⟨hdisj_0_p1, hdisj_m1_p1⟩
    rw [← hunion3, Finset.sum_union hdisj1, Finset.sum_union hdisj_0_m1, hS0_sum, hSm1_sum] at h7
    omega
  let SA := Sp1.filter fun Q ↦ 2 * primeVal Q z = Q.ramificationIdx ℤ
  let SB := Sp1.filter fun Q ↦ primeVal Q z = (k - 1) * Q.ramificationIdx ℤ
  have hdisj_AB : Disjoint SA SB := by
    rw [Finset.disjoint_left]
    intro Q hQA hQB
    have he := ramificationIdx_pos_of_primeOver
      (Set.mem_toFinset.mp (Finset.mem_of_mem_filter Q (Finset.mem_of_mem_filter Q hQA)))
    have h1 := (Finset.mem_filter.mp hQA).2
    have h2 := (Finset.mem_filter.mp hQB).2
    nlinarith only [h1, h2, he, hk_ge, hk1]
  have hunion_AB : SA ∪ SB = Sp1 := by
    ext Q; simp only [Finset.mem_union, Finset.mem_filter, SA, SB]
    refine ⟨fun h ↦ h.elim And.left And.left, fun h ↦ ?_⟩
    have hQover := Set.mem_toFinset.mp (Finset.mem_of_mem_filter Q h)
    exact (cor4_sp1_dichotomy hmin ha_eq hb_eq hQover (Finset.mem_filter.mp h).2).elim
      (fun h1 ↦ Or.inl ⟨h, h1⟩) (fun h2 ↦ Or.inr ⟨h, h2⟩)
  set sumA := ∑ Q ∈ SA, Q.ramificationIdx ℤ * Q.inertiaDeg ℤ
  set sumB := ∑ Q ∈ SB, Q.ramificationIdx ℤ * Q.inertiaDeg ℤ
  have hAB3 : sumA + sumB = 3 := by
    rw [← hunion_AB, Finset.sum_union hdisj_AB] at hSp1_sum; exact hSp1_sum
  have hnorm2k : 2 * k = sumA + 2 * (k - 1) * sumB := by
    have hnorm : k = ∑ Q ∈ P3, Q.inertiaDeg ℤ * primeVal Q z := by
      have h := padicValInt_norm_eq_sum (p := 3) hz_ne
      rw [hz_norm, padicValInt_neg] at h
      convert h
    have h2 : 2 * k = ∑ Q ∈ P3, Q.inertiaDeg ℤ * (2 * primeVal Q z) := by
      rw [hnorm, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hfilt : ∑ Q ∈ P3, Q.inertiaDeg ℤ * (2 * primeVal Q z) =
        ∑ Q ∈ Sp1, Q.inertiaDeg ℤ * (2 * primeVal Q z) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun Q hQP ↦ ?_
      have hQover := Set.mem_toFinset.mp hQP
      have : Q.IsPrime := hQover.1
      split_ifs with hzQ
      · rfl
      · rw [primeVal_eq_zero_of_not_mem (primeOver_ne_bot hQover) hzQ, mul_zero, mul_zero]
    rw [hfilt, ← hunion_AB, Finset.sum_union hdisj_AB] at h2
    have hA : ∑ Q ∈ SA, Q.inertiaDeg ℤ * (2 * primeVal Q z) = sumA :=
      Finset.sum_congr rfl fun Q hQ ↦ by rw [(Finset.mem_filter.mp hQ).2, mul_comm]
    have hB : ∑ Q ∈ SB, Q.inertiaDeg ℤ * (2 * primeVal Q z) = 2 * (k - 1) * sumB := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun Q hQ ↦ by rw [(Finset.mem_filter.mp hQ).2]; ring
    rw [hA, hB] at h2; exact h2
  have hsumB_eq : sumB = 1 := by nlinarith only [hAB3, hnorm2k, hk_ge, hk1]
  have hsumA_eq : sumA = 2 := by omega
  obtain ⟨Q₃, hQ₃_SB, hQ₃_ef, _⟩ := exists_unique_of_sum_eq_one
    (fun Q hQ ↦ by
      have hQover := Set.mem_toFinset.mp
        (Finset.mem_of_mem_filter Q (Finset.mem_of_mem_filter Q hQ))
      exact Nat.mul_pos (ramificationIdx_pos_of_primeOver hQover)
        (inertiaDeg_pos_of_primeOver hQover))
    hsumB_eq
  have hQ₃_Sp1 := Finset.mem_of_mem_filter Q₃ hQ₃_SB
  have hQ₃_over := Set.mem_toFinset.mp (Finset.mem_of_mem_filter Q₃ hQ₃_Sp1)
  have hf_Q₃ : Q₃.inertiaDeg ℤ = 1 := by
    have h1 := ramificationIdx_pos_of_primeOver hQ₃_over
    have h2 := inertiaDeg_pos_of_primeOver hQ₃_over; nlinarith only [hQ₃_ef, h1, h2]
  obtain ⟨Q₂, hQ₂_SA⟩ : SA.Nonempty := by
    by_contra hemp
    dsimp only [sumA] at hsumA_eq
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsumA_eq; omega
  have hQ₂_Sp1 := Finset.mem_of_mem_filter Q₂ hQ₂_SA
  have hQ₂_over := Set.mem_toFinset.mp (Finset.mem_of_mem_filter Q₂ hQ₂_Sp1)
  have hf_Q₂ : Q₂.inertiaDeg ℤ = 1 := by
    have : Q₂.IsPrime := hQ₂_over.1
    have hp := (primeVal_pos_iff (primeOver_ne_bot hQ₂_over) hz_ne).mpr
      (Finset.mem_filter.mp hQ₂_Sp1).2
    have h := (Finset.mem_filter.mp hQ₂_SA).2
    have hle : Q₂.ramificationIdx ℤ * Q₂.inertiaDeg ℤ ≤ sumA :=
      Finset.single_le_sum (f := fun Q ↦ Q.ramificationIdx ℤ * Q.inertiaDeg ℤ)
        (fun _ _ ↦ Nat.zero_le _) hQ₂_SA
    have hf := inertiaDeg_pos_of_primeOver hQ₂_over
    nlinarith only [hp, h, hle, hsumA_eq, hf]
  exact isCommonIndexDivisor_three_of_four_primes hQ₀_over hQ₁_over hQ₂_over hQ₃_over
    hf_Q₀ hf_Q₁ hf_Q₂ hf_Q₃
    (fun h ↦ Finset.disjoint_left.mp hdisj_0_m1 hQ₀_S0 (h ▸ hQ₁_Sm1))
    (fun h ↦ Finset.disjoint_left.mp hdisj_0_p1 hQ₀_S0 (h ▸ hQ₂_Sp1))
    (fun h ↦ Finset.disjoint_left.mp hdisj_0_p1 hQ₀_S0 (h ▸ hQ₃_Sp1))
    (fun h ↦ Finset.disjoint_left.mp hdisj_m1_p1 hQ₁_Sm1 (h ▸ hQ₂_Sp1))
    (fun h ↦ Finset.disjoint_left.mp hdisj_m1_p1 hQ₁_Sm1 (h ▸ hQ₃_Sp1))
    (fun h ↦ Finset.disjoint_left.mp hdisj_AB hQ₂_SA (h ▸ hQ₃_SB))

/-- If $a \equiv 5 \pmod{9}$ and $b \equiv 3 \text{ or } 6 \pmod{9}$, then $3$ is a common index
divisor of $K = \mathbb{Q}(\theta)$ where $\mathrm{minpoly}_{\mathbb{Z}}(\theta) = x^7 + ax + b$. -/
theorem isCommonIndexDivisor_three_of_mod_nine
    {a b : ℤ} {θ : TauCeti.NumberField.IntegralPrimitiveElement K}
    (hmin : minpoly ℤ θ.1 = trinomial a b) (ha : a ≡ 5 [ZMOD 9])
    (hb : b ≡ 3 [ZMOD 9] ∨ b ≡ 6 [ZMOD 9]) :
    TauCeti.NumberField.IsCommonIndexDivisor 3 K := by
  rcases hb with hb3 | hb6
  · exact isCommonIndexDivisor_three_of_mod_nine_three hmin ha hb3
  · have hK : Module.finrank ℚ K = 7 := finrank_eq_seven hmin
    have hprim : Algebra.adjoin ℚ {((-θ.1 : 𝓞 K) : K)} = ⊤ := by
      rw [eq_top_iff]
      calc (⊤ : Subalgebra ℚ K) = Algebra.adjoin ℚ {(θ.1 : K)} := θ.2.symm
        _ ≤ Algebra.adjoin ℚ {((-θ.1 : 𝓞 K) : K)} := by
          apply Algebra.adjoin_le
          rw [Set.singleton_subset_iff]
          have hneg : ((-θ.1 : 𝓞 K) : K) = -(θ.1 : K) := map_neg _ _
          have : (θ.1 : K) = -((-θ.1 : 𝓞 K) : K) := by rw [hneg, neg_neg]
          rw [this]
          exact Subalgebra.neg_mem _ (Algebra.subset_adjoin rfl)
    let θ' : TauCeti.NumberField.IntegralPrimitiveElement K := ⟨-θ.1, hprim⟩
    have hroot' : Polynomial.aeval θ'.1 (trinomial a (-b)) = 0 := by
      rw [trinomial_aeval]; have h := theta_eq_zero hmin; dsimp only [θ']; push_cast
      linear_combination -h
    have hnot_int : θ'.1 ∉ Set.range (algebraMap ℤ (𝓞 K)) := by
      rintro ⟨m, hm⟩
      apply theta_sub_int_ne_zero hmin (-m)
      have h1 : -θ.1 = (m : 𝓞 K) := hm.symm
      push_cast; linear_combination -h1
    have hmin' : minpoly ℤ θ'.1 = trinomial a (-b) :=
      minpoly_eq_of_aeval_eq_zero hK (trinomial_monic a (-b)) (trinomial_natDegree a (-b))
        hroot' hnot_int
    have hnb : -b ≡ 3 [ZMOD 9] := by
      rw [Int.modEq_iff_dvd] at hb6 ⊢
      obtain ⟨m, hm⟩ := hb6
      exact ⟨1 - m, by linarith⟩
    exact isCommonIndexDivisor_three_of_mod_nine_three hmin' ha hnb

/-- Corollary 4 ($a \equiv 5 \pmod{9}$ and $b \equiv 3 \text{ or } 6 \pmod{9}$): the degree-$7$
number field defined by $x^7 + ax + b$ is not monogenic. -/
theorem corollary_4
    {a b : ℤ} {θ : TauCeti.NumberField.IntegralPrimitiveElement K}
    (hmin : minpoly ℤ θ.1 = trinomial a b) (ha : a ≡ 5 [ZMOD 9])
    (hb : b ≡ 3 [ZMOD 9] ∨ b ≡ 6 [ZMOD 9]) :
    ¬ TauCeti.NumberField.IsMonogenic K :=
  (isCommonIndexDivisor_three_of_mod_nine hmin ha hb).not_isMonogenic (by decide)

end Corollary4

end Papers.arxiv_2301_00365
