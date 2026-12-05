module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandeep Kumar, "Pseudorandomness of the
   Schr\"odinger map equation", arXiv:2311.01611 (v1), https://arxiv.org/abs/2311.01611.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.GaussSum.ModulusNorm
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Generalized Quadratic Gauss Phases and Modular Inverses

This module formalizes the number-theoretic and exponential-sum core of Sandeep Kumar,
*Pseudorandomness of the Schrödinger map equation* (`arXiv:2311.01611v1`), under standard Lean
axioms:

1. **Three-regime modular inverse map**: `modularPhi` and `modularPhi1` formalize the finite-ring
   inverse $\phi(p)$ (modulo $q$ or $q / 2$ according to $q \bmod 4$) and the auxiliary inverse
   $\phi_1(p) = (8 p)^{-1} \bmod (q / 2)$ for $q \equiv 2 \pmod{4}$, together with periodicity,
   range bounds, existence and uniqueness of the modular inverse when $\gcd(|p|, q) = 1$, and
   residue-characterization lemmas across all three parity regimes.
2. **Generalized quadratic Gauss sum support, per-period corner counts, polar form, and phase-ratio
   identities**: building on `PaperLib.NumberTheory.GaussSum.ModulusNorm`, `activeCornerIndex`
   enumerates the exact nonvanishing support of $k \mapsto G(-p, k, q)$,
   `ncard_genQuadGaussSum_ne_zero_lt` proves that each period $\{0, \dots, q - 1\}$ contains $q$
   active corners when $q$ is odd and $q / 2$ active corners when $q$ is even, `gaussCornerAngle`
   gives the polar decomposition of $G(-p, m, q)$, and the product identities for
   $G(-p, k_{m+1}, q)\,\overline{G(-p, k_m, q)}$ evaluate the planar and helical phase increments
   `polygonPhasePlanar`, `polygonPhaseTheta`, and `helicalCornerAngle`.

## Main declarations

- `Papers.«arxiv-2311.01611».modularPhi`, `Papers.«arxiv-2311.01611».modularPhi1`: the three-regime
  modular inverse $\phi_q(p)$ and the auxiliary inverse $\phi_1(p) = (8 p)^{-1} \bmod (q / 2)$.
- `Papers.«arxiv-2311.01611».modularPhi_eq_of_odd_mul_eq_one`,
  `Papers.«arxiv-2311.01611».modularPhi_eq_of_mod_four_eq_two_mul_eq_one`,
  `Papers.«arxiv-2311.01611».modularPhi_eq_of_mod_four_eq_zero_mul_eq_one`: characterization of
  `modularPhi` by its unique inverse representative in `ZMod q` or `ZMod (q / 2)`.
- `Papers.«arxiv-2311.01611».activeCornerIndex`, `Papers.«arxiv-2311.01611».gaussCornerAngle`,
  `Papers.«arxiv-2311.01611».helicalCornerAngle`, `Papers.«arxiv-2311.01611».polygonPhaseTheta`,
  `Papers.«arxiv-2311.01611».polygonPhasePlanar`: active corner enumeration, Gauss corner
  arguments, torsion-shifted helical corner angles, and polygonal phase angles
  $\vartheta_{q,m}^\theta(p)$ and $\vartheta_{q,m}(p)$.
- `Papers.«arxiv-2311.01611».setOf_genQuadGaussSum_ne_zero`,
  `Papers.«arxiv-2311.01611».ncard_genQuadGaussSum_ne_zero_lt`: exact integer support and
  per-period count ($q$ for odd $q$, $q / 2$ for even $q$) of nonvanishing Gauss sums.
- `Papers.«arxiv-2311.01611».genQuadGaussSum_mul_conj_div_of_odd`,
  `Papers.«arxiv-2311.01611».genQuadGaussSum_mul_conj_div_of_mod_four_eq_two`,
  `Papers.«arxiv-2311.01611».genQuadGaussSum_mul_conj_div_of_mod_four_eq_zero`,
  `Papers.«arxiv-2311.01611».exp_helicalCornerAngle_diff`: Gauss-sum product-ratio evaluations
  across all three parity regimes of $q$ and universal helical angle-difference exponential, sine,
  and cosine identities.
- `Papers.«arxiv-2311.01611».erratum_odd_gauss_inverse_four_counterexample`,
  `Papers.«arxiv-2311.01611».genQuadGaussSum_mul_conj_div_four_im_eq_two`: concrete witnesses for
  the odd-$q$ $(4 p)^{-1}$ factor and the even-$q$ $2 q$ denominator normalization.

## Source correspondence

`PseduorandomSME.tex` (`arXiv:2311.01611v1`), Section 2:
- Polar decomposition of $G(-p, m, q)$ and per-period active corner count ($q$ when
  $q$ is odd, $q / 2$ when $q$ is even).
- Sections 2.1--2.3 and Theorem 1: `modularPhi`, `modularPhi1`, `activeCornerIndex`,
  `gaussCornerAngle`, `helicalCornerAngle`, `polygonPhaseTheta`, `polygonPhasePlanar`, and
  Gauss-sum phase-ratio identities across all three parity regimes.
-/

public section

namespace Papers.arxiv_2311_01611

open Complex Finset
open scoped Real Function

/-! ### Section 1: Three-Regime Modular Inverse Map -/

/-- Three-regime modular inverse $\phi_q(p) \in \mathbb{N}$ associated to denominator $q \in
\mathbb{N}$ and numerator $p \in \mathbb{Z}$: the least nonnegative residue of $(4 p)^{-1} \bmod q$
when $q$ is odd, of $p^{-1} \bmod (q / 2)$ when $q \equiv 2 \pmod{4}$, and of $p^{-1} \bmod q$ when
$q \equiv 0 \pmod{4}$. -/
def modularPhi (q : ℕ) (p : ℤ) : ℕ :=
  if q % 2 = 1 then (((4 * p : ℤ) : ZMod q)⁻¹).val
  else if q % 4 = 2 then (((p : ℤ) : ZMod (q / 2))⁻¹).val
  else (((p : ℤ) : ZMod q)⁻¹).val

/-- Defining three-branch formula for `modularPhi`. -/
theorem modularPhi_def (q : ℕ) (p : ℤ) :
    modularPhi q p =
      if q % 2 = 1 then (((4 * p : ℤ) : ZMod q)⁻¹).val
      else if q % 4 = 2 then (((p : ℤ) : ZMod (q / 2))⁻¹).val
      else (((p : ℤ) : ZMod q)⁻¹).val := by
  rfl

/-- Auxiliary modular inverse $\phi_1(p) \in \mathbb{N}$ giving the least nonnegative residue of
$(8 p)^{-1} \bmod (q / 2)$ for the $q \equiv 2 \pmod{4}$ Gauss-sum calculation. -/
def modularPhi1 (q : ℕ) (p : ℤ) : ℕ :=
  (((8 * p : ℤ) : ZMod (q / 2))⁻¹).val

/-- Defining formula for `modularPhi1`. -/
theorem modularPhi1_def (q : ℕ) (p : ℤ) :
    modularPhi1 q p = (((8 * p : ℤ) : ZMod (q / 2))⁻¹).val := by
  rfl

/-- Evaluation of `modularPhi` when $q$ is odd: $\phi_q(p)$ is the least nonnegative representative
of $(4 p)^{-1}$ in `ZMod q`. -/
theorem modularPhi_of_odd {q : ℕ} (hq : Odd q) (p : ℤ) :
    modularPhi q p = (((4 * p : ℤ) : ZMod q)⁻¹).val := by
  rw [modularPhi_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd (Nat.odd_iff.mp hq) h

/-- Evaluation of `modularPhi` when $q \equiv 2 \pmod{4}$: $\phi_q(p)$ is the least nonnegative
representative of $p^{-1}$ in `ZMod (q / 2)`. -/
theorem modularPhi_of_mod_four_eq_two {q : ℕ} (hq : q % 4 = 2) (p : ℤ) :
    modularPhi q p = (((p : ℤ) : ZMod (q / 2))⁻¹).val := by
  rw [modularPhi_def]; split_ifs <;> omega

/-- Evaluation of `modularPhi` when $q \equiv 0 \pmod{4}$: $\phi_q(p)$ is the least nonnegative
representative of $p^{-1}$ in `ZMod q`. -/
theorem modularPhi_of_mod_four_eq_zero {q : ℕ} (hq : q % 4 = 0) (p : ℤ) :
    modularPhi q p = (((p : ℤ) : ZMod q)⁻¹).val := by
  rw [modularPhi_def]; split_ifs <;> omega

private lemma intCast_zmod_add_mul_self (n : ℕ) (a k : ℤ) :
    ((a + k * (n : ℤ) : ℤ) : ZMod n) = (a : ZMod n) := by
  simp

/-- Periodicity of `modularPhi` under shifting $p$ by any integer multiple of $q$. -/
@[simp, grind =]
theorem modularPhi_add_mul_right (q : ℕ) (p k : ℤ) :
    modularPhi q (p + k * (q : ℤ)) = modularPhi q p := by
  by_cases h1 : q % 2 = 1
  · have hodd : Odd q := Nat.odd_iff.mpr h1
    rw [modularPhi_of_odd hodd, modularPhi_of_odd hodd]
    have h4 : ((4 * (p + k * (q : ℤ)) : ℤ) : ZMod q) = ((4 * p : ℤ) : ZMod q) := by
      rw [show 4 * (p + k * (q : ℤ)) = 4 * p + (4 * k) * (q : ℤ) by ring]
      exact intCast_zmod_add_mul_self q (4 * p) (4 * k)
    rw [h4]
  · by_cases h2 : q % 4 = 2
    · rw [modularPhi_of_mod_four_eq_two h2, modularPhi_of_mod_four_eq_two h2]
      have hq2 : (q : ℤ) = 2 * ((q / 2 : ℕ) : ℤ) := by omega
      have hp : ((p + k * (q : ℤ) : ℤ) : ZMod (q / 2)) = (p : ZMod (q / 2)) := by
        rw [hq2, show p + k * (2 * ((q / 2 : ℕ) : ℤ)) = p + (2 * k) * ((q / 2 : ℕ) : ℤ) by ring]
        exact intCast_zmod_add_mul_self (q / 2) p (2 * k)
      rw [hp]
    · have h0 : q % 4 = 0 := by omega
      rw [modularPhi_of_mod_four_eq_zero h0, modularPhi_of_mod_four_eq_zero h0,
        intCast_zmod_add_mul_self]

/-- Congruence invariance of `modularPhi` modulo $q$. -/
theorem modularPhi_congr {q : ℕ} {p₁ p₂ : ℤ} (h : p₁ ≡ p₂ [ZMOD q]) :
    modularPhi q p₁ = modularPhi q p₂ := by
  obtain ⟨k, hk⟩ := h.symm.dvd
  rw [show p₁ = p₂ + k * (q : ℤ) by linarith, modularPhi_add_mul_right]

/-- For every positive integer $q > 0$, `modularPhi q p` lies strictly below $q$. -/
theorem modularPhi_lt {q : ℕ} (hq : 0 < q) (p : ℤ) : modularPhi q p < q := by
  by_cases h1 : q % 2 = 1
  · have : NeZero q := ⟨hq.ne'⟩
    rw [modularPhi_of_odd (Nat.odd_iff.mpr h1)]
    exact ZMod.val_lt _
  · by_cases h2 : q % 4 = 2
    · have hq2 : 0 < q / 2 := by omega
      have : NeZero (q / 2) := ⟨hq2.ne'⟩
      rw [modularPhi_of_mod_four_eq_two h2]
      exact (ZMod.val_lt _).trans_le (Nat.div_le_self q 2)
    · have : NeZero q := ⟨hq.ne'⟩
      rw [modularPhi_of_mod_four_eq_zero (by omega)]
      exact ZMod.val_lt _

/-- When $q \equiv 2 \pmod{4}$, both `modularPhi q p` and `modularPhi1 q p` lie strictly below
$q / 2$. -/
theorem modularPhi_lt_half_of_mod_four_eq_two {q : ℕ} (hq : q % 4 = 2) (p : ℤ) :
    modularPhi q p < q / 2 ∧ modularPhi1 q p < q / 2 := by
  have hq2 : 0 < q / 2 := by omega
  have : NeZero (q / 2) := ⟨hq2.ne'⟩
  rw [modularPhi_of_mod_four_eq_two hq, modularPhi1_def]
  exact ⟨ZMod.val_lt _, ZMod.val_lt _⟩

private lemma isUnit_intCast_of_coprime {n : ℕ} {a : ℤ} (ha : Nat.Coprime a.natAbs n) :
    IsUnit (a : ZMod n) := by
  have habs : IsUnit (a.natAbs : ZMod n) := (ZMod.isUnit_iff_coprime a.natAbs n).mpr ha
  rcases Int.natAbs_eq a with h | h <;> rw [h]
  · simpa using habs
  · simpa using habs.neg

private lemma zmod_mul_val_inv_eq_one {n : ℕ} [NeZero n] {a : ℤ}
    (ha : Nat.Coprime a.natAbs n) :
    (a : ZMod n) * (((a : ZMod n)⁻¹).val : ZMod n) = 1 := by
  rw [ZMod.natCast_zmod_val]
  exact ZMod.mul_inv_of_unit (a : ZMod n) (isUnit_intCast_of_coprime ha)

private lemma zmod_unique_inv_in_range {n : ℕ} {a : ℤ} {x : ℕ} (hx : x ∈ range n)
    (hmul : (a : ZMod n) * (x : ZMod n) = 1) :
    x = ((a : ZMod n)⁻¹).val := by
  have hx_eq : (x : ZMod n) = (a : ZMod n)⁻¹ :=
    (ZMod.inv_eq_of_mul_eq_one n (a : ZMod n) (x : ZMod n) hmul).symm
  have hval := congrArg ZMod.val hx_eq
  rwa [ZMod.val_natCast_of_lt (mem_range.mp hx)] at hval

/-- For odd $q$ and $\gcd(|p|, q) = 1$, `modularPhi q p` is the multiplicative inverse of $4 p$ in
`ZMod q`. -/
theorem mul_modularPhi_of_odd {q : ℕ} (hq : Odd q) {p : ℤ} (hp : Nat.Coprime p.natAbs q) :
    ((4 * p : ℤ) : ZMod q) * (modularPhi q p : ZMod q) = 1 := by
  have : NeZero q := ⟨hq.pos.ne'⟩
  have h4p : Nat.Coprime (4 * p).natAbs q := by
    rw [Int.natAbs_mul, show (4 : ℤ).natAbs = 2 ^ 2 from rfl]
    exact ((Nat.coprime_two_left.mpr hq).pow_left 2).mul_left hp
  rw [modularPhi_of_odd hq]
  exact zmod_mul_val_inv_eq_one h4p

/-- Existence and uniqueness of the modular inverse of $4 p$ in `Finset.range q` for odd $q$ with
$\gcd(|p|, q) = 1$: `modularPhi q p` is the unique $x \in \{0, \dots, q - 1\}$ satisfying
$(4 p) x = 1$ in `ZMod q`. -/
theorem existsUnique_inv_four_mul_of_odd {q : ℕ} (hq : Odd q) {p : ℤ}
    (hp : Nat.Coprime p.natAbs q) :
    ∃! x : ℕ, x ∈ range q ∧ ((4 * p : ℤ) : ZMod q) * (x : ZMod q) = 1 := by
  refine ⟨modularPhi q p, ⟨mem_range.mpr (modularPhi_lt hq.pos p), mul_modularPhi_of_odd hq hp⟩,
    fun x ⟨hx, hmul⟩ ↦ ?_⟩
  rw [modularPhi_of_odd hq]
  exact zmod_unique_inv_in_range hx hmul

/-- Characterization of `modularPhi q p` for odd $q$: any $x < q$ satisfying $(4 p) x = 1$ in
`ZMod q` equals `modularPhi q p`. -/
theorem modularPhi_eq_of_odd_mul_eq_one {q x : ℕ} (hq : Odd q) (hx : x < q) {p : ℤ}
    (hmul : ((4 * p : ℤ) : ZMod q) * (x : ZMod q) = 1) :
    modularPhi q p = x := by
  rw [modularPhi_of_odd hq]
  exact (zmod_unique_inv_in_range (mem_range.mpr hx) hmul).symm

/-- When $q \equiv 2 \pmod{4}$ and $\gcd(|p|, q) = 1$, `modularPhi q p` is the multiplicative
inverse of $p$ in `ZMod (q / 2)`. -/
theorem mul_modularPhi_of_mod_four_eq_two {q : ℕ} (hq : q % 4 = 2) {p : ℤ}
    (hp : Nat.Coprime p.natAbs q) :
    (p : ZMod (q / 2)) * (modularPhi q p : ZMod (q / 2)) = 1 := by
  have hq2_pos : 0 < q / 2 := by omega
  have : NeZero (q / 2) := ⟨hq2_pos.ne'⟩
  have hdvd : q / 2 ∣ q := ⟨2, by omega⟩
  rw [modularPhi_of_mod_four_eq_two hq]
  exact zmod_mul_val_inv_eq_one (hp.coprime_dvd_right hdvd)

/-- When $q \equiv 2 \pmod{4}$ and $\gcd(|p|, q) = 1$, `modularPhi1 q p` is the multiplicative
inverse of $8 p$ in `ZMod (q / 2)`. -/
theorem mul_modularPhi1_of_mod_four_eq_two {q : ℕ} (hq : q % 4 = 2) {p : ℤ}
    (hp : Nat.Coprime p.natAbs q) :
    ((8 * p : ℤ) : ZMod (q / 2)) * (modularPhi1 q p : ZMod (q / 2)) = 1 := by
  have hq2_odd : Odd (q / 2) := Nat.odd_iff.mpr (by omega)
  have : NeZero (q / 2) := ⟨hq2_odd.pos.ne'⟩
  have hdvd : q / 2 ∣ q := ⟨2, by omega⟩
  have h8p : Nat.Coprime (8 * p).natAbs (q / 2) := by
    rw [Int.natAbs_mul, show (8 : ℤ).natAbs = 2 ^ 3 from rfl]
    exact ((Nat.coprime_two_left.mpr hq2_odd).pow_left 3).mul_left (hp.coprime_dvd_right hdvd)
  rw [modularPhi1_def]
  exact zmod_mul_val_inv_eq_one h8p

/-- Relation $8 \phi_1(p) \equiv \phi(p) \pmod{q / 2}$ for $q \equiv 2 \pmod{4}$ and
$\gcd(|p|, q) = 1$. -/
theorem eight_mul_modularPhi1_eq_modularPhi {q : ℕ} (hq : q % 4 = 2) {p : ℤ}
    (hp : Nat.Coprime p.natAbs q) :
    (8 * (modularPhi1 q p : ZMod (q / 2))) = (modularPhi q p : ZMod (q / 2)) := by
  have hq2_pos : 0 < q / 2 := by omega
  have : NeZero (q / 2) := ⟨hq2_pos.ne'⟩
  have hdvd : q / 2 ∣ q := ⟨2, by omega⟩
  have hunit : IsUnit (p : ZMod (q / 2)) := isUnit_intCast_of_coprime (hp.coprime_dvd_right hdvd)
  apply hunit.mul_left_cancel
  calc (p : ZMod (q / 2)) * (8 * (modularPhi1 q p : ZMod (q / 2)))
      = ((8 * p : ℤ) : ZMod (q / 2)) * (modularPhi1 q p : ZMod (q / 2)) := by push_cast; ring
    _ = 1 := mul_modularPhi1_of_mod_four_eq_two hq hp
    _ = (p : ZMod (q / 2)) * (modularPhi q p : ZMod (q / 2)) :=
        (mul_modularPhi_of_mod_four_eq_two hq hp).symm

/-- Existence and uniqueness of the modular inverse of $p$ in `Finset.range (q / 2)` when
$q \equiv 2 \pmod{4}$ and $\gcd(|p|, q) = 1$. -/
theorem existsUnique_inv_of_mod_four_eq_two {q : ℕ} (hq : q % 4 = 2) {p : ℤ}
    (hp : Nat.Coprime p.natAbs q) :
    ∃! x : ℕ, x ∈ range (q / 2) ∧ (p : ZMod (q / 2)) * (x : ZMod (q / 2)) = 1 := by
  refine ⟨modularPhi q p,
    ⟨mem_range.mpr (modularPhi_lt_half_of_mod_four_eq_two hq p).1,
      mul_modularPhi_of_mod_four_eq_two hq hp⟩,
    fun x ⟨hx, hmul⟩ ↦ ?_⟩
  rw [modularPhi_of_mod_four_eq_two hq]
  exact zmod_unique_inv_in_range hx hmul

/-- Characterization of `modularPhi q p` when $q \equiv 2 \pmod{4}$: any $x < q / 2$ satisfying
$p x = 1$ in `ZMod (q / 2)` equals `modularPhi q p`. -/
theorem modularPhi_eq_of_mod_four_eq_two_mul_eq_one {q x : ℕ} (hq : q % 4 = 2) (hx : x < q / 2)
    {p : ℤ} (hmul : (p : ZMod (q / 2)) * (x : ZMod (q / 2)) = 1) :
    modularPhi q p = x := by
  rw [modularPhi_of_mod_four_eq_two hq]
  exact (zmod_unique_inv_in_range (mem_range.mpr hx) hmul).symm

/-- When $q > 0$, $q \equiv 0 \pmod{4}$, and $\gcd(|p|, q) = 1$, `modularPhi q p` is the
multiplicative inverse of $p$ in `ZMod q`. -/
theorem mul_modularPhi_of_mod_four_eq_zero {q : ℕ} (hq_pos : 0 < q) (hq : q % 4 = 0) {p : ℤ}
    (hp : Nat.Coprime p.natAbs q) :
    (p : ZMod q) * (modularPhi q p : ZMod q) = 1 := by
  have : NeZero q := ⟨hq_pos.ne'⟩
  rw [modularPhi_of_mod_four_eq_zero hq]
  exact zmod_mul_val_inv_eq_one hp

/-- Existence and uniqueness of the modular inverse of $p$ in `Finset.range q` when $q > 0$,
$q \equiv 0 \pmod{4}$, and $\gcd(|p|, q) = 1$. -/
theorem existsUnique_inv_of_mod_four_eq_zero {q : ℕ} (hq_pos : 0 < q) (hq : q % 4 = 0) {p : ℤ}
    (hp : Nat.Coprime p.natAbs q) :
    ∃! x : ℕ, x ∈ range q ∧ (p : ZMod q) * (x : ZMod q) = 1 := by
  refine ⟨modularPhi q p,
    ⟨mem_range.mpr (modularPhi_lt hq_pos p), mul_modularPhi_of_mod_four_eq_zero hq_pos hq hp⟩,
    fun x ⟨hx, hmul⟩ ↦ ?_⟩
  rw [modularPhi_of_mod_four_eq_zero hq]
  exact zmod_unique_inv_in_range hx hmul

/-- Characterization of `modularPhi q p` when $q \equiv 0 \pmod{4}$: any $x < q$ satisfying
$p x = 1$ in `ZMod q` equals `modularPhi q p`. -/
theorem modularPhi_eq_of_mod_four_eq_zero_mul_eq_one {q x : ℕ} (hq : q % 4 = 0) (hx : x < q)
    {p : ℤ} (hmul : (p : ZMod q) * (x : ZMod q) = 1) :
    modularPhi q p = x := by
  rw [modularPhi_of_mod_four_eq_zero hq]
  exact (zmod_unique_inv_in_range (mem_range.mpr hx) hmul).symm

/-! ### Section 2: Gauss-Sum Support, Polar Decomposition, and Phase-Ratio Identities -/

/-- Enumeration of active polygonal corner indices $k_m \in \mathbb{Z}$ at denominator $q$:
$k_m = m$ when $q$ is odd, $k_m = 2 m - 1$ when $q \equiv 2 \pmod{4}$, and $k_m = 2 m$ when
$q \equiv 0 \pmod{4}$. -/
def activeCornerIndex (q : ℕ) (m : ℤ) : ℤ :=
  if q % 2 = 1 then m else if q % 4 = 2 then 2 * m - 1 else 2 * m

/-- Defining three-branch formula for `activeCornerIndex`. -/
theorem activeCornerIndex_def (q : ℕ) (m : ℤ) :
    activeCornerIndex q m =
      if q % 2 = 1 then m else if q % 4 = 2 then 2 * m - 1 else 2 * m := by
  rfl

/-- Active corner index when $q$ is odd: `activeCornerIndex q m = m`. -/
@[simp, grind =]
theorem activeCornerIndex_of_odd {q : ℕ} (hq : Odd q) (m : ℤ) :
    activeCornerIndex q m = m := by
  rw [activeCornerIndex_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd (Nat.odd_iff.mp hq) h

/-- Active corner index when $q \equiv 2 \pmod{4}$: `activeCornerIndex q m = 2 * m - 1`. -/
theorem activeCornerIndex_of_mod_four_eq_two {q : ℕ} (hq : q % 4 = 2) (m : ℤ) :
    activeCornerIndex q m = 2 * m - 1 := by
  rw [activeCornerIndex_def]; split_ifs <;> omega

/-- Active corner index when $q \equiv 0 \pmod{4}$: `activeCornerIndex q m = 2 * m`. -/
theorem activeCornerIndex_of_mod_four_eq_zero {q : ℕ} (hq : q % 4 = 0) (m : ℤ) :
    activeCornerIndex q m = 2 * m := by
  rw [activeCornerIndex_def]; split_ifs <;> omega

/-- For $q > 0$ and $\gcd(|p|, q) = 1$, the generalized quadratic Gauss sum $G(-p, k_m, q)$ is
nonzero at every active corner index $k_m = \mathrm{activeCornerIndex}(q, m)$. -/
theorem genQuadGaussSum_activeCornerIndex_ne_zero {q : ℕ} (hq : 0 < q) {p : ℤ}
    (hp : Nat.Coprime p.natAbs q) (m : ℤ) :
    GaussSum.genQuadGaussSum (-p) (activeCornerIndex q m) (q : ℤ) ≠ 0 := by
  have hneg : Nat.Coprime (-p).natAbs q := by rwa [Int.natAbs_neg]
  rw [GaussSum.genQuadGaussSum_ne_zero_iff hq hneg]
  by_cases h1 : q % 2 = 1
  · exact Or.inl (Nat.odd_iff.mpr h1)
  · right
    refine ⟨Nat.even_iff.mpr (by omega), ?_⟩
    by_cases h2 : q % 4 = 2
    · rw [activeCornerIndex_of_mod_four_eq_two h2]; omega
    · rw [activeCornerIndex_of_mod_four_eq_zero (by omega)]; omega

/-- Exact support characterization of $k \mapsto G(-p, k, q)$: for $q > 0$ and $\gcd(|p|, q) = 1$,
the set of integers $k \in \mathbb{Z}$ with $G(-p, k, q) \ne 0$ equals the range of
`activeCornerIndex q`. -/
theorem setOf_genQuadGaussSum_ne_zero {q : ℕ} (hq : 0 < q) {p : ℤ}
    (hp : Nat.Coprime p.natAbs q) :
    {k : ℤ | GaussSum.genQuadGaussSum (-p) k (q : ℤ) ≠ 0} =
      Set.range (activeCornerIndex q) := by
  have hneg : Nat.Coprime (-p).natAbs q := by rwa [Int.natAbs_neg]
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_range, GaussSum.genQuadGaussSum_ne_zero_iff hq hneg]
  by_cases h1 : q % 2 = 1
  · have hodd : Odd q := Nat.odd_iff.mpr h1
    simp only [hodd, true_or, activeCornerIndex_of_odd hodd, exists_eq]
  · have heven : Even q := Nat.even_iff.mpr (by omega)
    have hnodd : ¬ Odd q := Nat.not_odd_iff_even.mpr heven
    simp only [hnodd, heven, false_or, true_and]
    by_cases h2 : q % 4 = 2
    · simp only [activeCornerIndex_of_mod_four_eq_two h2]
      have hhalf : ((q : ℤ) / 2) % 2 = 1 := by omega
      rw [hhalf]
      exact ⟨fun hk ↦ ⟨(k + 1) / 2, by omega⟩, fun ⟨m, hm⟩ ↦ by omega⟩
    · have h0 : q % 4 = 0 := by omega
      simp only [activeCornerIndex_of_mod_four_eq_zero h0]
      have hhalf : ((q : ℤ) / 2) % 2 = 0 := by omega
      rw [hhalf]
      exact ⟨fun hk ↦ ⟨k / 2, by omega⟩, fun ⟨m, hm⟩ ↦ by omega⟩

/-- Per-period active corner count: for $q > 0$ and $\gcd(|p|, q) = 1$, the number of indices
$m \in \{0, \dots, q - 1\}$ in one spatial period with $G(-p, m, q) \ne 0$ equals $q$ when $q$ is
odd and $q / 2$ when $q$ is even. -/
theorem ncard_genQuadGaussSum_ne_zero_lt {q : ℕ} (hq : 0 < q) {p : ℤ}
    (hp : Nat.Coprime p.natAbs q) :
    Set.ncard {m : ℕ | m < q ∧ GaussSum.genQuadGaussSum (-p) (m : ℤ) (q : ℤ) ≠ 0} =
      if q % 2 = 1 then q else q / 2 := by
  classical
  let s : Finset ℕ := (Finset.range q).filter
    fun m : ℕ ↦ GaussSum.genQuadGaussSum (-p) (m : ℤ) (q : ℤ) ≠ 0
  have hcoe :
      {m : ℕ | m < q ∧ GaussSum.genQuadGaussSum (-p) (m : ℤ) (q : ℤ) ≠ 0} = (s : Set ℕ) := by
    ext m; simp [s]
  rw [hcoe, Set.ncard_coe_finset]
  have hneg : Nat.Coprime (-p).natAbs q := by rwa [Int.natAbs_neg]
  by_cases h1 : q % 2 = 1
  · have hodd : Odd q := Nat.odd_iff.mpr h1
    dsimp only [s]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
      Finset.filter_eq_self.mpr fun m _ ↦
        (GaussSum.genQuadGaussSum_ne_zero_iff hq hneg).mpr (Or.inl hodd),
      Finset.card_range]
  · have heven : Even q := Nat.even_iff.mpr (by omega)
    have hnodd : ¬ Odd q := Nat.not_odd_iff_even.mpr heven
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
    have hset : s = (Finset.range (q / 2)).image (fun j : ℕ ↦ 2 * j + (q / 2) % 2) := by
      ext m
      simp only [s, Finset.mem_filter, Finset.mem_range, Finset.mem_image,
        GaussSum.genQuadGaussSum_ne_zero_iff hq hneg, hnodd, heven, false_or, true_and]
      exact ⟨fun ⟨hm, hpar⟩ ↦ ⟨m / 2, by omega, by omega⟩,
        fun ⟨j, hj, hmj⟩ ↦ ⟨by omega, by omega⟩⟩
    rw [hset, Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ by omega), Finset.card_range]

/-- Principal argument $\theta_k := \arg G(-p, k, q) \in (-\pi, \pi]$ of the generalized quadratic
Gauss sum at corner index $k \in \mathbb{Z}$. -/
noncomputable def gaussCornerAngle (p : ℤ) (q : ℕ) (k : ℤ) : ℝ :=
  Complex.arg (GaussSum.genQuadGaussSum (-p) k (q : ℤ))

/-- Defining formula for `gaussCornerAngle`. -/
theorem gaussCornerAngle_def (p : ℤ) (q : ℕ) (k : ℤ) :
    gaussCornerAngle p q k = Complex.arg (GaussSum.genQuadGaussSum (-p) k (q : ℤ)) := by
  rfl

/-- Polar decomposition of $G(-p, m, q)$ for odd $q$ and $\gcd(|p|, q) = 1$:
$G(-p, m, q) = \sqrt{q}\,e^{i \theta_m}$. -/
theorem genQuadGaussSum_eq_sqrt_mul_exp_of_odd {q : ℕ} (hq : Odd q) {p : ℤ}
    (hp : Nat.Coprime p.natAbs q) (m : ℤ) :
    GaussSum.genQuadGaussSum (-p) m (q : ℤ) =
      (Real.sqrt q : ℂ) * Complex.exp ((gaussCornerAngle p q m : ℂ) * I) := by
  have hneg : Nat.Coprime (-p).natAbs q := by rwa [Int.natAbs_neg]
  rw [gaussCornerAngle_def, ← GaussSum.norm_genQuadGaussSum_of_odd m hq hneg,
    Complex.norm_mul_exp_arg_mul_I]

/-- Polar decomposition of $G(-p, m, q)$ for even $q$ with $(q / 2) \bmod 2 = m \bmod 2$ and
$\gcd(|p|, q) = 1$: $G(-p, m, q) = \sqrt{2 q}\,e^{i \theta_m}$. -/
theorem genQuadGaussSum_eq_sqrt_two_mul_exp_of_even {q : ℕ} (hq : Even q) {p : ℤ}
    (hp : Nat.Coprime p.natAbs q) {m : ℤ} (hm : (q / 2 : ℤ) % 2 = m % 2) :
    GaussSum.genQuadGaussSum (-p) m (q : ℤ) =
      (Real.sqrt (2 * q) : ℂ) * Complex.exp ((gaussCornerAngle p q m : ℂ) * I) := by
  have hneg : Nat.Coprime (-p).natAbs q := by rwa [Int.natAbs_neg]
  rw [gaussCornerAngle_def, ← GaussSum.norm_genQuadGaussSum_of_even_of_half_modEq hq hneg hm,
    Complex.norm_mul_exp_arg_mul_I]

/-- Vanishing branch of the polar decomposition of $G(-p, m, q)$ for even $q$ with
$(q / 2) \bmod 2 \ne m \bmod 2$ and $\gcd(|p|, q) = 1$. -/
theorem genQuadGaussSum_eq_zero_of_even_parity_mismatch {q : ℕ} (hq : Even q) {p : ℤ}
    (hp : Nat.Coprime p.natAbs q) {m : ℤ} (hm : (q / 2 : ℤ) % 2 ≠ m % 2) :
    GaussSum.genQuadGaussSum (-p) m (q : ℤ) = 0 := by
  have hneg : Nat.Coprime (-p).natAbs q := by rwa [Int.natAbs_neg]
  exact GaussSum.genQuadGaussSum_eq_zero_of_even_of_half_not_modEq hq hneg hm

/-- Unified torsion-dependent polygonal phase angle $\vartheta_{q,m}^\theta(p) \in \mathbb{R}$:
- $(2\pi \phi_q(p)(2m+1) + \theta_0) / q$ when $q$ is odd;
- $(2\pi \phi_q(p) m + \theta_0) / (q / 2)$ when $q \equiv 2 \pmod{4}$;
- $(2\pi \phi_q(p)(2m+1) + 2\theta_0) / q$ when $q \equiv 0 \pmod{4}$. -/
noncomputable def polygonPhaseTheta (q : ℕ) (m : ℤ) (θ₀ : ℝ) (p : ℤ) : ℝ :=
  if q % 2 = 1 then
    (2 * Real.pi * (modularPhi q p : ℝ) * (2 * (m : ℝ) + 1) + θ₀) / (q : ℝ)
  else if q % 4 = 2 then
    (2 * Real.pi * (modularPhi q p : ℝ) * (m : ℝ) + θ₀) / ((q / 2 : ℕ) : ℝ)
  else
    (2 * Real.pi * (modularPhi q p : ℝ) * (2 * (m : ℝ) + 1) + 2 * θ₀) / (q : ℝ)

/-- Defining three-branch formula for `polygonPhaseTheta`. -/
theorem polygonPhaseTheta_def (q : ℕ) (m : ℤ) (θ₀ : ℝ) (p : ℤ) :
    polygonPhaseTheta q m θ₀ p =
      if q % 2 = 1 then
        (2 * Real.pi * (modularPhi q p : ℝ) * (2 * (m : ℝ) + 1) + θ₀) / (q : ℝ)
      else if q % 4 = 2 then
        (2 * Real.pi * (modularPhi q p : ℝ) * (m : ℝ) + θ₀) / ((q / 2 : ℕ) : ℝ)
      else
        (2 * Real.pi * (modularPhi q p : ℝ) * (2 * (m : ℝ) + 1) + 2 * θ₀) / (q : ℝ) := by
  rfl

/-- Planar polygonal phase angle $\vartheta_{q,m}(p) := \vartheta_{q,m}^0(p)$ with zero torsion
$\theta_0 = 0$. -/
noncomputable def polygonPhasePlanar (q : ℕ) (m : ℤ) (p : ℤ) : ℝ :=
  polygonPhaseTheta q m 0 p

/-- Defining formula for `polygonPhasePlanar`. -/
theorem polygonPhasePlanar_def (q : ℕ) (m : ℤ) (p : ℤ) :
    polygonPhasePlanar q m p = polygonPhaseTheta q m 0 p := by
  rfl

/-- Branch formula for `polygonPhaseTheta` when $q$ is odd. -/
theorem polygonPhaseTheta_of_odd {q : ℕ} (hq : Odd q) (m : ℤ) (θ₀ : ℝ) (p : ℤ) :
    polygonPhaseTheta q m θ₀ p =
      (2 * Real.pi * (modularPhi q p : ℝ) * (2 * (m : ℝ) + 1) + θ₀) / (q : ℝ) := by
  rw [polygonPhaseTheta_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd (Nat.odd_iff.mp hq) h

/-- Branch formula for `polygonPhaseTheta` when $q \equiv 2 \pmod{4}$. -/
theorem polygonPhaseTheta_of_mod_four_eq_two {q : ℕ} (hq : q % 4 = 2) (m : ℤ) (θ₀ : ℝ) (p : ℤ) :
    polygonPhaseTheta q m θ₀ p =
      (2 * Real.pi * (modularPhi q p : ℝ) * (m : ℝ) + θ₀) / ((q / 2 : ℕ) : ℝ) := by
  rw [polygonPhaseTheta_def]; split_ifs <;> first | rfl | omega

/-- Branch formula for `polygonPhaseTheta` when $q \equiv 0 \pmod{4}$. -/
theorem polygonPhaseTheta_of_mod_four_eq_zero {q : ℕ} (hq : q % 4 = 0) (m : ℤ) (θ₀ : ℝ) (p : ℤ) :
    polygonPhaseTheta q m θ₀ p =
      (2 * Real.pi * (modularPhi q p : ℝ) * (2 * (m : ℝ) + 1) + 2 * θ₀) / (q : ℝ) := by
  rw [polygonPhaseTheta_def]; split_ifs <;> first | rfl | omega

/-- Decomposition of `polygonPhaseTheta` into its planar part plus the torsion shift
$(k_{m+1} - k_m) \theta_0 / q$ for all positive $q > 0$. -/
theorem polygonPhaseTheta_eq_planar_add_shift {q : ℕ} (hq : 0 < q) (m : ℤ) (θ₀ : ℝ) (p : ℤ) :
    polygonPhaseTheta q m θ₀ p =
      polygonPhasePlanar q m p +
        ((activeCornerIndex q (m + 1) - activeCornerIndex q m : ℤ) : ℝ) * θ₀ / (q : ℝ) := by
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [polygonPhasePlanar_def]
  by_cases h1 : q % 2 = 1
  · have hodd : Odd q := Nat.odd_iff.mpr h1
    rw [polygonPhaseTheta_of_odd hodd, polygonPhaseTheta_of_odd hodd,
      activeCornerIndex_of_odd hodd, activeCornerIndex_of_odd hodd]
    push_cast; ring
  · by_cases h2 : q % 4 = 2
    · have hq2_eq : (q : ℝ) = 2 * ((q / 2 : ℕ) : ℝ) := by
        exact_mod_cast (show q = 2 * (q / 2) by omega)
      have hq2R : ((q / 2 : ℕ) : ℝ) ≠ 0 := by
        have : 0 < q / 2 := by omega
        exact Nat.cast_ne_zero.mpr this.ne'
      rw [polygonPhaseTheta_of_mod_four_eq_two h2, polygonPhaseTheta_of_mod_four_eq_two h2,
        activeCornerIndex_of_mod_four_eq_two h2, activeCornerIndex_of_mod_four_eq_two h2, hq2_eq]
      push_cast; field_simp; ring
    · have h0 : q % 4 = 0 := by omega
      rw [polygonPhaseTheta_of_mod_four_eq_zero h0, polygonPhaseTheta_of_mod_four_eq_zero h0,
        activeCornerIndex_of_mod_four_eq_zero h0, activeCornerIndex_of_mod_four_eq_zero h0]
      push_cast; ring

/-- Shifted-square identity for `GaussSum.genQuadGaussSum` at arbitrary modulus $q > 0$: whenever
$2 a s \equiv b \pmod{q}$, $G(a, b, q) = e_q(-a s^2)\,G(a, 0, q)$. -/
private lemma genQuadGaussSum_complete_square {a b s : ℤ} {q : ℕ} [NeZero q]
    (hs : (2 * (a : ZMod q)) * (s : ZMod q) = (b : ZMod q)) :
    GaussSum.genQuadGaussSum a b (q : ℤ) =
      GaussSum.modAddExp (q : ℤ) (-a * s ^ 2) * GaussSum.genQuadGaussSum a 0 (q : ℤ) := by
  rw [GaussSum.genQuadGaussSum_natCast_eq_sum_zmod, GaussSum.genQuadGaussSum_natCast_eq_sum_zmod,
    GaussSum.modAddExp_natCast_eq_stdAddChar,
    ← Equiv.sum_comp (Equiv.addRight (s : ZMod q))
      (fun x : ZMod q ↦ ZMod.stdAddChar ((a : ZMod q) * x ^ 2 + ((0 : ℤ) : ZMod q) * x)),
    mul_sum]
  refine Fintype.sum_congr _ _ fun x ↦ ?_
  have hpoly : (a : ZMod q) * x ^ 2 + (b : ZMod q) * x =
      ((-a * s ^ 2 : ℤ) : ZMod q) +
        ((a : ZMod q) * (x + (s : ZMod q)) ^ 2 + ((0 : ℤ) : ZMod q) * (x + (s : ZMod q))) := by
    push_cast
    linear_combination -x * hs
  simp only [Equiv.coe_addRight, hpoly, AddChar.map_add_eq_mul]

private lemma gaussSum_mul_conj_of_norm {z : ℂ} {r : ℝ} (hnorm : ‖z‖ = r) :
    z * starRingEnd ℂ z = (r ^ 2 : ℝ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]

private lemma modAddExp_mul_neg (m x y : ℤ) :
    GaussSum.modAddExp m x * starRingEnd ℂ (GaussSum.modAddExp m y) =
      GaussSum.modAddExp m (x - y) := by
  have hconj : starRingEnd ℂ (GaussSum.modAddExp m y) = GaussSum.modAddExp m (-y) := by
    rw [GaussSum.modAddExp_def, GaussSum.modAddExp_def, ← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, map_ofNat, conj_ofReal, conj_I, map_intCast]
    push_cast; ring
  rw [hconj, ← GaussSum.modAddExp_add, sub_eq_add_neg]

private lemma exp_norm_mul_conj_div {e₁ e₂ g d : ℂ} (hd : d ≠ 0) (hg : g * starRingEnd ℂ g = d) :
    (e₁ * g) * (starRingEnd ℂ e₂ * starRingEnd ℂ g) / d = e₁ * starRingEnd ℂ e₂ := by
  calc (e₁ * g) * (starRingEnd ℂ e₂ * starRingEnd ℂ g) / d
      = (e₁ * starRingEnd ℂ e₂) * ((g * starRingEnd ℂ g) / d) := by ring
    _ = e₁ * starRingEnd ℂ e₂ := by rw [hg, div_self hd, mul_one]

private lemma two_exp_norm_mul_conj_div {e₁ e₂ g d : ℂ} (hd : d ≠ 0)
    (hg : g * starRingEnd ℂ g = d) :
    (2 * (e₁ * g)) * (2 * (starRingEnd ℂ e₂ * starRingEnd ℂ g)) / (4 * d) =
      e₁ * starRingEnd ℂ e₂ := by
  calc (2 * (e₁ * g)) * (2 * (starRingEnd ℂ e₂ * starRingEnd ℂ g)) / (4 * d)
      = (e₁ * starRingEnd ℂ e₂) * (4 * (g * starRingEnd ℂ g) / (4 * d)) := by ring
    _ = e₁ * starRingEnd ℂ e₂ := by rw [hg, div_self (mul_ne_zero (by norm_num) hd), mul_one]

/-- Exact Gauss-sum product-ratio identity for odd $q$ and $\gcd(|p|, q) = 1$:
$G(-p, m + 1, q)\,\overline{G(-p, m, q)} / q = \exp(i\,\vartheta_{q,m}(p))$. -/
theorem genQuadGaussSum_mul_conj_div_of_odd {q : ℕ} (hq : Odd q) {p : ℤ}
    (hp : Nat.Coprime p.natAbs q) (m : ℤ) :
    GaussSum.genQuadGaussSum (-p) (m + 1) (q : ℤ) *
        starRingEnd ℂ (GaussSum.genQuadGaussSum (-p) m (q : ℤ)) / (q : ℂ) =
      Complex.exp ((polygonPhasePlanar q m p : ℂ) * I) := by
  have : NeZero q := ⟨hq.pos.ne'⟩
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.pos.ne'
  have hneg : Nat.Coprime (-p).natAbs q := by rwa [Int.natAbs_neg]
  have hinv := mul_modularPhi_of_odd hq hp
  let φ : ℤ := (modularPhi q p : ℤ)
  have hs1 : (2 * ((-p : ℤ) : ZMod q)) * ((-2 * φ * (m + 1) : ℤ) : ZMod q) =
      ((m + 1 : ℤ) : ZMod q) := by
    dsimp only [φ]; push_cast at hinv ⊢; linear_combination ((m : ZMod q) + 1) * hinv
  have hs0 : (2 * ((-p : ℤ) : ZMod q)) * ((-2 * φ * m : ℤ) : ZMod q) = (m : ZMod q) := by
    dsimp only [φ]; push_cast at hinv ⊢; linear_combination (m : ZMod q) * hinv
  rw [genQuadGaussSum_complete_square hs1, genQuadGaussSum_complete_square hs0, map_mul]
  have hnorm0 : GaussSum.genQuadGaussSum (-p) 0 (q : ℤ) *
      starRingEnd ℂ (GaussSum.genQuadGaussSum (-p) 0 (q : ℤ)) = (q : ℂ) := by
    rw [gaussSum_mul_conj_of_norm (GaussSum.norm_genQuadGaussSum_of_odd 0 hq hneg),
      Real.sq_sqrt (Nat.cast_nonneg q), ofReal_natCast]
  rw [exp_norm_mul_conj_div hqC hnorm0, modAddExp_mul_neg,
    show -(-p) * (-2 * φ * (m + 1)) ^ 2 - -(-p) * (-2 * φ * m) ^ 2 =
      (4 * p * φ) * (φ * (2 * m + 1)) by ring]
  trans GaussSum.modAddExp (q : ℤ) (φ * (2 * m + 1))
  · refine GaussSum.modAddExp_congr (Int.natCast_ne_zero.mpr hq.pos.ne') ?_
    rw [← ZMod.intCast_eq_intCast_iff]
    dsimp only [φ]; push_cast at hinv ⊢
    linear_combination (modularPhi q p : ZMod q) * (2 * (m : ZMod q) + 1) * hinv
  · rw [GaussSum.modAddExp_def, polygonPhasePlanar_def, polygonPhaseTheta_of_odd hq]
    congr 1; dsimp only [φ]; push_cast; ring

/-- Concrete witness at $q = 5, p = 1, m = 0$ distinguishing $(4 p)^{-1} \bmod q$ from
$p^{-1} \bmod q$ in the odd-$q$ Gauss-sum phase increment: $\phi_5(1) = 4$ whereas
$1^{-1} \equiv 1 \pmod{5}$, and $\Im[G(-1, 1, 5)\,\overline{G(-1, 0, 5)} / 5] = \sin(8\pi / 5) \ne
\sin(2\pi / 5)$. -/
theorem erratum_odd_gauss_inverse_four_counterexample :
    modularPhi 5 1 = 4 ∧
      (((1 : ℤ) : ZMod 5)⁻¹).val = 1 ∧
      (GaussSum.genQuadGaussSum (-1) 1 5 *
        starRingEnd ℂ (GaussSum.genQuadGaussSum (-1) 0 5) / (5 : ℂ)).im =
        Real.sin (2 * Real.pi * 4 / 5) ∧
      (GaussSum.genQuadGaussSum (-1) 1 5 *
        starRingEnd ℂ (GaussSum.genQuadGaussSum (-1) 0 5) / (5 : ℂ)).im ≠
        Real.sin (2 * Real.pi * 1 / 5) := by
  have hodd5 : Odd 5 := ⟨2, by ring⟩
  have hphi : modularPhi 5 1 = 4 :=
    modularPhi_eq_of_odd_mul_eq_one hodd5 (by decide) (by decide)
  have hinv1 : (((1 : ℤ) : ZMod 5)⁻¹).val = 1 :=
    (zmod_unique_inv_in_range (n := 5) (a := 1) (x := 1) (by decide) (by decide)).symm
  have hprod := genQuadGaussSum_mul_conj_div_of_odd hodd5 (p := 1) (by decide) 0
  have htheta : polygonPhasePlanar 5 0 1 = 2 * Real.pi * 4 / 5 := by
    rw [polygonPhasePlanar_def, polygonPhaseTheta_of_odd hodd5, hphi]; push_cast; ring
  have him :
      (GaussSum.genQuadGaussSum (-1) 1 5 *
        starRingEnd ℂ (GaussSum.genQuadGaussSum (-1) 0 5) / (5 : ℂ)).im =
        Real.sin (2 * Real.pi * 4 / 5) := by
    have hcast : GaussSum.genQuadGaussSum (-1) 1 5 *
        starRingEnd ℂ (GaussSum.genQuadGaussSum (-1) 0 5) / (5 : ℂ) =
        Complex.exp ((polygonPhasePlanar 5 0 1 : ℂ) * I) := by simpa using hprod
    rw [hcast, Complex.exp_ofReal_mul_I_im, htheta]
  refine ⟨hphi, hinv1, him, ?_⟩
  rw [him]
  have hneg_sin : Real.sin (2 * Real.pi * 4 / 5) = -Real.sin (2 * Real.pi * 1 / 5) := by
    rw [show 2 * Real.pi * 4 / 5 = -(2 * Real.pi * 1 / 5) + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_neg]
  have hpos_sin : 0 < Real.sin (2 * Real.pi * 1 / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  linarith

/-- Exact Gauss-sum product-ratio identity for $q \equiv 2 \pmod{4}$ and $\gcd(|p|, q) = 1$:
$G(-p, 2 m + 1, q)\,\overline{G(-p, 2 m - 1, q)} / (2 q) = \exp(i\,\vartheta_{q,m}(p))$. -/
theorem genQuadGaussSum_mul_conj_div_of_mod_four_eq_two {q : ℕ} (hq : q % 4 = 2) {p : ℤ}
    (hp : Nat.Coprime p.natAbs q) (m : ℤ) :
    GaussSum.genQuadGaussSum (-p) (2 * m + 1) (q : ℤ) *
        starRingEnd ℂ (GaussSum.genQuadGaussSum (-p) (2 * m - 1) (q : ℤ)) / (2 * (q : ℂ)) =
      Complex.exp ((polygonPhasePlanar q m p : ℂ) * I) := by
  let q' : ℕ := q / 2
  have hq_eq : 2 * q' = q := by dsimp only [q']; omega
  have hq'_odd : Odd q' := Nat.odd_iff.mpr (by dsimp only [q']; omega)
  have : NeZero q' := ⟨hq'_odd.pos.ne'⟩
  have hq'C : (q' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq'_odd.pos.ne'
  have hcop2 : Nat.Coprime 2 q' := Nat.coprime_two_left.mpr hq'_odd
  have hp_odd : Odd p := Int.natAbs_odd.mp (Nat.coprime_two_right.mp
    (hp.coprime_dvd_right ⟨q', hq_eq.symm⟩))
  have hg2 (b : ℤ) (hb : Odd b) :
      GaussSum.genQuadGaussSum (-p * (q' : ℤ)) b 2 = 2 := by
    rw [GaussSum.genQuadGaussSum_def, show (2 : ℤ).natAbs = 2 from rfl,
      sum_range_succ, sum_range_one]
    simp only [Nat.cast_zero, Nat.cast_one, Int.cast_zero, zero_pow two_ne_zero, one_pow,
      mul_zero, mul_one, add_zero, zero_div, exp_zero]
    have hodd_prod : Odd (-p * (q' : ℤ)) := hp_odd.neg.mul ((Int.odd_natCast q').mpr hq'_odd)
    obtain ⟨k, hk⟩ := hodd_prod.add_odd hb
    rw [hk, show 2 * π * I * ((k + k : ℤ) : ℂ) / ((2 : ℤ) : ℂ) = (k : ℂ) * (2 * π * I) by
        push_cast; ring, exp_int_mul_two_pi_mul_I]
    norm_num
  have hsplit (b : ℤ) (hb : Odd b) :
      GaussSum.genQuadGaussSum (-p) b (q : ℤ) =
        2 * GaussSum.genQuadGaussSum (-2 * p) b (q' : ℤ) := by
    rw [← hq_eq, GaussSum.genQuadGaussSum_mul_right_nat (-p) b hcop2,
      show ((2 : ℕ) : ℤ) = 2 from rfl, hg2 b hb, show -p * 2 = -2 * p by ring]
  rw [hsplit (2 * m + 1) ⟨m, by ring⟩, hsplit (2 * m - 1) ⟨m - 1, by ring⟩, map_mul, map_ofNat]
  have h2p_cop : Nat.Coprime (-2 * p).natAbs q' := by
    rw [show -2 * p = -(2 * p) by ring, Int.natAbs_neg, Int.natAbs_mul,
      show (2 : ℤ).natAbs = 2 from rfl]
    exact hcop2.mul_left (hp.coprime_dvd_right ⟨2, by rw [mul_comm, hq_eq]⟩)
  have hinv1 := mul_modularPhi1_of_mod_four_eq_two hq hp
  have h8phi := eight_mul_modularPhi1_eq_modularPhi hq hp
  let φ₁ : ℤ := (modularPhi1 q p : ℤ)
  let φ : ℤ := (modularPhi q p : ℤ)
  have hs_plus :
      (2 * ((-2 * p : ℤ) : ZMod q')) * ((-2 * φ₁ * (2 * m + 1) : ℤ) : ZMod q') =
        ((2 * m + 1 : ℤ) : ZMod q') := by
    dsimp only [q', φ₁]; push_cast at hinv1 ⊢
    linear_combination (2 * (m : ZMod (q / 2)) + 1) * hinv1
  have hs_minus :
      (2 * ((-2 * p : ℤ) : ZMod q')) * ((-2 * φ₁ * (2 * m - 1) : ℤ) : ZMod q') =
        ((2 * m - 1 : ℤ) : ZMod q') := by
    dsimp only [q', φ₁]; push_cast at hinv1 ⊢
    linear_combination (2 * (m : ZMod (q / 2)) - 1) * hinv1
  rw [genQuadGaussSum_complete_square hs_plus, genQuadGaussSum_complete_square hs_minus, map_mul]
  have hnorm0 : GaussSum.genQuadGaussSum (-2 * p) 0 (q' : ℤ) *
      starRingEnd ℂ (GaussSum.genQuadGaussSum (-2 * p) 0 (q' : ℤ)) = (q' : ℂ) := by
    rw [gaussSum_mul_conj_of_norm (GaussSum.norm_genQuadGaussSum_of_odd 0 hq'_odd h2p_cop),
      Real.sq_sqrt (Nat.cast_nonneg q'), ofReal_natCast]
  have hqC_eq : 2 * (q : ℂ) = 4 * (q' : ℂ) := by rw [← hq_eq]; push_cast; ring
  rw [hqC_eq, two_exp_norm_mul_conj_div hq'C hnorm0, modAddExp_mul_neg,
    show -(-2 * p) * (-2 * φ₁ * (2 * m + 1)) ^ 2 - -(-2 * p) * (-2 * φ₁ * (2 * m - 1)) ^ 2 =
      (8 * p * φ₁) * (8 * φ₁ * m) by ring]
  trans GaussSum.modAddExp (q' : ℤ) (φ * m)
  · refine GaussSum.modAddExp_congr (Int.natCast_ne_zero.mpr hq'_odd.pos.ne') ?_
    rw [← ZMod.intCast_eq_intCast_iff]
    dsimp only [q', φ₁, φ]; push_cast at hinv1 h8phi ⊢
    linear_combination (8 * (modularPhi1 q p : ZMod (q / 2)) * (m : ZMod (q / 2))) * hinv1 +
      (m : ZMod (q / 2)) * h8phi
  · rw [GaussSum.modAddExp_def, polygonPhasePlanar_def, polygonPhaseTheta_of_mod_four_eq_two hq]
    congr 1; dsimp only [φ, q']; rw [Int.cast_natCast]; push_cast; ring

/-- Auxiliary $\phi_1$-form of the Gauss-sum product-ratio identity when $q \equiv 2 \pmod{4}$ and
$\gcd(|p|, q) = 1$:
$G(-p, 2 m + 1, q)\,\overline{G(-p, 2 m - 1, q)} / (2 q) = \exp(32 \pi i \phi_1(p) m / q)$. -/
theorem genQuadGaussSum_mul_conj_div_of_mod_four_eq_two_phi1 {q : ℕ} (hq : q % 4 = 2) {p : ℤ}
    (hp : Nat.Coprime p.natAbs q) (m : ℤ) :
    GaussSum.genQuadGaussSum (-p) (2 * m + 1) (q : ℤ) *
        starRingEnd ℂ (GaussSum.genQuadGaussSum (-p) (2 * m - 1) (q : ℤ)) / (2 * (q : ℂ)) =
      Complex.exp ((32 * Real.pi * (modularPhi1 q p : ℝ) * (m : ℝ) / (q : ℝ) : ℂ) * I) := by
  rw [genQuadGaussSum_mul_conj_div_of_mod_four_eq_two hq hp m]
  let q' : ℕ := q / 2
  have hq_eq : 2 * q' = q := by dsimp only [q']; omega
  have hq'_pos : 0 < q' := by dsimp only [q']; omega
  have hq'C : (q' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq'_pos.ne'
  have h8phi := eight_mul_modularPhi1_eq_modularPhi hq hp
  have hcongr : (8 * (modularPhi1 q p : ℤ) * m : ℤ) ≡ (modularPhi q p : ℤ) * m [ZMOD (q' : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]; dsimp only [q']; push_cast
    linear_combination (m : ZMod (q / 2)) * h8phi
  have hexp := GaussSum.modAddExp_congr (Int.natCast_ne_zero.mpr hq'_pos.ne') hcongr.symm
  rw [GaussSum.modAddExp_def, GaussSum.modAddExp_def] at hexp
  refine Eq.trans ?_ (hexp.trans ?_)
  · rw [polygonPhasePlanar_def, polygonPhaseTheta_of_mod_four_eq_two hq]
    congr 1; dsimp only [q']; rw [Int.cast_natCast]; push_cast; ring
  · congr 1; rw [← hq_eq]; push_cast; field_simp; ring

/-- Exact Gauss-sum product-ratio identity for $q > 0$, $q \equiv 0 \pmod{4}$, and
$\gcd(|p|, q) = 1$:
$G(-p, 2 m + 2, q)\,\overline{G(-p, 2 m, q)} / (2 q) = \exp(i\,\vartheta_{q,m}(p))$. -/
theorem genQuadGaussSum_mul_conj_div_of_mod_four_eq_zero {q : ℕ} (hq_pos : 0 < q) (hq : q % 4 = 0)
    {p : ℤ} (hp : Nat.Coprime p.natAbs q) (m : ℤ) :
    GaussSum.genQuadGaussSum (-p) (2 * m + 2) (q : ℤ) *
        starRingEnd ℂ (GaussSum.genQuadGaussSum (-p) (2 * m) (q : ℤ)) / (2 * (q : ℂ)) =
      Complex.exp ((polygonPhasePlanar q m p : ℂ) * I) := by
  have : NeZero q := ⟨hq_pos.ne'⟩
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  have hneg : Nat.Coprime (-p).natAbs q := by rwa [Int.natAbs_neg]
  have hinv := mul_modularPhi_of_mod_four_eq_zero hq_pos hq hp
  let φ : ℤ := (modularPhi q p : ℤ)
  have hs1 : (2 * ((-p : ℤ) : ZMod q)) * ((-φ * (m + 1) : ℤ) : ZMod q) =
      ((2 * m + 2 : ℤ) : ZMod q) := by
    dsimp only [φ]; push_cast at hinv ⊢; linear_combination 2 * ((m : ZMod q) + 1) * hinv
  have hs0 : (2 * ((-p : ℤ) : ZMod q)) * ((-φ * m : ℤ) : ZMod q) = ((2 * m : ℤ) : ZMod q) := by
    dsimp only [φ]; push_cast at hinv ⊢; linear_combination 2 * (m : ZMod q) * hinv
  rw [genQuadGaussSum_complete_square hs1, genQuadGaussSum_complete_square hs0, map_mul]
  have hnorm0 : GaussSum.genQuadGaussSum (-p) 0 (q : ℤ) *
      starRingEnd ℂ (GaussSum.genQuadGaussSum (-p) 0 (q : ℤ)) = 2 * (q : ℂ) := by
    have heven : Even q := Nat.even_iff.mpr (by omega)
    have hhalf : ((q : ℤ) / 2) % 2 = (0 : ℤ) % 2 := by omega
    rw [gaussSum_mul_conj_of_norm
      (GaussSum.norm_genQuadGaussSum_of_even_of_half_modEq heven hneg hhalf),
      Real.sq_sqrt (by positivity)]; push_cast; ring
  rw [exp_norm_mul_conj_div (mul_ne_zero two_ne_zero hqC) hnorm0, modAddExp_mul_neg,
    show -(-p) * (-φ * (m + 1)) ^ 2 - -(-p) * (-φ * m) ^ 2 = (p * φ) * (φ * (2 * m + 1)) by ring]
  trans GaussSum.modAddExp (q : ℤ) (φ * (2 * m + 1))
  · refine GaussSum.modAddExp_congr (Int.natCast_ne_zero.mpr hq_pos.ne') ?_
    rw [← ZMod.intCast_eq_intCast_iff]
    dsimp only [φ]; push_cast at hinv ⊢
    linear_combination (modularPhi q p : ZMod q) * (2 * (m : ZMod q) + 1) * hinv
  · rw [GaussSum.modAddExp_def, polygonPhasePlanar_def, polygonPhaseTheta_of_mod_four_eq_zero hq]
    congr 1; dsimp only [φ]; push_cast; ring

/-- Normalization counterexample at $q = 4, p = 1, m = 0$: dividing
$G(-1, 2, 4)\,\overline{G(-1, 0, 4)}$ by $q = 4$ rather than $2 q = 8$ gives imaginary part $2$,
whereas $\sin(\vartheta_{4,0}(1)) = 1$. -/
theorem genQuadGaussSum_mul_conj_div_four_im_eq_two :
    (GaussSum.genQuadGaussSum (-1) 2 4 *
        starRingEnd ℂ (GaussSum.genQuadGaussSum (-1) 0 4) / (4 : ℂ)).im = 2 ∧
      Real.sin (polygonPhasePlanar 4 0 1) = 1 := by
  have hprod := genQuadGaussSum_mul_conj_div_of_mod_four_eq_zero (q := 4) (p := 1)
    (by decide) rfl (by decide) 0
  have hphi : modularPhi 4 1 = 1 :=
    modularPhi_eq_of_mod_four_eq_zero_mul_eq_one rfl (by decide) (by decide)
  have htheta : polygonPhasePlanar 4 0 1 = Real.pi / 2 := by
    rw [polygonPhasePlanar_def, polygonPhaseTheta_of_mod_four_eq_zero (q := 4) rfl, hphi]
    push_cast; ring
  have h8 : GaussSum.genQuadGaussSum (-1) 2 4 *
      starRingEnd ℂ (GaussSum.genQuadGaussSum (-1) 0 4) / (4 : ℂ) =
      2 * Complex.exp ((polygonPhasePlanar 4 0 1 : ℂ) * I) := by
    calc GaussSum.genQuadGaussSum (-1) 2 4 *
          starRingEnd ℂ (GaussSum.genQuadGaussSum (-1) 0 4) / (4 : ℂ)
        = 2 * (GaussSum.genQuadGaussSum (-1) (2 * 0 + 2) ((4 : ℕ) : ℤ) *
            starRingEnd ℂ (GaussSum.genQuadGaussSum (-1) (2 * 0) ((4 : ℕ) : ℤ)) /
            (2 * ((4 : ℕ) : ℂ))) := by push_cast; ring
      _ = 2 * Complex.exp ((polygonPhasePlanar 4 0 1 : ℂ) * I) := by rw [hprod]
  rw [h8, htheta, show ((Real.pi / 2 : ℝ) : ℂ) * I = Real.pi / 2 * I by push_cast; ring,
    Complex.exp_pi_div_two_mul_I]
  exact ⟨by norm_num, Real.sin_pi_div_two⟩

/-- Torsion-shifted helical corner angle $\zeta_k := \theta_k + k \theta_0 / q \in \mathbb{R}$ at
corner index $k \in \mathbb{Z}$. -/
noncomputable def helicalCornerAngle (p : ℤ) (q : ℕ) (θ₀ : ℝ) (k : ℤ) : ℝ :=
  gaussCornerAngle p q k + (k : ℝ) * θ₀ / (q : ℝ)

/-- Defining formula for `helicalCornerAngle`. -/
theorem helicalCornerAngle_def (p : ℤ) (q : ℕ) (θ₀ : ℝ) (k : ℤ) :
    helicalCornerAngle p q θ₀ k = gaussCornerAngle p q k + (k : ℝ) * θ₀ / (q : ℝ) := by
  rfl

private lemma exp_arg_diff_eq_ratio {z₁ z₂ : ℂ} {r : ℝ} (hr : 0 < r)
    (hn₁ : ‖z₁‖ = r) (hn₂ : ‖z₂‖ = r) :
    Complex.exp (((Complex.arg z₁ - Complex.arg z₂ : ℝ) : ℂ) * I) =
      z₁ * starRingEnd ℂ z₂ / ((r ^ 2 : ℝ) : ℂ) := by
  symm
  have hr2 : ((r ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (pow_ne_zero 2 hr.ne')
  have hz₁ : z₁ = (r : ℂ) * Complex.exp ((Complex.arg z₁ : ℂ) * I) := by
    rw [← hn₁, Complex.norm_mul_exp_arg_mul_I]
  have hz₂ : z₂ = (r : ℂ) * Complex.exp ((Complex.arg z₂ : ℂ) * I) := by
    rw [← hn₂, Complex.norm_mul_exp_arg_mul_I]
  conv_lhs => rw [hz₁, hz₂]
  rw [map_mul, conj_ofReal, ← Complex.exp_conj,
    show starRingEnd ℂ ((Complex.arg z₂ : ℂ) * I) = -((Complex.arg z₂ : ℂ) * I) by
      simp [conj_ofReal]]
  calc (r : ℂ) * Complex.exp ((Complex.arg z₁ : ℂ) * I) *
        ((r : ℂ) * Complex.exp (-((Complex.arg z₂ : ℂ) * I))) / ((r ^ 2 : ℝ) : ℂ)
      = (((r ^ 2 : ℝ) : ℂ) / ((r ^ 2 : ℝ) : ℂ)) *
          (Complex.exp ((Complex.arg z₁ : ℂ) * I) *
            Complex.exp (-((Complex.arg z₂ : ℂ) * I))) := by push_cast; ring
    _ = Complex.exp (((Complex.arg z₁ - Complex.arg z₂ : ℝ) : ℂ) * I) := by
        rw [div_self hr2, one_mul, ← Complex.exp_add]; congr 1; push_cast; ring

/-- Universal exponential phase-increment identity across active corners: for all $q > 0$,
$\gcd(|p|, q) = 1$, $m \in \mathbb{Z}$, and $\theta_0 \in \mathbb{R}$,
$\exp(i(\zeta_{k_{m+1}} - \zeta_{k_m})) = \exp(i\,\vartheta_{q,m}^\theta(p))$. -/
theorem exp_helicalCornerAngle_diff {q : ℕ} (hq : 0 < q) {p : ℤ} (hp : Nat.Coprime p.natAbs q)
    (m : ℤ) (θ₀ : ℝ) :
    Complex.exp
        (((helicalCornerAngle p q θ₀ (activeCornerIndex q (m + 1)) -
            helicalCornerAngle p q θ₀ (activeCornerIndex q m) : ℝ) : ℂ) * I) =
      Complex.exp ((polygonPhaseTheta q m θ₀ p : ℂ) * I) := by
  have hneg : Nat.Coprime (-p).natAbs q := by rwa [Int.natAbs_neg]
  have hplanar :
      Complex.exp
          (((gaussCornerAngle p q (activeCornerIndex q (m + 1)) -
              gaussCornerAngle p q (activeCornerIndex q m) : ℝ) : ℂ) * I) =
        Complex.exp ((polygonPhasePlanar q m p : ℂ) * I) := by
    rw [gaussCornerAngle_def, gaussCornerAngle_def]
    by_cases h1 : q % 2 = 1
    · have hodd : Odd q := Nat.odd_iff.mpr h1
      have hsq : ((Real.sqrt q ^ 2 : ℝ) : ℂ) = (q : ℂ) := by
        rw [Real.sq_sqrt (Nat.cast_nonneg q), ofReal_natCast]
      rw [activeCornerIndex_of_odd hodd, activeCornerIndex_of_odd hodd,
        exp_arg_diff_eq_ratio (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq))
          (GaussSum.norm_genQuadGaussSum_of_odd (m + 1) hodd hneg)
          (GaussSum.norm_genQuadGaussSum_of_odd m hodd hneg),
        hsq, genQuadGaussSum_mul_conj_div_of_odd hodd hp m]
    · have heven : Even q := Nat.even_iff.mpr (by omega)
      have hpos2q : 0 < (2 * (q : ℝ)) := by positivity
      have hsq : ((Real.sqrt (2 * q) ^ 2 : ℝ) : ℂ) = 2 * (q : ℂ) := by
        rw [Real.sq_sqrt hpos2q.le]; push_cast; ring
      by_cases h2 : q % 4 = 2
      · rw [activeCornerIndex_of_mod_four_eq_two h2, activeCornerIndex_of_mod_four_eq_two h2,
          show 2 * (m + 1) - 1 = 2 * m + 1 by ring,
          exp_arg_diff_eq_ratio (Real.sqrt_pos.mpr hpos2q)
            (GaussSum.norm_genQuadGaussSum_of_even_of_half_modEq heven hneg (by omega))
            (GaussSum.norm_genQuadGaussSum_of_even_of_half_modEq heven hneg (by omega)),
          hsq, genQuadGaussSum_mul_conj_div_of_mod_four_eq_two h2 hp m]
      · have h0 : q % 4 = 0 := by omega
        rw [activeCornerIndex_of_mod_four_eq_zero h0, activeCornerIndex_of_mod_four_eq_zero h0,
          show 2 * (m + 1) = 2 * m + 2 by ring,
          exp_arg_diff_eq_ratio (Real.sqrt_pos.mpr hpos2q)
            (GaussSum.norm_genQuadGaussSum_of_even_of_half_modEq heven hneg (by omega))
            (GaussSum.norm_genQuadGaussSum_of_even_of_half_modEq heven hneg (by omega)),
          hsq, genQuadGaussSum_mul_conj_div_of_mod_four_eq_zero hq h0 hp m]
  let sh : ℝ := ((activeCornerIndex q (m + 1) - activeCornerIndex q m : ℤ) : ℝ) * θ₀ / (q : ℝ)
  have hdiff :
      helicalCornerAngle p q θ₀ (activeCornerIndex q (m + 1)) -
          helicalCornerAngle p q θ₀ (activeCornerIndex q m) =
        (gaussCornerAngle p q (activeCornerIndex q (m + 1)) -
          gaussCornerAngle p q (activeCornerIndex q m)) + sh := by
    dsimp only [sh]; rw [helicalCornerAngle_def, helicalCornerAngle_def]; push_cast; ring
  rw [hdiff, polygonPhaseTheta_eq_planar_add_shift hq m θ₀ p, ofReal_add, add_mul,
    Complex.exp_add, hplanar, ← Complex.exp_add, ← add_mul, ← ofReal_add]

/-- Universal sine phase-increment identity across active corners: for all $q > 0$,
$\gcd(|p|, q) = 1$, $m \in \mathbb{Z}$, and $\theta_0 \in \mathbb{R}$,
$\sin(\zeta_{k_{m+1}} - \zeta_{k_m}) = \sin(\vartheta_{q,m}^\theta(p))$. -/
theorem sin_helicalCornerAngle_diff {q : ℕ} (hq : 0 < q) {p : ℤ} (hp : Nat.Coprime p.natAbs q)
    (m : ℤ) (θ₀ : ℝ) :
    Real.sin
        (helicalCornerAngle p q θ₀ (activeCornerIndex q (m + 1)) -
          helicalCornerAngle p q θ₀ (activeCornerIndex q m)) =
      Real.sin (polygonPhaseTheta q m θ₀ p) := by
  simpa only [Complex.exp_ofReal_mul_I_im] using
    congrArg Complex.im (exp_helicalCornerAngle_diff hq hp m θ₀)

/-- Universal cosine phase-increment identity across active corners: for all $q > 0$,
$\gcd(|p|, q) = 1$, $m \in \mathbb{Z}$, and $\theta_0 \in \mathbb{R}$,
$\cos(\zeta_{k_{m+1}} - \zeta_{k_m}) = \cos(\vartheta_{q,m}^\theta(p))$. -/
theorem cos_helicalCornerAngle_diff {q : ℕ} (hq : 0 < q) {p : ℤ} (hp : Nat.Coprime p.natAbs q)
    (m : ℤ) (θ₀ : ℝ) :
    Real.cos
        (helicalCornerAngle p q θ₀ (activeCornerIndex q (m + 1)) -
          helicalCornerAngle p q θ₀ (activeCornerIndex q m)) =
      Real.cos (polygonPhaseTheta q m θ₀ p) := by
  simpa only [Complex.exp_ofReal_mul_I_re] using
    congrArg Complex.re (exp_helicalCornerAngle_diff hq hp m θ₀)

end Papers.arxiv_2311_01611
