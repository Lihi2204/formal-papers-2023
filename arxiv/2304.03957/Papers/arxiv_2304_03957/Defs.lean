module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilda Rech Bansimba, Regis Freguin
   Babindamana, Basile Guy R. Bossoto, "A Continued Fraction-Hyperbola based Attack on RSA
   cryptosystem", arXiv:2304.03957 (v1), https://arxiv.org/abs/2304.03957v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.NumberTheory.Divisors

import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hyperbola Lattice Structures and RSA Cryptosystem Definitions

This module defines the integer hyperbola sets $\mathcal{B}_n(x, y)|_{\mathbb{Z}}$ and
$\mathcal{B}_n(x, y)|_{x \ge 4n}$, the divisor bijection for upper-branch lattice points,
scaling homomorphisms, the rational chord-addition law on the hyperbola, inner-product
orthogonality vectors $X_\alpha = (-\alpha, \alpha + 1)$, the five canonical lattice points
associated with an RSA modulus $n = pq$, reduced coordinate ratios, and the RSA key space
and encryption/decryption maps on $\mathbb{Z}/n\mathbb{Z}$.

## Main declarations

* `Papers.arxiv_2304_03957.hyperbolaIntSet`: integer lattice points on $y^2 = x^2 - 4nx$.
* `Papers.arxiv_2304_03957.hyperbolaUpperSet` / `hyperbolaUpperFinset`: lattice points on
  $y^2 = x^2 - 4nx$ with $x \ge 4n$ and $y \ge 0$.
* `Papers.arxiv_2304_03957.sqDivisorPoint` / `hyperbolaUpperFinset_eq_image_divisors`:
  bijection between $\mathcal{B}_n(x, y)|_{x \ge 4n}$ and divisors $d \mid n^2$ with $d \le n$.
* `Papers.arxiv_2304_03957.hyperbolaScale` / `hyperbolaGroupAdd`: divisor-scaling maps and
  hyperbola addition law.
* `Papers.arxiv_2304_03957.IsRSAModulus`, `rsaPoint0`..`rsaPoint4`, `pointRatio`: RSA
  hyperbola points and reduced coordinate fractions.
* `Papers.arxiv_2304_03957.rsaKeySpace`, `rsaEncrypt`, `rsaDecrypt`,
  `rsaDecrypt_rsaEncrypt`, `rsaEncrypt_rsaDecrypt`: RSA key space and inverse laws on `ZMod n`.

## Source correspondence

* `Attack_Hyperbola_RSA.tex`, lines 113–115, 156–160, 167–186, 209–212, 253–268, 311–314,
  and Section 2.1 (lines 377–386) of `arXiv:2304.03957v1`.

## Formalization Notes

* None in the core definitions of this file; statement discrepancies in downstream theorem items
  are documented in their respective modules and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2304_03957

/-! ### Integer hyperbola sets and divisor parametrization -/

/-- The integer hyperbola $\mathcal{B}_n(x, y)|_{\mathbb{Z}} =
\{(x, y) \in \mathbb{Z}^2 \mid y^2 = x^2 - 4nx\}$. -/
def hyperbolaIntSet (n : ℤ) : Set (ℤ × ℤ) :=
  {P | P.2 ^ 2 = P.1 ^ 2 - 4 * n * P.1}

theorem hyperbolaIntSet_def (n : ℤ) :
    hyperbolaIntSet n = {P | P.2 ^ 2 = P.1 ^ 2 - 4 * n * P.1} := by
  rfl

@[simp]
theorem mem_hyperbolaIntSet_iff {n : ℤ} {P : ℤ × ℤ} :
    P ∈ hyperbolaIntSet n ↔ P.2 ^ 2 = P.1 ^ 2 - 4 * n * P.1 := by
  rfl

/-- The upper nonnegative branch $\mathcal{B}_n(x, y)|_{x \ge 4n} =
\{(x, y) \in \mathbb{Z}^2 \mid 4n \le x,\, 0 \le y,\, y^2 = x^2 - 4nx\}$. -/
def hyperbolaUpperSet (n : ℤ) : Set (ℤ × ℤ) :=
  {P | 4 * n ≤ P.1 ∧ 0 ≤ P.2 ∧ P.2 ^ 2 = P.1 ^ 2 - 4 * n * P.1}

theorem hyperbolaUpperSet_def (n : ℤ) :
    hyperbolaUpperSet n = {P | 4 * n ≤ P.1 ∧ 0 ≤ P.2 ∧ P.2 ^ 2 = P.1 ^ 2 - 4 * n * P.1} := by
  rfl

@[simp]
theorem mem_hyperbolaUpperSet_iff {n : ℤ} {P : ℤ × ℤ} :
    P ∈ hyperbolaUpperSet n ↔ 4 * n ≤ P.1 ∧ 0 ≤ P.2 ∧ P.2 ^ 2 = P.1 ^ 2 - 4 * n * P.1 := by
  rfl

/-- Every point of $\mathcal{B}_n(x, y)|_{x \ge 4n}$ lies on $\mathcal{B}_n(x, y)|_{\mathbb{Z}}$. -/
theorem hyperbolaUpperSet_subset_hyperbolaIntSet (n : ℤ) :
    hyperbolaUpperSet n ⊆ hyperbolaIntSet n :=
  fun _ hP ↦ hP.2.2

/-- Completed-square form $(x - 2n)^2 - y^2 = 4n^2$ of the hyperbola equation. -/
theorem mem_hyperbolaIntSet_iff_sq_sub_sq {n : ℤ} {P : ℤ × ℤ} :
    P ∈ hyperbolaIntSet n ↔ (P.1 - 2 * n) ^ 2 - P.2 ^ 2 = 4 * n ^ 2 := by
  rw [mem_hyperbolaIntSet_iff]
  constructor <;> intro h <;> linarith

/-- Finite set of upper-branch hyperbola lattice points for a positive integer modulus $n$. -/
def hyperbolaUpperFinset (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (4 * (n : ℤ)) (((n : ℤ) + 1) ^ 2) ×ˢ Finset.Icc 0 ((n : ℤ) ^ 2 - 1)).filter
    fun P ↦ P.2 ^ 2 = P.1 ^ 2 - 4 * (n : ℤ) * P.1

theorem hyperbolaUpperFinset_def (n : ℕ) :
    hyperbolaUpperFinset n =
      (Finset.Icc (4 * (n : ℤ)) (((n : ℤ) + 1) ^ 2) ×ˢ Finset.Icc 0 ((n : ℤ) ^ 2 - 1)).filter
        fun P ↦ P.2 ^ 2 = P.1 ^ 2 - 4 * (n : ℤ) * P.1 := by
  rfl

private lemma even_factors_of_mem_hyperbolaUpperSet {n : ℕ} (hn : 1 ≤ n) {P : ℤ × ℤ}
    (hP : P ∈ hyperbolaUpperSet (n : ℤ)) :
    ∃ d₁ d₂ : ℕ, 1 ≤ d₁ ∧ d₁ ≤ n ∧ d₁ * d₂ = n ^ 2 ∧
      P.1 = (d₁ : ℤ) + (d₂ : ℤ) + 2 * (n : ℤ) ∧ P.2 = (d₂ : ℤ) - (d₁ : ℤ) := by
  rcases hP with ⟨hx, hy, heq⟩
  set u : ℤ := P.1 - 2 * (n : ℤ) - P.2
  set v : ℤ := P.1 - 2 * (n : ℤ) + P.2
  have huv : u * v = 4 * (n : ℤ) ^ 2 := by
    dsimp [u, v]
    linarith
  have hsum_pos : 0 < u + v := by
    dsimp [u, v]
    have hn_pos : (0 : ℤ) < n := by exact_mod_cast hn
    linarith
  have hprod_pos : 0 < u * v := by
    rw [huv]
    have hn_pos : (0 : ℤ) < n := by exact_mod_cast hn
    positivity
  have hu_pos : 0 < u := by
    by_contra hle
    push Not at hle
    have hv_pos : 0 < v := by linarith
    have : u * v ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hv_pos.le
    linarith
  have huv_le : u ≤ v := by
    dsimp [u, v]
    linarith
  have hu_even : 2 ∣ u := by
    have hdiff : v - u = 2 * P.2 := by dsimp [u, v]; ring
    by_contra hnot
    have hu_mod : u % 2 = 1 := by omega
    have hv_mod : v % 2 = 1 := by omega
    have hprod_mod : (u * v) % 2 = 1 := by
      rw [Int.mul_emod, hu_mod, hv_mod]
      norm_num
    have hfour_mod : (4 * (n : ℤ) ^ 2) % 2 = 0 := by omega
    omega
  have hv_even : 2 ∣ v := by
    have hdiff : v - u = 2 * P.2 := by dsimp [u, v]; ring
    rcases hu_even with ⟨k, hk⟩
    exact ⟨k + P.2, by linarith⟩
  rcases hu_even with ⟨a, ha⟩
  rcases hv_even with ⟨b, hb⟩
  have ha_pos : 1 ≤ a := by omega
  have hab_le : a ≤ b := by omega
  have hab_eq : a * b = (n : ℤ) ^ 2 := by
    have huv_ab : u * v = 4 * (a * b) := by rw [ha, hb]; ring
    linarith
  lift a to ℕ using (by omega)
  lift b to ℕ using (by omega)
  have hab_nat : a * b = n ^ 2 := by exact_mod_cast hab_eq
  have ha_le_n : a ≤ n := by
    nlinarith [hab_nat, show a ≤ b by exact_mod_cast hab_le]
  refine ⟨a, b, by omega, ha_le_n, hab_nat, ?_, ?_⟩
  · have : u + v = 2 * P.1 - 4 * (n : ℤ) := by dsimp [u, v]; ring
    linarith
  · have : v - u = 2 * P.2 := by dsimp [u, v]; ring
    linarith

/-- Membership in `hyperbolaUpperFinset n` agrees with `hyperbolaUpperSet n` for `1 ≤ n`. -/
@[simp]
theorem mem_hyperbolaUpperFinset_iff {n : ℕ} (hn : 1 ≤ n) {P : ℤ × ℤ} :
    P ∈ hyperbolaUpperFinset n ↔ P ∈ hyperbolaUpperSet (n : ℤ) := by
  rw [hyperbolaUpperFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc,
    mem_hyperbolaUpperSet_iff]
  constructor
  · rintro ⟨⟨⟨hx1, _⟩, ⟨hy1, _⟩⟩, heq⟩
    exact ⟨hx1, hy1, heq⟩
  · intro hP
    obtain ⟨d₁, d₂, hd₁_pos, _, hd_mul, hx_eq, hy_eq⟩ := even_factors_of_mem_hyperbolaUpperSet hn hP
    refine ⟨⟨⟨hP.1, ?_⟩, ⟨hP.2.1, ?_⟩⟩, hP.2.2⟩
    · have hd₂_pos : 1 ≤ d₂ := by
        by_contra h0
        have hd₂0 : d₂ = 0 := by omega
        rw [hd₂0, mul_zero] at hd_mul
        omega
      have hsum_le : d₁ + d₂ ≤ n ^ 2 + 1 := by
        have hprod_nonneg : 0 ≤ (d₁ - 1) * (d₂ - 1) := Nat.zero_le _
        zify [hd₁_pos, hd₂_pos] at hprod_nonneg ⊢
        have hd_int : (d₁ : ℤ) * (d₂ : ℤ) = (n : ℤ) ^ 2 := by exact_mod_cast hd_mul
        nlinarith
      have hsum_int : (d₁ : ℤ) + (d₂ : ℤ) ≤ (n : ℤ) ^ 2 + 1 := by exact_mod_cast hsum_le
      linarith
    · have hd₂_le : d₂ ≤ n ^ 2 := by
        have : 1 * d₂ ≤ d₁ * d₂ := Nat.mul_le_mul_right d₂ hd₁_pos
        omega
      have hd₂_int : (d₂ : ℤ) ≤ (n : ℤ) ^ 2 := by exact_mod_cast hd₂_le
      have hd₁_int : (1 : ℤ) ≤ (d₁ : ℤ) := by exact_mod_cast hd₁_pos
      linarith

/-- Coercion of `hyperbolaUpperFinset n` to `Set (ℤ × ℤ)` equals `hyperbolaUpperSet n`
for `1 ≤ n`. -/
theorem coe_hyperbolaUpperFinset {n : ℕ} (hn : 1 ≤ n) :
    (hyperbolaUpperFinset n : Set (ℤ × ℤ)) = hyperbolaUpperSet (n : ℤ) := by
  ext P
  simp [mem_hyperbolaUpperFinset_iff hn]

/-- The upper-branch hyperbola point associated to a divisor $d \mid n^2$ with $d \le n$:
$(d + n^2 / d + 2n,\, n^2 / d - d)$. -/
def sqDivisorPoint (n d : ℕ) : ℤ × ℤ :=
  ((d : ℤ) + ((n ^ 2 / d : ℕ) : ℤ) + 2 * (n : ℤ), ((n ^ 2 / d : ℕ) : ℤ) - (d : ℤ))

theorem sqDivisorPoint_def (n d : ℕ) :
    sqDivisorPoint n d =
      ((d : ℤ) + ((n ^ 2 / d : ℕ) : ℤ) + 2 * (n : ℤ), ((n ^ 2 / d : ℕ) : ℤ) - (d : ℤ)) := by
  rfl

@[simp]
theorem sqDivisorPoint_fst (n d : ℕ) :
    (sqDivisorPoint n d).1 = (d : ℤ) + ((n ^ 2 / d : ℕ) : ℤ) + 2 * (n : ℤ) := by
  rfl

@[simp]
theorem sqDivisorPoint_snd (n d : ℕ) :
    (sqDivisorPoint n d).2 = ((n ^ 2 / d : ℕ) : ℤ) - (d : ℤ) := by
  rfl

/-- Recovering the small divisor $d = (x - 2n - y) / 2$ makes `sqDivisorPoint n` injective on
all divisors of $n^2$. -/
theorem sqDivisorPoint_injOn (n : ℕ) :
    Set.InjOn (sqDivisorPoint n) {d : ℕ | d ∣ n ^ 2} := by
  intro d₁ _ d₂ _ hEq
  have h1 := congr_arg Prod.fst hEq
  have h2 := congr_arg Prod.snd hEq
  simp only [sqDivisorPoint_fst, sqDivisorPoint_snd] at h1 h2
  have hd_int : (d₁ : ℤ) = (d₂ : ℤ) := by linarith
  exact Int.ofNat.inj hd_int

/-- For $1 \le n$, `hyperbolaUpperFinset n` is the injective image of
`{d ∈ divisors (n ^ 2) | d ≤ n}` under `sqDivisorPoint n`. -/
theorem hyperbolaUpperFinset_eq_image_divisors {n : ℕ} (hn : 1 ≤ n) :
    hyperbolaUpperFinset n =
      ((Nat.divisors (n ^ 2)).filter (· ≤ n)).image (sqDivisorPoint n) := by
  ext P
  rw [mem_hyperbolaUpperFinset_iff hn, Finset.mem_image]
  constructor
  · intro hP
    obtain ⟨d₁, d₂, hd₁_pos, hd₁_le, hd_mul, hx, hy⟩ := even_factors_of_mem_hyperbolaUpperSet hn hP
    refine ⟨d₁, ?_, ?_⟩
    · rw [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨⟨d₂, hd_mul.symm⟩, by positivity⟩, hd₁_le⟩
    · have hdiv : n ^ 2 / d₁ = d₂ := by
        rw [← hd_mul, Nat.mul_div_right d₂ hd₁_pos]
      ext <;> simp [sqDivisorPoint, hdiv, hx, hy]
  · rintro ⟨d, hd, rfl⟩
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    rcases hd with ⟨⟨hd_dvd, hn2_ne⟩, hd_le⟩
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hn2_ne)
    set q := n ^ 2 / d
    have hmul : d * q = n ^ 2 := Nat.mul_div_cancel' hd_dvd
    have hd_le_q : d ≤ q := by nlinarith
    have hsum_ge : 2 * n ≤ d + q := by
      have hsq : 0 ≤ ((q : ℤ) - (d : ℤ)) ^ 2 := sq_nonneg _
      have hmul_int : (d : ℤ) * (q : ℤ) = (n : ℤ) ^ 2 := by exact_mod_cast hmul
      have hsum_sq : (2 * (n : ℤ)) ^ 2 ≤ ((d : ℤ) + (q : ℤ)) ^ 2 := by linarith
      have hnonneg : (0 : ℤ) ≤ (d : ℤ) + (q : ℤ) := by positivity
      have hn_nonneg : (0 : ℤ) ≤ 2 * (n : ℤ) := by positivity
      have h_int : 2 * (n : ℤ) ≤ (d : ℤ) + (q : ℤ) := by nlinarith
      exact_mod_cast h_int
    rw [mem_hyperbolaUpperSet_iff]
    refine ⟨?_, ?_, ?_⟩
    · simp only [sqDivisorPoint_fst]
      have hsum_int : 2 * (n : ℤ) ≤ (d : ℤ) + (q : ℤ) := by exact_mod_cast hsum_ge
      linarith
    · simp only [sqDivisorPoint_snd]
      have hdq_int : (d : ℤ) ≤ (q : ℤ) := by exact_mod_cast hd_le_q
      linarith
    · simp only [sqDivisorPoint_fst, sqDivisorPoint_snd]
      have hmul_int : (d : ℤ) * (q : ℤ) = (n : ℤ) ^ 2 := by exact_mod_cast hmul
      linarith

/-- Cardinality of `hyperbolaUpperFinset n` equals the number of divisors of $n^2$ that are
at most $n$. -/
theorem card_hyperbolaUpperFinset {n : ℕ} (hn : 1 ≤ n) :
    (hyperbolaUpperFinset n).card = ((Nat.divisors (n ^ 2)).filter (· ≤ n)).card := by
  rw [hyperbolaUpperFinset_eq_image_divisors hn, Finset.card_image_of_injOn]
  intro d₁ hd₁ d₂ hd₂ hEq
  rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
  exact sqDivisorPoint_injOn n hd₁.1.1 hd₂.1.1 hEq

/-- For $1 \le n$, `Set.ncard (hyperbolaUpperSet n)` agrees with `(hyperbolaUpperFinset n).card`. -/
theorem ncard_hyperbolaUpperSet {n : ℕ} (hn : 1 ≤ n) :
    (hyperbolaUpperSet (n : ℤ)).ncard = (hyperbolaUpperFinset n).card := by
  rw [← coe_hyperbolaUpperFinset hn, Set.ncard_coe_finset]

/-! ### Scaling homomorphisms, orthogonality vectors, and hyperbola addition law -/

/-- The scaling homomorphism $f_{i \to \delta}(x, y) = (x (\delta / i),\, y (\delta / i))$ for
a divisor $i \mid \delta$. -/
def hyperbolaScale (i δ : ℕ) (P : ℤ × ℤ) : ℤ × ℤ :=
  (P.1 * ((δ / i : ℕ) : ℤ), P.2 * ((δ / i : ℕ) : ℤ))

theorem hyperbolaScale_def (i δ : ℕ) (P : ℤ × ℤ) :
    hyperbolaScale i δ P = (P.1 * ((δ / i : ℕ) : ℤ), P.2 * ((δ / i : ℕ) : ℤ)) := by
  rfl

@[simp]
theorem hyperbolaScale_fst (i δ : ℕ) (P : ℤ × ℤ) :
    (hyperbolaScale i δ P).1 = P.1 * ((δ / i : ℕ) : ℤ) := by
  rfl

@[simp]
theorem hyperbolaScale_snd (i δ : ℕ) (P : ℤ × ℤ) :
    (hyperbolaScale i δ P).2 = P.2 * ((δ / i : ℕ) : ℤ) := by
  rfl

/-- For $0 < i$, $0 < \delta$, and $i \mid \delta$, `hyperbolaScale i δ` is injective. -/
theorem hyperbolaScale_injective {i δ : ℕ} (hδ : 0 < δ) (hdvd : i ∣ δ) :
    Function.Injective (hyperbolaScale i δ) := by
  have hq_pos : 0 < δ / i := Nat.div_pos (Nat.le_of_dvd hδ hdvd)
    (Nat.pos_of_dvd_of_pos hdvd hδ)
  have hq_ne : ((δ / i : ℕ) : ℤ) ≠ 0 := by positivity
  intro P Q hEq
  have h1 := mul_right_cancel₀ hq_ne (congr_arg Prod.fst hEq)
  have h2 := mul_right_cancel₀ hq_ne (congr_arg Prod.snd hEq)
  exact Prod.ext h1 h2

/-- For $i \mid \delta$, `hyperbolaScale i δ` maps $\mathcal{B}_i(x, y)|_{x \ge 4i}$ into
$\mathcal{B}_\delta(x, y)|_{x \ge 4\delta}$. -/
theorem hyperbolaScale_mem_upperSet {i δ : ℕ} (hdvd : i ∣ δ) {P : ℤ × ℤ}
    (hP : P ∈ hyperbolaUpperSet (i : ℤ)) :
    hyperbolaScale i δ P ∈ hyperbolaUpperSet (δ : ℤ) := by
  rcases hP with ⟨hx, hy, heq⟩
  set k : ℤ := ((δ / i : ℕ) : ℤ)
  have hk_nonneg : 0 ≤ k := Nat.cast_nonneg _
  have hδ_eq : (δ : ℤ) = (i : ℤ) * k := by
    dsimp [k]
    exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
  rw [mem_hyperbolaUpperSet_iff]
  refine ⟨?_, mul_nonneg hy hk_nonneg, ?_⟩
  · simp only [hyperbolaScale_fst, hδ_eq]
    have : 4 * (i : ℤ) * k ≤ P.1 * k := mul_le_mul_of_nonneg_right hx hk_nonneg
    linarith
  · simp only [hyperbolaScale_fst, hyperbolaScale_snd, hδ_eq]
    calc
      (P.2 * k) ^ 2 = P.2 ^ 2 * k ^ 2 := by ring
      _ = (P.1 ^ 2 - 4 * (i : ℤ) * P.1) * k ^ 2 := by rw [heq]
      _ = (P.1 * k) ^ 2 - 4 * ((i : ℤ) * k) * (P.1 * k) := by ring

/-- The orthogonality covector $X_\alpha = (-\alpha, \alpha + 1) \in \mathbb{Z}^2$. -/
def orthogVec (α : ℤ) : ℤ × ℤ :=
  (-α, α + 1)

theorem orthogVec_def (α : ℤ) : orthogVec α = (-α, α + 1) := by
  rfl

@[simp]
theorem orthogVec_fst (α : ℤ) : (orthogVec α).1 = -α := by
  rfl

@[simp]
theorem orthogVec_snd (α : ℤ) : (orthogVec α).2 = α + 1 := by
  rfl

/-- Standard Euclidean dot product $\langle u, v \rangle = u_1 v_1 + u_2 v_2$ on $\mathbb{Z}^2$. -/
def dotProd (u v : ℤ × ℤ) : ℤ :=
  u.1 * v.1 + u.2 * v.2

theorem dotProd_def (u v : ℤ × ℤ) : dotProd u v = u.1 * v.1 + u.2 * v.2 := by
  rfl

@[simp]
theorem dotProd_apply (u v : ℤ × ℤ) : dotProd u v = u.1 * v.1 + u.2 * v.2 := by
  rfl

theorem dotProd_orthogVec (α : ℤ) (P : ℤ × ℤ) :
    dotProd (orthogVec α) P = -α * P.1 + (α + 1) * P.2 := by
  rfl

/-- The additive group law on the hyperbola $y^2 = x^2 - 4nx$ over $\mathbb{Q}$:
$x_{P+Q} = \frac{1}{2n}[(x_P - 2n)(x_Q - 2n) + y_P y_Q] + 2n$,
$y_{P+Q} = \frac{1}{2n}[y_P(x_Q - 2n) + y_Q(x_P - 2n)]$. -/
def hyperbolaGroupAdd (n : ℤ) (P Q : ℤ × ℤ) : ℚ × ℚ :=
  ((((P.1 - 2 * n : ℤ) : ℚ) * ((Q.1 - 2 * n : ℤ) : ℚ) + (P.2 : ℚ) * (Q.2 : ℚ)) /
      (2 * (n : ℚ)) + 2 * (n : ℚ),
    ((P.2 : ℚ) * ((Q.1 - 2 * n : ℤ) : ℚ) + (Q.2 : ℚ) * ((P.1 - 2 * n : ℤ) : ℚ)) /
      (2 * (n : ℚ)))

theorem hyperbolaGroupAdd_def (n : ℤ) (P Q : ℤ × ℤ) :
    hyperbolaGroupAdd n P Q =
      ((((P.1 - 2 * n : ℤ) : ℚ) * ((Q.1 - 2 * n : ℤ) : ℚ) + (P.2 : ℚ) * (Q.2 : ℚ)) /
          (2 * (n : ℚ)) + 2 * (n : ℚ),
        ((P.2 : ℚ) * ((Q.1 - 2 * n : ℤ) : ℚ) + (Q.2 : ℚ) * ((P.1 - 2 * n : ℤ) : ℚ)) /
          (2 * (n : ℚ))) := by
  rfl

/-- Divisor sequence map $\alpha(\tau) = (\tau - 1) / 2$ for odd divisors $\tau \mid n$. -/
def alphaOfDivisor (τ : ℕ) : ℤ :=
  ((τ : ℤ) - 1) / 2

theorem alphaOfDivisor_def (τ : ℕ) : alphaOfDivisor τ = ((τ : ℤ) - 1) / 2 := by
  rfl

/-- Rational hyperbola parametrization
$P(\alpha) = \left(4n \frac{(\alpha + 1)^2}{2\alpha + 1},\,
4n(\alpha + 1)\frac{\alpha}{2\alpha + 1}\right)$. -/
def hyperbolaParamPoint (n : ℕ) (α : ℤ) : ℚ × ℚ :=
  (4 * (n : ℚ) * ((α : ℚ) + 1) ^ 2 / (2 * (α : ℚ) + 1),
    4 * (n : ℚ) * ((α : ℚ) + 1) * (α : ℚ) / (2 * (α : ℚ) + 1))

theorem hyperbolaParamPoint_def (n : ℕ) (α : ℤ) :
    hyperbolaParamPoint n α =
      (4 * (n : ℚ) * ((α : ℚ) + 1) ^ 2 / (2 * (α : ℚ) + 1),
        4 * (n : ℚ) * ((α : ℚ) + 1) * (α : ℚ) / (2 * (α : ℚ) + 1)) := by
  rfl

/-! ### RSA modulus, canonical hyperbola points $P_0, \dots, P_4$, and coordinate ratios -/

/-- Ordered RSA modulus predicate: $n = pq$ where $p, q$ are odd primes with $2 < p < q$. -/
def IsRSAModulus (n p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ 2 < p ∧ p < q ∧ n = p * q

theorem isRSAModulus_def (n p q : ℕ) :
    IsRSAModulus n p q = (p.Prime ∧ q.Prime ∧ 2 < p ∧ p < q ∧ n = p * q) := by
  rfl

@[simp]
theorem isRSAModulus_iff {n p q : ℕ} :
    IsRSAModulus n p q ↔ p.Prime ∧ q.Prime ∧ 2 < p ∧ p < q ∧ n = p * q := by
  rfl

/-- Unordered RSA modulus predicate: $n = pq$ where $p, q$ are distinct odd primes. -/
def IsUnorderedRSAModulus (n p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ 2 < p ∧ 2 < q ∧ p ≠ q ∧ n = p * q

theorem isUnorderedRSAModulus_def (n p q : ℕ) :
    IsUnorderedRSAModulus n p q = (p.Prime ∧ q.Prime ∧ 2 < p ∧ 2 < q ∧ p ≠ q ∧ n = p * q) := by
  rfl

@[simp]
theorem isUnorderedRSAModulus_iff {n p q : ℕ} :
    IsUnorderedRSAModulus n p q ↔ p.Prime ∧ q.Prime ∧ 2 < p ∧ 2 < q ∧ p ≠ q ∧ n = p * q := by
  rfl

theorem IsRSAModulus.isUnorderedRSAModulus {n p q : ℕ} (h : IsRSAModulus n p q) :
    IsUnorderedRSAModulus n p q :=
  ⟨h.1, h.2.1, h.2.2.1, lt_trans h.2.2.1 h.2.2.2.1, ne_of_lt h.2.2.2.1, h.2.2.2.2⟩

/-- Point $P_0 = (4n, 0) \in \mathcal{B}_n(x, y)|_{x \ge 4n}$. -/
def rsaPoint0 (n : ℕ) : ℤ × ℤ :=
  (4 * (n : ℤ), 0)

/-- Point $P_1 = ((p + q)^2,\, q^2 - p^2) \in \mathcal{B}_n(x, y)|_{x \ge 4n}$ for $p < q$. -/
def rsaPoint1 (p q : ℕ) : ℤ × ℤ :=
  (((p : ℤ) + (q : ℤ)) ^ 2, (q : ℤ) ^ 2 - (p : ℤ) ^ 2)

/-- Point $P_2 = (q(p + 1)^2,\, q(p^2 - 1)) \in \mathcal{B}_n(x, y)|_{x \ge 4n}$. -/
def rsaPoint2 (p q : ℕ) : ℤ × ℤ :=
  ((q : ℤ) * ((p : ℤ) + 1) ^ 2, (q : ℤ) * ((p : ℤ) ^ 2 - 1))

/-- Point $P_3 = (p(q + 1)^2,\, p(q^2 - 1)) \in \mathcal{B}_n(x, y)|_{x \ge 4n}$. -/
def rsaPoint3 (p q : ℕ) : ℤ × ℤ :=
  ((p : ℤ) * ((q : ℤ) + 1) ^ 2, (p : ℤ) * ((q : ℤ) ^ 2 - 1))

/-- Point $P_4 = ((n + 1)^2,\, n^2 - 1) \in \mathcal{B}_n(x, y)|_{x \ge 4n}$. -/
def rsaPoint4 (n : ℕ) : ℤ × ℤ :=
  (((n : ℤ) + 1) ^ 2, (n : ℤ) ^ 2 - 1)

@[simp] theorem rsaPoint0_fst (n : ℕ) : (rsaPoint0 n).1 = 4 * (n : ℤ) := by rfl
@[simp] theorem rsaPoint0_snd (n : ℕ) : (rsaPoint0 n).2 = 0 := by rfl
@[simp] theorem rsaPoint1_fst (p q : ℕ) : (rsaPoint1 p q).1 = ((p : ℤ) + (q : ℤ)) ^ 2 := by rfl
@[simp] theorem rsaPoint1_snd (p q : ℕ) : (rsaPoint1 p q).2 = (q : ℤ) ^ 2 - (p : ℤ) ^ 2 := by rfl
@[simp] theorem rsaPoint2_fst (p q : ℕ) : (rsaPoint2 p q).1 = (q : ℤ) * ((p : ℤ) + 1) ^ 2 := by rfl
@[simp] theorem rsaPoint2_snd (p q : ℕ) : (rsaPoint2 p q).2 = (q : ℤ) * ((p : ℤ) ^ 2 - 1) := by rfl
@[simp] theorem rsaPoint3_fst (p q : ℕ) : (rsaPoint3 p q).1 = (p : ℤ) * ((q : ℤ) + 1) ^ 2 := by rfl
@[simp] theorem rsaPoint3_snd (p q : ℕ) : (rsaPoint3 p q).2 = (p : ℤ) * ((q : ℤ) ^ 2 - 1) := by rfl
@[simp] theorem rsaPoint4_fst (n : ℕ) : (rsaPoint4 n).1 = ((n : ℤ) + 1) ^ 2 := by rfl
@[simp] theorem rsaPoint4_snd (n : ℕ) : (rsaPoint4 n).2 = (n : ℤ) ^ 2 - 1 := by rfl

/-- The four-element divisor-generated algebraic subset $\{P_0, P_2, P_3, P_4\}$ of
$\mathcal{B}_n(x, y)|_{x \ge 4n}$. -/
def rsaAlgSubset (n p q : ℕ) : Finset (ℤ × ℤ) :=
  {rsaPoint0 n, rsaPoint2 p q, rsaPoint3 p q, rsaPoint4 n}

theorem rsaAlgSubset_def (n p q : ℕ) :
    rsaAlgSubset n p q = {rsaPoint0 n, rsaPoint2 p q, rsaPoint3 p q, rsaPoint4 n} := by
  rfl

/-- Sequence values $\alpha_0 = 0$, $\alpha_2 = (p - 1)/2$, $\alpha_3 = (q - 1)/2$,
$\alpha_4 = (n - 1)/2$ for an RSA modulus $n = pq$. -/
def rsaAlphaSeq (n p q : ℕ) : ℕ → ℤ
  | 0 => 0
  | 2 => ((p : ℤ) - 1) / 2
  | 3 => ((q : ℤ) - 1) / 2
  | 4 => ((n : ℤ) - 1) / 2
  | _ => 0

@[simp] theorem rsaAlphaSeq_zero (n p q : ℕ) : rsaAlphaSeq n p q 0 = 0 := by rfl
@[simp] theorem rsaAlphaSeq_two (n p q : ℕ) : rsaAlphaSeq n p q 2 = ((p : ℤ) - 1) / 2 := by rfl
@[simp] theorem rsaAlphaSeq_three (n p q : ℕ) : rsaAlphaSeq n p q 3 = ((q : ℤ) - 1) / 2 := by rfl
@[simp] theorem rsaAlphaSeq_four (n p q : ℕ) : rsaAlphaSeq n p q 4 = ((n : ℤ) - 1) / 2 := by rfl

/-- Rational coordinate ratio $x_P / y_P \in \mathbb{Q}$ of a hyperbola point $P = (x_P, y_P)$. -/
def pointRatio (P : ℤ × ℤ) : ℚ :=
  (P.1 : ℚ) / (P.2 : ℚ)

theorem pointRatio_def (P : ℤ × ℤ) : pointRatio P = (P.1 : ℚ) / (P.2 : ℚ) := by
  rfl

@[simp]
theorem pointRatio_apply (P : ℤ × ℤ) : pointRatio P = (P.1 : ℚ) / (P.2 : ℚ) := by
  rfl

/-- Reduced numerator $\alpha_{ik} \in \mathbb{N}$ of $x_P / y_P$. -/
def pointRatioNum (P : ℤ × ℤ) : ℕ :=
  (pointRatio P).num.natAbs

/-- Reduced denominator $\alpha_{jk} \in \mathbb{N}$ of $x_P / y_P$. -/
def pointRatioDen (P : ℤ × ℤ) : ℕ :=
  (pointRatio P).den

theorem pointRatioNum_def (P : ℤ × ℤ) : pointRatioNum P = (pointRatio P).num.natAbs := by
  rfl

theorem pointRatioDen_def (P : ℤ × ℤ) : pointRatioDen P = (pointRatio P).den := by
  rfl

/-- When $x_P > 0$ and $y_P > 0$, `(pointRatioNum P, pointRatioDen P)` are coprime positive
integers representing $x_P / y_P$ in lowest terms. -/
theorem pointRatioNum_div_pointRatioDen {P : ℤ × ℤ} (hx : 0 < P.1) (hy : 0 < P.2) :
    Nat.Coprime (pointRatioNum P) (pointRatioDen P) ∧
      0 < pointRatioNum P ∧ 0 < pointRatioDen P ∧
      ((pointRatioNum P : ℚ) / (pointRatioDen P : ℚ)) = (P.1 : ℚ) / (P.2 : ℚ) := by
  have hq_pos : 0 < pointRatio P := div_pos (Int.cast_pos.mpr hx) (Int.cast_pos.mpr hy)
  have hnum_pos : 0 < (pointRatio P).num := Rat.num_pos.mpr hq_pos
  refine ⟨(pointRatio P).reduced, Int.natAbs_pos.mpr hnum_pos.ne', (pointRatio P).pos, ?_⟩
  have hnum_eq : (pointRatioNum P : ℚ) = ((pointRatio P).num : ℚ) := by
    dsimp [pointRatioNum]
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum_pos.le]
  calc
    ((pointRatioNum P : ℚ) / (pointRatioDen P : ℚ)) =
        ((pointRatio P).num : ℚ) / ((pointRatio P).den : ℚ) := by
      rw [pointRatioDen_def, hnum_eq]
    _ = pointRatio P := (pointRatio P).num_div_den
    _ = (P.1 : ℚ) / (P.2 : ℚ) := by rfl

/-! ### RSA cryptosystem on $\mathbb{Z}/n\mathbb{Z}$ (Section 2.1) -/

/-- The RSA key space $\mathcal{K} = \{(p, q, n, e, d) \in \mathbb{Z}_{>0}^5 \mid
p, q \text{ distinct primes},\, n = pq,\, 1 < e < \varphi(n),\,
\gcd(e, \varphi(n)) = 1,\, ed \equiv 1 \pmod{\varphi(n)}\}$. -/
def rsaKeySpace : Set (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  {k | let (p, q, n, e, d) := k
    0 < p ∧ 0 < q ∧ 0 < n ∧ 0 < e ∧ 0 < d ∧
    p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p * q ∧
    1 < e ∧ e < Nat.totient n ∧ Nat.Coprime e (Nat.totient n) ∧
    e * d ≡ 1 [MOD Nat.totient n]}

theorem rsaKeySpace_def :
    rsaKeySpace =
      {k | let (p, q, n, e, d) := k
        0 < p ∧ 0 < q ∧ 0 < n ∧ 0 < e ∧ 0 < d ∧
        p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p * q ∧
        1 < e ∧ e < Nat.totient n ∧ Nat.Coprime e (Nat.totient n) ∧
        e * d ≡ 1 [MOD Nat.totient n]} := by
  rfl

/-- RSA encryption map $\mathcal{E}_k : \mathbb{Z}/n\mathbb{Z} \to \mathbb{Z}/n\mathbb{Z}$,
$m \mapsto m^e \bmod n$. -/
def rsaEncrypt (n e : ℕ) (m : ZMod n) : ZMod n :=
  m ^ e

/-- RSA decryption map $\mathcal{D}_k : \mathbb{Z}/n\mathbb{Z} \to \mathbb{Z}/n\mathbb{Z}$,
$c \mapsto c^d \bmod n$. -/
def rsaDecrypt (n d : ℕ) (c : ZMod n) : ZMod n :=
  c ^ d

@[simp]
theorem rsaEncrypt_apply (n e : ℕ) (m : ZMod n) : rsaEncrypt n e m = m ^ e := by
  rfl

@[simp]
theorem rsaDecrypt_apply (n d : ℕ) (c : ZMod n) : rsaDecrypt n d c = c ^ d := by
  rfl

private lemma pow_ed_eq_self_zmod_prime {p e d : ℕ} [Fact p.Prime] {k : ℕ}
    (hed : e * d = 1 + (p - 1) * k) (x : ZMod p) :
    x ^ (e * d) = x := by
  by_cases hx : x = 0
  · subst hx
    have hpos : 0 < e * d := by omega
    exact zero_pow hpos.ne'
  · rw [hed, pow_add, pow_one, pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow, mul_one]

/-- For every valid RSA key $(p, q, n, e, d) \in \mathcal{K}$ and every plaintext
$m \in \mathbb{Z}/n\mathbb{Z}$ (including elements not coprime to $n$),
$\mathcal{D}_k(\mathcal{E}_k(m)) = m$. -/
theorem rsaDecrypt_rsaEncrypt {p q n e d : ℕ} (hk : (p, q, n, e, d) ∈ rsaKeySpace)
    (m : ZMod n) :
    rsaDecrypt n d (rsaEncrypt n e m) = m := by
  rcases hk with ⟨_, _, _, _, _, hp, hq, hpq_ne, rfl, _, _, _, hed⟩
  simp only [rsaDecrypt_apply, rsaEncrypt_apply, ← pow_mul]
  have htot : Nat.totient (p * q) = (p - 1) * (q - 1) := by
    rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hpq_ne),
      Nat.totient_prime hp, Nat.totient_prime hq]
  rw [htot] at hed
  have hle : 1 ≤ e * d := by
    by_contra h0
    have hed0 : e * d = 0 := by omega
    rw [hed0] at hed
    have hp2 : 2 ≤ p := hp.two_le
    have hq2 : 2 ≤ q := hq.two_le
    have hgt1 : 1 < (p - 1) * (q - 1) := by
      rcases eq_or_lt_of_le hp2 with rfl | hp3
      · have hq3 : 3 ≤ q := by omega
        nlinarith
      · rcases eq_or_lt_of_le hq2 with rfl | hq3
        · nlinarith
        · nlinarith
    have h10 : 1 % ((p - 1) * (q - 1)) = 0 % ((p - 1) * (q - 1)) := hed.symm
    rw [Nat.mod_eq_of_lt hgt1, Nat.zero_mod] at h10
    omega
  have hdvd : (p - 1) * (q - 1) ∣ e * d - 1 :=
    (Nat.modEq_iff_dvd' hle).mp hed.symm
  rcases hdvd with ⟨r, hr⟩
  have hed_eq : e * d = (p - 1) * (q - 1) * r + 1 := Nat.eq_add_of_sub_eq hle hr
  have hed_p : e * d = 1 + (p - 1) * ((q - 1) * r) := by linarith
  have hed_q : e * d = 1 + (q - 1) * ((p - 1) * r) := by linarith
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  let φ := ZMod.chineseRemainder ((Nat.coprime_primes hp hq).mpr hpq_ne)
  apply φ.injective
  ext
  · simp only [map_pow]
    exact pow_ed_eq_self_zmod_prime hed_p (φ m).1
  · simp only [map_pow]
    exact pow_ed_eq_self_zmod_prime hed_q (φ m).2

/-- For every valid RSA key $(p, q, n, e, d) \in \mathcal{K}$ and every ciphertext
$c \in \mathbb{Z}/n\mathbb{Z}$, $\mathcal{E}_k(\mathcal{D}_k(c)) = c$. -/
theorem rsaEncrypt_rsaDecrypt {p q n e d : ℕ} (hk : (p, q, n, e, d) ∈ rsaKeySpace)
    (c : ZMod n) :
    rsaEncrypt n e (rsaDecrypt n d c) = c := by
  have hcomm : rsaEncrypt n e (rsaDecrypt n d c) = rsaDecrypt n d (rsaEncrypt n e c) := by
    simp only [rsaEncrypt_apply, rsaDecrypt_apply, ← pow_mul, mul_comm]
  rw [hcomm]
  exact rsaDecrypt_rsaEncrypt hk c

/-- Functional inverse identity $\mathcal{D}_k \circ \mathcal{E}_k = \mathrm{id}$ and
$\mathcal{E}_k \circ \mathcal{D}_k = \mathrm{id}$ on $\mathbb{Z}/n\mathbb{Z}$. -/
theorem rsaDecrypt_comp_rsaEncrypt {p q n e d : ℕ} (hk : (p, q, n, e, d) ∈ rsaKeySpace) :
    rsaDecrypt n d ∘ rsaEncrypt n e = id ∧ rsaEncrypt n e ∘ rsaDecrypt n d = id :=
  ⟨funext (rsaDecrypt_rsaEncrypt hk), funext (rsaEncrypt_rsaDecrypt hk)⟩

end Papers.arxiv_2304_03957

end
