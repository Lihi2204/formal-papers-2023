module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yael Eisenberg, Itamar Rot, and Muli Safra, "On the Shortest Lattice Vector vs. the Shortest
Basis", arXiv:2305.19777 (v1), https://arxiv.org/abs/2305.19777v1. Original paper copyright (c) 2023
Yael Eisenberg, Itamar Rot, and Muli Safra, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2305_19777.LqNormMod

import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic

/-!
# Short Vectors Modulo Primes via $\{2, 3\}$-Combinations of $q$-th Powers

This module formalizes Claim 4.2 (`\label{thm:A short vector modulo prime}`, `main.tex:539–542`)
and Appendix A (`\label{sec:A short vector modulo prime}`, `main.tex:699–761`) of Yael Eisenberg,
Itamar Rot, and Muli Safra, *On the Shortest Lattice Vector vs. the Shortest Basis*,
`arXiv:2305.19777v1`: representing sufficiently large integers as `n₁ * 2 ^ q + n₂ * 3 ^ q` with
`n₁, n₂ ≥ 2 * 3 ^ q`; constructing vectors `σ ∈ {2, 3}^{n - 1}` for large primes `p` whose
$\ell^q$ norm modulo `p` equals `(p ^ q - 1) ^ (1 / q)` and strictly increases under every
nontrivial scalar multiple modulo `p`; proving the dimension bound `4 * n - 3 > 2 * p` for `q ≥ 2`
(as well as `p < n - 1` for `q ≥ 2` and its failure for `q = 1`); and verifying the concrete
$q = 2$ vectors for `p = 13`, `p = 17`, and `p = 19`.

## Main declarations

- **Frobenius representation**: `exists_two_three_pow_rep`.
- **$\{2, 3\}$ vectors and modular $\ell^q$ minimality**: `twoThreeVec`, `twoThreeVec_def`,
  `twoThreeVec_mem_two_three`, `lqNormMod_twoThreeVec_pow_of_seven_le`,
  `lqNormMod_twoThreeVec_strict_min`, `exists_short_vec_mod_prime`,
  `exists_short_vec_mod_prime_lt_dim`, `not_exists_short_vec_mod_prime_lt_dim_one`,
  `four_mul_sub_three_gt_two_mul_of_two_le`.
- **Concrete $q = 2$ vectors**: `sigma13`, `sigma13_norm_sq`, `sigma13_strict_min`,
  `sigma17Paper`, `sigma17Paper_norm_sq_ne`, `sigma17Paper_strict_min`,
  `sigma19Paper`, `sigma19Paper_norm_sq_ne`, `sigma19`, `sigma19_norm_sq`, `sigma19_strict_min`.

## Source correspondence

Corresponds to Claim 4.2 and Appendix A of `main.tex`
(`arXiv:2305.19777v1`):
- `main.tex:702–718`: `exists_two_three_pow_rep`.
- `main.tex:539–542, 720–749`: `twoThreeVec`,
  `lqNormMod_twoThreeVec_strict_min`, `exists_short_vec_mod_prime`,
  `exists_short_vec_mod_prime_lt_dim`, `not_exists_short_vec_mod_prime_lt_dim_one`.
- `main.tex:751–754`: `four_mul_sub_three_gt_two_mul_of_two_le`.
- `main.tex:756–761` (concrete $q = 2$ vectors for $p = 17, 13, 19$): `sigma13`, `sigma17Paper`,
  `sigma19Paper`, `sigma19`.

## Formalization Notes

Statement clarifications in Appendix A of `arXiv:2305.19777v1`:
- On `main.tex:722`, `p < n - 1` holds for `q ≥ 2` (`exists_short_vec_mod_prime_lt_dim`), whereas
  for `q = 1` any vector `σ ∈ {2, 3}^{n - 1}` with `‖σ mod p‖₁ = p - 1` satisfies
  `2 * (n - 1) ≤ p - 1`, so `n - 1 < p` (`not_exists_short_vec_mod_prime_lt_dim_one`).
- On `main.tex:756`, `13 * 4 + 19 * 9 = 223 ≠ 288 = 17^2 - 1` (`sigma17Paper_norm_sq_ne`), though
  `(2^{13}, 3^{19})` still strictly minimizes `‖k · σ mod 17‖₂` among `k ≢ 0, ±1 (mod 17)`
  (`sigma17Paper_strict_min`).
- On `main.tex:761`, `(2^3, 3^3, 4^1, 5^4, 6^3, 7^2)` has `16` coordinates with sum of squares
  `361 = 19^2` (`sigma19Paper_norm_sq_ne`); replacing `(2^3, 3^3)` by `(2^5, 3^2)` gives the
  `17`-coordinate vector `sigma19` with sum of squares `360 = 19^2 - 1` (`sigma19_norm_sq`) and
  strict modular minimality modulo `19` (`sigma19_strict_min`), yielding `n = 18`.
-/

public section

open Finset

namespace Papers.arxiv_2305_19777

/-! ## Frobenius Representation in Terms of $2^q$ and $3^q$ -/

private lemma exists_nat_two_three_pow_rep (q : ℕ) {r : ℕ} (hr : 2 ^ q * 3 ^ q ≤ r) :
    ∃ x y : ℕ, r = x * 2 ^ q + y * 3 ^ q := by
  have hcop : Nat.Coprime (3 ^ q) (2 ^ q) :=
    (Nat.coprime_two_right.mpr (by decide : Odd 3)).pow q q
  have hpos2 : 0 < 2 ^ q := Nat.two_pow_pos q
  have hpos2Z : (0 : ℤ) < (2 ^ q : ℕ) := Int.natCast_pos.mpr hpos2
  have hne2Z : ((2 ^ q : ℕ) : ℤ) ≠ 0 := hpos2Z.ne'
  let a : ℤ := Nat.gcdA (3 ^ q) (2 ^ q)
  let b : ℤ := Nat.gcdB (3 ^ q) (2 ^ q)
  have hbez : ((3 ^ q : ℕ) : ℤ) * a + ((2 ^ q : ℕ) : ℤ) * b = 1 := by
    have hg := Nat.gcd_eq_gcd_ab (3 ^ q) (2 ^ q)
    rw [hcop.gcd_eq_one, Nat.cast_one] at hg
    exact hg.symm
  let prod : ℤ := (r : ℤ) * a
  let y : ℕ := (prod % ((2 ^ q : ℕ) : ℤ)).toNat
  have hy_coe : (y : ℤ) = prod % ((2 ^ q : ℕ) : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg prod hne2Z)
  have hy_lt : y < 2 ^ q := by
    have : prod % ((2 ^ q : ℕ) : ℤ) < ((2 ^ q : ℕ) : ℤ) := Int.emod_lt_of_pos prod hpos2Z
    omega
  have hy_le : y * 3 ^ q ≤ r := (Nat.mul_le_mul_right (3 ^ q) hy_lt.le).trans hr
  have hdvdZ : ((2 ^ q : ℕ) : ℤ) ∣ ((r - y * 3 ^ q : ℕ) : ℤ) := by
    rw [Nat.cast_sub hy_le, Nat.cast_mul, hy_coe]
    refine ⟨(r : ℤ) * b + (prod / ((2 ^ q : ℕ) : ℤ)) * ((3 ^ q : ℕ) : ℤ), ?_⟩
    have hdiv : ((2 ^ q : ℕ) : ℤ) * (prod / ((2 ^ q : ℕ) : ℤ)) + prod % ((2 ^ q : ℕ) : ℤ) = prod :=
      Int.mul_ediv_add_emod prod ((2 ^ q : ℕ) : ℤ)
    have hbez' : (3 : ℤ) ^ q * a + (2 : ℤ) ^ q * b = 1 := by exact_mod_cast hbez
    have hdiv' : (2 : ℤ) ^ q * (((r : ℤ) * a) / (2 : ℤ) ^ q) +
        ((r : ℤ) * a) % (2 : ℤ) ^ q = (r : ℤ) * a := by
      dsimp [prod] at hdiv; exact_mod_cast hdiv
    dsimp [prod]
    linear_combination -(r : ℤ) * hbez' - (3 : ℤ) ^ q * hdiv'
  obtain ⟨x, hx⟩ := Int.ofNat_dvd.mp hdvdZ
  refine ⟨x, y, ?_⟩
  have hmul : x * 2 ^ q = 2 ^ q * x := Nat.mul_comm x (2 ^ q)
  omega

/-- For every `q : ℕ`, there exists `N₀ : ℕ` such that every integer `n ≥ N₀` can be written as
`n = n₁ * 2 ^ q + n₂ * 3 ^ q` with `n₁, n₂ ≥ 2 * 3 ^ q`. -/
theorem exists_two_three_pow_rep (q : ℕ) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ n₁ n₂ : ℕ, 2 * 3 ^ q ≤ n₁ ∧ 2 * 3 ^ q ≤ n₂ ∧ n = n₁ * 2 ^ q + n₂ * 3 ^ q := by
  let base : ℕ := 2 * 3 ^ q * (2 ^ q + 3 ^ q)
  refine ⟨base + 2 ^ q * 3 ^ q, fun n hn ↦ ?_⟩
  obtain ⟨x, y, hxy⟩ := exists_nat_two_three_pow_rep q (r := n - base) (by omega)
  refine ⟨2 * 3 ^ q + x, 2 * 3 ^ q + y, Nat.le_add_right _ _, Nat.le_add_right _ _, ?_⟩
  have hbase : base = 2 * 3 ^ q * 2 ^ q + 2 * 3 ^ q * 3 ^ q := Nat.mul_add _ _ _
  calc n = base + (n - base) := (Nat.add_sub_of_le (by omega)).symm
    _ = base + (x * 2 ^ q + y * 3 ^ q) := by rw [hxy]
    _ = (2 * 3 ^ q * 2 ^ q + 2 * 3 ^ q * 3 ^ q) + (x * 2 ^ q + y * 3 ^ q) := by rw [hbase]
    _ = (2 * 3 ^ q + x) * 2 ^ q + (2 * 3 ^ q + y) * 3 ^ q := by ring

/-! ## $\{2, 3\}$ Vectors and Strict Modular $\ell^q$ Minimality -/

/-- The integer vector `(2, ..., 2, 3, ..., 3)` of length `n₁ + n₂` with `n₁` twos followed by
`n₂` threes. -/
def twoThreeVec (n₁ n₂ : ℕ) : Fin (n₁ + n₂) → ℤ :=
  fun i ↦ if i.val < n₁ then 2 else 3

theorem twoThreeVec_def (n₁ n₂ : ℕ) :
    twoThreeVec n₁ n₂ = fun i ↦ if i.val < n₁ then 2 else 3 := by rfl

/-- Every coordinate of `twoThreeVec n₁ n₂` is either `2` or `3`. -/
theorem twoThreeVec_mem_two_three (n₁ n₂ : ℕ) (i : Fin (n₁ + n₂)) :
    twoThreeVec n₁ n₂ i = 2 ∨ twoThreeVec n₁ n₂ i = 3 := by
  dsimp [twoThreeVec]; split_ifs <;> simp

private lemma sum_twoThreeVec_fun {α : Type*} [AddCommMonoid α] (n₁ n₂ : ℕ) (f : ℤ → α) :
    (∑ i : Fin (n₁ + n₂), f (twoThreeVec n₁ n₂ i)) = n₁ • f 2 + n₂ • f 3 := by
  rw [Fin.sum_univ_add]
  congr 1
  · have h1 : ∀ i : Fin n₁, f (twoThreeVec n₁ n₂ (Fin.castAdd n₂ i)) = f 2 := fun i ↦ by
      simp [twoThreeVec, i.isLt]
    simp [h1]
  · have h2 : ∀ i : Fin n₂, f (twoThreeVec n₁ n₂ (Fin.natAdd n₁ i)) = f 3 := fun i ↦ by
      simp [twoThreeVec]
    simp [h2]

/-- For `1 ≤ q` and `7 ≤ p`, the `q`-th power of the $\ell^q$ norm modulo `p` of `twoThreeVec n₁ n₂`
equals `n₁ * 2 ^ q + n₂ * 3 ^ q`. -/
theorem lqNormMod_twoThreeVec_pow_of_seven_le {q p : ℕ} (hq : 1 ≤ q) (hp : 7 ≤ p)
    (n₁ n₂ : ℕ) :
    lqNormMod q p (fun i ↦ (twoThreeVec n₁ n₂ i : ℝ)) ^ q =
      (n₁ : ℝ) * 2 ^ q + (n₂ : ℝ) * 3 ^ q := by
  have hp_pos : (0 : ℝ) < p := by positivity
  have h2 : absMod p (2 : ℝ) = 2 := by
    have hmem : (2 : ℝ) ∈ Set.Icc (-(p : ℝ) / 2) ((p : ℝ) / 2) := by
      rw [Set.mem_Icc]; constructor <;> linarith [show (7 : ℝ) ≤ p from by exact_mod_cast hp]
    simpa using (absMod_eq_abs_iff hp_pos 2).mpr hmem
  have h3 : absMod p (3 : ℝ) = 3 := by
    have hmem : (3 : ℝ) ∈ Set.Icc (-(p : ℝ) / 2) ((p : ℝ) / 2) := by
      rw [Set.mem_Icc]; constructor <;> linarith [show (7 : ℝ) ≤ p from by exact_mod_cast hp]
    simpa using (absMod_eq_abs_iff hp_pos 3).mpr hmem
  rw [lqNormMod_pow_eq_sum hq]
  have hsum := sum_twoThreeVec_fun n₁ n₂ (fun z : ℤ ↦ absMod p (z : ℝ) ^ q)
  simp only [Int.cast_ofNat, h2, h3, nsmul_eq_mul] at hsum
  exact hsum

private lemma absMod_intCast_eq_natAbsMod {p : ℕ} (hp : 0 < p) (a : ℤ) :
    ∃ m : ℕ, absMod p a = (m : ℝ) ∧ m ≤ p / 2 ∧ (a ≡ m [ZMOD p] ∨ a ≡ -(m : ℤ) [ZMOD p]) := by
  obtain ⟨z, hz⟩ := exists_int_abs_sub_mul_eq_absMod (Nat.cast_ne_zero.mpr hp.ne') (a : ℝ)
  let r : ℤ := a - z * (p : ℤ)
  have hr_abs : |(r : ℝ)| = absMod p a := by
    dsimp [r]; push_cast; exact hz
  have hr_le : |(r : ℝ)| ≤ (p : ℝ) / 2 := hr_abs ▸ absMod_le_half (Nat.cast_pos.mpr hp) a
  refine ⟨r.natAbs, ?_, ?_, ?_⟩
  · rw [← hr_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  · have h2r : 2 * |(r : ℝ)| ≤ (p : ℝ) := by linarith
    have hcast : ((2 * r.natAbs : ℕ) : ℝ) ≤ (p : ℝ) := by
      push_cast
      rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
      exact h2r
    have hnat : 2 * r.natAbs ≤ p := by exact_mod_cast hcast
    omega
  · rcases le_total 0 r with hr0 | hr0
    · refine .inl (Int.modEq_iff_dvd.mpr ⟨-z, ?_⟩)
      have hnat : (r.natAbs : ℤ) = r := Int.natAbs_of_nonneg hr0
      dsimp [r] at hnat ⊢; linear_combination hnat
    · refine .inr (Int.modEq_iff_dvd.mpr ⟨-z, ?_⟩)
      have hnat : (r.natAbs : ℤ) = -r := Int.ofNat_natAbs_of_nonpos hr0
      dsimp [r] at hnat ⊢; linear_combination -hnat

private lemma mod_case_lower_bound {p : ℕ} (hp : Nat.Prime p) (hp15 : 15 ≤ p) {k : ℤ}
    (hk0 : ¬ ((p : ℤ) ∣ k)) (hk1 : ¬ ((p : ℤ) ∣ k - 1)) (hkm1 : ¬ ((p : ℤ) ∣ k + 1)) :
    ∃ m₁ m₂ : ℕ,
      absMod p ((2 * k : ℤ) : ℝ) = m₁ ∧ absMod p ((3 * k : ℤ) : ℝ) = m₂ ∧
      ((3 ≤ m₁ ∧ 4 ≤ m₂) ∨ (p - 4 ≤ 3 * m₁ ∨ p - 4 ≤ 3 * m₂)) := by
  have hp_pos : 0 < p := hp.pos
  obtain ⟨m₁, hm₁_eq, -, hm₁_mod⟩ := absMod_intCast_eq_natAbsMod hp_pos (2 * k)
  obtain ⟨m₂, hm₂_eq, -, hm₂_mod⟩ := absMod_intCast_eq_natAbsMod hp_pos (3 * k)
  refine ⟨m₁, m₂, hm₁_eq, hm₂_eq, ?_⟩
  have hpZ : Prime (p : ℤ) := by
    refine ⟨Int.natCast_ne_zero.mpr hp.ne_zero,
      fun hu ↦ by rcases Int.isUnit_iff.mp hu with he | he <;> omega,
      fun a b hab ↦ ?_⟩
    have hdvd_nat : p ∣ a.natAbs * b.natAbs := by
      rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp hab
    rcases hp.dvd_mul.mp hdvd_nat with ha | hb
    · exact .inl (Int.ofNat_dvd_left.mpr ha)
    · exact .inr (Int.ofNat_dvd_left.mpr hb)
  have hdvd2 : ¬ ((p : ℤ) ∣ 2 * k) := fun h ↦ (hpZ.dvd_or_dvd h).elim
    (fun h2 ↦ by have := Int.le_of_dvd (by decide : (0 : ℤ) < 2) h2; omega) hk0
  have hdvd3 : ¬ ((p : ℤ) ∣ 3 * k) := fun h ↦ (hpZ.dvd_or_dvd h).elim
    (fun h3 ↦ by have := Int.le_of_dvd (by decide : (0 : ℤ) < 3) h3; omega) hk0
  have hm₁_pos : 1 ≤ m₁ := by
    by_contra h0; push Not at h0
    have hm10 : m₁ = 0 := by omega
    rw [hm10, Nat.cast_zero, absMod_intCast_eq_zero_iff_dvd hp_pos] at hm₁_eq
    exact hdvd2 hm₁_eq
  have hm₂_pos : 1 ≤ m₂ := by
    by_contra h0; push Not at h0
    have hm20 : m₂ = 0 := by omega
    rw [hm20, Nat.cast_zero, absMod_intCast_eq_zero_iff_dvd hp_pos] at hm₂_eq
    exact hdvd3 hm₂_eq
  have hm₁_ne2 : m₁ ≠ 2 := fun h2 ↦ by
    subst h2
    rcases hm₁_mod with h | h
    · obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp h
      have h2k : (p : ℤ) ∣ 2 * (k - 1) := ⟨-c, by linear_combination -hc⟩
      exact hk1 ((hpZ.dvd_or_dvd h2k).resolve_left fun hp2 ↦ by
        have := Int.le_of_dvd (by decide : (0 : ℤ) < 2) hp2; omega)
    · obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp h
      have h2k : (p : ℤ) ∣ 2 * (k + 1) := ⟨-c, by linear_combination -hc⟩
      exact hkm1 ((hpZ.dvd_or_dvd h2k).resolve_left fun hp2 ↦ by
        have := Int.le_of_dvd (by decide : (0 : ℤ) < 2) hp2; omega)
  have hm₂_ne3 : m₂ ≠ 3 := fun h3 ↦ by
    subst h3
    rcases hm₂_mod with h | h
    · obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp h
      have h3k : (p : ℤ) ∣ 3 * (k - 1) := ⟨-c, by linear_combination -hc⟩
      exact hk1 ((hpZ.dvd_or_dvd h3k).resolve_left fun hp3 ↦ by
        have := Int.le_of_dvd (by decide : (0 : ℤ) < 3) hp3; omega)
    · obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp h
      have h3k : (p : ℤ) ∣ 3 * (k + 1) := ⟨-c, by linear_combination -hc⟩
      exact hkm1 ((hpZ.dvd_or_dvd h3k).resolve_left fun hp3 ↦ by
        have := Int.le_of_dvd (by decide : (0 : ℤ) < 3) hp3; omega)
  by_cases hbig : 3 ≤ m₁ ∧ 4 ≤ m₂
  · exact .inl hbig
  · right
    have hrel : (p : ℤ) ∣ 3 * (m₁ : ℤ) - 2 * (m₂ : ℤ) ∨
        (p : ℤ) ∣ 3 * (m₁ : ℤ) + 2 * (m₂ : ℤ) := by
      rcases hm₁_mod with h1 | h1 <;> rcases hm₂_mod with h2 | h2
      · obtain ⟨c₁, hc₁⟩ := Int.modEq_iff_dvd.mp h1
        obtain ⟨c₂, hc₂⟩ := Int.modEq_iff_dvd.mp h2
        exact .inl ⟨3 * c₁ - 2 * c₂, by linear_combination 3 * hc₁ - 2 * hc₂⟩
      · obtain ⟨c₁, hc₁⟩ := Int.modEq_iff_dvd.mp h1
        obtain ⟨c₂, hc₂⟩ := Int.modEq_iff_dvd.mp h2
        exact .inr ⟨3 * c₁ - 2 * c₂, by linear_combination 3 * hc₁ - 2 * hc₂⟩
      · obtain ⟨c₁, hc₁⟩ := Int.modEq_iff_dvd.mp h1
        obtain ⟨c₂, hc₂⟩ := Int.modEq_iff_dvd.mp h2
        exact .inr ⟨2 * c₂ - 3 * c₁, by linear_combination 2 * hc₂ - 3 * hc₁⟩
      · obtain ⟨c₁, hc₁⟩ := Int.modEq_iff_dvd.mp h1
        obtain ⟨c₂, hc₂⟩ := Int.modEq_iff_dvd.mp h2
        exact .inl ⟨2 * c₂ - 3 * c₁, by linear_combination 2 * hc₂ - 3 * hc₁⟩
    have hcase : m₁ = 1 ∨ m₂ = 1 ∨ m₂ = 2 := by omega
    rcases hcase with rfl | rfl | rfl
    · right
      have h2m2 : (p : ℤ) - 4 ≤ 2 * (m₂ : ℤ) := by
        rcases hrel with ⟨c, hc⟩ | ⟨c, hc⟩
        · simp only [Nat.cast_one, mul_one] at hc
          have hd : (p : ℤ) ∣ 2 * (m₂ : ℤ) - 3 := ⟨-c, by linear_combination -hc⟩
          have hpos : 0 < 2 * (m₂ : ℤ) - 3 := by
            by_contra hle; push Not at hle
            have hneg_pos : 0 < 3 - 2 * (m₂ : ℤ) := by omega
            have hle' : (p : ℤ) ≤ 3 - 2 * (m₂ : ℤ) :=
              Int.le_of_dvd hneg_pos ⟨c, by linear_combination hc⟩
            omega
          have hle : (p : ℤ) ≤ 2 * (m₂ : ℤ) - 3 := Int.le_of_dvd hpos hd
          omega
        · simp only [Nat.cast_one, mul_one] at hc
          have hle : (p : ℤ) ≤ 3 + 2 * (m₂ : ℤ) :=
            Int.le_of_dvd (by omega : 0 < 3 + 2 * (m₂ : ℤ)) ⟨c, hc⟩
          omega
      omega
    · left
      have h3m1 : (p : ℤ) - 4 ≤ 3 * (m₁ : ℤ) := by
        rcases hrel with ⟨c, hc⟩ | ⟨c, hc⟩
        · simp only [Nat.cast_one, mul_one] at hc
          have hle : (p : ℤ) ≤ 3 * (m₁ : ℤ) - 2 :=
            Int.le_of_dvd (by omega : 0 < 3 * (m₁ : ℤ) - 2) ⟨c, hc⟩
          omega
        · simp only [Nat.cast_one, mul_one] at hc
          have hle : (p : ℤ) ≤ 3 * (m₁ : ℤ) + 2 :=
            Int.le_of_dvd (by omega : 0 < 3 * (m₁ : ℤ) + 2) ⟨c, hc⟩
          omega
      omega
    · left
      have h3m1 : (p : ℤ) - 4 ≤ 3 * (m₁ : ℤ) := by
        rcases hrel with ⟨c, hc⟩ | ⟨c, hc⟩
        · simp only [Nat.cast_ofNat] at hc
          have hpos : 0 < 3 * (m₁ : ℤ) - 4 := by
            by_contra hle; push Not at hle
            have hneg_pos : 0 < 4 - 3 * (m₁ : ℤ) := by omega
            have hle' : (p : ℤ) ≤ 4 - 3 * (m₁ : ℤ) :=
              Int.le_of_dvd hneg_pos ⟨-c, by linear_combination -hc⟩
            omega
          have hle : (p : ℤ) ≤ 3 * (m₁ : ℤ) - 4 := Int.le_of_dvd hpos ⟨c, hc⟩
          omega
        · simp only [Nat.cast_ofNat] at hc
          have hle : (p : ℤ) ≤ 3 * (m₁ : ℤ) + 4 :=
            Int.le_of_dvd (by omega : 0 < 3 * (m₁ : ℤ) + 4) ⟨c, hc⟩
          omega
      omega

/-- For `1 ≤ q`, any prime `p ≥ 8 * q + 7`, and any representation
`p ^ q - 1 = n₁ * 2 ^ q + n₂ * 3 ^ q` with `n₁, n₂ ≥ 2 * 3 ^ q`, the vector
`σ = twoThreeVec n₁ n₂` satisfies `lqNormMod q p σ = (p ^ q - 1) ^ (1 / q)` and
`lqNormMod q p σ < lqNormMod q p (k • σ)` for every integer `k` not congruent to `0, 1, -1`
modulo `p`. -/
theorem lqNormMod_twoThreeVec_strict_min {q p n₁ n₂ : ℕ} (hq : 1 ≤ q) (hp : Nat.Prime p)
    (hpq : 8 * q + 7 ≤ p) (hn₁ : 2 * 3 ^ q ≤ n₁) (hn₂ : 2 * 3 ^ q ≤ n₂)
    (hrep : n₁ * 2 ^ q + n₂ * 3 ^ q = p ^ q - 1) :
    lqNormMod q p (fun i ↦ (twoThreeVec n₁ n₂ i : ℝ)) = ((p : ℝ) ^ q - 1) ^ (1 / (q : ℝ)) ∧
      ∀ k : ℤ, ¬ ((p : ℤ) ∣ k) → ¬ ((p : ℤ) ∣ k - 1) → ¬ ((p : ℤ) ∣ k + 1) →
        lqNormMod q p (fun i ↦ (twoThreeVec n₁ n₂ i : ℝ)) <
          lqNormMod q p (fun i ↦ ((k * twoThreeVec n₁ n₂ i : ℤ) : ℝ)) := by
  have hp7 : 7 ≤ p := by omega
  have hp15 : 15 ≤ p := by omega
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp1R : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have h1_le_pq : (1 : ℝ) ≤ (p : ℝ) ^ q := one_le_pow₀ hp1R
  have hbase_pow : lqNormMod q p (fun i ↦ (twoThreeVec n₁ n₂ i : ℝ)) ^ q = (p : ℝ) ^ q - 1 := by
    rw [lqNormMod_twoThreeVec_pow_of_seven_le hq hp7]
    have hrepR : ((n₁ * 2 ^ q + n₂ * 3 ^ q : ℕ) : ℝ) = ((p ^ q - 1 : ℕ) : ℝ) := by
      exact_mod_cast hrep
    rw [Nat.cast_sub (Nat.one_le_pow q p hp.pos)] at hrepR
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using hrepR
  have hbase : lqNormMod q p (fun i ↦ (twoThreeVec n₁ n₂ i : ℝ)) =
      ((p : ℝ) ^ q - 1) ^ (1 / (q : ℝ)) := by
    have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc lqNormMod q p (fun i ↦ (twoThreeVec n₁ n₂ i : ℝ))
        = (lqNormMod q p (fun i ↦ (twoThreeVec n₁ n₂ i : ℝ)) ^ q) ^ (1 / (q : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (lqNormMod_nonneg _ _ _),
            mul_one_div_cancel hq0, Real.rpow_one]
      _ = ((p : ℝ) ^ q - 1) ^ (1 / (q : ℝ)) := by rw [hbase_pow]
  refine ⟨hbase, fun k hk0 hk1 hkm1 ↦ ?_⟩
  refine lt_of_pow_lt_pow_left₀ q (lqNormMod_nonneg _ _ _) ?_
  rw [hbase_pow, lqNormMod_pow_eq_sum hq]
  obtain ⟨m₁, m₂, hm₁, hm₂, hcases⟩ := mod_case_lower_bound hp hp15 hk0 hk1 hkm1
  have hsum : ∑ i : Fin (n₁ + n₂), absMod p (((k * twoThreeVec n₁ n₂ i : ℤ) : ℝ)) ^ q =
      (n₁ : ℝ) * (m₁ : ℝ) ^ q + (n₂ : ℝ) * (m₂ : ℝ) ^ q := by
    have h := sum_twoThreeVec_fun n₁ n₂ (fun z : ℤ ↦ absMod p (((k * z : ℤ) : ℝ)) ^ q)
    have hk2 : ((k * 2 : ℤ) : ℝ) = ((2 * k : ℤ) : ℝ) := by push_cast; ring
    have hk3 : ((k * 3 : ℤ) : ℝ) = ((3 * k : ℤ) : ℝ) := by push_cast; ring
    rw [hk2, hk3, hm₁, hm₂, nsmul_eq_mul, nsmul_eq_mul] at h
    exact h
  rw [hsum]
  rcases hcases with ⟨hm₁3, hm₂4⟩ | hm_lb
  · have h2_lt : (2 : ℝ) ^ q ≤ (m₁ : ℝ) ^ q :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : 2 ≤ m₁)) q
    have h3_lt : (3 : ℝ) ^ q < (m₂ : ℝ) ^ q :=
      pow_lt_pow_left₀ (by exact_mod_cast (by omega : 3 < m₂)) (by positivity) (by omega)
    have hn₂_pos : (0 : ℝ) < n₂ := by
      have : 1 ≤ n₂ := le_trans (Nat.one_le_pow q 3 (by decide)) (by omega)
      exact Nat.cast_pos.mpr this
    have hbaseR : (n₁ : ℝ) * 2 ^ q + (n₂ : ℝ) * 3 ^ q = (p : ℝ) ^ q - 1 := by
      rw [← hbase_pow, lqNormMod_twoThreeVec_pow_of_seven_le hq hp7]
    nlinarith
  · have hp4_pos : (0 : ℝ) < (p : ℝ) - 4 := by
      have : (15 : ℝ) ≤ p := by exact_mod_cast hp15
      linarith
    have hbern : (1 / 2 : ℝ) ≤ ((p : ℝ) - 4) ^ q / (p : ℝ) ^ q := by
      have hdiv : ((p : ℝ) - 4) / (p : ℝ) = 1 + (-(4 / (p : ℝ))) := by
        rw [sub_div, div_self hp_pos.ne']; ring
      have hneg2 : (-2 : ℝ) ≤ -(4 / (p : ℝ)) := by
        have : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 4 ≤ p)
        have hle1 : 4 / (p : ℝ) ≤ 1 := (div_le_one hp_pos).mpr this
        linarith
      have hb := one_add_mul_le_pow hneg2 q
      rw [← hdiv, div_pow] at hb
      have h4q : 4 * (q : ℝ) ≤ (p : ℝ) / 2 := by
        have : (8 * q + 7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpq
        linarith
      have hdiv_le : (q : ℝ) * (4 / (p : ℝ)) ≤ 1 / 2 := by
        rw [← mul_div_assoc, div_le_iff₀ hp_pos]; linarith
      linarith
    have hpq_le : (p : ℝ) ^ q ≤ 2 * ((p : ℝ) - 4) ^ q := by
      rw [le_div_iff₀ (pow_pos hp_pos q)] at hbern; linarith
    have hn₁_r : 2 * (3 : ℝ) ^ q ≤ (n₁ : ℝ) := by exact_mod_cast hn₁
    have hn₂_r : 2 * (3 : ℝ) ^ q ≤ (n₂ : ℝ) := by exact_mod_cast hn₂
    have h3q_pos : (0 : ℝ) < (3 : ℝ) ^ q := by positivity
    rcases hm_lb with hm₁_lb | hm₂_lb
    · have hm₁_r : ((p : ℝ) - 4) / 3 ≤ (m₁ : ℝ) := by
        have : ((p - 4 : ℕ) : ℝ) ≤ 3 * (m₁ : ℝ) := by exact_mod_cast hm₁_lb
        rw [Nat.cast_sub (by omega : 4 ≤ p)] at this; push_cast at this; linarith
      have hpow_m₁ : ((p : ℝ) - 4) ^ q / (3 : ℝ) ^ q ≤ (m₁ : ℝ) ^ q := by
        rw [← div_pow]; exact pow_le_pow_left₀ (by positivity) hm₁_r q
      have hterm1 : 2 * ((p : ℝ) - 4) ^ q ≤ (n₁ : ℝ) * (m₁ : ℝ) ^ q := by
        calc 2 * ((p : ℝ) - 4) ^ q
            = (2 * (3 : ℝ) ^ q) * (((p : ℝ) - 4) ^ q / (3 : ℝ) ^ q) := by field_simp
          _ ≤ (n₁ : ℝ) * (m₁ : ℝ) ^ q :=
            mul_le_mul hn₁_r hpow_m₁ (by positivity) (Nat.cast_nonneg n₁)
      have hterm2 : 0 ≤ (n₂ : ℝ) * (m₂ : ℝ) ^ q := by positivity
      linarith
    · have hm₂_r : ((p : ℝ) - 4) / 3 ≤ (m₂ : ℝ) := by
        have : ((p - 4 : ℕ) : ℝ) ≤ 3 * (m₂ : ℝ) := by exact_mod_cast hm₂_lb
        rw [Nat.cast_sub (by omega : 4 ≤ p)] at this; push_cast at this; linarith
      have hpow_m₂ : ((p : ℝ) - 4) ^ q / (3 : ℝ) ^ q ≤ (m₂ : ℝ) ^ q := by
        rw [← div_pow]; exact pow_le_pow_left₀ (by positivity) hm₂_r q
      have hterm2 : 2 * ((p : ℝ) - 4) ^ q ≤ (n₂ : ℝ) * (m₂ : ℝ) ^ q := by
        calc 2 * ((p : ℝ) - 4) ^ q
            = (2 * (3 : ℝ) ^ q) * (((p : ℝ) - 4) ^ q / (3 : ℝ) ^ q) := by field_simp
          _ ≤ (n₂ : ℝ) * (m₂ : ℝ) ^ q :=
            mul_le_mul hn₂_r hpow_m₂ (by positivity) (Nat.cast_nonneg n₂)
      have hterm1 : 0 ≤ (n₁ : ℝ) * (m₁ : ℝ) ^ q := by positivity
      linarith

/-- Existence of a short $\{2, 3\}$-vector modulo `p` (Claim 4.2 / Claim A.2): for every `1 ≤ q`
and every sufficiently large prime `p`, there exist `n ≥ 2` and `σ ∈ {2, 3}^{n - 1}` such that
`lqNormMod q p σ = (p ^ q - 1) ^ (1 / q)` and `lqNormMod q p σ < lqNormMod q p (k • σ)` for every
`k` not congruent to `0, 1, -1` modulo `p`. -/
theorem exists_short_vec_mod_prime {q : ℕ} (hq : 1 ≤ q) :
    ∃ P₀ : ℕ, ∀ p : ℕ, Nat.Prime p → P₀ ≤ p →
      ∃ (n : ℕ) (σ : Fin (n - 1) → ℤ),
        2 ≤ n ∧ (∀ i, σ i = 2 ∨ σ i = 3) ∧
        lqNormMod q p (fun i ↦ (σ i : ℝ)) = ((p : ℝ) ^ q - 1) ^ (1 / (q : ℝ)) ∧
        ∀ k : ℤ, ¬ ((p : ℤ) ∣ k) → ¬ ((p : ℤ) ∣ k - 1) → ¬ ((p : ℤ) ∣ k + 1) →
          lqNormMod q p (fun i ↦ (σ i : ℝ)) <
            lqNormMod q p (fun i ↦ ((k * σ i : ℤ) : ℝ)) := by
  obtain ⟨N₀, hN₀⟩ := exists_two_three_pow_rep q
  refine ⟨max (8 * q + 7) (N₀ + 1), fun p hp hp_ge ↦ ?_⟩
  have hpq : 8 * q + 7 ≤ p := le_trans (le_max_left _ _) hp_ge
  have hpN : N₀ ≤ p ^ q - 1 := by
    have hp1 : N₀ + 1 ≤ p := le_trans (le_max_right _ _) hp_ge
    have hp_le_pq : p ≤ p ^ q := Nat.le_self_pow (by omega : q ≠ 0) p
    omega
  obtain ⟨n₁, n₂, hn₁, hn₂, hrep⟩ := hN₀ (p ^ q - 1) hpN
  let n : ℕ := n₁ + n₂ + 1
  have hn_sub : n - 1 = n₁ + n₂ := Nat.add_sub_cancel _ 1
  let σ : Fin (n - 1) → ℤ := fun i ↦ twoThreeVec n₁ n₂ (Fin.cast hn_sub i)
  have hcast : ∀ (k : ℤ),
      lqNormMod q p (fun i ↦ ((k * σ i : ℤ) : ℝ)) =
        lqNormMod q p (fun i ↦ ((k * twoThreeVec n₁ n₂ i : ℤ) : ℝ)) := fun k ↦ by
    rw [lqNormMod_eq_sum_rpow hq, lqNormMod_eq_sum_rpow hq]
    congr 1
  have hcast1 : lqNormMod q p (fun i ↦ (σ i : ℝ)) =
      lqNormMod q p (fun i ↦ (twoThreeVec n₁ n₂ i : ℝ)) := by
    simpa only [one_mul] using hcast 1
  obtain ⟨hbase, hmin⟩ := lqNormMod_twoThreeVec_strict_min hq hp hpq hn₁ hn₂ hrep.symm
  have hn1_pos : 1 ≤ n₁ := le_trans (Nat.one_le_pow q 3 (by decide)) (by omega)
  refine ⟨n, σ, by omega, fun i ↦ twoThreeVec_mem_two_three n₁ n₂ _, hcast1.trans hbase,
    fun k hk0 hk1 hkm1 ↦ by rw [hcast1, hcast k]; exact hmin k hk0 hk1 hkm1⟩

/-- For `2 ≤ q` and sufficiently large primes `p`, the dimension `n` in `exists_short_vec_mod_prime`
also satisfies `p < n - 1` (the `p < n - 1` clause of Claim A.2). -/
theorem exists_short_vec_mod_prime_lt_dim {q : ℕ} (hq2 : 2 ≤ q) :
    ∃ P₀ : ℕ, ∀ p : ℕ, Nat.Prime p → P₀ ≤ p →
      ∃ (n : ℕ) (σ : Fin (n - 1) → ℤ),
        p < n - 1 ∧ (∀ i, σ i = 2 ∨ σ i = 3) ∧
        lqNormMod q p (fun i ↦ (σ i : ℝ)) = ((p : ℝ) ^ q - 1) ^ (1 / (q : ℝ)) ∧
        ∀ k : ℤ, ¬ ((p : ℤ) ∣ k) → ¬ ((p : ℤ) ∣ k - 1) → ¬ ((p : ℤ) ∣ k + 1) →
          lqNormMod q p (fun i ↦ (σ i : ℝ)) <
            lqNormMod q p (fun i ↦ ((k * σ i : ℤ) : ℝ)) := by
  have hq : 1 ≤ q := by omega
  obtain ⟨N₀, hN₀⟩ := exists_two_three_pow_rep q
  refine ⟨max (max (8 * q + 7) (N₀ + 1)) (3 ^ q + 2), fun p hp hp_ge ↦ ?_⟩
  have hpq : 8 * q + 7 ≤ p := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hp_ge)
  have hp1 : N₀ + 1 ≤ p := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hp_ge)
  have hp3q : 3 ^ q + 2 ≤ p := le_trans (le_max_right _ _) hp_ge
  have hpN : N₀ ≤ p ^ q - 1 := by
    have hp_le_pq : p ≤ p ^ q := Nat.le_self_pow (by omega : q ≠ 0) p
    omega
  obtain ⟨n₁, n₂, hn₁, hn₂, hrep⟩ := hN₀ (p ^ q - 1) hpN
  let n : ℕ := n₁ + n₂ + 1
  have hn_sub : n - 1 = n₁ + n₂ := Nat.add_sub_cancel _ 1
  have hp_lt_dim : p < n - 1 := by
    have hp2_le : p ^ 2 ≤ p ^ q := Nat.pow_le_pow_right hp.pos hq2
    have hp2_sub : p ^ 2 - 1 ≤ p ^ q - 1 := Nat.sub_le_sub_right hp2_le 1
    have hmul : (3 ^ q + 2) * p ≤ p ^ 2 := by
      have : (3 ^ q + 2) * p ≤ p * p := Nat.mul_le_mul_right p hp3q
      simpa [sq] using this
    have hbound : p ^ q - 1 ≤ (n₁ + n₂) * 3 ^ q := by
      have h23 : 2 ^ q ≤ 3 ^ q := Nat.pow_le_pow_left (by decide) q
      calc p ^ q - 1 = n₁ * 2 ^ q + n₂ * 3 ^ q := hrep
        _ ≤ n₁ * 3 ^ q + n₂ * 3 ^ q := Nat.add_le_add_right (Nat.mul_le_mul_left n₁ h23) _
        _ = (n₁ + n₂) * 3 ^ q := (Nat.add_mul n₁ n₂ (3 ^ q)).symm
    have h3pos : 0 < 3 ^ q := Nat.pow_pos (by decide)
    have h1 : p ^ 2 - 1 ≤ (n₁ + n₂) * 3 ^ q := hp2_sub.trans hbound
    have h2 : p * 3 ^ q + 2 * p ≤ p ^ 2 := by linarith
    have h3 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
    have hmul2 : p * 3 ^ q < (n₁ + n₂) * 3 ^ q := by omega
    have hlt : p < n₁ + n₂ := Nat.lt_of_mul_lt_mul_right hmul2
    omega
  let σ : Fin (n - 1) → ℤ := fun i ↦ twoThreeVec n₁ n₂ (Fin.cast hn_sub i)
  have hcast : ∀ (k : ℤ),
      lqNormMod q p (fun i ↦ ((k * σ i : ℤ) : ℝ)) =
        lqNormMod q p (fun i ↦ ((k * twoThreeVec n₁ n₂ i : ℤ) : ℝ)) := fun k ↦ by
    rw [lqNormMod_eq_sum_rpow hq, lqNormMod_eq_sum_rpow hq]
    congr 1
  have hcast1 : lqNormMod q p (fun i ↦ (σ i : ℝ)) =
      lqNormMod q p (fun i ↦ (twoThreeVec n₁ n₂ i : ℝ)) := by
    simpa only [one_mul] using hcast 1
  obtain ⟨hbase, hmin⟩ := lqNormMod_twoThreeVec_strict_min hq hp hpq hn₁ hn₂ hrep.symm
  refine ⟨n, σ, hp_lt_dim, fun i ↦ twoThreeVec_mem_two_three n₁ n₂ _, hcast1.trans hbase,
    fun k hk0 hk1 hkm1 ↦ by rw [hcast1, hcast k]; exact hmin k hk0 hk1 hkm1⟩

/-- For `q = 1`, no vector `σ ∈ {2, 3}^{n - 1}` with `lqNormMod 1 p σ = p - 1` can satisfy
`p < n - 1`: in fact `2 * (n - 1) ≤ p - 1`. -/
theorem not_exists_short_vec_mod_prime_lt_dim_one {p : ℕ} (hp : 7 ≤ p) {n : ℕ}
    (σ : Fin (n - 1) → ℤ) (hσ : ∀ i, σ i = 2 ∨ σ i = 3)
    (hnorm : lqNormMod 1 p (fun i ↦ (σ i : ℝ)) = (p : ℝ) - 1) :
    ¬ (p < n - 1) := by
  have hp_pos : (0 : ℝ) < p := by positivity
  have h2 : absMod p (2 : ℝ) = 2 := by
    have hmem : (2 : ℝ) ∈ Set.Icc (-(p : ℝ) / 2) ((p : ℝ) / 2) := by
      rw [Set.mem_Icc]; constructor <;> linarith [show (7 : ℝ) ≤ p from by exact_mod_cast hp]
    simpa using (absMod_eq_abs_iff hp_pos 2).mpr hmem
  have h3 : absMod p (3 : ℝ) = 3 := by
    have hmem : (3 : ℝ) ∈ Set.Icc (-(p : ℝ) / 2) ((p : ℝ) / 2) := by
      rw [Set.mem_Icc]; constructor <;> linarith [show (7 : ℝ) ≤ p from by exact_mod_cast hp]
    simpa using (absMod_eq_abs_iff hp_pos 3).mpr hmem
  have hsum_ge : (2 : ℝ) * ((n - 1 : ℕ) : ℝ) ≤ lqNormMod 1 p (fun i ↦ (σ i : ℝ)) := by
    rw [lqNormMod_eq_sum_rpow le_rfl]
    simp only [Nat.cast_one, one_div, inv_one, Real.rpow_one, pow_one]
    calc (2 : ℝ) * ((n - 1 : ℕ) : ℝ) = ∑ _ : Fin (n - 1), (2 : ℝ) := by simp [mul_comm]
      _ ≤ ∑ i : Fin (n - 1), absMod p (σ i : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rcases hσ i with hi | hi
          · simp [hi, h2]
          · simp [hi, h3]; norm_num
  intro hlt
  have hltR : (p : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hlt
  linarith

/-- Remark A.3: for `2 ≤ q`, `p ≥ 3 ^ q + 2`, and
`n₁ * 2 ^ q + n₂ * 3 ^ q = p ^ q - 1` with `n = n₁ + n₂ + 1`, we have `4 * n - 3 > 2 * p`. -/
theorem four_mul_sub_three_gt_two_mul_of_two_le {q p n₁ n₂ : ℕ} (hq2 : 2 ≤ q) (hp : 3 ^ q + 2 ≤ p)
    (hrep : n₁ * 2 ^ q + n₂ * 3 ^ q = p ^ q - 1) :
    2 * p < 4 * (n₁ + n₂ + 1) - 3 := by
  have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hp2_le : p ^ 2 ≤ p ^ q := Nat.pow_le_pow_right hp_pos hq2
  have hp2_sub : p ^ 2 - 1 ≤ p ^ q - 1 := Nat.sub_le_sub_right hp2_le 1
  have hmul : (3 ^ q + 2) * p ≤ p ^ 2 := by
    have : (3 ^ q + 2) * p ≤ p * p := Nat.mul_le_mul_right p hp
    simpa [sq] using this
  have hbound : p ^ q - 1 ≤ (n₁ + n₂) * 3 ^ q := by
    have h23 : 2 ^ q ≤ 3 ^ q := Nat.pow_le_pow_left (by decide) q
    calc p ^ q - 1 = n₁ * 2 ^ q + n₂ * 3 ^ q := hrep.symm
      _ ≤ n₁ * 3 ^ q + n₂ * 3 ^ q := Nat.add_le_add_right (Nat.mul_le_mul_left n₁ h23) _
      _ = (n₁ + n₂) * 3 ^ q := (Nat.add_mul n₁ n₂ (3 ^ q)).symm
  have h3pos : 0 < 3 ^ q := Nat.pow_pos (by decide)
  have h1 : p ^ 2 - 1 ≤ (n₁ + n₂) * 3 ^ q := hp2_sub.trans hbound
  have h2 : p * 3 ^ q + 2 * p ≤ p ^ 2 := by linarith
  have h3 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp_pos
  have hmul2 : p * 3 ^ q < (n₁ + n₂) * 3 ^ q := by omega
  have hlt : p < n₁ + n₂ := Nat.lt_of_mul_lt_mul_right hmul2
  omega

/-! ## Concrete $q = 2$ Prime Vectors (`p = 13, 17, 19`) -/

private def natAbsMod (p : ℕ) (a : ℤ) : ℕ :=
  min (a % (p : ℤ)).toNat (p - (a % (p : ℤ)).toNat)

private lemma absMod_intCast_eq_natAbsMod_val {p : ℕ} (hp : 0 < p) (a : ℤ) :
    absMod p (a : ℝ) = (natAbsMod p a : ℝ) := by
  have hpZ : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne'
  have hpZ_pos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp
  let r : ℕ := (a % (p : ℤ)).toNat
  have hr_coe : (r : ℤ) = a % (p : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg a hpZ)
  have hr_lt : r < p := by
    have : a % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos a hpZ_pos
    omega
  have hmod_r : a ≡ (r : ℤ) [ZMOD p] := by
    rw [Int.modEq_iff_dvd, hr_coe]
    exact ⟨-(a / (p : ℤ)), by linarith [Int.mul_ediv_add_emod a (p : ℤ)]⟩
  have hmod_pr : a ≡ -((p - r : ℕ) : ℤ) [ZMOD p] := by
    rw [Nat.cast_sub hr_lt.le]
    obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp hmod_r
    exact Int.modEq_iff_dvd.mpr ⟨c - 1, by linear_combination hc⟩
  dsimp [natAbsMod]
  by_cases hle : r ≤ p - r
  · rw [min_eq_left hle]
    exact (absMod_intCast_eq_iff_modeq hp (Nat.cast_nonneg r) (by omega)).mpr (.inl hmod_r)
  · rw [min_eq_right (Nat.le_of_not_ge hle)]
    exact (absMod_intCast_eq_iff_modeq hp (Nat.cast_nonneg (p - r)) (by omega)).mpr (.inr hmod_pr)

private lemma lqNormMod_two_pow_eq_sum_natAbsMod {p m : ℕ} (hp : 0 < p) (v : Fin m → ℤ) :
    lqNormMod 2 p (fun i ↦ (v i : ℝ)) ^ 2 = ((∑ i : Fin m, natAbsMod p (v i) ^ 2 : ℕ) : ℝ) := by
  rw [lqNormMod_pow_eq_sum (by decide : 1 ≤ 2)]
  simp only [absMod_intCast_eq_natAbsMod_val hp, Nat.cast_sum, Nat.cast_pow]

/-- Concrete $p = 13$ vector `(2^{15}, 3^{12})` of length `27` (`n = 28`) for `q = 2`. -/
def sigma13 : Fin 27 → ℤ := twoThreeVec 15 12

theorem sigma13_def : sigma13 = twoThreeVec 15 12 := by rfl

/-- `sigma13` has squared $\ell^2$ norm modulo `13` equal to `168 = 13^2 - 1`. -/
theorem sigma13_norm_sq :
    lqNormMod 2 13 (fun i ↦ (sigma13 i : ℝ)) ^ 2 = 168 := by
  change lqNormMod 2 ((13 : ℕ) : ℝ) (fun i ↦ (sigma13 i : ℝ)) ^ 2 = ((168 : ℕ) : ℝ)
  rw [lqNormMod_two_pow_eq_sum_natAbsMod (by decide : 0 < 13)]
  have h : (∑ i : Fin 27, natAbsMod 13 (sigma13 i) ^ 2) = 168 := by decide
  exact_mod_cast h

/-- For every `k` not congruent to `0, ±1` modulo `13`, `k • sigma13` has strictly larger $\ell^2$
norm modulo `13` than `sigma13`. -/
theorem sigma13_strict_min (k : ℤ) (hk0 : ¬ ((13 : ℤ) ∣ k))
    (hk1 : ¬ ((13 : ℤ) ∣ k - 1)) (hkm1 : ¬ ((13 : ℤ) ∣ k + 1)) :
    lqNormMod 2 13 (fun i ↦ (sigma13 i : ℝ)) <
      lqNormMod 2 13 (fun i ↦ ((k * sigma13 i : ℤ) : ℝ)) := by
  refine lt_of_pow_lt_pow_left₀ 2 (lqNormMod_nonneg _ _ _) ?_
  rw [sigma13_norm_sq]
  change ((168 : ℕ) : ℝ) < lqNormMod 2 ((13 : ℕ) : ℝ) (fun i ↦ ((k * sigma13 i : ℤ) : ℝ)) ^ 2
  rw [lqNormMod_two_pow_eq_sum_natAbsMod (by decide : 0 < 13)]
  have hr_coe : ((k % 13).toNat : ℤ) = k % 13 := Int.toNat_of_nonneg (Int.emod_nonneg k (by decide))
  have hr_lt : (k % 13).toNat < 13 := by
    have := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 13); omega
  let r : Fin 13 := ⟨(k % 13).toNat, hr_lt⟩
  have hr_eq : ∀ x : ℤ, natAbsMod 13 (k * x) = natAbsMod 13 ((r.val : ℤ) * x) := fun x ↦ by
    dsimp [natAbsMod, r]
    rw [hr_coe, Int.mul_emod k x 13, Int.mul_emod (k % 13) x 13, Int.emod_emod]
  have hr0 : r.val ≠ 0 := fun h0 ↦ hk0 (Int.dvd_of_emod_eq_zero (by dsimp [r] at h0; omega))
  have hr1 : r.val ≠ 1 := fun h1 ↦ hk1 (Int.dvd_of_emod_eq_zero (by dsimp [r] at h1; omega))
  have hr12 : r.val ≠ 12 := fun h12 ↦ hkm1 (Int.dvd_of_emod_eq_zero (by dsimp [r] at h12; omega))
  have hdec : ∀ s : Fin 13, s.val ≠ 0 → s.val ≠ 1 → s.val ≠ 12 →
      168 < ∑ i : Fin 27, natAbsMod 13 ((s.val : ℤ) * sigma13 i) ^ 2 := by decide
  have hsum_eq : (∑ i : Fin 27, natAbsMod 13 (k * sigma13 i) ^ 2) =
      ∑ i : Fin 27, natAbsMod 13 ((r.val : ℤ) * sigma13 i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hr_eq]
  rw [hsum_eq]
  exact_mod_cast hdec r hr0 hr1 hr12

/-- The $p = 17$ vector `(2^{13}, 3^{19})` of length `32` (`n = 33`) listed on `main.tex:756`. -/
def sigma17Paper : Fin 32 → ℤ := twoThreeVec 13 19

theorem sigma17Paper_def : sigma17Paper = twoThreeVec 13 19 := by rfl

/-- On `main.tex:756`, `13 * 4 + 19 * 9 = 223 ≠ 288 = 17^2 - 1`. -/
theorem sigma17Paper_norm_sq_ne :
    lqNormMod 2 17 (fun i ↦ (sigma17Paper i : ℝ)) ^ 2 = 223 ∧ (223 : ℝ) ≠ 17 ^ 2 - 1 := by
  refine ⟨?_, by norm_num⟩
  change lqNormMod 2 ((17 : ℕ) : ℝ) (fun i ↦ (sigma17Paper i : ℝ)) ^ 2 = ((223 : ℕ) : ℝ)
  rw [lqNormMod_two_pow_eq_sum_natAbsMod (by decide : 0 < 17)]
  have h : (∑ i : Fin 32, natAbsMod 17 (sigma17Paper i) ^ 2) = 223 := by decide
  exact_mod_cast h

/-- Despite summing to `223` rather than `288`, `sigma17Paper` still strictly minimizes
`lqNormMod 2 17 (k • sigma17Paper)` among all `k` not congruent to `0, ±1` modulo `17`. -/
theorem sigma17Paper_strict_min (k : ℤ) (hk0 : ¬ ((17 : ℤ) ∣ k))
    (hk1 : ¬ ((17 : ℤ) ∣ k - 1)) (hkm1 : ¬ ((17 : ℤ) ∣ k + 1)) :
    lqNormMod 2 17 (fun i ↦ (sigma17Paper i : ℝ)) <
      lqNormMod 2 17 (fun i ↦ ((k * sigma17Paper i : ℤ) : ℝ)) := by
  refine lt_of_pow_lt_pow_left₀ 2 (lqNormMod_nonneg _ _ _) ?_
  rw [sigma17Paper_norm_sq_ne.1]
  change ((223 : ℕ) : ℝ) < lqNormMod 2 ((17 : ℕ) : ℝ) (fun i ↦ ((k * sigma17Paper i : ℤ) : ℝ)) ^ 2
  rw [lqNormMod_two_pow_eq_sum_natAbsMod (by decide : 0 < 17)]
  have hr_coe : ((k % 17).toNat : ℤ) = k % 17 := Int.toNat_of_nonneg (Int.emod_nonneg k (by decide))
  have hr_lt : (k % 17).toNat < 17 := by
    have := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 17); omega
  let r : Fin 17 := ⟨(k % 17).toNat, hr_lt⟩
  have hr_eq : ∀ x : ℤ, natAbsMod 17 (k * x) = natAbsMod 17 ((r.val : ℤ) * x) := fun x ↦ by
    dsimp [natAbsMod, r]
    rw [hr_coe, Int.mul_emod k x 17, Int.mul_emod (k % 17) x 17, Int.emod_emod]
  have hr0 : r.val ≠ 0 := fun h0 ↦ hk0 (Int.dvd_of_emod_eq_zero (by dsimp [r] at h0; omega))
  have hr1 : r.val ≠ 1 := fun h1 ↦ hk1 (Int.dvd_of_emod_eq_zero (by dsimp [r] at h1; omega))
  have hr16 : r.val ≠ 16 := fun h16 ↦ hkm1 (Int.dvd_of_emod_eq_zero (by dsimp [r] at h16; omega))
  have hdec : ∀ s : Fin 17, s.val ≠ 0 → s.val ≠ 1 → s.val ≠ 16 →
      223 < ∑ i : Fin 32, natAbsMod 17 ((s.val : ℤ) * sigma17Paper i) ^ 2 := by decide
  have hsum_eq : (∑ i : Fin 32, natAbsMod 17 (k * sigma17Paper i) ^ 2) =
      ∑ i : Fin 32, natAbsMod 17 ((r.val : ℤ) * sigma17Paper i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hr_eq]
  rw [hsum_eq]
  exact_mod_cast hdec r hr0 hr1 hr16

/-- The `16`-coordinate vector `(2^3, 3^3, 4^1, 5^4, 6^3, 7^2)` over `p = 19` from
`main.tex:761`. -/
def sigma19Paper : Fin 16 → ℤ :=
  ![2, 2, 2, 3, 3, 3, 4, 5, 5, 5, 5, 6, 6, 6, 7, 7]

theorem sigma19Paper_def :
    sigma19Paper = ![2, 2, 2, 3, 3, 3, 4, 5, 5, 5, 5, 6, 6, 6, 7, 7] := by rfl

/-- On `main.tex:761`, `sigma19Paper` has `16` entries with sum of squares
`361 = 19^2 ≠ 19^2 - 1`. -/
theorem sigma19Paper_norm_sq_ne :
    lqNormMod 2 19 (fun i ↦ (sigma19Paper i : ℝ)) ^ 2 = 361 ∧ (361 : ℝ) ≠ 19 ^ 2 - 1 := by
  refine ⟨?_, by norm_num⟩
  change lqNormMod 2 ((19 : ℕ) : ℝ) (fun i ↦ (sigma19Paper i : ℝ)) ^ 2 = ((361 : ℕ) : ℝ)
  rw [lqNormMod_two_pow_eq_sum_natAbsMod (by decide : 0 < 19)]
  have h : (∑ i : Fin 16, natAbsMod 19 (sigma19Paper i) ^ 2) = 361 := by decide
  exact_mod_cast h

/-- Corrected `17`-coordinate vector `(2^5, 3^2, 4^1, 5^4, 6^3, 7^2)` over `p = 19`, giving
dimension `n = 18` for `q = 2`. -/
def sigma19 : Fin 17 → ℤ :=
  ![2, 2, 2, 2, 2, 3, 3, 4, 5, 5, 5, 5, 6, 6, 6, 7, 7]

theorem sigma19_def :
    sigma19 = ![2, 2, 2, 2, 2, 3, 3, 4, 5, 5, 5, 5, 6, 6, 6, 7, 7] := by rfl

theorem sigma19_abs_le : ∀ i : Fin 17, |sigma19 i| ≤ 9 := by decide

theorem sigma19_ne_pm1 : ∀ i : Fin 17, sigma19 i ≠ 1 ∧ sigma19 i ≠ -1 := by decide

theorem sigma19_sum : ∑ i : Fin 17, sigma19 i = 72 := by decide

/-- `sigma19` has squared $\ell^2$ norm modulo `19` equal to `360 = 19^2 - 1`. -/
theorem sigma19_norm_sq :
    lqNormMod 2 19 (fun i ↦ (sigma19 i : ℝ)) ^ 2 = 360 := by
  change lqNormMod 2 ((19 : ℕ) : ℝ) (fun i ↦ (sigma19 i : ℝ)) ^ 2 = ((360 : ℕ) : ℝ)
  rw [lqNormMod_two_pow_eq_sum_natAbsMod (by decide : 0 < 19)]
  have h : (∑ i : Fin 17, natAbsMod 19 (sigma19 i) ^ 2) = 360 := by decide
  exact_mod_cast h

/-- For every `k` not congruent to `0, ±1` modulo `19`, `k • sigma19` has strictly larger $\ell^2$
norm modulo `19` than `sigma19` (at least `392 > 360`). -/
theorem sigma19_strict_min (k : ℤ) (hk0 : ¬ ((19 : ℤ) ∣ k))
    (hk1 : ¬ ((19 : ℤ) ∣ k - 1)) (hkm1 : ¬ ((19 : ℤ) ∣ k + 1)) :
    lqNormMod 2 19 (fun i ↦ (sigma19 i : ℝ)) <
      lqNormMod 2 19 (fun i ↦ ((k * sigma19 i : ℤ) : ℝ)) := by
  refine lt_of_pow_lt_pow_left₀ 2 (lqNormMod_nonneg _ _ _) ?_
  rw [sigma19_norm_sq]
  change ((360 : ℕ) : ℝ) < lqNormMod 2 ((19 : ℕ) : ℝ) (fun i ↦ ((k * sigma19 i : ℤ) : ℝ)) ^ 2
  rw [lqNormMod_two_pow_eq_sum_natAbsMod (by decide : 0 < 19)]
  have hr_coe : ((k % 19).toNat : ℤ) = k % 19 := Int.toNat_of_nonneg (Int.emod_nonneg k (by decide))
  have hr_lt : (k % 19).toNat < 19 := by
    have := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 19); omega
  let r : Fin 19 := ⟨(k % 19).toNat, hr_lt⟩
  have hr_eq : ∀ x : ℤ, natAbsMod 19 (k * x) = natAbsMod 19 ((r.val : ℤ) * x) := fun x ↦ by
    dsimp [natAbsMod, r]
    rw [hr_coe, Int.mul_emod k x 19, Int.mul_emod (k % 19) x 19, Int.emod_emod]
  have hr0 : r.val ≠ 0 := fun h0 ↦ hk0 (Int.dvd_of_emod_eq_zero (by dsimp [r] at h0; omega))
  have hr1 : r.val ≠ 1 := fun h1 ↦ hk1 (Int.dvd_of_emod_eq_zero (by dsimp [r] at h1; omega))
  have hr18 : r.val ≠ 18 := fun h18 ↦ hkm1 (Int.dvd_of_emod_eq_zero (by dsimp [r] at h18; omega))
  have hdec : ∀ s : Fin 19, s.val ≠ 0 → s.val ≠ 1 → s.val ≠ 18 →
      360 < ∑ i : Fin 17, natAbsMod 19 ((s.val : ℤ) * sigma19 i) ^ 2 := by decide
  have hsum_eq : (∑ i : Fin 17, natAbsMod 19 (k * sigma19 i) ^ 2) =
      ∑ i : Fin 17, natAbsMod 19 ((r.val : ℤ) * sigma19 i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hr_eq]
  rw [hsum_eq]
  exact_mod_cast hdec r hr0 hr1 hr18

end Papers.arxiv_2305_19777
