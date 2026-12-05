module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Ballantine, Mircea Merca,
   "$6$-regular partitions: new combinatorial properties, congruences, and linear inequalities",
   arXiv:2302.01253 (v1), https://arxiv.org/abs/2302.01253. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Multiplicity
public import Mathlib.RingTheory.PowerSeries.Expand
public import Papers.arxiv_2302_01253.Defs

import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Congruences Modulo $3$ for $6$-Regular and $3$-Regular Partitions

This module formalizes, in Lean with standard axioms, the modulo-$3$ Ramanujan theta
generating-series factorizations, binary quadratic-form Diophantine obstructions, and infinite
families of arithmetic-progression congruences modulo $3$ for $b_6(n)$ and $b_3(n)$ from Cristina
Ballantine and Mircea Merca, "$6$-regular partitions: new combinatorial properties, congruences,
and linear inequalities" (`arXiv:2302.01253v1`).

## Main declarations

- **Modulo-$3$ generating-series identities**: `zmod_three_pow_three_eq_expand`,
  `zmod_three_one_sub_pow_three`, `pentagonalSeries_zmod_three_pow_three`,
  `expand_two_pentagonalSeries_zmod_three_pow_three`, `bRegularSeries_six_zmod_three_eq`,
  `rescale_neg_one_bRegularSeries_six_zmod_three_eq`, `bRegularSeries_three_zmod_three_eq`.
- **Diophantine quadratic-form obstructions**: `odd_multiplicity_int_prime_iff`,
  `sq_add_sq_ne_pow_odd_mul`, `sq_add_two_mul_sq_ne_pow_odd_mul`,
  `sq_add_sq_ne_two_mul_pow_odd_mul`, `sq_add_sq_ne_of_odd_multiplicity`,
  `not_isSquare_neg_six_zmod`, `sq_add_six_mul_sq_ne_two_mul_pow_odd_mul`,
  `sq_add_six_mul_sq_ne_two_mul_of_odd_multiplicity`.
- **Arithmetic-progression congruences for $b_6(n)$ and $b_3(n)$**:
  `twenty_four_dvd_b6_prog_num_int`, `twenty_four_dvd_b6_prog_num_nat`,
  `b6Int_prog_mod_three_eq_zero`, `b6_prog_mod_three_eq_zero`,
  `b6Int_prime_sq_mod_three_eq_zero`, `b6_prime_sq_mod_three_eq_zero`,
  `b6Int_hou_prog_mod_three_eq_zero`, `b6_hou_prog_mod_three_eq_zero`,
  `b6Int_hou_prime_sq_mod_three_eq_zero`, `b6_hou_prime_sq_mod_three_eq_zero`,
  `alphaPrime_cast_zmod`, `alphaPrime_eq_val_neg_five_mul_inv`,
  `b6_alphaPrime_mod_three_eq_zero`, `b6_alphaPrime_mod_three_eq_zero_of_le_sub_one`,
  `b3Int_prog_mod_three_eq_zero`, `b3_prog_mod_three_eq_zero`, `b3_prime_sq_mod_three_eq_zero`.
- **Intended-domain joint-satisfiability witnesses**: `b6_prog_witness_five_seven`,
  `b6_hou_prog_witness_thirteen_seventeen`, `b6_alphaPrime_witness_seven`,
  `b3_prog_witness_five_seven`.

## Source correspondence

Source file: `main.tex` (`arXiv:2302.01253v1`):

- Lines 183–190 (`\label{hou_6}`, `\label{hou_6_0}`): `b6Int_hou_prog_mod_three_eq_zero`,
  `b6_hou_prog_mod_three_eq_zero`, `b6Int_hou_prime_sq_mod_three_eq_zero`,
  `b6_hou_prime_sq_mod_three_eq_zero`.
- Lines 194–204 (Theorem 1.1, `\label{th1}`, `\label{hou_6_gen}`):
  `b6Int_prog_mod_three_eq_zero`, `b6_prog_mod_three_eq_zero`,
  `b6Int_prime_sq_mod_three_eq_zero`, `b6_prime_sq_mod_three_eq_zero`.
- Lines 207–208: `alphaPrime_eq_floor_div_mod`, `alphaPrime_cast_zmod`,
  `alphaPrime_eq_val_neg_five_mul_inv`.
- Lines 211–213 (Corollary 1.2): `b6_alphaPrime_mod_three_eq_zero`,
  `b6_alphaPrime_mod_three_eq_zero_of_le_sub_one`.
- Lines 514–537 (Section 2, proof of Theorem 1.1, `\label{eq-dio}`):
  `zmod_three_pow_three_eq_expand`, `zmod_three_one_sub_pow_three`,
  `pentagonalSeries_zmod_three_pow_three`, `expand_two_pentagonalSeries_zmod_three_pow_three`,
  `bRegularSeries_six_zmod_three_eq`, `rescale_neg_one_bRegularSeries_six_zmod_three_eq`,
  `b6_mod_three_eq_zero_of_forall_sq_add_mul_sq`, `sq_add_two_mul_sq_ne_pow_odd_mul`.
- Lines 543–549 (Remark 3, Theorem 2.1): `bRegularSeries_three_zmod_three_eq`,
  `b3_mod_three_eq_zero_of_forall_sq_add_sq`, `twelve_dvd_b3_prog_num_int`,
  `twelve_dvd_b3_prog_num_nat`, `b3Int_prog_mod_three_eq_zero`, `b3_prog_mod_three_eq_zero`,
  `b3_prime_sq_mod_three_eq_zero`.
-/

public section

open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2302_01253

/-! ### 1. Modulo-$3$ Theta Generating-Series Identities and Coefficient Vanishing -/

private lemma frobenius_zmod_three_eq_id : frobenius (ZMod 3) 3 = RingHom.id (ZMod 3) := by
  ext x; fin_cases x <;> decide

/-- Frobenius cube-dilation identity $f^3 = f(X^3)$ in $(\mathbb{Z} / 3\mathbb{Z})\llbracket X
\rrbracket$. -/
theorem zmod_three_pow_three_eq_expand (f : (ZMod 3)⟦X⟧) :
    f ^ 3 = PowerSeries.expand 3 (NeZero.ne 3) f := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [← PowerSeries.map_frobenius_expand (p := 3) (hp := NeZero.ne 3),
    frobenius_zmod_three_eq_id, PowerSeries.map_id]
  rfl

/-- Characteristic-$3$ binomial identity $(1 - f)^3 = 1 - f^3$ in
$(\mathbb{Z} / 3\mathbb{Z})\llbracket X \rrbracket$. -/
theorem zmod_three_one_sub_pow_three (f : (ZMod 3)⟦X⟧) : (1 - f) ^ 3 = 1 - f ^ 3 := by
  have h3 : (3 : (ZMod 3)⟦X⟧) = 0 :=
    calc (3 : (ZMod 3)⟦X⟧) = PowerSeries.C (3 : ZMod 3) := (map_ofNat PowerSeries.C 3).symm
      _ = PowerSeries.C 0 := congrArg PowerSeries.C (by decide)
      _ = 0 := map_zero PowerSeries.C
  calc
    (1 - f) ^ 3 = 1 - f ^ 3 - 3 * f * (1 - f) := by ring
    _ = 1 - f ^ 3 := by rw [h3]; ring

/-- Cube identity $(X; X)_\infty^3 = (X^3; X^3)_\infty$ in
$(\mathbb{Z} / 3\mathbb{Z})\llbracket X \rrbracket$. -/
theorem pentagonalSeries_zmod_three_pow_three :
    PowerSeries.pentagonalSeries (ZMod 3) ^ 3 =
      PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.pentagonalSeries (ZMod 3)) :=
  zmod_three_pow_three_eq_expand _

/-- Dilated cube identity $(X^2; X^2)_\infty^3 = (X^6; X^6)_\infty$ in
$(\mathbb{Z} / 3\mathbb{Z})\llbracket X \rrbracket$. -/
theorem expand_two_pentagonalSeries_zmod_three_pow_three :
    PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries (ZMod 3)) ^ 3 =
      PowerSeries.expand 6 (NeZero.ne 6) (PowerSeries.pentagonalSeries (ZMod 3)) := by
  rw [zmod_three_pow_three_eq_expand, ← PowerSeries.expand_mul 3 (NeZero.ne 3) 2 (NeZero.ne 2)]

/-- Modulo-$3$ theta factorization $\sum_{n \ge 0} b_6(n) X^n = (X^2; X^2)_\infty \psi(X)$ in
$(\mathbb{Z} / 3\mathbb{Z})\llbracket X \rrbracket$. -/
theorem bRegularSeries_six_zmod_three_eq :
    bRegularSeries (ZMod 3) 6 =
      PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries (ZMod 3)) *
        PowerSeries.ramanujanPsi (ZMod 3) := by
  refine (PowerSeries.isUnit_pentagonalSeries (ZMod 3)).mul_right_cancel ?_
  rw [bRegularSeries_six_mul_pentagonalSeries,
    ← expand_two_pentagonalSeries_zmod_three_pow_three, mul_assoc, mul_comm
      (PowerSeries.ramanujanPsi (ZMod 3)), PowerSeries.pentagonalSeries_mul_ramanujanPsi]
  ring

private lemma rescale_neg_one_expand_even {R : Type*} [CommRing R] (m : ℕ) (hm : 2 * m ≠ 0)
    (f : R⟦X⟧) :
    PowerSeries.rescale (-1 : R) (PowerSeries.expand (2 * m) hm f) =
      PowerSeries.expand (2 * m) hm f := by
  ext n; rw [PowerSeries.coeff_rescale]
  by_cases hd : 2 * m ∣ n
  · obtain ⟨k, rfl⟩ := hd
    have hev : Even (2 * m * k) := ⟨m * k, by ring⟩
    rw [hev.neg_one_pow, one_mul]
  · rw [PowerSeries.coeff_expand_of_not_dvd (2 * m) hm f hd, mul_zero]

private lemma pentagonal_mul_expand_four_mul_rescale {R : Type*} [CommRing R] :
    PowerSeries.pentagonalSeries R *
        PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.pentagonalSeries R) *
        PowerSeries.rescale (-1 : R) (PowerSeries.pentagonalSeries R) =
      PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) ^ 3 := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  set E2 := PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R)
  set E4 := PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.pentagonalSeries R)
  have h1 := (PowerSeries.tprod_one_sub_odd_mul_expand_two (R := R)).symm
  have h2 := (PowerSeries.tprod_one_add_odd_mul_expand_two (R := R)).symm
  calc
    PowerSeries.pentagonalSeries R * E4 *
        PowerSeries.rescale (-1 : R) (PowerSeries.pentagonalSeries R)
      = ((∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (2 * n + 1))) *
          (∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * n + 1))) * E4) * E2 ^ 2 := by
          nth_rw 1 [h1]; rw [h2]; ring
    _ = E2 ^ 3 := by
          rw [PowerSeries.tprod_one_add_odd_mul_tprod_one_sub_odd,
            PowerSeries.tprod_one_sub_four_add_two_mul_expand_four]; ring

/-- Signed modulo-$3$ pentagonal factorization
$\sum_{n \ge 0} b_6(n) (-X)^n = (X; X)_\infty (X^4; X^4)_\infty$ in
$(\mathbb{Z} / 3\mathbb{Z})\llbracket X \rrbracket$. -/
theorem rescale_neg_one_bRegularSeries_six_zmod_three_eq :
    PowerSeries.rescale (-1 : ZMod 3) (bRegularSeries (ZMod 3) 6) =
      PowerSeries.pentagonalSeries (ZMod 3) *
        PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.pentagonalSeries (ZMod 3)) := by
  refine (PowerSeries.isUnit_rescale_pentagonalSeries (ZMod 3) (-1)).mul_right_cancel ?_
  rw [← map_mul, bRegularSeries_six_mul_pentagonalSeries,
    rescale_neg_one_expand_even 3 (NeZero.ne 6),
    ← expand_two_pentagonalSeries_zmod_three_pow_three, pentagonal_mul_expand_four_mul_rescale]

/-- Signed theta-to-pentagonal identity $(X^2; X^2)_\infty \psi(-X) = (X; X)_\infty
(X^4; X^4)_\infty$ in $(\mathbb{Z} / 3\mathbb{Z})\llbracket X \rrbracket$. -/
theorem rescale_neg_one_expand_two_pentagonal_mul_psi_zmod_three :
    PowerSeries.rescale (-1 : ZMod 3)
        (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries (ZMod 3)) *
          PowerSeries.ramanujanPsi (ZMod 3)) =
      PowerSeries.pentagonalSeries (ZMod 3) *
        PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.pentagonalSeries (ZMod 3)) := by
  rw [← bRegularSeries_six_zmod_three_eq, rescale_neg_one_bRegularSeries_six_zmod_three_eq]

/-- Modulo-$3$ pentagonal-square factorization $\sum_{n \ge 0} b_3(n) X^n = (X; X)_\infty^2$ in
$(\mathbb{Z} / 3\mathbb{Z})\llbracket X \rrbracket$. -/
theorem bRegularSeries_three_zmod_three_eq :
    bRegularSeries (ZMod 3) 3 = PowerSeries.pentagonalSeries (ZMod 3) ^ 2 := by
  refine (PowerSeries.isUnit_pentagonalSeries (ZMod 3)).mul_right_cancel ?_
  rw [bRegularSeries_three_mul_pentagonalSeries, ← pentagonalSeries_zmod_three_pow_three]
  ring

private lemma nat_mod_three_eq_zero_of_cast_zmod {n : ℕ} (h : (n : ZMod 3) = 0) : n % 3 = 0 :=
  Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff n 3).mp h)

private lemma twenty_four_mul_pentagonal_add_one (i : ℤ) :
    24 * (pentagonal i : ℤ) + 1 = (6 * i - 1) ^ 2 := by
  have hp := two_mul_natCast_pentagonal i
  linarith [show (6 * i - 1) ^ 2 = 12 * (i * (3 * i - 1)) + 1 by ring]

private lemma eight_mul_tri_add_one (k : ℕ) :
    8 * ((k * (k + 1) / 2 : ℕ) : ℤ) + 1 = (2 * (k : ℤ) + 1) ^ 2 := by
  have ht : (2 : ℤ) * ((k * (k + 1) / 2 : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by
    exact_mod_cast Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
  linarith [show (2 * (k : ℤ) + 1) ^ 2 = 4 * ((k : ℤ) * ((k : ℤ) + 1)) + 1 by ring]

/-- If $m \in \mathbb{N}$ cannot be written as $p_i + 4 p_k$ for generalized pentagonal numbers,
then $b_6(m) \equiv 0 \pmod{3}$. -/
theorem b6_mod_three_eq_zero_of_forall_pentagonal_add_four (m : ℕ)
    (h : ∀ i k : ℤ, pentagonal i + 4 * pentagonal k ≠ m) :
    b6 m % 3 = 0 := by
  apply nat_mod_three_eq_zero_of_cast_zmod
  rw [b6_def, ← coeff_bRegularSeries (ZMod 3) 6 m]
  have h0 : (-1 : ZMod 3) ^ m * (bRegularSeries (ZMod 3) 6).coeff m = 0 := by
    rw [← PowerSeries.coeff_rescale, rescale_neg_one_bRegularSeries_six_zmod_three_eq,
      PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun uv huv ↦ ?_
    rw [Finset.mem_antidiagonal] at huv
    by_cases hu : uv.1 ∈ Set.range pentagonal
    · obtain ⟨i, hi⟩ := hu
      by_cases hd : 4 ∣ uv.2
      · obtain ⟨w, hw⟩ := hd
        rw [hw, PowerSeries.coeff_expand_mul]
        by_cases hw' : w ∈ Set.range pentagonal
        · obtain ⟨k, rfl⟩ := hw'
          exact absurd (by omega : pentagonal i + 4 * pentagonal k = m) (h i k)
        · rw [PowerSeries.coeff_pentagonalSeries_eq_zero (ZMod 3) hw', mul_zero]
      · rw [PowerSeries.coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ hd, mul_zero]
    · rw [PowerSeries.coeff_pentagonalSeries_eq_zero (ZMod 3) hu, zero_mul]
  exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero m (by decide))

/-- If $x^2 + (2y)^2 = 24m + 5$ has no integer solutions $(x, y)$, then $b_6(m) \equiv 0
\pmod{3}$. -/
theorem b6_mod_three_eq_zero_of_forall_sq_add_mul_sq (m : ℕ)
    (h : ∀ x y : ℤ, x ^ 2 + (2 * y) ^ 2 ≠ 24 * (m : ℤ) + 5) :
    b6 m % 3 = 0 := by
  refine b6_mod_three_eq_zero_of_forall_pentagonal_add_four m fun i k hm ↦ ?_
  refine h (6 * i - 1) (6 * k - 1) ?_
  have h1 := twenty_four_mul_pentagonal_add_one i
  have h2 := twenty_four_mul_pentagonal_add_one k
  have hm' : (pentagonal i : ℤ) + 4 * (pentagonal k : ℤ) = (m : ℤ) := by exact_mod_cast hm
  linarith [show (2 * (6 * k - 1)) ^ 2 = 4 * (6 * k - 1) ^ 2 by ring]

/-- If $m \in \mathbb{N}$ cannot be written as $2 p_i + k(k + 1) / 2$ with $i \in \mathbb{Z}$ and
$k \in \mathbb{N}$, then $b_6(m) \equiv 0 \pmod{3}$. -/
theorem b6_mod_three_eq_zero_of_forall_two_pentagonal_add_tri (m : ℕ)
    (h : ∀ (i : ℤ) (k : ℕ), 2 * pentagonal i + k * (k + 1) / 2 ≠ m) :
    b6 m % 3 = 0 := by
  apply nat_mod_three_eq_zero_of_cast_zmod
  rw [b6_def, ← coeff_bRegularSeries (ZMod 3) 6 m, bRegularSeries_six_zmod_three_eq,
    PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun uv huv ↦ ?_
  rw [Finset.mem_antidiagonal] at huv
  by_cases hd : 2 ∣ uv.1
  · obtain ⟨w, hw⟩ := hd
    rw [hw, PowerSeries.coeff_expand_mul]
    by_cases hw' : w ∈ Set.range pentagonal
    · obtain ⟨i, rfl⟩ := hw'
      by_cases htri : ∃ k : ℕ, k * (k + 1) / 2 = uv.2
      · obtain ⟨k, hk⟩ := htri
        exact absurd (by omega : 2 * pentagonal i + k * (k + 1) / 2 = m) (h i k)
      · push Not at htri
        rw [PowerSeries.coeff_ramanujanPsi_eq_zero (ZMod 3) htri, mul_zero]
    · rw [PowerSeries.coeff_pentagonalSeries_eq_zero (ZMod 3) hw', zero_mul]
  · rw [PowerSeries.coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ hd, zero_mul]

/-- If $u^2 + 6 v^2 = 2 (24m + 5)$ has no integer solutions $(u, v)$, then $b_6(m) \equiv 0
\pmod{3}$. -/
theorem b6_mod_three_eq_zero_of_forall_sq_add_six_mul_sq (m : ℕ)
    (h : ∀ u v : ℤ, u ^ 2 + 6 * v ^ 2 ≠ 2 * (24 * (m : ℤ) + 5)) :
    b6 m % 3 = 0 := by
  refine b6_mod_three_eq_zero_of_forall_two_pentagonal_add_tri m fun i k hm ↦ ?_
  refine h (2 * (6 * i - 1)) (2 * (k : ℤ) + 1) ?_
  have h1 := twenty_four_mul_pentagonal_add_one i
  have h2 := eight_mul_tri_add_one k
  have hm' : 2 * (pentagonal i : ℤ) + ((k * (k + 1) / 2 : ℕ) : ℤ) = (m : ℤ) := by
    exact_mod_cast hm
  linarith [show (2 * (6 * i - 1)) ^ 2 = 4 * (6 * i - 1) ^ 2 by ring]

/-- If $m \in \mathbb{N}$ is not the sum of two generalized pentagonal numbers, then $b_3(m) \equiv
0 \pmod{3}$. -/
theorem b3_mod_three_eq_zero_of_forall_pentagonal_add (m : ℕ)
    (h : ∀ i k : ℤ, pentagonal i + pentagonal k ≠ m) :
    b3 m % 3 = 0 := by
  apply nat_mod_three_eq_zero_of_cast_zmod
  rw [b3_def, ← coeff_bRegularSeries (ZMod 3) 3 m, bRegularSeries_three_zmod_three_eq, sq,
    PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun uv huv ↦ ?_
  rw [Finset.mem_antidiagonal] at huv
  by_cases hu : uv.1 ∈ Set.range pentagonal
  · obtain ⟨i, hi⟩ := hu
    by_cases hv : uv.2 ∈ Set.range pentagonal
    · obtain ⟨k, hk⟩ := hv
      exact absurd (by omega : pentagonal i + pentagonal k = m) (h i k)
    · rw [PowerSeries.coeff_pentagonalSeries_eq_zero (ZMod 3) hv, mul_zero]
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero (ZMod 3) hu, zero_mul]

/-- If $x^2 + y^2 = 2 (12m + 1)$ has no integer solutions $(x, y)$, then $b_3(m) \equiv 0
\pmod{3}$. -/
theorem b3_mod_three_eq_zero_of_forall_sq_add_sq (m : ℕ)
    (h : ∀ x y : ℤ, x ^ 2 + y ^ 2 ≠ 2 * (12 * (m : ℤ) + 1)) :
    b3 m % 3 = 0 := by
  refine b3_mod_three_eq_zero_of_forall_pentagonal_add m fun i k hm ↦ ?_
  refine h (6 * i - 1) (6 * k - 1) ?_
  have h1 := twenty_four_mul_pentagonal_add_one i
  have h2 := twenty_four_mul_pentagonal_add_one k
  have hm' : (pentagonal i : ℤ) + (pentagonal k : ℤ) = (m : ℤ) := by exact_mod_cast hm
  linarith

/-! ### 2. Diophantine Binary Quadratic-Form Obstructions -/

/-- For a prime $p$ and any $N \in \mathbb{Z}$, `multiplicity (p : ℤ) N` is odd if and only if
$N = p^{2e + 1} M$ for some $e \in \mathbb{N}$ and $M \in \mathbb{Z}$ with $p \nmid M$. -/
theorem odd_multiplicity_int_prime_iff {p : ℕ} (hp : p.Prime) (N : ℤ) :
    Odd (multiplicity (p : ℤ) N) ↔
      ∃ (e : ℕ) (M : ℤ), N = (p : ℤ) ^ (2 * e + 1) * M ∧ ¬ (p : ℤ) ∣ M := by
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  constructor
  · rintro ⟨e, he⟩
    have hfin : FiniteMultiplicity (p : ℤ) N := by
      by_contra hnf
      rw [multiplicity_eq_zero_of_not_finiteMultiplicity hnf] at he
      omega
    obtain ⟨M, hM⟩ := he ▸ pow_multiplicity_dvd (p : ℤ) N
    refine ⟨e, M, hM, fun hdvd ↦ ?_⟩
    obtain ⟨K, rfl⟩ := hdvd
    refine hfin.not_pow_dvd_of_multiplicity_lt (m := 2 * e + 2) (by omega) ?_
    exact ⟨K, by rw [hM]; ring⟩
  · rintro ⟨e, M, rfl, hM⟩
    have hnot : ¬ (p : ℤ) ^ (2 * e + 2) ∣ (p : ℤ) ^ (2 * e + 1) * M := by
      rintro ⟨K, hK⟩
      refine hM ⟨K, ?_⟩
      apply mul_left_cancel₀ (pow_ne_zero (2 * e + 1) hp0)
      linarith [show (p : ℤ) ^ (2 * e + 2) * K = (p : ℤ) ^ (2 * e + 1) * ((p : ℤ) * K) by ring]
    rw [multiplicity_eq_of_dvd_of_not_dvd (dvd_mul_right _ _) hnot]
    exact ⟨e, rfl⟩

/-- Binary quadratic-form descent obstruction: if $-d$ is not a square modulo a prime $p$,
$p \nmid c$, and $p \nmid M$, then $x^2 + d y^2 = c p^{2e + 1} M$ has no integer solutions. -/
theorem sq_add_mul_sq_ne_of_not_isSquare {p : ℕ} (hp : p.Prime) {d c M : ℤ}
    (hsq : ¬ IsSquare ((-d : ℤ) : ZMod p)) (hc : ¬ (p : ℤ) ∣ c) (hM : ¬ (p : ℤ) ∣ M)
    (e : ℕ) (x y : ℤ) :
    x ^ 2 + d * y ^ 2 ≠ c * (p : ℤ) ^ (2 * e + 1) * M := by
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hleg : legendreSym p (-d) = -1 := (legendreSym.eq_neg_one_iff p).mpr hsq
  induction e generalizing x y with
  | zero =>
    intro hxy
    have hdvd : (p : ℤ) ∣ x ^ 2 - (-d) * y ^ 2 :=
      ⟨c * M, by linarith [show c * (p : ℤ) ^ (2 * 0 + 1) * M = (p : ℤ) * (c * M) by ring]⟩
    obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩⟩ := legendreSym.prime_dvd_of_eq_neg_one hleg hdvd
    have hcm : (p : ℤ) ∣ c * M := by
      refine ⟨x' ^ 2 + d * y' ^ 2, ?_⟩
      apply mul_left_cancel₀ hp0
      linarith [show ((p : ℤ) * x') ^ 2 + d * ((p : ℤ) * y') ^ 2 =
          (p : ℤ) * ((p : ℤ) * (x' ^ 2 + d * y' ^ 2)) by ring,
        show c * (p : ℤ) ^ (2 * 0 + 1) * M = (p : ℤ) * (c * M) by ring]
    rcases hp_int.dvd_or_dvd hcm with hpc | hpM
    · exact hc hpc
    · exact hM hpM
  | succ e ih =>
    intro hxy
    have hdvd : (p : ℤ) ∣ x ^ 2 - (-d) * y ^ 2 :=
      ⟨c * (p : ℤ) ^ (2 * e + 2) * M, by
        linarith [show c * (p : ℤ) ^ (2 * (e + 1) + 1) * M =
          (p : ℤ) * (c * (p : ℤ) ^ (2 * e + 2) * M) by ring]⟩
    obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩⟩ := legendreSym.prime_dvd_of_eq_neg_one hleg hdvd
    refine ih x' y' ?_
    apply mul_left_cancel₀ (pow_ne_zero 2 hp0)
    linarith [show ((p : ℤ) * x') ^ 2 + d * ((p : ℤ) * y') ^ 2 =
        (p : ℤ) ^ 2 * (x' ^ 2 + d * y' ^ 2) by ring,
      show c * (p : ℤ) ^ (2 * (e + 1) + 1) * M =
        (p : ℤ) ^ 2 * (c * (p : ℤ) ^ (2 * e + 1) * M) by ring]

/-- For a prime $p \equiv 3 \pmod{4}$, $-1$ is not a square in $\mathbb{Z} / p\mathbb{Z}$. -/
theorem not_isSquare_neg_one_zmod_of_mod_four_eq_three {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) :
    ¬ IsSquare (-1 : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [ZMod.exists_sq_eq_neg_one_iff]
  exact not_not.mpr hp4

/-- Sum-of-two-squares obstruction: if $p \equiv 3 \pmod{4}$ is prime and $p \nmid M$, then
$x^2 + y^2 \ne p^{2e + 1} M$ for all $x, y \in \mathbb{Z}$. -/
theorem sq_add_sq_ne_pow_odd_mul {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) {e : ℕ} {M : ℤ}
    (hM : ¬ (p : ℤ) ∣ M) (x y : ℤ) :
    x ^ 2 + y ^ 2 ≠ (p : ℤ) ^ (2 * e + 1) * M := by
  have hnot1 : ¬ (p : ℤ) ∣ (1 : ℤ) := fun hd ↦ by
    have := Int.le_of_dvd zero_lt_one hd; omega
  have h := sq_add_mul_sq_ne_of_not_isSquare hp (d := 1) (c := 1)
    (by simpa using not_isSquare_neg_one_zmod_of_mod_four_eq_three hp hp4) hnot1 hM e x y
  simpa using h

/-- Specialization of `sq_add_sq_ne_pow_odd_mul` to $x^2 + (2y)^2 \ne p^{2e + 1} M$. -/
theorem sq_add_two_mul_sq_ne_pow_odd_mul {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) {e : ℕ} {M : ℤ}
    (hM : ¬ (p : ℤ) ∣ M) (x y : ℤ) :
    x ^ 2 + (2 * y) ^ 2 ≠ (p : ℤ) ^ (2 * e + 1) * M :=
  sq_add_sq_ne_pow_odd_mul hp hp4 hM x (2 * y)

/-- Twice-sum-of-two-squares obstruction: if $p \equiv 3 \pmod{4}$ is prime and $p \nmid M$, then
$x^2 + y^2 \ne 2 p^{2e + 1} M$ for all $x, y \in \mathbb{Z}$. -/
theorem sq_add_sq_ne_two_mul_pow_odd_mul {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) {e : ℕ} {M : ℤ}
    (hM : ¬ (p : ℤ) ∣ M) (x y : ℤ) :
    x ^ 2 + y ^ 2 ≠ 2 * ((p : ℤ) ^ (2 * e + 1) * M) := by
  have hnot2 : ¬ (p : ℤ) ∣ (2 : ℤ) := fun hd ↦ by
    have hle := Int.le_of_dvd (by decide : (0 : ℤ) < 2) hd
    omega
  have h := sq_add_mul_sq_ne_of_not_isSquare hp (d := 1) (c := 2)
    (by simpa using not_isSquare_neg_one_zmod_of_mod_four_eq_three hp hp4) hnot2 hM e x y
  simpa [mul_assoc] using h

/-- Multiplicity form of the sum-of-two-squares obstruction: if $p \equiv 3 \pmod{4}$ is prime and
`multiplicity (p : ℤ) N` is odd, then $x^2 + y^2 \ne N$ for all $x, y \in \mathbb{Z}$. -/
theorem sq_add_sq_ne_of_odd_multiplicity {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) {N : ℤ}
    (hN : Odd (multiplicity (p : ℤ) N)) (x y : ℤ) :
    x ^ 2 + y ^ 2 ≠ N := by
  obtain ⟨e, M, rfl, hM⟩ := (odd_multiplicity_int_prime_iff hp N).mp hN
  exact sq_add_sq_ne_pow_odd_mul hp hp4 hM x y

/-- Multiplicity form of $x^2 + (2y)^2 \ne N$ for $p \equiv 3 \pmod{4}$ dividing $N$ to an odd
power. -/
theorem sq_add_two_mul_sq_ne_of_odd_multiplicity {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) {N : ℤ}
    (hN : Odd (multiplicity (p : ℤ) N)) (x y : ℤ) :
    x ^ 2 + (2 * y) ^ 2 ≠ N :=
  sq_add_sq_ne_of_odd_multiplicity hp hp4 hN x (2 * y)

/-- Multiplicity form of $x^2 + y^2 \ne 2N$ for $p \equiv 3 \pmod{4}$ dividing $N$ to an odd
power. -/
theorem sq_add_sq_ne_two_mul_of_odd_multiplicity {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) {N : ℤ}
    (hN : Odd (multiplicity (p : ℤ) N)) (x y : ℤ) :
    x ^ 2 + y ^ 2 ≠ 2 * N := by
  obtain ⟨e, M, rfl, hM⟩ := (odd_multiplicity_int_prime_iff hp N).mp hN
  exact sq_add_sq_ne_two_mul_pow_odd_mul hp hp4 hM x y

private lemma legendreSym_three_two :
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    legendreSym 3 2 = -1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [show (2 : ℤ) = (2 : ℕ) from rfl, legendreSym.eq_neg_one_iff']
  decide

private lemma legendreSym_neg_six_eq_neg_one {p : ℕ} [Fact p.Prime]
    (hp24 : p % 24 ∈ ({13, 17, 19, 23} : Finset ℕ)) :
    legendreSym p (-6) = -1 := by
  have h3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp24
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have h2z : ((-2 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, dvd_neg] at h0
    have hp_le := Int.le_of_dvd (by decide : (0 : ℤ) < 2) h0
    omega
  have hqr : legendreSym p 3 = (-1) ^ (p / 2) * legendreSym 3 (p % 3 : ℕ) := by
    have h := legendreSym.quadratic_reciprocity' (p := 3) (q := p) (by decide) hp2
    rw [show 3 / 2 = 1 by decide, one_mul, legendreSym.mod 3 p] at h
    exact_mod_cast h
  rw [show (-6 : ℤ) = (-2) * 3 by ring, legendreSym.mul, hqr]
  rcases hp24 with h | h | h | h
  · have hm2 : legendreSym p (-2) = -1 := by
      rw [legendreSym.eq_neg_one_iff, Int.cast_neg, Int.cast_ofNat,
        ZMod.exists_sq_eq_neg_two_iff hp2]
      omega
    have hev : Even (p / 2) := ⟨(p / 24) * 6 + 3, by omega⟩
    rw [hm2, hev.neg_one_pow, show p % 3 = 1 by omega]; simp
  · have hm2 : legendreSym p (-2) = 1 := by
      rw [legendreSym.eq_one_iff p h2z, Int.cast_neg, Int.cast_ofNat,
        ZMod.exists_sq_eq_neg_two_iff hp2]
      omega
    have hev : Even (p / 2) := ⟨(p / 24) * 6 + 4, by omega⟩
    rw [hm2, hev.neg_one_pow, show p % 3 = 2 by omega, Nat.cast_ofNat, legendreSym_three_two]
    ring
  · have hm2 : legendreSym p (-2) = 1 := by
      rw [legendreSym.eq_one_iff p h2z, Int.cast_neg, Int.cast_ofNat,
        ZMod.exists_sq_eq_neg_two_iff hp2]
      omega
    have hodd : Odd (p / 2) := ⟨(p / 24) * 6 + 4, by omega⟩
    rw [hm2, hodd.neg_one_pow, show p % 3 = 1 by omega]; simp
  · have hm2 : legendreSym p (-2) = -1 := by
      rw [legendreSym.eq_neg_one_iff, Int.cast_neg, Int.cast_ofNat,
        ZMod.exists_sq_eq_neg_two_iff hp2]
      omega
    have hodd : Odd (p / 2) := ⟨(p / 24) * 6 + 5, by omega⟩
    rw [hm2, hodd.neg_one_pow, show p % 3 = 2 by omega, Nat.cast_ofNat, legendreSym_three_two]
    ring

/-- For any prime $p$ with $p \bmod 24 \in \{13, 17, 19, 23\}$, $-6$ is not a square in
$\mathbb{Z} / p\mathbb{Z}$. -/
theorem not_isSquare_neg_six_zmod {p : ℕ} (hp : p.Prime)
    (hp24 : p % 24 ∈ ({13, 17, 19, 23} : Finset ℕ)) :
    ¬ IsSquare (-6 : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have h := (legendreSym.eq_neg_one_iff p (a := -6)).mp (legendreSym_neg_six_eq_neg_one hp24)
  simpa using h

/-- Quadratic-form obstruction for $u^2 + 6v^2 = 2N$: if $p$ is prime with
$p \bmod 24 \in \{13, 17, 19, 23\}$ and $p \nmid M$, then $u^2 + 6v^2 \ne 2 p^{2e + 1} M$. -/
theorem sq_add_six_mul_sq_ne_two_mul_pow_odd_mul {p : ℕ} (hp : p.Prime)
    (hp24 : p % 24 ∈ ({13, 17, 19, 23} : Finset ℕ)) {e : ℕ} {M : ℤ} (hM : ¬ (p : ℤ) ∣ M)
    (u v : ℤ) :
    u ^ 2 + 6 * v ^ 2 ≠ 2 * ((p : ℤ) ^ (2 * e + 1) * M) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp24
  have hnot2 : ¬ (p : ℤ) ∣ (2 : ℤ) := fun hd ↦ by
    have hle := Int.le_of_dvd (by decide : (0 : ℤ) < 2) hd
    omega
  have hp24' : p % 24 ∈ ({13, 17, 19, 23} : Finset ℕ) := by simp [hp24]
  have h := sq_add_mul_sq_ne_of_not_isSquare hp (d := 6) (c := 2)
    (by simpa using not_isSquare_neg_six_zmod hp hp24') hnot2 hM e u v
  simpa [mul_assoc] using h

/-- Multiplicity form of $u^2 + 6v^2 \ne 2N$ for $p \bmod 24 \in \{13, 17, 19, 23\}$ dividing $N$
to an odd power. -/
theorem sq_add_six_mul_sq_ne_two_mul_of_odd_multiplicity {p : ℕ} (hp : p.Prime)
    (hp24 : p % 24 ∈ ({13, 17, 19, 23} : Finset ℕ)) {N : ℤ}
    (hN : Odd (multiplicity (p : ℤ) N)) (u v : ℤ) :
    u ^ 2 + 6 * v ^ 2 ≠ 2 * N := by
  obtain ⟨e, M, rfl, hM⟩ := (odd_multiplicity_int_prime_iff hp N).mp hN
  exact sq_add_six_mul_sq_ne_two_mul_pow_odd_mul hp hp24 hM u v

/-! ### 3. Arithmetic-Progression Divisibility and Multiplicity Helpers -/

/-- For primes $p_i \ge 5$, $24$ divides $\prod_{i = 1}^{\alpha + 1} p_i^2 - 1$ in $\mathbb{Z}$. -/
theorem twenty_four_dvd_prod_prime_sq_sub_one {α : ℕ} {p : Fin (α + 1) → ℕ}
    (hp : ∀ i, (p i).Prime ∧ 5 ≤ p i) :
    (24 : ℤ) ∣ (∏ i : Fin (α + 1), (p i : ℤ) ^ 2) - 1 := by
  rw [show (24 : ℤ) = ((24 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have h1 : ∀ i : Fin (α + 1), ((p i : ZMod 24) ^ 2) = 1 := fun i ↦ by
    obtain ⟨k, hk⟩ := twenty_four_dvd_prime_sq_sub_one (hp i).1 (hp i).2
    have hp1 : 1 ≤ p i ^ 2 := by have := (hp i).2; nlinarith
    have hsq : p i ^ 2 = 24 * k + 1 := by omega
    calc
      (p i : ZMod 24) ^ 2 = ((p i ^ 2 : ℕ) : ZMod 24) := by norm_cast
      _ = ((24 * k + 1 : ℕ) : ZMod 24) := by rw [hsq]
      _ = 1 := by rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add,
        Nat.cast_one]
  simp [h1]

/-- Exact divisibility by $24$ in $\mathbb{Z}$ for the $b_6$ progression numerator. -/
theorem twenty_four_dvd_b6_prog_num_int {α : ℕ} {p : Fin (α + 1) → ℕ}
    (hp : ∀ i, (p i).Prime ∧ 5 ≤ p i) (j : ℤ) :
    (24 : ℤ) ∣
      (∏ i : Fin α, (p i.castSucc : ℤ) ^ 2) * (p (Fin.last α) : ℤ) *
        (24 * j + 5 * (p (Fin.last α) : ℤ)) - 5 := by
  have hprod : (∏ i : Fin α, (p i.castSucc : ℤ) ^ 2) * (p (Fin.last α) : ℤ) ^ 2 =
      ∏ i : Fin (α + 1), (p i : ℤ) ^ 2 :=
    (Fin.prod_univ_castSucc fun i : Fin (α + 1) ↦ (p i : ℤ) ^ 2).symm
  have heq : (∏ i : Fin α, (p i.castSucc : ℤ) ^ 2) * (p (Fin.last α) : ℤ) *
        (24 * j + 5 * (p (Fin.last α) : ℤ)) - 5 =
      24 * ((∏ i : Fin α, (p i.castSucc : ℤ) ^ 2) * (p (Fin.last α) : ℤ) * j) +
        5 * ((∏ i : Fin (α + 1), (p i : ℤ) ^ 2) - 1) := by
    rw [← hprod]; ring
  rw [heq]
  exact dvd_add (dvd_mul_right 24 _)
    (dvd_mul_of_dvd_right (twenty_four_dvd_prod_prime_sq_sub_one hp) 5)

/-- Guard against $\mathbb{N}$-subtraction truncation in the $b_6$ progression numerator. -/
theorem five_le_b6_prog_num_nat {α : ℕ} {p : Fin (α + 1) → ℕ}
    (hp : ∀ i, (p i).Prime ∧ 5 ≤ p i) (j : ℕ) :
    5 ≤ (∏ i : Fin α, p i.castSucc ^ 2) * p (Fin.last α) * (24 * j + 5 * p (Fin.last α)) := by
  have hP : 1 ≤ ∏ i : Fin α, p i.castSucc ^ 2 :=
    Finset.one_le_prod fun i _ ↦ by have := (hp i.castSucc).2; nlinarith
  have hq : 5 ≤ p (Fin.last α) := (hp (Fin.last α)).2
  have hPq : 5 ≤ (∏ i : Fin α, p i.castSucc ^ 2) * p (Fin.last α) := by nlinarith
  nlinarith

/-- Nonnegativity of the $b_6$ integer progression numerator for $j \ge 0$ and primes $p_i \ge 5$.
-/
theorem b6_prog_num_int_nonneg {α : ℕ} {p : Fin (α + 1) → ℕ}
    (hp : ∀ i, (p i).Prime ∧ 5 ≤ p i) {j : ℤ} (hj : 0 ≤ j) :
    0 ≤ (∏ i : Fin α, (p i.castSucc : ℤ) ^ 2) * (p (Fin.last α) : ℤ) *
      (24 * j + 5 * (p (Fin.last α) : ℤ)) - 5 := by
  have hP_nat : 1 ≤ ∏ i : Fin α, p i.castSucc ^ 2 :=
    Finset.one_le_prod fun i _ ↦ by have := (hp i.castSucc).2; nlinarith
  have hP : (1 : ℤ) ≤ ∏ i : Fin α, (p i.castSucc : ℤ) ^ 2 := by exact_mod_cast hP_nat
  have hq : (5 : ℤ) ≤ p (Fin.last α) := Nat.ofNat_le_cast.mpr (hp (Fin.last α)).2
  have hPq : (5 : ℤ) ≤ (∏ i : Fin α, (p i.castSucc : ℤ) ^ 2) * (p (Fin.last α) : ℤ) := by
    nlinarith
  nlinarith

/-- Exact divisibility by $24$ in $\mathbb{N}$ for the $b_6$ progression numerator. -/
theorem twenty_four_dvd_b6_prog_num_nat {α : ℕ} {p : Fin (α + 1) → ℕ}
    (hp : ∀ i, (p i).Prime ∧ 5 ≤ p i) (j : ℕ) :
    24 ∣ (∏ i : Fin α, p i.castSucc ^ 2) * p (Fin.last α) * (24 * j + 5 * p (Fin.last α)) - 5 := by
  rw [← Int.ofNat_dvd, Nat.cast_sub (five_le_b6_prog_num_nat hp j)]
  simpa [Nat.cast_prod] using twenty_four_dvd_b6_prog_num_int hp (j : ℤ)

/-- Exact divisibility by $12$ in $\mathbb{Z}$ for the $b_3$ progression numerator. -/
theorem twelve_dvd_b3_prog_num_int {α : ℕ} {p : Fin (α + 1) → ℕ}
    (hp : ∀ i, (p i).Prime ∧ 5 ≤ p i) (j : ℤ) :
    (12 : ℤ) ∣
      (∏ i : Fin α, (p i.castSucc : ℤ) ^ 2) * (p (Fin.last α) : ℤ) *
        (12 * j + (p (Fin.last α) : ℤ)) - 1 := by
  have hprod : (∏ i : Fin α, (p i.castSucc : ℤ) ^ 2) * (p (Fin.last α) : ℤ) ^ 2 =
      ∏ i : Fin (α + 1), (p i : ℤ) ^ 2 :=
    (Fin.prod_univ_castSucc fun i : Fin (α + 1) ↦ (p i : ℤ) ^ 2).symm
  have heq : (∏ i : Fin α, (p i.castSucc : ℤ) ^ 2) * (p (Fin.last α) : ℤ) *
        (12 * j + (p (Fin.last α) : ℤ)) - 1 =
      12 * ((∏ i : Fin α, (p i.castSucc : ℤ) ^ 2) * (p (Fin.last α) : ℤ) * j) +
        ((∏ i : Fin (α + 1), (p i : ℤ) ^ 2) - 1) := by
    rw [← hprod]; ring
  rw [heq]
  exact dvd_add (dvd_mul_right 12 _)
    ((show (12 : ℤ) ∣ 24 by decide).trans (twenty_four_dvd_prod_prime_sq_sub_one hp))

/-- Guard against $\mathbb{N}$-subtraction truncation in the $b_3$ progression numerator. -/
theorem one_le_b3_prog_num_nat {α : ℕ} {p : Fin (α + 1) → ℕ}
    (hp : ∀ i, (p i).Prime ∧ 5 ≤ p i) (j : ℕ) :
    1 ≤ (∏ i : Fin α, p i.castSucc ^ 2) * p (Fin.last α) * (12 * j + p (Fin.last α)) := by
  have hP : 1 ≤ ∏ i : Fin α, p i.castSucc ^ 2 :=
    Finset.one_le_prod fun i _ ↦ by have := (hp i.castSucc).2; nlinarith
  have hq : 5 ≤ p (Fin.last α) := (hp (Fin.last α)).2
  have hPq : 5 ≤ (∏ i : Fin α, p i.castSucc ^ 2) * p (Fin.last α) := by nlinarith
  nlinarith

/-- Exact divisibility by $12$ in $\mathbb{N}$ for the $b_3$ progression numerator. -/
theorem twelve_dvd_b3_prog_num_nat {α : ℕ} {p : Fin (α + 1) → ℕ}
    (hp : ∀ i, (p i).Prime ∧ 5 ≤ p i) (j : ℕ) :
    12 ∣ (∏ i : Fin α, p i.castSucc ^ 2) * p (Fin.last α) * (12 * j + p (Fin.last α)) - 1 := by
  rw [← Int.ofNat_dvd, Nat.cast_sub (one_le_b3_prog_num_nat hp j)]
  simpa [Nat.cast_prod] using twelve_dvd_b3_prog_num_int hp (j : ℤ)

private lemma prime_not_dvd_of_ge_five {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) {c : ℕ}
    (hc : ∀ r : ℕ, r.Prime → r ∣ c → r < 5) : ¬ (q : ℤ) ∣ (c : ℤ) := by
  rw [Int.ofNat_dvd]
  intro hdvd
  have := hc q hq hdvd
  omega

private lemma prime_not_dvd_twenty_four {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    ¬ (q : ℤ) ∣ (24 : ℤ) := by
  refine prime_not_dvd_of_ge_five hq hq5 fun r hr hd ↦ ?_
  have hd' : r ∣ 2 ^ 3 * 3 := hd
  rcases hr.dvd_mul.mp hd' with h2 | h3
  · have := Nat.le_of_dvd (by decide) (hr.dvd_of_dvd_pow h2); omega
  · have := Nat.le_of_dvd (by decide) h3; omega

private lemma prime_not_dvd_twelve {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    ¬ (q : ℤ) ∣ (12 : ℤ) := fun hd ↦
  prime_not_dvd_twenty_four hq hq5 (hd.trans ⟨2, by ring⟩)

private lemma exists_pow_even_mul_not_dvd {q : ℕ} (hq : q.Prime) (A : ℕ) (hA : A ≠ 0) :
    ∃ (e : ℕ) (B : ℤ), ((A : ℤ) ^ 2) = (q : ℤ) ^ (2 * e) * B ∧ ¬ (q : ℤ) ∣ B := by
  have hq0 : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hq_int : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hfin : FiniteMultiplicity (q : ℤ) (A : ℤ) := by
    refine ⟨A, fun hd ↦ ?_⟩
    rw [← Nat.cast_pow, Int.ofNat_dvd] at hd
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hA) hd
    have hgt : A < q ^ (A + 1) :=
      calc A < A + 1 := Nat.lt_succ_self A
        _ < 2 ^ (A + 1) := Nat.lt_pow_self (by decide : 1 < 2)
        _ ≤ q ^ (A + 1) := Nat.pow_le_pow_left hq.two_le (A + 1)
    omega
  set e := multiplicity (q : ℤ) (A : ℤ)
  obtain ⟨C, hC⟩ := pow_multiplicity_dvd (q : ℤ) (A : ℤ)
  have hnotC : ¬ (q : ℤ) ∣ C := fun ⟨K, hK⟩ ↦ by
    refine hfin.not_pow_dvd_of_multiplicity_lt (m := e + 1) (Nat.lt_succ_self e) ?_
    exact ⟨K, by rw [hC, hK]; ring⟩
  refine ⟨e, C ^ 2, by rw [hC]; ring, fun hd ↦ hnotC (hq_int.dvd_of_dvd_pow hd)⟩

private lemma prog_odd_factor {α : ℕ} {p : Fin (α + 1) → ℕ}
    (hp : ∀ i, (p i).Prime ∧ 5 ≤ p i) {D r j : ℤ}
    (hdvd : D ∣ (∏ i : Fin α, (p i.castSucc : ℤ) ^ 2) * (p (Fin.last α) : ℤ) *
      (D * j + r * (p (Fin.last α) : ℤ)) - r)
    (hD : ¬ (p (Fin.last α) : ℤ) ∣ D) (hj : ¬ (p (Fin.last α) : ℤ) ∣ j) (n : ℕ) :
    ∃ (e : ℕ) (M : ℤ),
      D * ((∏ i : Fin (α + 1), (p i : ℤ) ^ 2) * (n : ℤ) +
          ((∏ i : Fin α, (p i.castSucc : ℤ) ^ 2) * (p (Fin.last α) : ℤ) *
            (D * j + r * (p (Fin.last α) : ℤ)) - r) / D) + r =
        (p (Fin.last α) : ℤ) ^ (2 * e + 1) * M ∧
      ¬ (p (Fin.last α) : ℤ) ∣ M := by
  set q := p (Fin.last α)
  obtain ⟨hq, _⟩ := hp (Fin.last α)
  have hq_int : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  set A : ℕ := ∏ i : Fin α, p i.castSucc
  have hA0 : A ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hp i.castSucc).1.ne_zero
  have hAsq : (∏ i : Fin α, (p i.castSucc : ℤ) ^ 2) = (A : ℤ) ^ 2 := by
    simp [A, Finset.prod_pow]
  have hprod : (∏ i : Fin (α + 1), (p i : ℤ) ^ 2) = (A : ℤ) ^ 2 * (q : ℤ) ^ 2 := by
    rw [Fin.prod_univ_castSucc, hAsq]
  obtain ⟨e, B, hB, hnotB⟩ := exists_pow_even_mul_not_dvd hq A hA0
  refine ⟨e, B * ((q : ℤ) * (D * (n : ℤ) + r) + D * j), ?_, ?_⟩
  · have hmul := Int.mul_ediv_cancel' hdvd
    calc
      D * ((∏ i : Fin (α + 1), (p i : ℤ) ^ 2) * (n : ℤ) +
          ((∏ i : Fin α, (p i.castSucc : ℤ) ^ 2) * (q : ℤ) * (D * j + r * (q : ℤ)) - r) / D) + r
        = D * ((A : ℤ) ^ 2 * (q : ℤ) ^ 2 * (n : ℤ)) +
            (D * (((∏ i : Fin α, (p i.castSucc : ℤ) ^ 2) * (q : ℤ) *
              (D * j + r * (q : ℤ)) - r) / D) + r) := by rw [hprod]; ring
      _ = D * ((A : ℤ) ^ 2 * (q : ℤ) ^ 2 * (n : ℤ)) +
            (A : ℤ) ^ 2 * (q : ℤ) * (D * j + r * (q : ℤ)) := by rw [hmul, hAsq]; ring
      _ = (q : ℤ) ^ (2 * e + 1) * (B * ((q : ℤ) * (D * (n : ℤ) + r) + D * j)) := by rw [hB]; ring
  · intro hd
    rcases hq_int.dvd_or_dvd hd with hqB | hqlin
    · exact hnotB hqB
    · have hqDj : (q : ℤ) ∣ D * j :=
        (dvd_add_right (dvd_mul_right (q : ℤ) (D * (n : ℤ) + r))).mp hqlin
      rcases hq_int.dvd_or_dvd hqDj with hqD | hqj
      · exact hD hqD
      · exact hj hqj

private lemma b6_prog_odd_factor {α : ℕ} {p : Fin (α + 1) → ℕ}
    (hp : ∀ i, (p i).Prime ∧ 5 ≤ p i) {j : ℤ} (hj : ¬ (p (Fin.last α) : ℤ) ∣ j) (n : ℕ) :
    ∃ (e : ℕ) (M : ℤ),
      24 * ((∏ i : Fin (α + 1), (p i : ℤ) ^ 2) * (n : ℤ) +
          ((∏ i : Fin α, (p i.castSucc : ℤ) ^ 2) * (p (Fin.last α) : ℤ) *
            (24 * j + 5 * (p (Fin.last α) : ℤ)) - 5) / 24) + 5 =
        (p (Fin.last α) : ℤ) ^ (2 * e + 1) * M ∧
      ¬ (p (Fin.last α) : ℤ) ∣ M :=
  prog_odd_factor hp (twenty_four_dvd_b6_prog_num_int hp j)
    (prime_not_dvd_twenty_four (hp (Fin.last α)).1 (hp (Fin.last α)).2) hj n

private lemma b3_prog_odd_factor {α : ℕ} {p : Fin (α + 1) → ℕ}
    (hp : ∀ i, (p i).Prime ∧ 5 ≤ p i) {j : ℤ} (hj : ¬ (p (Fin.last α) : ℤ) ∣ j) (n : ℕ) :
    ∃ (e : ℕ) (M : ℤ),
      12 * ((∏ i : Fin (α + 1), (p i : ℤ) ^ 2) * (n : ℤ) +
          ((∏ i : Fin α, (p i.castSucc : ℤ) ^ 2) * (p (Fin.last α) : ℤ) *
            (12 * j + (p (Fin.last α) : ℤ)) - 1) / 12) + 1 =
        (p (Fin.last α) : ℤ) ^ (2 * e + 1) * M ∧
      ¬ (p (Fin.last α) : ℤ) ∣ M := by
  simpa [one_mul] using prog_odd_factor (D := 12) (r := 1) hp
    (by simpa [one_mul] using twelve_dvd_b3_prog_num_int hp j)
    (prime_not_dvd_twelve (hp (Fin.last α)).1 (hp (Fin.last α)).2) hj n

/-! ### 4. Main Modulo-$3$ Congruence Families for $b_6(n)$ and $b_3(n)$ -/

/-- General modulo-$3$ arithmetic-progression congruence for $b_6$ over $j \in \mathbb{Z}$:
if $p_1, \dots, p_{\alpha + 1} \ge 5$ are primes with $p_{\alpha + 1} \equiv 3 \pmod{4}$ and
$p_{\alpha + 1} \nmid j$, then $b_6$ vanishes modulo $3$ along the progression. -/
theorem b6Int_prog_mod_three_eq_zero (α : ℕ) (p : Fin (α + 1) → ℕ)
    (hp : ∀ i, (p i).Prime ∧ 5 ≤ p i) (hp4 : p (Fin.last α) % 4 = 3)
    {j : ℤ} (hj : ¬ (p (Fin.last α) : ℤ) ∣ j) (n : ℕ) :
    b6Int ((∏ i : Fin (α + 1), (p i : ℤ) ^ 2) * (n : ℤ) +
      ((∏ i : Fin α, (p i.castSucc : ℤ) ^ 2) * (p (Fin.last α) : ℤ) *
        (24 * j + 5 * (p (Fin.last α) : ℤ)) - 5) / 24) % 3 = 0 := by
  set z : ℤ := (∏ i : Fin (α + 1), (p i : ℤ) ^ 2) * (n : ℤ) +
    ((∏ i : Fin α, (p i.castSucc : ℤ) ^ 2) * (p (Fin.last α) : ℤ) *
      (24 * j + 5 * (p (Fin.last α) : ℤ)) - 5) / 24
  rcases lt_or_ge z 0 with hz | hz
  · rw [b6Int_of_neg hz]
  · rw [b6Int_of_nonneg hz]
    refine b6_mod_three_eq_zero_of_forall_sq_add_mul_sq z.toNat fun x y ↦ ?_
    rw [Int.toNat_of_nonneg hz]
    obtain ⟨e, M, hM_eq, hnotM⟩ := b6_prog_odd_factor hp hj n
    rw [hM_eq]
    exact sq_add_two_mul_sq_ne_pow_odd_mul (hp (Fin.last α)).1 hp4 hnotM x y

/-- Natural-number form of the general modulo-$3$ arithmetic-progression congruence for $b_6$
($j \in \mathbb{N}$). -/
theorem b6_prog_mod_three_eq_zero (α : ℕ) (p : Fin (α + 1) → ℕ)
    (hp : ∀ i, (p i).Prime ∧ 5 ≤ p i) (hp4 : p (Fin.last α) % 4 = 3)
    {j : ℕ} (hj : ¬ p (Fin.last α) ∣ j) (n : ℕ) :
    b6 ((∏ i : Fin (α + 1), p i ^ 2) * n +
      ((∏ i : Fin α, p i.castSucc ^ 2) * p (Fin.last α) *
        (24 * j + 5 * p (Fin.last α)) - 5) / 24) % 3 = 0 := by
  have hj_int : ¬ (p (Fin.last α) : ℤ) ∣ (j : ℤ) := by rwa [Int.ofNat_dvd]
  have hcast : (((∏ i : Fin (α + 1), p i ^ 2) * n +
      ((∏ i : Fin α, p i.castSucc ^ 2) * p (Fin.last α) *
        (24 * j + 5 * p (Fin.last α)) - 5) / 24 : ℕ) : ℤ) =
      (∏ i : Fin (α + 1), (p i : ℤ) ^ 2) * (n : ℤ) +
        ((∏ i : Fin α, (p i.castSucc : ℤ) ^ 2) * (p (Fin.last α) : ℤ) *
          (24 * (j : ℤ) + 5 * (p (Fin.last α) : ℤ)) - 5) / 24 := by
    push_cast
    congr 1
    rw [Nat.cast_sub (five_le_b6_prog_num_nat hp j)]
    simp [Nat.cast_prod]
  rw [← b6Int_natCast, hcast]
  exact b6Int_prog_mod_three_eq_zero α p hp hp4 hj_int n

private lemma b6_prog_zero_eq_int {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (j : ℤ) (n : ℕ) :
    (p : ℤ) ^ 2 * (n : ℤ) + (p : ℤ) * j + 5 * ((p : ℤ) ^ 2 - 1) / 24 =
      (∏ i : Fin 1, (![p] i : ℤ) ^ 2) * (n : ℤ) +
        ((∏ i : Fin 0, (![p] i.castSucc : ℤ) ^ 2) * (![p] (Fin.last 0) : ℤ) *
          (24 * j + 5 * (![p] (Fin.last 0) : ℤ)) - 5) / 24 := by
  simp only [Fin.prod_univ_one, Fin.prod_univ_zero, Fin.last_zero, Fin.isValue,
    Matrix.cons_val_zero, one_mul]
  obtain ⟨k, hk⟩ := twenty_four_dvd_prime_sq_sub_one hp hp5
  have hp1 : 1 ≤ p ^ 2 := by nlinarith
  have hk_int : (p : ℤ) ^ 2 - 1 = 24 * (k : ℤ) := by
    have : ((p ^ 2 - 1 : ℕ) : ℤ) = ((24 * k : ℕ) : ℤ) := congrArg Nat.cast hk
    rw [Nat.cast_sub hp1] at this; exact_mod_cast this
  have hnum : (p : ℤ) * (24 * j + 5 * (p : ℤ)) - 5 = 24 * ((p : ℤ) * j + 5 * (k : ℤ)) := by
    linarith [show (p : ℤ) * (24 * j + 5 * (p : ℤ)) - 5 =
      24 * ((p : ℤ) * j) + 5 * ((p : ℤ) ^ 2 - 1) by ring]
  rw [hk_int, hnum, show (5 : ℤ) * (24 * (k : ℤ)) = 24 * (5 * (k : ℤ)) by ring,
    Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]
  ring

/-- Single-prime ($\alpha = 0$, $j \in \mathbb{Z}$) modulo-$3$ congruence for $b_6$ with
$p \ge 5$ prime and $p \equiv 3 \pmod{4}$. -/
theorem b6Int_prime_sq_mod_three_eq_zero {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hp4 : p % 4 = 3)
    {j : ℤ} (hj : ¬ (p : ℤ) ∣ j) (n : ℕ) :
    b6Int ((p : ℤ) ^ 2 * (n : ℤ) + (p : ℤ) * j + 5 * ((p : ℤ) ^ 2 - 1) / 24) % 3 = 0 := by
  rw [b6_prog_zero_eq_int hp hp5 j n]
  exact b6Int_prog_mod_three_eq_zero 0 ![p]
    (fun i ↦ by fin_cases i; exact ⟨hp, hp5⟩) hp4 hj n

/-- Single-prime ($\alpha = 0$, $j \in \mathbb{N}$) modulo-$3$ congruence
$b_6(p^2 n + p j + 5 (p^2 - 1) / 24) \equiv 0 \pmod{3}$ for primes $p \ge 5$ with
$p \equiv 3 \pmod{4}$ and $p \nmid j$. -/
theorem b6_prime_sq_mod_three_eq_zero {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hp4 : p % 4 = 3)
    {j : ℕ} (hj : ¬ p ∣ j) (n : ℕ) :
    b6 (p ^ 2 * n + p * j + 5 * (p ^ 2 - 1) / 24) % 3 = 0 := by
  have hj_int : ¬ (p : ℤ) ∣ (j : ℤ) := by rwa [Int.ofNat_dvd]
  have hp1 : 1 ≤ p ^ 2 := by nlinarith
  have hcast : ((p ^ 2 * n + p * j + 5 * (p ^ 2 - 1) / 24 : ℕ) : ℤ) =
      (p : ℤ) ^ 2 * (n : ℤ) + (p : ℤ) * (j : ℤ) + 5 * ((p : ℤ) ^ 2 - 1) / 24 := by
    push_cast
    rw [Nat.cast_sub hp1]
    push_cast; rfl
  rw [← b6Int_natCast, hcast]
  exact b6Int_prime_sq_mod_three_eq_zero hp hp5 hp4 hj_int n

private lemma five_le_of_mod_twenty_four_mem {p : ℕ}
    (hp24 : p % 24 ∈ ({13, 17, 19, 23} : Finset ℕ)) : 5 ≤ p := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp24
  have := Nat.mod_le p 24
  omega

/-- Hou--Sun--Zhang modulo-$3$ congruence for $b_6$ over $j \in \mathbb{Z}$ for primes
$p_i \equiv 13, 17, 19, 23 \pmod{24}$. -/
theorem b6Int_hou_prog_mod_three_eq_zero (α : ℕ) (p : Fin (α + 1) → ℕ)
    (hp : ∀ i, (p i).Prime ∧ p i % 24 ∈ ({13, 17, 19, 23} : Finset ℕ))
    {j : ℤ} (hj : ¬ (p (Fin.last α) : ℤ) ∣ j) (n : ℕ) :
    b6Int ((∏ i : Fin (α + 1), (p i : ℤ) ^ 2) * (n : ℤ) +
      ((∏ i : Fin α, (p i.castSucc : ℤ) ^ 2) * (p (Fin.last α) : ℤ) *
        (24 * j + 5 * (p (Fin.last α) : ℤ)) - 5) / 24) % 3 = 0 := by
  have hp5 : ∀ i, (p i).Prime ∧ 5 ≤ p i :=
    fun i ↦ ⟨(hp i).1, five_le_of_mod_twenty_four_mem (hp i).2⟩
  set z : ℤ := (∏ i : Fin (α + 1), (p i : ℤ) ^ 2) * (n : ℤ) +
    ((∏ i : Fin α, (p i.castSucc : ℤ) ^ 2) * (p (Fin.last α) : ℤ) *
      (24 * j + 5 * (p (Fin.last α) : ℤ)) - 5) / 24
  rcases lt_or_ge z 0 with hz | hz
  · rw [b6Int_of_neg hz]
  · rw [b6Int_of_nonneg hz]
    refine b6_mod_three_eq_zero_of_forall_sq_add_six_mul_sq z.toNat fun u v ↦ ?_
    rw [Int.toNat_of_nonneg hz]
    obtain ⟨e, M, hM_eq, hnotM⟩ := b6_prog_odd_factor hp5 hj n
    rw [hM_eq]
    exact sq_add_six_mul_sq_ne_two_mul_pow_odd_mul (hp (Fin.last α)).1 (hp (Fin.last α)).2
      hnotM u v

/-- Natural-number form ($j \in \mathbb{N}$) of the Hou--Sun--Zhang modulo-$3$ congruence for $b_6$
with $p_i \equiv 13, 17, 19, 23 \pmod{24}$. -/
theorem b6_hou_prog_mod_three_eq_zero (α : ℕ) (p : Fin (α + 1) → ℕ)
    (hp : ∀ i, (p i).Prime ∧ p i % 24 ∈ ({13, 17, 19, 23} : Finset ℕ))
    {j : ℕ} (hj : ¬ p (Fin.last α) ∣ j) (n : ℕ) :
    b6 ((∏ i : Fin (α + 1), p i ^ 2) * n +
      ((∏ i : Fin α, p i.castSucc ^ 2) * p (Fin.last α) *
        (24 * j + 5 * p (Fin.last α)) - 5) / 24) % 3 = 0 := by
  have hp5 : ∀ i, (p i).Prime ∧ 5 ≤ p i :=
    fun i ↦ ⟨(hp i).1, five_le_of_mod_twenty_four_mem (hp i).2⟩
  have hj_int : ¬ (p (Fin.last α) : ℤ) ∣ (j : ℤ) := by rwa [Int.ofNat_dvd]
  have hcast : (((∏ i : Fin (α + 1), p i ^ 2) * n +
      ((∏ i : Fin α, p i.castSucc ^ 2) * p (Fin.last α) *
        (24 * j + 5 * p (Fin.last α)) - 5) / 24 : ℕ) : ℤ) =
      (∏ i : Fin (α + 1), (p i : ℤ) ^ 2) * (n : ℤ) +
        ((∏ i : Fin α, (p i.castSucc : ℤ) ^ 2) * (p (Fin.last α) : ℤ) *
          (24 * (j : ℤ) + 5 * (p (Fin.last α) : ℤ)) - 5) / 24 := by
    push_cast
    congr 1
    rw [Nat.cast_sub (five_le_b6_prog_num_nat hp5 j)]
    simp [Nat.cast_prod]
  rw [← b6Int_natCast, hcast]
  exact b6Int_hou_prog_mod_three_eq_zero α p hp hj_int n

/-- Single-prime ($\alpha = 0$, $j \in \mathbb{Z}$) Hou--Sun--Zhang congruence for $b_6$ with
$p \equiv 13, 17, 19, 23 \pmod{24}$. -/
theorem b6Int_hou_prime_sq_mod_three_eq_zero {p : ℕ} (hp : p.Prime)
    (hp24 : p % 24 ∈ ({13, 17, 19, 23} : Finset ℕ)) {j : ℤ} (hj : ¬ (p : ℤ) ∣ j) (n : ℕ) :
    b6Int ((p : ℤ) ^ 2 * (n : ℤ) + (p : ℤ) * j + 5 * ((p : ℤ) ^ 2 - 1) / 24) % 3 = 0 := by
  have hp5 := five_le_of_mod_twenty_four_mem hp24
  rw [b6_prog_zero_eq_int hp hp5 j n]
  exact b6Int_hou_prog_mod_three_eq_zero 0 ![p]
    (fun i ↦ by fin_cases i; exact ⟨hp, hp24⟩) hj n

/-- Single-prime ($\alpha = 0$, $j \in \mathbb{N}$) Hou--Sun--Zhang congruence
$b_6(p^2 n + p j + 5 (p^2 - 1) / 24) \equiv 0 \pmod{3}$ for primes
$p \equiv 13, 17, 19, 23 \pmod{24}$ and $p \nmid j$. -/
theorem b6_hou_prime_sq_mod_three_eq_zero {p : ℕ} (hp : p.Prime)
    (hp24 : p % 24 ∈ ({13, 17, 19, 23} : Finset ℕ)) {j : ℕ} (hj : ¬ p ∣ j) (n : ℕ) :
    b6 (p ^ 2 * n + p * j + 5 * (p ^ 2 - 1) / 24) % 3 = 0 := by
  have hp5 := five_le_of_mod_twenty_four_mem hp24
  have hj_int : ¬ (p : ℤ) ∣ (j : ℤ) := by rwa [Int.ofNat_dvd]
  have hp1 : 1 ≤ p ^ 2 := by nlinarith
  have hcast : ((p ^ 2 * n + p * j + 5 * (p ^ 2 - 1) / 24 : ℕ) : ℤ) =
      (p : ℤ) ^ 2 * (n : ℤ) + (p : ℤ) * (j : ℤ) + 5 * ((p : ℤ) ^ 2 - 1) / 24 := by
    push_cast
    rw [Nat.cast_sub hp1]
    push_cast; rfl
  rw [← b6Int_natCast, hcast]
  exact b6Int_hou_prime_sq_mod_three_eq_zero hp hp24 hj_int n

/-! ### 5. Modular Inverse Characterizations of $\alpha_p$ and Six-Residue Corollary -/

/-- Floor-quotient characterization $\alpha_p = \lfloor 5 p^2 / 24 \rfloor \bmod p$ for primes
$p \ge 5$. -/
theorem alphaPrime_eq_floor_div_mod {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    alphaPrime p = (5 * p ^ 2 / 24) % p :=
  alphaPrime_eq_floor_mod hp hp5

/-- Modular-inverse characterization $(\alpha_p : \mathbb{Z} / p\mathbb{Z}) = -5 \cdot 24^{-1}$ in
$\mathbb{Z} / p\mathbb{Z}$ for primes $p \ge 5$. -/
theorem alphaPrime_cast_zmod {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (alphaPrime p : ZMod p) = -5 * (24 : ZMod p)⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have h24 : (24 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : (p : ℤ) ∣ 24 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast h0
    exact prime_not_dvd_twenty_four hp hp5 hdvd
  have hmod : ((24 * alphaPrime p + 5 : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr
      (Nat.dvd_of_mod_eq_zero (twenty_four_mul_alphaPrime_add_five_mod hp hp5))
  push_cast at hmod
  have hmul : (alphaPrime p : ZMod p) * 24 = -5 := by linear_combination hmod
  calc
    (alphaPrime p : ZMod p) = ((alphaPrime p : ZMod p) * 24) * (24 : ZMod p)⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ h24, mul_one]
    _ = -5 * (24 : ZMod p)⁻¹ := by rw [hmul]

/-- Canonical representative identity $\alpha_p = \mathrm{val}(-5 \cdot 24_p^{-1})$ for primes
$p \ge 5$. -/
theorem alphaPrime_eq_val_neg_five_mul_inv {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    alphaPrime p = (-5 * (24 : ZMod p)⁻¹).val := by
  have : NeZero p := ⟨by omega⟩
  rw [← alphaPrime_cast_zmod hp hp5, ZMod.val_natCast_of_lt]
  rw [alphaPrime_def]
  exact Nat.mod_lt _ (by omega)

private lemma five_mul_prime_sq_sub_one_div_twenty_four_eq {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    5 * (p ^ 2 - 1) / 24 = p * (5 * p / 24) + alphaPrime p := by
  obtain ⟨k, hk⟩ := twenty_four_dvd_prime_sq_sub_one hp hp5
  have hp1 : 1 ≤ p ^ 2 := by nlinarith
  have hp2 : p ^ 2 = 24 * k + 1 := by omega
  have hdiv1 : 5 * (p ^ 2 - 1) / 24 = 5 * p ^ 2 / 24 := by rw [hk, hp2]; omega
  have hdiv2 : 5 * p ^ 2 / 24 / p = 5 * p / 24 := by
    rw [Nat.div_div_eq_div_mul, show 5 * p ^ 2 = p * (5 * p) by ring, mul_comm 24 p,
      Nat.mul_div_mul_left _ _ hp.pos]
  rw [alphaPrime_eq_floor_mod hp hp5, hdiv1, ← hdiv2]
  exact (Nat.div_add_mod (5 * p ^ 2 / 24) p).symm

/-- Unified modulo-$3$ congruence $b_6(p^2 n + p j + \alpha_p) \equiv 0 \pmod{3}$ for primes
$p \equiv 7, 11, 13, 17, 19, 23 \pmod{24}$ and $0 \le j < p$ with
$j \ne \lfloor 5p / 24 \rfloor$. -/
theorem b6_alphaPrime_mod_three_eq_zero {p : ℕ} (hp : p.Prime)
    (hp24 : p % 24 = 7 ∨ p % 24 = 11 ∨ p % 24 = 13 ∨ p % 24 = 17 ∨ p % 24 = 19 ∨ p % 24 = 23)
    {j : ℕ} (hj_lt : j < p) (hj_ne : j ≠ 5 * p / 24) (n : ℕ) :
    b6 (p ^ 2 * n + p * j + alphaPrime p) % 3 = 0 := by
  have hp5 : 5 ≤ p := by have := Nat.mod_le p 24; omega
  have hp1 : 1 ≤ p ^ 2 := by nlinarith
  set q0 : ℕ := 5 * p / 24
  have hq0_lt : q0 < p := by dsimp [q0]; omega
  set j' : ℤ := (j : ℤ) - (q0 : ℤ)
  have hj' : ¬ (p : ℤ) ∣ j' := by
    rintro ⟨c, hc⟩
    have hlt1 : -(p : ℤ) < (p : ℤ) * c := by dsimp [j'] at hc; omega
    have hlt2 : (p : ℤ) * c < (p : ℤ) := by dsimp [j'] at hc; omega
    have hc0 : c = 0 := by nlinarith
    apply hj_ne
    dsimp [j'] at hc
    rw [hc0, mul_zero] at hc
    omega
  have hdecomp := five_mul_prime_sq_sub_one_div_twenty_four_eq hp hp5
  have hcast : ((p ^ 2 * n + p * j + alphaPrime p : ℕ) : ℤ) =
      (p : ℤ) ^ 2 * (n : ℤ) + (p : ℤ) * j' + 5 * ((p : ℤ) ^ 2 - 1) / 24 := by
    have hdiv : ((5 * (p ^ 2 - 1) / 24 : ℕ) : ℤ) = 5 * ((p : ℤ) ^ 2 - 1) / 24 := by
      push_cast; rw [Nat.cast_sub hp1]; push_cast; rfl
    have hdec_int : ((5 * (p ^ 2 - 1) / 24 : ℕ) : ℤ) =
        (p : ℤ) * (q0 : ℤ) + (alphaPrime p : ℤ) := by exact_mod_cast hdecomp
    rw [← hdiv, hdec_int]; dsimp [j']; ring
  rw [← b6Int_natCast, hcast]
  rcases hp24 with h | h | h | h | h | h
  · exact b6Int_prime_sq_mod_three_eq_zero hp hp5 (by omega) hj' n
  · exact b6Int_prime_sq_mod_three_eq_zero hp hp5 (by omega) hj' n
  · exact b6Int_hou_prime_sq_mod_three_eq_zero hp (by simp [h]) hj' n
  · exact b6Int_hou_prime_sq_mod_three_eq_zero hp (by simp [h]) hj' n
  · exact b6Int_prime_sq_mod_three_eq_zero hp hp5 (by omega) hj' n
  · exact b6Int_prime_sq_mod_three_eq_zero hp hp5 (by omega) hj' n

/-- Equivalent closed-bound formulation ($0 \le j \le p - 1$) of
`b6_alphaPrime_mod_three_eq_zero`. -/
theorem b6_alphaPrime_mod_three_eq_zero_of_le_sub_one {p : ℕ} (hp : p.Prime)
    (hp24 : p % 24 = 7 ∨ p % 24 = 11 ∨ p % 24 = 13 ∨ p % 24 = 17 ∨ p % 24 = 19 ∨ p % 24 = 23)
    {j : ℕ} (hj_le : j ≤ p - 1) (hj_ne : j ≠ 5 * p / 24) (n : ℕ) :
    b6 (p ^ 2 * n + p * j + alphaPrime p) % 3 = 0 :=
  b6_alphaPrime_mod_three_eq_zero hp hp24 (Nat.lt_of_le_pred hp.pos hj_le) hj_ne n

/-! ### 6. Modulo-$3$ Congruences for $3$-Regular Partitions $b_3(n)$ -/

/-- General modulo-$3$ arithmetic-progression congruence for $b_3$ over $j \in \mathbb{Z}$
(via `Int.extendZero b3`): if $p_1, \dots, p_{\alpha + 1} \ge 5$ are primes with
$p_{\alpha + 1} \equiv 3 \pmod{4}$ and $p_{\alpha + 1} \nmid j$, then $b_3$ vanishes modulo $3$
along the progression. -/
theorem b3Int_prog_mod_three_eq_zero (α : ℕ) (p : Fin (α + 1) → ℕ)
    (hp : ∀ i, (p i).Prime ∧ 5 ≤ p i) (hp4 : p (Fin.last α) % 4 = 3)
    {j : ℤ} (hj : ¬ (p (Fin.last α) : ℤ) ∣ j) (n : ℕ) :
    Int.extendZero b3 ((∏ i : Fin (α + 1), (p i : ℤ) ^ 2) * (n : ℤ) +
      ((∏ i : Fin α, (p i.castSucc : ℤ) ^ 2) * (p (Fin.last α) : ℤ) *
        (12 * j + (p (Fin.last α) : ℤ)) - 1) / 12) % 3 = 0 := by
  set z : ℤ := (∏ i : Fin (α + 1), (p i : ℤ) ^ 2) * (n : ℤ) +
    ((∏ i : Fin α, (p i.castSucc : ℤ) ^ 2) * (p (Fin.last α) : ℤ) *
      (12 * j + (p (Fin.last α) : ℤ)) - 1) / 12
  rcases lt_or_ge z 0 with hz | hz
  · rw [Int.extendZero_of_neg b3 hz]
    rfl
  · rw [Int.extendZero_of_nonneg b3 hz]
    refine b3_mod_three_eq_zero_of_forall_sq_add_sq z.toNat fun x y ↦ ?_
    rw [Int.toNat_of_nonneg hz]
    obtain ⟨e, M, hM_eq, hnotM⟩ := b3_prog_odd_factor hp hj n
    rw [hM_eq]
    exact sq_add_sq_ne_two_mul_pow_odd_mul (hp (Fin.last α)).1 hp4 hnotM x y

/-- Natural-number form ($j \in \mathbb{N}$) of the general modulo-$3$ arithmetic-progression
congruence for $b_3(n)$. -/
theorem b3_prog_mod_three_eq_zero (α : ℕ) (p : Fin (α + 1) → ℕ)
    (hp : ∀ i, (p i).Prime ∧ 5 ≤ p i) (hp4 : p (Fin.last α) % 4 = 3)
    {j : ℕ} (hj : ¬ p (Fin.last α) ∣ j) (n : ℕ) :
    b3 ((∏ i : Fin (α + 1), p i ^ 2) * n +
      ((∏ i : Fin α, p i.castSucc ^ 2) * p (Fin.last α) *
        (12 * j + p (Fin.last α)) - 1) / 12) % 3 = 0 := by
  have hj_int : ¬ (p (Fin.last α) : ℤ) ∣ (j : ℤ) := by rwa [Int.ofNat_dvd]
  have hcast : (((∏ i : Fin (α + 1), p i ^ 2) * n +
      ((∏ i : Fin α, p i.castSucc ^ 2) * p (Fin.last α) *
        (12 * j + p (Fin.last α)) - 1) / 12 : ℕ) : ℤ) =
      (∏ i : Fin (α + 1), (p i : ℤ) ^ 2) * (n : ℤ) +
        ((∏ i : Fin α, (p i.castSucc : ℤ) ^ 2) * (p (Fin.last α) : ℤ) *
          (12 * (j : ℤ) + (p (Fin.last α) : ℤ)) - 1) / 12 := by
    push_cast
    congr 1
    rw [Nat.cast_sub (one_le_b3_prog_num_nat hp j)]
    simp [Nat.cast_prod]
  rw [← Int.extendZero_natCast b3, hcast]
  exact b3Int_prog_mod_three_eq_zero α p hp hp4 hj_int n

/-- Single-prime ($\alpha = 0$, $j \in \mathbb{N}$) modulo-$3$ congruence
$b_3(p^2 n + p j + (p^2 - 1) / 12) \equiv 0 \pmod{3}$ for primes $p \ge 5$ with
$p \equiv 3 \pmod{4}$ and $p \nmid j$. -/
theorem b3_prime_sq_mod_three_eq_zero {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hp4 : p % 4 = 3)
    {j : ℕ} (hj : ¬ p ∣ j) (n : ℕ) :
    b3 (p ^ 2 * n + p * j + (p ^ 2 - 1) / 12) % 3 = 0 := by
  obtain ⟨k, hk⟩ := twenty_four_dvd_prime_sq_sub_one hp hp5
  have hp1 : 1 ≤ p ^ 2 := by nlinarith
  have hidx : p ^ 2 * n + p * j + (p ^ 2 - 1) / 12 =
      (∏ i : Fin 1, (![p] i) ^ 2) * n +
        ((∏ i : Fin 0, (![p] i.castSucc) ^ 2) * (![p] (Fin.last 0)) *
          (12 * j + (![p] (Fin.last 0))) - 1) / 12 := by
    simp only [Fin.prod_univ_one, Fin.prod_univ_zero, Fin.last_zero, Fin.isValue,
      Matrix.cons_val_zero, one_mul]
    have hp2 : p ^ 2 = 24 * k + 1 := by omega
    have hnum : p * (12 * j + p) = 12 * (p * j + 2 * k) + 1 := by
      calc p * (12 * j + p) = 12 * (p * j) + p ^ 2 := by ring
        _ = 12 * (p * j + 2 * k) + 1 := by rw [hp2]; ring
    rw [hk, hnum]; omega
  rw [hidx]
  exact b3_prog_mod_three_eq_zero 0 ![p]
    (fun i ↦ by fin_cases i; exact ⟨hp, hp5⟩) hp4 hj n

/-! ### 7. Non-Degenerate Intended-Domain Witnesses -/

private lemma mod_three_eq_zero_of_idx_eq (f : ℕ → ℕ) {a a' b : ℕ}
    (ha : f a % 3 = 0) (ha'b : a' = b) (haa' : a = a') : f b % 3 = 0 :=
  ha'b ▸ haa' ▸ ha

/-- Non-degenerate multi-prime witness ($\alpha = 1$, $p = [5, 7]$, $j = 1$, $n = 1$) verifying
joint hypothesis satisfiability of `b6_prog_mod_three_eq_zero` and evaluating the progression
index to $1655$ with $b_6(1655) \equiv 0 \pmod{3}$. -/
theorem b6_prog_witness_five_seven :
    (∀ i : Fin 2, (![5, 7] i).Prime ∧ 5 ≤ ![5, 7] i) ∧
      ![5, 7] (Fin.last 1) % 4 = 3 ∧
      ¬ ![5, 7] (Fin.last 1) ∣ 1 ∧
      (∏ i : Fin 2, (![5, 7] i) ^ 2) * 1 +
        ((∏ i : Fin 1, (![5, 7] i.castSucc) ^ 2) * (![5, 7] (Fin.last 1)) *
          (24 * 1 + 5 * (![5, 7] (Fin.last 1))) - 5) / 24 = 1655 ∧
      b6 1655 % 3 = 0 := by
  have hp : ∀ i : Fin 2, (![5, 7] i).Prime ∧ 5 ≤ ![5, 7] i := fun i ↦ by fin_cases i <;> decide
  have hp4 : ![5, 7] (Fin.last 1) % 4 = 3 := by decide
  have hj : ¬ ![5, 7] (Fin.last 1) ∣ 1 := by decide
  have hidx : (∏ i : Fin 2, (![5, 7] i) ^ 2) * 1 +
      ((∏ i : Fin 1, (![5, 7] i.castSucc) ^ 2) * (![5, 7] (Fin.last 1)) *
        (24 * 1 + 5 * (![5, 7] (Fin.last 1))) - 5) / 24 = 1655 := by
    rw [Fin.prod_univ_two, Fin.prod_univ_one, show Fin.last 1 = (1 : Fin 2) from rfl]
    simp only [Fin.isValue, Fin.castSucc_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  exact ⟨hp, hp4, hj, hidx,
    mod_three_eq_zero_of_idx_eq b6 (b6_prog_mod_three_eq_zero 1 ![5, 7] hp hp4 hj 1) hidx rfl⟩

/-- Non-degenerate multi-prime witness ($\alpha = 1$, $p = [13, 17]$, $j = 1$, $n = 1$) verifying
joint hypothesis satisfiability of `b6_hou_prog_mod_three_eq_zero` and evaluating the progression
index to $61889$ with $b_6(61889) \equiv 0 \pmod{3}$. -/
theorem b6_hou_prog_witness_thirteen_seventeen :
    (∀ i : Fin 2, (![13, 17] i).Prime ∧ ![13, 17] i % 24 ∈ ({13, 17, 19, 23} : Finset ℕ)) ∧
      ¬ ![13, 17] (Fin.last 1) ∣ 1 ∧
      (∏ i : Fin 2, (![13, 17] i) ^ 2) * 1 +
        ((∏ i : Fin 1, (![13, 17] i.castSucc) ^ 2) * (![13, 17] (Fin.last 1)) *
          (24 * 1 + 5 * (![13, 17] (Fin.last 1))) - 5) / 24 = 61889 ∧
      b6 61889 % 3 = 0 := by
  have hp : ∀ i : Fin 2,
      (![13, 17] i).Prime ∧ ![13, 17] i % 24 ∈ ({13, 17, 19, 23} : Finset ℕ) :=
    fun i ↦ by fin_cases i <;> decide
  have hj : ¬ ![13, 17] (Fin.last 1) ∣ 1 := by decide
  have hidx : (∏ i : Fin 2, (![13, 17] i) ^ 2) * 1 +
      ((∏ i : Fin 1, (![13, 17] i.castSucc) ^ 2) * (![13, 17] (Fin.last 1)) *
        (24 * 1 + 5 * (![13, 17] (Fin.last 1))) - 5) / 24 = 61889 := by
    rw [Fin.prod_univ_two, Fin.prod_univ_one, show Fin.last 1 = (1 : Fin 2) from rfl]
    simp only [Fin.isValue, Fin.castSucc_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  exact ⟨hp, hj, hidx,
    mod_three_eq_zero_of_idx_eq b6 (b6_hou_prog_mod_three_eq_zero 1 ![13, 17] hp hj 1) hidx rfl⟩

/-- Concrete witness ($p = 7$, $j = 2$, $n = 1$) for `b6_alphaPrime_mod_three_eq_zero`, evaluating
$\alpha_7 = 3$ and $7^2 \cdot 1 + 7 \cdot 2 + \alpha_7 = 66$ with $b_6(66) \equiv 0 \pmod{3}$. -/
theorem b6_alphaPrime_witness_seven :
    Nat.Prime 7 ∧ 7 % 24 = 7 ∧ 2 < 7 ∧ 2 ≠ 5 * 7 / 24 ∧ alphaPrime 7 = 3 ∧
      7 ^ 2 * 1 + 7 * 2 + alphaPrime 7 = 66 ∧ b6 66 % 3 = 0 := by
  have ha7 : alphaPrime 7 = 3 := by rw [alphaPrime_def]; decide
  have h66 : 7 ^ 2 * 1 + 7 * 2 + alphaPrime 7 = 66 := by rw [ha7]; decide
  exact ⟨by decide, by decide, by decide, by decide, ha7, h66,
    mod_three_eq_zero_of_idx_eq b6
      (b6_alphaPrime_mod_three_eq_zero (p := 7) (j := 2)
        (by decide) (Or.inl rfl) (by decide) (by decide) 1) h66 rfl⟩

/-- Non-degenerate multi-prime witness ($\alpha = 1$, $p = [5, 7]$, $j = 1$, $n = 1$) for
`b3_prog_mod_three_eq_zero`, evaluating the progression index to $1502$ with
$b_3(1502) \equiv 0 \pmod{3}$. -/
theorem b3_prog_witness_five_seven :
    (∀ i : Fin 2, (![5, 7] i).Prime ∧ 5 ≤ ![5, 7] i) ∧
      ![5, 7] (Fin.last 1) % 4 = 3 ∧
      ¬ ![5, 7] (Fin.last 1) ∣ 1 ∧
      (∏ i : Fin 2, (![5, 7] i) ^ 2) * 1 +
        ((∏ i : Fin 1, (![5, 7] i.castSucc) ^ 2) * (![5, 7] (Fin.last 1)) *
          (12 * 1 + (![5, 7] (Fin.last 1))) - 1) / 12 = 1502 ∧
      b3 1502 % 3 = 0 := by
  have hp : ∀ i : Fin 2, (![5, 7] i).Prime ∧ 5 ≤ ![5, 7] i := fun i ↦ by fin_cases i <;> decide
  have hp4 : ![5, 7] (Fin.last 1) % 4 = 3 := by decide
  have hj : ¬ ![5, 7] (Fin.last 1) ∣ 1 := by decide
  have hidx : (∏ i : Fin 2, (![5, 7] i) ^ 2) * 1 +
      ((∏ i : Fin 1, (![5, 7] i.castSucc) ^ 2) * (![5, 7] (Fin.last 1)) *
        (12 * 1 + (![5, 7] (Fin.last 1))) - 1) / 12 = 1502 := by
    rw [Fin.prod_univ_two, Fin.prod_univ_one, show Fin.last 1 = (1 : Fin 2) from rfl]
    simp only [Fin.isValue, Fin.castSucc_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  exact ⟨hp, hp4, hj, hidx,
    mod_three_eq_zero_of_idx_eq b3 (b3_prog_mod_three_eq_zero 1 ![5, 7] hp hp4 hj 1) hidx rfl⟩

end Papers.arxiv_2302_01253
