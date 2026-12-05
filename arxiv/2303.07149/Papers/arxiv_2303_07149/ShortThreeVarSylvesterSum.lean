module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feihu Liu, Guoce Xin, "A Combinatorial
   Approach to Frobenius Numbers of Some Special Sequences (Complete Version)",
   arXiv:2303.07149v1, https://arxiv.org/abs/2303.07149v1, DOI:
   https://doi.org/10.1016/j.aam.2024.102719. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07149.ShortThreeVar

/-!
# Repaired Four-Parity Sylvester Sum Formulas for `A = (a, ha + d, ha + 2d, ha + jd)`

This module formalizes the four-parity Sylvester sum formulas at the end of Section 5.2 of
Feihu Liu and Guoce Xin, *A Combinatorial Approach to Frobenius Numbers of Some Special Sequences*
(`arXiv:2303.07149v1`), building on the Apéry minimum formula `aperyMin_closure_one_two_j` from
`Papers.arxiv_2303_07149.ShortThreeVar`.

## Main declarations

- `Papers.arxiv_2303_07149.gapPowerSum_one_closure_one_two_j_of_even_even`,
  `Papers.arxiv_2303_07149.gapPowerSum_one_closure_one_two_j_of_even_odd`,
  `Papers.arxiv_2303_07149.gapPowerSum_one_closure_one_two_j_of_odd_odd`,
  `Papers.arxiv_2303_07149.gapPowerSum_one_closure_one_two_j_of_odd_even`:
  repaired four-parity Sylvester sum formulas for `A = (a, ha + d, ha + 2d, ha + jd)` partitioned by
  the parities of `j - 1` and `t`, where `a + t = k * j` with `0 ≤ t < j`.
- `Papers.arxiv_2303_07149.one_two_j_sylvesterSum_witness`,
  `Papers.arxiv_2303_07149.one_two_j_sylvesterSum_all_parities_witness`:
  concrete evaluation witnesses across all four parity cases together with the threshold sharpness
  counterexample `A = (4, 9, 10, 15)`.

## Source correspondence

Source file: `main.tex` (Section 5.2, lines 1331–1371).

- Lines 1331–1371: `Papers.arxiv_2303_07149.gapPowerSum_one_closure_one_two_j_of_even_even`,
  `Papers.arxiv_2303_07149.gapPowerSum_one_closure_one_two_j_of_even_odd`,
  `Papers.arxiv_2303_07149.gapPowerSum_one_closure_one_two_j_of_odd_odd`,
  `Papers.arxiv_2303_07149.gapPowerSum_one_closure_one_two_j_of_odd_even`.

Note on generality: the four-parity Sylvester sum formulas hold without `d ≤ h` or `1 ≤ h`
(with `1 ≤ d` implied by `2 ≤ a` and `a.Coprime d`).

## Formalization notes

- In Section 5.2 (lines 1331–1371), the monotonicity condition `k + 1 - ⌈t / 2⌉ ≥ 0` inherited
  from Section 3.2 is replaced by `h * k + d - h * ⌈t / 2⌉ ≥ 0` (`(t + 1) / 2` in `ℤ`) together
  with the standing coprimality assumption `a.Coprime d`. For `A = (4, 9, 10, 15)`
  (`a = 4, j = 7, h = 2, d = 1, k = 1, t = 3`), `k + 1 - ⌈t / 2⌉ = 0 ≥ 0` holds while
  `h * k + d - h * ⌈t / 2⌉ = -1 < 0`, and the unguarded formula yields `50 ≠ 35`.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2303_07149

open AddSubmonoid

section ShortThreeVarSylvesterSum

private lemma sum_range_id_rat (n : ℕ) :
    ∑ i ∈ Finset.range n, (i : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_sq_rat (n : ℕ) :
    ∑ i ∈ Finset.range n, (i : ℚ) ^ 2 = (n : ℚ) * ((n : ℚ) - 1) * (2 * n - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_mul_eq {M : Type*} [AddCommMonoid M] (m j : ℕ) (f : ℕ → M) :
    ∑ r ∈ Finset.range (m * j), f r =
      ∑ s ∈ Finset.range m, ∑ r₁ ∈ Finset.range j, f (s * j + r₁) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]

private lemma sum_range_two_mul_add_one (f : ℕ → ℚ) (q : ℕ) :
    ∑ r ∈ Finset.range (2 * q + 1), f r =
      f 0 + ∑ i ∈ Finset.range q, (f (2 * i + 1) + f (2 * i + 2)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 2 * (q + 1) + 1 = (2 * q + 1) + 2 by ring, Finset.sum_range_add, ih,
      Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ]
    ring

private lemma sum_range_ceil_half_even {L : ℕ} (hpar : Even (L - 1)) (hL : 1 ≤ L) :
    ∑ r ∈ Finset.range L, (((r + 1) / 2 : ℕ) : ℚ) = ((L : ℚ) - 1) * (L + 1) / 4 := by
  obtain ⟨q, hq⟩ := hpar
  rw [show L = 2 * q + 1 by omega, sum_range_two_mul_add_one]
  have hterm : ∑ i ∈ Finset.range q,
      (((((2 * i + 1 + 1) / 2 : ℕ) : ℚ)) + (((2 * i + 2 + 1) / 2 : ℕ) : ℚ)) =
      ∑ i ∈ Finset.range q, (2 * (i : ℚ) + 2) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [show (2 * i + 1 + 1) / 2 = i + 1 by omega, show (2 * i + 2 + 1) / 2 = i + 1 by omega]
      push_cast; ring
  rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, sum_range_id_rat]
  push_cast [show L = 2 * q + 1 by omega]; ring

private lemma sum_range_ceil_half_odd {L : ℕ} (hpar : Odd (L - 1)) (hL : 1 ≤ L) :
    ∑ r ∈ Finset.range L, (((r + 1) / 2 : ℕ) : ℚ) = (L : ℚ) ^ 2 / 4 := by
  obtain ⟨m, hm⟩ := hpar
  rw [show L = 2 * (m + 1) by omega, show 2 * (m + 1) = (2 * m + 1) + 1 by ring,
    Finset.sum_range_succ, sum_range_ceil_half_even ⟨m, by omega⟩ (by omega),
    show (2 * m + 1 + 1) / 2 = m + 1 by omega]
  push_cast; ring

private lemma sum_range_ceil_half_sq_even {L : ℕ} (hpar : Even (L - 1)) (hL : 1 ≤ L) :
    ∑ r ∈ Finset.range L, (((r + 1) / 2 : ℕ) : ℚ) ^ 2 = (L : ℚ) * (L - 1) * (L + 1) / 12 := by
  obtain ⟨q, hq⟩ := hpar
  rw [show L = 2 * q + 1 by omega, sum_range_two_mul_add_one]
  have hterm : ∑ i ∈ Finset.range q,
      (((((2 * i + 1 + 1) / 2 : ℕ) : ℚ) ^ 2) + (((2 * i + 2 + 1) / 2 : ℕ) : ℚ) ^ 2) =
      ∑ i ∈ Finset.range q, (2 * (i : ℚ) ^ 2 + 4 * i + 2) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [show (2 * i + 1 + 1) / 2 = i + 1 by omega, show (2 * i + 2 + 1) / 2 = i + 1 by omega]
      push_cast; ring
  rw [hterm, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, sum_range_sq_rat, sum_range_id_rat]
  push_cast [show L = 2 * q + 1 by omega]; ring

private lemma sum_range_ceil_half_sq_odd {L : ℕ} (hpar : Odd (L - 1)) (hL : 1 ≤ L) :
    ∑ r ∈ Finset.range L, (((r + 1) / 2 : ℕ) : ℚ) ^ 2 = (L : ℚ) * ((L : ℚ) ^ 2 + 2) / 12 := by
  obtain ⟨m, hm⟩ := hpar
  rw [show L = 2 * (m + 1) by omega, show 2 * (m + 1) = (2 * m + 1) + 1 by ring,
    Finset.sum_range_succ, sum_range_ceil_half_sq_even ⟨m, by omega⟩ (by omega),
    show (2 * m + 1 + 1) / 2 = m + 1 by omega]
  push_cast; ring

private lemma sum_range_mul_ceil_half_even {L : ℕ} (hpar : Even (L - 1)) (hL : 1 ≤ L) :
    ∑ r ∈ Finset.range L, (r : ℚ) * (((r + 1) / 2 : ℕ) : ℚ) =
      ((L : ℚ) - 1) * (L + 1) * (4 * L - 3) / 24 := by
  obtain ⟨q, hq⟩ := hpar
  rw [show L = 2 * q + 1 by omega, sum_range_two_mul_add_one]
  have hterm : ∑ i ∈ Finset.range q,
      (((2 * i + 1 : ℕ) : ℚ) * (((2 * i + 1 + 1) / 2 : ℕ) : ℚ) +
        ((2 * i + 2 : ℕ) : ℚ) * (((2 * i + 2 + 1) / 2 : ℕ) : ℚ)) =
      ∑ i ∈ Finset.range q, (4 * (i : ℚ) ^ 2 + 7 * i + 3) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [show (2 * i + 1 + 1) / 2 = i + 1 by omega, show (2 * i + 2 + 1) / 2 = i + 1 by omega]
      push_cast; ring
  rw [hterm, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, sum_range_sq_rat, sum_range_id_rat]
  push_cast [show L = 2 * q + 1 by omega]; ring

private lemma sum_range_mul_ceil_half_odd {L : ℕ} (hpar : Odd (L - 1)) (hL : 1 ≤ L) :
    ∑ r ∈ Finset.range L, (r : ℚ) * (((r + 1) / 2 : ℕ) : ℚ) =
      (L : ℚ) * (4 * (L : ℚ) ^ 2 - 3 * L + 2) / 24 := by
  obtain ⟨m, hm⟩ := hpar
  rw [show L = 2 * (m + 1) by omega, show 2 * (m + 1) = (2 * m + 1) + 1 by ring,
    Finset.sum_range_succ, sum_range_mul_ceil_half_even ⟨m, by omega⟩ (by omega),
    show (2 * m + 1 + 1) / 2 = m + 1 by omega]
  push_cast; ring

private lemma isNumericalSemigroup_one_two_j {a h d j : ℕ} (had : a.Coprime d) :
    (AddSubmonoid.closure ({a, h * a + d, h * a + 2 * d, h * a +
      j * d} : Set ℕ)).IsNumericalSemigroup := by
  rw [isNumericalSemigroup_closure_iff]
  refine Nat.dvd_one.mp ?_
  set c := Nat.setGcd ({a, h * a + d, h * a + 2 * d, h * a + j * d} : Set ℕ)
  have hca : c ∣ a := Nat.setGcd_dvd_of_mem (Set.mem_insert a _)
  have hcd : c ∣ h * a + d := Nat.setGcd_dvd_of_mem (Set.mem_insert_of_mem a (Set.mem_insert _ _))
  rw [← had.gcd_eq_one]
  exact Nat.dvd_gcd hca ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hca h)).mpr hcd)

private lemma hat_cast_rat {a t k j : ℕ} (hat : a + t = k * j) :
    (a : ℚ) = (k : ℚ) * j - t := by
  have h := congrArg (Nat.cast : ℕ → ℚ) hat
  push_cast at h
  linarith

private lemma gapPowerSum_one_one_two_j_of_deltas {a j h d k t : ℕ} (ha : 2 ≤ a) (hj : 4 ≤ j)
    (had : a.Coprime d) (hk : 1 ≤ k) (ht : t < j) (hat : a + t = k * j)
    (hcond : 0 ≤ (h : ℤ) * k + d - h * ((t + 1) / 2 : ℕ))
    {δ₁ δ₂ δ₃ ε₁ ε₂ ε₃ : ℚ}
    (hc1j : ∑ r₁ ∈ Finset.range j, (((r₁ + 1) / 2 : ℕ) : ℚ) = (j : ℚ) ^ 2 / 4 - δ₁)
    (hc2j : ∑ r₁ ∈ Finset.range j, (((r₁ + 1) / 2 : ℕ) : ℚ) ^ 2 =
      (j : ℚ) * ((j : ℚ) ^ 2 + 2) / 12 - δ₂)
    (hm1j : ∑ r₁ ∈ Finset.range j, (r₁ : ℚ) * (((r₁ + 1) / 2 : ℕ) : ℚ) =
      (j : ℚ) * (4 * (j : ℚ) ^ 2 - 3 * j + 2) / 24 - δ₃)
    (hc1t : ∑ r₁ ∈ Finset.range (j - t), (((r₁ + 1) / 2 : ℕ) : ℚ) =
      ((j : ℚ) - t) ^ 2 / 4 - ε₁)
    (hc2t : ∑ r₁ ∈ Finset.range (j - t), (((r₁ + 1) / 2 : ℕ) : ℚ) ^ 2 =
      ((j : ℚ) - t) * (((j : ℚ) - t) ^ 2 + 2) / 12 - ε₂)
    (hm1t : ∑ r₁ ∈ Finset.range (j - t), (r₁ : ℚ) * (((r₁ + 1) / 2 : ℕ) : ℚ) =
      ((j : ℚ) - t) * (4 * ((j : ℚ) - t) ^ 2 - 3 * (j - t) + 2) / 24 - ε₃) :
    ((AddSubmonoid.closure ({a, h * a + d, h * a + 2 * d, h * a +
      j * d} : Set ℕ)).gapPowerSum 1 : ℚ) =
      ((a : ℚ) ^ 2 * h ^ 2 * j ^ 3 * k + 3 * a ^ 2 * h ^ 2 * j ^ 2 * k ^ 2 +
          4 * a ^ 2 * h ^ 2 * j * k ^ 3 + 3 * a * d * h * j ^ 3 * k ^ 2 +
          8 * a * d * h * j ^ 2 * k ^ 3 + 4 * d ^ 2 * j ^ 3 * k ^ 3 -
          3 * j ^ 2 * a ^ 2 * h ^ 2 * k -
          3 * a ^ 2 * h ^ 2 * j ^ 2 * t - 6 * a ^ 2 * h ^ 2 * j * k ^ 2 -
          12 * a ^ 2 * h ^ 2 * j * k * t + 3 * a ^ 2 * h ^ 2 * j * t ^ 2 -
          12 * a ^ 2 * h ^ 2 * k ^ 2 * t + 6 * a ^ 2 * h ^ 2 * k * t ^ 2 - a ^ 2 * h ^ 2 * t ^ 3 +
          a * d * h * j ^ 3 * k - 6 * a * d * h * j ^ 2 * k ^ 2 - 12 * a * d * h * j ^ 2 * k * t -
          24 * a * d * h * j * k ^ 2 * t + 6 * a * d * h * j * k * t ^ 2 -
          12 * d ^ 2 * j ^ 2 * k ^ 2 * t + 12 * a ^ 2 * h ^ 2 * j * t +
          24 * a ^ 2 * h ^ 2 * k * t - 6 * a ^ 2 * h ^ 2 * t ^ 2 - 3 * a ^ 2 * h * j ^ 2 * k -
          6 * a ^ 2 * h * j * k ^ 2 - 5 * a * d * h * j ^ 2 * k + 24 * a * d * h * j * k * t +
          6 * a * d * h * j * t ^ 2 + 12 * a * d * h * k * t ^ 2 - 4 * a * d * h * t ^ 3 -
          6 * a * d * j ^ 2 * k ^ 2 - 6 * d ^ 2 * j ^ 2 * k ^ 2 + 12 * d ^ 2 * j * k * t ^ 2 +
          6 * a ^ 2 * h * j * k + 6 * a ^ 2 * h * j * t + 12 * a ^ 2 * h * k * t -
          3 * a ^ 2 * h * t ^ 2 + 6 * a * d * h * j * t + 12 * a * d * h * k * t -
          15 * a * d * h * t ^ 2 + 12 * a * d * j * k * t + 12 * d ^ 2 * j * k * t -
          4 * d ^ 2 * t ^ 3 - 12 * a ^ 2 * h * t + 6 * a * d * j * k - 6 * a * d * t ^ 2 +
          2 * d ^ 2 * j * k - 6 * d ^ 2 * t ^ 2 + 2 * a ^ 3 - 6 * a * d * t - 2 * d ^ 2 * t -
          2 * a +
          (4 * j * a ^ 2 * h ^ 2 * k - 6 * a * d * h * j * k ^ 2 - 14 * a ^ 2 * h ^ 2 * t +
            8 * a * d * h * j * k - 14 * a * d * h * t) -
          ((12 * h * a * (h * a + d * j) * (k - 1) * (k - 2) - 12 * a * h * a * (k - 1)) * δ₁ +
            12 * (k - 1) * h ^ 2 * a ^ 2 * δ₂ + 24 * (k - 1) * h * a * d * δ₃ +
            (24 * h * a * (h * a + d * j) * (k - 1) - 12 * a * h * a) * ε₁ +
            12 * h ^ 2 * a ^ 2 * ε₂ + 24 * h * a * d * ε₃)) / (24 * a) := by
  have ha_pos : 0 < a := by omega
  have hj2 : 2 ≤ j := by omega
  have hj_pos : 0 < j := by omega
  have ha_mem : a ∈ AddSubmonoid.closure ({a, h * a + d, h * a + 2 * d, h * a + j * d} : Set ℕ) :=
    AddSubmonoid.subset_closure (Set.mem_insert a _)
  have ha_split : a = (k - 1) * j + (j - t) := by
    zify [hk, show t ≤ j by omega] at hat ⊢; linarith
  let c1j : ℚ := (j : ℚ) ^ 2 / 4 - δ₁
  let c2j : ℚ := (j : ℚ) * ((j : ℚ) ^ 2 + 2) / 12 - δ₂
  let m1j : ℚ := (j : ℚ) * (4 * (j : ℚ) ^ 2 - 3 * j + 2) / 24 - δ₃
  let c1t : ℚ := ((j : ℚ) - t) ^ 2 / 4 - ε₁
  let c2t : ℚ := ((j : ℚ) - t) * (((j : ℚ) - t) ^ 2 + 2) / 12 - ε₂
  let m1t : ℚ := ((j : ℚ) - t) * (4 * ((j : ℚ) - t) ^ 2 - 3 * (j - t) + 2) / 24 - ε₃
  have hblock : ∀ (m L : ℕ) (c1 c2 m1 : ℚ), L ≤ j →
      (∑ r₁ ∈ Finset.range L, (((r₁ + 1) / 2 : ℕ) : ℚ) = c1) →
      (∑ r₁ ∈ Finset.range L, (((r₁ + 1) / 2 : ℕ) : ℚ) ^ 2 = c2) →
      (∑ r₁ ∈ Finset.range L, (r₁ : ℚ) * (((r₁ + 1) / 2 : ℕ) : ℚ) = m1) →
      (∑ r₁ ∈ Finset.range L,
          (((((m * j + r₁) / j + ((m * j + r₁) % j + 1) / 2) * (h * a) + (m * j + r₁) * d : ℕ)
            : ℚ)) =
        ((L : ℚ) * ((h : ℚ) * a + d * j)) * m +
          ((h : ℚ) * a * c1 + d * ((L : ℚ) * (L - 1) / 2))) ∧
      (∑ r₁ ∈ Finset.range L,
          (((((m * j + r₁) / j + ((m * j + r₁) % j + 1) / 2) * (h * a) + (m * j + r₁) * d : ℕ)
            : ℚ)) ^ 2 =
        ((L : ℚ) * ((h : ℚ) * a + d * j) ^ 2) * (m : ℚ) ^ 2 +
          2 * (h * a + d * j) * (h * a * c1 + d * ((L : ℚ) * (L - 1) / 2)) * m +
          ((h * a) ^ 2 * c2 + 2 * h * a * d * m1 +
            d ^ 2 * ((L : ℚ) * (L - 1) * (2 * L - 1) / 6))) := by
    intro m L c1 c2 m1 hL hc1L hc2L hm1L
    have hpt : ∀ r₁ ∈ Finset.range L,
        (((((m * j + r₁) / j + ((m * j + r₁) % j + 1) / 2) * (h * a) + (m * j + r₁) * d : ℕ)
          : ℚ)) =
          ((h : ℚ) * a + d * j) * m + (h * a * (((r₁ + 1) / 2 : ℕ) : ℚ) + d * r₁) := by
      intro r₁ hr₁
      have hr₁_lt : r₁ < j := (Finset.mem_range.mp hr₁).trans_le hL
      rw [mul_comm m j, Nat.mul_add_div hj_pos, Nat.div_eq_of_lt hr₁_lt, add_zero,
        Nat.mul_add_mod, Nat.mod_eq_of_lt hr₁_lt]
      push_cast; ring
    have hpt2 : ∀ r₁ ∈ Finset.range L,
        (((((m * j + r₁) / j + ((m * j + r₁) % j + 1) / 2) * (h * a) + (m * j + r₁) * d : ℕ)
          : ℚ)) ^ 2 =
          (m : ℚ) ^ 2 * ((h : ℚ) * a + d * j) ^ 2 +
            (m : ℚ) * (2 * (h * a + d * j) * (h * a * (((r₁ + 1) / 2 : ℕ) : ℚ) + d * r₁)) +
            ((h * a) ^ 2 * (((r₁ + 1) / 2 : ℕ) : ℚ) ^ 2 +
              2 * h * a * d * ((r₁ : ℚ) * (((r₁ + 1) / 2 : ℕ) : ℚ)) + d ^ 2 * (r₁ : ℚ) ^ 2) :=
      fun r₁ hr₁ ↦ by rw [hpt r₁ hr₁]; ring
    refine ⟨?_, ?_⟩
    · rw [Finset.sum_congr rfl hpt]
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.mul_sum, hc1L, sum_range_id_rat]
      ring
    · rw [Finset.sum_congr rfl hpt2]
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.mul_sum, hc1L, hc2L, hm1L, sum_range_id_rat, sum_range_sq_rat]
      ring
  have hsum1 :
      ∑ r ∈ Finset.range a,
        ((AddSubmonoid.closure ({a, h * a + d, h * a + 2 * d, h * a + j * d} : Set ℕ)).aperyMin a
          (d * r) : ℚ) =
        (h : ℚ) * a * ((k - 1) / 2 * (j * k - 2 * t) + (k - 1) * c1j + c1t) +
          d * (a * (a - 1) / 2) := by
    rw [Finset.sum_congr rfl fun r hr ↦ by
        rw [aperyMin_closure_one_two_j ha_pos hj2 had hk ht hat hcond (Finset.mem_range.mp hr)],
      show Finset.range a = Finset.range ((k - 1) * j + (j - t)) by rw [ha_split],
      Finset.sum_range_add, sum_range_mul_eq,
      Finset.sum_congr rfl fun m _ ↦ (hblock m j c1j c2j m1j le_rfl hc1j hc2j hm1j).1,
      (hblock (k - 1) (j - t) c1t c2t m1t (Nat.sub_le j t) hc1t hc2t hm1t).1]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, sum_range_id_rat]
    push_cast [hk, show t ≤ j by omega]
    rw [hat_cast_rat hat]
    ring
  have hsum2 :
      ∑ r ∈ Finset.range a,
        ((AddSubmonoid.closure ({a, h * a + d, h * a + 2 * d, h * a + j * d} : Set ℕ)).aperyMin a
          (d * r) : ℚ) ^ 2 =
        ((h : ℚ) * a + d * j) ^ 2 *
            (j * ((k - 1 : ℚ) * (k - 2) * (2 * k - 3) / 6) + (j - t) * (k - 1) ^ 2) +
          2 * (h * a + d * j) *
            ((h * a * c1j + d * (j * (j - 1) / 2)) * ((k - 1 : ℚ) * (k - 2) / 2) +
              (h * a * c1t + d * ((j - t : ℚ) * (j - t - 1) / 2)) * (k - 1)) +
          ((k - 1 : ℚ) *
              ((h * a) ^ 2 * c2j + 2 * h * a * d * m1j + d ^ 2 * (j * (j - 1) * (2 * j - 1) / 6)) +
            ((h * a) ^ 2 * c2t + 2 * h * a * d * m1t +
              d ^ 2 * ((j - t : ℚ) * (j - t - 1) * (2 * (j - t) - 1) / 6))) := by
    rw [Finset.sum_congr rfl fun r hr ↦ by
        rw [aperyMin_closure_one_two_j ha_pos hj2 had hk ht hat hcond (Finset.mem_range.mp hr)],
      show Finset.range a = Finset.range ((k - 1) * j + (j - t)) by rw [ha_split],
      Finset.sum_range_add, sum_range_mul_eq,
      Finset.sum_congr rfl fun m _ ↦ (hblock m j c1j c2j m1j le_rfl hc1j hc2j hm1j).2,
      (hblock (k - 1) (j - t) c1t c2t m1t (Nat.sub_le j t) hc1t hc2t hm1t).2]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, sum_range_id_rat, sum_range_sq_rat]
    push_cast [hk, show t ≤ j by omega]
    ring
  rw [gapPowerSum_one_eq_sum_aperyMin (isNumericalSemigroup_one_two_j had) ha_mem ha_pos,
    ← sum_aperyMin_mul _ ha_pos had (fun n ↦ (n : ℚ) ^ 2),
    ← sum_aperyMin_mul _ ha_pos had (fun n ↦ (n : ℚ)), hsum1, hsum2]
  field_simp [(by positivity : (a : ℚ) ≠ 0)]
  dsimp only [c1j, c2j, m1j, c1t, c2t, m1t]
  rw [hat_cast_rat hat]
  ring

private lemma deltas_of_even {L : ℕ} (hpar : Even (L - 1)) (hL : 1 ≤ L) :
    (∑ r ∈ Finset.range L, (((r + 1) / 2 : ℕ) : ℚ) = (L : ℚ) ^ 2 / 4 - 1 / 4) ∧
    (∑ r ∈ Finset.range L, (((r + 1) / 2 : ℕ) : ℚ) ^ 2 =
      (L : ℚ) * ((L : ℚ) ^ 2 + 2) / 12 - (L : ℚ) / 4) ∧
    (∑ r ∈ Finset.range L, (r : ℚ) * (((r + 1) / 2 : ℕ) : ℚ) =
      (L : ℚ) * (4 * (L : ℚ) ^ 2 - 3 * L + 2) / 24 - (2 * (L : ℚ) - 1) / 8) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_range_ceil_half_even hpar hL]; ring
  · rw [sum_range_ceil_half_sq_even hpar hL]; ring
  · rw [sum_range_mul_ceil_half_even hpar hL]; ring

private lemma deltas_of_odd {L : ℕ} (hpar : Odd (L - 1)) (hL : 1 ≤ L) :
    (∑ r ∈ Finset.range L, (((r + 1) / 2 : ℕ) : ℚ) = (L : ℚ) ^ 2 / 4 - 0) ∧
    (∑ r ∈ Finset.range L, (((r + 1) / 2 : ℕ) : ℚ) ^ 2 =
      (L : ℚ) * ((L : ℚ) ^ 2 + 2) / 12 - 0) ∧
    (∑ r ∈ Finset.range L, (r : ℚ) * (((r + 1) / 2 : ℕ) : ℚ) =
      (L : ℚ) * (4 * (L : ℚ) ^ 2 - 3 * L + 2) / 24 - 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_range_ceil_half_odd hpar hL, sub_zero]
  · rw [sum_range_ceil_half_sq_odd hpar hL, sub_zero]
  · rw [sum_range_mul_ceil_half_odd hpar hL, sub_zero]

/-- Repaired Sylvester sum formula for `A = (a, ha + d, ha + 2d, ha + jd)` when `j - 1` is even
and `t` is even. -/
theorem gapPowerSum_one_closure_one_two_j_of_even_even {a j h d k t : ℕ} (ha : 2 ≤ a) (hj : 4 ≤ j)
    (had : a.Coprime d) (hk : 1 ≤ k) (ht : t < j) (hat : a + t = k * j)
    (hcond : 0 ≤ (h : ℤ) * k + d - h * ((t + 1) / 2 : ℕ))
    (hj_par : Even (j - 1)) (ht_par : Even t) :
    ((AddSubmonoid.closure ({a, h * a + d, h * a + 2 * d, h * a +
      j * d} : Set ℕ)).gapPowerSum 1 : ℚ) =
      ((a : ℚ) ^ 2 * h ^ 2 * j ^ 3 * k + 3 * a ^ 2 * h ^ 2 * j ^ 2 * k ^ 2 +
          4 * a ^ 2 * h ^ 2 * j * k ^ 3 + 3 * a * d * h * j ^ 3 * k ^ 2 +
          8 * a * d * h * j ^ 2 * k ^ 3 + 4 * d ^ 2 * j ^ 3 * k ^ 3 -
          3 * j ^ 2 * a ^ 2 * h ^ 2 * k -
          3 * a ^ 2 * h ^ 2 * j ^ 2 * t - 6 * a ^ 2 * h ^ 2 * j * k ^ 2 -
          12 * a ^ 2 * h ^ 2 * j * k * t + 3 * a ^ 2 * h ^ 2 * j * t ^ 2 -
          12 * a ^ 2 * h ^ 2 * k ^ 2 * t + 6 * a ^ 2 * h ^ 2 * k * t ^ 2 - a ^ 2 * h ^ 2 * t ^ 3 +
          a * d * h * j ^ 3 * k - 6 * a * d * h * j ^ 2 * k ^ 2 - 12 * a * d * h * j ^ 2 * k * t -
          24 * a * d * h * j * k ^ 2 * t + 6 * a * d * h * j * k * t ^ 2 -
          12 * d ^ 2 * j ^ 2 * k ^ 2 * t + 12 * a ^ 2 * h ^ 2 * j * t +
          24 * a ^ 2 * h ^ 2 * k * t - 6 * a ^ 2 * h ^ 2 * t ^ 2 - 3 * a ^ 2 * h * j ^ 2 * k -
          6 * a ^ 2 * h * j * k ^ 2 - 5 * a * d * h * j ^ 2 * k + 24 * a * d * h * j * k * t +
          6 * a * d * h * j * t ^ 2 + 12 * a * d * h * k * t ^ 2 - 4 * a * d * h * t ^ 3 -
          6 * a * d * j ^ 2 * k ^ 2 - 6 * d ^ 2 * j ^ 2 * k ^ 2 + 12 * d ^ 2 * j * k * t ^ 2 +
          6 * a ^ 2 * h * j * k + 6 * a ^ 2 * h * j * t + 12 * a ^ 2 * h * k * t -
          3 * a ^ 2 * h * t ^ 2 + 6 * a * d * h * j * t + 12 * a * d * h * k * t -
          15 * a * d * h * t ^ 2 + 12 * a * d * j * k * t + 12 * d ^ 2 * j * k * t -
          4 * d ^ 2 * t ^ 3 - 12 * a ^ 2 * h * t + 6 * a * d * j * k - 6 * a * d * t ^ 2 +
          2 * d ^ 2 * j * k - 6 * d ^ 2 * t ^ 2 + 2 * a ^ 3 - 6 * a * d * t - 2 * d ^ 2 * t -
          2 * a +
          (j * a ^ 2 * h ^ 2 * k - 3 * a ^ 2 * h ^ 2 * k ^ 2 - 9 * a * d * h * j * k ^ 2 +
            3 * a ^ 2 * h ^ 2 * k - 11 * a ^ 2 * h ^ 2 * t + 5 * a * d * h * j * k +
            3 * a ^ 2 * h * k + 3 * a * d * h * k - 8 * a * d * h * t)) / (24 * a) := by
  obtain ⟨p, hp⟩ := hj_par; obtain ⟨q, hq⟩ := ht_par
  obtain ⟨hc1j, hc2j, hm1j⟩ := deltas_of_even ⟨p, hp⟩ (by omega)
  obtain ⟨hc1t, hc2t, hm1t⟩ := deltas_of_even (L := j - t) ⟨p - q, by omega⟩ (by omega)
  push_cast [show t ≤ j by omega] at hc1t hc2t hm1t
  rw [gapPowerSum_one_one_two_j_of_deltas ha hj had hk ht hat hcond
    hc1j hc2j hm1j hc1t hc2t hm1t]
  congr 1; rw [hat_cast_rat hat]; ring

/-- Repaired Sylvester sum formula for `A = (a, ha + d, ha + 2d, ha + jd)` when `j - 1` is even
and `t` is odd. -/
theorem gapPowerSum_one_closure_one_two_j_of_even_odd {a j h d k t : ℕ} (ha : 2 ≤ a) (hj : 4 ≤ j)
    (had : a.Coprime d) (hk : 1 ≤ k) (ht : t < j) (hat : a + t = k * j)
    (hcond : 0 ≤ (h : ℤ) * k + d - h * ((t + 1) / 2 : ℕ))
    (hj_par : Even (j - 1)) (ht_par : Odd t) :
    ((AddSubmonoid.closure ({a, h * a + d, h * a + 2 * d, h * a +
      j * d} : Set ℕ)).gapPowerSum 1 : ℚ) =
      ((a : ℚ) ^ 2 * h ^ 2 * j ^ 3 * k + 3 * a ^ 2 * h ^ 2 * j ^ 2 * k ^ 2 +
          4 * a ^ 2 * h ^ 2 * j * k ^ 3 + 3 * a * d * h * j ^ 3 * k ^ 2 +
          8 * a * d * h * j ^ 2 * k ^ 3 + 4 * d ^ 2 * j ^ 3 * k ^ 3 -
          3 * j ^ 2 * a ^ 2 * h ^ 2 * k -
          3 * a ^ 2 * h ^ 2 * j ^ 2 * t - 6 * a ^ 2 * h ^ 2 * j * k ^ 2 -
          12 * a ^ 2 * h ^ 2 * j * k * t + 3 * a ^ 2 * h ^ 2 * j * t ^ 2 -
          12 * a ^ 2 * h ^ 2 * k ^ 2 * t + 6 * a ^ 2 * h ^ 2 * k * t ^ 2 - a ^ 2 * h ^ 2 * t ^ 3 +
          a * d * h * j ^ 3 * k - 6 * a * d * h * j ^ 2 * k ^ 2 - 12 * a * d * h * j ^ 2 * k * t -
          24 * a * d * h * j * k ^ 2 * t + 6 * a * d * h * j * k * t ^ 2 -
          12 * d ^ 2 * j ^ 2 * k ^ 2 * t + 12 * a ^ 2 * h ^ 2 * j * t +
          24 * a ^ 2 * h ^ 2 * k * t - 6 * a ^ 2 * h ^ 2 * t ^ 2 - 3 * a ^ 2 * h * j ^ 2 * k -
          6 * a ^ 2 * h * j * k ^ 2 - 5 * a * d * h * j ^ 2 * k + 24 * a * d * h * j * k * t +
          6 * a * d * h * j * t ^ 2 + 12 * a * d * h * k * t ^ 2 - 4 * a * d * h * t ^ 3 -
          6 * a * d * j ^ 2 * k ^ 2 - 6 * d ^ 2 * j ^ 2 * k ^ 2 + 12 * d ^ 2 * j * k * t ^ 2 +
          6 * a ^ 2 * h * j * k + 6 * a ^ 2 * h * j * t + 12 * a ^ 2 * h * k * t -
          3 * a ^ 2 * h * t ^ 2 + 6 * a * d * h * j * t + 12 * a * d * h * k * t -
          15 * a * d * h * t ^ 2 + 12 * a * d * j * k * t + 12 * d ^ 2 * j * k * t -
          4 * d ^ 2 * t ^ 3 - 12 * a ^ 2 * h * t + 6 * a * d * j * k - 6 * a * d * t ^ 2 +
          2 * d ^ 2 * j * k - 6 * d ^ 2 * t ^ 2 + 2 * a ^ 3 - 6 * a * d * t - 2 * d ^ 2 * t -
          2 * a +
          (j * a ^ 2 * h ^ 2 * k - 3 * a ^ 2 * h ^ 2 * k ^ 2 - 9 * a * d * h * j * k ^ 2 +
            3 * a ^ 2 * h ^ 2 * j + 9 * a ^ 2 * h ^ 2 * k - 14 * a ^ 2 * h ^ 2 * t +
            11 * a * d * h * j * k - 6 * a ^ 2 * h ^ 2 + 3 * a ^ 2 * h * k + 3 * a * d * h * k -
            14 * a * d * h * t - 3 * a ^ 2 * h - 3 * a * d * h)) / (24 * a) := by
  obtain ⟨p, hp⟩ := hj_par; obtain ⟨q, hq⟩ := ht_par
  obtain ⟨hc1j, hc2j, hm1j⟩ := deltas_of_even ⟨p, hp⟩ (by omega)
  obtain ⟨hc1t, hc2t, hm1t⟩ := deltas_of_odd (L := j - t) ⟨p - q - 1, by omega⟩ (by omega)
  push_cast [show t ≤ j by omega] at hc1t hc2t hm1t
  rw [gapPowerSum_one_one_two_j_of_deltas ha hj had hk ht hat hcond
    hc1j hc2j hm1j hc1t hc2t hm1t]
  congr 1; rw [hat_cast_rat hat]; ring

/-- Repaired Sylvester sum formula for `A = (a, ha + d, ha + 2d, ha + jd)` when `j - 1` is odd
and `t` is odd. -/
theorem gapPowerSum_one_closure_one_two_j_of_odd_odd {a j h d k t : ℕ} (ha : 2 ≤ a) (hj : 4 ≤ j)
    (had : a.Coprime d) (hk : 1 ≤ k) (ht : t < j) (hat : a + t = k * j)
    (hcond : 0 ≤ (h : ℤ) * k + d - h * ((t + 1) / 2 : ℕ))
    (hj_par : Odd (j - 1)) (ht_par : Odd t) :
    ((AddSubmonoid.closure ({a, h * a + d, h * a + 2 * d, h * a +
      j * d} : Set ℕ)).gapPowerSum 1 : ℚ) =
      ((a : ℚ) ^ 2 * h ^ 2 * j ^ 3 * k + 3 * a ^ 2 * h ^ 2 * j ^ 2 * k ^ 2 +
          4 * a ^ 2 * h ^ 2 * j * k ^ 3 + 3 * a * d * h * j ^ 3 * k ^ 2 +
          8 * a * d * h * j ^ 2 * k ^ 3 + 4 * d ^ 2 * j ^ 3 * k ^ 3 -
          3 * j ^ 2 * a ^ 2 * h ^ 2 * k -
          3 * a ^ 2 * h ^ 2 * j ^ 2 * t - 6 * a ^ 2 * h ^ 2 * j * k ^ 2 -
          12 * a ^ 2 * h ^ 2 * j * k * t + 3 * a ^ 2 * h ^ 2 * j * t ^ 2 -
          12 * a ^ 2 * h ^ 2 * k ^ 2 * t + 6 * a ^ 2 * h ^ 2 * k * t ^ 2 - a ^ 2 * h ^ 2 * t ^ 3 +
          a * d * h * j ^ 3 * k - 6 * a * d * h * j ^ 2 * k ^ 2 - 12 * a * d * h * j ^ 2 * k * t -
          24 * a * d * h * j * k ^ 2 * t + 6 * a * d * h * j * k * t ^ 2 -
          12 * d ^ 2 * j ^ 2 * k ^ 2 * t + 12 * a ^ 2 * h ^ 2 * j * t +
          24 * a ^ 2 * h ^ 2 * k * t - 6 * a ^ 2 * h ^ 2 * t ^ 2 - 3 * a ^ 2 * h * j ^ 2 * k -
          6 * a ^ 2 * h * j * k ^ 2 - 5 * a * d * h * j ^ 2 * k + 24 * a * d * h * j * k * t +
          6 * a * d * h * j * t ^ 2 + 12 * a * d * h * k * t ^ 2 - 4 * a * d * h * t ^ 3 -
          6 * a * d * j ^ 2 * k ^ 2 - 6 * d ^ 2 * j ^ 2 * k ^ 2 + 12 * d ^ 2 * j * k * t ^ 2 +
          6 * a ^ 2 * h * j * k + 6 * a ^ 2 * h * j * t + 12 * a ^ 2 * h * k * t -
          3 * a ^ 2 * h * t ^ 2 + 6 * a * d * h * j * t + 12 * a * d * h * k * t -
          15 * a * d * h * t ^ 2 + 12 * a * d * j * k * t + 12 * d ^ 2 * j * k * t -
          4 * d ^ 2 * t ^ 3 - 12 * a ^ 2 * h * t + 6 * a * d * j * k - 6 * a * d * t ^ 2 +
          2 * d ^ 2 * j * k - 6 * d ^ 2 * t ^ 2 + 2 * a ^ 3 - 6 * a * d * t - 2 * d ^ 2 * t -
          2 * a +
          (4 * j * a ^ 2 * h ^ 2 * k - 6 * a * d * h * j * k ^ 2 - 3 * a ^ 2 * h ^ 2 * j -
            6 * a ^ 2 * h ^ 2 * k - 11 * a ^ 2 * h ^ 2 * t + 2 * a * d * h * j * k +
            6 * a ^ 2 * h ^ 2 - 8 * a * d * h * t + 3 * a ^ 2 * h + 3 * a * d * h)) / (24 * a) := by
  obtain ⟨p, hp⟩ := hj_par; obtain ⟨q, hq⟩ := ht_par
  obtain ⟨hc1j, hc2j, hm1j⟩ := deltas_of_odd ⟨p, hp⟩ (by omega)
  obtain ⟨hc1t, hc2t, hm1t⟩ := deltas_of_even (L := j - t) ⟨p - q, by omega⟩ (by omega)
  push_cast [show t ≤ j by omega] at hc1t hc2t hm1t
  rw [gapPowerSum_one_one_two_j_of_deltas ha hj had hk ht hat hcond
    hc1j hc2j hm1j hc1t hc2t hm1t]
  congr 1; rw [hat_cast_rat hat]; ring

/-- Repaired Sylvester sum formula for `A = (a, ha + d, ha + 2d, ha + jd)` when `j - 1` is odd
and `t` is even. -/
theorem gapPowerSum_one_closure_one_two_j_of_odd_even {a j h d k t : ℕ} (ha : 2 ≤ a) (hj : 4 ≤ j)
    (had : a.Coprime d) (hk : 1 ≤ k) (ht : t < j) (hat : a + t = k * j)
    (hcond : 0 ≤ (h : ℤ) * k + d - h * ((t + 1) / 2 : ℕ))
    (hj_par : Odd (j - 1)) (ht_par : Even t) :
    ((AddSubmonoid.closure ({a, h * a + d, h * a + 2 * d, h * a +
      j * d} : Set ℕ)).gapPowerSum 1 : ℚ) =
      ((a : ℚ) ^ 2 * h ^ 2 * j ^ 3 * k + 3 * a ^ 2 * h ^ 2 * j ^ 2 * k ^ 2 +
          4 * a ^ 2 * h ^ 2 * j * k ^ 3 + 3 * a * d * h * j ^ 3 * k ^ 2 +
          8 * a * d * h * j ^ 2 * k ^ 3 + 4 * d ^ 2 * j ^ 3 * k ^ 3 -
          3 * j ^ 2 * a ^ 2 * h ^ 2 * k -
          3 * a ^ 2 * h ^ 2 * j ^ 2 * t - 6 * a ^ 2 * h ^ 2 * j * k ^ 2 -
          12 * a ^ 2 * h ^ 2 * j * k * t + 3 * a ^ 2 * h ^ 2 * j * t ^ 2 -
          12 * a ^ 2 * h ^ 2 * k ^ 2 * t + 6 * a ^ 2 * h ^ 2 * k * t ^ 2 - a ^ 2 * h ^ 2 * t ^ 3 +
          a * d * h * j ^ 3 * k - 6 * a * d * h * j ^ 2 * k ^ 2 - 12 * a * d * h * j ^ 2 * k * t -
          24 * a * d * h * j * k ^ 2 * t + 6 * a * d * h * j * k * t ^ 2 -
          12 * d ^ 2 * j ^ 2 * k ^ 2 * t + 12 * a ^ 2 * h ^ 2 * j * t +
          24 * a ^ 2 * h ^ 2 * k * t - 6 * a ^ 2 * h ^ 2 * t ^ 2 - 3 * a ^ 2 * h * j ^ 2 * k -
          6 * a ^ 2 * h * j * k ^ 2 - 5 * a * d * h * j ^ 2 * k + 24 * a * d * h * j * k * t +
          6 * a * d * h * j * t ^ 2 + 12 * a * d * h * k * t ^ 2 - 4 * a * d * h * t ^ 3 -
          6 * a * d * j ^ 2 * k ^ 2 - 6 * d ^ 2 * j ^ 2 * k ^ 2 + 12 * d ^ 2 * j * k * t ^ 2 +
          6 * a ^ 2 * h * j * k + 6 * a ^ 2 * h * j * t + 12 * a ^ 2 * h * k * t -
          3 * a ^ 2 * h * t ^ 2 + 6 * a * d * h * j * t + 12 * a * d * h * k * t -
          15 * a * d * h * t ^ 2 + 12 * a * d * j * k * t + 12 * d ^ 2 * j * k * t -
          4 * d ^ 2 * t ^ 3 - 12 * a ^ 2 * h * t + 6 * a * d * j * k - 6 * a * d * t ^ 2 +
          2 * d ^ 2 * j * k - 6 * d ^ 2 * t ^ 2 + 2 * a ^ 3 - 6 * a * d * t - 2 * d ^ 2 * t -
          2 * a +
          (4 * j * a ^ 2 * h ^ 2 * k - 6 * a * d * h * j * k ^ 2 - 14 * a ^ 2 * h ^ 2 * t +
            8 * a * d * h * j * k - 14 * a * d * h * t)) / (24 * a) := by
  obtain ⟨p, hp⟩ := hj_par; obtain ⟨q, hq⟩ := ht_par
  obtain ⟨hc1j, hc2j, hm1j⟩ := deltas_of_odd ⟨p, hp⟩ (by omega)
  obtain ⟨hc1t, hc2t, hm1t⟩ := deltas_of_odd (L := j - t) ⟨p - q, by omega⟩ (by omega)
  push_cast [show t ≤ j by omega] at hc1t hc2t hm1t
  rw [gapPowerSum_one_one_two_j_of_deltas ha hj had hk ht hat hcond
    hc1j hc2j hm1j hc1t hc2t hm1t]
  ring

end ShortThreeVarSylvesterSum

section Witnesses

/-- Positive witness on `A = (5, 6, 7, 9)` (`a = 5, h = 1, d = 1, j = 4, k = 2, t = 3`) for the
four-parity Sylvester sum theorem, together with the sharpness counterexample `A = (4, 9, 10, 15)`
showing that `k + 1 - ⌈t / 2⌉ ≥ 0` is insufficient without `h * k + d - h * ⌈t / 2⌉ ≥ 0`
(the formula gives `50`, whereas `(closure {4, 9, 10, 15}).gapPowerSum 1 = 35`). -/
theorem one_two_j_sylvesterSum_witness :
    (AddSubmonoid.closure ({5, 6, 7, 9} : Set ℕ)).gapPowerSum 1 = 18 ∧
      (AddSubmonoid.closure ({4, 9, 10, 15} : Set ℕ)).gapPowerSum 1 = 35 := by
  have hset1 : ({5, 1 * 5 + 1, 1 * 5 + 2 * 1, 1 * 5 + 4 * 1} : Set ℕ) = {5, 6, 7, 9} := by
    norm_num
  have hgp1 : (AddSubmonoid.closure ({5, 6, 7, 9} : Set ℕ)).gapPowerSum 1 = 18 := by
    have hq := gapPowerSum_one_closure_one_two_j_of_odd_odd (a := 5) (j := 4) (h := 1) (d := 1)
      (k := 2) (t := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    rw [hset1] at hq
    norm_num at hq
    exact Nat.cast_injective hq
  have hmem : ∀ n : ℕ, n ∈ AddSubmonoid.closure ({4, 9, 10, 15} : Set ℕ) ↔
      n ∉ ({1, 2, 3, 5, 6, 7, 11} : Set ℕ) := fun n ↦ by
    rw [show ({4, 9, 10, 15} : Set ℕ) = Set.range ![4, 9, 10, 15] by
      ext m; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
      exact ⟨by rintro (rfl | rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩],
        by rintro ⟨i, rfl⟩; fin_cases i <;> simp⟩, mem_closure_range_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hnot ↦ ?_⟩
    · have hv : ∑ i, ![4, 9, 10, 15] i * x i = 4 * x 0 + 9 * x 1 + 10 * x 2 + 15 * x 3 := by
        simp [Fin.sum_univ_four]
      rw [← hx, hv]; rintro (h | h | h | h | h | h | h) <;>
      · have : x 3 = 0 := by omega
        rcases (by omega : x 1 = 0 ∨ x 1 = 1) with h1 | h1 <;>
          rcases (by omega : x 2 = 0 ∨ x 2 = 1) with h2 | h2 <;> omega
    · by_cases hn12 : n < 12
      · interval_cases n <;> simp at hnot
        exacts [⟨![0, 0, 0, 0], by decide⟩, ⟨![1, 0, 0, 0], by decide⟩,
          ⟨![2, 0, 0, 0], by decide⟩, ⟨![0, 1, 0, 0], by decide⟩, ⟨![0, 0, 1, 0], by decide⟩]
      · have hmod : n / 4 * 4 + n % 4 = n := by rw [mul_comm]; exact Nat.div_add_mod n 4
        have hr : n % 4 < 4 := Nat.mod_lt n (by decide)
        interval_cases hrem : n % 4
        exacts [⟨![n / 4, 0, 0, 0], by simp [Fin.sum_univ_four]; omega⟩,
          ⟨![n / 4 - 2, 1, 0, 0], by simp [Fin.sum_univ_four]; omega⟩,
          ⟨![n / 4 - 2, 0, 1, 0], by simp [Fin.sum_univ_four]; omega⟩,
          ⟨![n / 4 - 3, 0, 0, 1], by simp [Fin.sum_univ_four]; omega⟩]
  have hS2 : (AddSubmonoid.closure ({4, 9, 10, 15} : Set ℕ)).IsNumericalSemigroup :=
    (isNumericalSemigroup_iff_exists_bound _).mpr ⟨12, fun n hn ↦ (hmem n).mpr (by simp; omega)⟩
  have hfin2 : hS2.finite_numericalGaps.toFinset = {1, 2, 3, 5, 6, 7, 11} := by
    ext n
    simp only [Set.Finite.mem_toFinset, mem_numericalGaps, hmem, not_not, Finset.mem_insert,
      Finset.mem_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hgp2 : (AddSubmonoid.closure ({4, 9, 10, 15} : Set ℕ)).gapPowerSum 1 = 35 := by
    rw [gapPowerSum_eq_sum hS2, hfin2]
    decide
  exact ⟨hgp1, hgp2⟩

/-- Concrete witnesses for the remaining three parity cases of the four-parity Sylvester sum
theorem: `(even, even)` on `{3, 4, 5, 8}` (`a = 3, j = 5, h = 1, d = 1, k = 1, t = 2`),
`(even, odd)` on `{4, 5, 6, 9}` (`a = 4, j = 5, h = 1, d = 1, k = 1, t = 1`), and
`(odd, even)` on `{2, 3, 4, 6}` (`a = 2, j = 4, h = 1, d = 1, k = 1, t = 2`). -/
theorem one_two_j_sylvesterSum_all_parities_witness :
    (AddSubmonoid.closure ({3, 4, 5, 8} : Set ℕ)).gapPowerSum 1 = 3 ∧
      (AddSubmonoid.closure ({4, 5, 6, 9} : Set ℕ)).gapPowerSum 1 = 13 ∧
      (AddSubmonoid.closure ({2, 3, 4, 6} : Set ℕ)).gapPowerSum 1 = 1 := by
  have h1 : (AddSubmonoid.closure ({3, 4, 5, 8} : Set ℕ)).gapPowerSum 1 = 3 := by
    have hq := gapPowerSum_one_closure_one_two_j_of_even_even (a := 3) (j := 5) (h := 1) (d := 1)
      (k := 1) (t := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    rw [show ({3, 1 * 3 + 1, 1 * 3 + 2 * 1, 1 * 3 + 5 * 1} : Set ℕ) = {3, 4, 5, 8} by norm_num]
      at hq
    norm_num at hq
    exact Nat.cast_injective hq
  have h2 : (AddSubmonoid.closure ({4, 5, 6, 9} : Set ℕ)).gapPowerSum 1 = 13 := by
    have hq := gapPowerSum_one_closure_one_two_j_of_even_odd (a := 4) (j := 5) (h := 1) (d := 1)
      (k := 1) (t := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    rw [show ({4, 1 * 4 + 1, 1 * 4 + 2 * 1, 1 * 4 + 5 * 1} : Set ℕ) = {4, 5, 6, 9} by norm_num]
      at hq
    norm_num at hq
    exact Nat.cast_injective hq
  have h3 : (AddSubmonoid.closure ({2, 3, 4, 6} : Set ℕ)).gapPowerSum 1 = 1 := by
    have hq := gapPowerSum_one_closure_one_two_j_of_odd_even (a := 2) (j := 4) (h := 1) (d := 1)
      (k := 1) (t := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    rw [show ({2, 1 * 2 + 1, 1 * 2 + 2 * 1, 1 * 2 + 4 * 1} : Set ℕ) = {2, 3, 4, 6} by norm_num]
      at hq
    norm_num at hq
    exact Nat.cast_injective hq
  exact ⟨h1, h2, h3⟩

end Witnesses

end Papers.arxiv_2303_07149
