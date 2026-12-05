module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manjil P. Saikia, Abhishek Sarma, James A.
   Sellers, "Arithmetic properties modulo powers of $2$ for overpartition $k$-tuples with odd
   parts", arXiv:2312.12011, https://arxiv.org/abs/2312.12011. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_12011/README.md.
-/

public import Papers.arxiv_2312_12011.SmallModuli
public import Papers.arxiv_2312_12011.TripleModuli

/-!
# Prime-Power Infinite Families of Congruences Modulo $4$ and $8$

Formalization of the prime-power infinite families of Ramanujan-type congruences modulo $4$ and
$8$ for $\overline{OPT}(n)$ and modulo $4$ for $\overline{OPT}_{2k + 1}(n)$ from
Manjil P. Saikia, Abhishek Sarma, and James A. Sellers,
*Arithmetic properties modulo powers of $2$ for overpartition $k$-tuples with odd parts*
(`arXiv:2312.12011v1`, `main.tex`, Sections 2, 5, and 7).

## Main declarations

- **Modulo-$4$ prime-power infinite family for $\overline{OPT}(n)$**:
  - `Papers.arxiv_2312_12011.oddOverpartitionTripleSeries_zmod_four_dissect_two_one_cube`
    (`\eqref{inf1mod4}`),
    `Papers.arxiv_2312_12011.oddOverpartitionTripleSeries_zmod_four_dissect_eighteen_nine`
    (`\eqref{inf2mod4}`),
    `Papers.arxiv_2312_12011.oddOverpartitionTripleSeries_zmod_four_dissect_three_pow`
    (`\eqref{induction1mod4}`),
    `Papers.arxiv_2312_12011.oddOverpartitionTripleSeries_zmod_four_dissect_prime_even_pow`
    (`\eqref{infmod4}`),
    `Papers.arxiv_2312_12011.oddOverpartitionTripleSeries_zmod_four_dissect_prime_odd_pow`
    (`\eqref{inffammod4}`),
  - `Papers.arxiv_2312_12011.oddOverpartitionTripleCount_prime_inffam_mod_four`.
- **Modulo-$8$ prime-power infinite family for $\overline{OPT}(n)$**:
  - `Papers.arxiv_2312_12011.oddOverpartitionTripleSeries_zmod_eight_dissect_eight_one`
    (`\eqref{cong8n+18}`),
    `Papers.arxiv_2312_12011.oddOverpartitionTripleSeries_zmod_eight_dissect_seventytwo_nine`
    (`\eqref{1}`),
    `Papers.arxiv_2312_12011.oddOverpartitionTripleSeries_zmod_eight_dissect_three_pow`
    (`\eqref{induction1mod8}`),
    `Papers.arxiv_2312_12011.oddOverpartitionTripleSeries_zmod_eight_dissect_prime_even_pow`
    (`\eqref{induction}`),
    `Papers.arxiv_2312_12011.oddOverpartitionTripleSeries_zmod_eight_dissect_prime_odd_pow`
    (`\eqref{cong-infmod8}`),
  - `Papers.arxiv_2312_12011.oddOverpartitionTripleCount_prime_inffam_mod_eight` and
    `Papers.arxiv_2312_12011.oddOverpartitionTripleCount_prime_inffam_mod_eight_of_legendreSym`.
- **Modulo-$4$ prime-power infinite family for $\overline{OPT}_{2k + 1}(n)$**:
  - `oddOverpartitionMultiSeries_two_mul_add_one_zmod_four_dissect_two_one`,
  - `oddOverpartitionMultiCount_two_mul_add_one_prime_inffam_mod_four`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.12011v1`):
- Section 2 (`lines 238–250` and `lines 353–359`):
  - `\label{thm:4}` part 1 (`\label{thminf4}`, `lines 240–243`):
    `Papers.arxiv_2312_12011.oddOverpartitionTripleCount_prime_inffam_mod_four`.
  - `\label{thm:4}` part 2 (`\label{thminf}`, `lines 246–249`):
    `Papers.arxiv_2312_12011.oddOverpartitionTripleCount_prime_inffam_mod_eight`,
    `Papers.arxiv_2312_12011.oddOverpartitionTripleCount_prime_inffam_mod_eight_of_legendreSym`.
  - `\label{thm:inf2k+1}` (`lines 353–359`):
    `Papers.arxiv_2312_12011.oddOverpartitionMultiCount_two_mul_add_one_prime_inffam_mod_four`.
- Section 5 (`\label{sec:inf}`, `lines 644–763`):
  - `\eqref{inf1mod4}`–`\eqref{inffammod4}` (`lines 646–696`),
    `\eqref{cong8n+18}`–`\eqref{cong-infmod8}` (`lines 699–763`).
  - Note on `\eqref{induction}` and `\eqref{cong-infmod8}` (`lines 736, 754`): the sign exponent
    $\pm \delta(p - 1)/3$ denotes $\delta((\pm p - 1)/3) = 2 \delta r_0(p)$ with
    $r_0(p) = (\pm p - 1)/6 \in \mathbb{Z}$, so $(-1)^{\delta((\pm p - 1)/3)} = 1$.
- Section 7 (`\label{sec:inf2}`, `lines 887–898`):
  - Proof of `\label{thm:inf2k+1}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_12011

open Nat.Partition
open PowerSeries (X expand pentagonalSeries)
open scoped PowerSeries

/-! ### Private Helpers -/

private noncomputable def fPow (R : Type*) [CommRing R] (k : ℕ) [NeZero k] : R⟦X⟧ :=
  expand k (NeZero.ne k) (pentagonalSeries R)

private noncomputable def fInv (R : Type*) [CommRing R] (k : ℕ) [NeZero k] : R⟦X⟧ :=
  Ring.inverse (fPow R k)

private lemma fPow_eq (R : Type*) [CommRing R] (k : ℕ) [NeZero k] :
    expand k (NeZero.ne k) (pentagonalSeries R) = fPow R k := rfl

private lemma fInv_def (R : Type*) [CommRing R] (k : ℕ) [NeZero k] :
    Ring.inverse (fPow R k) = fInv R k := rfl

private lemma fInv_eq (R : Type*) [CommRing R] (k : ℕ) [NeZero k] :
    Ring.inverse (expand k (NeZero.ne k) (pentagonalSeries R)) = fInv R k := rfl

private lemma fPow_one (R : Type*) [CommRing R] : fPow R 1 = pentagonalSeries R := by
  simp [fPow]

private lemma pentagonalSeries_eq (R : Type*) [CommRing R] :
    pentagonalSeries R = fPow R 1 := (fPow_one R).symm

private lemma expand_fPow_one (R : Type*) [CommRing R] (k : ℕ) [NeZero k] :
    expand k (NeZero.ne k) (fPow R 1) = fPow R k := by
  rw [fPow_one, fPow]

private lemma fInv_one (R : Type*) [CommRing R] :
    fInv R 1 = Ring.inverse (pentagonalSeries R) := by
  rw [fInv, fPow_one]

private lemma expand_congr_arg {R : Type*} [CommRing R] {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : m = n) (f : R⟦X⟧) : expand m hm f = expand n hn f := by
  subst h; rfl

private lemma expand_comp_expand' {R : Type*} [CommRing R] {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0)
    (f : R⟦X⟧) : expand p hp (expand q hq f) = expand (q * p) (mul_ne_zero hq hp) f := by
  rw [← PowerSeries.expand_mul]
  exact expand_congr_arg (R := R) _ _ (mul_comm p q) f

private lemma fPow_double (R : Type*) [CommRing R] (k : ℕ) [NeZero k] [NeZero (2 * k)] :
    fPow R (2 * k) = expand 2 (NeZero.ne 2) (fPow R k) := by
  rw [fPow, fPow, ← PowerSeries.expand_mul 2 (NeZero.ne 2) k (NeZero.ne k)]

private lemma fInv_double (R : Type*) [CommRing R] (k : ℕ) [NeZero k] [NeZero (2 * k)] :
    fInv R (2 * k) = expand 2 (NeZero.ne 2) (fInv R k) := by
  rw [fInv, fPow_double R k, fInv]
  exact ((PowerSeries.isUnit_expand_pentagonalSeries R (NeZero.ne k)).map_ringInverse
    (expand 2 (NeZero.ne 2)).toRingHom.toMonoidHom).symm

private lemma expand_two_fPow_one (R : Type*) [CommRing R] :
    expand 2 (NeZero.ne 2) (fPow R 1) = fPow R 2 := (fPow_double R 1).symm

private lemma expand_two_fPow_two (R : Type*) [CommRing R] :
    expand 2 (NeZero.ne 2) (fPow R 2) = fPow R 4 := (fPow_double R 2).symm

private lemma expand_two_fInv_one (R : Type*) [CommRing R] :
    expand 2 (NeZero.ne 2) (fInv R 1) = fInv R 2 := (fInv_double R 1).symm

private lemma expand_two_fInv_four (R : Type*) [CommRing R] :
    expand 2 (NeZero.ne 2) (fInv R 4) = fInv R 8 := (fInv_double R 4).symm

private lemma fPow_mul_fInv (R : Type*) [CommRing R] (k : ℕ) [NeZero k] :
    fPow R k * fInv R k = 1 :=
  Ring.mul_inverse_cancel _ (PowerSeries.isUnit_expand_pentagonalSeries R (NeZero.ne k))

private lemma eq_of_mul_fPow_eq {R : Type*} [CommRing R] (k : ℕ) [NeZero k] (m : ℕ)
    {a b : R⟦X⟧} (h : a * fPow R k ^ m = b * fPow R k ^ m) : a = b :=
  ((PowerSeries.isUnit_expand_pentagonalSeries R (NeZero.ne k)).pow m).mul_right_cancel h

private lemma dissect_factor {R : Type*} [Semiring R] {K N : ℕ} (k s m r : ℕ)
    (hK : K = k * m) (hN : N = k * r + s) (f : R⟦X⟧) :
    PowerSeries.dissect K N f = PowerSeries.dissect m r (PowerSeries.dissect k s f) := by
  subst hK; subst hN
  exact (dissect_comp R m r k s f).symm

private lemma dissect_three_one_expand_four {R : Type*} [CommRing R] (g : R⟦X⟧) :
    PowerSeries.dissect 3 1 (expand 4 (NeZero.ne 4) g) =
      X * expand 4 (NeZero.ne 4) (PowerSeries.dissect 3 1 g) := by
  nth_rw 1 [PowerSeries.eq_sum_expand_dissect (NeZero.ne 3) g]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, one_mul, pow_one, map_add, map_mul, map_pow, PowerSeries.expand_X,
    expand_comp_expand']
  have h12_0 : PowerSeries.dissect 3 1
      (expand (3 * 4) (mul_ne_zero (NeZero.ne 3) (NeZero.ne 4)) (PowerSeries.dissect 3 0 g)) =
        0 := by
    rw [← expand_comp_expand' (NeZero.ne 3) (NeZero.ne 4),
      PowerSeries.dissect_expand_of_pos_of_lt (NeZero.ne 3) zero_lt_one (by decide)]
  have h12_1 : PowerSeries.dissect 3 1
      ((X : R⟦X⟧) ^ 4 *
        expand (3 * 4) (mul_ne_zero (NeZero.ne 3) (NeZero.ne 4)) (PowerSeries.dissect 3 1 g)) =
      X * expand 4 (NeZero.ne 4) (PowerSeries.dissect 3 1 g) := by
    rw [show (X : R⟦X⟧) ^ 4 *
          expand (3 * 4) (mul_ne_zero (NeZero.ne 3) (NeZero.ne 4)) (PowerSeries.dissect 3 1 g) =
        X * (X ^ 3 * expand 3 (NeZero.ne 3) (expand 4 (NeZero.ne 4)
          (PowerSeries.dissect 3 1 g))) by
        rw [expand_comp_expand' (NeZero.ne 3) (NeZero.ne 4)]; ring,
      ← pow_one (X : R⟦X⟧), PowerSeries.dissect_X_pow_mul, pow_one,
      ← PowerSeries.expand_X 3 (NeZero.ne 3), ← map_mul,
      PowerSeries.dissect_expand_zero (NeZero.ne 3)]
  have h12_2 : PowerSeries.dissect 3 1
      (((X : R⟦X⟧) ^ 4) ^ 2 *
        expand (3 * 4) (mul_ne_zero (NeZero.ne 3) (NeZero.ne 4)) (PowerSeries.dissect 3 2 g)) =
          0 := by
    rw [show ((X : R⟦X⟧) ^ 4) ^ 2 *
          expand (3 * 4) (mul_ne_zero (NeZero.ne 3) (NeZero.ne 4)) (PowerSeries.dissect 3 2 g) =
        X ^ 2 * expand 3 (NeZero.ne 3) (X ^ 2 * expand 4 (NeZero.ne 4)
          (PowerSeries.dissect 3 2 g)) by
        rw [map_mul, map_pow, PowerSeries.expand_X,
          expand_comp_expand' (NeZero.ne 3) (NeZero.ne 4)]; ring,
      PowerSeries.dissect_mul_expand (NeZero.ne 3) (by decide),
      show PowerSeries.dissect 3 1 ((X : R⟦X⟧) ^ 2) = 0 by
        ext n; rw [PowerSeries.coeff_dissect, map_zero, PowerSeries.coeff_X_pow]
        split_ifs with h <;> first | rfl | omega,
      zero_mul]
  rw [PowerSeries.dissect_add, PowerSeries.dissect_add, h12_0, h12_1, h12_2, zero_add, add_zero]

private lemma zmod_four_two_mul_odd_eq_two {p : ℕ} (hp : p % 2 = 1) (δ : ℕ) :
    (2 : ZMod 4) * ((p : ZMod 4) ^ δ * (-1 : ZMod 4) ^ (δ * ((p - 1) / 2))) = 2 := by
  obtain ⟨k, hk⟩ := Nat.odd_iff.mpr hp
  have hodd : Odd ((p : ℤ) ^ δ * (-1 : ℤ) ^ (δ * ((p - 1) / 2))) := by
    refine Odd.mul (Odd.pow ⟨k, ?_⟩) (Odd.pow (by decide : Odd (-1 : ℤ)))
    exact_mod_cast hk
  obtain ⟨m, hm⟩ := hodd
  have hcast :
      (p : ZMod 4) ^ δ * (-1 : ZMod 4) ^ (δ * ((p - 1) / 2)) = 2 * (m : ZMod 4) + 1 := by
    have hc := congrArg (Int.cast : ℤ → ZMod 4) hm
    push_cast at hc
    exact hc
  rw [hcast, show (2 : ZMod 4) * (2 * (m : ZMod 4) + 1) =
    (4 : ZMod 4) * (m : ZMod 4) + 2 by ring, show (4 : ZMod 4) = 0 by decide]
  ring

private lemma coeff_expand_eq_zero_of_not_dvd {R : Type*} [CommRing R] {k m : ℕ} (hk : k ≠ 0)
    (hnot : ¬ k ∣ m) (f : R⟦X⟧) : (expand k hk f).coeff m = 0 :=
  PowerSeries.coeff_expand_of_not_dvd k hk f hnot

/-! ### Section 5 (Part 1): Modulo-$4$ Prime-Power Infinite Family -/

/-- Modulo-$4$ odd-part $2$-dissection
$\sum_{n \ge 0} \overline{OPT}(2n + 1) X^n = 2 f_4^3$ in `(ZMod 4)⟦X⟧`. -/
theorem oddOverpartitionTripleSeries_zmod_four_dissect_two_one_cube :
    PowerSeries.dissect 2 1 (oddOverpartitionTripleSeries (ZMod 4)) =
      2 * expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 3 := by
  rw [oddOverpartitionTripleSeries_zmod_four_dissect_two_one]
  calc 2 * expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) ^ 6
      = (2 * expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) ^ 2) *
          expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) ^ 4 := by ring
    _ = (2 * expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4))) *
          expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 2 := by
          rw [zmod_four_two_mul_f_sq (NeZero.ne 2), zmod_four_f_pow_four (NeZero.ne 2)]
    _ = 2 * expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 3 := by ring

/-- Modulo-$4$ $(18, 9)$-dissection
$\sum_{n \ge 0} \overline{OPT}(18n + 9) X^n = 2 f_4^3$ in `(ZMod 4)⟦X⟧`. -/
theorem oddOverpartitionTripleSeries_zmod_four_dissect_eighteen_nine :
    PowerSeries.dissect 18 9 (oddOverpartitionTripleSeries (ZMod 4)) =
      2 * expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 3 := by
  have h63 : PowerSeries.dissect 6 3 (oddOverpartitionTripleSeries (ZMod 4)) =
      2 * X * expand 3 (NeZero.ne 3) (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 3) := by
    rw [dissect_factor 2 1 3 1 rfl rfl,
      oddOverpartitionTripleSeries_zmod_four_dissect_two_one_cube,
      show (2 : (ZMod 4)⟦X⟧) * expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 3 =
        PowerSeries.C (2 : ZMod 4) * expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4) ^ 3) by
        rw [map_ofNat, map_pow],
      PowerSeries.dissect_C_mul, dissect_three_one_expand_four,
      (PowerSeries.dissect_three_pentagonalSeries_cube (ZMod 4)).2.1]
    have hm3 : (-3 : (ZMod 4)⟦X⟧) = 1 := by
      rw [show (-3 : (ZMod 4)⟦X⟧) = ((-3 : ℤ) : (ZMod 4)⟦X⟧) by norm_num,
        ← map_intCast (PowerSeries.C : ZMod 4 →+* (ZMod 4)⟦X⟧),
        show ((-3 : ℤ) : ZMod 4) = 1 by decide, map_one]
    rw [hm3, one_mul, map_ofNat, map_pow, map_pow, expand_comp_expand' (NeZero.ne 4) (NeZero.ne 3),
      expand_comp_expand' (NeZero.ne 3) (NeZero.ne 4),
      expand_congr_arg (mul_ne_zero (NeZero.ne 3) (NeZero.ne 4))
        (mul_ne_zero (NeZero.ne 4) (NeZero.ne 3)) (by decide)]
    ring
  rw [dissect_factor 6 3 3 1 rfl rfl, h63,
    show 2 * (X : (ZMod 4)⟦X⟧) *
        expand 3 (NeZero.ne 3) (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 3) =
      PowerSeries.C (2 : ZMod 4) *
        ((X : (ZMod 4)⟦X⟧) ^ 1 *
          expand 3 (NeZero.ne 3) (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 3)) by
      rw [map_ofNat, pow_one]; ring,
    PowerSeries.dissect_C_mul, PowerSeries.dissect_X_pow_mul,
    PowerSeries.dissect_expand_zero (NeZero.ne 3), map_ofNat]

/-- Modulo-$4$ $(2 \cdot 3^{2\alpha}, 3^{2\alpha})$-dissection
$\sum_{n \ge 0} \overline{OPT}(2 \cdot 3^{2\alpha} n + 3^{2\alpha}) X^n = 2 f_4^3$ in
`(ZMod 4)⟦X⟧` for all $\alpha \in \mathbb{N}$. -/
theorem oddOverpartitionTripleSeries_zmod_four_dissect_three_pow (α : ℕ) :
    PowerSeries.dissect (2 * 3 ^ (2 * α)) (3 ^ (2 * α)) (oddOverpartitionTripleSeries (ZMod 4)) =
      2 * expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 3 := by
  induction α with
  | zero =>
    simpa only [mul_zero, pow_zero, mul_one] using
      oddOverpartitionTripleSeries_zmod_four_dissect_two_one_cube
  | succ α ih =>
    have hK : 2 * 3 ^ (2 * (α + 1)) = (2 * 3 ^ (2 * α)) * 9 := by ring
    have hN : 3 ^ (2 * (α + 1)) = (2 * 3 ^ (2 * α)) * 4 + 3 ^ (2 * α) := by ring
    calc PowerSeries.dissect (2 * 3 ^ (2 * (α + 1))) (3 ^ (2 * (α + 1)))
          (oddOverpartitionTripleSeries (ZMod 4))
        = PowerSeries.dissect 9 4
            (PowerSeries.dissect (2 * 3 ^ (2 * α)) (3 ^ (2 * α))
              (oddOverpartitionTripleSeries (ZMod 4))) :=
          dissect_factor (2 * 3 ^ (2 * α)) (3 ^ (2 * α)) 9 4 hK hN _
      _ = PowerSeries.dissect 9 4
            (2 * expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 3) := by rw [ih]
      _ = PowerSeries.dissect 9 4
            (PowerSeries.dissect 2 1 (oddOverpartitionTripleSeries (ZMod 4))) := by
          rw [oddOverpartitionTripleSeries_zmod_four_dissect_two_one_cube]
      _ = PowerSeries.dissect 18 9 (oddOverpartitionTripleSeries (ZMod 4)) :=
          (dissect_factor 2 1 9 4 rfl rfl _).symm
      _ = 2 * expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 3 :=
          oddOverpartitionTripleSeries_zmod_four_dissect_eighteen_nine

/-- Modulo-$4$ prime-power even-exponent dissection (`\eqref{infmod4}`): for any prime $p \ge 3$ and
$\alpha, \delta \in \mathbb{N}$,
$\sum_{n \ge 0} \overline{OPT}(2 \cdot 3^{2\alpha} p^{2\delta} n + 3^{2\alpha} p^{2\delta}) X^n =
2 p^\delta (-1)^{\delta (p - 1)/2} f_4^3$ in `(ZMod 4)⟦X⟧`. -/
theorem oddOverpartitionTripleSeries_zmod_four_dissect_prime_even_pow {p : ℕ} (hp : p.Prime)
    (hp3 : 3 ≤ p) (α δ : ℕ) :
    PowerSeries.dissect (2 * 3 ^ (2 * α) * p ^ (2 * δ)) (3 ^ (2 * α) * p ^ (2 * δ))
        (oddOverpartitionTripleSeries (ZMod 4)) =
      (2 * (p : ZMod 4) ^ δ * (-1 : ZMod 4) ^ (δ * ((p - 1) / 2))) •
        expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 3 := by
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hscale : ∀ d : ℕ,
      (2 * (p : ZMod 4) ^ d * (-1 : ZMod 4) ^ (d * ((p - 1) / 2))) •
        expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 3 =
      2 * expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 3 := by
    intro d
    rw [mul_assoc, zmod_four_two_mul_odd_eq_two hp_odd d, Algebra.smul_def, map_ofNat]
  rw [hscale δ]
  induction δ with
  | zero =>
    simpa only [mul_zero, pow_zero, mul_one] using
      oddOverpartitionTripleSeries_zmod_four_dissect_three_pow α
  | succ δ ih =>
    have h8 : 8 ∣ p ^ 2 - 1 := PowerSeries.eight_dvd_sq_sub_one_of_odd hp_odd
    have h2 : 2 * ((p ^ 2 - 1) / 2) = p ^ 2 - 1 :=
      Nat.mul_div_cancel' (dvd_trans (by decide : 2 ∣ 8) h8)
    have h1 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
    have hK1 : 2 * 3 ^ (2 * α) * p ^ (2 * δ + 1) =
        (2 * 3 ^ (2 * α) * p ^ (2 * δ)) * p := by ring
    have hN1 : 3 ^ (2 * α) * p ^ (2 * (δ + 1)) =
        (2 * 3 ^ (2 * α) * p ^ (2 * δ)) * ((p ^ 2 - 1) / 2) + 3 ^ (2 * α) * p ^ (2 * δ) := by
      symm
      calc (2 * 3 ^ (2 * α) * p ^ (2 * δ)) * ((p ^ 2 - 1) / 2) + 3 ^ (2 * α) * p ^ (2 * δ)
          = 3 ^ (2 * α) * p ^ (2 * δ) * (2 * ((p ^ 2 - 1) / 2) + 1) := by ring
        _ = 3 ^ (2 * α) * p ^ (2 * δ) * (p ^ 2 - 1 + 1) := by rw [h2]
        _ = 3 ^ (2 * α) * p ^ (2 * δ) * p ^ 2 := by rw [Nat.sub_add_cancel h1]
        _ = 3 ^ (2 * α) * p ^ (2 * (δ + 1)) := by ring
    have hcop4 : Nat.Coprime 4 p := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hp_odd)).pow_left 2
    have hshift : 4 * ((p ^ 2 - 1) / 8) = (p ^ 2 - 1) / 2 := by
      have h8c := Nat.mul_div_cancel' h8
      omega
    have hodd_step : PowerSeries.dissect (2 * 3 ^ (2 * α) * p ^ (2 * δ + 1))
        (3 ^ (2 * α) * p ^ (2 * (δ + 1))) (oddOverpartitionTripleSeries (ZMod 4)) =
        2 * expand (4 * p) (mul_ne_zero (NeZero.ne 4) hp.ne_zero)
          (pentagonalSeries (ZMod 4)) ^ 3 := by
      rw [dissect_factor (2 * 3 ^ (2 * α) * p ^ (2 * δ)) (3 ^ (2 * α) * p ^ (2 * δ))
            p ((p ^ 2 - 1) / 2) hK1 hN1, ih,
        show (2 : (ZMod 4)⟦X⟧) * expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 3 =
          (2 : ZMod 4) • expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4) ^ 3) by
          rw [Algebra.smul_def, map_ofNat, map_pow],
        PowerSeries.dissect_smul, ← hshift,
        PowerSeries.dissect_ahmedBaruah_expand_pentagonalSeries_cube hp hp3 (NeZero.ne 4) hcop4
          (ZMod 4),
        smul_smul,
        show (2 : ZMod 4) * ((p : ZMod 4) * (-1 : ZMod 4) ^ ((p - 1) / 2)) = 2 by
          simpa only [pow_one, one_mul] using zmod_four_two_mul_odd_eq_two hp_odd 1,
        Algebra.smul_def, map_ofNat, map_pow]
    have hK2 : 2 * 3 ^ (2 * α) * p ^ (2 * (δ + 1)) =
        (2 * 3 ^ (2 * α) * p ^ (2 * δ + 1)) * p := by ring
    have hN2 : 3 ^ (2 * α) * p ^ (2 * (δ + 1)) =
        (2 * 3 ^ (2 * α) * p ^ (2 * δ + 1)) * 0 + 3 ^ (2 * α) * p ^ (2 * (δ + 1)) := by ring
    rw [dissect_factor (2 * 3 ^ (2 * α) * p ^ (2 * δ + 1)) (3 ^ (2 * α) * p ^ (2 * (δ + 1)))
          p 0 hK2 hN2, hodd_step,
      show (2 : (ZMod 4)⟦X⟧) *
          expand (4 * p) (mul_ne_zero (NeZero.ne 4) hp.ne_zero) (pentagonalSeries (ZMod 4)) ^ 3 =
        PowerSeries.C (2 : ZMod 4) *
          expand p hp.ne_zero (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 3) by
        rw [map_ofNat, map_pow, expand_comp_expand' hp.ne_zero (NeZero.ne 4)],
      PowerSeries.dissect_C_mul, PowerSeries.dissect_expand_zero hp.ne_zero, map_ofNat]

/-- Modulo-$4$ prime-power odd-exponent dissection (`\eqref{inffammod4}`): for any prime $p \ge 3$
and $\alpha, \delta \in \mathbb{N}$,
$\sum_{n \ge 0} \overline{OPT}(2 \cdot 3^{2\alpha} p^{2\delta + 1} n +
3^{2\alpha} p^{2(\delta + 1)}) X^n = 2 p^{\delta + 1} (-1)^{(\delta + 1)(p - 1)/2} f_{4p}^3$ in
`(ZMod 4)⟦X⟧`. -/
theorem oddOverpartitionTripleSeries_zmod_four_dissect_prime_odd_pow {p : ℕ} (hp : p.Prime)
    (hp3 : 3 ≤ p) (α δ : ℕ) :
    PowerSeries.dissect (2 * 3 ^ (2 * α) * p ^ (2 * δ + 1)) (3 ^ (2 * α) * p ^ (2 * (δ + 1)))
        (oddOverpartitionTripleSeries (ZMod 4)) =
      (2 * (p : ZMod 4) ^ (δ + 1) * (-1 : ZMod 4) ^ ((δ + 1) * ((p - 1) / 2))) •
        expand (4 * p) (mul_ne_zero (NeZero.ne 4) hp.ne_zero)
          (pentagonalSeries (ZMod 4)) ^ 3 := by
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h8 : 8 ∣ p ^ 2 - 1 := PowerSeries.eight_dvd_sq_sub_one_of_odd hp_odd
  have h2 : 2 * ((p ^ 2 - 1) / 2) = p ^ 2 - 1 :=
    Nat.mul_div_cancel' (dvd_trans (by decide : 2 ∣ 8) h8)
  have h1 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
  have hK1 : 2 * 3 ^ (2 * α) * p ^ (2 * δ + 1) =
      (2 * 3 ^ (2 * α) * p ^ (2 * δ)) * p := by ring
  have hN1 : 3 ^ (2 * α) * p ^ (2 * (δ + 1)) =
      (2 * 3 ^ (2 * α) * p ^ (2 * δ)) * ((p ^ 2 - 1) / 2) + 3 ^ (2 * α) * p ^ (2 * δ) := by
    symm
    calc (2 * 3 ^ (2 * α) * p ^ (2 * δ)) * ((p ^ 2 - 1) / 2) + 3 ^ (2 * α) * p ^ (2 * δ)
        = 3 ^ (2 * α) * p ^ (2 * δ) * (2 * ((p ^ 2 - 1) / 2) + 1) := by ring
      _ = 3 ^ (2 * α) * p ^ (2 * δ) * (p ^ 2 - 1 + 1) := by rw [h2]
      _ = 3 ^ (2 * α) * p ^ (2 * δ) * p ^ 2 := by rw [Nat.sub_add_cancel h1]
      _ = 3 ^ (2 * α) * p ^ (2 * (δ + 1)) := by ring
  have hcop4 : Nat.Coprime 4 p := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hp_odd)).pow_left 2
  have hshift : 4 * ((p ^ 2 - 1) / 8) = (p ^ 2 - 1) / 2 := by
    have h8c := Nat.mul_div_cancel' h8
    omega
  rw [dissect_factor (2 * 3 ^ (2 * α) * p ^ (2 * δ)) (3 ^ (2 * α) * p ^ (2 * δ))
        p ((p ^ 2 - 1) / 2) hK1 hN1,
    oddOverpartitionTripleSeries_zmod_four_dissect_prime_even_pow hp hp3 α δ,
    PowerSeries.dissect_smul,
    show expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 3 =
      expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4) ^ 3) by rw [map_pow],
    ← hshift,
    PowerSeries.dissect_ahmedBaruah_expand_pentagonalSeries_cube hp hp3 (NeZero.ne 4) hcop4
      (ZMod 4),
    smul_smul,
    show (2 * (p : ZMod 4) ^ δ * (-1 : ZMod 4) ^ (δ * ((p - 1) / 2))) *
        ((p : ZMod 4) * (-1 : ZMod 4) ^ ((p - 1) / 2)) =
      2 * (p : ZMod 4) ^ (δ + 1) * (-1 : ZMod 4) ^ ((δ + 1) * ((p - 1) / 2)) by
      rw [pow_succ, add_mul, one_mul, pow_add]; ring,
    map_pow]

/-- **Theorem `\label{thm:4}` (Part 1)**: for every prime $p \ge 3$,
integers $n, \alpha, \delta \ge 0$, and $t \in \{1, \dots, p - 1\}$,
$\overline{OPT}(2 \cdot 3^{2\alpha} \cdot p^{2\delta + 1}(pn + t) +
3^{2\alpha} \cdot p^{2(\delta + 1)}) \equiv 0 \pmod{4}$. -/
theorem oddOverpartitionTripleCount_prime_inffam_mod_four {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (n α δ t : ℕ) (ht1 : 1 ≤ t) (htp : t ≤ p - 1) :
    oddOverpartitionTripleCount
      (2 * 3 ^ (2 * α) * p ^ (2 * δ + 1) * (p * n + t) + 3 ^ (2 * α) * p ^ (2 * (δ + 1))) ≡
      0 [MOD 4] := by
  have hc := congrArg (PowerSeries.coeff (p * n + t))
    (oddOverpartitionTripleSeries_zmod_four_dissect_prime_odd_pow hp hp3 α δ)
  rw [PowerSeries.coeff_dissect, coeff_oddOverpartitionTripleSeries, PowerSeries.coeff_smul,
    show expand (4 * p) (mul_ne_zero (NeZero.ne 4) hp.ne_zero) (pentagonalSeries (ZMod 4)) ^ 3 =
      expand (4 * p) (mul_ne_zero (NeZero.ne 4) hp.ne_zero) (pentagonalSeries (ZMod 4) ^ 3) by
      rw [map_pow]] at hc
  have hnot : ¬ (4 * p) ∣ (p * n + t) := by
    intro hdvd
    have hpdvd : p ∣ (p * n + t) := dvd_trans (dvd_mul_left p 4) hdvd
    have htdvd : p ∣ t := (Nat.dvd_add_right (dvd_mul_right p n)).mp hpdvd
    have hle := Nat.le_of_dvd (by omega) htdvd
    omega
  rw [coeff_expand_eq_zero_of_not_dvd (mul_ne_zero (NeZero.ne 4) hp.ne_zero) hnot,
    smul_zero] at hc
  exact Nat.modEq_zero_iff_dvd.mpr ((ZMod.natCast_eq_zero_iff _ _).mp hc)

/-! ### Section 5 (Part 2): Modulo-$8$ Prime-Power Infinite Family -/

/-- Modulo-$8$ $(8, 1)$-dissection
$\sum_{n \ge 0} \overline{OPT}(8n + 1) X^n = 6 f_1 f_2$ in `(ZMod 8)⟦X⟧` (`\eqref{cong8n+18}`). -/
theorem oddOverpartitionTripleSeries_zmod_eight_dissect_eight_one :
    PowerSeries.dissect 8 1 (oddOverpartitionTripleSeries (ZMod 8)) =
      6 * pentagonalSeries (ZMod 8) *
        expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) := by
  rw [dissect_factor 4 1 2 0 rfl rfl, oddOverpartitionTripleSeries_zmod_eight_dissect_four_one,
    PowerSeries.dissect_add]
  have h1 : 2 * expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8)) ^ 7 *
        Ring.inverse (pentagonalSeries (ZMod 8)) ^ 4 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8))) *
        Ring.inverse (expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 8))) ^ 2 =
      expand 2 (NeZero.ne 2)
        (2 * fPow (ZMod 8) 2 ^ 7 * fInv (ZMod 8) 1 * fInv (ZMod 8) 4 ^ 2) *
        Ring.inverse (pentagonalSeries (ZMod 8)) ^ 4 := by
    simp only [pentagonalSeries_eq, expand_fPow_one, fInv_def]
    simp only [map_mul, map_pow, map_ofNat, expand_two_fPow_two, expand_two_fInv_one,
      expand_two_fInv_four]
    ring
  have h2 : 4 * expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) *
        expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8)) =
      expand 2 (NeZero.ne 2) (4 * fPow (ZMod 8) 1 * fPow (ZMod 8) 2) := by
    simp only [pentagonalSeries_eq, expand_fPow_one, map_mul, map_ofNat,
      expand_two_fPow_two]
  rw [h1, h2, PowerSeries.dissect_expand_mul (NeZero.ne 2) (by decide),
    PowerSeries.dissect_expand_zero (NeZero.ne 2),
    (PowerSeries.dissect_two_inv_pentagonalSeries_pow_four (ZMod 8)).1]
  simp only [pentagonalSeries_eq, expand_fPow_one, fInv_def]
  refine eq_of_mul_fPow_eq (R := ZMod 8) 1 15 ?_
  refine eq_of_mul_fPow_eq (R := ZMod 8) 4 6 ?_
  have hcL : ((2 * fPow (ZMod 8) 2 ^ 7 * fInv (ZMod 8) 1 * fInv (ZMod 8) 4 ^ 2) *
        (fPow (ZMod 8) 2 ^ 14 * fInv (ZMod 8) 1 ^ 14 * fInv (ZMod 8) 4 ^ 4) +
      4 * fPow (ZMod 8) 1 * fPow (ZMod 8) 2) *
      fPow (ZMod 8) 1 ^ 15 * fPow (ZMod 8) 4 ^ 6 =
      (2 * fPow (ZMod 8) 2 ^ 12) * fPow (ZMod 8) 2 ^ 9 +
      4 * fPow (ZMod 8) 1 ^ 16 * fPow (ZMod 8) 2 * fPow (ZMod 8) 4 ^ 6 := by
    calc _ = 2 * fPow (ZMod 8) 2 ^ 21 *
              (fPow (ZMod 8) 1 * fInv (ZMod 8) 1) ^ 15 *
              (fPow (ZMod 8) 4 * fInv (ZMod 8) 4) ^ 6 +
            4 * fPow (ZMod 8) 1 ^ 16 * fPow (ZMod 8) 2 * fPow (ZMod 8) 4 ^ 6 := by ring
      _ = (2 * fPow (ZMod 8) 2 ^ 12) * fPow (ZMod 8) 2 ^ 9 +
            4 * fPow (ZMod 8) 1 ^ 16 * fPow (ZMod 8) 2 * fPow (ZMod 8) 4 ^ 6 := by
            rw [fPow_mul_fInv, fPow_mul_fInv]; ring
  have h2_12 : 2 * fPow (ZMod 8) 2 ^ 12 = 2 * fPow (ZMod 8) 4 ^ 6 := by
    simp only [fPow]
    calc 2 * expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 12
        = (2 * expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 4) *
            expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 8 := by ring
      _ = (2 * expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8)) ^ 2) *
            expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8)) ^ 4 := by
            rw [zmod_eight_two_mul_f_pow_four (NeZero.ne 2),
              zmod_eight_f_pow_eight (NeZero.ne 2)]
      _ = 2 * expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8)) ^ 6 := by ring
  have h1_16 : fPow (ZMod 8) 1 ^ 16 = fPow (ZMod 8) 2 ^ 8 := by
    simp only [fPow]
    calc expand 1 (NeZero.ne 1) (pentagonalSeries (ZMod 8)) ^ 16
        = (expand 1 (NeZero.ne 1) (pentagonalSeries (ZMod 8)) ^ 8) ^ 2 := by ring
      _ = (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 4) ^ 2 := by
            rw [zmod_eight_f_pow_eight (NeZero.ne 1)]
      _ = expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 8 := by ring
  rw [hcL, h2_12, h1_16]
  calc (2 * fPow (ZMod 8) 4 ^ 6) * fPow (ZMod 8) 2 ^ 9 +
        4 * fPow (ZMod 8) 2 ^ 8 * fPow (ZMod 8) 2 * fPow (ZMod 8) 4 ^ 6
      = 6 * fPow (ZMod 8) 2 ^ 8 * fPow (ZMod 8) 2 * fPow (ZMod 8) 4 ^ 6 := by ring
    _ = 6 * fPow (ZMod 8) 1 ^ 16 * fPow (ZMod 8) 2 * fPow (ZMod 8) 4 ^ 6 := by rw [← h1_16]
    _ = 6 * fPow (ZMod 8) 1 * fPow (ZMod 8) 2 * fPow (ZMod 8) 1 ^ 15 *
          fPow (ZMod 8) 4 ^ 6 := by ring

/-- Modulo-$8$ $(72, 9)$-dissection
$\sum_{n \ge 0} \overline{OPT}(72n + 9) X^n = -6 f_1 f_2$ in `(ZMod 8)⟦X⟧` (`\eqref{1}`). -/
theorem oddOverpartitionTripleSeries_zmod_eight_dissect_seventytwo_nine :
    PowerSeries.dissect 72 9 (oddOverpartitionTripleSeries (ZMod 8)) =
      -6 * pentagonalSeries (ZMod 8) *
        expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) := by
  have h24_9 : PowerSeries.dissect 24 9 (oddOverpartitionTripleSeries (ZMod 8)) =
      -6 * expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) := by
    rw [dissect_factor 8 1 3 1 rfl rfl,
      oddOverpartitionTripleSeries_zmod_eight_dissect_eight_one,
      show 6 * pentagonalSeries (ZMod 8) *
          expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) =
        PowerSeries.C (6 : ZMod 8) *
          (pentagonalSeries (ZMod 8) * expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8))) by
        rw [map_ofNat]; ring,
      PowerSeries.dissect_C_mul,
      (PowerSeries.dissect_three_pentagonalSeries_mul_expand_two (ZMod 8)).2.1,
      map_ofNat]
    ring
  rw [dissect_factor 24 9 3 0 rfl rfl, h24_9,
    show -6 * expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) =
      PowerSeries.C (-6 : ZMod 8) *
        expand 3 (NeZero.ne 3)
          (pentagonalSeries (ZMod 8) * expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8))) by
      rw [map_neg, map_ofNat, map_mul, expand_comp_expand' (NeZero.ne 3) (NeZero.ne 2),
        expand_congr_arg (mul_ne_zero (NeZero.ne 2) (NeZero.ne 3)) (NeZero.ne 6) (by decide)]
      ring,
    PowerSeries.dissect_C_mul, PowerSeries.dissect_expand_zero (NeZero.ne 3),
    map_neg, map_ofNat]
  ring

/-- Modulo-$8$ $(8 \cdot 3^{2\alpha}, 3^{2\alpha})$-dissection
$\sum_{n \ge 0} \overline{OPT}(8 \cdot 3^{2\alpha} n + 3^{2\alpha}) X^n =
(-1)^\alpha \cdot 6 f_1 f_2$ in `(ZMod 8)⟦X⟧` for all $\alpha \in \mathbb{N}$
(`\eqref{induction1mod8}`). -/
theorem oddOverpartitionTripleSeries_zmod_eight_dissect_three_pow (α : ℕ) :
    PowerSeries.dissect (8 * 3 ^ (2 * α)) (3 ^ (2 * α)) (oddOverpartitionTripleSeries (ZMod 8)) =
      (-1 : (ZMod 8)⟦X⟧) ^ α *
        (6 * pentagonalSeries (ZMod 8) *
          expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8))) := by
  induction α with
  | zero =>
    simpa only [mul_zero, pow_zero, mul_one, one_mul] using
      oddOverpartitionTripleSeries_zmod_eight_dissect_eight_one
  | succ α ih =>
    have hK : 8 * 3 ^ (2 * (α + 1)) = (8 * 3 ^ (2 * α)) * 9 := by ring
    have hN : 3 ^ (2 * (α + 1)) = (8 * 3 ^ (2 * α)) * 1 + 3 ^ (2 * α) := by ring
    calc PowerSeries.dissect (8 * 3 ^ (2 * (α + 1))) (3 ^ (2 * (α + 1)))
          (oddOverpartitionTripleSeries (ZMod 8))
        = PowerSeries.dissect 9 1
            (PowerSeries.dissect (8 * 3 ^ (2 * α)) (3 ^ (2 * α))
              (oddOverpartitionTripleSeries (ZMod 8))) :=
          dissect_factor (8 * 3 ^ (2 * α)) (3 ^ (2 * α)) 9 1 hK hN _
      _ = PowerSeries.dissect 9 1
            ((-1 : (ZMod 8)⟦X⟧) ^ α *
              (6 * pentagonalSeries (ZMod 8) *
                expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)))) := by rw [ih]
      _ = PowerSeries.dissect 9 1
            (PowerSeries.C ((-1 : ZMod 8) ^ α) *
              (6 * pentagonalSeries (ZMod 8) *
                expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)))) := by
          rw [map_pow, map_neg, map_one]
      _ = PowerSeries.C ((-1 : ZMod 8) ^ α) *
            PowerSeries.dissect 9 1
              (6 * pentagonalSeries (ZMod 8) *
                expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8))) :=
          PowerSeries.dissect_C_mul 9 1 ((-1 : ZMod 8) ^ α) _
      _ = PowerSeries.C ((-1 : ZMod 8) ^ α) *
            PowerSeries.dissect 9 1
              (PowerSeries.dissect 8 1 (oddOverpartitionTripleSeries (ZMod 8))) := by
          rw [oddOverpartitionTripleSeries_zmod_eight_dissect_eight_one]
      _ = PowerSeries.C ((-1 : ZMod 8) ^ α) *
            PowerSeries.dissect 72 9 (oddOverpartitionTripleSeries (ZMod 8)) := by
          rw [← dissect_factor 8 1 9 1 rfl rfl]
      _ = (-1 : (ZMod 8)⟦X⟧) ^ (α + 1) *
            (6 * pentagonalSeries (ZMod 8) *
              expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8))) := by
          rw [oddOverpartitionTripleSeries_zmod_eight_dissect_seventytwo_nine,
            map_pow, map_neg, map_one, pow_succ]
          ring

/-- Modulo-$8$ prime-power even-exponent dissection (`\eqref{induction}`): for any prime $p > 3$
such that $-2$ is not a square in `ZMod p` and all $\alpha, \delta \in \mathbb{N}$,
$\sum_{n \ge 0} \overline{OPT}(8 \cdot 3^{2\alpha} p^{2\delta} n + 3^{2\alpha} p^{2\delta}) X^n =
(-1)^\alpha \cdot 6 f_1 f_2$ in `(ZMod 8)⟦X⟧`. -/
theorem oddOverpartitionTripleSeries_zmod_eight_dissect_prime_even_pow {p : ℕ} (hp : p.Prime)
    (hp3 : 3 < p) (hnsq : ¬ IsSquare ((-2 : ℤ) : ZMod p)) (α δ : ℕ) :
    PowerSeries.dissect (8 * 3 ^ (2 * α) * p ^ (2 * δ)) (3 ^ (2 * α) * p ^ (2 * δ))
        (oddOverpartitionTripleSeries (ZMod 8)) =
      (-1 : (ZMod 8)⟦X⟧) ^ α *
        (6 * pentagonalSeries (ZMod 8) *
          expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8))) := by
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  induction δ with
  | zero =>
    simpa only [mul_zero, pow_zero, mul_one] using
      oddOverpartitionTripleSeries_zmod_eight_dissect_three_pow α
  | succ δ ih =>
    have h8 : 8 ∣ p ^ 2 - 1 := PowerSeries.eight_dvd_sq_sub_one_of_odd hp_odd
    have h8c : 8 * ((p ^ 2 - 1) / 8) = p ^ 2 - 1 := Nat.mul_div_cancel' h8
    have h1 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
    have hK1 : 8 * 3 ^ (2 * α) * p ^ (2 * δ + 1) =
        (8 * 3 ^ (2 * α) * p ^ (2 * δ)) * p := by ring
    have hN1 : 3 ^ (2 * α) * p ^ (2 * (δ + 1)) =
        (8 * 3 ^ (2 * α) * p ^ (2 * δ)) * ((p ^ 2 - 1) / 8) + 3 ^ (2 * α) * p ^ (2 * δ) := by
      symm
      calc (8 * 3 ^ (2 * α) * p ^ (2 * δ)) * ((p ^ 2 - 1) / 8) + 3 ^ (2 * α) * p ^ (2 * δ)
          = 3 ^ (2 * α) * p ^ (2 * δ) * (8 * ((p ^ 2 - 1) / 8) + 1) := by ring
        _ = 3 ^ (2 * α) * p ^ (2 * δ) * (p ^ 2 - 1 + 1) := by rw [h8c]
        _ = 3 ^ (2 * α) * p ^ (2 * δ) * p ^ 2 := by rw [Nat.sub_add_cancel h1]
        _ = 3 ^ (2 * α) * p ^ (2 * (δ + 1)) := by ring
    have hodd_step : PowerSeries.dissect (8 * 3 ^ (2 * α) * p ^ (2 * δ + 1))
        (3 ^ (2 * α) * p ^ (2 * (δ + 1))) (oddOverpartitionTripleSeries (ZMod 8)) =
        (-1 : (ZMod 8)⟦X⟧) ^ α *
          (6 * expand p hp.ne_zero (pentagonalSeries (ZMod 8)) *
            expand (2 * p) (mul_ne_zero (NeZero.ne 2) hp.ne_zero)
              (pentagonalSeries (ZMod 8))) := by
      rw [dissect_factor (8 * 3 ^ (2 * α) * p ^ (2 * δ)) (3 ^ (2 * α) * p ^ (2 * δ))
            p ((p ^ 2 - 1) / 8) hK1 hN1, ih,
        show (-1 : (ZMod 8)⟦X⟧) ^ α *
            (6 * pentagonalSeries (ZMod 8) *
              expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8))) =
          PowerSeries.C ((-1 : ZMod 8) ^ α * 6) *
            (pentagonalSeries (ZMod 8) * expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8))) by
          rw [map_mul, map_pow, map_neg, map_one, map_ofNat]; ring,
        PowerSeries.dissect_C_mul,
        PowerSeries.dissect_cuiGu_pentagonalSeries_mul_expand_two hp hp3 hnsq (ZMod 8),
        map_mul, map_pow, map_neg, map_one, map_ofNat]
      ring
    have hK2 : 8 * 3 ^ (2 * α) * p ^ (2 * (δ + 1)) =
        (8 * 3 ^ (2 * α) * p ^ (2 * δ + 1)) * p := by ring
    have hN2 : 3 ^ (2 * α) * p ^ (2 * (δ + 1)) =
        (8 * 3 ^ (2 * α) * p ^ (2 * δ + 1)) * 0 + 3 ^ (2 * α) * p ^ (2 * (δ + 1)) := by ring
    rw [dissect_factor (8 * 3 ^ (2 * α) * p ^ (2 * δ + 1)) (3 ^ (2 * α) * p ^ (2 * (δ + 1)))
          p 0 hK2 hN2, hodd_step,
      show (-1 : (ZMod 8)⟦X⟧) ^ α *
          (6 * expand p hp.ne_zero (pentagonalSeries (ZMod 8)) *
            expand (2 * p) (mul_ne_zero (NeZero.ne 2) hp.ne_zero)
              (pentagonalSeries (ZMod 8))) =
        PowerSeries.C ((-1 : ZMod 8) ^ α * 6) *
          expand p hp.ne_zero
            (pentagonalSeries (ZMod 8) * expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8))) by
        rw [map_mul, map_pow, map_neg, map_one, map_ofNat, map_mul,
          expand_comp_expand' hp.ne_zero (NeZero.ne 2)]
        ring,
      PowerSeries.dissect_C_mul, PowerSeries.dissect_expand_zero hp.ne_zero,
      map_mul, map_pow, map_neg, map_one, map_ofNat]
    ring

/-- Modulo-$8$ prime-power odd-exponent dissection (`\eqref{cong-infmod8}`): for any prime $p > 3$
such that $-2$ is not a square in `ZMod p` and all $\alpha, \delta \in \mathbb{N}$,
$\sum_{n \ge 0} \overline{OPT}(8 \cdot 3^{2\alpha} p^{2\delta + 1} n +
3^{2\alpha} p^{2(\delta + 1)}) X^n = (-1)^\alpha \cdot 6 f_p f_{2p}$ in `(ZMod 8)⟦X⟧`. -/
theorem oddOverpartitionTripleSeries_zmod_eight_dissect_prime_odd_pow {p : ℕ} (hp : p.Prime)
    (hp3 : 3 < p) (hnsq : ¬ IsSquare ((-2 : ℤ) : ZMod p)) (α δ : ℕ) :
    PowerSeries.dissect (8 * 3 ^ (2 * α) * p ^ (2 * δ + 1)) (3 ^ (2 * α) * p ^ (2 * (δ + 1)))
        (oddOverpartitionTripleSeries (ZMod 8)) =
      (-1 : (ZMod 8)⟦X⟧) ^ α *
        (6 * expand p hp.ne_zero (pentagonalSeries (ZMod 8)) *
          expand (2 * p) (mul_ne_zero (NeZero.ne 2) hp.ne_zero)
            (pentagonalSeries (ZMod 8))) := by
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h8 : 8 ∣ p ^ 2 - 1 := PowerSeries.eight_dvd_sq_sub_one_of_odd hp_odd
  have h8c : 8 * ((p ^ 2 - 1) / 8) = p ^ 2 - 1 := Nat.mul_div_cancel' h8
  have h1 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
  have hK1 : 8 * 3 ^ (2 * α) * p ^ (2 * δ + 1) =
      (8 * 3 ^ (2 * α) * p ^ (2 * δ)) * p := by ring
  have hN1 : 3 ^ (2 * α) * p ^ (2 * (δ + 1)) =
      (8 * 3 ^ (2 * α) * p ^ (2 * δ)) * ((p ^ 2 - 1) / 8) + 3 ^ (2 * α) * p ^ (2 * δ) := by
    symm
    calc (8 * 3 ^ (2 * α) * p ^ (2 * δ)) * ((p ^ 2 - 1) / 8) + 3 ^ (2 * α) * p ^ (2 * δ)
        = 3 ^ (2 * α) * p ^ (2 * δ) * (8 * ((p ^ 2 - 1) / 8) + 1) := by ring
      _ = 3 ^ (2 * α) * p ^ (2 * δ) * (p ^ 2 - 1 + 1) := by rw [h8c]
      _ = 3 ^ (2 * α) * p ^ (2 * δ) * p ^ 2 := by rw [Nat.sub_add_cancel h1]
      _ = 3 ^ (2 * α) * p ^ (2 * (δ + 1)) := by ring
  rw [dissect_factor (8 * 3 ^ (2 * α) * p ^ (2 * δ)) (3 ^ (2 * α) * p ^ (2 * δ))
        p ((p ^ 2 - 1) / 8) hK1 hN1,
    oddOverpartitionTripleSeries_zmod_eight_dissect_prime_even_pow hp hp3 hnsq α δ,
    show (-1 : (ZMod 8)⟦X⟧) ^ α *
        (6 * pentagonalSeries (ZMod 8) *
          expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8))) =
      PowerSeries.C ((-1 : ZMod 8) ^ α * 6) *
        (pentagonalSeries (ZMod 8) * expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8))) by
      rw [map_mul, map_pow, map_neg, map_one, map_ofNat]; ring,
    PowerSeries.dissect_C_mul,
    PowerSeries.dissect_cuiGu_pentagonalSeries_mul_expand_two hp hp3 hnsq (ZMod 8),
    map_mul, map_pow, map_neg, map_one, map_ofNat]
  ring

/-- **Theorem `\label{thm:4}` (Part 2, non-square formulation)**: for every prime
$p > 3$ such that $-2$ is not a square in `ZMod p`, all integers $n, \alpha, \delta \ge 0$, and
$r \in \{1, \dots, p - 1\}$,
$\overline{OPT}(8 \cdot 3^{2\alpha} \cdot p^{2\delta + 1}(pn + r) +
3^{2\alpha} \cdot p^{2(\delta + 1)}) \equiv 0 \pmod{8}$. -/
theorem oddOverpartitionTripleCount_prime_inffam_mod_eight {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hnsq : ¬ IsSquare ((-2 : ℤ) : ZMod p)) (n α δ r : ℕ) (hr1 : 1 ≤ r) (hrp : r ≤ p - 1) :
    oddOverpartitionTripleCount
      (8 * 3 ^ (2 * α) * p ^ (2 * δ + 1) * (p * n + r) + 3 ^ (2 * α) * p ^ (2 * (δ + 1))) ≡
      0 [MOD 8] := by
  have hc := congrArg (PowerSeries.coeff (p * n + r))
    (oddOverpartitionTripleSeries_zmod_eight_dissect_prime_odd_pow hp hp3 hnsq α δ)
  rw [PowerSeries.coeff_dissect, coeff_oddOverpartitionTripleSeries,
    show (-1 : (ZMod 8)⟦X⟧) ^ α *
        (6 * expand p hp.ne_zero (pentagonalSeries (ZMod 8)) *
          expand (2 * p) (mul_ne_zero (NeZero.ne 2) hp.ne_zero)
            (pentagonalSeries (ZMod 8))) =
      expand p hp.ne_zero
        ((-1 : (ZMod 8)⟦X⟧) ^ α *
          (6 * pentagonalSeries (ZMod 8) *
            expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)))) by
      simp only [map_mul, map_pow, map_neg, map_one, map_ofNat,
        expand_comp_expand' hp.ne_zero (NeZero.ne 2)]] at hc
  have hnot : ¬ p ∣ (p * n + r) := by
    intro hpdvd
    have hrdvd : p ∣ r := (Nat.dvd_add_right (dvd_mul_right p n)).mp hpdvd
    have hle := Nat.le_of_dvd (by omega) hrdvd
    omega
  rw [coeff_expand_eq_zero_of_not_dvd hp.ne_zero hnot] at hc
  exact Nat.modEq_zero_iff_dvd.mpr ((ZMod.natCast_eq_zero_iff _ _).mp hc)

/-- **Theorem `\label{thm:4}` (Part 2, Legendre-symbol formulation)**: for every
prime $p > 3$ satisfying $\left(\frac{-2}{p}\right) = -1$, all integers $n, \alpha, \delta \ge 0$,
and $r \in \{1, \dots, p - 1\}$,
$\overline{OPT}(8 \cdot 3^{2\alpha} \cdot p^{2\delta + 1}(pn + r) +
3^{2\alpha} \cdot p^{2(\delta + 1)}) \equiv 0 \pmod{8}$. -/
theorem oddOverpartitionTripleCount_prime_inffam_mod_eight_of_legendreSym {p : ℕ} [Fact p.Prime]
    (hp3 : 3 < p) (hleg : legendreSym p (-2) = -1) (n α δ r : ℕ) (hr1 : 1 ≤ r)
    (hrp : r ≤ p - 1) :
    oddOverpartitionTripleCount
      (8 * 3 ^ (2 * α) * p ^ (2 * δ + 1) * (p * n + r) + 3 ^ (2 * α) * p ^ (2 * (δ + 1))) ≡
      0 [MOD 8] :=
  oddOverpartitionTripleCount_prime_inffam_mod_eight Fact.out hp3
    ((legendreSym.eq_neg_one_iff (p := p)).mp hleg) n α δ r hr1 hrp

/-! ### Section 7 (Part 2): Modulo-$4$ Prime-Power Infinite Family for $\overline{OPT}_{2k+1}$ -/

/-- Modulo-$4$ odd-part $2$-dissection for $(2k + 1)$-tuples:
$\sum_{n \ge 0} \overline{OPT}_{2k + 1}(2n + 1) X^n = 2 f_4^3$ in `(ZMod 4)⟦X⟧`. -/
theorem oddOverpartitionMultiSeries_two_mul_add_one_zmod_four_dissect_two_one (k : ℕ) :
    PowerSeries.dissect 2 1 (oddOverpartitionMultiSeries (ZMod 4) (2 * k + 1)) =
      2 * expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 3 := by
  have hs : oddOverpartitionMultiSeries (ZMod 4) (2 * k + 1) =
      oddOverpartitionTripleSeries (ZMod 4) := by
    rw [oddOverpartitionMultiSeries_eq_pow, pow_succ, pow_mul,
      oddOverpartitionSeries_zmod_four_sq, one_pow, one_mul,
      oddOverpartitionTripleSeries_eq_cube,
      show (3 : ℕ) = 2 * 1 + 1 by rfl, pow_succ, pow_mul,
      oddOverpartitionSeries_zmod_four_sq, one_pow, one_mul]
  rw [hs]
  exact oddOverpartitionTripleSeries_zmod_four_dissect_two_one_cube

/-- **Theorem `\label{thm:inf2k+1}`**: for every prime $p \ge 3$, integers
$n, \alpha, \delta \ge 0$, $k \ge 0$ (in particular $k \ge 1$), and $t \in \{1, \dots, p - 1\}$,
$\overline{OPT}_{2k + 1}(2 \cdot 3^{2\alpha} \cdot p^{2\delta + 1}(pn + t) +
3^{2\alpha} \cdot p^{2(\delta + 1)}) \equiv 0 \pmod{4}$. -/
theorem oddOverpartitionMultiCount_two_mul_add_one_prime_inffam_mod_four {p : ℕ} (hp : p.Prime)
    (hp3 : 3 ≤ p) (n α δ k t : ℕ) (ht1 : 1 ≤ t) (htp : t ≤ p - 1) :
    oddOverpartitionMultiCount (2 * k + 1)
      (2 * 3 ^ (2 * α) * p ^ (2 * δ + 1) * (p * n + t) + 3 ^ (2 * α) * p ^ (2 * (δ + 1))) ≡
      0 [MOD 4] := by
  set N := 2 * 3 ^ (2 * α) * p ^ (2 * δ + 1) * (p * n + t) + 3 ^ (2 * α) * p ^ (2 * (δ + 1))
  have h1 : oddOverpartitionMultiCount (2 * k + 1) N ≡ oddOverpartitionCount N [MOD 4] :=
    oddOverpartitionMultiCount_two_mul_add_one_mod_four N k
  have h2 : oddOverpartitionTripleCount N ≡ oddOverpartitionCount N [MOD 4] :=
    oddOverpartitionMultiCount_two_mul_add_one_mod_four N 1
  have h3 : oddOverpartitionTripleCount N ≡ 0 [MOD 4] :=
    oddOverpartitionTripleCount_prime_inffam_mod_four hp hp3 n α δ t ht1 htp
  exact (h1.trans h2.symm).trans h3

end Papers.arxiv_2312_12011
