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

public import Papers.arxiv_2312_12011.Dissections
public import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Congruences Modulo Small Powers of $2$ for Overpartition $k$-Tuples and Triples

Formalization of the general $k$-tuple congruences modulo $2^{m + 1}$ and $4$ and the small-modulus
infinite family modulo $4$ for overpartition triples into odd parts from
Manjil P. Saikia, Abhishek Sarma, and James A. Sellers,
*Arithmetic properties modulo powers of $2$ for overpartition $k$-tuples with odd parts*
(`arXiv:2312.12011v1`, `main.tex`, Sections 2 and 4).

## Main declarations

- **Section 2 general $k$-tuple congruences**:
  - `Papers.arxiv_2312_12011.oddOverpartitionMultiCount_two_pow_mul_modEq_zero`,
  - `Papers.arxiv_2312_12011.oddOverpartitionSeries_zmod_four_sq`,
    `Papers.arxiv_2312_12011.oddOverpartitionMultiCount_two_mul_add_one_mod_four`,
  - `Papers.arxiv_2312_12011.oddOverpartitionMultiCount_two_mul_add_one_nonresidue_mod_four`,
    `Papers.arxiv_2312_12011.oddOverpartitionMultiCount_two_mul_add_one_not_isSquare_mod_four`.
- **Section 4 congruences modulo $4$ for $\overline{OPT}(n)$**:
  - `Papers.arxiv_2312_12011.oddOverpartitionTripleSeries_zmod_four_dissect_two_one`,
    `Papers.arxiv_2312_12011.oddOverpartitionTripleSeries_zmod_four_dissect_two_zero`,
    `Papers.arxiv_2312_12011.oddOverpartitionTripleCount_two_mul_mod_four`,
    `Papers.arxiv_2312_12011.oddOverpartitionTripleCount_four_mul_add_three_mod_four`,
    `Papers.arxiv_2312_12011.oddOverpartitionTripleCount_two_pow_mul_four_mul_add_three_mod_four`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.12011v1`):
- Section 2 (`\label{sec:thm}`, `lines 206–326`):
  - `\label{thm:sellers-1}` (`lines 206–211`):
    `Papers.arxiv_2312_12011.oddOverpartitionTripleCount_two_pow_mul_four_mul_add_three_mod_four`.
  - `\label{thm:k2}` (`lines 256–283`):
    `Papers.arxiv_2312_12011.oddOverpartitionMultiCount_two_pow_mul_modEq_zero`.
  - `\label{thm:9}` (`lines 288–303`):
    `Papers.arxiv_2312_12011.oddOverpartitionMultiCount_two_mul_add_one_mod_four`.
  - `\label{Ram_congs_mod4}` (`lines 306–326`):
    `Papers.arxiv_2312_12011.oddOverpartitionMultiCount_two_mul_add_one_nonresidue_mod_four`.
- Section 4 (`\label{sec:sellers-1}`, `lines 438–473`):
  - `\eqref{opt(n)}`–`\eqref{sel-3}` (`lines 443–473`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_12011

open Nat.Partition
open PowerSeries (X expand pentagonalSeries)
open scoped Finset PowerSeries PowerSeries.WithPiTopology

/-! ### Private Euler-Product Shorthands for `2`-Dissections -/

private noncomputable def fPow (R : Type*) [CommRing R] (k : ℕ) [NeZero k] : R⟦X⟧ :=
  expand k (NeZero.ne k) (pentagonalSeries R)

private noncomputable def fInv (R : Type*) [CommRing R] (k : ℕ) [NeZero k] : R⟦X⟧ :=
  Ring.inverse (fPow R k)

private lemma fPow_eq (R : Type*) [CommRing R] (k : ℕ) [NeZero k] :
    expand k (NeZero.ne k) (pentagonalSeries R) = fPow R k := rfl

private lemma fInv_eq (R : Type*) [CommRing R] (k : ℕ) [NeZero k] :
    Ring.inverse (expand k (NeZero.ne k) (pentagonalSeries R)) = fInv R k := rfl

private lemma fPow_one (R : Type*) [CommRing R] : fPow R 1 = pentagonalSeries R := by
  simp [fPow]

private lemma fInv_one (R : Type*) [CommRing R] :
    fInv R 1 = Ring.inverse (pentagonalSeries R) := by
  rw [fInv, fPow_one]

private lemma fPow_double (R : Type*) [CommRing R] (k : ℕ) [NeZero k] [NeZero (2 * k)] :
    fPow R (2 * k) = expand 2 (NeZero.ne 2) (fPow R k) := by
  rw [fPow, fPow, ← PowerSeries.expand_mul 2 (NeZero.ne 2) k (NeZero.ne k)]

private lemma fInv_double (R : Type*) [CommRing R] (k : ℕ) [NeZero k] [NeZero (2 * k)] :
    fInv R (2 * k) = expand 2 (NeZero.ne 2) (fInv R k) := by
  rw [fInv, fPow_double R k, fInv]
  exact ((PowerSeries.isUnit_expand_pentagonalSeries R (NeZero.ne k)).map_ringInverse
    (expand 2 (NeZero.ne 2)).toRingHom.toMonoidHom).symm

private lemma fPow_mul_fInv (R : Type*) [CommRing R] (k : ℕ) [NeZero k] :
    fPow R k * fInv R k = 1 :=
  Ring.mul_inverse_cancel _ (PowerSeries.isUnit_expand_pentagonalSeries R (NeZero.ne k))

private lemma eq_of_mul_fPow_eq {R : Type*} [CommRing R] (k : ℕ) [NeZero k] (m : ℕ)
    {a b : R⟦X⟧} (h : a * fPow R k ^ m = b * fPow R k ^ m) : a = b :=
  ((PowerSeries.isUnit_expand_pentagonalSeries R (NeZero.ne k)).pow m).mul_right_cancel h

private lemma zmod_four_fPow_four {k k2 : ℕ} [NeZero k] [NeZero k2] (hk : 2 * k = k2) :
    fPow (ZMod 4) k ^ 4 = fPow (ZMod 4) k2 ^ 2 := by
  subst hk
  exact zmod_four_f_pow_four (NeZero.ne k)

private lemma zmod_four_fInv_four {k k2 : ℕ} [NeZero k] [NeZero k2] (hk : 2 * k = k2) :
    fInv (ZMod 4) k ^ 4 = fInv (ZMod 4) k2 ^ 2 := by
  subst hk
  exact zmod_four_inv_f_pow_four (NeZero.ne k)

private lemma zmod_four_two_fPow_sq {k k2 : ℕ} [NeZero k] [NeZero k2] (hk : 2 * k = k2) :
    2 * fPow (ZMod 4) k ^ 2 = 2 * fPow (ZMod 4) k2 := by
  subst hk
  exact zmod_four_two_mul_f_sq (NeZero.ne k)

/-! ### Section 2: General Overpartition $k$-Tuple Congruences -/

/-- General divisibility modulo $2^{m + 1}$ for $(2^m r)$-tuples of odd overpartitions: for all
$m, r \in \mathbb{N}$ and $n \ge 1$, $\overline{OPT}_{2^m r}(n) \equiv 0 \pmod{2^{m + 1}}$. -/
theorem oddOverpartitionMultiCount_two_pow_mul_modEq_zero (m r n : ℕ) (hn : 1 ≤ n) :
    oddOverpartitionMultiCount (2 ^ m * r) n ≡ 0 [MOD 2 ^ (m + 1)] := by
  let R := ZMod (2 ^ (m + 1))
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have hterm : ∀ i : ℕ,
      (((1 + (X : R⟦X⟧) ^ (2 * i + 1)) *
        Ring.inverse (1 - (X : R⟦X⟧) ^ (2 * i + 1))) ^ (2 ^ m)) = 1 := by
    intro i
    have hu : IsUnit ((1 : R⟦X⟧) - X ^ (2 * i + 1)) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
    set y : R⟦X⟧ := (X : R⟦X⟧) ^ (2 * i + 1) * Ring.inverse ((1 : R⟦X⟧) - X ^ (2 * i + 1))
    have hsplit : (1 + (X : R⟦X⟧) ^ (2 * i + 1)) *
        Ring.inverse ((1 : R⟦X⟧) - X ^ (2 * i + 1)) = 1 + 2 * y := by
      have h1 : ((1 : R⟦X⟧) - X ^ (2 * i + 1)) *
          Ring.inverse ((1 : R⟦X⟧) - X ^ (2 * i + 1)) = 1 := Ring.mul_inverse_cancel _ hu
      calc (1 + (X : R⟦X⟧) ^ (2 * i + 1)) * Ring.inverse ((1 : R⟦X⟧) - X ^ (2 * i + 1))
          = (((1 : R⟦X⟧) - X ^ (2 * i + 1)) + 2 * X ^ (2 * i + 1)) *
              Ring.inverse ((1 : R⟦X⟧) - X ^ (2 * i + 1)) := by ring
        _ = ((1 : R⟦X⟧) - X ^ (2 * i + 1)) *
              Ring.inverse ((1 : R⟦X⟧) - X ^ (2 * i + 1)) + 2 * y := by simp only [y]; ring
        _ = 1 + 2 * y := by rw [h1]
    rw [hsplit, add_comm (1 : R⟦X⟧) (2 * y), add_pow]
    have hsum : ∑ j ∈ Finset.range (2 ^ m + 1),
        (2 * y) ^ j * (1 : R⟦X⟧) ^ (2 ^ m - j) * ((2 ^ m).choose j : R⟦X⟧) =
        (2 * y) ^ 0 * (1 : R⟦X⟧) ^ (2 ^ m - 0) * ((2 ^ m).choose 0 : R⟦X⟧) := by
      refine Finset.sum_eq_single 0 ?_ ?_
      · intro j hj hj0
        have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
        have hjm : j ≤ 2 ^ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hdvd : 2 ^ (m + 1) ∣ (2 ^ m).choose j * 2 ^ j :=
          Nat.modEq_zero_iff_dvd.mp (choose_two_pow_mul_two_pow_modEq_zero hj1 hjm)
        have hcast : (((2 ^ m).choose j * 2 ^ j : ℕ) : R⟦X⟧) = 0 := by
          rw [← map_natCast (PowerSeries.C : R →+* R⟦X⟧), (ZMod.natCast_eq_zero_iff _ _).mpr hdvd,
            map_zero]
        calc (2 * y) ^ j * (1 : R⟦X⟧) ^ (2 ^ m - j) * ((2 ^ m).choose j : R⟦X⟧)
            = (((2 ^ m).choose j * 2 ^ j : ℕ) : R⟦X⟧) * y ^ j := by push_cast; ring
          _ = 0 := by rw [hcast, zero_mul]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
    simpa using hsum
  have hp1 : HasProd (fun _ : ℕ ↦ (1 : R⟦X⟧)) (oddOverpartitionMultiSeries R (2 ^ m)) := by
    simpa only [hterm] using hasProd_oddOverpartitionMultiSeries R (2 ^ m)
  have h2m : oddOverpartitionMultiSeries R (2 ^ m) = 1 := hp1.unique hasProd_one
  have hfull : oddOverpartitionMultiSeries R (2 ^ m * r) = 1 := by
    rw [oddOverpartitionMultiSeries_eq_pow, pow_mul, ← oddOverpartitionMultiSeries_eq_pow, h2m,
      one_pow]
  have hn0 : n ≠ 0 := by omega
  have hc := congrArg (PowerSeries.coeff n) hfull
  rw [coeff_oddOverpartitionMultiSeries, PowerSeries.coeff_one, ite_eq_right hn0] at hc
  exact Nat.modEq_zero_iff_dvd.mpr ((ZMod.natCast_eq_zero_iff _ _).mp hc)

/-- Modulo-$4$ involution identity $(\sum_{n \ge 0} \overline{p}_o(n) X^n)^2 = 1$ in
`(ZMod 4)⟦X⟧`. -/
theorem oddOverpartitionSeries_zmod_four_sq : oddOverpartitionSeries (ZMod 4) ^ 2 = 1 := by
  have hmul : oddOverpartitionSeries (ZMod 4) * fPow (ZMod 4) 1 ^ 2 * fPow (ZMod 4) 4 =
      fPow (ZMod 4) 2 ^ 3 := by
    simpa only [fPow_one, fPow_eq] using
      oddOverpartitionSeries_mul_pentagonal_sq_expand_four (ZMod 4)
  have hsq : oddOverpartitionSeries (ZMod 4) ^ 2 *
      (fPow (ZMod 4) 1 ^ 4 * fPow (ZMod 4) 4 ^ 2) = fPow (ZMod 4) 2 ^ 6 := by
    calc oddOverpartitionSeries (ZMod 4) ^ 2 * (fPow (ZMod 4) 1 ^ 4 * fPow (ZMod 4) 4 ^ 2)
        = (oddOverpartitionSeries (ZMod 4) * fPow (ZMod 4) 1 ^ 2 * fPow (ZMod 4) 4) ^ 2 := by ring
      _ = (fPow (ZMod 4) 2 ^ 3) ^ 2 := by rw [hmul]
      _ = fPow (ZMod 4) 2 ^ 6 := by ring
  rw [zmod_four_fPow_four (k := 1) (k2 := 2) rfl, ← zmod_four_fPow_four (k := 2) (k2 := 4) rfl]
    at hsq
  have hunit := (PowerSeries.isUnit_expand_pentagonalSeries (ZMod 4) (NeZero.ne 2)).pow 6
  refine hunit.mul_right_cancel ?_
  calc oddOverpartitionSeries (ZMod 4) ^ 2 * fPow (ZMod 4) 2 ^ 6
      = oddOverpartitionSeries (ZMod 4) ^ 2 * (fPow (ZMod 4) 2 ^ 2 * fPow (ZMod 4) 2 ^ 4) := by
          ring
    _ = 1 * fPow (ZMod 4) 2 ^ 6 := by rw [hsq, one_mul]

/-- Modulo-$4$ reduction for odd-component overpartition tuples: for all $n, k \in \mathbb{N}$,
$\overline{OPT}_{2k + 1}(n) \equiv \overline{p}_o(n) \pmod{4}$. -/
theorem oddOverpartitionMultiCount_two_mul_add_one_mod_four (n k : ℕ) :
    oddOverpartitionMultiCount (2 * k + 1) n ≡ oddOverpartitionCount n [MOD 4] := by
  have hs : oddOverpartitionMultiSeries (ZMod 4) (2 * k + 1) = oddOverpartitionSeries (ZMod 4) := by
    rw [oddOverpartitionMultiSeries_eq_pow, pow_succ, pow_mul, oddOverpartitionSeries_zmod_four_sq,
      one_pow, one_mul]
  have hc := congrArg (PowerSeries.coeff n) hs
  rw [coeff_oddOverpartitionMultiSeries, coeff_oddOverpartitionSeries] at hc
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hc

/-- Ramanujan-type congruences modulo $4$ for $\overline{OPT}_{2k + 1}$ via non-squares in
`ZMod p`: for any prime $p \ge 5$ and $r \in \mathbb{N}$ whose residue modulo $p$ is not a square,
$\overline{OPT}_{2k + 1}(2 p n + R) \equiv 0 \pmod{4}$ where $R = r$ if $r$ is odd and $R = p + r$
if $r$ is even. -/
theorem oddOverpartitionMultiCount_two_mul_add_one_not_isSquare_mod_four {p : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (n k r : ℕ) (hnsq : ¬ IsSquare (r : ZMod p)) :
    oddOverpartitionMultiCount (2 * k + 1)
      (2 * p * n + if r % 2 = 1 then r else p + r) ≡ 0 [MOD 4] := by
  set R := if r % 2 = 1 then r else p + r
  set N := 2 * p * n + R
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hnsq ⟨0, by simp⟩
  have hN_pos : 1 ≤ N := by
    dsimp only [N, R]
    split_ifs <;> omega
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hN_odd : N % 2 = 1 := by
    change (2 * p * n + if r % 2 = 1 then r else p + r) % 2 = 1
    rw [Nat.mul_assoc, Nat.mul_add_mod]
    split_ifs <;> omega
  have hnot_two : ¬ (2 ∣ N ∧ IsSquare (N / 2)) := fun ⟨h2, _⟩ ↦ by omega
  have hnot_sq : ¬ IsSquare N := by
    rintro ⟨m, hm⟩
    refine hnsq ⟨(m : ZMod p), ?_⟩
    have hc := congrArg (fun x : ℕ ↦ (x : ZMod p)) hm
    have hR : (R : ZMod p) = (r : ZMod p) := by
      dsimp only [R]
      split_ifs <;> simp
    have hN_mod : (N : ZMod p) = (r : ZMod p) := by
      dsimp only [N]
      push_cast
      simp [hR]
    rw [hN_mod] at hc
    simpa [pow_two] using hc
  have hpo : oddOverpartitionCount N ≡ 0 [MOD 4] :=
    (oddOverpartitionCount_mod_four_eq_zero_iff hN_pos).mpr ⟨hnot_sq, hnot_two⟩
  exact (oddOverpartitionMultiCount_two_mul_add_one_mod_four N k).trans hpo

/-- Legendre-symbol formulation of
`oddOverpartitionMultiCount_two_mul_add_one_not_isSquare_mod_four` for any prime $p \ge 5$ and
$r \in \mathbb{N}$ with $\left(\frac{r}{p}\right) = -1$. -/
theorem oddOverpartitionMultiCount_two_mul_add_one_nonresidue_mod_four {p : ℕ}
    [Fact p.Prime] (hp5 : 5 ≤ p) (n k r : ℕ) (hleg : legendreSym p (r : ℤ) = -1) :
    oddOverpartitionMultiCount (2 * k + 1)
      (2 * p * n + if r % 2 = 1 then r else p + r) ≡ 0 [MOD 4] :=
  oddOverpartitionMultiCount_two_mul_add_one_not_isSquare_mod_four Fact.out hp5 n k r
    (by simpa only [Int.cast_natCast] using (legendreSym.eq_neg_one_iff (p := p)).mp hleg)

/-! ### Section 4: Congruences Modulo $4$ for $\overline{OPT}(n)$ -/

/-- Modulo-$4$ odd-part $2$-dissection
$\sum_{n \ge 0} \overline{OPT}(2n + 1) X^n = 2 f_2^6$ in `(ZMod 4)⟦X⟧`. -/
theorem oddOverpartitionTripleSeries_zmod_four_dissect_two_one :
    PowerSeries.dissect 2 1 (oddOverpartitionTripleSeries (ZMod 4)) =
      2 * expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) ^ 6 := by
  have hopt : oddOverpartitionTripleSeries (ZMod 4) =
      fPow (ZMod 4) 2 ^ 7 * fInv (ZMod 4) 4 ^ 3 * fInv (ZMod 4) 1 ^ 2 := by
    rw [oddOverpartitionTripleSeries_eq_ringInverse, fPow_eq, ← fInv_one, fInv_eq,
      show fInv (ZMod 4) 1 ^ 6 = fInv (ZMod 4) 1 ^ 4 * fInv (ZMod 4) 1 ^ 2 by ring,
      zmod_four_fInv_four (k := 1) (k2 := 2) rfl]
    refine eq_of_mul_fPow_eq (R := ZMod 4) 2 2 ?_
    calc fPow (ZMod 4) 2 ^ 9 * (fInv (ZMod 4) 2 ^ 2 * fInv (ZMod 4) 1 ^ 2) *
          fInv (ZMod 4) 4 ^ 3 * fPow (ZMod 4) 2 ^ 2
        = fPow (ZMod 4) 2 ^ 9 * (fPow (ZMod 4) 2 * fInv (ZMod 4) 2) ^ 2 *
            fInv (ZMod 4) 4 ^ 3 * fInv (ZMod 4) 1 ^ 2 := by ring
      _ = (fPow (ZMod 4) 2 ^ 7 * fInv (ZMod 4) 4 ^ 3 * fInv (ZMod 4) 1 ^ 2) *
            fPow (ZMod 4) 2 ^ 2 := by rw [fPow_mul_fInv, one_pow, mul_one]; ring
  have houter : fPow (ZMod 4) 2 ^ 7 * fInv (ZMod 4) 4 ^ 3 =
      expand 2 (NeZero.ne 2) (fPow (ZMod 4) 1 ^ 7 * fInv (ZMod 4) 2 ^ 3) := by
    simp only [map_mul, map_pow, ← fPow_double, ← fInv_double]
  rw [hopt, houter, PowerSeries.dissect_expand_mul (NeZero.ne 2) (by decide),
    fInv_one, (PowerSeries.dissect_two_inv_pentagonalSeries_sq (ZMod 4)).2,
    fPow_eq, fPow_eq, ← fInv_one, fInv_eq]
  refine eq_of_mul_fPow_eq (R := ZMod 4) 2 1 ?_
  refine eq_of_mul_fPow_eq (R := ZMod 4) 4 1 ?_
  have hc1 : (fPow (ZMod 4) 1 ^ 7 * fInv (ZMod 4) 2 ^ 3) *
      (2 * fPow (ZMod 4) 2 ^ 2 * fPow (ZMod 4) 8 ^ 2 * fInv (ZMod 4) 1 ^ 5 * fInv (ZMod 4) 4) *
      fPow (ZMod 4) 2 ^ 1 * fPow (ZMod 4) 4 ^ 1 =
      (2 * fPow (ZMod 4) 1 ^ 2) * fPow (ZMod 4) 8 ^ 2 := by
    calc (fPow (ZMod 4) 1 ^ 7 * fInv (ZMod 4) 2 ^ 3) *
          (2 * fPow (ZMod 4) 2 ^ 2 * fPow (ZMod 4) 8 ^ 2 * fInv (ZMod 4) 1 ^ 5 *
            fInv (ZMod 4) 4) * fPow (ZMod 4) 2 ^ 1 * fPow (ZMod 4) 4 ^ 1
        = (2 * fPow (ZMod 4) 1 ^ 2) * fPow (ZMod 4) 8 ^ 2 *
            (fPow (ZMod 4) 1 * fInv (ZMod 4) 1) ^ 5 *
            (fPow (ZMod 4) 2 * fInv (ZMod 4) 2) ^ 3 *
            (fPow (ZMod 4) 4 * fInv (ZMod 4) 4) := by ring
      _ = (2 * fPow (ZMod 4) 1 ^ 2) * fPow (ZMod 4) 8 ^ 2 := by
            rw [fPow_mul_fInv, fPow_mul_fInv, fPow_mul_fInv]; ring
  calc (fPow (ZMod 4) 1 ^ 7 * fInv (ZMod 4) 2 ^ 3) *
        (2 * fPow (ZMod 4) 2 ^ 2 * fPow (ZMod 4) 8 ^ 2 * fInv (ZMod 4) 1 ^ 5 * fInv (ZMod 4) 4) *
        fPow (ZMod 4) 2 ^ 1 * fPow (ZMod 4) 4 ^ 1
      = (2 * fPow (ZMod 4) 1 ^ 2) * fPow (ZMod 4) 8 ^ 2 := hc1
    _ = (2 * fPow (ZMod 4) 2) * (fPow (ZMod 4) 4 ^ 2) ^ 2 := by
          rw [zmod_four_two_fPow_sq (k := 1) (k2 := 2) rfl,
            ← zmod_four_fPow_four (k := 4) (k2 := 8) rfl]
          ring
    _ = (2 * fPow (ZMod 4) 2) * (fPow (ZMod 4) 2 ^ 4) ^ 2 := by
          rw [← zmod_four_fPow_four (k := 2) (k2 := 4) rfl]
    _ = (2 * fPow (ZMod 4) 2 ^ 2) * fPow (ZMod 4) 2 ^ 7 := by ring
    _ = (2 * fPow (ZMod 4) 4) * fPow (ZMod 4) 2 ^ 7 := by
          rw [zmod_four_two_fPow_sq (k := 2) (k2 := 4) rfl]
    _ = 2 * fPow (ZMod 4) 2 ^ 6 * fPow (ZMod 4) 2 ^ 1 * fPow (ZMod 4) 4 ^ 1 := by ring

/-- Modulo-$4$ even-part $2$-dissection
$\sum_{n \ge 0} \overline{OPT}(2n) X^n = \sum_{n \ge 0} \overline{OPT}(n) X^n$ in `(ZMod 4)⟦X⟧`. -/
theorem oddOverpartitionTripleSeries_zmod_four_dissect_two_zero :
    PowerSeries.dissect 2 0 (oddOverpartitionTripleSeries (ZMod 4)) =
      oddOverpartitionTripleSeries (ZMod 4) := by
  have hopt : oddOverpartitionTripleSeries (ZMod 4) =
      fPow (ZMod 4) 2 ^ 7 * fInv (ZMod 4) 4 ^ 3 * fInv (ZMod 4) 1 ^ 2 := by
    rw [oddOverpartitionTripleSeries_eq_ringInverse, fPow_eq, ← fInv_one, fInv_eq,
      show fInv (ZMod 4) 1 ^ 6 = fInv (ZMod 4) 1 ^ 4 * fInv (ZMod 4) 1 ^ 2 by ring,
      zmod_four_fInv_four (k := 1) (k2 := 2) rfl]
    refine eq_of_mul_fPow_eq (R := ZMod 4) 2 2 ?_
    calc fPow (ZMod 4) 2 ^ 9 * (fInv (ZMod 4) 2 ^ 2 * fInv (ZMod 4) 1 ^ 2) *
          fInv (ZMod 4) 4 ^ 3 * fPow (ZMod 4) 2 ^ 2
        = fPow (ZMod 4) 2 ^ 9 * (fPow (ZMod 4) 2 * fInv (ZMod 4) 2) ^ 2 *
            fInv (ZMod 4) 4 ^ 3 * fInv (ZMod 4) 1 ^ 2 := by ring
      _ = (fPow (ZMod 4) 2 ^ 7 * fInv (ZMod 4) 4 ^ 3 * fInv (ZMod 4) 1 ^ 2) *
            fPow (ZMod 4) 2 ^ 2 := by rw [fPow_mul_fInv, one_pow, mul_one]; ring
  have houter : fPow (ZMod 4) 2 ^ 7 * fInv (ZMod 4) 4 ^ 3 =
      expand 2 (NeZero.ne 2) (fPow (ZMod 4) 1 ^ 7 * fInv (ZMod 4) 2 ^ 3) := by
    simp only [map_mul, map_pow, ← fPow_double, ← fInv_double]
  conv_lhs =>
    rw [hopt, houter, PowerSeries.dissect_expand_mul (NeZero.ne 2) (by decide),
      fInv_one, (PowerSeries.dissect_two_inv_pentagonalSeries_sq (ZMod 4)).1,
      fPow_eq, ← fInv_one, fInv_eq]
  rw [hopt]
  refine eq_of_mul_fPow_eq (R := ZMod 4) 1 2 ?_
  refine eq_of_mul_fPow_eq (R := ZMod 4) 2 3 ?_
  refine eq_of_mul_fPow_eq (R := ZMod 4) 4 3 ?_
  refine eq_of_mul_fPow_eq (R := ZMod 4) 8 2 ?_
  have hcL : (fPow (ZMod 4) 1 ^ 7 * fInv (ZMod 4) 2 ^ 3) *
      (fPow (ZMod 4) 4 ^ 5 * fInv (ZMod 4) 1 ^ 5 * fInv (ZMod 4) 8 ^ 2) *
      fPow (ZMod 4) 1 ^ 2 * fPow (ZMod 4) 2 ^ 3 * fPow (ZMod 4) 4 ^ 3 * fPow (ZMod 4) 8 ^ 2 =
      fPow (ZMod 4) 1 ^ 4 * fPow (ZMod 4) 4 ^ 8 := by
    calc (fPow (ZMod 4) 1 ^ 7 * fInv (ZMod 4) 2 ^ 3) *
          (fPow (ZMod 4) 4 ^ 5 * fInv (ZMod 4) 1 ^ 5 * fInv (ZMod 4) 8 ^ 2) *
          fPow (ZMod 4) 1 ^ 2 * fPow (ZMod 4) 2 ^ 3 * fPow (ZMod 4) 4 ^ 3 * fPow (ZMod 4) 8 ^ 2
        = fPow (ZMod 4) 1 ^ 4 * fPow (ZMod 4) 4 ^ 8 *
            (fPow (ZMod 4) 1 * fInv (ZMod 4) 1) ^ 5 *
            (fPow (ZMod 4) 2 * fInv (ZMod 4) 2) ^ 3 *
            (fPow (ZMod 4) 8 * fInv (ZMod 4) 8) ^ 2 := by ring
      _ = fPow (ZMod 4) 1 ^ 4 * fPow (ZMod 4) 4 ^ 8 := by
            rw [fPow_mul_fInv, fPow_mul_fInv, fPow_mul_fInv]; ring
  have hcR : (fPow (ZMod 4) 2 ^ 7 * fInv (ZMod 4) 4 ^ 3 * fInv (ZMod 4) 1 ^ 2) *
      fPow (ZMod 4) 1 ^ 2 * fPow (ZMod 4) 2 ^ 3 * fPow (ZMod 4) 4 ^ 3 * fPow (ZMod 4) 8 ^ 2 =
      fPow (ZMod 4) 2 ^ 10 * fPow (ZMod 4) 8 ^ 2 := by
    calc (fPow (ZMod 4) 2 ^ 7 * fInv (ZMod 4) 4 ^ 3 * fInv (ZMod 4) 1 ^ 2) *
          fPow (ZMod 4) 1 ^ 2 * fPow (ZMod 4) 2 ^ 3 * fPow (ZMod 4) 4 ^ 3 * fPow (ZMod 4) 8 ^ 2
        = fPow (ZMod 4) 2 ^ 10 * fPow (ZMod 4) 8 ^ 2 *
            (fPow (ZMod 4) 1 * fInv (ZMod 4) 1) ^ 2 *
            (fPow (ZMod 4) 4 * fInv (ZMod 4) 4) ^ 3 := by ring
      _ = fPow (ZMod 4) 2 ^ 10 * fPow (ZMod 4) 8 ^ 2 := by
            rw [fPow_mul_fInv, fPow_mul_fInv]; ring
  rw [hcL, hcR, zmod_four_fPow_four (k := 1) (k2 := 2) rfl,
    show fPow (ZMod 4) 4 ^ 8 = (fPow (ZMod 4) 4 ^ 4) ^ 2 by ring,
    zmod_four_fPow_four (k := 4) (k2 := 8) rfl,
    show fPow (ZMod 4) 2 ^ 10 = (fPow (ZMod 4) 2 ^ 4) ^ 2 * fPow (ZMod 4) 2 ^ 2 by ring,
    zmod_four_fPow_four (k := 2) (k2 := 4) rfl,
    show (fPow (ZMod 4) 4 ^ 2) ^ 2 = fPow (ZMod 4) 4 ^ 4 by ring,
    zmod_four_fPow_four (k := 4) (k2 := 8) rfl]
  ring

/-- Modulo-$4$ doubling invariance $\overline{OPT}(2n) \equiv \overline{OPT}(n) \pmod{4}$ for
all $n \in \mathbb{N}$. -/
theorem oddOverpartitionTripleCount_two_mul_mod_four (n : ℕ) :
    oddOverpartitionTripleCount (2 * n) ≡ oddOverpartitionTripleCount n [MOD 4] := by
  have hc := congrArg (PowerSeries.coeff n) oddOverpartitionTripleSeries_zmod_four_dissect_two_zero
  rw [PowerSeries.coeff_dissect, add_zero, coeff_oddOverpartitionTripleSeries,
    coeff_oddOverpartitionTripleSeries] at hc
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hc

/-- Base case $\overline{OPT}(4n + 3) \equiv 0 \pmod{4}$ for all $n \in \mathbb{N}$. -/
theorem oddOverpartitionTripleCount_four_mul_add_three_mod_four (n : ℕ) :
    oddOverpartitionTripleCount (4 * n + 3) ≡ 0 [MOD 4] := by
  refine oddOverpartitionTripleCount_modEq_of_dissect_zmod_eq_zero ?_ n
  rw [show (4 : ℕ) = 2 * 2 by rfl, show (3 : ℕ) = 2 * 1 + 1 by rfl, ← dissect_comp,
    oddOverpartitionTripleSeries_zmod_four_dissect_two_one,
    show (2 : (ZMod 4)⟦X⟧) * expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) ^ 6 =
      expand 2 (NeZero.ne 2) (2 * pentagonalSeries (ZMod 4) ^ 6) by
      simp only [map_mul, map_pow, map_ofNat],
    PowerSeries.dissect_expand_of_pos_of_lt (NeZero.ne 2) zero_lt_one (by decide)]

/-- Infinite family modulo $4$: for all $n, \alpha \in \mathbb{N}$,
$\overline{OPT}(2^\alpha (4n + 3)) \equiv 0 \pmod{4}$. -/
theorem oddOverpartitionTripleCount_two_pow_mul_four_mul_add_three_mod_four (n α : ℕ) :
    oddOverpartitionTripleCount (2 ^ α * (4 * n + 3)) ≡ 0 [MOD 4] := by
  induction α with
  | zero =>
    simpa only [pow_zero, one_mul] using
      oddOverpartitionTripleCount_four_mul_add_three_mod_four n
  | succ α ih =>
    rw [pow_succ', mul_assoc]
    exact (oddOverpartitionTripleCount_two_mul_mod_four _).trans ih

end Papers.arxiv_2312_12011
