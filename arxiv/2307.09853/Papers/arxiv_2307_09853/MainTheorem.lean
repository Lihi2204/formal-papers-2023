module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renrong Mao, Ernest X.W. Xia, "A proof of a
   conjecture of Mao on Beck's partition statistics modulo 8", arXiv:2307.09853,
   https://arxiv.org/abs/2307.09853, DOI: https://doi.org/10.1016/j.jmaa.2023.127837. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_09853/README.md.
-/

public import Papers.arxiv_2307_09853.RankEvenGenFun
public import PaperLib.Combinatorics.Enumerative.RankCrank

/-!
# Main Theorem and Proof of Mao's Conjecture Modulo 8

Combines Theorem 3.1 (`theorem_thrank`), Lemma 2.1 (`\eqref{v-11}`, `\eqref{v-22}`), and the
matching identities `\eqref{rf1}` (`seriesR1_eq_f1_sub_q_mul_f3`) and `\eqref{rf2}`
(`seriesR2_eq_f2_sub_q_mul_f4`) to prove Theorem 1.2 and Conjecture 1.1, together with a
non-vacuity witness at `n = 6` via
`Nat.Partition.rank_crank_witnesses`.

## Main declarations

* `Papers.arxiv_2307_09853.theorem_thmain_genfun`: generating function identity
  $R_1(q) + R_2(q) = f_1(q^2) + f_2(q^2) - q(f_3(q^2) + f_4(q^2))$ linking `ntDiffEvenSeries`
  to `mOmegaMod4_4n_series` and `mOmegaMod4_4n_add_2_series`.
* `Papers.arxiv_2307_09853.theorem_thmain`: Theorem 1.2:
  $NT(2, 8, 2n) - NT(6, 8, 2n) = (-1)^n (M_\omega(1, 4, 2n) - M_\omega(3, 4, 2n))$.
* `Papers.arxiv_2307_09853.conjecture_c8`: Conjecture 1.1 (`\label{c8}`, Mao's modulo-8
  conjecture): the `4n` and `4n + 2` cases deduced from `theorem_thmain`.
* `Papers.arxiv_2307_09853.thmain_c8_witness_six`: concrete nonzero witness at partition
  size `6` (`-2 = (-1)^3 * 2`).

## Source correspondence

`main.tex`: Conjecture `\label{c8}` (lines 257–264), Theorem
`\label{thmain}` (lines 271–279), and Section 4 proof (lines 850–927).
-/

public section

namespace Papers.arxiv_2307_09853

open HahnSeries PowerSeries LaurentSeries
open scoped LaurentSeries PowerSeries

/-- **Generating function identity for Theorem 1.2** (`main.tex` lines
885–892):
$\sum_{n=0}^\infty (NT(2, 8, 2n) - NT(6, 8, 2n)) q^n =
  \sum_{n=0}^\infty (M_\omega(1, 4, 4n) - M_\omega(3, 4, 4n)) q^{2n} -
  q \sum_{n=0}^\infty (M_\omega(1, 4, 4n + 2) - M_\omega(3, 4, 4n + 2)) q^{2n}$. -/
theorem theorem_thmain_genfun :
    let q : ℚ⸨X⸩ := HahnSeries.single 1 (1 : ℚ)
    let S2 := TauCeti.LaurentSeries.substAlgHom (K := ℚ) (φ := (PowerSeries.X : ℚ⟦X⟧) ^ 2)
      (by simp) (pow_ne_zero 2 PowerSeries.X_ne_zero)
    ((ntDiffEvenSeries ℚ : ℚ⟦X⟧) : ℚ⸨X⸩) =
      S2 ((mOmegaMod4_4n_series ℚ : ℚ⟦X⟧) : ℚ⸨X⸩) -
        q * S2 ((mOmegaMod4_4n_add_2_series ℚ : ℚ⟦X⟧) : ℚ⸨X⸩) := by
  intro q S2
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  have hq : 0 < q.orderTop := by simp [q]
  have hSq : S2 q = q ^ 2 := by
    dsimp only [S2, q]
    rw [TauCeti.LaurentSeries.substAlgHom_single_one, PowerSeries.coe_pow, PowerSeries.coe_X]
  have hX2 : (PowerSeries.X : ℚ⟦X⟧) ^ 2 ≠ 0 := pow_ne_zero 2 PowerSeries.X_ne_zero
  have hf1 : S2 (seriesF1 q) = seriesF1 (q ^ 2) := by
    rw [← hSq]; exact substAlgHom_seriesF1 (by simp) hX2 hq
  have hf2 : S2 (seriesF2 q) = seriesF2 (q ^ 2) := by
    rw [← hSq]; exact substAlgHom_seriesF2 (by simp) hX2 hq
  have hf3 : S2 (seriesF3 q) = seriesF3 (q ^ 2) := by
    rw [← hSq]; exact substAlgHom_seriesF3 (by simp) hX2 hq
  have hf4 : S2 (seriesF4 q) = seriesF4 (q ^ 2) := by
    rw [← hSq]; exact substAlgHom_seriesF4 (by simp) hX2 hq
  dsimp only [q] at hf1 hf2 hf3 hf4
  rw [theorem_thrank, seriesR1_eq_f1_sub_q_mul_f3 h2 hq, seriesR2_eq_f2_sub_q_mul_f4 h2 hq,
    mOmegaMod4_4n_eq_f1_add_f2, mOmegaMod4_4n_add_2_eq_f3_add_f4]
  simp only [map_add, hf1, hf2, hf3, hf4]
  ring

/-- **Main Theorem** (`main.tex` lines 271–279):
For all $n \ge 0$,
$NT(2, 8, 2n) - NT(6, 8, 2n) = (-1)^n (M_\omega(1, 4, 2n) - M_\omega(3, 4, 2n))$. -/
theorem theorem_thmain (n : ℕ) :
    (Nat.Partition.beckNT 2 8 (2 * n) : ℤ) - (Nat.Partition.beckNT 6 8 (2 * n) : ℤ) =
      (-1 : ℤ) ^ n *
        ((Nat.Partition.beckMOmega 1 4 (2 * n) : ℤ) -
          (Nat.Partition.beckMOmega 3 4 (2 * n) : ℤ)) := by
  let q : ℚ⸨X⸩ := HahnSeries.single 1 (1 : ℚ)
  let S2 := TauCeti.LaurentSeries.substAlgHom (K := ℚ) (φ := (PowerSeries.X : ℚ⟦X⟧) ^ 2)
    (by simp) (pow_ne_zero 2 PowerSeries.X_ne_zero)
  have hgf : ((ntDiffEvenSeries ℚ : ℚ⟦X⟧) : ℚ⸨X⸩) =
      S2 ((mOmegaMod4_4n_series ℚ : ℚ⟦X⟧) : ℚ⸨X⸩) -
        q * S2 ((mOmegaMod4_4n_add_2_series ℚ : ℚ⟦X⟧) : ℚ⸨X⸩) :=
    theorem_thmain_genfun
  have hS2_even : ∀ (f : ℚ⸨X⸩) (m : ℤ), (S2 f).coeff (2 * m) = f.coeff m := fun f m ↦
    TauCeti.LaurentSeries.coeff_substAlgHom_X_pow_mul (by decide : (2 : ℕ) ≠ 0) f m
  have hS2_odd : ∀ (f : ℚ⸨X⸩) (d : ℤ), ¬ (2 : ℤ) ∣ d → (S2 f).coeff d = 0 := fun f d hd ↦
    TauCeti.LaurentSeries.coeff_substAlgHom_X_pow_of_not_dvd (by decide : (2 : ℕ) ≠ 0) f hd
  have hq : ∀ (f : ℚ⸨X⸩) (d : ℤ), (q * f).coeff d = f.coeff (d - 1) := fun f d ↦ by
    dsimp only [q]
    rw [HahnSeries.coeff_single_mul, one_mul]
  have hlhs : ∀ m : ℕ, ((ntDiffEvenSeries ℚ : ℚ⟦X⟧) : ℚ⸨X⸩).coeff (m : ℤ) =
      (Nat.Partition.beckNT 2 8 (2 * m) : ℚ) - (Nat.Partition.beckNT 6 8 (2 * m) : ℚ) :=
    fun m ↦ by
      rw [PowerSeries.coeff_coe, ite_eq_right (by omega), Int.natAbs_natCast,
        coeff_ntDiffEvenSeries]
  have hr0 : ∀ k : ℕ, ((mOmegaMod4_4n_series ℚ : ℚ⟦X⟧) : ℚ⸨X⸩).coeff (k : ℤ) =
      (Nat.Partition.beckMOmega 1 4 (4 * k) : ℚ) -
        (Nat.Partition.beckMOmega 3 4 (4 * k) : ℚ) := fun k ↦ by
    rw [PowerSeries.coeff_coe, ite_eq_right (by omega), Int.natAbs_natCast,
      coeff_mOmegaMod4_4n_series]
  have hr2 : ∀ k : ℕ, ((mOmegaMod4_4n_add_2_series ℚ : ℚ⟦X⟧) : ℚ⸨X⸩).coeff (k : ℤ) =
      (Nat.Partition.beckMOmega 1 4 (4 * k + 2) : ℚ) -
        (Nat.Partition.beckMOmega 3 4 (4 * k + 2) : ℚ) := fun k ↦ by
    rw [PowerSeries.coeff_coe, ite_eq_right (by omega), Int.natAbs_natCast,
      coeff_mOmegaMod4_4n_add_2_series]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hc := congrArg (fun f : ℚ⸨X⸩ ↦ f.coeff ((2 * k : ℕ) : ℤ)) hgf
    rw [HahnSeries.coeff_sub, hlhs (2 * k), Nat.cast_mul, Nat.cast_ofNat,
      hS2_even _ (k : ℤ), hr0 k, hq, show (2 : ℤ) * (k : ℤ) - 1 = 2 * k - 1 from rfl,
      hS2_odd _ _ (by omega), sub_zero, show 4 * k = 2 * (2 * k) by ring] at hc
    refine Int.cast_injective (α := ℚ) ?_
    push_cast
    rw [Even.neg_one_pow (even_two_mul k), one_mul]
    exact hc
  · have hc := congrArg (fun f : ℚ⸨X⸩ ↦ f.coeff ((2 * k + 1 : ℕ) : ℤ)) hgf
    rw [HahnSeries.coeff_sub, hlhs (2 * k + 1), Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one, hS2_odd _ _ (by omega), hq,
      show (2 : ℤ) * (k : ℤ) + 1 - 1 = (2 : ℤ) * (k : ℤ) by omega,
      hS2_even _ (k : ℤ), hr2 k, zero_sub, show 4 * k + 2 = 2 * (2 * k + 1) by ring] at hc
    refine Int.cast_injective (α := ℚ) ?_
    push_cast
    rw [Odd.neg_one_pow (by simp)]
    linarith [hc]

/-- **Conjecture 1.1 (`\label{c8}`, Mao's modulo-8 conjecture)** (`main.tex` lines 257–264):
For all $n \ge 0$,
$NT(2, 8, 4n) - NT(6, 8, 4n) = M_\omega(1, 4, 4n) - M_\omega(3, 4, 4n)$ and
$NT(6, 8, 4n + 2) - NT(2, 8, 4n + 2) = M_\omega(1, 4, 4n + 2) - M_\omega(3, 4, 4n + 2)$. -/
theorem conjecture_c8 (n : ℕ) :
    ((Nat.Partition.beckNT 2 8 (4 * n) : ℤ) - (Nat.Partition.beckNT 6 8 (4 * n) : ℤ) =
        (Nat.Partition.beckMOmega 1 4 (4 * n) : ℤ) -
          (Nat.Partition.beckMOmega 3 4 (4 * n) : ℤ)) ∧
      ((Nat.Partition.beckNT 6 8 (4 * n + 2) : ℤ) -
          (Nat.Partition.beckNT 2 8 (4 * n + 2) : ℤ) =
        (Nat.Partition.beckMOmega 1 4 (4 * n + 2) : ℤ) -
          (Nat.Partition.beckMOmega 3 4 (4 * n + 2) : ℤ)) := by
  refine ⟨?_, ?_⟩
  · have h := theorem_thmain (2 * n)
    rw [show 2 * (2 * n) = 4 * n by ring, Even.neg_one_pow (even_two_mul n), one_mul] at h
    exact h
  · have h := theorem_thmain (2 * n + 1)
    rw [show 2 * (2 * n + 1) = 4 * n + 2 by ring, Odd.neg_one_pow (by simp)] at h
    linarith

/-- Concrete non-vacuity witness for `theorem_thmain` (`n = 3`, partition size `2n = 6`) and
`conjecture_c8` (`n = 1`, partition size `4n + 2 = 6`), showing both sides evaluate to nonzero
values (`-2` vs `2`). -/
theorem thmain_c8_witness_six :
    (Nat.Partition.beckNT 2 8 6 : ℤ) - (Nat.Partition.beckNT 6 8 6 : ℤ) = -2 ∧
      (Nat.Partition.beckMOmega 1 4 6 : ℤ) - (Nat.Partition.beckMOmega 3 4 6 : ℤ) = 2 ∧
      ((Nat.Partition.beckNT 2 8 (2 * 3) : ℤ) - (Nat.Partition.beckNT 6 8 (2 * 3) : ℤ) =
        (-1 : ℤ) ^ 3 *
          ((Nat.Partition.beckMOmega 1 4 (2 * 3) : ℤ) -
            (Nat.Partition.beckMOmega 3 4 (2 * 3) : ℤ))) ∧
      ((Nat.Partition.beckNT 6 8 (4 * 1 + 2) : ℤ) -
          (Nat.Partition.beckNT 2 8 (4 * 1 + 2) : ℤ) =
        (Nat.Partition.beckMOmega 1 4 (4 * 1 + 2) : ℤ) -
          (Nat.Partition.beckMOmega 3 4 (4 * 1 + 2) : ℤ)) :=
  ⟨Nat.Partition.rank_crank_witnesses.2.2.2.1,
    Nat.Partition.rank_crank_witnesses.2.2.2.2, theorem_thmain 3, (conjecture_c8 1).2⟩

end Papers.arxiv_2307_09853
