module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Dan Zhang and Staal A. Vinterbo, "A New Family of Perfect Polyphase Sequences with Low
   Cross-Correlation", arXiv:2308.04837 (v1), https://arxiv.org/abs/2308.04837v1. Original
   paper copyright (c) 2023 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2308_04837.Correlation

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Welch and Sarwate Correlation Lower Bounds

First-principles proofs of the Welch lower bound on $R_{\max}$ and the Sarwate lower bound on $R_c$
for families of unit-modulus periodic sequences on $\mathbb{Z}/N\mathbb{Z}$:

1. **Welch lower bound**: `Papers.arxiv_2308_04837.welch_bound` proves
   $N \sqrt{(M - 1)/(MN - 1)} \le R_{\max}$ for every family of $M \ge 1$ unit-modulus sequences
   of period $N \ge 1$ with $MN > 1$.
2. **Sarwate lower bound**: `Papers.arxiv_2308_04837.sarwate_bound` proves $\sqrt{N} \le R_c$ for
   every family of $M \ge 2$ unit-modulus perfect sequences of period $N \ge 1$.

## Main declarations

* `Papers.arxiv_2308_04837.welch_bound`: Welch lower bound on $R_{\max}$.
* `Papers.arxiv_2308_04837.sarwate_bound`: Sarwate lower bound on $R_c$ for perfect sequences.

## Source correspondence

* Section 1 (`main-final.tex`, lines 129--135): all declarations
  in this module.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2308_04837

section WelchAndSarwate

private lemma ofReal_norm_sq_eq_mul_star (z : ℂ) :
    ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  change ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma sum_sq_norm_periodicCrossCorr_ge {N M : ℕ} [NeZero N]
    {S : Fin M → ZMod N → ℂ} (hS : ∀ i : Fin M, ∀ t : ZMod N, ‖S i t‖ = 1) :
    (M : ℝ) ^ 2 * (N : ℝ) ^ 2 ≤
      ∑ i : Fin M, ∑ j : Fin M, ∑ d : ZMod N, ‖periodicCrossCorr (S i) (S j) d‖ ^ 2 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  let w : Fin M × ZMod N → ZMod N → ℂ := fun p t ↦ S p.1 (t + p.2)
  have hinner : ∀ p q : Fin M × ZMod N,
      (∑ t : ZMod N, w p t * star (w q t)) = periodicCrossCorr (S p.1) (S q.1) (p.2 - q.2) := by
    rintro ⟨i, τ⟩ ⟨j, σ⟩
    rw [periodicCrossCorr_apply]
    refine Fintype.sum_equiv (Equiv.addRight σ) _ _ fun t ↦ ?_
    dsimp only [w]
    have hadd : (Equiv.addRight σ) t = t + σ := rfl
    rw [hadd]
    congr 2
    abel
  have hgram_eq :
      ((∑ p : Fin M × ZMod N, ∑ q : Fin M × ZMod N,
          ‖periodicCrossCorr (S p.1) (S q.1) (p.2 - q.2)‖ ^ 2 : ℝ) : ℂ) =
        ∑ t : ZMod N, ∑ u : ZMod N,
          (∑ p : Fin M × ZMod N, w p t * star (w p u)) *
            star (∑ q : Fin M × ZMod N, w q t * star (w q u)) := by
    push_cast
    have h1 : (∑ p : Fin M × ZMod N, ∑ q : Fin M × ZMod N,
          ((‖periodicCrossCorr (S p.1) (S q.1) (p.2 - q.2)‖ : ℂ) ^ 2)) =
        ∑ p : Fin M × ZMod N, ∑ q : Fin M × ZMod N,
          ∑ t : ZMod N, ∑ u : ZMod N,
            (w p t * star (w p u)) * star (w q t * star (w q u)) := by
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      have hsq : ((‖periodicCrossCorr (S p.1) (S q.1) (p.2 - q.2)‖ : ℂ) ^ 2) =
          periodicCrossCorr (S p.1) (S q.1) (p.2 - q.2) *
            star (periodicCrossCorr (S p.1) (S q.1) (p.2 - q.2)) := by
        simpa using ofReal_norm_sq_eq_mul_star (periodicCrossCorr (S p.1) (S q.1) (p.2 - q.2))
      rw [hsq, ← hinner p q, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [star_mul', star_mul', star_star]
      ring
    have h2 : (∑ t : ZMod N, ∑ u : ZMod N,
          (∑ p : Fin M × ZMod N, w p t * star (w p u)) *
            star (∑ q : Fin M × ZMod N, w q t * star (w q u))) =
        ∑ t : ZMod N, ∑ u : ZMod N,
          ∑ p : Fin M × ZMod N, ∑ q : Fin M × ZMod N,
            (w p t * star (w p u)) * star (w q t * star (w q u)) := by
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.mul_sum _ _ _
    rw [h1, h2]
    have hswap1 : ∀ p : Fin M × ZMod N,
        (∑ q : Fin M × ZMod N, ∑ t : ZMod N, ∑ u : ZMod N,
          (w p t * star (w p u)) * star (w q t * star (w q u))) =
        ∑ t : ZMod N, ∑ q : Fin M × ZMod N, ∑ u : ZMod N,
          (w p t * star (w p u)) * star (w q t * star (w q u)) :=
      fun _ ↦ Finset.sum_comm
    simp_rw [hswap1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hswap2 : ∀ p : Fin M × ZMod N,
        (∑ q : Fin M × ZMod N, ∑ u : ZMod N,
          (w p t * star (w p u)) * star (w q t * star (w q u))) =
        ∑ u : ZMod N, ∑ q : Fin M × ZMod N,
          (w p t * star (w p u)) * star (w q t * star (w q u)) :=
      fun _ ↦ Finset.sum_comm
    simp_rw [hswap2]
    exact Finset.sum_comm
  have hgram_real :
      (∑ p : Fin M × ZMod N, ∑ q : Fin M × ZMod N,
          ‖periodicCrossCorr (S p.1) (S q.1) (p.2 - q.2)‖ ^ 2) =
        ∑ t : ZMod N, ∑ u : ZMod N, ‖∑ p : Fin M × ZMod N, w p t * star (w p u)‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [hgram_eq]
    push_cast
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    simpa using (ofReal_norm_sq_eq_mul_star (∑ p : Fin M × ZMod N, w p t * star (w p u))).symm
  have hdiag_le :
      (M : ℝ) ^ 2 * (N : ℝ) ^ 3 ≤
        ∑ p : Fin M × ZMod N, ∑ q : Fin M × ZMod N,
          ‖periodicCrossCorr (S p.1) (S q.1) (p.2 - q.2)‖ ^ 2 := by
    rw [hgram_real]
    have h1 : ∀ t : ZMod N,
        ((M : ℝ) * (N : ℝ)) ^ 2 ≤ ‖∑ p : Fin M × ZMod N, w p t * star (w p t)‖ ^ 2 := by
      intro t
      have hterm : ∀ p : Fin M × ZMod N, w p t * star (w p t) = 1 := by
        intro p
        have h1' := ofReal_norm_sq_eq_mul_star (w p t)
        rw [hS p.1 (t + p.2), one_pow, Complex.ofReal_one] at h1'
        exact h1'.symm
      have hsum_t : (∑ p : Fin M × ZMod N, w p t * star (w p t)) =
          ((M * N : ℕ) : ℂ) := by
        rw [Finset.sum_congr rfl fun p _ ↦ hterm p, Finset.sum_const, Finset.card_univ,
          Fintype.card_prod, Fintype.card_fin, ZMod.card, nsmul_eq_mul, mul_one, Nat.cast_mul]
      rw [hsum_t, Complex.norm_natCast, Nat.cast_mul]
    have h2 : ∑ t : ZMod N, ‖∑ p : Fin M × ZMod N, w p t * star (w p t)‖ ^ 2 ≤
        ∑ t : ZMod N, ∑ u : ZMod N, ‖∑ p : Fin M × ZMod N, w p t * star (w p u)‖ ^ 2 := by
      refine Finset.sum_le_sum fun t _ ↦ ?_
      exact Finset.single_le_sum
        (fun (u : ZMod N) _ ↦ sq_nonneg ‖∑ p : Fin M × ZMod N, w p t * star (w p u)‖)
        (Finset.mem_univ t)
    calc (M : ℝ) ^ 2 * (N : ℝ) ^ 3
        = ∑ _t : ZMod N, ((M : ℝ) * (N : ℝ)) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
            ring
      _ ≤ ∑ t : ZMod N, ‖∑ p : Fin M × ZMod N, w p t * star (w p t)‖ ^ 2 :=
            Finset.sum_le_sum fun t _ ↦ h1 t
      _ ≤ ∑ t : ZMod N, ∑ u : ZMod N, ‖∑ p : Fin M × ZMod N, w p t * star (w p u)‖ ^ 2 := h2
  have hshift_eq :
      (∑ p : Fin M × ZMod N, ∑ q : Fin M × ZMod N,
          ‖periodicCrossCorr (S p.1) (S q.1) (p.2 - q.2)‖ ^ 2) =
        (N : ℝ) * ∑ i : Fin M, ∑ j : Fin M, ∑ d : ZMod N,
          ‖periodicCrossCorr (S i) (S j) d‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hinner_d :
        (∑ τ : ZMod N, ∑ σ : ZMod N, ‖periodicCrossCorr (S i) (S j) (τ - σ)‖ ^ 2) =
          (N : ℝ) * ∑ d : ZMod N, ‖periodicCrossCorr (S i) (S j) d‖ ^ 2 := by
      have hconst : ∀ τ : ZMod N,
          (∑ σ : ZMod N, ‖periodicCrossCorr (S i) (S j) (τ - σ)‖ ^ 2) =
            ∑ d : ZMod N, ‖periodicCrossCorr (S i) (S j) d‖ ^ 2 :=
        fun τ ↦ Fintype.sum_equiv (Equiv.subLeft τ) _ _ fun _ ↦ rfl
      simp only [hconst, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    exact hinner_d
  rw [hshift_eq] at hdiag_le
  have hmul : (N : ℝ) * ((M : ℝ) ^ 2 * (N : ℝ) ^ 2) ≤
      (N : ℝ) * ∑ i : Fin M, ∑ j : Fin M, ∑ d : ZMod N,
        ‖periodicCrossCorr (S i) (S j) d‖ ^ 2 := by
    calc (N : ℝ) * ((M : ℝ) ^ 2 * (N : ℝ) ^ 2) = (M : ℝ) ^ 2 * (N : ℝ) ^ 3 := by ring
      _ ≤ (N : ℝ) * ∑ i : Fin M, ∑ j : Fin M, ∑ d : ZMod N,
            ‖periodicCrossCorr (S i) (S j) d‖ ^ 2 := hdiag_le
  exact le_of_mul_le_mul_left hmul hN_pos

/-- **Welch lower bound**: for any family `S : Fin M → ZMod N → ℂ` of `M ≥ 1` unit-modulus
sequences of period `N ≥ 1` with `M * N > 1`, the maximum correlation magnitude `R_max = maxCorr S`
satisfies `N * Real.sqrt ((M - 1) / (M * N - 1)) ≤ maxCorr S`. -/
theorem welch_bound {N M : ℕ} [NeZero N] [NeZero M] {S : Fin M → ZMod N → ℂ}
    (hS : ∀ i : Fin M, ∀ t : ZMod N, ‖S i t‖ = 1) (hMN : 1 < M * N) :
    (N : ℝ) * Real.sqrt (((M : ℝ) - 1) / ((M : ℝ) * (N : ℝ) - 1)) ≤ maxCorr S := by
  have hsum := sum_sq_norm_periodicCrossCorr_ge hS
  have hRa_le : maxAutoCorr S ≤ maxCorr S := by
    rw [maxCorr_def]
    exact le_max_left _ _
  have hRc_le : maxCrossCorr S ≤ maxCorr S := by
    rw [maxCorr_def]
    exact le_max_right _ _
  have hRmax0 : 0 ≤ maxCorr S := le_trans (maxAutoCorr_nonneg S) hRa_le
  have hterm_le : ∀ (i j : Fin M) (d : ZMod N),
      ‖periodicCrossCorr (S i) (S j) d‖ ^ 2 ≤
        if i = j then (if d = 0 then (N : ℝ) ^ 2 else (maxCorr S) ^ 2) else (maxCorr S) ^ 2 := by
    intro i j d
    split_ifs with hij hd
    · subst hij hd
      rw [← periodicAutoCorr_def, periodicAutoCorr_zero_of_norm_eq_one (hS i), Complex.norm_natCast]
    · subst hij
      rw [← periodicAutoCorr_def]
      have hle : ‖periodicAutoCorr (S i) d‖ ≤ maxCorr S := by
        have hRa_le' := hRa_le
        rw [maxAutoCorr_def] at hRa_le'
        exact (le_csSup (bddAbove_autoCorrMagSet S)
          ((mem_autoCorrMagSet S _).mpr ⟨i, d, hd, rfl⟩)).trans hRa_le'
      exact sq_le_sq' (by linarith [norm_nonneg (periodicAutoCorr (S i) d)]) hle
    · have hle : ‖periodicCrossCorr (S i) (S j) d‖ ≤ maxCorr S :=
        (norm_periodicCrossCorr_le_maxCrossCorr S hij d).trans hRc_le
      exact sq_le_sq' (by linarith [norm_nonneg (periodicCrossCorr (S i) (S j) d)]) hle
  have hupper :
      (∑ i : Fin M, ∑ j : Fin M, ∑ d : ZMod N, ‖periodicCrossCorr (S i) (S j) d‖ ^ 2) ≤
        (M : ℝ) * (N : ℝ) ^ 2 + ((M : ℝ) * (N : ℝ) - 1) * (M : ℝ) * (maxCorr S) ^ 2 := by
    have hsplit :
        (∑ i : Fin M, ∑ j : Fin M, ∑ d : ZMod N,
          (if i = j then (if d = 0 then (N : ℝ) ^ 2 else (maxCorr S) ^ 2)
            else (maxCorr S) ^ 2)) =
          (M : ℝ) * (N : ℝ) ^ 2 + ((M : ℝ) * (N : ℝ) - 1) * (M : ℝ) * (maxCorr S) ^ 2 := by
      have hinner_i : ∀ i : Fin M,
          (∑ j : Fin M, ∑ d : ZMod N,
            (if i = j then (if d = 0 then (N : ℝ) ^ 2 else (maxCorr S) ^ 2)
              else (maxCorr S) ^ 2)) =
            (N : ℝ) ^ 2 + ((M : ℝ) * (N : ℝ) - 1) * (maxCorr S) ^ 2 := by
        intro i
        have hdiag_j :
            (∑ d : ZMod N, (if d = 0 then (N : ℝ) ^ 2 else (maxCorr S) ^ 2)) =
              (N : ℝ) ^ 2 + ((N : ℝ) - 1) * (maxCorr S) ^ 2 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod N))]
          simp only [↓reduceIte]
          have hoff : ∀ d ∈ Finset.univ.erase (0 : ZMod N),
              (if d = 0 then (N : ℝ) ^ 2 else (maxCorr S) ^ 2) = (maxCorr S) ^ 2 := by
            intro d hd
            have hd0 : d ≠ 0 := (Finset.mem_erase.mp hd).1
            simp [hd0]
          rw [Finset.sum_congr rfl hoff, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
            nsmul_eq_mul, Nat.cast_sub (NeZero.pos N), Nat.cast_one]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [↓reduceIte, hdiag_j]
        have hoff_j : ∀ j ∈ Finset.univ.erase i,
            (∑ d : ZMod N,
              (if i = j then (if d = 0 then (N : ℝ) ^ 2 else (maxCorr S) ^ 2)
                else (maxCorr S) ^ 2)) =
              (N : ℝ) * (maxCorr S) ^ 2 := by
          intro j hj
          have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          simp [hij]
        rw [Finset.sum_congr rfl hoff_j, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_sub (NeZero.pos M), Nat.cast_one]
        ring
      simp only [hinner_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    exact (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      Finset.sum_le_sum fun d _ ↦ hterm_le i j d).trans_eq hsplit
  have hden_pos : (0 : ℝ) < (M : ℝ) * (N : ℝ) - 1 := by
    have h1 : (1 : ℝ) < (M : ℝ) * (N : ℝ) := by exact_mod_cast hMN
    linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hsq_le : (N : ℝ) ^ 2 * (((M : ℝ) - 1) / ((M : ℝ) * (N : ℝ) - 1)) ≤ (maxCorr S) ^ 2 := by
    have hcomb := hsum.trans hupper
    have hdiv : (M : ℝ) * ((N : ℝ) ^ 2 * (((M : ℝ) - 1) / ((M : ℝ) * (N : ℝ) - 1))) ≤
        (M : ℝ) * (maxCorr S) ^ 2 := by
      have h1 : (M : ℝ) * ((N : ℝ) ^ 2 * (((M : ℝ) - 1) / ((M : ℝ) * (N : ℝ) - 1))) =
          ((M : ℝ) * (N : ℝ) ^ 2 * ((M : ℝ) - 1)) / ((M : ℝ) * (N : ℝ) - 1) := by ring
      rw [h1]
      exact (div_le_iff₀ hden_pos).mpr (by linarith)
    exact le_of_mul_le_mul_left hdiv hM_pos
  calc (N : ℝ) * Real.sqrt (((M : ℝ) - 1) / ((M : ℝ) * (N : ℝ) - 1))
      = Real.sqrt ((N : ℝ) ^ 2 * (((M : ℝ) - 1) / ((M : ℝ) * (N : ℝ) - 1))) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg N)]
    _ ≤ Real.sqrt ((maxCorr S) ^ 2) := Real.sqrt_le_sqrt hsq_le
    _ = maxCorr S := Real.sqrt_sq hRmax0

/-- **Sarwate lower bound for perfect sequences**: for any family `S : Fin M → ZMod N → ℂ` of
`M ≥ 2` unit-modulus perfect sequences of period `N ≥ 1`, `Real.sqrt N ≤ maxCrossCorr S`. -/
theorem sarwate_bound {N M : ℕ} [NeZero N] (hM : 2 ≤ M) {S : Fin M → ZMod N → ℂ}
    (hS : ∀ i : Fin M, ∀ t : ZMod N, ‖S i t‖ = 1)
    (hperf : ∀ i : Fin M, IsPerfectSequence (S i)) :
    Real.sqrt N ≤ maxCrossCorr S := by
  have : NeZero M := ⟨by omega⟩
  have hsum := sum_sq_norm_periodicCrossCorr_ge hS
  have hRc0 : 0 ≤ maxCrossCorr S := maxCrossCorr_nonneg S
  have hterm_le : ∀ (i j : Fin M) (d : ZMod N),
      ‖periodicCrossCorr (S i) (S j) d‖ ^ 2 ≤
        if i = j then (if d = 0 then (N : ℝ) ^ 2 else 0) else (maxCrossCorr S) ^ 2 := by
    intro i j d
    split_ifs with hij hd
    · subst hij hd
      rw [← periodicAutoCorr_def, periodicAutoCorr_zero_of_norm_eq_one (hS i), Complex.norm_natCast]
    · subst hij
      rw [← periodicAutoCorr_def, isPerfectSequence_iff.mp (hperf i) d hd, norm_zero, sq, mul_zero]
    · exact sq_le_sq' (by linarith [norm_nonneg (periodicCrossCorr (S i) (S j) d)])
        (norm_periodicCrossCorr_le_maxCrossCorr S hij d)
  have hupper :
      (∑ i : Fin M, ∑ j : Fin M, ∑ d : ZMod N, ‖periodicCrossCorr (S i) (S j) d‖ ^ 2) ≤
        (M : ℝ) * (N : ℝ) ^ 2 + (M : ℝ) * ((M : ℝ) - 1) * (N : ℝ) * (maxCrossCorr S) ^ 2 := by
    have hsplit :
        (∑ i : Fin M, ∑ j : Fin M, ∑ d : ZMod N,
          (if i = j then (if d = 0 then (N : ℝ) ^ 2 else 0) else (maxCrossCorr S) ^ 2)) =
          (M : ℝ) * (N : ℝ) ^ 2 + (M : ℝ) * ((M : ℝ) - 1) * (N : ℝ) * (maxCrossCorr S) ^ 2 := by
      have hinner_i : ∀ i : Fin M,
          (∑ j : Fin M, ∑ d : ZMod N,
            (if i = j then (if d = 0 then (N : ℝ) ^ 2 else 0) else (maxCrossCorr S) ^ 2)) =
            (N : ℝ) ^ 2 + ((M : ℝ) - 1) * (N : ℝ) * (maxCrossCorr S) ^ 2 := by
        intro i
        have hdiag_j : (∑ d : ZMod N, (if d = 0 then (N : ℝ) ^ 2 else (0 : ℝ))) = (N : ℝ) ^ 2 := by
          simp
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [↓reduceIte, hdiag_j]
        have hoff_j : ∀ j ∈ Finset.univ.erase i,
            (∑ d : ZMod N,
              (if i = j then (if d = 0 then (N : ℝ) ^ 2 else 0) else (maxCrossCorr S) ^ 2)) =
              (N : ℝ) * (maxCrossCorr S) ^ 2 := by
          intro j hj
          have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          simp [hij]
        rw [Finset.sum_congr rfl hoff_j, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
        ring
      simp only [hinner_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    exact (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      Finset.sum_le_sum fun d _ ↦ hterm_le i j d).trans_eq hsplit
  have hcomb := hsum.trans hupper
  have hMN_pos : (0 : ℝ) < (M : ℝ) * ((M : ℝ) - 1) * (N : ℝ) := by
    have hM1 : (0 : ℝ) < (M : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    have hM0 : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    positivity
  have hN_le : (N : ℝ) ≤ (maxCrossCorr S) ^ 2 := by
    have h1 : (M : ℝ) * ((M : ℝ) - 1) * (N : ℝ) * (N : ℝ) ≤
        (M : ℝ) * ((M : ℝ) - 1) * (N : ℝ) * (maxCrossCorr S) ^ 2 := by
      linarith
    exact le_of_mul_le_mul_left h1 hMN_pos
  calc Real.sqrt N ≤ Real.sqrt ((maxCrossCorr S) ^ 2) := Real.sqrt_le_sqrt hN_le
    _ = maxCrossCorr S := Real.sqrt_sq hRc0

end WelchAndSarwate

end Papers.arxiv_2308_04837
