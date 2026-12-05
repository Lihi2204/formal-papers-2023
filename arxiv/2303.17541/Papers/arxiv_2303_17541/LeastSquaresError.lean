module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Bartel, Fabian Taubert, "Nonlinear
   Approximation with Subsampled Rank-1 Lattices", arXiv:2303.17541v2,
   https://arxiv.org/abs/2303.17541v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_17541/README.md.
-/

public import Papers.arxiv_2303_17541.MatrixChernoffSubsampling
public import PaperLib.Probability.Concentration.Bennett

import PaperLib.Probability.Concentration.MatrixBernstein.HoeffdingComparison

/-!
# Least-Squares Error Bound on Subsampled Rank-1 Lattices

Proves Theorem II.2 of Bartel and Taubert: for any $f \in L^2(\mathbb{T}^d)$
with bounded truncation remainder $f - P_{I_M} f$, a reconstructing point set $\bm X_M$ for
$I_M$, and $\emptyset \neq I \subseteq I_M$, drawing $n \ge 12 |I|(\log |I| + t)$ points
independently and uniformly from $\bm X_M$ yields an $L^2(\mathbb{T}^d)$ least-squares error bound
holding with probability at least $1 - 2 e^{-t}$.

## Main declarations

- `Papers.arxiv_2303_17541.measureReal_lsqTrigApprox_error_le`: Theorem II.2, the probabilistic
  $L^2(\mathbb{T}^d)$ error estimate for discrete least-squares approximation `lsqTrigApprox` on
  i.i.d. uniform subsamples of a reconstructing rank-1 lattice.

## Source correspondence

- `paper_expand.tex` (`arXiv:2303.17541v2`):
  - Theorem II.2 (`\label{thm:err_est}`, lines 227–239) and Appendix A (lines 574–653):
    `Papers.arxiv_2303_17541.measureReal_lsqTrigApprox_error_le`.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped ComplexConjugate BigOperators Matrix MatrixOrder ComplexOrder ENNReal

open MeasureTheory Finset ProbabilityTheory

namespace Papers.arxiv_2303_17541

section LeastSquaresError

/-- A reconstructing point set `X_M` for a nonempty frequency set `I_M` (containing `I`) has
strictly positive cardinality `0 < M`. -/
private lemma pos_of_isReconstructingOn {d M : ℕ} {X_M : Fin M → UnitAddTorus (Fin d)}
    {I I_M : Finset (Fin d → ℤ)} (hrec : IsReconstructingOn X_M I_M) (hsub : I ⊆ I_M)
    (hI : I.Nonempty) : 0 < M := by
  obtain ⟨k₀, hk₀⟩ := hI
  have h0 : (0 : Fin d → ℤ) ∈ diffSet I_M := by
    simpa [sub_self] using sub_mem_diffSet (hsub hk₀) (hsub hk₀)
  have hquad := (isReconstructingOn_def X_M I_M).mp hrec 0 h0
  simp only [ite_true] at hquad
  refine Nat.pos_of_ne_zero fun hM ↦ ?_
  subst hM; simp at hquad

/-- Second error inequality in Theorem II.2 (lines 643–651): bounding `‖P_{I_M} f - P_I f‖_∞`
by `√|I_M \ I| * ‖f - P_I f‖_{L^2}`. -/
private lemma second_error_bound_le {d : ℕ} {I I_M : Finset (Fin d → ℤ)} (hsub : I ⊆ I_M)
    {f : UnitAddTorus (Fin d) → ℂ} (hf : MemLp f 2 (torusVolume d)) :
    (3 * l2Norm (fun x ↦ f x - fourierProj I f x) +
      Real.sqrt (2 / (9 * (I.card : ℝ))) *
        supNorm (fun x ↦ fourierProj I_M f x - fourierProj I f x)) ^ 2 +
      4 * supNorm (fun x ↦ f x - fourierProj I_M f x) ^ 2 ≤
    (3 + Real.sqrt (2 * ((I_M \ I).card : ℝ) / (9 * (I.card : ℝ)))) ^ 2 *
      l2NormSq (fun x ↦ f x - fourierProj I f x) +
      4 * supNorm (fun x ↦ f x - fourierProj I_M f x) ^ 2 := by
  set e1 := l2Norm (fun x ↦ f x - fourierProj I f x)
  set e2 := l2Norm (fun x ↦ fourierProj I_M f x - fourierProj I f x)
  set einf := supNorm (fun x ↦ fourierProj I_M f x - fourierProj I f x)
  have hcard1 : 0 ≤ ((I_M \ I).card : ℝ) := Nat.cast_nonneg _
  have hcard2 : 0 ≤ (2 / (9 * (I.card : ℝ))) := by positivity
  have heinf_sq : einf ^ 2 ≤ ((I_M \ I).card : ℝ) * e1 ^ 2 := by
    calc einf ^ 2
        ≤ ((I_M \ I).card : ℝ) * ∑ k ∈ I_M \ I, ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2 :=
          supNorm_fourierProj_sub_fourierProj_sq_le hsub f
      _ = ((I_M \ I).card : ℝ) * e2 ^ 2 := by
          rw [← l2NormSq_fourierProj_sub_fourierProj hsub f, l2Norm_sq]
      _ ≤ ((I_M \ I).card : ℝ) * e1 ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (l2Norm_nonneg _) (l2Norm_fourierProj_sub_le hsub hf) 2) hcard1
  have heinf_le : einf ≤ Real.sqrt ((I_M \ I).card : ℝ) * e1 := by
    have hsq : einf ^ 2 ≤ (Real.sqrt ((I_M \ I).card : ℝ) * e1) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hcard1]; exact heinf_sq
    exact (pow_le_pow_iff_left₀ (supNorm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (l2Norm_nonneg _)) (by decide : 2 ≠ 0)).mp hsq
  have hterm : Real.sqrt (2 / (9 * (I.card : ℝ))) * einf ≤
      Real.sqrt (2 * ((I_M \ I).card : ℝ) / (9 * (I.card : ℝ))) * e1 := by
    calc Real.sqrt (2 / (9 * (I.card : ℝ))) * einf
        ≤ (Real.sqrt (2 / (9 * (I.card : ℝ))) * Real.sqrt ((I_M \ I).card : ℝ)) * e1 := by
          linarith [mul_le_mul_of_nonneg_left heinf_le (Real.sqrt_nonneg (2 / (9 * (I.card : ℝ))))]
      _ = Real.sqrt (2 * ((I_M \ I).card : ℝ) / (9 * (I.card : ℝ))) * e1 := by
          rw [← Real.sqrt_mul hcard2]; congr 2; ring
  have hsq_main : (3 * e1 + Real.sqrt (2 / (9 * (I.card : ℝ))) * einf) ^ 2 ≤
      (3 + Real.sqrt (2 * ((I_M \ I).card : ℝ) / (9 * (I.card : ℝ)))) ^ 2 *
        l2NormSq (fun x ↦ f x - fourierProj I f x) := by
    have hnonneg : 0 ≤ 3 * e1 + Real.sqrt (2 / (9 * (I.card : ℝ))) * einf :=
      add_nonneg (mul_nonneg (by norm_num) (l2Norm_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (supNorm_nonneg _))
    calc (3 * e1 + Real.sqrt (2 / (9 * (I.card : ℝ))) * einf) ^ 2
        ≤ ((3 + Real.sqrt (2 * ((I_M \ I).card : ℝ) / (9 * (I.card : ℝ)))) * e1) ^ 2 :=
          pow_le_pow_left₀ hnonneg (by linarith) 2
      _ = (3 + Real.sqrt (2 * ((I_M \ I).card : ℝ) / (9 * (I.card : ℝ)))) ^ 2 *
            l2NormSq (fun x ↦ f x - fourierProj I f x) := by rw [mul_pow, l2Norm_sq]
  linarith

/-- Uniform supremum bound on the sampled truncation remainder `(4 / n) ∑ r ‖(f - P_{I_M} f)(X r)‖²`
(eq. 599). -/
private lemma tail_sample_sum_le_supNorm_sq {d n : ℕ} (hn : 0 < n)
    {f : UnitAddTorus (Fin d) → ℂ} {I_M : Finset (Fin d → ℤ)}
    (hf_bdd : BddAbove (Set.range fun x ↦ ‖f x - fourierProj I_M f x‖))
    (X : Fin n → UnitAddTorus (Fin d)) :
    (4 / (n : ℝ)) * ∑ r : Fin n, ‖f (X r) - fourierProj I_M f (X r)‖ ^ 2 ≤
      4 * supNorm (fun x ↦ f x - fourierProj I_M f x) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum : ∑ r : Fin n, ‖f (X r) - fourierProj I_M f (X r)‖ ^ 2 ≤
      (n : ℝ) * supNorm (fun x ↦ f x - fourierProj I_M f x) ^ 2 := by
    calc ∑ r : Fin n, ‖f (X r) - fourierProj I_M f (X r)‖ ^ 2
        ≤ ∑ _r : Fin n, supNorm (fun x ↦ f x - fourierProj I_M f x) ^ 2 :=
          Finset.sum_le_sum fun r _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le_supNorm hf_bdd (X r)) 2
      _ = (n : ℝ) * supNorm (fun x ↦ f x - fourierProj I_M f x) ^ 2 := by simp
  calc (4 / (n : ℝ)) * ∑ r : Fin n, ‖f (X r) - fourierProj I_M f (X r)‖ ^ 2
      ≤ (4 / (n : ℝ)) * ((n : ℝ) * supNorm (fun x ↦ f x - fourierProj I_M f x) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 4 * supNorm (fun x ↦ f x - fourierProj I_M f x) ^ 2 := by field_simp [hn_pos.ne']

/-- Numerical inequality `√5 + √(2 / 9) ≤ 3` used in eq. (639). -/
private lemma sqrt_five_add_sqrt_two_ninths_le_three :
    Real.sqrt 5 + Real.sqrt (2 / 9) ≤ 3 := by
  have hsq1 : (2 * Real.sqrt 5 * Real.sqrt (2 / 9)) ^ 2 ≤ (34 / 9 : ℝ) ^ 2 := by
    have : (2 * Real.sqrt 5 * Real.sqrt (2 / 9)) ^ 2 = 4 * 5 * (2 / 9) := by
      calc (2 * Real.sqrt 5 * Real.sqrt (2 / 9)) ^ 2
          = 4 * Real.sqrt 5 ^ 2 * Real.sqrt (2 / 9) ^ 2 := by ring
        _ = 4 * 5 * (2 / 9) := by rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    linarith
  have hprod : 2 * Real.sqrt 5 * Real.sqrt (2 / 9) ≤ 34 / 9 :=
    (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : 2 ≠ 0)).mp hsq1
  have hsq_sum : (Real.sqrt 5 + Real.sqrt (2 / 9)) ^ 2 ≤ (3 : ℝ) ^ 2 := by
    calc (Real.sqrt 5 + Real.sqrt (2 / 9)) ^ 2
        = Real.sqrt 5 ^ 2 + 2 * Real.sqrt 5 * Real.sqrt (2 / 9) + Real.sqrt (2 / 9) ^ 2 := by ring
      _ = 5 + 2 * Real.sqrt 5 * Real.sqrt (2 / 9) + 2 / 9 := by
          rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      _ ≤ (3 : ℝ) ^ 2 := by linarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : 2 ≠ 0)).mp hsq_sum

/-- Oversampling bound `8 * t / (3 * n) ≤ 2 / (9 * |I|)` from
`12 * |I| * (log |I| + t) ≤ n` (line 636). -/
private lemma eight_t_div_three_n_le {d n : ℕ} {I : Finset (Fin d → ℤ)} (hI : I.Nonempty)
    (hn : 0 < n) {t : ℝ}
    (hn_bound : 12 * (I.card : ℝ) * (Real.log (I.card : ℝ) + t) ≤ (n : ℝ)) :
    8 * t / (3 * (n : ℝ)) ≤ 2 / (9 * (I.card : ℝ)) := by
  have hcard1 : (1 : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast Finset.one_le_card.mpr hI
  have hcard_pos : (0 : ℝ) < (I.card : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog : 0 ≤ Real.log (I.card : ℝ) := Real.log_nonneg hcard1
  have h12 : 12 * (I.card : ℝ) * t ≤ (n : ℝ) := by nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Algebraic reduction from Bernstein's empirical average bound to the first error bound in
Theorem II.2 (lines 625–642). -/
private lemma bernstein_algebraic_bound {d n : ℕ} {I I_M : Finset (Fin d → ℤ)} (hsub : I ⊆ I_M)
    (hI : I.Nonempty) {f : UnitAddTorus (Fin d) → ℂ} (hf : MemLp f 2 (torusVolume d))
    (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    (hn_bound : 12 * (I.card : ℝ) * (Real.log (I.card : ℝ) + t) ≤ (n : ℝ))
    (X : Fin n → UnitAddTorus (Fin d))
    (hconc :
      let g := fun x ↦ fourierProj I_M f x - fourierProj I f x
      ∑ r : Fin n, (‖g (X r)‖ ^ 2 - l2NormSq g) ≤
        (2 * t / 3) * (supNorm g + l2Norm g) ^ 2 +
          Real.sqrt (2 * t * ((n : ℝ) * (l2NormSq g * (supNorm g + l2Norm g) ^ 2)))) :
    l2NormSq (fun x ↦ f x - fourierProj I f x) +
      (4 / (n : ℝ)) * ∑ r : Fin n, ‖fourierProj I f (X r) - fourierProj I_M f (X r)‖ ^ 2 ≤
    (3 * l2Norm (fun x ↦ f x - fourierProj I f x) +
      Real.sqrt (2 / (9 * (I.card : ℝ))) *
        supNorm (fun x ↦ fourierProj I_M f x - fourierProj I f x)) ^ 2 := by
  dsimp only at hconc
  set g := fun x ↦ fourierProj I_M f x - fourierProj I f x
  set E2 := l2NormSq g
  set Eg := l2Norm g
  set Einf := supNorm g
  set B := (Einf + Eg) ^ 2
  set e1 := l2Norm (fun x ↦ f x - fourierProj I f x)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcard1 : (1 : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast Finset.one_le_card.mpr hI
  have hEg_nonneg : 0 ≤ Eg := l2Norm_nonneg g
  have hEinf_nonneg : 0 ≤ Einf := supNorm_nonneg g
  have he1_nonneg : 0 ≤ e1 := l2Norm_nonneg _
  have hEg_le : Eg ≤ e1 := l2Norm_fourierProj_sub_le hsub hf
  have hE2_le : E2 ≤ e1 ^ 2 := by
    dsimp only [E2, Eg]
    rw [← l2Norm_sq g]
    exact pow_le_pow_left₀ hEg_nonneg hEg_le 2
  have hsum_eq : ∑ r : Fin n, ‖fourierProj I f (X r) - fourierProj I_M f (X r)‖ ^ 2 =
      ∑ r : Fin n, ‖g (X r)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [norm_sub_rev]
  have hsum_le : ∑ r : Fin n, ‖g (X r)‖ ^ 2 ≤
      (n : ℝ) * E2 + (2 * t / 3) * B +
        Real.sqrt (2 * t * ((n : ℝ) * (E2 * B))) := by
    have hsplit : ∑ r : Fin n, (‖g (X r)‖ ^ 2 - E2) =
        (∑ r : Fin n, ‖g (X r)‖ ^ 2) - (n : ℝ) * E2 := by
      simp [Finset.sum_sub_distrib]
    linarith
  have hsqrt_v : (4 / (n : ℝ)) * Real.sqrt (2 * t * ((n : ℝ) * (E2 * B))) =
      2 * Real.sqrt (8 * t / (n : ℝ)) * Eg * (Einf + Eg) := by
    have hnonneg_l : 0 ≤ (4 / (n : ℝ)) * Real.sqrt (2 * t * ((n : ℝ) * (E2 * B))) := by
      positivity
    have hnonneg_r : 0 ≤ 2 * Real.sqrt (8 * t / (n : ℝ)) * Eg * (Einf + Eg) := by positivity
    have hsq_eq : ((4 / (n : ℝ)) * Real.sqrt (2 * t * ((n : ℝ) * (E2 * B)))) ^ 2 =
        (2 * Real.sqrt (8 * t / (n : ℝ)) * Eg * (Einf + Eg)) ^ 2 := by
      have harg1 : 0 ≤ 2 * t * ((n : ℝ) * (E2 * B)) := by
        have : 0 ≤ E2 := l2NormSq_nonneg g
        positivity
      have harg2 : 0 ≤ 8 * t / (n : ℝ) := by positivity
      rw [mul_pow, Real.sq_sqrt harg1, mul_pow, mul_pow, mul_pow, Real.sq_sqrt harg2]
      have hE2_sq : E2 = Eg ^ 2 := (l2Norm_sq g).symm
      rw [hE2_sq]
      dsimp only [B]
      field_simp [hn_pos.ne']
      ring
    exact le_antisymm
      ((pow_le_pow_iff_left₀ hnonneg_l hnonneg_r (by decide : 2 ≠ 0)).mp hsq_eq.le)
      ((pow_le_pow_iff_left₀ hnonneg_r hnonneg_l (by decide : 2 ≠ 0)).mp hsq_eq.symm.le)
  have hscaled : (4 / (n : ℝ)) * ∑ r : Fin n, ‖g (X r)‖ ^ 2 ≤
      4 * E2 + (8 * t / (3 * (n : ℝ))) * B +
        2 * Real.sqrt (8 * t / (n : ℝ)) * Eg * (Einf + Eg) := by
    calc (4 / (n : ℝ)) * ∑ r : Fin n, ‖g (X r)‖ ^ 2
        ≤ (4 / (n : ℝ)) * ((n : ℝ) * E2 + (2 * t / 3) * B +
            Real.sqrt (2 * t * ((n : ℝ) * (E2 * B)))) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 4 * E2 + (8 * t / (3 * (n : ℝ))) * B +
            (4 / (n : ℝ)) * Real.sqrt (2 * t * ((n : ℝ) * (E2 * B))) := by
          field_simp [hn_pos.ne']
          ring
      _ = 4 * E2 + (8 * t / (3 * (n : ℝ))) * B +
            2 * Real.sqrt (8 * t / (n : ℝ)) * Eg * (Einf + Eg) := by
          rw [hsqrt_v]
  have hB_le : B ≤ (Einf + e1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hcross_le : 2 * Real.sqrt (8 * t / (n : ℝ)) * Eg * (Einf + Eg) ≤
      2 * (Real.sqrt 5 * Real.sqrt (8 * t / (3 * (n : ℝ)))) * e1 * (Einf + e1) := by
    have hsqrt_le : Real.sqrt (8 * t / (n : ℝ)) ≤
        Real.sqrt 5 * Real.sqrt (8 * t / (3 * (n : ℝ))) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5)]
      refine Real.sqrt_le_sqrt ?_
      have h5 : 5 * (8 * t / (3 * (n : ℝ))) = 40 * t / (3 * (n : ℝ)) := by ring
      rw [h5, div_le_div_iff₀ hn_pos (by positivity)]
      nlinarith
    have h1 : 2 * Real.sqrt (8 * t / (n : ℝ)) * Eg ≤
        2 * (Real.sqrt 5 * Real.sqrt (8 * t / (3 * (n : ℝ)))) * e1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)) hEg_le
        hEg_nonneg (by positivity)
    exact mul_le_mul h1 (by linarith) (by positivity) (by positivity)
  have hstep1 : l2NormSq (fun x ↦ f x - fourierProj I f x) +
      (4 / (n : ℝ)) * ∑ r : Fin n, ‖fourierProj I f (X r) - fourierProj I_M f (X r)‖ ^ 2 ≤
      (Real.sqrt 5 * e1 + Real.sqrt (8 * t / (3 * (n : ℝ))) * (Einf + e1)) ^ 2 := by
    rw [hsum_eq, ← l2Norm_sq (fun x ↦ f x - fourierProj I f x)]
    have hB_term : (8 * t / (3 * (n : ℝ))) * B ≤ (8 * t / (3 * (n : ℝ))) * (Einf + e1) ^ 2 :=
      mul_le_mul_of_nonneg_left hB_le (by positivity)
    have hsq_expand : (Real.sqrt 5 * e1 + Real.sqrt (8 * t / (3 * (n : ℝ))) * (Einf + e1)) ^ 2 =
        5 * e1 ^ 2 + (8 * t / (3 * (n : ℝ))) * (Einf + e1) ^ 2 +
          2 * (Real.sqrt 5 * Real.sqrt (8 * t / (3 * (n : ℝ)))) * e1 * (Einf + e1) := by
      calc (Real.sqrt 5 * e1 + Real.sqrt (8 * t / (3 * (n : ℝ))) * (Einf + e1)) ^ 2
          = Real.sqrt 5 ^ 2 * e1 ^ 2 +
              Real.sqrt (8 * t / (3 * (n : ℝ))) ^ 2 * (Einf + e1) ^ 2 +
              2 * (Real.sqrt 5 * Real.sqrt (8 * t / (3 * (n : ℝ)))) * e1 * (Einf + e1) := by ring
        _ = 5 * e1 ^ 2 + (8 * t / (3 * (n : ℝ))) * (Einf + e1) ^ 2 +
              2 * (Real.sqrt 5 * Real.sqrt (8 * t / (3 * (n : ℝ)))) * e1 * (Einf + e1) := by
            rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
    linarith
  have hrate : Real.sqrt (8 * t / (3 * (n : ℝ))) ≤ Real.sqrt (2 / (9 * (I.card : ℝ))) :=
    Real.sqrt_le_sqrt (eight_t_div_three_n_le hI hn hn_bound)
  have hrate2 : Real.sqrt (2 / (9 * (I.card : ℝ))) ≤ Real.sqrt (2 / 9) := by
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hlin2 : Real.sqrt 5 * e1 + Real.sqrt (8 * t / (3 * (n : ℝ))) * (Einf + e1) ≤
      3 * e1 + Real.sqrt (2 / (9 * (I.card : ℝ))) * Einf := by
    have h1 : Real.sqrt (8 * t / (3 * (n : ℝ))) * (Einf + e1) ≤
        Real.sqrt (2 / (9 * (I.card : ℝ))) * (Einf + e1) :=
      mul_le_mul_of_nonneg_right hrate (by positivity)
    have hsum_le3 : Real.sqrt 5 + Real.sqrt (2 / (9 * (I.card : ℝ))) ≤ 3 :=
      (add_le_add_right hrate2 (Real.sqrt 5)).trans sqrt_five_add_sqrt_two_ninths_le_three
    have h2 : (Real.sqrt 5 + Real.sqrt (2 / (9 * (I.card : ℝ)))) * e1 ≤ 3 * e1 :=
      mul_le_mul_of_nonneg_right hsum_le3 he1_nonneg
    linarith
  exact hstep1.trans (pow_le_pow_left₀ (by positivity) hlin2 2)

/-- Bernstein-type upper tail bound via Bennett's inequality using an upper bound `v` on the
sum of variances (avoiding any lower bound requirement on the actual variance sum). -/
private lemma bennett_upper_tail_of_upper_bounds {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Fin n → Ω → ℝ}
    (hind : ProbabilityTheory.iIndepFun ξ μ) (hξ : ∀ r : Fin n, MemLp (ξ r) 2 μ)
    (hmean : ∀ r : Fin n, μ[ξ r] = 0) {B v t : ℝ}
    (hb : ∀ r : Fin n, ∀ᵐ ω ∂μ, ξ r ω ≤ B) (hb_pos : 0 < B)
    (hv_bound : ∑ r : Fin n, ∫ ω, ξ r ω ^ 2 ∂μ ≤ v) (hv_pos : 0 < v) (ht : 0 < t) :
    μ.real {ω | (2 * t / 3) * B + Real.sqrt (2 * t * v) ≤ ∑ r : Fin n, ξ r ω} ≤
      Real.exp (-t) := by
  set ε := (2 * t / 3) * B + Real.sqrt (2 * t * v)
  have hε : 0 ≤ ε := by positivity
  set u := B * ε / v
  have hu : 0 ≤ u := by positivity
  set s := Real.log (1 + u) / B
  have hs : 0 ≤ s := div_nonneg (Real.log_nonneg (by linarith)) hb_pos.le
  have hS_le : ∀ᵐ ω ∂μ, ∑ r : Fin n, ξ r ω ≤ (n : ℝ) * B := by
    filter_upwards [(Filter.eventually_all_finset Finset.univ).2 fun r _ ↦ hb r] with ω hω
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun r ↦ ξ r ω) B hω
  have hS_meas : AEMeasurable (fun ω ↦ ∑ r : Fin n, ξ r ω) μ :=
    Finset.aemeasurable_fun_sum Finset.univ fun r _ ↦ (hξ r).aestronglyMeasurable.aemeasurable
  have hv_le : ((∑ r : Fin n, ∫ ω, ξ r ω ^ 2 ∂μ) / B ^ 2) * bennettPhi (s * B) ≤
      (v / B ^ 2) * bennettPhi (s * B) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hv_bound (sq_nonneg B))
      (bennettPhi_nonneg _)
  have hbennett : μ.real {ω | ε ≤ ∑ r : Fin n, ξ r ω} ≤
      Real.exp (-(v / B ^ 2) * bennettRate u) := by
    calc μ.real {ω | ε ≤ ∑ r : Fin n, ξ r ω}
        ≤ Real.exp (-s * ε) * mgf (fun ω ↦ ∑ r : Fin n, ξ r ω) μ s :=
          measure_ge_le_exp_mul_mgf ε hs (integrable_exp_mul_of_le s _ hs hS_meas hS_le)
      _ ≤ Real.exp (-s * ε) *
            Real.exp (((∑ r : Fin n, ∫ ω, ξ r ω ^ 2 ∂μ) / B ^ 2) * bennettPhi (s * B)) := by
          gcongr
          exact hind.mgf_sum_le_exp_bennettPhi (fun r _ ↦ hξ r) (fun r _ ↦ hmean r)
            (fun r _ ↦ hb r) hb_pos hs
      _ ≤ Real.exp (-s * ε) * Real.exp ((v / B ^ 2) * bennettPhi (s * B)) := by gcongr
      _ = Real.exp (-(v / B ^ 2) * bennettRate u) := by
          rw [← Real.exp_add]
          congr 1
          have hsb : s * B = Real.log (1 + u) := div_mul_cancel₀ _ hb_pos.ne'
          have hse : s * ε = (v / B ^ 2) * (Real.log (1 + u) * u) := by
            dsimp only [s, u]
            field_simp [hb_pos.ne', hv_pos.ne']
          have hdual := mul_sub_bennettPhi_log_one_add (u := u) (by linarith)
          rw [hsb, neg_mul, hse, ← hdual]
          ring
  have hbernstein : Real.exp (-(v / B ^ 2) * bennettRate u) ≤
      Real.exp (-ε ^ 2 / (2 * (v + B * ε / 3))) :=
    exp_neg_bennettRate_le_exp_neg_bernstein hb_pos hv_pos hε
  have hexp_le : -ε ^ 2 / (2 * (v + B * ε / 3)) ≤ -t := by
    have hden : 0 < 2 * (v + B * ε / 3) := by positivity
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ hden]
    have hsqrt_sq : Real.sqrt (2 * t * v) ^ 2 = 2 * t * v := Real.sq_sqrt (by positivity)
    have hcross : 0 ≤ ((2 * t / 3) * B) * Real.sqrt (2 * t * v) := by positivity
    have hε_sq : ε ^ 2 =
        2 * t * v + 2 * ((2 * t / 3) * B) * Real.sqrt (2 * t * v) + ((2 * t / 3) * B) ^ 2 := by
      dsimp only [ε]; linear_combination hsqrt_sq
    have hrhs : t * (2 * (v + B * ε / 3)) =
        2 * t * v + ((2 * t / 3) * B) * Real.sqrt (2 * t * v) + ((2 * t / 3) * B) ^ 2 := by
      dsimp only [ε]; ring
    linarith
  exact hbennett.trans (hbernstein.trans (Real.exp_le_exp.mpr hexp_le))

/-- Upper-tail concentration for the subsampled empirical energy of `P_{I_M} f - P_I f` when
`0 < l2NormSq (P_{I_M} f - P_I f)`. -/
private lemma subsampled_difference_concentration {d M n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : UnitAddTorus (Fin d) → ℂ}
    {X_M : Fin M → UnitAddTorus (Fin d)} {I I_M : Finset (Fin d → ℤ)}
    (hrec : IsReconstructingOn X_M I_M) (hsub : I ⊆ I_M) (hI : I.Nonempty)
    (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {idx : Fin n → Ω → Fin M} (hind : ProbabilityTheory.iIndepFun idx μ)
    (hunif : ∀ r : Fin n, ProbabilityTheory.IsUniformFintype (idx r) μ)
    (hE2_pos : 0 < l2NormSq (fun x ↦ fourierProj I_M f x - fourierProj I f x)) :
    let g := fun x ↦ fourierProj I_M f x - fourierProj I f x
    let B := (supNorm g + l2Norm g) ^ 2
    let v := (n : ℝ) * (l2NormSq g * B)
    μ.real {ω | (2 * t / 3) * B + Real.sqrt (2 * t * v) ≤
      ∑ r : Fin n, (‖g (X_M (idx r ω))‖ ^ 2 - l2NormSq g)} ≤ Real.exp (-t) := by
  dsimp only
  set g := fun x ↦ fourierProj I_M f x - fourierProj I f x
  set E2 := l2NormSq g
  set Eg := l2Norm g
  set Einf := supNorm g
  set B := (Einf + Eg) ^ 2
  set v := (n : ℝ) * (E2 * B)
  have hM_real_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (pos_of_isReconstructingOn hrec hsub hI)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hEg_nonneg : 0 ≤ Eg := l2Norm_nonneg g
  have hEinf_nonneg : 0 ≤ Einf := supNorm_nonneg g
  have hB_ge_Einf : Einf ^ 2 ≤ B := by dsimp only [B]; nlinarith
  have hB_pos : 0 < B := by
    have hE2_eq : E2 = Eg ^ 2 := (l2Norm_sq g).symm
    have : E2 ≤ B := by rw [hE2_eq]; dsimp only [B]; nlinarith
    linarith
  have hv_pos : 0 < v := by positivity
  have hg_bdd : BddAbove (Set.range fun x ↦ ‖g x‖) :=
    bddAbove_norm_range_continuousMap (fourierProj I_M f - fourierProj I f)
  have hg_le : ∀ x : UnitAddTorus (Fin d), ‖g x‖ ^ 2 ≤ Einf ^ 2 := fun x ↦
    pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le_supNorm hg_bdd x) 2
  set φ : Fin M → ℝ := fun j ↦ ‖g (X_M j)‖ ^ 2 - E2
  set ξ : Fin n → Ω → ℝ := fun r ω ↦ φ (idx r ω)
  have hξ_ind : ProbabilityTheory.iIndepFun ξ μ :=
    hind.comp (fun _ ↦ φ) (fun _ ↦ Measurable.of_discrete)
  have hξ_meas : ∀ r : Fin n, Measurable (ξ r) := fun r ↦
    (Measurable.of_discrete (f := φ)).comp (hunif r).measurable_of_discrete
  have hξ_ub : ∀ r : Fin n, ∀ ω : Ω, ξ r ω ≤ B := fun r ω ↦ by
    have h1 := hg_le (X_M (idx r ω)); dsimp only [ξ, φ]; linarith
  have hξ_memLp : ∀ r : Fin n, MemLp (ξ r) 2 μ := fun r ↦ by
    refine MemLp.of_bound (hξ_meas r).aestronglyMeasurable (max E2 B)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, (hξ_ub r ω).trans (le_max_right _ _)⟩
    have h0 : 0 ≤ ‖g (X_M (idx r ω))‖ ^ 2 := sq_nonneg _
    have hmin : -max E2 B ≤ -E2 := neg_le_neg (le_max_left _ _)
    dsimp only [ξ, φ]
    linarith
  have havg : ((M : ℝ)⁻¹) * ∑ j : Fin M, ‖g (X_M j)‖ ^ 2 = E2 :=
    IsReconstructingOn.average_norm_sq_fourierProj_sub hrec hsub f
  have hξ_mean : ∀ r : Fin n, μ[ξ r] = 0 := fun r ↦ by
    rw [(hunif r).integral_comp φ]
    simp only [smul_eq_mul, φ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    calc ((M : ℝ)⁻¹) * ((∑ j : Fin M, ‖g (X_M j)‖ ^ 2) - (M : ℝ) * E2)
        = (((M : ℝ)⁻¹) * ∑ j : Fin M, ‖g (X_M j)‖ ^ 2) - E2 := by field_simp [hM_real_pos.ne']
      _ = E2 - E2 := by rw [havg]
      _ = 0 := sub_self _
  have hξ_sq : ∀ r : Fin n, ∫ ω, ξ r ω ^ 2 ∂μ ≤ E2 * B := fun r ↦ by
    have hint4 : Integrable (fun ω ↦ ‖g (X_M (idx r ω))‖ ^ 4) μ :=
      (hunif r).integrable_comp (fun j : Fin M ↦ ‖g (X_M j)‖ ^ 4)
    have hint2 : Integrable (fun ω ↦ ‖g (X_M (idx r ω))‖ ^ 2) μ :=
      (hunif r).integrable_comp (fun j : Fin M ↦ ‖g (X_M j)‖ ^ 2)
    have hrew : (fun ω ↦ ξ r ω ^ 2) =
        fun ω ↦ (‖g (X_M (idx r ω))‖ ^ 4 - 2 * E2 * ‖g (X_M (idx r ω))‖ ^ 2) + E2 ^ 2 := by
      ext ω; dsimp only [ξ, φ]; ring
    have hint_diff : Integrable
        (fun ω ↦ ‖g (X_M (idx r ω))‖ ^ 4 - 2 * E2 * ‖g (X_M (idx r ω))‖ ^ 2) μ :=
      hint4.sub (hint2.const_mul (2 * E2))
    rw [hrew, integral_add hint_diff (integrable_const (E2 ^ 2)),
      integral_sub hint4 (hint2.const_mul (2 * E2)), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    have h2_eq : ∫ ω, ‖g (X_M (idx r ω))‖ ^ 2 ∂μ = E2 := by
      rw [(hunif r).integral_comp (fun j : Fin M ↦ ‖g (X_M j)‖ ^ 2)]
      simpa [smul_eq_mul] using havg
    have h4_le : ∫ ω, ‖g (X_M (idx r ω))‖ ^ 4 ∂μ ≤ Einf ^ 2 * E2 := by
      calc ∫ ω, ‖g (X_M (idx r ω))‖ ^ 4 ∂μ
          ≤ ∫ ω, Einf ^ 2 * ‖g (X_M (idx r ω))‖ ^ 2 ∂μ :=
            integral_mono hint4 (hint2.const_mul (Einf ^ 2)) fun ω ↦ by
              calc ‖g (X_M (idx r ω))‖ ^ 4
                  = ‖g (X_M (idx r ω))‖ ^ 2 * ‖g (X_M (idx r ω))‖ ^ 2 := by ring
                _ ≤ Einf ^ 2 * ‖g (X_M (idx r ω))‖ ^ 2 :=
                    mul_le_mul_of_nonneg_right (hg_le _) (sq_nonneg _)
        _ = Einf ^ 2 * ∫ ω, ‖g (X_M (idx r ω))‖ ^ 2 ∂μ := integral_const_mul _ _
        _ = Einf ^ 2 * E2 := by rw [h2_eq]
    rw [h2_eq]
    nlinarith
  have hv_bound : ∑ r : Fin n, ∫ ω, ξ r ω ^ 2 ∂μ ≤ v := by
    calc ∑ r : Fin n, ∫ ω, ξ r ω ^ 2 ∂μ
        ≤ ∑ _r : Fin n, E2 * B := Finset.sum_le_sum fun r _ ↦ hξ_sq r
      _ = v := by simp [v]
  exact bennett_upper_tail_of_upper_bounds hξ_ind hξ_memLp hξ_mean
    (fun r ↦ Filter.Eventually.of_forall (hξ_ub r)) hB_pos hv_bound hv_pos ht

/-- **Theorem II.2**: $L^2$-error bound for discrete least-squares
approximation `lsqTrigApprox` on an i.i.d. uniform subsample of size `n` drawn from a
reconstructing rank-1 lattice `X_M` for `I_M`, with `∅ ≠ I ⊆ I_M`, `t > 0`, and
`12 * |I| * (log |I| + t) ≤ n`. Holds with probability at least `1 - 2 * exp (-t)`. -/
theorem measureReal_lsqTrigApprox_error_le {d M n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : UnitAddTorus (Fin d) → ℂ} (hf : MemLp f 2 (torusVolume d))
    {X_M : Fin M → UnitAddTorus (Fin d)} {I I_M : Finset (Fin d → ℤ)}
    (hf_bdd : BddAbove (Set.range fun x ↦ ‖f x - fourierProj I_M f x‖))
    (hrec : IsReconstructingOn X_M I_M) (hsub : I ⊆ I_M) (hI : I.Nonempty)
    {t : ℝ} (ht : 0 < t)
    (hn_bound : 12 * (I.card : ℝ) * (Real.log (I.card : ℝ) + t) ≤ (n : ℝ))
    {idx : Fin n → Ω → Fin M} (hind : ProbabilityTheory.iIndepFun idx μ)
    (hunif : ∀ r : Fin n, ProbabilityTheory.IsUniformFintype (idx r) μ) :
    1 - 2 * Real.exp (-t) ≤
      μ.real {ω |
        let X := fun r ↦ X_M (idx r ω)
        l2NormSq (fun x ↦ f x - lsqTrigApprox I X f x) ≤
          (3 * l2Norm (fun x ↦ f x - fourierProj I f x) +
            Real.sqrt (2 / (9 * (I.card : ℝ))) *
              supNorm (fun x ↦ fourierProj I_M f x - fourierProj I f x)) ^ 2 +
            4 * supNorm (fun x ↦ f x - fourierProj I_M f x) ^ 2 ∧
        l2NormSq (fun x ↦ f x - lsqTrigApprox I X f x) ≤
          (3 + Real.sqrt (2 * ((I_M \ I).card : ℝ) / (9 * (I.card : ℝ)))) ^ 2 *
            l2NormSq (fun x ↦ f x - fourierProj I f x) +
            4 * supNorm (fun x ↦ f x - fourierProj I_M f x) ^ 2} := by
  have hn : 0 < n := by
    have h1 : (1 : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast Finset.one_le_card.mpr hI
    have hlog : 0 ≤ Real.log (I.card : ℝ) := Real.log_nonneg h1
    have hpos : 0 < 12 * (I.card : ℝ) * (Real.log (I.card : ℝ) + t) :=
      mul_pos (by linarith) (by linarith)
    exact Nat.cast_pos.mp (hpos.trans_le hn_bound)
  set g := fun x ↦ fourierProj I_M f x - fourierProj I f x
  set B := (supNorm g + l2Norm g) ^ 2
  set S_good : Set (Fin n → Fin M) := {σ |
    let X := fun r ↦ X_M (σ r)
    l2NormSq (fun x ↦ f x - lsqTrigApprox I X f x) ≤
      (3 * l2Norm (fun x ↦ f x - fourierProj I f x) +
        Real.sqrt (2 / (9 * (I.card : ℝ))) * supNorm g) ^ 2 +
        4 * supNorm (fun x ↦ f x - fourierProj I_M f x) ^ 2 ∧
    l2NormSq (fun x ↦ f x - lsqTrigApprox I X f x) ≤
      (3 + Real.sqrt (2 * ((I_M \ I).card : ℝ) / (9 * (I.card : ℝ)))) ^ 2 *
        l2NormSq (fun x ↦ f x - fourierProj I f x) +
        4 * supNorm (fun x ↦ f x - fourierProj I_M f x) ^ 2}
  set S_loew : Set (Fin n → Fin M) := {σ |
    Complex.ofReal ((n : ℝ) / 2) • (1 : Matrix I I ℂ) ≤
      (fourierMatrix I (fun r ↦ X_M (σ r)))ᴴ * fourierMatrix I (fun r ↦ X_M (σ r))}
  set E_good : Set Ω := (fun ω (r : Fin n) ↦ idx r ω) ⁻¹' S_good
  set E_loew : Set Ω := (fun ω (r : Fin n) ↦ idx r ω) ⁻¹' S_loew
  have hloew_prob : 1 - Real.exp (-t) ≤ μ.real E_loew :=
    measureReal_subsampled_gram_loewner_ge hrec hsub hI ht hn_bound hind hunif
  rcases (l2NormSq_nonneg g).eq_or_lt with hE2_zero | hE2_pos
  · have hM_real_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (pos_of_isReconstructingOn hrec hsub hI)
    have hsum0 : ∑ j : Fin M, ‖g (X_M j)‖ ^ 2 = 0 := by
      have havg : ((M : ℝ)⁻¹) * ∑ j : Fin M, ‖g (X_M j)‖ ^ 2 = 0 :=
        (IsReconstructingOn.average_norm_sq_fourierProj_sub hrec hsub f).trans hE2_zero.symm
      exact (mul_eq_zero.mp havg).resolve_left (inv_ne_zero hM_real_pos.ne')
    have hpt0 : ∀ j : Fin M, ‖g (X_M j)‖ = 0 := fun j ↦
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
        hsum0 j (Finset.mem_univ j))
    have hsub_ev : E_loew ⊆ E_good := fun ω hω ↦ by
      set X := fun r ↦ X_M (idx r ω)
      have hsplit := l2NormSq_sub_lsqTrigApprox_le hn hsub hω hf
      have hmid0 : ∑ r : Fin n, ‖fourierProj I f (X r) - fourierProj I_M f (X r)‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by rw [norm_sub_rev, hpt0 (idx r ω)]; simp
      have htail := tail_sample_sum_le_supNorm_sq hn hf_bdd X
      set e1 := l2Norm (fun x ↦ f x - fourierProj I f x)
      have he1 : 0 ≤ e1 := l2Norm_nonneg _
      have he1_sq : l2NormSq (fun x ↦ f x - fourierProj I f x) ≤
          (3 * e1 + Real.sqrt (2 / (9 * (I.card : ℝ))) * supNorm g) ^ 2 := by
        rw [← l2Norm_sq (fun x ↦ f x - fourierProj I f x)]
        have : 0 ≤ Real.sqrt (2 / (9 * (I.card : ℝ))) * supNorm g :=
          mul_nonneg (Real.sqrt_nonneg _) (supNorm_nonneg _)
        exact pow_le_pow_left₀ he1 (by linarith) 2
      have hbound1 : l2NormSq (fun x ↦ f x - lsqTrigApprox I X f x) ≤
          (3 * e1 + Real.sqrt (2 / (9 * (I.card : ℝ))) * supNorm g) ^ 2 +
            4 * supNorm (fun x ↦ f x - fourierProj I_M f x) ^ 2 := by
        rw [hmid0, mul_zero, add_zero] at hsplit
        linarith
      exact ⟨hbound1, hbound1.trans (second_error_bound_le hsub hf)⟩
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos _
    calc 1 - 2 * Real.exp (-t)
        ≤ 1 - Real.exp (-t) := by linarith
      _ ≤ μ.real E_loew := hloew_prob
      _ ≤ μ.real E_good := measureReal_mono hsub_ev
  · set ε := (2 * t / 3) * B + Real.sqrt (2 * t * ((n : ℝ) * (l2NormSq g * B)))
    set E_conc : Set Ω := {ω | ∑ r : Fin n, (‖g (X_M (idx r ω))‖ ^ 2 - l2NormSq g) ≤ ε}
    have hconc_tail : μ.real {ω | ε ≤ ∑ r : Fin n, (‖g (X_M (idx r ω))‖ ^ 2 - l2NormSq g)} ≤
        Real.exp (-t) :=
      subsampled_difference_concentration hrec hsub hI hn ht hind hunif hE2_pos
    have hsub_union : E_goodᶜ ⊆ E_loewᶜ ∪ E_concᶜ := fun ω hω ↦ by
      rw [Set.mem_compl_iff] at hω
      by_cases h1 : ω ∈ E_loew
      · right
        rw [Set.mem_compl_iff]
        intro h2
        apply hω
        set X := fun r ↦ X_M (idx r ω)
        have hsplit := l2NormSq_sub_lsqTrigApprox_le hn hsub h1 hf
        have htail := tail_sample_sum_le_supNorm_sq hn hf_bdd X
        have hbern := bernstein_algebraic_bound hsub hI hf hn ht hn_bound X h2
        have hbound1 : l2NormSq (fun x ↦ f x - lsqTrigApprox I X f x) ≤
            (3 * l2Norm (fun x ↦ f x - fourierProj I f x) +
              Real.sqrt (2 / (9 * (I.card : ℝ))) * supNorm g) ^ 2 +
              4 * supNorm (fun x ↦ f x - fourierProj I_M f x) ^ 2 := by
          linarith
        exact ⟨hbound1, hbound1.trans (second_error_bound_le hsub hf)⟩
      · exact Or.inl h1
    have hidx_meas : Measurable (fun ω (r : Fin n) ↦ idx r ω) :=
      Measurable.of_eval fun r ↦ (hunif r).measurable_of_discrete
    have hgood_meas : MeasurableSet E_good := hidx_meas MeasurableSet.of_discrete
    have hloew_meas : MeasurableSet E_loew := hidx_meas MeasurableSet.of_discrete
    have hconc_compl_le : μ.real E_concᶜ ≤ Real.exp (-t) := by
      have hsub_compl : E_concᶜ ⊆
          {ω | ε ≤ ∑ r : Fin n, (‖g (X_M (idx r ω))‖ ^ 2 - l2NormSq g)} := by
        intro ω hω
        rw [Set.mem_compl_iff] at hω
        change ¬(∑ r : Fin n, (‖g (X_M (idx r ω))‖ ^ 2 - l2NormSq g) ≤ ε) at hω
        exact le_of_not_ge hω
      exact (measureReal_mono hsub_compl).trans hconc_tail
    have hloew_compl : μ.real E_loewᶜ = 1 - μ.real E_loew := by
      have h := measureReal_add_measureReal_compl (μ := μ) hloew_meas
      rw [probReal_univ] at h
      linarith
    have hgood_compl : μ.real E_goodᶜ = 1 - μ.real E_good := by
      have h := measureReal_add_measureReal_compl (μ := μ) hgood_meas
      rw [probReal_univ] at h
      linarith
    have hcompl_le : μ.real E_goodᶜ ≤ 2 * Real.exp (-t) := by
      calc μ.real E_goodᶜ
          ≤ μ.real (E_loewᶜ ∪ E_concᶜ) := measureReal_mono hsub_union
        _ ≤ μ.real E_loewᶜ + μ.real E_concᶜ := measureReal_union_le _ _
        _ = (1 - μ.real E_loew) + μ.real E_concᶜ := by rw [hloew_compl]
        _ ≤ Real.exp (-t) + Real.exp (-t) := by linarith
        _ = 2 * Real.exp (-t) := by ring
    change 1 - 2 * Real.exp (-t) ≤ μ.real E_good
    linarith

end LeastSquaresError

end Papers.arxiv_2303_17541
