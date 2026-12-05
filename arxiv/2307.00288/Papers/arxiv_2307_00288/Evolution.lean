module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrey Osipov, "Miura-like transformations between Bogoyavlensky lattices and inverse spectral
problems for band operators", arXiv:2307.00288, https://arxiv.org/abs/2307.00288. Original paper
copyright (c) 2023 Andrey Osipov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Analysis.Spectral.BandOperator.Inverse
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2307_00288.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Inverse Moment Criterion, Moment Evolution, and Inverse-Spectral Integration

Formalization of Section 2 of Andrey Osipov, *Miura-like transformations between Bogoyavlensky
lattices and inverse spectral problems for band operators* (`arXiv:2307.00288v1`): the inverse
moment solvability criterion for $(r, q)$-band matrices (with sharpness counterexamples to the
printed normalization clause), sparsity criteria for `L1` and `L2`, moment evolution ODEs and
integral equations, exponential series representations of evolving moments, and local existence,
uniqueness, and inverse-spectral integration of the semi-infinite multiplicative and additive
Bogoyavlensky lattices on $\ell^\infty(\mathbb{N}; \mathbb{C})$.

## Main declarations

- **Inverse Moment Criterion and Sparsity**: `theorem1_inverse_moment_criterion`,
  `theorem1_r_one`, `theorem1_hankel_infinite_rank`, `theorem1_printed_only_if_counterexample`,
  `theorem1_printed_if_counterexample`, `isSparseBandMatrix_matL1`, `isSparseBandMatrix_matL2`,
  `isSparseBandMatrix_L1_iff`, `isSparseBandMatrix_L2_iff`.
- **Moment Evolution ODEs**: `hasDerivWithinAt_cfL1_pow`, `hasDerivWithinAt_momentL1`,
  `hasDerivWithinAt_cfL2_pow`, `hasDerivWithinAt_momentL2`.
- **Integrating Factors, Integral Equations, and Exponential Series**: `intFactorL1`,
  `intFactorL2`, `hasDerivWithinAt_intFactorL1`, `hasDerivWithinAt_intFactorL2`,
  `momentL1_integral_eq`, `momentL2_integral_eq`, `evolvedMomentL1`, `evolvedMomentL2`,
  `hasSum_momentL1_series`, `tsum_momentL1_denom_ne_zero`, `momentL1_eq_tsum_div`,
  `hasSum_momentL2_series`, `tsum_momentL2_denom_ne_zero`, `momentL2_eq_tsum_div`.
- **Local Existence, Uniqueness, and Inverse-Spectral Integration**: `probVecField`,
  `sumbVecField`, `norm_probVecField_le`, `norm_sumbVecField_le`, `lipschitzOnWith_probVecField`,
  `lipschitzOnWith_sumbVecField`, `ne_zero_of_mul_deriv`, `eq_of_isProbSol_locallyBounded`,
  `eq_of_isSumbSol_locallyBounded`, `theorem2_prob_integration`, `theorem2_sumb_integration`,
  `theorem2_bogoyavlensky_integration`.

## Source correspondence

Corresponds to `main.tex` (`lines 330–645`):
- `\label{thcrit}` and infinite Hankel rank: `theorem1_inverse_moment_criterion`,
  `theorem1_r_one`, `theorem1_hankel_infinite_rank`, `theorem1_printed_only_if_counterexample`,
  `theorem1_printed_if_counterexample`.
- `\eqref{spar}`–`\eqref{sparl2}`: `isSparseBandMatrix_matL1`, `isSparseBandMatrix_matL2`,
  `isSparseBandMatrix_L1_iff`, `isSparseBandMatrix_L2_iff`.
- `\eqref{momevl1}`, `\eqref{momevl2}`: `hasDerivWithinAt_cfL1_pow`,
  `hasDerivWithinAt_momentL1`, `hasDerivWithinAt_cfL2_pow`, `hasDerivWithinAt_momentL2`.
- `\eqref{momintl1}`, `\eqref{momintl2}`: `intFactorL1`, `intFactorL2`,
  `hasDerivWithinAt_intFactorL1`, `hasDerivWithinAt_intFactorL2`, `momentL1_integral_eq`,
  `momentL2_integral_eq`.
- `\eqref{momseries}`: `evolvedMomentL1`, `evolvedMomentL2`, `hasSum_momentL1_series`,
  `hasSum_momentL2_series`, `momentL1_eq_tsum_div`, `momentL2_eq_tsum_div`.
- `\label{intbl}`: `probVecField`, `sumbVecField`, `theorem2_prob_integration`,
  `theorem2_sumb_integration`, `theorem2_bogoyavlensky_integration`.

## Formalization Notes

In `\label{thcrit}` condition (i) (`main.tex` lines 377–378), the printed normalization clause
`S_l^{m, n} = \delta_{m + l r, n}` for `n > l r` (0-based `l * r ≤ n`) coincides with the
exact band-normalization condition `BandOperator.IsNormalizedMoments r q S` when `r = 1`
(`theorem1_r_one`), but fails necessity at `(r, q) = (2, 3)`
(`theorem1_printed_only_if_counterexample`) and fails sufficiency at `(r, q) = (3, 1)`
(`theorem1_printed_if_counterexample`). The exact two-sided normalization
`BandOperator.IsNormalizedMoments r q S` restores the equivalence for all `1 ≤ r`, `1 ≤ q`
(`theorem1_inverse_moment_criterion`).
-/

public section

noncomputable section

open scoped NNReal Topology

namespace Papers.arxiv_2307_00288

/-! ### Inverse Moment Criterion, Counterexamples, and Sparsity -/

section InverseMomentCriterion

/-- Inverse moment solvability and uniqueness criterion for normalized `(r, q)`-band matrices
over `ℂ`. -/
theorem theorem1_inverse_moment_criterion {r q : ℕ} (hr : 1 ≤ r) (hq : 1 ≤ q)
    (S : ℕ → ℕ → ℕ → ℂ) :
    (∃! M : Matrix ℕ ℕ ℂ, ∃ hM : BandOperator.IsBandMatrix r q M,
      ∀ k m n, m < r → n < q →
        BandOperator.moment (BandOperator.toColFinite M hM.isBanded) k m n = S k m n) ↔
      BandOperator.IsNormalizedMoments r q S ∧ ∀ k, BandOperator.hankelDet r q S k ≠ 0 :=
  BandOperator.existsUnique_isBandMatrix_iff hr hq S

/-- Single-row (`r = 1`) specialization of the inverse moment criterion over `ℂ`. -/
theorem theorem1_r_one {q : ℕ} (hq : 1 ≤ q) (S : ℕ → ℕ → ℕ → ℂ) :
    (∃! M : Matrix ℕ ℕ ℂ, ∃ hM : BandOperator.IsBandMatrix 1 q M,
      ∀ k n, n < q →
        BandOperator.moment (BandOperator.toColFinite M hM.isBanded) k 0 n = S k 0 n) ↔
      (∀ l n, n < q → l ≤ n → S l 0 n = if l = n then 1 else 0) ∧
        ∀ k, BandOperator.hankelDet 1 q S k ≠ 0 :=
  BandOperator.existsUnique_isBandMatrix_r_one_iff hq S

/-- Infinite rank consequence of nonvanishing principal generalized Hankel determinants: every
leading `(n + 1) × (n + 1)` generalized Hankel submatrix has full rank `n + 1`. -/
theorem theorem1_hankel_infinite_rank {r q : ℕ} {S : ℕ → ℕ → ℕ → ℂ}
    (hdet : ∀ k, BandOperator.hankelDet r q S k ≠ 0) (n : ℕ) :
    (BandOperator.hankelSubmatrix r q S n).rank = n + 1 :=
  BandOperator.rank_hankelSubmatrix_eq (hdet n)

/-- Necessity counterexample at `(r, q) = (2, 3)`: `BandOperator.witnessTwoThree` is a normalized
`(2, 3)`-band matrix whose moments violate the stronger `l * 2 ≤ n` normalization clause. -/
theorem theorem1_printed_only_if_counterexample :
    ∃ (M : Matrix ℕ ℕ ℂ) (hM : BandOperator.IsBandMatrix 2 3 M),
      ¬ (∀ l m n, m < 2 → n < 3 → l * 2 ≤ n →
        BandOperator.moment (BandOperator.toColFinite M hM.isBanded) l m n =
          if m + l * 2 = n then 1 else 0) :=
  ⟨BandOperator.witnessTwoThree, BandOperator.isBandMatrix_witnessTwoThree,
    BandOperator.not_strong_normalized_moments_witnessTwoThree⟩

/-- Sufficiency counterexample at `(r, q) = (3, 1)`: `BandOperator.witnessThreeOneBadMoments`
satisfies the upper normalization `l * 3 ≤ n → S l m n = δ_{m + 3 l, n}` and has all principal
Hankel determinants equal to `1 ≠ 0`, yet no normalized `(3, 1)`-band matrix realizes it. -/
theorem theorem1_printed_if_counterexample :
    ∃ S : ℕ → ℕ → ℕ → ℂ,
      (∀ l m n, m < 3 → n < 1 → l * 3 ≤ n → S l m n = if m + l * 3 = n then 1 else 0) ∧
      (∀ k, BandOperator.hankelDet 3 1 S k ≠ 0) ∧
      ¬ ∃ M : Matrix ℕ ℕ ℂ, ∃ hM : BandOperator.IsBandMatrix 3 1 M,
        ∀ k m n, m < 3 → n < 1 →
          BandOperator.moment (BandOperator.toColFinite M hM.isBanded) k m n = S k m n := by
  refine ⟨BandOperator.witnessThreeOneBadMoments,
    fun l m n hm hn hle ↦
      BandOperator.witnessThreeOneBadMoments_upper_norm l m n hm hn (Or.inl (by omega)),
    fun k ↦ by rw [BandOperator.hankelDet_witnessThreeOneBadMoments k]; exact one_ne_zero, ?_⟩
  rintro ⟨M, hM, hS⟩
  exact BandOperator.not_exists_isBandMatrix_witnessThreeOneBadMoments
    ⟨M, hM, fun k m hm ↦ hS k m 0 hm zero_lt_one⟩

/-- For `1 ≤ r` and nowhere-vanishing `a`, `matL1 r a` is a sparse `(r, 1)`-band matrix. -/
theorem isSparseBandMatrix_matL1 {r : ℕ} (hr : 1 ≤ r) {a : ℕ → ℂ} (ha : ∀ i, a i ≠ 0) :
    BandOperator.IsSparseBandMatrix r 1 (matL1 r a) :=
  BandOperator.isSparseBandMatrix_iff.mpr ⟨isBandMatrix_matL1 hr ha, fun _ _ _ _ ↦ by
    simp only [matL1_apply]; split_ifs <;> first | omega | rfl⟩

/-- For `1 ≤ q` and nowhere-vanishing `b`, `matL2 q b` is a sparse `(1, q)`-band matrix. -/
theorem isSparseBandMatrix_matL2 {q : ℕ} (hq : 1 ≤ q) {b : ℕ → ℂ} (hb : ∀ i, b i ≠ 0) :
    BandOperator.IsSparseBandMatrix 1 q (matL2 q b) :=
  BandOperator.isSparseBandMatrix_iff.mpr ⟨isBandMatrix_matL2 hq hb, fun _ _ _ _ ↦ by
    simp only [matL2_apply]; split_ifs <;> first | omega | rfl⟩

/-- Sparsity criterion for `(r, 1)`-band matrices over `ℂ` via modular moment vanishing. -/
theorem isSparseBandMatrix_L1_iff {r : ℕ} {M : Matrix ℕ ℕ ℂ}
    (hM : BandOperator.IsBandMatrix r 1 M) :
    BandOperator.IsSparseBandMatrix r 1 M ↔
      ∀ k m, m < r → k % (r + 1) ≠ m →
        BandOperator.moment (BandOperator.toColFinite M hM.isBanded) k m 0 = 0 :=
  BandOperator.isSparseBandMatrix_q_one_iff hM

/-- Sparsity criterion for `(1, q)`-band matrices over `ℂ` via modular moment vanishing. -/
theorem isSparseBandMatrix_L2_iff {q : ℕ} {M : Matrix ℕ ℕ ℂ}
    (hM : BandOperator.IsBandMatrix 1 q M) :
    BandOperator.IsSparseBandMatrix 1 q M ↔
      ∀ k n, n < q → k % (q + 1) ≠ n →
        BandOperator.moment (BandOperator.toColFinite M hM.isBanded) k 0 n = 0 :=
  BandOperator.isSparseBandMatrix_r_one_iff hM

end InverseMomentCriterion

/-! ### Moment Evolution ODEs -/

section MomentEvolutionODE

private lemma hasDerivWithinAt_cf_pow {r q : ℕ} {L A : ℝ → Matrix.ColFinite ℕ ℂ}
    {s : Set ℝ} {t : ℝ} (hL : ∀ τ, BandOperator.IsBanded r q (L τ).toMatrix)
    (hC : BandOperator.IsBanded r q (L t * A t - A t * L t).toMatrix)
    (hLd : ∀ u v, HasDerivWithinAt (fun τ ↦ L τ u v) ((L t * A t - A t * L t) u v) s t)
    (k i j : ℕ) :
    HasDerivWithinAt (fun τ ↦ (L τ ^ k) i j) ((L t ^ k * A t - A t * L t ^ k) i j) s t := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero, one_mul, mul_one, sub_self, Matrix.ColFinite.zero_apply]
    exact hasDerivWithinAt_const t s _
  | succ k ih =>
    have hfun : (fun τ ↦ (L τ ^ (k + 1)) i j) =
        fun τ ↦ ∑ u ∈ Finset.Icc (j - r) (j + q), (L τ ^ k) i u * L τ u j :=
      funext fun τ ↦ by rw [pow_succ, BandOperator.mul_apply_eq_sum_Icc_right _ _ (hL τ) i j]
    have hsum := HasDerivWithinAt.fun_sum (u := Finset.Icc (j - r) (j + q))
      fun u _ ↦ (ih i u).fun_mul (hLd u j)
    have hval : ∑ u ∈ Finset.Icc (j - r) (j + q),
          ((L t ^ k * A t - A t * L t ^ k) i u * L t u j +
            (L t ^ k) i u * (L t * A t - A t * L t) u j) =
        (L t ^ (k + 1) * A t - A t * L t ^ (k + 1)) i j := by
      rw [Finset.sum_add_distrib, ← BandOperator.mul_apply_eq_sum_Icc_right _ (L t) (hL t) i j,
        ← BandOperator.mul_apply_eq_sum_Icc_right (L t ^ k) _ hC i j,
        ← Matrix.ColFinite.add_apply]
      rw [pow_succ]; noncomm_ring
    rwa [← hfun, hval] at hsum

/-- Entrywise Lax derivative for powers `(cfL1 r (a τ)) ^ k` along the multiplicative
Bogoyavlensky ODE. -/
theorem hasDerivWithinAt_cfL1_pow (r : ℕ) (a : ℝ → ℕ → ℂ) (s : Set ℝ) (t : ℝ)
    (ha : ∀ j, HasDerivWithinAt (fun τ ↦ a τ j) (probRhs r (a t) j) s t) (k i j : ℕ) :
    HasDerivWithinAt (fun τ ↦ (cfL1 r (a τ) ^ k) i j)
      ((cfL1 r (a t) ^ k * cfA1 r (a t) - cfA1 r (a t) * cfL1 r (a t) ^ k) i j) s t :=
  hasDerivWithinAt_cf_pow (L := fun τ ↦ cfL1 r (a τ)) (A := fun τ ↦ cfA1 r (a τ))
    (fun τ ↦ by simpa [cfL1_def] using isBanded_matL1 r (a τ))
    (BandOperator.isBanded_iff.mpr
      ⟨fun _ _ _ ↦ by
        rw [Matrix.ColFinite.toMatrix_apply, commutator_cfL1_cfA1, ite_eq_right (by omega)],
       fun _ _ _ ↦ by
        rw [Matrix.ColFinite.toMatrix_apply, commutator_cfL1_cfA1, ite_eq_right (by omega)]⟩)
    (fun u v ↦ by simpa only [cfL1_apply] using (hasDerivWithinAt_matL1_iff r a s t).mpr ha u v)
    k i j

private lemma cfL1_pow_r_add_one_col_zero (r : ℕ) (a : ℕ → ℂ) (u : ℕ) :
    (cfL1 r a ^ (r + 1)) u 0 =
      (if u = 0 then momentL1 r a (r + 1) 0 else 0) + cfA1 r a u 0 := by
  have hL : BandOperator.IsBanded r 1 (cfL1 r a).toMatrix := by
    simpa [cfL1_def] using isBanded_matL1 r a
  by_cases hu0 : u = 0
  · subst hu0
    rw [ite_eq_left rfl, momentL1_apply, cfA1_apply, matA1_apply, ite_eq_right (by omega), add_zero]
  · by_cases hur : u = r + 1
    · subst hur; rw [ite_eq_right hu0, zero_add, cfA1_apply, matA1_apply, ite_eq_left (by omega)]
      simpa only [momentL1_apply, zero_add] using momentL1_self r a (r + 1)
    · rw [ite_eq_right hu0, zero_add, cfA1_apply, matA1_apply, ite_eq_right (by omega)]
      rcases lt_or_gt_of_ne hur with hlt | hgt
      · exact cfL1_pow_apply_eq_zero_of_mod_ne r a
          (by rw [zero_add, Nat.mod_self, Nat.mod_eq_of_lt hlt]; omega)
      · have h0 := (BandOperator.isBanded_pow hL (r + 1)).apply_eq_zero_of_lower (i := u) (k := 0)
          (by omega)
        rwa [Matrix.ColFinite.toMatrix_apply] at h0

private lemma commutator_cfL1_pow_moment (r : ℕ) (a : ℕ → ℂ) {m : ℕ} (hm : m < r) (k : ℕ) :
    (cfL1 r a ^ k * cfA1 r a - cfA1 r a * cfL1 r a ^ k) m 0 =
      momentL1 r a (k + r + 1) m - momentL1 r a (r + 1) 0 * momentL1 r a k m := by
  have hL : BandOperator.IsBanded r 1 (cfL1 r a).toMatrix := by
    simpa [cfL1_def] using isBanded_matL1 r a
  have hA : BandOperator.IsBanded 0 (r + 1) (cfA1 r a).toMatrix := by
    simpa [cfA1_def] using isBanded_matA1 r a
  have hAL : (cfA1 r a * cfL1 r a ^ k) m 0 = 0 := by
    rw [BandOperator.mul_apply_eq_sum_Icc (cfA1 r a) (cfL1 r a ^ k) hA m 0]
    exact Finset.sum_eq_zero fun _ _ ↦ by
      rw [cfA1_apply, matA1_apply, ite_eq_right (by omega), zero_mul]
  have hLA : (cfL1 r a ^ k * cfA1 r a) m 0 = (cfL1 r a ^ k) m (r + 1) * cfA1 r a (r + 1) 0 := by
    rw [BandOperator.mul_apply_eq_sum_Icc_right (cfL1 r a ^ k) (cfA1 r a) hA m 0,
      Finset.sum_eq_single (r + 1)]
    · intro u _ hu; rw [cfA1_apply, matA1_apply, ite_eq_right (by omega), mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  have hpow : momentL1 r a (k + r + 1) m =
      momentL1 r a (r + 1) 0 * momentL1 r a k m + (cfL1 r a ^ k * cfA1 r a) m 0 := by
    rw [momentL1_apply, show k + r + 1 = k + (r + 1) by omega, pow_add,
      BandOperator.mul_apply_eq_sum_Icc_right (cfL1 r a ^ k) (cfL1 r a ^ (r + 1))
        (BandOperator.isBanded_pow hL (r + 1)) m 0]
    simp_rw [cfL1_pow_r_add_one_col_zero, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single 0]
      · rw [ite_eq_left rfl, mul_comm, ← momentL1_apply]
      · intro u _ hu; rw [ite_eq_right hu, mul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    · rw [Finset.sum_eq_single (r + 1), hLA]
      · intro u _ hu; rw [cfA1_apply, matA1_apply, ite_eq_right (by omega), mul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  rw [Matrix.ColFinite.sub_apply, hAL, sub_zero, hpow, add_sub_cancel_left]

/-- Moment evolution ODE for `L1`: for `m < r` and `k : ℕ`,
`d/dτ S_k^{m+1, 1} = S_{k+r+1}^{m+1, 1} - S_{r+1}^{1, 1} * S_k^{m+1, 1}`. -/
theorem hasDerivWithinAt_momentL1 {r : ℕ} (a : ℝ → ℕ → ℂ) (s : Set ℝ) (t : ℝ)
    (ha : ∀ j, HasDerivWithinAt (fun τ ↦ a τ j) (probRhs r (a t) j) s t)
    {m : ℕ} (hm : m < r) (k : ℕ) :
    HasDerivWithinAt (fun τ ↦ momentL1 r (a τ) k m)
      (momentL1 r (a t) (k + r + 1) m - momentL1 r (a t) (r + 1) 0 * momentL1 r (a t) k m) s t := by
  simpa only [momentL1_apply, commutator_cfL1_pow_moment r (a t) hm k] using
    hasDerivWithinAt_cfL1_pow r a s t ha k m 0

/-- Entrywise Lax derivative for powers `(cfL2 q (b τ)) ^ k` along the additive Bogoyavlensky ODE.
-/
theorem hasDerivWithinAt_cfL2_pow (q : ℕ) (b : ℝ → ℕ → ℂ) (s : Set ℝ) (t : ℝ)
    (hb : ∀ j, HasDerivWithinAt (fun τ ↦ b τ j) (sumbRhs q (b t) j) s t) (k i j : ℕ) :
    HasDerivWithinAt (fun τ ↦ (cfL2 q (b τ) ^ k) i j)
      ((cfL2 q (b t) ^ k * cfA2 q (b t) - cfA2 q (b t) * cfL2 q (b t) ^ k) i j) s t :=
  hasDerivWithinAt_cf_pow (L := fun τ ↦ cfL2 q (b τ)) (A := fun τ ↦ cfA2 q (b τ))
    (fun τ ↦ by simpa [cfL2_def] using isBanded_matL2 q (b τ))
    (BandOperator.isBanded_iff.mpr
      ⟨fun _ _ _ ↦ by
        rw [Matrix.ColFinite.toMatrix_apply, commutator_cfL2_cfA2, ite_eq_right (by omega)],
       fun _ _ _ ↦ by
        rw [Matrix.ColFinite.toMatrix_apply, commutator_cfL2_cfA2, ite_eq_right (by omega)]⟩)
    (fun u v ↦ by simpa only [cfL2_apply] using (hasDerivWithinAt_matL2_iff q b s t).mpr hb u v)
    k i j

private lemma cfL2_pow_q_add_one_row_zero (q : ℕ) (b : ℕ → ℂ) (u : ℕ) :
    (cfL2 q b ^ (q + 1)) 0 u = -cfA2 q b 0 u := by
  have hL : BandOperator.IsBanded 1 q (cfL2 q b).toMatrix := by
    simpa [cfL2_def] using isBanded_matL2 q b
  by_cases hu0 : u = 0
  · subst hu0
    rw [cfA2_apply, matA2_apply, ite_eq_left rfl, neg_neg,
      min_eq_right (Nat.succ_le_succ (Nat.zero_le _)), Finset.range_one, Finset.sum_singleton,
      Nat.sub_zero]
    simpa only [momentL2_apply, zero_add, Finset.range_one, Finset.sum_singleton] using
      momentL2_add_q_add_one q b 0
  · by_cases huq : u = q + 1
    · subst huq
      rw [cfA2_apply, matA2_apply, ite_eq_right (by omega), ite_eq_left (by omega), neg_neg]
      simpa only [momentL2_apply] using momentL2_self q b (q + 1)
    · rw [cfA2_apply, matA2_apply, ite_eq_right (by omega), ite_eq_right (by omega), neg_zero]
      rcases lt_or_gt_of_ne huq with hlt | hgt
      · exact cfL2_pow_apply_eq_zero_of_mod_ne q b
          (by rw [zero_add, Nat.mod_self, Nat.mod_eq_of_lt hlt]; omega)
      · have h0 := (BandOperator.isBanded_pow hL (q + 1)).apply_eq_zero_of_upper (i := 0) (k := u)
          (by omega)
        rwa [Matrix.ColFinite.toMatrix_apply] at h0

private lemma cfA2_diag_lt (q : ℕ) (b : ℕ → ℂ) {n : ℕ} (hn : n < q) :
    cfA2 q b n n = -momentL2 q b (n + q + 1) n := by
  rw [cfA2_apply, matA2_apply, ite_eq_left rfl, momentL2_add_q_add_one,
    min_eq_right (by omega : n + 1 ≤ q + 1)]
  congr 1
  exact Finset.sum_bij (fun u _ ↦ n - u)
    (fun u hu ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hu; omega))
    (fun u₁ hu₁ u₂ hu₂ h ↦ by rw [Finset.mem_range] at hu₁ hu₂; omega)
    (fun l hl ↦ ⟨n - l, Finset.mem_range.mpr (by rw [Finset.mem_range] at hl; omega),
      by rw [Finset.mem_range] at hl; omega⟩) (fun _ _ ↦ rfl)

private lemma commutator_cfL2_pow_moment (q : ℕ) (b : ℕ → ℂ) {n : ℕ} (hn : n < q) (k : ℕ) :
    (cfL2 q b ^ k * cfA2 q b - cfA2 q b * cfL2 q b ^ k) 0 n =
      momentL2 q b (k + q + 1) n - momentL2 q b (n + q + 1) n * momentL2 q b k n := by
  have hL : BandOperator.IsBanded 1 q (cfL2 q b).toMatrix := by
    simpa [cfL2_def] using isBanded_matL2 q b
  have hA : BandOperator.IsBanded (q + 1) 0 (cfA2 q b).toMatrix := by
    simpa [cfA2_def] using isBanded_matA2 q b
  have hLA : (cfL2 q b ^ k * cfA2 q b) 0 n = -momentL2 q b (n + q + 1) n * momentL2 q b k n := by
    rw [BandOperator.mul_apply_eq_sum_Icc_right (cfL2 q b ^ k) (cfA2 q b) hA 0 n,
      Finset.sum_eq_single n]
    · rw [cfA2_diag_lt q b hn, momentL2_apply, momentL2_apply]; ring
    · intro u _ hu
      rw [cfA2_apply, matA2_apply, ite_eq_right hu, ite_eq_right (by omega), mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  have hAL : -(cfA2 q b * cfL2 q b ^ k) 0 n = momentL2 q b (k + q + 1) n := by
    rw [BandOperator.mul_apply_eq_sum_Icc (cfA2 q b) (cfL2 q b ^ k) hA 0 n,
      ← Finset.sum_neg_distrib, momentL2_apply, show k + q + 1 = (q + 1) + k by omega, pow_add,
      BandOperator.mul_apply_eq_sum_Icc (cfL2 q b ^ (q + 1)) (cfL2 q b ^ k)
        (BandOperator.isBanded_pow hL (q + 1)) 0 n]
    simp only [Nat.zero_sub, zero_add, mul_one]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [cfL2_pow_q_add_one_row_zero, neg_mul]
  rw [Matrix.ColFinite.sub_apply, sub_eq_add_neg, hLA, hAL]; ring

/-- Moment evolution ODE for `L2`: for `n < q` and `k : ℕ`,
`d/dτ S_k^{1, n+1} = S_{k+q+1}^{1, n+1} - S_{n+q+1}^{1, n+1} * S_k^{1, n+1}`. -/
theorem hasDerivWithinAt_momentL2 {q : ℕ} (b : ℝ → ℕ → ℂ) (s : Set ℝ) (t : ℝ)
    (hb : ∀ j, HasDerivWithinAt (fun τ ↦ b τ j) (sumbRhs q (b t) j) s t)
    {n : ℕ} (hn : n < q) (k : ℕ) :
    HasDerivWithinAt (fun τ ↦ momentL2 q (b τ) k n)
      (momentL2 q (b t) (k + q + 1) n - momentL2 q (b t) (n + q + 1) n * momentL2 q (b t) k n)
      s t := by
  simpa only [momentL2_apply, commutator_cfL2_pow_moment q (b t) hn k] using
    hasDerivWithinAt_cfL2_pow q b s t hb k 0 n

end MomentEvolutionODE

/-! ### Integrating Factors, Integral Equations, and Exponential Series -/

section IntegralAndSeries

/-- Integrating factor `X(t) = exp(-∫_0^t S_{r+1}^{1, 1}(τ) dτ)` for the `L1` moment evolution. -/
def intFactorL1 (r : ℕ) (a : ℝ → ℕ → ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-∫ τ in (0 : ℝ)..t, momentL1 r (a τ) (r + 1) 0)
theorem intFactorL1_def (r : ℕ) (a : ℝ → ℕ → ℂ) (t : ℝ) :
    intFactorL1 r a t = Complex.exp (-∫ τ in (0 : ℝ)..t, momentL1 r (a τ) (r + 1) 0) := by rfl
@[simp, grind =] theorem intFactorL1_zero (r : ℕ) (a : ℝ → ℕ → ℂ) : intFactorL1 r a 0 = 1 := by
  simp [intFactorL1_def]
theorem intFactorL1_ne_zero (r : ℕ) (a : ℝ → ℕ → ℂ) (t : ℝ) : intFactorL1 r a t ≠ 0 :=
  Complex.exp_ne_zero _

/-- Integrating factor `Y_n(t) = exp(-∫_0^t S_{n+q+1}^{1, n+1}(τ) dτ)` for the `L2` moment
evolution (0-based `n`). -/
def intFactorL2 (q : ℕ) (b : ℝ → ℕ → ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (-∫ τ in (0 : ℝ)..t, momentL2 q (b τ) (n + q + 1) n)
theorem intFactorL2_def (q : ℕ) (b : ℝ → ℕ → ℂ) (n : ℕ) (t : ℝ) :
    intFactorL2 q b n t =
      Complex.exp (-∫ τ in (0 : ℝ)..t, momentL2 q (b τ) (n + q + 1) n) := by rfl
@[simp, grind =] theorem intFactorL2_zero (q : ℕ) (b : ℝ → ℕ → ℂ) (n : ℕ) :
    intFactorL2 q b n 0 = 1 := by simp [intFactorL2_def]
theorem intFactorL2_ne_zero (q : ℕ) (b : ℝ → ℕ → ℂ) (n : ℕ) (t : ℝ) : intFactorL2 q b n t ≠ 0 :=
  Complex.exp_ne_zero _

private lemma hasDerivWithinAt_integral_Icc {t : ℝ} {f : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Icc 0 t)) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 t) :
    HasDerivWithinAt (fun u ↦ ∫ v in (0 : ℝ)..u, f v) (f τ) (Set.Icc 0 t) τ := by
  have : Fact (τ ∈ Set.Icc 0 t) := ⟨hτ⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    ((hf.mono (Set.Icc_subset_Icc_right hτ.2)).intervalIntegrable_of_Icc hτ.1)
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc τ) (hf τ hτ)

private lemma hasDerivWithinAt_exp_neg_integral_Icc {t : ℝ} {f : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Icc 0 t)) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 t) :
    HasDerivWithinAt (fun u ↦ Complex.exp (-∫ v in (0 : ℝ)..u, f v))
      (-f τ * Complex.exp (-∫ v in (0 : ℝ)..τ, f v)) (Set.Icc 0 t) τ := by
  have h := (hasDerivWithinAt_integral_Icc hf hτ).fun_neg.cexp; rwa [mul_comm] at h

private lemma hasDerivWithinAt_exp_pos_integral_Icc {t : ℝ} {f : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Icc 0 t)) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 t) :
    HasDerivWithinAt (fun u ↦ (Complex.exp (-∫ v in (0 : ℝ)..u, f v))⁻¹)
      (f τ * (Complex.exp (-∫ v in (0 : ℝ)..τ, f v))⁻¹) (Set.Icc 0 t) τ := by
  have hfun : (fun u ↦ (Complex.exp (-∫ v in (0 : ℝ)..u, f v))⁻¹) =
      fun u ↦ Complex.exp (∫ v in (0 : ℝ)..u, f v) :=
    funext fun u ↦ by rw [Complex.exp_neg, inv_inv]
  have h := (hasDerivWithinAt_integral_Icc hf hτ).cexp
  rw [hfun, Complex.exp_neg, inv_inv]; rwa [mul_comm] at h

private lemma hasDerivWithinAt_inv_intFactor_mul {t : ℝ} {f g g' : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Icc 0 t))
    (hg : ∀ τ ∈ Set.Icc 0 t, HasDerivWithinAt g (g' τ - f τ * g τ) (Set.Icc 0 t) τ)
    {τ : ℝ} (hτ : τ ∈ Set.Icc 0 t) :
    HasDerivWithinAt (fun u ↦ (Complex.exp (-∫ v in (0 : ℝ)..u, f v))⁻¹ * g u)
      ((Complex.exp (-∫ v in (0 : ℝ)..τ, f v))⁻¹ * g' τ) (Set.Icc 0 t) τ := by
  convert (hasDerivWithinAt_exp_pos_integral_Icc hf hτ).fun_mul (hg τ hτ) using 1; ring

private lemma integral_eq_of_hasDerivWithinAt_Icc {a b : ℝ} (hab : a ≤ b) {u u' : ℝ → ℂ}
    (hu : ∀ τ ∈ Set.Icc a b, HasDerivWithinAt u (u' τ) (Set.Icc a b) τ)
    (hu' : ContinuousOn u' (Set.Icc a b)) : ∫ τ in a..b, u' τ = u b - u a :=
  intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
    (fun τ hτ ↦ (hu τ hτ).continuousWithinAt)
    (fun τ hτ ↦ ((hu τ (Set.Ioo_subset_Icc_self hτ)).hasDerivAt
      (Icc_mem_nhds hτ.1 hτ.2)).hasDerivWithinAt)
    (hu'.intervalIntegrable_of_Icc hab)

private lemma integral_eq_of_linear_ode {t : ℝ} (ht : 0 ≤ t) {f g g' : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Icc 0 t)) (hg' : ContinuousOn g' (Set.Icc 0 t))
    (hg : ∀ τ ∈ Set.Icc 0 t, HasDerivWithinAt g (g' τ - f τ * g τ) (Set.Icc 0 t) τ) :
    g t = Complex.exp (-∫ v in (0 : ℝ)..t, f v) *
      (g 0 + ∫ τ in (0 : ℝ)..t, (Complex.exp (-∫ v in (0 : ℝ)..τ, f v))⁻¹ * g' τ) := by
  have hint := integral_eq_of_hasDerivWithinAt_Icc ht
    (fun τ hτ ↦ hasDerivWithinAt_inv_intFactor_mul hf hg hτ)
    ((show ContinuousOn (fun τ ↦ (Complex.exp (-∫ v in (0 : ℝ)..τ, f v))⁻¹) (Set.Icc 0 t) from
      fun τ hτ ↦ (hasDerivWithinAt_exp_pos_integral_Icc hf hτ).continuousWithinAt).mul hg')
  simp only [intervalIntegral.integral_same, neg_zero, Complex.exp_zero, inv_one, one_mul] at hint
  rw [hint, add_sub_cancel, mul_inv_cancel_left₀ (Complex.exp_ne_zero _)]

/-- Differential equation `X'(τ) = -momentL1 r (a τ) (r + 1) 0 * X(τ)` on `Set.Icc 0 t`. -/
theorem hasDerivWithinAt_intFactorL1 {r : ℕ} {a : ℝ → ℕ → ℂ} {t : ℝ}
    (ha : ∀ τ ∈ Set.Icc 0 t, ∀ j,
      HasDerivWithinAt (fun u ↦ a u j) (probRhs r (a τ) j) (Set.Icc 0 t) τ)
    {τ : ℝ} (hτ : τ ∈ Set.Icc 0 t) :
    HasDerivWithinAt (intFactorL1 r a)
      (-momentL1 r (a τ) (r + 1) 0 * intFactorL1 r a τ) (Set.Icc 0 t) τ :=
  hasDerivWithinAt_exp_neg_integral_Icc (fun u hu ↦ by
    simpa only [momentL1_apply] using
      (hasDerivWithinAt_cfL1_pow r a (Set.Icc 0 t) u (ha u hu) (r + 1) 0 0).continuousWithinAt) hτ

/-- Differential equation `Y_n'(τ) = -momentL2 q (b τ) (n + q + 1) n * Y_n(τ)` on `Set.Icc 0 t`. -/
theorem hasDerivWithinAt_intFactorL2 {q : ℕ} {b : ℝ → ℕ → ℂ} {t : ℝ}
    (hb : ∀ τ ∈ Set.Icc 0 t, ∀ j,
      HasDerivWithinAt (fun u ↦ b u j) (sumbRhs q (b τ) j) (Set.Icc 0 t) τ)
    (n : ℕ) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 t) :
    HasDerivWithinAt (intFactorL2 q b n)
      (-momentL2 q (b τ) (n + q + 1) n * intFactorL2 q b n τ) (Set.Icc 0 t) τ :=
  hasDerivWithinAt_exp_neg_integral_Icc (fun u hu ↦ by
    simpa only [momentL2_apply] using
      (hasDerivWithinAt_cfL2_pow q b (Set.Icc 0 t) u (hb u hu) (n + q + 1) 0 n).continuousWithinAt)
    hτ

/-- Integral equation for evolving moments of `L1` on `[0, t]`. -/
theorem momentL1_integral_eq {r : ℕ} {a : ℝ → ℕ → ℂ} {t : ℝ} (ht : 0 ≤ t)
    (ha : ∀ τ ∈ Set.Icc 0 t, ∀ j,
      HasDerivWithinAt (fun u ↦ a u j) (probRhs r (a τ) j) (Set.Icc 0 t) τ)
    {m : ℕ} (hm : m < r) (k : ℕ) :
    momentL1 r (a t) k m = intFactorL1 r a t *
      (momentL1 r (a 0) k m +
        ∫ τ in (0 : ℝ)..t, (intFactorL1 r a τ)⁻¹ * momentL1 r (a τ) (k + r + 1) m) := by
  have hcont : ∀ l i, ContinuousOn (fun u ↦ momentL1 r (a u) l i) (Set.Icc 0 t) := fun l i u hu ↦ by
    simpa only [momentL1_apply] using
      (hasDerivWithinAt_cfL1_pow r a (Set.Icc 0 t) u (ha u hu) l i 0).continuousWithinAt
  exact integral_eq_of_linear_ode ht (hcont (r + 1) 0) (hcont (k + r + 1) m)
    fun τ hτ ↦ hasDerivWithinAt_momentL1 a (Set.Icc 0 t) τ (ha τ hτ) hm k

/-- Integral equation for evolving moments of `L2` on `[0, t]`. -/
theorem momentL2_integral_eq {q : ℕ} {b : ℝ → ℕ → ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hb : ∀ τ ∈ Set.Icc 0 t, ∀ j,
      HasDerivWithinAt (fun u ↦ b u j) (sumbRhs q (b τ) j) (Set.Icc 0 t) τ)
    {n : ℕ} (hn : n < q) (k : ℕ) :
    momentL2 q (b t) k n = intFactorL2 q b n t *
      (momentL2 q (b 0) k n +
        ∫ τ in (0 : ℝ)..t, (intFactorL2 q b n τ)⁻¹ * momentL2 q (b τ) (k + q + 1) n) := by
  have hcont : ∀ l i, ContinuousOn (fun u ↦ momentL2 q (b u) l i) (Set.Icc 0 t) := fun l i u hu ↦ by
    simpa only [momentL2_apply] using
      (hasDerivWithinAt_cfL2_pow q b (Set.Icc 0 t) u (hb u hu) l 0 i).continuousWithinAt
  exact integral_eq_of_linear_ode ht (hcont (n + q + 1) n) (hcont (k + q + 1) n)
    fun τ hτ ↦ hasDerivWithinAt_momentL2 b (Set.Icc 0 t) τ (hb τ hτ) hn k

private lemma norm_cf_pow_le_two_diag {r q : ℕ} {A : Matrix.ColFinite ℕ ℂ}
    (hA : BandOperator.IsBanded r q A.toMatrix) {M : ℝ}
    (hbd : ∀ i s, ‖A i s‖ ≤ (if s = i + r then (1 : ℝ) else 0) + (if i = s + q then max M 1 else 0))
    (k i j : ℕ) : ‖(A ^ k) i j‖ ≤ (max M 1 + 1) ^ k := by
  have hB : (0 : ℝ) ≤ max M 1 + 1 := by have := le_max_right M 1; linarith
  have hrow : ∀ i, ∑ s ∈ Finset.Icc (i - q) (i + r), ‖A i s‖ ≤ max M 1 + 1 := fun i ↦ by
    refine (Finset.sum_le_sum fun s _ ↦ hbd i s).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
    have h2 : ∑ s ∈ Finset.Icc (i - q) (i + r), (if i = s + q then max M 1 else 0) ≤ max M 1 := by
      by_cases hi : q ≤ i
      · rw [Finset.sum_eq_single (i - q)]
        · rw [ite_eq_left (by omega)]
        · intro s _ hs; rw [ite_eq_right (by omega)]
        · intro hnot; exact False.elim (hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
      · rw [Finset.sum_eq_zero fun s _ ↦ ite_eq_right (by omega)]
        exact le_trans zero_le_one (le_max_right M 1)
    linarith
  induction k generalizing i with
  | zero =>
    rw [pow_zero, pow_zero]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.ColFinite.one_apply_ne hij]
  | succ k ih =>
    rw [pow_succ', BandOperator.mul_apply_eq_sum_Icc A (A ^ k) hA i j]
    calc ‖∑ s ∈ Finset.Icc (i - q) (i + r), A i s * (A ^ k) s j‖
        ≤ ∑ s ∈ Finset.Icc (i - q) (i + r), ‖A i s‖ * (max M 1 + 1) ^ k :=
          (norm_sum_le _ _).trans <| Finset.sum_le_sum fun s _ ↦ by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (ih s) (norm_nonneg _)
      _ = (∑ s ∈ Finset.Icc (i - q) (i + r), ‖A i s‖) * (max M 1 + 1) ^ k :=
          (Finset.sum_mul ..).symm
      _ ≤ (max M 1 + 1) ^ (k + 1) := by
          rw [pow_succ']; exact mul_le_mul_of_nonneg_right (hrow i) (pow_nonneg hB k)

private lemma norm_cfL1_pow_le {r : ℕ} {a : ℕ → ℂ} {M : ℝ} (hM : ∀ i, ‖a i‖ ≤ M) (k i j : ℕ) :
    ‖(cfL1 r a ^ k) i j‖ ≤ (max M 1 + 1) ^ k :=
  norm_cf_pow_le_two_diag (by simpa [cfL1_def] using isBanded_matL1 r a) (fun i s ↦ by
    rw [cfL1_apply, matL1_apply]; split_ifs
    · simp [show (0 : ℝ) ≤ max M 1 from le_trans zero_le_one (le_max_right M 1)]
    · simp
    · simp [(hM s).trans (le_max_left M 1)]
    · simp) k i j

private lemma norm_cfL2_pow_le {q : ℕ} {b : ℕ → ℂ} {M : ℝ} (hM : ∀ i, ‖b i‖ ≤ M) (k i j : ℕ) :
    ‖(cfL2 q b ^ k) i j‖ ≤ (max M 1 + 1) ^ k :=
  norm_cf_pow_le_two_diag (by simpa [cfL2_def] using isBanded_matL2 q b) (fun i s ↦ by
    rw [cfL2_apply, matL2_apply]; split_ifs
    · simp [show (0 : ℝ) ≤ max M 1 from le_trans zero_le_one (le_max_right M 1)]
    · simp
    · simp [(hM s).trans (le_max_left M 1)]
    · simp) k i j

private lemma hasDerivAt_ofReal_pow_div_factorial (c : ℂ) (l : ℕ) (τ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ c * (x : ℂ) ^ (l + 1) / ((l + 1).factorial : ℂ))
      (c * (τ : ℂ) ^ l / (l.factorial : ℂ)) τ := by
  have h1 := (((Complex.ofRealCLM.hasDerivAt (x := τ)).fun_pow (l + 1)).const_mul c).div_const
    ((l + 1).factorial : ℂ)
  have heq : c * (↑(l + 1) * Complex.ofRealCLM τ ^ (l + 1 - 1) * Complex.ofRealCLM 1) /
      ((l + 1).factorial : ℂ) = c * (τ : ℂ) ^ l / (l.factorial : ℂ) := by
    have hne : ((l + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero l)
    rw [Nat.factorial_succ, Nat.cast_mul]
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, Nat.add_sub_cancel, mul_one]
    field_simp [hne]
  exact heq ▸ h1

private lemma norm_sub_sum_le_of_shift_deriv {t C B : ℝ} {d : ℕ} {u : ℕ → ℝ → ℂ}
    (hderiv : ∀ k, ∀ τ ∈ Set.Icc 0 t, HasDerivWithinAt (u k) (u (k + d) τ) (Set.Icc 0 t) τ)
    (hbound : ∀ k, ∀ τ ∈ Set.Icc 0 t, ‖u k τ‖ ≤ C * B ^ k) :
    ∀ N k, ∀ x ∈ Set.Icc 0 t,
      ‖u k x - ∑ l ∈ Finset.range N, u (k + d * l) 0 * (x : ℂ) ^ l / (l.factorial : ℂ)‖ ≤
        C * B ^ k * (B ^ d * x) ^ N / (N.factorial : ℝ) := by
  intro N
  induction N with
  | zero => intro k x hx; simpa using hbound k x hx
  | succ N ih =>
    intro k x hx
    let P : ℝ → ℂ := fun τ ↦
      ∑ l ∈ Finset.range (N + 1), u (k + d * l) 0 * (τ : ℂ) ^ l / (l.factorial : ℂ)
    let Q : ℝ → ℂ := fun τ ↦
      ∑ l ∈ Finset.range N, u (k + d + d * l) 0 * (τ : ℂ) ^ l / (l.factorial : ℂ)
    have hPeq : P = fun y : ℝ ↦ (∑ l ∈ Finset.range N,
        u (k + d * (l + 1)) 0 * (y : ℂ) ^ (l + 1) / ((l + 1).factorial : ℂ)) + u k 0 :=
      funext fun y ↦ by simp [P, Finset.sum_range_succ']
    have hP_deriv : ∀ τ, HasDerivAt P (Q τ) τ := fun τ ↦ by
      rw [hPeq]
      have hs : HasDerivAt (fun y : ℝ ↦ ∑ l ∈ Finset.range N,
          u (k + d * (l + 1)) 0 * (y : ℂ) ^ (l + 1) / ((l + 1).factorial : ℂ)) (Q τ) τ := by
        convert HasDerivAt.fun_sum fun l (_ : l ∈ Finset.range N) ↦
          hasDerivAt_ofReal_pow_div_factorial (u (k + d * (l + 1)) 0) l τ using 1
        exact Finset.sum_congr rfl fun l _ ↦ by rw [show k + d + d * l = k + d * (l + 1) by ring]
      simpa using hs.add_const (u k 0)
    have hftc := integral_eq_of_hasDerivWithinAt_Icc hx.1 (fun τ hτ ↦
      ((hderiv k τ ⟨hτ.1, hτ.2.trans hx.2⟩).mono (Set.Icc_subset_Icc_right hx.2)).fun_sub
        (hP_deriv τ).hasDerivWithinAt)
      (((show ContinuousOn (u (k + d)) (Set.Icc 0 t) from
        fun τ hτ ↦ (hderiv (k + d) τ hτ).continuousWithinAt).mono (Set.Icc_subset_Icc_right hx.2)
        ).sub (continuous_finsetSum _ fun l _ ↦
          (continuous_const.mul (Complex.continuous_ofReal.pow l)).div_const _).continuousOn)
    rw [show P 0 = u k 0 by rw [hPeq]; simp, sub_self, sub_zero] at hftc
    have hnorm : ‖u k x - P x‖ ≤
        ∫ τ in (0 : ℝ)..x, C * B ^ (k + d) * (B ^ d * τ) ^ N / (N.factorial : ℝ) := by
      rw [← hftc]
      exact intervalIntegral.norm_integral_le_of_norm_le hx.1
        (Filter.Eventually.of_forall fun τ hτ ↦ ih (k + d) τ ⟨hτ.1.le, hτ.2.trans hx.2⟩)
        (((continuous_const.mul ((continuous_const.mul continuous_id).pow N)).div_const _
          ).intervalIntegrable 0 x)
    refine hnorm.trans_eq ?_
    rw [show (fun τ : ℝ ↦ C * B ^ (k + d) * (B ^ d * τ) ^ N / (N.factorial : ℝ)) =
        fun τ : ℝ ↦ (C * B ^ (k + d) * (B ^ d) ^ N / (N.factorial : ℝ)) * τ ^ N from
        funext fun τ ↦ by rw [mul_pow]; ring,
      intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero N), sub_zero,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hpow : B ^ (k + d) * (B ^ d) ^ N * x ^ (N + 1) = B ^ k * (B ^ d * x) ^ (N + 1) := by
      rw [pow_add, mul_pow, pow_succ']; ring
    have hfac : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    have hN1 : ((N : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hfac, hN1]; linear_combination C * hpow

private lemma hasSum_of_shift_deriv {t C B : ℝ} {d : ℕ} {u : ℕ → ℝ → ℂ}
    (ht : 0 ≤ t)
    (hderiv : ∀ k, ∀ τ ∈ Set.Icc 0 t, HasDerivWithinAt (u k) (u (k + d) τ) (Set.Icc 0 t) τ)
    (hbound : ∀ k, ∀ τ ∈ Set.Icc 0 t, ‖u k τ‖ ≤ C * B ^ k) (k : ℕ) :
    HasSum (fun l : ℕ ↦ u (k + d * l) 0 * (t : ℂ) ^ l / (l.factorial : ℂ)) (u k t) := by
  have hsumb : Summable (fun l : ℕ ↦ u (k + d * l) 0 * (t : ℂ) ^ l / (l.factorial : ℂ)) :=
    Summable.of_norm_bounded (g := fun l ↦ (C * B ^ k) * ((B ^ d * t) ^ l / l.factorial))
      ((Real.summable_pow_div_factorial (B ^ d * t)).mul_left (C * B ^ k)) fun l ↦ by
        rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht,
          Complex.norm_natCast]
        calc ‖u (k + d * l) 0‖ * t ^ l / (l.factorial : ℝ)
            ≤ (C * B ^ (k + d * l)) * t ^ l / (l.factorial : ℝ) := by
              gcongr; exact hbound (k + d * l) 0 ⟨le_refl 0, ht⟩
          _ = C * B ^ k * ((B ^ d * t) ^ l / (l.factorial : ℝ)) := by
              rw [pow_add, pow_mul, mul_pow]; ring
  have htend : Filter.Tendsto (fun N ↦ ∑ l ∈ Finset.range N,
      u (k + d * l) 0 * (t : ℂ) ^ l / (l.factorial : ℂ)) Filter.atTop (𝓝 (u k t)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have ht0 : Filter.Tendsto (fun N : ℕ ↦ (C * B ^ k) * ((B ^ d * t) ^ N / (N.factorial : ℝ)))
        Filter.atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (FloorSemiring.tendsto_pow_div_factorial_atTop (B ^ d * t)).const_mul (C * B ^ k)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) ht0
    rw [norm_sub_rev]
    simpa only [mul_div_assoc] using
      norm_sub_sum_le_of_shift_deriv hderiv hbound N k t ⟨ht, le_refl t⟩
  exact (tendsto_nhds_unique hsumb.hasSum.tendsto_sum_nat htend) ▸ hsumb.hasSum

private lemma hasSum_intFactor_series {t B K : ℝ} {d : ℕ} (f : ℝ → ℂ) (g : ℕ → ℝ → ℂ)
    (ht : 0 ≤ t) (hK : 0 ≤ K) (hf : ContinuousOn f (Set.Icc 0 t))
    (hfK : ∀ τ ∈ Set.Icc 0 t, ‖f τ‖ ≤ K)
    (hg : ∀ l, ∀ τ ∈ Set.Icc 0 t,
      HasDerivWithinAt (g l) (g (l + d) τ - f τ * g l τ) (Set.Icc 0 t) τ)
    (hgB : ∀ l, ∀ τ ∈ Set.Icc 0 t, ‖g l τ‖ ≤ B ^ l) (k : ℕ) :
    HasSum (fun l : ℕ ↦ g (k + d * l) 0 * (t : ℂ) ^ l / (l.factorial : ℂ))
      ((Complex.exp (-∫ v in (0 : ℝ)..t, f v))⁻¹ * g k t) := by
  let u : ℕ → ℝ → ℂ := fun l τ ↦ (Complex.exp (-∫ v in (0 : ℝ)..τ, f v))⁻¹ * g l τ
  have hexp : ∀ τ ∈ Set.Icc 0 t,
      ‖(Complex.exp (-∫ v in (0 : ℝ)..τ, f v))⁻¹‖ ≤ Real.exp (K * t) := fun τ hτ ↦ by
    rw [Complex.exp_neg, inv_inv, Complex.norm_exp]
    refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := τ) (C := K)
      fun v hv ↦ by rw [Set.uIoc_of_le hτ.1] at hv; exact hfK v ⟨hv.1.le, hv.2.trans hτ.2⟩
    rw [sub_zero, abs_of_nonneg hτ.1] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hτ.2 hK)
  have hsum := hasSum_of_shift_deriv (u := u) ht
    (fun l τ hτ ↦ hasDerivWithinAt_inv_intFactor_mul hf (hg l) hτ)
    (fun l τ hτ ↦ by
      rw [show u l τ = _ from rfl, norm_mul]
      exact mul_le_mul (hexp τ hτ) (hgB l τ hτ) (norm_nonneg _) (Real.exp_nonneg _)) k
  simpa only [u, intervalIntegral.integral_same, neg_zero, Complex.exp_zero, inv_one, one_mul]
    using hsum

/-- Moment sequence `S(t)` of `L1` computed directly from initial data `a₀` via the exponential
series ratio. -/
def evolvedMomentL1 (r : ℕ) (a₀ : ℕ → ℂ) (t : ℝ) (k m _ : ℕ) : ℂ :=
  (∑' l : ℕ, momentL1 r a₀ (k + (r + 1) * l) m * (t : ℂ) ^ l / (l.factorial : ℂ)) /
    (∑' l : ℕ, momentL1 r a₀ ((r + 1) * l) 0 * (t : ℂ) ^ l / (l.factorial : ℂ))
theorem evolvedMomentL1_def (r : ℕ) (a₀ : ℕ → ℂ) (t : ℝ) (k m n : ℕ) :
    evolvedMomentL1 r a₀ t k m n =
      (∑' l : ℕ, momentL1 r a₀ (k + (r + 1) * l) m * (t : ℂ) ^ l / (l.factorial : ℂ)) /
        (∑' l : ℕ, momentL1 r a₀ ((r + 1) * l) 0 * (t : ℂ) ^ l / (l.factorial : ℂ)) := by rfl
@[simp, grind =] theorem evolvedMomentL1_apply (r : ℕ) (a₀ : ℕ → ℂ) (t : ℝ) (k m n : ℕ) :
    evolvedMomentL1 r a₀ t k m n =
      (∑' l : ℕ, momentL1 r a₀ (k + (r + 1) * l) m * (t : ℂ) ^ l / (l.factorial : ℂ)) /
        (∑' l : ℕ, momentL1 r a₀ ((r + 1) * l) 0 * (t : ℂ) ^ l / (l.factorial : ℂ)) := by rfl

/-- Moment sequence `S̃(t)` of `L2` computed directly from initial data `b₀` via the exponential
series ratio. -/
def evolvedMomentL2 (q : ℕ) (b₀ : ℕ → ℂ) (t : ℝ) (k _ n : ℕ) : ℂ :=
  (∑' l : ℕ, momentL2 q b₀ (k + (q + 1) * l) n * (t : ℂ) ^ l / (l.factorial : ℂ)) /
    (∑' l : ℕ, momentL2 q b₀ (n + (q + 1) * l) n * (t : ℂ) ^ l / (l.factorial : ℂ))
theorem evolvedMomentL2_def (q : ℕ) (b₀ : ℕ → ℂ) (t : ℝ) (k m n : ℕ) :
    evolvedMomentL2 q b₀ t k m n =
      (∑' l : ℕ, momentL2 q b₀ (k + (q + 1) * l) n * (t : ℂ) ^ l / (l.factorial : ℂ)) /
        (∑' l : ℕ, momentL2 q b₀ (n + (q + 1) * l) n * (t : ℂ) ^ l / (l.factorial : ℂ)) := by rfl
@[simp, grind =] theorem evolvedMomentL2_apply (q : ℕ) (b₀ : ℕ → ℂ) (t : ℝ) (k m n : ℕ) :
    evolvedMomentL2 q b₀ t k m n =
      (∑' l : ℕ, momentL2 q b₀ (k + (q + 1) * l) n * (t : ℂ) ^ l / (l.factorial : ℂ)) /
        (∑' l : ℕ, momentL2 q b₀ (n + (q + 1) * l) n * (t : ℂ) ^ l / (l.factorial : ℂ)) := by rfl

/-- Convergent exponential series for `(intFactorL1 r a t)⁻¹ * momentL1 r (a t) k m`. -/
theorem hasSum_momentL1_series {r : ℕ} {a : ℝ → ℕ → ℂ} {t : ℝ} (ht : 0 ≤ t)
    (ha : ∀ τ ∈ Set.Icc 0 t, ∀ j,
      HasDerivWithinAt (fun u ↦ a u j) (probRhs r (a τ) j) (Set.Icc 0 t) τ)
    (hbdd : ∃ M : ℝ, ∀ τ ∈ Set.Icc 0 t, ∀ i, ‖a τ i‖ ≤ M) {m : ℕ} (hm : m < r) (k : ℕ) :
    HasSum (fun l : ℕ ↦ momentL1 r (a 0) (k + (r + 1) * l) m * (t : ℂ) ^ l / (l.factorial : ℂ))
      ((intFactorL1 r a t)⁻¹ * momentL1 r (a t) k m) := by
  obtain ⟨M, hM⟩ := hbdd
  have hB : 0 ≤ max M 1 + 1 := by have := le_max_right M 1; linarith
  exact hasSum_intFactor_series (fun u ↦ momentL1 r (a u) (r + 1) 0)
    (fun l u ↦ momentL1 r (a u) l m) ht (pow_nonneg hB (r + 1))
    (fun u hu ↦ by simpa only [momentL1_apply] using
      (hasDerivWithinAt_cfL1_pow r a (Set.Icc 0 t) u (ha u hu) (r + 1) 0 0).continuousWithinAt)
    (fun v hv ↦ by rw [momentL1_apply]; exact norm_cfL1_pow_le (hM v hv) (r + 1) 0 0)
    (fun l v hv ↦ by
      have h := hasDerivWithinAt_momentL1 a (Set.Icc 0 t) v (ha v hv) hm l
      rwa [show l + r + 1 = l + (r + 1) by omega] at h)
    (fun l v hv ↦ by rw [momentL1_apply]; exact norm_cfL1_pow_le (hM v hv) l m 0) k

/-- Nonvanishing of the denominator series in the `L1` exponential moment formula. -/
theorem tsum_momentL1_denom_ne_zero {r : ℕ} (hr : 1 ≤ r) {a : ℝ → ℕ → ℂ} {t : ℝ} (ht : 0 ≤ t)
    (ha : ∀ τ ∈ Set.Icc 0 t, ∀ j,
      HasDerivWithinAt (fun u ↦ a u j) (probRhs r (a τ) j) (Set.Icc 0 t) τ)
    (hbdd : ∃ M : ℝ, ∀ τ ∈ Set.Icc 0 t, ∀ i, ‖a τ i‖ ≤ M) :
    (∑' l : ℕ, momentL1 r (a 0) ((r + 1) * l) 0 * (t : ℂ) ^ l / (l.factorial : ℂ)) ≠ 0 := by
  have h0 := hasSum_momentL1_series ht ha hbdd (m := 0) hr 0
  simp only [zero_add, momentL1_zero_zero, mul_one] at h0
  rw [h0.tsum_eq]; exact inv_ne_zero (intFactorL1_ne_zero r a t)

/-- Exponential series ratio formula for the evolving moments of `L1`. -/
theorem momentL1_eq_tsum_div {r : ℕ} (hr : 1 ≤ r) {a : ℝ → ℕ → ℂ} {t : ℝ} (ht : 0 ≤ t)
    (ha : ∀ τ ∈ Set.Icc 0 t, ∀ j,
      HasDerivWithinAt (fun u ↦ a u j) (probRhs r (a τ) j) (Set.Icc 0 t) τ)
    (hbdd : ∃ M : ℝ, ∀ τ ∈ Set.Icc 0 t, ∀ i, ‖a τ i‖ ≤ M) {m : ℕ} (hm : m < r) (k : ℕ) :
    momentL1 r (a t) k m =
      (∑' l : ℕ, momentL1 r (a 0) (k + (r + 1) * l) m * (t : ℂ) ^ l / (l.factorial : ℂ)) /
        (∑' l : ℕ, momentL1 r (a 0) ((r + 1) * l) 0 * (t : ℂ) ^ l / (l.factorial : ℂ)) := by
  have hnum := (hasSum_momentL1_series ht ha hbdd hm k).tsum_eq
  have hden := (hasSum_momentL1_series ht ha hbdd (m := 0) hr 0).tsum_eq
  simp only [zero_add, momentL1_zero_zero, mul_one] at hden
  rw [hnum, hden, mul_div_cancel_left₀ _ (inv_ne_zero (intFactorL1_ne_zero r a t))]

/-- Convergent exponential series for `(intFactorL2 q b n t)⁻¹ * momentL2 q (b t) k n`. -/
theorem hasSum_momentL2_series {q : ℕ} {b : ℝ → ℕ → ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hb : ∀ τ ∈ Set.Icc 0 t, ∀ j,
      HasDerivWithinAt (fun u ↦ b u j) (sumbRhs q (b τ) j) (Set.Icc 0 t) τ)
    (hbdd : ∃ M : ℝ, ∀ τ ∈ Set.Icc 0 t, ∀ i, ‖b τ i‖ ≤ M) {n : ℕ} (hn : n < q) (k : ℕ) :
    HasSum (fun l : ℕ ↦ momentL2 q (b 0) (k + (q + 1) * l) n * (t : ℂ) ^ l / (l.factorial : ℂ))
      ((intFactorL2 q b n t)⁻¹ * momentL2 q (b t) k n) := by
  obtain ⟨M, hM⟩ := hbdd
  have hB : 0 ≤ max M 1 + 1 := by have := le_max_right M 1; linarith
  exact hasSum_intFactor_series (fun u ↦ momentL2 q (b u) (n + q + 1) n)
    (fun l u ↦ momentL2 q (b u) l n) ht (pow_nonneg hB (n + q + 1))
    (fun u hu ↦ by simpa only [momentL2_apply] using
      (hasDerivWithinAt_cfL2_pow q b (Set.Icc 0 t) u (hb u hu) (n + q + 1) 0 n).continuousWithinAt)
    (fun v hv ↦ by rw [momentL2_apply]; exact norm_cfL2_pow_le (hM v hv) (n + q + 1) 0 n)
    (fun l v hv ↦ by
      have h := hasDerivWithinAt_momentL2 b (Set.Icc 0 t) v (hb v hv) hn l
      rwa [show l + q + 1 = l + (q + 1) by omega] at h)
    (fun l v hv ↦ by rw [momentL2_apply]; exact norm_cfL2_pow_le (hM v hv) l 0 n) k

/-- Nonvanishing of the denominator series in the `L2` exponential moment formula. -/
theorem tsum_momentL2_denom_ne_zero {q : ℕ} {b : ℝ → ℕ → ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hb : ∀ τ ∈ Set.Icc 0 t, ∀ j,
      HasDerivWithinAt (fun u ↦ b u j) (sumbRhs q (b τ) j) (Set.Icc 0 t) τ)
    (hbdd : ∃ M : ℝ, ∀ τ ∈ Set.Icc 0 t, ∀ i, ‖b τ i‖ ≤ M) {n : ℕ} (hn : n < q) :
    (∑' l : ℕ, momentL2 q (b 0) (n + (q + 1) * l) n * (t : ℂ) ^ l / (l.factorial : ℂ)) ≠ 0 := by
  have h0 := hasSum_momentL2_series ht hb hbdd hn n
  rw [momentL2_self, mul_one] at h0
  rw [h0.tsum_eq]; exact inv_ne_zero (intFactorL2_ne_zero q b n t)

/-- Exponential series ratio formula for the evolving moments of `L2`. -/
theorem momentL2_eq_tsum_div {q : ℕ} {b : ℝ → ℕ → ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hb : ∀ τ ∈ Set.Icc 0 t, ∀ j,
      HasDerivWithinAt (fun u ↦ b u j) (sumbRhs q (b τ) j) (Set.Icc 0 t) τ)
    (hbdd : ∃ M : ℝ, ∀ τ ∈ Set.Icc 0 t, ∀ i, ‖b τ i‖ ≤ M) {n : ℕ} (hn : n < q) (k : ℕ) :
    momentL2 q (b t) k n =
      (∑' l : ℕ, momentL2 q (b 0) (k + (q + 1) * l) n * (t : ℂ) ^ l / (l.factorial : ℂ)) /
        (∑' l : ℕ, momentL2 q (b 0) (n + (q + 1) * l) n * (t : ℂ) ^ l / (l.factorial : ℂ)) := by
  have hnum := (hasSum_momentL2_series ht hb hbdd hn k).tsum_eq
  have hden := (hasSum_momentL2_series ht hb hbdd hn n).tsum_eq
  rw [momentL2_self, mul_one] at hden
  rw [hnum, hden, mul_div_cancel_left₀ _ (inv_ne_zero (intFactorL2_ne_zero q b n t))]

end IntegralAndSeries

/-! ### Local Existence, Uniqueness, and Inverse-Spectral Integration on $\ell^\infty$ -/

section LocalExistenceAndIntegration

private lemma norm_le_of_mem_closedBall {E : Type*} [NormedAddCommGroup E] {x₀ x : E} {R : ℝ}
    (hx : x ∈ Metric.closedBall x₀ R) : ‖x‖ ≤ ‖x₀‖ + R := by
  have := Metric.mem_closedBall.mp hx; rw [dist_eq_norm] at this
  calc ‖x‖ = ‖(x - x₀) + x₀‖ := by rw [sub_add_cancel]
    _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
    _ ≤ ‖x₀‖ + R := by linarith

private lemma norm_probRhs_coord_le (r : ℕ) (a : lp (fun _ : ℕ ↦ ℂ) ⊤) (i : ℕ) :
    ‖probRhs r (fun j ↦ a j) i‖ ≤ 2 * ‖a‖ ^ (r + 1) := by
  have ha : ∀ j, ‖a j‖ ≤ ‖a‖ := fun j ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero a j
  have hp : ∀ f : ℕ → ℕ, ‖∏ j ∈ Finset.Icc 1 r, a (f j)‖ ≤ ‖a‖ ^ r := fun f ↦ by
    rw [norm_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ha (f j)).trans_eq
      (by simp [Nat.card_Icc])
  rw [probRhs_apply, norm_mul]
  refine (mul_le_mul (ha i) (norm_sub_le _ _) (norm_nonneg _) (norm_nonneg _)).trans ?_
  have hp2 : ‖if r ≤ i then ∏ j ∈ Finset.Icc 1 r, a (i - j) else 0‖ ≤ ‖a‖ ^ r := by
    split_ifs
    · exact hp _
    · rw [norm_zero]; positivity
  calc ‖a‖ * (‖∏ j ∈ Finset.Icc 1 r, a (i + j)‖ +
          ‖if r ≤ i then ∏ j ∈ Finset.Icc 1 r, a (i - j) else 0‖)
      ≤ ‖a‖ * (‖a‖ ^ r + ‖a‖ ^ r) := by gcongr; exact hp _
    _ = 2 * ‖a‖ ^ (r + 1) := by rw [pow_succ']; ring

/-- Vector field of the semi-infinite multiplicative Bogoyavlensky lattice on
`lp (fun _ : ℕ ↦ ℂ) ⊤`. -/
def probVecField (r : ℕ) (a : lp (fun _ : ℕ ↦ ℂ) ⊤) : lp (fun _ : ℕ ↦ ℂ) ⊤ :=
  ⟨probRhs r (fun j ↦ a j), memℓp_infty_iff.mpr
    ⟨2 * ‖a‖ ^ (r + 1), by rintro _ ⟨i, rfl⟩; exact norm_probRhs_coord_le r a i⟩⟩
theorem probVecField_def (r : ℕ) (a : lp (fun _ : ℕ ↦ ℂ) ⊤) :
    (probVecField r a : ℕ → ℂ) = probRhs r (fun j ↦ a j) := by rfl
@[simp, grind =] theorem probVecField_apply (r : ℕ) (a : lp (fun _ : ℕ ↦ ℂ) ⊤) (i : ℕ) :
    probVecField r a i = probRhs r (fun j ↦ a j) i := by rfl

/-- Norm bound `‖probVecField r a‖ ≤ 2 * ‖a‖ ^ (r + 1)` on `lp (fun _ : ℕ ↦ ℂ) ⊤`. -/
theorem norm_probVecField_le (r : ℕ) (a : lp (fun _ : ℕ ↦ ℂ) ⊤) :
    ‖probVecField r a‖ ≤ 2 * ‖a‖ ^ (r + 1) :=
  lp.norm_le_of_forall_le (by positivity) (norm_probRhs_coord_le r a)

private lemma norm_sumbRhs_diff_le (q i : ℕ) {f : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ j, ‖f j‖ ≤ C) :
    ‖(∑ j ∈ Finset.Icc 1 q, f (i + j)) - ∑ j ∈ Finset.Icc 1 (min q i), f (i - j)‖ ≤
      2 * (q : ℝ) * C := by
  have h1 : ‖∑ j ∈ Finset.Icc 1 q, f (i + j)‖ ≤ (q : ℝ) * C :=
    (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun j _ ↦ hf _).trans_eq <| by
      rw [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
  have h2 : ‖∑ j ∈ Finset.Icc 1 (min q i), f (i - j)‖ ≤ (q : ℝ) * C :=
    (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun j _ ↦ hf _).trans <| by
      rw [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
      gcongr; exact_mod_cast min_le_left q i
  exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma norm_sumbRhs_coord_le (q : ℕ) (b : lp (fun _ : ℕ ↦ ℂ) ⊤) (i : ℕ) :
    ‖sumbRhs q (fun j ↦ b j) i‖ ≤ 2 * (q : ℝ) * ‖b‖ ^ 2 := by
  have hb : ∀ j, ‖b j‖ ≤ ‖b‖ := fun j ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero b j
  rw [sumbRhs_apply, norm_mul]
  exact (mul_le_mul (hb i) (norm_sumbRhs_diff_le q i (norm_nonneg _) hb) (norm_nonneg _)
    (norm_nonneg _)).trans_eq (by ring)

/-- Vector field of the semi-infinite additive Bogoyavlensky lattice on
`lp (fun _ : ℕ ↦ ℂ) ⊤`. -/
def sumbVecField (q : ℕ) (b : lp (fun _ : ℕ ↦ ℂ) ⊤) : lp (fun _ : ℕ ↦ ℂ) ⊤ :=
  ⟨sumbRhs q (fun j ↦ b j), memℓp_infty_iff.mpr
    ⟨2 * (q : ℝ) * ‖b‖ ^ 2, by rintro _ ⟨i, rfl⟩; exact norm_sumbRhs_coord_le q b i⟩⟩
theorem sumbVecField_def (q : ℕ) (b : lp (fun _ : ℕ ↦ ℂ) ⊤) :
    (sumbVecField q b : ℕ → ℂ) = sumbRhs q (fun j ↦ b j) := by rfl
@[simp, grind =] theorem sumbVecField_apply (q : ℕ) (b : lp (fun _ : ℕ ↦ ℂ) ⊤) (i : ℕ) :
    sumbVecField q b i = sumbRhs q (fun j ↦ b j) i := by rfl

/-- Norm bound `‖sumbVecField q b‖ ≤ 2 * q * ‖b‖ ^ 2` on `lp (fun _ : ℕ ↦ ℂ) ⊤`. -/
theorem norm_sumbVecField_le (q : ℕ) (b : lp (fun _ : ℕ ↦ ℂ) ⊤) :
    ‖sumbVecField q b‖ ≤ 2 * (q : ℝ) * ‖b‖ ^ 2 :=
  lp.norm_le_of_forall_le (by positivity) (norm_sumbRhs_coord_le q b)

private lemma norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) {f g : ι → ℂ} {M D : ℝ}
    (hM : 0 ≤ M) (hD : 0 ≤ D) (hf : ∀ j ∈ s, ‖f j‖ ≤ M) (hg : ∀ j ∈ s, ‖g j‖ ≤ M)
    (hfg : ∀ j ∈ s, ‖f j - g j‖ ≤ D) :
    ‖∏ j ∈ s, f j - ∏ j ∈ s, g j‖ ≤ (s.card : ℝ) * M ^ (s.card - 1) * D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      Nat.add_sub_cancel]
    have hP : ‖∏ j ∈ s, f j‖ ≤ M ^ s.card := by
      rw [norm_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
        fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)).trans_eq (by simp)
    have h1 : ‖(f a - g a) * ∏ j ∈ s, f j‖ ≤ D * M ^ s.card := by
      rw [norm_mul]; exact mul_le_mul (hfg a (Finset.mem_insert_self a s)) hP (norm_nonneg _) hD
    have h2 : ‖g a * (∏ j ∈ s, f j - ∏ j ∈ s, g j)‖ ≤ (s.card : ℝ) * M ^ s.card * D := by
      rw [norm_mul]
      refine (mul_le_mul (hg a (Finset.mem_insert_self a s))
        (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
          (fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))
          (fun j hj ↦ hfg j (Finset.mem_insert_of_mem hj))) (norm_nonneg _) hM).trans_eq ?_
      rcases Nat.eq_zero_or_pos s.card with h0 | hpos
      · simp [h0]
      · rw [show M * ((s.card : ℝ) * M ^ (s.card - 1) * D) =
          (s.card : ℝ) * (M * M ^ (s.card - 1)) * D by ring, ← pow_succ', Nat.sub_add_cancel hpos]
    rw [show f a * ∏ j ∈ s, f j - g a * ∏ j ∈ s, g j =
      (f a - g a) * ∏ j ∈ s, f j + g a * (∏ j ∈ s, f j - ∏ j ∈ s, g j) by ring]
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by push_cast; ring))

/-- Local Lipschitz bound for `probVecField r` on `Metric.closedBall a₀ R`. -/
theorem lipschitzOnWith_probVecField (r : ℕ) (a₀ : lp (fun _ : ℕ ↦ ℂ) ⊤) {R : ℝ} (hR : 0 ≤ R) :
    LipschitzOnWith ⟨2 * ((r + 1 : ℕ) : ℝ) * (‖a₀‖ + R) ^ r, by positivity⟩ (probVecField r)
      (Metric.closedBall a₀ R) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hxM : ∀ i, ‖x i‖ ≤ ‖a₀‖ + R := fun i ↦
    (lp.norm_apply_le_norm ENNReal.top_ne_zero x i).trans (norm_le_of_mem_closedBall hx)
  have hyM : ∀ i, ‖y i‖ ≤ ‖a₀‖ + R := fun i ↦
    (lp.norm_apply_le_norm ENNReal.top_ne_zero y i).trans (norm_le_of_mem_closedBall hy)
  have hxy : ∀ i, ‖x i - y i‖ ≤ ‖x - y‖ := fun i ↦ by
    simpa [lp.coeFn_sub] using lp.norm_apply_le_norm ENNReal.top_ne_zero (x - y) i
  refine lp.norm_le_of_forall_le (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _)) fun i ↦ ?_
  rw [lp.coeFn_sub, Pi.sub_apply, probVecField_apply, probVecField_apply,
    probRhs_apply, probRhs_apply]
  have hpa : ∀ z : lp (fun _ : ℕ ↦ ℂ) ⊤,
      z i * ∏ j ∈ Finset.Icc 1 r, z (i + j) = ∏ j ∈ Finset.Icc 0 r, z (i + j) := fun z ↦ by
    rw [← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le r), Finset.prod_insert (by simp),
      zero_add, add_zero]
  have hps : ∀ z : lp (fun _ : ℕ ↦ ℂ) ⊤,
      z i * ∏ j ∈ Finset.Icc 1 r, z (i - j) = ∏ j ∈ Finset.Icc 0 r, z (i - j) := fun z ↦ by
    rw [← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le r), Finset.prod_insert (by simp),
      zero_add, Nat.sub_zero]
  have hdiff : ∀ f : ℕ → ℕ,
      ‖∏ j ∈ Finset.Icc 0 r, x (f j) - ∏ j ∈ Finset.Icc 0 r, y (f j)‖ ≤
        ((r + 1 : ℕ) : ℝ) * (‖a₀‖ + R) ^ r * ‖x - y‖ := fun f ↦ by
    simpa only [show (Finset.Icc 0 r).card = r + 1 by simp [Nat.card_Icc], Nat.add_sub_cancel] using
      norm_prod_sub_prod_le (Finset.Icc 0 r) (f := fun j ↦ x (f j)) (g := fun j ↦ y (f j))
        (by positivity) (norm_nonneg _) (fun j _ ↦ hxM _) (fun j _ ↦ hyM _) (fun j _ ↦ hxy _)
  have h2 : ‖(if r ≤ i then ∏ j ∈ Finset.Icc 0 r, x (i - j) else 0) -
        (if r ≤ i then ∏ j ∈ Finset.Icc 0 r, y (i - j) else 0)‖ ≤
      ((r + 1 : ℕ) : ℝ) * (‖a₀‖ + R) ^ r * ‖x - y‖ := by
    split_ifs
    · exact hdiff _
    · rw [sub_self, norm_zero]; positivity
  rw [show x i * ((∏ j ∈ Finset.Icc 1 r, x (i + j)) -
        if r ≤ i then ∏ j ∈ Finset.Icc 1 r, x (i - j) else 0) -
      y i * ((∏ j ∈ Finset.Icc 1 r, y (i + j)) -
        if r ≤ i then ∏ j ∈ Finset.Icc 1 r, y (i - j) else 0) =
      (∏ j ∈ Finset.Icc 0 r, x (i + j) - ∏ j ∈ Finset.Icc 0 r, y (i + j)) -
        ((if r ≤ i then ∏ j ∈ Finset.Icc 0 r, x (i - j) else 0) -
          (if r ≤ i then ∏ j ∈ Finset.Icc 0 r, y (i - j) else 0)) by
    split_ifs
    · rw [mul_sub, mul_sub, hpa x, hpa y, hps x, hps y]; ring
    · rw [sub_zero, sub_zero, hpa x, hpa y, sub_self, sub_zero]]
  exact (norm_sub_le _ _).trans ((add_le_add (hdiff _) h2).trans_eq (by
    change _ = 2 * ((r + 1 : ℕ) : ℝ) * (‖a₀‖ + R) ^ r * ‖x - y‖; ring))

/-- Local Lipschitz bound for `sumbVecField q` on `Metric.closedBall b₀ R`. -/
theorem lipschitzOnWith_sumbVecField (q : ℕ) (b₀ : lp (fun _ : ℕ ↦ ℂ) ⊤) {R : ℝ} (hR : 0 ≤ R) :
    LipschitzOnWith ⟨4 * (q : ℝ) * (‖b₀‖ + R), by positivity⟩ (sumbVecField q)
      (Metric.closedBall b₀ R) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hxM : ∀ i, ‖x i‖ ≤ ‖b₀‖ + R := fun i ↦
    (lp.norm_apply_le_norm ENNReal.top_ne_zero x i).trans (norm_le_of_mem_closedBall hx)
  have hyM : ∀ i, ‖y i‖ ≤ ‖b₀‖ + R := fun i ↦
    (lp.norm_apply_le_norm ENNReal.top_ne_zero y i).trans (norm_le_of_mem_closedBall hy)
  have hxy : ∀ i, ‖x i - y i‖ ≤ ‖x - y‖ := fun i ↦ by
    simpa [lp.coeFn_sub] using lp.norm_apply_le_norm ENNReal.top_ne_zero (x - y) i
  refine lp.norm_le_of_forall_le (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _)) fun i ↦ ?_
  rw [lp.coeFn_sub, Pi.sub_apply, sumbVecField_apply, sumbVecField_apply,
    sumbRhs_apply, sumbRhs_apply]
  let S : lp (fun _ : ℕ ↦ ℂ) ⊤ → ℂ := fun z ↦
    (∑ j ∈ Finset.Icc 1 q, z (i + j)) - ∑ j ∈ Finset.Icc 1 (min q i), z (i - j)
  have hSx : ‖S x‖ ≤ 2 * (q : ℝ) * (‖b₀‖ + R) :=
    norm_sumbRhs_diff_le q i (by positivity) hxM
  have hSxy : ‖S x - S y‖ ≤ 2 * (q : ℝ) * ‖x - y‖ := by
    rw [show S x - S y = (∑ j ∈ Finset.Icc 1 q, (x (i + j) - y (i + j))) -
      ∑ j ∈ Finset.Icc 1 (min q i), (x (i - j) - y (i - j)) by
      simp only [S, Finset.sum_sub_distrib]; ring]
    exact norm_sumbRhs_diff_le q i (norm_nonneg _) hxy
  change ‖x i * S x - y i * S y‖ ≤ _
  rw [show x i * S x - y i * S y = (x i - y i) * S x + y i * (S x - S y) by ring]
  calc ‖(x i - y i) * S x + y i * (S x - S y)‖
      ≤ ‖x i - y i‖ * ‖S x‖ + ‖y i‖ * ‖S x - S y‖ := by
        rw [← norm_mul, ← norm_mul]; exact norm_add_le _ _
    _ ≤ ‖x - y‖ * (2 * (q : ℝ) * (‖b₀‖ + R)) + (‖b₀‖ + R) * (2 * (q : ℝ) * ‖x - y‖) :=
        add_le_add (mul_le_mul (hxy i) hSx (norm_nonneg _) (norm_nonneg _))
          (mul_le_mul (hyM i) hSxy (norm_nonneg _) (by positivity))
    _ = (⟨4 * (q : ℝ) * (‖b₀‖ + R), by positivity⟩ : ℝ≥0) * ‖x - y‖ := by
        change _ = 4 * (q : ℝ) * (‖b₀‖ + R) * ‖x - y‖; ring

/-- Automatic nonvanishing along multiplicative linear ODEs on `Set.Ico 0 δ`. -/
theorem ne_zero_of_mul_deriv {δ : ℝ} {u g : ℝ → ℂ} (hu0 : u 0 ≠ 0)
    (hg : ContinuousOn g (Set.Ico 0 δ))
    (hderiv : ∀ t ∈ Set.Ico 0 δ, HasDerivWithinAt u (u t * g t) (Set.Ico 0 δ) t)
    {t : ℝ} (ht : t ∈ Set.Ico 0 δ) : u t ≠ 0 := by
  have hsub : Set.Icc 0 t ⊆ Set.Ico 0 δ := fun τ hτ ↦ ⟨hτ.1, hτ.2.trans_lt ht.2⟩
  have hint := integral_eq_of_hasDerivWithinAt_Icc ht.1 (fun τ hτ ↦ by
    convert ((hderiv τ (hsub hτ)).mono hsub).fun_mul
      (hasDerivWithinAt_exp_neg_integral_Icc (hg.mono hsub) hτ) using 1; ring)
    (continuousOn_const (c := (0 : ℂ)))
  simp only [intervalIntegral.integral_zero, intervalIntegral.integral_same, neg_zero,
    Complex.exp_zero, mul_one] at hint
  exact left_ne_zero_of_mul ((sub_eq_zero.mp hint.symm).symm ▸ hu0)

private lemma probSol_ne_zero_of_initial {r : ℕ} {T : ℝ} {a : ℝ → ℕ → ℂ} (ha0 : ∀ i, a 0 i ≠ 0)
    (hderiv : ∀ t ∈ Set.Ico 0 T, ∀ i,
      HasDerivWithinAt (fun τ ↦ a τ i) (probRhs r (a t) i) (Set.Ico 0 T) t)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) (i : ℕ) : a t i ≠ 0 := by
  have hcont : ∀ j, ContinuousOn (fun τ ↦ a τ j) (Set.Ico 0 T) :=
    fun j τ hτ ↦ (hderiv τ hτ j).continuousWithinAt
  have hg : ContinuousOn (fun τ ↦ (∏ j ∈ Finset.Icc 1 r, a τ (i + j)) -
      if r ≤ i then ∏ j ∈ Finset.Icc 1 r, a τ (i - j) else 0) (Set.Ico 0 T) := by
    refine (continuousOn_finsetProd _ fun j _ ↦ hcont (i + j)).sub ?_
    split_ifs
    · exact continuousOn_finsetProd _ fun j _ ↦ hcont (i - j)
    · exact continuousOn_const
  exact ne_zero_of_mul_deriv (ha0 i) hg
    (fun τ hτ ↦ by simpa only [probRhs_apply] using hderiv τ hτ i) ht

private lemma sumbSol_ne_zero_of_initial {q : ℕ} {T : ℝ} {b : ℝ → ℕ → ℂ} (hb0 : ∀ i, b 0 i ≠ 0)
    (hderiv : ∀ t ∈ Set.Ico 0 T, ∀ i,
      HasDerivWithinAt (fun τ ↦ b τ i) (sumbRhs q (b t) i) (Set.Ico 0 T) t)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) (i : ℕ) : b t i ≠ 0 := by
  have hcont : ∀ j, ContinuousOn (fun τ ↦ b τ j) (Set.Ico 0 T) :=
    fun j τ hτ ↦ (hderiv τ hτ j).continuousWithinAt
  exact ne_zero_of_mul_deriv (hb0 i)
    ((continuousOn_finsetSum _ fun j _ ↦ hcont (i + j)).sub
      (continuousOn_finsetSum _ fun j _ ↦ hcont (i - j)))
    (fun τ hτ ↦ by simpa only [sumbRhs_apply, Pi.sub_apply] using hderiv τ hτ i) ht

private lemma hankelDet_congr {r q : ℕ} (hr : 1 ≤ r) (hq : 1 ≤ q) (S₁ S₂ : ℕ → ℕ → ℕ → ℂ)
    (hS : ∀ l m n, m < r → n < q → S₁ l m n = S₂ l m n) (k : ℕ) :
    BandOperator.hankelDet r q S₁ k = BandOperator.hankelDet r q S₂ k := by
  rw [BandOperator.hankelDet_def, BandOperator.hankelDet_def]; congr 1; ext i j
  simp only [BandOperator.hankelSubmatrix_apply, BandOperator.hankelEntry_def]
  exact hS _ _ _ (Nat.mod_lt _ hr) (Nat.mod_lt _ hq)

private lemma hankelDetExt_congr {r q : ℕ} (hr : 1 ≤ r) (hq : 1 ≤ q) (S₁ S₂ : ℕ → ℕ → ℕ → ℂ)
    (hS : ∀ l m n, m < r → n < q → S₁ l m n = S₂ l m n) :
    ∀ k, BandOperator.hankelDetExt r q S₁ k = BandOperator.hankelDetExt r q S₂ k
  | 0 => by simp only [BandOperator.hankelDetExt_zero]
  | k + 1 => by simp only [BandOperator.hankelDetExt_succ]; exact hankelDet_congr hr hq S₁ S₂ hS k

/-- Uniqueness of locally uniformly bounded solutions to the multiplicative Bogoyavlensky lattice
on `Set.Ico 0 T` with nowhere-vanishing initial data. -/
theorem eq_of_isProbSol_locallyBounded {r : ℕ} (hr : 1 ≤ r) {T : ℝ} {a₁ a₂ : ℝ → ℕ → ℂ}
    (h0 : ∀ i, a₁ 0 i = a₂ 0 i) (hne0 : ∀ i, a₁ 0 i ≠ 0)
    (h1 : ∀ t ∈ Set.Ico 0 T, ∀ i,
      HasDerivWithinAt (fun τ ↦ a₁ τ i) (probRhs r (a₁ t) i) (Set.Ico 0 T) t)
    (hb1 : ∀ t ∈ Set.Ico 0 T, ∃ C : ℝ, ∀ τ ∈ Set.Icc 0 t, ∀ i, ‖a₁ τ i‖ ≤ C)
    (h2 : ∀ t ∈ Set.Ico 0 T, ∀ i,
      HasDerivWithinAt (fun τ ↦ a₂ τ i) (probRhs r (a₂ t) i) (Set.Ico 0 T) t)
    (hb2 : ∀ t ∈ Set.Ico 0 T, ∃ C : ℝ, ∀ τ ∈ Set.Icc 0 t, ∀ i, ‖a₂ τ i‖ ≤ C)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) (i : ℕ) : a₁ t i = a₂ t i := by
  have hsub : Set.Icc 0 t ⊆ Set.Ico 0 T := fun τ hτ ↦ ⟨hτ.1, hτ.2.trans_lt ht.2⟩
  have hmom : ∀ l m n, m < r → n < 1 → momentL1 r (a₁ t) l m = momentL1 r (a₂ t) l m :=
    fun l m _ hm _ ↦ by
      rw [momentL1_eq_tsum_div hr ht.1 (fun τ hτ j ↦ (h1 τ (hsub hτ) j).mono hsub) (hb1 t ht) hm l,
        momentL1_eq_tsum_div hr ht.1 (fun τ hτ j ↦ (h2 τ (hsub hτ) j).mono hsub) (hb2 t ht) hm l,
        funext h0]
  rw [a_eq_hankelDetExt_ratio_L1 hr (probSol_ne_zero_of_initial hne0 h1 ht) i,
    a_eq_hankelDetExt_ratio_L1 hr (probSol_ne_zero_of_initial (fun j ↦ h0 j ▸ hne0 j) h2 ht) i,
    hankelDet_congr hr (le_refl 1) (fun l m _ ↦ momentL1 r (a₁ t) l m)
      (fun l m _ ↦ momentL1 r (a₂ t) l m) hmom (i + 1),
    hankelDetExt_congr hr (le_refl 1) (fun l m _ ↦ momentL1 r (a₁ t) l m)
      (fun l m _ ↦ momentL1 r (a₂ t) l m) hmom i,
    hankelDet_congr hr (le_refl 1) (fun l m _ ↦ momentL1 r (a₁ t) l m)
      (fun l m _ ↦ momentL1 r (a₂ t) l m) hmom i]

/-- Uniqueness of locally uniformly bounded solutions to the additive Bogoyavlensky lattice on
`Set.Ico 0 T` with nowhere-vanishing initial data. -/
theorem eq_of_isSumbSol_locallyBounded {q : ℕ} (hq : 1 ≤ q) {T : ℝ} {b₁ b₂ : ℝ → ℕ → ℂ}
    (h0 : ∀ i, b₁ 0 i = b₂ 0 i) (hne0 : ∀ i, b₁ 0 i ≠ 0)
    (h1 : ∀ t ∈ Set.Ico 0 T, ∀ i,
      HasDerivWithinAt (fun τ ↦ b₁ τ i) (sumbRhs q (b₁ t) i) (Set.Ico 0 T) t)
    (hb1 : ∀ t ∈ Set.Ico 0 T, ∃ C : ℝ, ∀ τ ∈ Set.Icc 0 t, ∀ i, ‖b₁ τ i‖ ≤ C)
    (h2 : ∀ t ∈ Set.Ico 0 T, ∀ i,
      HasDerivWithinAt (fun τ ↦ b₂ τ i) (sumbRhs q (b₂ t) i) (Set.Ico 0 T) t)
    (hb2 : ∀ t ∈ Set.Ico 0 T, ∃ C : ℝ, ∀ τ ∈ Set.Icc 0 t, ∀ i, ‖b₂ τ i‖ ≤ C)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) (i : ℕ) : b₁ t i = b₂ t i := by
  have hsub : Set.Icc 0 t ⊆ Set.Ico 0 T := fun τ hτ ↦ ⟨hτ.1, hτ.2.trans_lt ht.2⟩
  have hmom : ∀ l m n, m < 1 → n < q → momentL2 q (b₁ t) l n = momentL2 q (b₂ t) l n :=
    fun l _ n _ hn ↦ by
      rw [momentL2_eq_tsum_div ht.1 (fun τ hτ j ↦ (h1 τ (hsub hτ) j).mono hsub) (hb1 t ht) hn l,
        momentL2_eq_tsum_div ht.1 (fun τ hτ j ↦ (h2 τ (hsub hτ) j).mono hsub) (hb2 t ht) hn l,
        funext h0]
  rw [b_eq_hankelDetExt_ratio_L2 hq (sumbSol_ne_zero_of_initial hne0 h1 ht) i,
    b_eq_hankelDetExt_ratio_L2 hq (sumbSol_ne_zero_of_initial (fun j ↦ h0 j ▸ hne0 j) h2 ht) i,
    hankelDet_congr (le_refl 1) hq (fun l _ n ↦ momentL2 q (b₁ t) l n)
      (fun l _ n ↦ momentL2 q (b₂ t) l n) hmom (i + q),
    hankelDetExt_congr (le_refl 1) hq (fun l _ n ↦ momentL2 q (b₁ t) l n)
      (fun l _ n ↦ momentL2 q (b₂ t) l n) hmom i,
    hankelDetExt_congr (le_refl 1) hq (fun l _ n ↦ momentL2 q (b₁ t) l n)
      (fun l _ n ↦ momentL2 q (b₂ t) l n) hmom (i + q),
    hankelDet_congr (le_refl 1) hq (fun l _ n ↦ momentL2 q (b₁ t) l n)
      (fun l _ n ↦ momentL2 q (b₂ t) l n) hmom i]

private lemma exists_autonomous_sol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (F : E → E) (x₀ : E) (L K : ℝ≥0) (hLpos : (0 : ℝ) < L)
    (hlip : LipschitzOnWith K F (Metric.closedBall x₀ 1))
    (hnorm : ∀ x ∈ Metric.closedBall x₀ 1, ‖F x‖ ≤ L) :
    ∃ δ > 0, ∃ α : ℝ → E, α 0 = x₀ ∧
      ∀ t ∈ Set.Icc 0 δ, HasDerivWithinAt α (F (α t)) (Set.Icc 0 δ) t := by
  let δ : ℝ := 1 / (L : ℝ)
  have hδ : 0 < δ := one_div_pos.mpr hLpos
  have hpl : IsPicardLindelof (fun _ ↦ F) (⟨0, le_refl 0, hδ.le⟩ : Set.Icc 0 δ) x₀ 1 0 L K :=
    { lipschitzOnWith := fun _ _ ↦ hlip, continuousOn := fun _ _ ↦ continuousOn_const
      norm_le := fun _ _ x hx ↦ hnorm x hx
      mul_max_le := by
        simp only [sub_zero, max_eq_left hδ.le, NNReal.coe_one, NNReal.coe_zero, δ]
        rw [mul_one_div_cancel hLpos.ne'] }
  obtain ⟨α, hα0, hα⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨δ, hδ, α, hα0, hα⟩

private lemma hasDerivWithinAt_eval_lp {F : ℝ → lp (fun _ : ℕ ↦ ℂ) ⊤}
    {f : lp (fun _ : ℕ ↦ ℂ) ⊤} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt F f s t) (i : ℕ) : HasDerivWithinAt (fun τ ↦ F τ i) (f i) s t := by
  have : Fact (1 ≤ (⊤ : ENNReal)) := ⟨le_top⟩
  exact ((lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) ⊤ i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t h

private lemma exists_bound_lp_Icc {δ : ℝ} {α : ℝ → lp (fun _ : ℕ ↦ ℂ) ⊤}
    (hcont : ContinuousOn α (Set.Icc 0 δ)) :
    ∃ C : ℝ, ∀ τ ∈ Set.Icc 0 δ, ∀ i, ‖α τ i‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  exact ⟨C, fun τ hτ i ↦ (lp.norm_apply_le_norm ENNReal.top_ne_zero (α τ) i).trans (hC τ hτ)⟩

/-- Local existence, uniqueness, and 3-step inverse-spectral integration for the semi-infinite
multiplicative Bogoyavlensky lattice on `lp (fun _ : ℕ ↦ ℂ) ⊤`. -/
theorem theorem2_prob_integration {r : ℕ} (hr : 1 ≤ r) (a₀ : lp (fun _ : ℕ ↦ ℂ) ⊤)
    (ha₀ : ∀ i, a₀ i ≠ 0) :
    ∃ δ > 0, ∃ a : ℝ → lp (fun _ : ℕ ↦ ℂ) ⊤,
      a 0 = a₀ ∧
      IsProbSol r (fun t i ↦ a t i) (Set.Ico 0 δ) ∧
      (∀ t ∈ Set.Ico 0 δ, HasDerivWithinAt a (probVecField r (a t)) (Set.Ico 0 δ) t) ∧
      (∀ a' : ℝ → ℕ → ℂ, (∀ i, a' 0 i = a₀ i) →
        (∀ t ∈ Set.Ico 0 δ, ∀ i,
          HasDerivWithinAt (fun τ ↦ a' τ i) (probRhs r (a' t) i) (Set.Ico 0 δ) t) →
        (∀ t ∈ Set.Ico 0 δ, ∃ C : ℝ, ∀ τ ∈ Set.Icc 0 t, ∀ i, ‖a' τ i‖ ≤ C) →
        ∀ t ∈ Set.Ico 0 δ, ∀ i, a' t i = a t i) ∧
      (∀ t ∈ Set.Ico 0 δ,
        let S := evolvedMomentL1 r (fun i ↦ a₀ i) t
        (∀ k m, m < r → S k m 0 = momentL1 r (fun i ↦ a t i) k m) ∧
        (∀ k, BandOperator.hankelDet r 1 S k ≠ 0) ∧
        (∀ i, a t i = BandOperator.hankelDet r 1 S (i + 1) *
          BandOperator.hankelDetExt r 1 S i / (BandOperator.hankelDet r 1 S i ^ 2))) := by
  let L : ℝ≥0 := ⟨2 * (‖a₀‖ + 1) ^ (r + 1) + 1, by positivity⟩
  let K : ℝ≥0 := ⟨2 * ((r + 1 : ℕ) : ℝ) * (‖a₀‖ + 1) ^ r, by positivity⟩
  obtain ⟨δ, hδ, a, ha0, ha_icc⟩ := exists_autonomous_sol (probVecField r) a₀ L K
    (by change (0 : ℝ) < 2 * (‖a₀‖ + 1) ^ (r + 1) + 1; positivity)
    (lipschitzOnWith_probVecField r a₀ zero_le_one) fun x hx ↦
      (norm_probVecField_le r x).trans <| by
        have := norm_le_of_mem_closedBall hx
        calc 2 * ‖x‖ ^ (r + 1) ≤ 2 * (‖a₀‖ + 1) ^ (r + 1) := by gcongr
          _ ≤ 2 * (‖a₀‖ + 1) ^ (r + 1) + 1 := by linarith
  have ha_ico : ∀ t ∈ Set.Ico 0 δ, HasDerivWithinAt a (probVecField r (a t)) (Set.Ico 0 δ) t :=
    fun t ht ↦ (ha_icc t (Set.Ico_subset_Icc_self ht)).mono Set.Ico_subset_Icc_self
  have ha_coord : ∀ t ∈ Set.Ico 0 δ, ∀ i,
      HasDerivWithinAt (fun τ ↦ a τ i) (probRhs r (fun j ↦ a t j) i) (Set.Ico 0 δ) t :=
    fun t ht i ↦ hasDerivWithinAt_eval_lp (ha_ico t ht) i
  have ha_ne : ∀ t ∈ Set.Ico 0 δ, ∀ i, a t i ≠ 0 :=
    fun t ht i ↦ probSol_ne_zero_of_initial (fun j ↦ by rw [ha0]; exact ha₀ j) ha_coord ht i
  have ha_bdd : ∃ C : ℝ, ∀ τ ∈ Set.Icc 0 δ, ∀ i, ‖a τ i‖ ≤ C :=
    exists_bound_lp_Icc fun t ht ↦ (ha_icc t ht).continuousWithinAt
  refine ⟨δ, hδ, a, ha0, isProbSol_iff.mpr ⟨ha_ne, fun t _ ↦
    ⟨‖a t‖, fun i ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero (a t) i⟩, ha_coord⟩, ha_ico,
    fun a' ha'0 ha'd ha'b t ht i ↦ eq_of_isProbSol_locallyBounded hr (fun j ↦ by rw [ha'0, ha0])
      (fun j ↦ by rw [ha'0]; exact ha₀ j) ha'd ha'b ha_coord
      (fun t' ht' ↦ let ⟨C, hC⟩ := ha_bdd; ⟨C, fun τ hτ ↦ hC τ ⟨hτ.1, hτ.2.trans ht'.2.le⟩⟩) ht i,
    fun t ht ↦ ?_⟩
  have hsub : Set.Icc 0 t ⊆ Set.Ico 0 δ := fun τ hτ ↦ ⟨hτ.1, hτ.2.trans_lt ht.2⟩
  have hbdd_t : ∃ M : ℝ, ∀ τ ∈ Set.Icc 0 t, ∀ i, ‖a τ i‖ ≤ M :=
    let ⟨C, hC⟩ := ha_bdd; ⟨C, fun τ hτ ↦ hC τ ⟨hτ.1, hτ.2.trans ht.2.le⟩⟩
  have hmom : ∀ k m, m < r →
      evolvedMomentL1 r (fun i ↦ a₀ i) t k m 0 = momentL1 r (fun i ↦ a t i) k m := fun k m hm ↦ by
    rw [evolvedMomentL1_apply,
      momentL1_eq_tsum_div hr ht.1 (fun τ hτ j ↦ (ha_coord τ (hsub hτ) j).mono hsub) hbdd_t hm k]
    simp only [ha0]
  have hmom' : ∀ l m n, m < r → n < 1 →
      evolvedMomentL1 r (fun i ↦ a₀ i) t l m n = momentL1 r (fun i ↦ a t i) l m :=
    fun l m n hm hn ↦ by obtain rfl : n = 0 := Nat.lt_one_iff.mp hn; exact hmom l m hm
  have hdet := hankelDet_congr hr (le_refl 1) (evolvedMomentL1 r (fun i ↦ a₀ i) t)
    (fun l m _ ↦ momentL1 r (fun i ↦ a t i) l m) hmom'
  have hdetExt := hankelDetExt_congr hr (le_refl 1) (evolvedMomentL1 r (fun i ↦ a₀ i) t)
    (fun l m _ ↦ momentL1 r (fun i ↦ a t i) l m) hmom'
  refine ⟨hmom, fun k ↦ ?_, fun i ↦ ?_⟩
  · rw [hdet k, hankelDet_momentL1_eq_prod hr (ha_ne t ht) k, Finset.prod_ne_zero_iff]
    exact fun s _ ↦ pow_ne_zero _ (ha_ne t ht s)
  · rw [hdet (i + 1), hdetExt i, hdet i]; exact a_eq_hankelDetExt_ratio_L1 hr (ha_ne t ht) i

/-- Local existence, uniqueness, and 3-step inverse-spectral integration for the semi-infinite
additive Bogoyavlensky lattice on `lp (fun _ : ℕ ↦ ℂ) ⊤`. -/
theorem theorem2_sumb_integration {q : ℕ} (hq : 1 ≤ q) (b₀ : lp (fun _ : ℕ ↦ ℂ) ⊤)
    (hb₀ : ∀ i, b₀ i ≠ 0) :
    ∃ δ > 0, ∃ b : ℝ → lp (fun _ : ℕ ↦ ℂ) ⊤,
      b 0 = b₀ ∧
      IsSumbSol q (fun t i ↦ b t i) (Set.Ico 0 δ) ∧
      (∀ t ∈ Set.Ico 0 δ, HasDerivWithinAt b (sumbVecField q (b t)) (Set.Ico 0 δ) t) ∧
      (∀ b' : ℝ → ℕ → ℂ, (∀ i, b' 0 i = b₀ i) →
        (∀ t ∈ Set.Ico 0 δ, ∀ i,
          HasDerivWithinAt (fun τ ↦ b' τ i) (sumbRhs q (b' t) i) (Set.Ico 0 δ) t) →
        (∀ t ∈ Set.Ico 0 δ, ∃ C : ℝ, ∀ τ ∈ Set.Icc 0 t, ∀ i, ‖b' τ i‖ ≤ C) →
        ∀ t ∈ Set.Ico 0 δ, ∀ i, b' t i = b t i) ∧
      (∀ t ∈ Set.Ico 0 δ,
        let S := evolvedMomentL2 q (fun i ↦ b₀ i) t
        (∀ k n, n < q → S k 0 n = momentL2 q (fun i ↦ b t i) k n) ∧
        (∀ k, BandOperator.hankelDet 1 q S k ≠ 0) ∧
        (∀ i, b t i = BandOperator.hankelDet 1 q S (i + q) *
          BandOperator.hankelDetExt 1 q S i /
          (BandOperator.hankelDetExt 1 q S (i + q) * BandOperator.hankelDet 1 q S i))) := by
  let L : ℝ≥0 := ⟨2 * (q : ℝ) * (‖b₀‖ + 1) ^ 2 + 1, by positivity⟩
  let K : ℝ≥0 := ⟨4 * (q : ℝ) * (‖b₀‖ + 1), by positivity⟩
  obtain ⟨δ, hδ, b, hb0, hb_icc⟩ := exists_autonomous_sol (sumbVecField q) b₀ L K
    (by change (0 : ℝ) < 2 * (q : ℝ) * (‖b₀‖ + 1) ^ 2 + 1; positivity)
    (lipschitzOnWith_sumbVecField q b₀ zero_le_one) fun x hx ↦
      (norm_sumbVecField_le q x).trans <| by
        have := norm_le_of_mem_closedBall hx
        calc 2 * (q : ℝ) * ‖x‖ ^ 2 ≤ 2 * (q : ℝ) * (‖b₀‖ + 1) ^ 2 := by gcongr
          _ ≤ 2 * (q : ℝ) * (‖b₀‖ + 1) ^ 2 + 1 := by linarith
  have hb_ico : ∀ t ∈ Set.Ico 0 δ, HasDerivWithinAt b (sumbVecField q (b t)) (Set.Ico 0 δ) t :=
    fun t ht ↦ (hb_icc t (Set.Ico_subset_Icc_self ht)).mono Set.Ico_subset_Icc_self
  have hb_coord : ∀ t ∈ Set.Ico 0 δ, ∀ i,
      HasDerivWithinAt (fun τ ↦ b τ i) (sumbRhs q (fun j ↦ b t j) i) (Set.Ico 0 δ) t :=
    fun t ht i ↦ hasDerivWithinAt_eval_lp (hb_ico t ht) i
  have hb_ne : ∀ t ∈ Set.Ico 0 δ, ∀ i, b t i ≠ 0 :=
    fun t ht i ↦ sumbSol_ne_zero_of_initial (fun j ↦ by rw [hb0]; exact hb₀ j) hb_coord ht i
  have hb_bdd : ∃ C : ℝ, ∀ τ ∈ Set.Icc 0 δ, ∀ i, ‖b τ i‖ ≤ C :=
    exists_bound_lp_Icc fun t ht ↦ (hb_icc t ht).continuousWithinAt
  refine ⟨δ, hδ, b, hb0, isSumbSol_iff.mpr ⟨hb_ne, fun t _ ↦
    ⟨‖b t‖, fun i ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero (b t) i⟩, hb_coord⟩, hb_ico,
    fun b' hb'0 hb'd hb'b t ht i ↦ eq_of_isSumbSol_locallyBounded hq (fun j ↦ by rw [hb'0, hb0])
      (fun j ↦ by rw [hb'0]; exact hb₀ j) hb'd hb'b hb_coord
      (fun t' ht' ↦ let ⟨C, hC⟩ := hb_bdd; ⟨C, fun τ hτ ↦ hC τ ⟨hτ.1, hτ.2.trans ht'.2.le⟩⟩) ht i,
    fun t ht ↦ ?_⟩
  have hsub : Set.Icc 0 t ⊆ Set.Ico 0 δ := fun τ hτ ↦ ⟨hτ.1, hτ.2.trans_lt ht.2⟩
  have hbdd_t : ∃ M : ℝ, ∀ τ ∈ Set.Icc 0 t, ∀ i, ‖b τ i‖ ≤ M :=
    let ⟨C, hC⟩ := hb_bdd; ⟨C, fun τ hτ ↦ hC τ ⟨hτ.1, hτ.2.trans ht.2.le⟩⟩
  have hmom : ∀ k n, n < q →
      evolvedMomentL2 q (fun i ↦ b₀ i) t k 0 n = momentL2 q (fun i ↦ b t i) k n := fun k n hn ↦ by
    rw [evolvedMomentL2_apply,
      momentL2_eq_tsum_div ht.1 (fun τ hτ j ↦ (hb_coord τ (hsub hτ) j).mono hsub) hbdd_t hn k]
    simp only [hb0]
  have hmom' : ∀ l m n, m < 1 → n < q →
      evolvedMomentL2 q (fun i ↦ b₀ i) t l m n = momentL2 q (fun i ↦ b t i) l n :=
    fun l m n hm hn ↦ by obtain rfl : m = 0 := Nat.lt_one_iff.mp hm; exact hmom l n hn
  have hdet := hankelDet_congr (le_refl 1) hq (evolvedMomentL2 q (fun i ↦ b₀ i) t)
    (fun l _ n ↦ momentL2 q (fun i ↦ b t i) l n) hmom'
  have hdetExt := hankelDetExt_congr (le_refl 1) hq (evolvedMomentL2 q (fun i ↦ b₀ i) t)
    (fun l _ n ↦ momentL2 q (fun i ↦ b t i) l n) hmom'
  refine ⟨hmom, fun k ↦ ?_, fun i ↦ ?_⟩
  · rw [hdet k]
    rcases lt_or_ge k q with hkq | hqk
    · rw [hankelDet_momentL2_lt_q hq (hb_ne t ht) hkq]; exact one_ne_zero
    · rw [show k = (k - q) + q by omega, hankelDet_momentL2_eq_prod hq (hb_ne t ht),
        Finset.prod_ne_zero_iff]
      exact fun s _ ↦ pow_ne_zero _ (hb_ne t ht s)
  · rw [hdet (i + q), hdetExt i, hdetExt (i + q), hdet i]
    exact b_eq_hankelDetExt_ratio_L2 hq (hb_ne t ht) i

/-- Combined local existence, uniqueness, and 3-step inverse-spectral integration on a common
interval `[0, δ)` for both semi-infinite Bogoyavlensky lattices on `lp (fun _ : ℕ ↦ ℂ) ⊤`. -/
theorem theorem2_bogoyavlensky_integration {r q : ℕ} (hr : 1 ≤ r) (hq : 1 ≤ q)
    (a₀ b₀ : lp (fun _ : ℕ ↦ ℂ) ⊤) (ha₀ : ∀ i, a₀ i ≠ 0) (hb₀ : ∀ i, b₀ i ≠ 0) :
    ∃ δ > 0, ∃ (a b : ℝ → lp (fun _ : ℕ ↦ ℂ) ⊤),
      a 0 = a₀ ∧ b 0 = b₀ ∧
      IsProbSol r (fun t i ↦ a t i) (Set.Ico 0 δ) ∧
      IsSumbSol q (fun t i ↦ b t i) (Set.Ico 0 δ) ∧
      (∀ t ∈ Set.Ico 0 δ, HasDerivWithinAt a (probVecField r (a t)) (Set.Ico 0 δ) t) ∧
      (∀ t ∈ Set.Ico 0 δ, HasDerivWithinAt b (sumbVecField q (b t)) (Set.Ico 0 δ) t) ∧
      (∀ a' : ℝ → ℕ → ℂ, (∀ i, a' 0 i = a₀ i) →
        (∀ t ∈ Set.Ico 0 δ, ∀ i,
          HasDerivWithinAt (fun τ ↦ a' τ i) (probRhs r (a' t) i) (Set.Ico 0 δ) t) →
        (∀ t ∈ Set.Ico 0 δ, ∃ C : ℝ, ∀ τ ∈ Set.Icc 0 t, ∀ i, ‖a' τ i‖ ≤ C) →
        ∀ t ∈ Set.Ico 0 δ, ∀ i, a' t i = a t i) ∧
      (∀ b' : ℝ → ℕ → ℂ, (∀ i, b' 0 i = b₀ i) →
        (∀ t ∈ Set.Ico 0 δ, ∀ i,
          HasDerivWithinAt (fun τ ↦ b' τ i) (sumbRhs q (b' t) i) (Set.Ico 0 δ) t) →
        (∀ t ∈ Set.Ico 0 δ, ∃ C : ℝ, ∀ τ ∈ Set.Icc 0 t, ∀ i, ‖b' τ i‖ ≤ C) →
        ∀ t ∈ Set.Ico 0 δ, ∀ i, b' t i = b t i) ∧
      (∀ t ∈ Set.Ico 0 δ,
        let Sa := evolvedMomentL1 r (fun i ↦ a₀ i) t
        let Sb := evolvedMomentL2 q (fun i ↦ b₀ i) t
        (∀ k m, m < r → Sa k m 0 = momentL1 r (fun i ↦ a t i) k m) ∧
        (∀ k, BandOperator.hankelDet r 1 Sa k ≠ 0) ∧
        (∀ i, a t i = BandOperator.hankelDet r 1 Sa (i + 1) *
          BandOperator.hankelDetExt r 1 Sa i / (BandOperator.hankelDet r 1 Sa i ^ 2)) ∧
        (∀ k n, n < q → Sb k 0 n = momentL2 q (fun i ↦ b t i) k n) ∧
        (∀ k, BandOperator.hankelDet 1 q Sb k ≠ 0) ∧
        (∀ i, b t i = BandOperator.hankelDet 1 q Sb (i + q) *
          BandOperator.hankelDetExt 1 q Sb i /
          (BandOperator.hankelDetExt 1 q Sb (i + q) * BandOperator.hankelDet 1 q Sb i))) := by
  obtain ⟨δ₁, hδ₁, a, ha0, ha_sol, ha_der, _, ha_alg⟩ := theorem2_prob_integration hr a₀ ha₀
  obtain ⟨δ₂, hδ₂, b, hb0, hb_sol, hb_der, _, hb_alg⟩ := theorem2_sumb_integration hq b₀ hb₀
  let δ := min δ₁ δ₂
  have hsub₁ : Set.Ico 0 δ ⊆ Set.Ico 0 δ₁ := Set.Ico_subset_Ico_right (min_le_left _ _)
  have hsub₂ : Set.Ico 0 δ ⊆ Set.Ico 0 δ₂ := Set.Ico_subset_Ico_right (min_le_right _ _)
  have ha_der' : ∀ t ∈ Set.Ico 0 δ, HasDerivWithinAt a (probVecField r (a t)) (Set.Ico 0 δ) t :=
    fun t ht ↦ (ha_der t (hsub₁ ht)).mono hsub₁
  have hb_der' : ∀ t ∈ Set.Ico 0 δ, HasDerivWithinAt b (sumbVecField q (b t)) (Set.Ico 0 δ) t :=
    fun t ht ↦ (hb_der t (hsub₂ ht)).mono hsub₂
  have ha_coord' : ∀ t ∈ Set.Ico 0 δ, ∀ i,
      HasDerivWithinAt (fun τ ↦ a τ i) (probRhs r (fun j ↦ a t j) i) (Set.Ico 0 δ) t :=
    fun t ht i ↦ (ha_sol.hasDerivWithinAt (hsub₁ ht) i).mono hsub₁
  have hb_coord' : ∀ t ∈ Set.Ico 0 δ, ∀ i,
      HasDerivWithinAt (fun τ ↦ b τ i) (sumbRhs q (fun j ↦ b t j) i) (Set.Ico 0 δ) t :=
    fun t ht i ↦ (hb_sol.hasDerivWithinAt (hsub₂ ht) i).mono hsub₂
  refine ⟨δ, lt_min hδ₁ hδ₂, a, b, ha0, hb0,
    isProbSol_iff.mpr ⟨fun t ht ↦ ha_sol.ne_zero (hsub₁ ht), fun t ht ↦ ha_sol.bounded (hsub₁ ht),
      ha_coord'⟩,
    isSumbSol_iff.mpr ⟨fun t ht ↦ hb_sol.ne_zero (hsub₂ ht), fun t ht ↦ hb_sol.bounded (hsub₂ ht),
      hb_coord'⟩,
    ha_der', hb_der',
    fun a' ha'0 ha'd ha'b t ht i ↦ eq_of_isProbSol_locallyBounded hr (fun j ↦ by rw [ha'0, ha0])
      (fun j ↦ by rw [ha'0]; exact ha₀ j) ha'd ha'b ha_coord' (fun t' ht' ↦
        exists_bound_lp_Icc ((show ContinuousOn a (Set.Ico 0 δ) from
          fun τ hτ ↦ (ha_der' τ hτ).continuousWithinAt).mono
            fun τ hτ ↦ ⟨hτ.1, hτ.2.trans_lt ht'.2⟩))
      ht i,
    fun b' hb'0 hb'd hb'b t ht i ↦ eq_of_isSumbSol_locallyBounded hq (fun j ↦ by rw [hb'0, hb0])
      (fun j ↦ by rw [hb'0]; exact hb₀ j) hb'd hb'b hb_coord' (fun t' ht' ↦
        exists_bound_lp_Icc ((show ContinuousOn b (Set.Ico 0 δ) from
          fun τ hτ ↦ (hb_der' τ hτ).continuousWithinAt).mono
            fun τ hτ ↦ ⟨hτ.1, hτ.2.trans_lt ht'.2⟩))
      ht i,
    fun t ht ↦ by
      obtain ⟨h1, h2, h3⟩ := ha_alg t (hsub₁ ht)
      obtain ⟨h4, h5, h6⟩ := hb_alg t (hsub₂ ht)
      exact ⟨h1, h2, h3, h4, h5, h6⟩⟩

end LocalExistenceAndIntegration

end Papers.arxiv_2307_00288
