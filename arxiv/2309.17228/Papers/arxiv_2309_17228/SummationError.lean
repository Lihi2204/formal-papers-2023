module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoya Miyashita, Shuhei Kudo, Yusaku
   Yamamoto, "Roundoff error analysis of the double exponential formula-based method for the
   matrix sign function", arXiv:2309.17228, https://arxiv.org/abs/2309.17228. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.Analysis.SpecialFunctions.EllipticLogBound
public import PaperLib.NumericalAnalysis.FloatingPoint.GammaFactor
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Papers.arxiv_2309_17228.DEQuadrature
public import Papers.arxiv_2309_17228.MatrixSign

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Summation Roundoff Error Bounds, Total Error Comparison, and Nonnormal Witness

Formalization of Section 3.4 (Eqs. (33)–(38)), Section 3.5 (total roundoff error comparison
between termwise resolvent errors $E_1$ and summation errors $E_2$), and a concrete $2 \times 2$
nonnormal non-vacuity witness for Miyashita, Kudo, and Yamamoto (*Roundoff error analysis of the
double exponential formula-based method for the matrix sign function*), proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2309_17228.entryAbs_sum_sub_flMatSum_refined_le` and
  `Papers.arxiv_2309_17228.frobenius_sum_sub_flMatSum_refined_le`: refined componentwise
  (Eq. (33)) and Frobenius-norm (Eq. (34)) forward error bounds for left-to-right floating-point
  matrix summation.
* `Papers.arxiv_2309_17228.frobenius_summationErrorMatrix_le`: discrete Frobenius-norm bound on
  the DE summation error matrix $E_2$ (Eq. (35)).
* `Papers.arxiv_2309_17228.frobenius_complexResolventIntegrand_le_sum_div`,
  `Papers.arxiv_2309_17228.integral_Ioi_zero_inv_norm_add_sq_eq_and_le`, and
  `Papers.arxiv_2309_17228.two_div_pi_mul_gammaFactor_mul_integral_Ioi_frobenius_le`: continuous
  integrand, elliptic-integral, and logarithmic upper bounds for $E_2$ (Eqs. (35b)–(38)).
* `Papers.arxiv_2309_17228.frobenius_simplifiedRoundoffError_le`,
  `Papers.arxiv_2309_17228.termwiseErrorBound`,
  `Papers.arxiv_2309_17228.summationErrorBound`,
  `Papers.arxiv_2309_17228.summationErrorBound_le_termwiseErrorBound_scaling`,
  `Papers.arxiv_2309_17228.tendsto_summationErrorBound_div_termwiseErrorBound_atTop_kappaX`,
  `Papers.arxiv_2309_17228.eventually_summationErrorBound_le_termwiseErrorBound_atTop_kappaX`, and
  `Papers.arxiv_2309_17228.tendsto_summationSpectralFactor_div_termwiseSpectralFactor_nhdsGT_zero`
  (Section 3.5 total roundoff error bound and asymptotic dominance of $E_1$ over $E_2$ in
  $\kappa_2(X)$, $n$, and $|\mathrm{Re}(\lambda_j)| \to 0^+$).
* `Papers.arxiv_2309_17228.exists_nonnormal_matrixSign_witness`: explicit $2 \times 2$ nonnormal
  matrix witness with $\kappa_2(X) > 1$ and exact `matrixSign` evaluation.
-/

public section

namespace Papers.arxiv_2309_17228

open Filter MeasureTheory Set Topology

/-! ### Refined matrix summation bounds and discrete $E_2$ bound (Section 3.4, Eqs. (33)–(35)) -/

section DiscreteSummationError

private lemma self_le_gammaFactor_one {u : ℝ} (hu : 0 ≤ u) (hu1 : (1 : ℝ) * u < 1) :
    u ≤ FloatingPoint.gammaFactor 1 u := by
  have h := FloatingPoint.one_add_pow_sub_one_le_gammaFactor (m := 1) hu (by simpa using hu1)
  simpa using h

private lemma gammaFactor_mul_one_add_add_le {r : ℕ} {u : ℝ} (hu : 0 ≤ u)
    (hr1u : ((r + 1 : ℕ) : ℝ) * u < 1) :
    FloatingPoint.gammaFactor r u * (1 + u) + u ≤ FloatingPoint.gammaFactor (r + 1) u := by
  have hru : (r : ℝ) * u < 1 := by
    have hle : (r : ℝ) * u ≤ ((r + 1 : ℕ) : ℝ) * u := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) r]
    exact lt_of_le_of_lt hle hr1u
  have hu1 : (1 : ℝ) * u < 1 := by
    have hle : (1 : ℝ) * u ≤ ((r + 1 : ℕ) : ℝ) * u := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) r]
    exact lt_of_le_of_lt hle hr1u
  have hγr_nn : 0 ≤ FloatingPoint.gammaFactor r u := FloatingPoint.gammaFactor_nonneg hu hru
  have hu_le : u ≤ FloatingPoint.gammaFactor 1 u := self_le_gammaFactor_one hu hu1
  have hcomp := FloatingPoint.gammaFactor_add_gammaFactor_add_mul_le (j := r) (k := 1) hu hr1u
  have hmul : FloatingPoint.gammaFactor r u * u ≤
      FloatingPoint.gammaFactor r u * FloatingPoint.gammaFactor 1 u :=
    mul_le_mul_of_nonneg_left hu_le hγr_nn
  linarith

private lemma abs_sum_fin_two_add_split {m : ℕ} (a : Fin (m + 2) → ℝ) :
    |∑ k : Fin (m + 2), a k| ≤
      (|a 0| + |a 1|) +
        ∑ k ∈ Finset.Icc 2 (m + 1), if hk : k < m + 2 then |a ⟨k, hk⟩| else 0 := by
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  induction m with
  | zero =>
    simp [Fin.sum_univ_two]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hih := ih (fun k : Fin (m + 2) ↦ a k.castSucc)
    have hIcc : Finset.Icc 2 (m + 2) = insert (m + 2) (Finset.Icc 2 (m + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotMem : m + 2 ∉ Finset.Icc 2 (m + 1) := by simp
    rw [hIcc, Finset.sum_insert hnotMem]
    have hlast :
        (if hk : m + 2 < m + 3 then |a ⟨m + 2, hk⟩| else 0) = |a (Fin.last (m + 2))| := by
      have hk : m + 2 < m + 3 := by omega
      simp only [hk, ↓reduceDIte]
      rfl
    have hsum_congr :
        (∑ k ∈ Finset.Icc 2 (m + 1), if hk : k < m + 3 then |a ⟨k, hk⟩| else 0) =
          ∑ k ∈ Finset.Icc 2 (m + 1),
            if hk : k < m + 2 then |a (⟨k, hk⟩ : Fin (m + 2)).castSucc| else 0 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk2 : k < m + 2 := by simp only [Finset.mem_Icc] at hk; omega
      have hk3 : k < m + 3 := Nat.lt_succ_of_lt hk2
      simp only [hk2, hk3, ↓reduceDIte]
      rfl
    rw [hlast, hsum_congr]
    have h0 : a (0 : Fin (m + 2)).castSucc = a 0 := rfl
    have h1 : a (1 : Fin (m + 2)).castSucc = a 1 := rfl
    rw [h0, h1] at hih
    linarith

/-- Refined entrywise forward error bound for left-to-right floating-point matrix summation
(Section 3.4, Eq. (33)): for `m + 2` summands, the first two summands carry factor
`γ_{m+1}(u)` and the `k`-th summand (`2 ≤ k ≤ m + 1`) carries factor `γ_{m+2-k}(u)`. -/
theorem entryAbs_sum_sub_flMatSum_refined_le {I J : Type*} {m : ℕ}
    (T : Fin (m + 2) → Matrix I J ℝ) (η : Fin (m + 2) → Matrix I J ℝ) {u : ℝ}
    (hu : 0 ≤ u) (hm1u : ((m + 1 : ℕ) : ℝ) * u < 1)
    (hη : ∀ k i j, |η k i j| ≤ u) (i : I) (j : J) :
    Matrix.entryAbs (∑ k : Fin (m + 2), T k - FloatingPoint.flMatSum T η) i j ≤
      FloatingPoint.gammaFactor (m + 1) u *
          (Matrix.entryAbs (T 0) i j + Matrix.entryAbs (T 1) i j) +
        ∑ k ∈ Finset.Icc 2 (m + 1),
          if hk : k < m + 2 then
            FloatingPoint.gammaFactor (m + 2 - k) u * Matrix.entryAbs (T ⟨k, hk⟩) i j
          else 0 := by
  simp only [Matrix.entryAbs_apply, Matrix.sub_apply, Matrix.sum_apply,
    FloatingPoint.flMatSum_apply]
  induction m with
  | zero =>
    have hsum : ∑ k : Fin 2, T k i j = T 0 i j + T 1 i j := Fin.sum_univ_two _
    have hfl : FloatingPoint.flSum (fun k : Fin 2 ↦ T k i j) (fun k : Fin 2 ↦ η k i j) =
        (T 0 i j + T 1 i j) * (1 + η 1 i j) := by
      rw [FloatingPoint.flSum_succ_succ]
      simp [FloatingPoint.flSum_one, Fin.init]
    have hIcc : Finset.Icc 2 1 = ∅ := by ext k; simp
    rw [hsum, hfl, hIcc, Finset.sum_empty, add_zero]
    have hid : T 0 i j + T 1 i j - (T 0 i j + T 1 i j) * (1 + η 1 i j) =
        -(T 0 i j + T 1 i j) * η 1 i j := by ring
    rw [hid, abs_mul, abs_neg]
    have h1u : (1 : ℝ) * u < 1 := by simpa using hm1u
    calc
      |T 0 i j + T 1 i j| * |η 1 i j|
          ≤ (|T 0 i j| + |T 1 i j|) * u :=
        mul_le_mul (abs_add_le _ _) (hη 1 i j) (abs_nonneg _) (by positivity)
      _ = u * (|T 0 i j| + |T 1 i j|) := by ring
      _ ≤ FloatingPoint.gammaFactor 1 u * (|T 0 i j| + |T 1 i j|) :=
        mul_le_mul_of_nonneg_right (self_le_gammaFactor_one hu h1u) (by positivity)
  | succ m ih =>
    have hm1u' : ((m + 1 : ℕ) : ℝ) * u < 1 := by
      have hle : ((m + 1 : ℕ) : ℝ) * u ≤ ((m + 2 : ℕ) : ℝ) * u := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
      exact lt_of_le_of_lt hle hm1u
    rw [Fin.sum_univ_castSucc, FloatingPoint.flSum_succ_succ]
    set S : ℝ := ∑ k : Fin (m + 2), T k.castSucc i j
    set Shat : ℝ := FloatingPoint.flSum (fun k : Fin (m + 2) ↦ T k.castSucc i j)
      (fun k : Fin (m + 2) ↦ η k.castSucc i j)
    set a : ℝ := T (Fin.last (m + 1 + 1)) i j
    set e : ℝ := η (Fin.last (m + 1 + 1)) i j
    have he : |e| ≤ u := hη (Fin.last (m + 1 + 1)) i j
    have h1e : |1 + e| ≤ 1 + u := by
      calc
        |1 + e| ≤ |1| + |e| := abs_add_le 1 e
        _ = 1 + |e| := by simp
        _ ≤ 1 + u := by linarith
    have hid : S + a - (Shat + a) * (1 + e) = (S - Shat) * (1 + e) - (S + a) * e := by ring
    have hstep : |S + a - (Shat + a) * (1 + e)| ≤
        |S - Shat| * (1 + u) + (|S| + |a|) * u := by
      rw [hid]
      calc
        |(S - Shat) * (1 + e) - (S + a) * e|
            ≤ |(S - Shat) * (1 + e)| + |(S + a) * e| := abs_sub _ _
        _ = |S - Shat| * |1 + e| + |S + a| * |e| := by rw [abs_mul, abs_mul]
        _ ≤ |S - Shat| * (1 + u) + (|S| + |a|) * u :=
            add_le_add
              (mul_le_mul_of_nonneg_left h1e (abs_nonneg _))
              (mul_le_mul (abs_add_le S a) he (abs_nonneg e) (by positivity))
    have hih := ih (fun k ↦ T k.castSucc) (fun k ↦ η k.castSucc) hm1u'
      (fun k i' j' ↦ hη k.castSucc i' j')
    have hS_bound := abs_sum_fin_two_add_split (fun k : Fin (m + 2) ↦ T k.castSucc i j)
    have h0 : T (0 : Fin (m + 2)).castSucc i j = T 0 i j := rfl
    have h1 : T (1 : Fin (m + 2)).castSucc i j = T 1 i j := rfl
    rw [h0, h1] at hih hS_bound
    have hIcc : Finset.Icc 2 (m + 2) = insert (m + 2) (Finset.Icc 2 (m + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotMem : m + 2 ∉ Finset.Icc 2 (m + 1) := by simp
    rw [hIcc, Finset.sum_insert hnotMem]
    have hlast_term :
        (if hk : m + 2 < m + 1 + 2 then
            FloatingPoint.gammaFactor (m + 1 + 2 - (m + 2)) u * |T ⟨m + 2, hk⟩ i j|
          else 0) =
          FloatingPoint.gammaFactor 1 u * |a| := by
      by_cases hk : m + 2 < m + 1 + 2
      · simp only [hk, ↓reduceDIte]
        have hsub : m + 1 + 2 - (m + 2) = 1 := by omega
        rw [hsub]; rfl
      · omega
    rw [hlast_term]
    have h1u : (1 : ℝ) * u < 1 := by
      have hle : (1 : ℝ) * u ≤ ((m + 2 : ℕ) : ℝ) * u := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
      exact lt_of_le_of_lt hle hm1u
    have ha_term : |a| * u ≤ FloatingPoint.gammaFactor 1 u * |a| := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (self_le_gammaFactor_one hu h1u) (abs_nonneg a)
    have h01_term :
        FloatingPoint.gammaFactor (m + 1) u * (|T 0 i j| + |T 1 i j|) * (1 + u) +
            (|T 0 i j| + |T 1 i j|) * u ≤
          FloatingPoint.gammaFactor (m + 2) u * (|T 0 i j| + |T 1 i j|) := by
      have hrec := gammaFactor_mul_one_add_add_le (r := m + 1) hu hm1u
      calc
        FloatingPoint.gammaFactor (m + 1) u * (|T 0 i j| + |T 1 i j|) * (1 + u) +
            (|T 0 i j| + |T 1 i j|) * u
            = (FloatingPoint.gammaFactor (m + 1) u * (1 + u) + u) * (|T 0 i j| + |T 1 i j|) := by
              ring
        _ ≤ FloatingPoint.gammaFactor (m + 2) u * (|T 0 i j| + |T 1 i j|) :=
              mul_le_mul_of_nonneg_right hrec (by positivity)
    have hmid_sum :
        (∑ k ∈ Finset.Icc 2 (m + 1),
            if hk : k < m + 2 then
              FloatingPoint.gammaFactor (m + 2 - k) u * |T (⟨k, hk⟩ : Fin (m + 2)).castSucc i j|
            else 0) * (1 + u) +
          (∑ k ∈ Finset.Icc 2 (m + 1),
            if hk : k < m + 2 then |T (⟨k, hk⟩ : Fin (m + 2)).castSucc i j| else 0) * u ≤
          ∑ k ∈ Finset.Icc 2 (m + 1),
            if hk : k < m + 1 + 2 then
              FloatingPoint.gammaFactor (m + 1 + 2 - k) u * |T ⟨k, hk⟩ i j|
            else 0 := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_bounds : 2 ≤ k ∧ k ≤ m + 1 := Finset.mem_Icc.mp hk
      have hk2 : k < m + 2 := by omega
      have hk3 : k < m + 1 + 2 := by omega
      simp only [hk2, hk3, ↓reduceDIte]
      have hr1 : m + 2 - k + 1 = m + 1 + 2 - k := by omega
      have hr1u : (((m + 2 - k) + 1 : ℕ) : ℝ) * u < 1 := by
        have hle : (((m + 2 - k) + 1 : ℕ) : ℝ) * u ≤ ((m + 2 : ℕ) : ℝ) * u :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hu
        exact lt_of_le_of_lt hle hm1u
      have hrec := gammaFactor_mul_one_add_add_le (r := m + 2 - k) hu hr1u
      rw [hr1] at hrec
      have hval : T (⟨k, hk2⟩ : Fin (m + 2)).castSucc i j = T ⟨k, hk3⟩ i j := rfl
      rw [hval]
      calc
        FloatingPoint.gammaFactor (m + 2 - k) u * |T ⟨k, hk3⟩ i j| * (1 + u) +
            |T ⟨k, hk3⟩ i j| * u
            = (FloatingPoint.gammaFactor (m + 2 - k) u * (1 + u) + u) * |T ⟨k, hk3⟩ i j| := by
              ring
        _ ≤ FloatingPoint.gammaFactor (m + 1 + 2 - k) u * |T ⟨k, hk3⟩ i j| :=
              mul_le_mul_of_nonneg_right hrec (abs_nonneg _)
    have hcomb1 : |S - Shat| * (1 + u) ≤
        (FloatingPoint.gammaFactor (m + 1) u * (|T 0 i j| + |T 1 i j|) +
          ∑ k ∈ Finset.Icc 2 (m + 1),
            if hk : k < m + 2 then
              FloatingPoint.gammaFactor (m + 2 - k) u * |T (⟨k, hk⟩ : Fin (m + 2)).castSucc i j|
            else 0) * (1 + u) :=
      mul_le_mul_of_nonneg_right hih (by linarith)
    have hcomb2 : (|S| + |a|) * u ≤
        ((|T 0 i j| + |T 1 i j|) +
          (∑ k ∈ Finset.Icc 2 (m + 1),
            if hk : k < m + 2 then |T (⟨k, hk⟩ : Fin (m + 2)).castSucc i j| else 0) + |a|) * u :=
      mul_le_mul_of_nonneg_right (by linarith) hu
    have hShat_eq :
        FloatingPoint.flSum (Fin.init fun c ↦ T c i j) (Fin.init fun k ↦ η k i j) = Shat := rfl
    have hm11 : m + 1 + 1 = m + 2 := by omega
    rw [hShat_eq, hm11]
    linarith

open scoped Matrix.Norms.Frobenius in
/-- Simplified Frobenius-norm forward error bound for left-to-right floating-point matrix
summation (Section 3.4, Eq. (34)). -/
theorem frobenius_sum_sub_flMatSum_refined_le {I J : Type*} [Fintype I] [Fintype J] {m : ℕ}
    (T : Fin m → Matrix I J ℝ) (η : Fin m → Matrix I J ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hm1u : ((m - 1 : ℕ) : ℝ) * u < 1) (hη : ∀ k i j, |η k i j| ≤ u) :
    ‖∑ k : Fin m, T k - FloatingPoint.flMatSum T η‖ ≤
      FloatingPoint.gammaFactor (m - 1) u * ∑ k : Fin m, ‖T k‖ :=
  FloatingPoint.frobenius_sum_sub_flMatSum_le T η hu hm1u hη

open scoped Matrix.Norms.Frobenius in
/-- Discrete Frobenius-norm bound on the DE summation error matrix `summationErrorMatrix`
(Section 3.4, Eq. (35)). -/
theorem frobenius_summationErrorMatrix_le
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {h : ℝ} (hh : 0 ≤ h) {N_minus N_plus : ℤ} (hN : N_minus ≤ N_plus)
    (flSumMat : (ℤ → Matrix n n ℝ) → Matrix n n ℝ)
    {u : ℝ} (hu : 0 ≤ u) (hMu : (((N_plus - N_minus).toNat : ℕ) : ℝ) * u < 1)
    (hfl : ∃ η : Fin ((N_plus - N_minus).toNat + 1) → Matrix n n ℝ,
      (∀ idx i j, |η idx i j| ≤ u) ∧
      flSumMat (fun k ↦
        deTransformDeriv ((k : ℝ) * h) •
          realResolventIntegrand A (deTransform ((k : ℝ) * h))) =
        FloatingPoint.flMatSum
          (fun idx : Fin ((N_plus - N_minus).toNat + 1) ↦
            deTransformDeriv (((N_minus + (idx.1 : ℤ) : ℤ) : ℝ) * h) •
              realResolventIntegrand A
                (deTransform (((N_minus + (idx.1 : ℤ) : ℤ) : ℝ) * h))) η) :
    ‖summationErrorMatrix A h N_minus N_plus flSumMat‖ ≤
      (2 / Real.pi * h) * FloatingPoint.gammaFactor (N_plus - N_minus).toNat u *
        ∑ k ∈ Finset.Icc N_minus N_plus,
          ‖realResolventIntegrand A (deTransform ((k : ℝ) * h))‖ *
            deTransformDeriv ((k : ℝ) * h) := by
  set M : ℕ := (N_plus - N_minus).toNat
  have hM_cast : (M : ℤ) = N_plus - N_minus := Int.toNat_of_nonneg (sub_nonneg.mpr hN)
  let S : ℤ → Matrix n n ℝ := fun k ↦
    deTransformDeriv ((k : ℝ) * h) • realResolventIntegrand A (deTransform ((k : ℝ) * h))
  let T : Fin (M + 1) → Matrix n n ℝ := fun idx ↦ S (N_minus + (idx.1 : ℤ))
  have hsum_S : ∑ k ∈ Finset.Icc N_minus N_plus, S k = ∑ idx : Fin (M + 1), T idx := by
    symm
    refine Finset.sum_bij (fun (idx : Fin (M + 1)) _ ↦ N_minus + (idx.1 : ℤ)) ?_ ?_ ?_ ?_
    · intro idx _
      rw [Finset.mem_Icc]
      have h1 : (0 : ℤ) ≤ (idx.1 : ℤ) := Nat.cast_nonneg idx.1
      have h2 : (idx.1 : ℤ) ≤ (M : ℤ) := Int.ofNat_le.mpr (Nat.le_of_lt_succ idx.2)
      omega
    · intro a _ b _ hab
      exact Fin.ext (Nat.cast_injective (add_left_cancel hab))
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hk0 : 0 ≤ k - N_minus := sub_nonneg.mpr hk.1
      have hlt : (k - N_minus).toNat < M + 1 := by
        have hle : (k - N_minus).toNat ≤ M := Int.toNat_le_toNat (sub_le_sub_right hk.2 N_minus)
        omega
      refine ⟨⟨(k - N_minus).toNat, hlt⟩, Finset.mem_univ _, ?_⟩
      dsimp only [T]
      rw [Int.toNat_of_nonneg hk0, add_sub_cancel]
    · intro _ _; rfl
  have hsum_norm :
      ∑ idx : Fin (M + 1), ‖T idx‖ =
        ∑ k ∈ Finset.Icc N_minus N_plus,
          ‖realResolventIntegrand A (deTransform ((k : ℝ) * h))‖ *
            deTransformDeriv ((k : ℝ) * h) := by
    refine Finset.sum_bij (fun (idx : Fin (M + 1)) _ ↦ N_minus + (idx.1 : ℤ)) ?_ ?_ ?_ ?_
    · intro idx _
      rw [Finset.mem_Icc]
      have h1 : (0 : ℤ) ≤ (idx.1 : ℤ) := Nat.cast_nonneg idx.1
      have h2 : (idx.1 : ℤ) ≤ (M : ℤ) := Int.ofNat_le.mpr (Nat.le_of_lt_succ idx.2)
      omega
    · intro a _ b _ hab
      exact Fin.ext (Nat.cast_injective (add_left_cancel hab))
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hk0 : 0 ≤ k - N_minus := sub_nonneg.mpr hk.1
      have hlt : (k - N_minus).toNat < M + 1 := by
        have hle : (k - N_minus).toNat ≤ M := Int.toNat_le_toNat (sub_le_sub_right hk.2 N_minus)
        omega
      refine ⟨⟨(k - N_minus).toNat, hlt⟩, Finset.mem_univ _, ?_⟩
      dsimp only [T]
      rw [Int.toNat_of_nonneg hk0, add_sub_cancel]
    · intro idx _
      dsimp only [T, S]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (deTransformDeriv_pos _), mul_comm]
  obtain ⟨η, hη, hfl_eq⟩ := hfl
  have hc_nn : 0 ≤ 2 / Real.pi * h := by
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  rw [summationErrorMatrix_def]
  change ‖(2 / Real.pi * h) • (flSumMat S - ∑ k ∈ Finset.Icc N_minus N_plus, S k)‖ ≤ _
  rw [hfl_eq, hsum_S, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc_nn, norm_sub_rev]
  have hbound := frobenius_sum_sub_flMatSum_refined_le T η hu (by simpa using hMu) hη
  simp only [Nat.add_sub_cancel] at hbound
  rw [hsum_norm] at hbound
  calc
    (2 / Real.pi * h) * ‖∑ idx : Fin (M + 1), T idx - FloatingPoint.flMatSum T η‖
        ≤ (2 / Real.pi * h) *
            (FloatingPoint.gammaFactor M u *
              ∑ k ∈ Finset.Icc N_minus N_plus,
                ‖realResolventIntegrand A (deTransform ((k : ℝ) * h))‖ *
                  deTransformDeriv ((k : ℝ) * h)) :=
      mul_le_mul_of_nonneg_left hbound hc_nn
    _ = (2 / Real.pi * h) * FloatingPoint.gammaFactor M u *
          ∑ k ∈ Finset.Icc N_minus N_plus,
            ‖realResolventIntegrand A (deTransform ((k : ℝ) * h))‖ *
              deTransformDeriv ((k : ℝ) * h) := by ring

end DiscreteSummationError

/-! ### Continuous integral bound for $E_2$ (Section 3.4, Eqs. (35b)–(38)) -/

section ContinuousSummationError

private lemma frobenius_norm_eq_sqrt_sum_basis {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    (open scoped Matrix.Norms.Frobenius in ‖M‖) =
      Real.sqrt (∑ j : Fin n, ‖M.toEuclideanLin (EuclideanSpace.basisFun (Fin n) ℂ j)‖ ^ 2) := by
  let b := EuclideanSpace.basisFun (Fin n) ℂ
  have hmat : M.toEuclideanLin.toMatrix b.toBasis b.toBasis = M := by
    ext i j
    simp [b, LinearMap.toMatrix_apply, Matrix.toLpLin_apply]
  have h1 := LinearMap.frobenius_norm_toMatrix M.toEuclideanLin b b
  rw [hmat, TauCeti.UnitarilyInvariantSeminorm.frobenius_apply b] at h1
  exact h1

private lemma frobenius_norm_mul_le_l2_opNorm_mul_frobenius {n : ℕ}
    (P Q : Matrix (Fin n) (Fin n) ℂ) :
    (open scoped Matrix.Norms.Frobenius in ‖P * Q‖) ≤
      (open scoped Matrix.Norms.L2Operator in ‖P‖) *
        (open scoped Matrix.Norms.Frobenius in ‖Q‖) := by
  let b := EuclideanSpace.basisFun (Fin n) ℂ
  have hP_nn : 0 ≤ (open scoped Matrix.Norms.L2Operator in ‖P‖) :=
    (open scoped Matrix.Norms.L2Operator in norm_nonneg P)
  rw [frobenius_norm_eq_sqrt_sum_basis (P * Q), frobenius_norm_eq_sqrt_sum_basis Q,
    ← Real.sqrt_sq hP_nn, ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
  have hact : (P * Q).toEuclideanLin (b j) =
      (open scoped Matrix.Norms.L2Operator in Matrix.toEuclideanCLM (𝕜 := ℂ) P)
        (Q.toEuclideanLin (b j)) := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  have hle : ‖(P * Q).toEuclideanLin (b j)‖ ≤
      (open scoped Matrix.Norms.L2Operator in ‖P‖) * ‖Q.toEuclideanLin (b j)‖ := by
    rw [hact]
    open scoped Matrix.Norms.L2Operator in
    simpa [Matrix.cstar_norm_def] using
      (Matrix.toEuclideanCLM (𝕜 := ℂ) P).le_opNorm (Q.toEuclideanLin (b j))
  calc
    ‖(P * Q).toEuclideanLin (b j)‖ ^ 2
        ≤ ((open scoped Matrix.Norms.L2Operator in ‖P‖) * ‖Q.toEuclideanLin (b j)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = (open scoped Matrix.Norms.L2Operator in ‖P‖) ^ 2 * ‖Q.toEuclideanLin (b j)‖ ^ 2 := by ring

private lemma frobenius_norm_conjTranspose_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    (open scoped Matrix.Norms.Frobenius in ‖M.conjTranspose‖) =
      (open scoped Matrix.Norms.Frobenius in ‖M‖) := by
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.frobenius_norm_def M.conjTranspose, Matrix.frobenius_norm_def M]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp

private lemma frobenius_norm_mul_le_frobenius_mul_l2_opNorm {n : ℕ}
    (P Q : Matrix (Fin n) (Fin n) ℂ) :
    (open scoped Matrix.Norms.Frobenius in ‖P * Q‖) ≤
      (open scoped Matrix.Norms.Frobenius in ‖P‖) *
        (open scoped Matrix.Norms.L2Operator in ‖Q‖) := by
  have hconj : (P * Q).conjTranspose = Q.conjTranspose * P.conjTranspose :=
    Matrix.conjTranspose_mul P Q
  rw [← frobenius_norm_conjTranspose_eq (P * Q), hconj]
  calc
    (open scoped Matrix.Norms.Frobenius in ‖Q.conjTranspose * P.conjTranspose‖)
        ≤ (open scoped Matrix.Norms.L2Operator in ‖Q.conjTranspose‖) *
            (open scoped Matrix.Norms.Frobenius in ‖P.conjTranspose‖) :=
      frobenius_norm_mul_le_l2_opNorm_mul_frobenius Q.conjTranspose P.conjTranspose
    _ = (open scoped Matrix.Norms.Frobenius in ‖P‖) *
          (open scoped Matrix.Norms.L2Operator in ‖Q‖) := by
      rw [frobenius_norm_conjTranspose_eq P]
      open scoped Matrix.Norms.L2Operator in
      rw [Matrix.l2_opNorm_conjTranspose Q, mul_comm]

private lemma frobenius_norm_diagonal_le_sum {n : ℕ} (d : Fin n → ℂ) :
    (open scoped Matrix.Norms.Frobenius in ‖Matrix.diagonal d‖) ≤ ∑ j : Fin n, ‖d j‖ := by
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
  refine ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, ?_⟩
  have hdiag : (∑ i : Fin n, ∑ j : Fin n, ‖Matrix.diagonal d i j‖ ^ (2 : ℝ)) =
      ∑ i : Fin n, ‖d i‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Matrix.diagonal_apply_ne _ hji.symm]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  rw [hdiag]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ norm_nonneg (d i)

open scoped Matrix.Norms.L2Operator in
private lemma l2OpNorm_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ ‖M‖ :=
  norm_nonneg M

open scoped Matrix.Norms.Frobenius in
/-- Pointwise Frobenius-norm upper bound on the complex matrix resolvent integrand
(Section 3.4, Eqs. (35b)–(36)):
`‖(t^2 I + A^2)^{-1} A‖_F ≤ κ_2(X) * ∑ j, ‖λ_j‖ / ‖t^2 + λ_j^2‖`. -/
theorem frobenius_complexResolventIntegrand_le_sum_div
    {n : ℕ} {A X : Matrix (Fin n) (Fin n) ℂ} {lam : Fin n → ℂ}
    (hX : IsUnit X) (hA : A = X * Matrix.diagonal lam * X⁻¹)
    (hlam : ∀ j, (lam j).re ≠ 0) (t : ℝ) :
    ‖resolventIntegrand A t‖ ≤
      X.l2CondNumber * ∑ j : Fin n, ‖lam j‖ / ‖(t : ℂ) ^ 2 + lam j ^ 2‖ := by
  set d : Fin n → ℂ := fun j ↦ lam j / ((t : ℂ) ^ 2 + lam j ^ 2)
  rw [resolventIntegrand_eq_conj_diagonal hX hA hlam t, Matrix.mul_assoc]
  calc
    ‖X * (Matrix.diagonal d * X⁻¹)‖
        ≤ (open scoped Matrix.Norms.L2Operator in ‖X‖) * ‖Matrix.diagonal d * X⁻¹‖ :=
      frobenius_norm_mul_le_l2_opNorm_mul_frobenius X (Matrix.diagonal d * X⁻¹)
    _ ≤ (open scoped Matrix.Norms.L2Operator in ‖X‖) *
          (‖Matrix.diagonal d‖ * (open scoped Matrix.Norms.L2Operator in ‖X⁻¹‖)) :=
      mul_le_mul_of_nonneg_left
        (frobenius_norm_mul_le_frobenius_mul_l2_opNorm (Matrix.diagonal d) X⁻¹)
        (l2OpNorm_nonneg X)
    _ = X.l2CondNumber * ‖Matrix.diagonal d‖ := by
      rw [Matrix.l2CondNumber_def]; ring
    _ ≤ X.l2CondNumber * ∑ j : Fin n, ‖d j‖ :=
      mul_le_mul_of_nonneg_left (frobenius_norm_diagonal_le_sum d) X.l2CondNumber_nonneg
    _ = X.l2CondNumber * ∑ j : Fin n, ‖lam j‖ / ‖(t : ℂ) ^ 2 + lam j ^ 2‖ := by
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ norm_div _ _

/-- Exact complete-elliptic-integral formula and logarithmic upper bound for the scalar
resolvent norm integral (Section 3.4, Eq. (37)). -/
theorem integral_Ioi_zero_inv_norm_add_sq_eq_and_le {lam : ℂ} (hre : lam.re ≠ 0) :
    (∫ t in Ioi (0 : ℝ), (‖(t : ℂ) ^ 2 + lam ^ 2‖)⁻¹) =
      ‖lam‖⁻¹ * TauCeti.Real.legendreK (|lam.im| / ‖lam‖) ∧
    ‖lam‖ * (∫ t in Ioi (0 : ℝ), (‖(t : ℂ) ^ 2 + lam ^ 2‖)⁻¹) ≤
      (Real.pi / 2) * (1 - (2 / Real.pi) * Real.log (|lam.re| / ‖lam‖)) := by
  refine ⟨Real.integral_Ioi_zero_inv_norm_add_sq hre, ?_⟩
  have hnorm_ne : ‖lam‖ ≠ 0 := norm_ne_zero_iff.mpr fun h ↦ hre (by simp [h])
  have hle := Real.integral_Ioi_zero_inv_norm_add_sq_le hre
  calc
    ‖lam‖ * (∫ t in Ioi (0 : ℝ), (‖(t : ℂ) ^ 2 + lam ^ 2‖)⁻¹)
        ≤ ‖lam‖ * (Real.pi / (2 * ‖lam‖) * (1 - 2 / Real.pi * Real.log (|lam.re| / ‖lam‖))) :=
      mul_le_mul_of_nonneg_left hle (norm_nonneg lam)
    _ = (Real.pi / 2) * (1 - (2 / Real.pi) * Real.log (|lam.re| / ‖lam‖)) := by
      field_simp [hnorm_ne]

open scoped Matrix.Norms.Frobenius in
/-- Double-exponential change of variables for the continuous Frobenius-norm integral of the
resolvent integrand (Section 3.4, Eq. (35) to Eq. (35b)). -/
theorem integral_deTransformDeriv_mul_norm_resolventIntegrand_eq
    {n : ℕ} {A X : Matrix (Fin n) (Fin n) ℂ} {lam : Fin n → ℂ}
    (hX : IsUnit X) (hA : A = X * Matrix.diagonal lam * X⁻¹)
    (hlam : ∀ j, (lam j).re ≠ 0) :
    (∫ x : ℝ, deTransformDeriv x * ‖resolventIntegrand A (deTransform x)‖) =
      ∫ t in Ioi (0 : ℝ), ‖resolventIntegrand A t‖ := by
  simpa only [smul_eq_mul] using
    integral_deTransformDeriv_smul_comp_eq_integral_Ioi
      (integrableOn_Ioi_zero_resolventIntegrand hX hA hlam).norm

open scoped Matrix.Norms.Frobenius in
/-- Continuous logarithmic upper bound on the summation roundoff error term (Section 3.4,
Eq. (38)):
`(2 / π) * γ_M(u) * ∫_0^∞ ‖(t^2 I + A^2)^{-1} A‖_F dt ≤`
`γ_M(u) * κ_2(X) * (n - (2 / π) * ∑_j log(|Re λ_j| / ‖λ_j‖))`. -/
theorem two_div_pi_mul_gammaFactor_mul_integral_Ioi_frobenius_le
    {n : ℕ} {A X : Matrix (Fin n) (Fin n) ℂ} {lam : Fin n → ℂ} {M : ℕ} {u : ℝ}
    (hX : IsUnit X) (hA : A = X * Matrix.diagonal lam * X⁻¹)
    (hlam : ∀ j, (lam j).re ≠ 0) (hu : 0 ≤ u) (hMu : (M : ℝ) * u < 1) :
    (2 / Real.pi) * FloatingPoint.gammaFactor M u *
        ∫ t in Ioi (0 : ℝ), ‖resolventIntegrand A t‖ ≤
      FloatingPoint.gammaFactor M u * X.l2CondNumber *
        ((n : ℝ) - (2 / Real.pi) * ∑ j : Fin n, Real.log (|(lam j).re| / ‖lam j‖)) := by
  have hint_lhs : IntegrableOn (fun t : ℝ ↦ ‖resolventIntegrand A t‖) (Ioi 0) volume :=
    (integrableOn_Ioi_zero_resolventIntegrand hX hA hlam).norm
  have hint_term : ∀ j : Fin n,
      IntegrableOn (fun t : ℝ ↦ ‖lam j‖ / ‖(t : ℂ) ^ 2 + lam j ^ 2‖) (Ioi 0) volume := fun j ↦ by
    have h1 : IntegrableOn (fun t : ℝ ↦ ‖lam j‖ * (‖(t : ℂ) ^ 2 + lam j ^ 2‖)⁻¹)
        (Ioi 0) volume :=
      (Real.integrableOn_Ioi_zero_inv_norm_add_sq (hlam j)).const_mul ‖lam j‖
    simpa only [div_eq_mul_inv] using h1
  have hint_rhs : IntegrableOn
      (fun t : ℝ ↦ X.l2CondNumber * ∑ j : Fin n, ‖lam j‖ / ‖(t : ℂ) ^ 2 + lam j ^ 2‖)
      (Ioi 0) volume :=
    (integrable_finsetSum Finset.univ fun j _ ↦ hint_term j).const_mul X.l2CondNumber
  have hint_mono :
      (∫ t in Ioi (0 : ℝ), ‖resolventIntegrand A t‖) ≤
        ∫ t in Ioi (0 : ℝ), X.l2CondNumber * ∑ j : Fin n, ‖lam j‖ / ‖(t : ℂ) ^ 2 + lam j ^ 2‖ :=
    integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hint_rhs
      (ae_of_all _ fun t ↦ frobenius_complexResolventIntegrand_le_sum_div hX hA hlam t)
  have hint_rhs_eq :
      (∫ t in Ioi (0 : ℝ), X.l2CondNumber * ∑ j : Fin n, ‖lam j‖ / ‖(t : ℂ) ^ 2 + lam j ^ 2‖) =
        X.l2CondNumber *
          ∑ j : Fin n, ‖lam j‖ * ∫ t in Ioi (0 : ℝ), (‖(t : ℂ) ^ 2 + lam j ^ 2‖)⁻¹ := by
    rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ hint_term j]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [div_eq_mul_inv]
    exact integral_const_mul _ _
  have hsum_le :
      (∑ j : Fin n, ‖lam j‖ * ∫ t in Ioi (0 : ℝ), (‖(t : ℂ) ^ 2 + lam j ^ 2‖)⁻¹) ≤
        (Real.pi / 2) *
          ((n : ℝ) - (2 / Real.pi) * ∑ j : Fin n, Real.log (|(lam j).re| / ‖lam j‖)) := by
    calc
      (∑ j : Fin n, ‖lam j‖ * ∫ t in Ioi (0 : ℝ), (‖(t : ℂ) ^ 2 + lam j ^ 2‖)⁻¹)
          ≤ ∑ j : Fin n,
              (Real.pi / 2) * (1 - (2 / Real.pi) * Real.log (|(lam j).re| / ‖lam j‖)) :=
        Finset.sum_le_sum fun j _ ↦ (integral_Ioi_zero_inv_norm_add_sq_eq_and_le (hlam j)).2
      _ = (Real.pi / 2) *
            ∑ j : Fin n, (1 - (2 / Real.pi) * Real.log (|(lam j).re| / ‖lam j‖)) := by
        rw [← Finset.mul_sum]
      _ = (Real.pi / 2) *
            ((n : ℝ) - (2 / Real.pi) * ∑ j : Fin n, Real.log (|(lam j).re| / ‖lam j‖)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  have hcoeff_nn : 0 ≤ (2 / Real.pi) * FloatingPoint.gammaFactor M u := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hγ : 0 ≤ FloatingPoint.gammaFactor M u := FloatingPoint.gammaFactor_nonneg hu hMu
    positivity
  have hcond_nn : 0 ≤ X.l2CondNumber := X.l2CondNumber_nonneg
  calc
    (2 / Real.pi) * FloatingPoint.gammaFactor M u * ∫ t in Ioi (0 : ℝ), ‖resolventIntegrand A t‖
        ≤ (2 / Real.pi) * FloatingPoint.gammaFactor M u *
            (X.l2CondNumber *
              ((Real.pi / 2) *
                ((n : ℝ) - (2 / Real.pi) * ∑ j : Fin n, Real.log (|(lam j).re| / ‖lam j‖)))) := by
      refine mul_le_mul_of_nonneg_left ?_ hcoeff_nn
      rw [hint_rhs_eq] at hint_mono
      exact le_trans hint_mono (mul_le_mul_of_nonneg_left hsum_le hcond_nn)
    _ = FloatingPoint.gammaFactor M u * X.l2CondNumber *
          ((n : ℝ) - (2 / Real.pi) * ∑ j : Fin n, Real.log (|(lam j).re| / ‖lam j‖)) := by
      field_simp [Real.pi_ne_zero]

end ContinuousSummationError

/-! ### Total roundoff error and asymptotic comparison (Section 3.5) -/

section TotalRoundoffError

open scoped Matrix.Norms.Frobenius in
/-- Discrete Frobenius-norm bound on `simplifiedRoundoffError` combining the quadrature-weighted
termwise resolvent error and the left-to-right matrix summation error (Section 3.1 & 3.5). -/
theorem frobenius_simplifiedRoundoffError_le
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {h : ℝ} (hh : 0 ≤ h) {N_minus N_plus : ℤ} (hN : N_minus ≤ N_plus)
    (flY : ℝ → Matrix n n ℝ) (flSumMat : (ℤ → Matrix n n ℝ) → Matrix n n ℝ)
    {u : ℝ} (hu : 0 ≤ u) (hMu : (((N_plus - N_minus).toNat : ℕ) : ℝ) * u < 1)
    (hfl : ∃ η : Fin ((N_plus - N_minus).toNat + 1) → Matrix n n ℝ,
      (∀ idx i j, |η idx i j| ≤ u) ∧
      flSumMat (fun k ↦
        deTransformDeriv ((k : ℝ) * h) • flY (deTransform ((k : ℝ) * h))) =
        FloatingPoint.flMatSum
          (fun idx : Fin ((N_plus - N_minus).toNat + 1) ↦
            deTransformDeriv (((N_minus + (idx.1 : ℤ) : ℤ) : ℝ) * h) •
              flY (deTransform (((N_minus + (idx.1 : ℤ) : ℤ) : ℝ) * h))) η) :
    ‖simplifiedRoundoffError A h N_minus N_plus flY flSumMat‖ ≤
      (2 / Real.pi * h) * FloatingPoint.gammaFactor (N_plus - N_minus).toNat u *
          (∑ k ∈ Finset.Icc N_minus N_plus,
            ‖flY (deTransform ((k : ℝ) * h))‖ * deTransformDeriv ((k : ℝ) * h)) +
        (2 / Real.pi * h) *
          ∑ k ∈ Finset.Icc N_minus N_plus,
            ‖flY (deTransform ((k : ℝ) * h)) -
                realResolventIntegrand A (deTransform ((k : ℝ) * h))‖ *
              deTransformDeriv ((k : ℝ) * h) := by
  set M : ℕ := (N_plus - N_minus).toNat
  have hM_cast : (M : ℤ) = N_plus - N_minus := Int.toNat_of_nonneg (sub_nonneg.mpr hN)
  let S : ℤ → Matrix n n ℝ := fun k ↦
    deTransformDeriv ((k : ℝ) * h) • flY (deTransform ((k : ℝ) * h))
  let T : Fin (M + 1) → Matrix n n ℝ := fun idx ↦ S (N_minus + (idx.1 : ℤ))
  have hsum_S : ∑ k ∈ Finset.Icc N_minus N_plus, S k = ∑ idx : Fin (M + 1), T idx := by
    symm
    refine Finset.sum_bij (fun (idx : Fin (M + 1)) _ ↦ N_minus + (idx.1 : ℤ)) ?_ ?_ ?_ ?_
    · intro idx _
      rw [Finset.mem_Icc]
      have h1 : (0 : ℤ) ≤ (idx.1 : ℤ) := Nat.cast_nonneg idx.1
      have h2 : (idx.1 : ℤ) ≤ (M : ℤ) := Int.ofNat_le.mpr (Nat.le_of_lt_succ idx.2)
      omega
    · intro a _ b _ hab
      exact Fin.ext (Nat.cast_injective (add_left_cancel hab))
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hk0 : 0 ≤ k - N_minus := sub_nonneg.mpr hk.1
      have hlt : (k - N_minus).toNat < M + 1 := by
        have hle : (k - N_minus).toNat ≤ M := Int.toNat_le_toNat (sub_le_sub_right hk.2 N_minus)
        omega
      refine ⟨⟨(k - N_minus).toNat, hlt⟩, Finset.mem_univ _, ?_⟩
      dsimp only [T]
      rw [Int.toNat_of_nonneg hk0, add_sub_cancel]
    · intro _ _; rfl
  have hsum_norm :
      ∑ idx : Fin (M + 1), ‖T idx‖ =
        ∑ k ∈ Finset.Icc N_minus N_plus,
          ‖flY (deTransform ((k : ℝ) * h))‖ * deTransformDeriv ((k : ℝ) * h) := by
    refine Finset.sum_bij (fun (idx : Fin (M + 1)) _ ↦ N_minus + (idx.1 : ℤ)) ?_ ?_ ?_ ?_
    · intro idx _
      rw [Finset.mem_Icc]
      have h1 : (0 : ℤ) ≤ (idx.1 : ℤ) := Nat.cast_nonneg idx.1
      have h2 : (idx.1 : ℤ) ≤ (M : ℤ) := Int.ofNat_le.mpr (Nat.le_of_lt_succ idx.2)
      omega
    · intro a _ b _ hab
      exact Fin.ext (Nat.cast_injective (add_left_cancel hab))
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hk0 : 0 ≤ k - N_minus := sub_nonneg.mpr hk.1
      have hlt : (k - N_minus).toNat < M + 1 := by
        have hle : (k - N_minus).toNat ≤ M := Int.toNat_le_toNat (sub_le_sub_right hk.2 N_minus)
        omega
      refine ⟨⟨(k - N_minus).toNat, hlt⟩, Finset.mem_univ _, ?_⟩
      dsimp only [T]
      rw [Int.toNat_of_nonneg hk0, add_sub_cancel]
    · intro idx _
      dsimp only [T, S]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (deTransformDeriv_pos _), mul_comm]
  obtain ⟨η, hη, hfl_eq⟩ := hfl
  have hc_nn : 0 ≤ 2 / Real.pi * h := by
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  rw [simplifiedRoundoffError_eq_add]
  refine le_trans (norm_add_le _ _)
    (add_le_add ?_ (frobenius_weighted_termwise_error_le A hh _ _ flY))
  change ‖(2 / Real.pi * h) • (flSumMat S - ∑ k ∈ Finset.Icc N_minus N_plus, S k)‖ ≤ _
  rw [hfl_eq, hsum_S, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc_nn, norm_sub_rev]
  have hbound := frobenius_sum_sub_flMatSum_refined_le T η hu (by simpa using hMu) hη
  simp only [Nat.add_sub_cancel] at hbound
  rw [hsum_norm] at hbound
  calc
    (2 / Real.pi * h) * ‖∑ idx : Fin (M + 1), T idx - FloatingPoint.flMatSum T η‖
        ≤ (2 / Real.pi * h) *
            (FloatingPoint.gammaFactor M u *
              ∑ k ∈ Finset.Icc N_minus N_plus,
                ‖flY (deTransform ((k : ℝ) * h))‖ * deTransformDeriv ((k : ℝ) * h)) :=
      mul_le_mul_of_nonneg_left hbound hc_nn
    _ = (2 / Real.pi * h) * FloatingPoint.gammaFactor M u *
          ∑ k ∈ Finset.Icc N_minus N_plus,
            ‖flY (deTransform ((k : ℝ) * h))‖ * deTransformDeriv ((k : ℝ) * h) := by ring

/-- Closed-form upper bound on `‖E_1‖_F` from Section 3.3 (Eq. (32)):
`(γ_n(u) κ_2(X)^4 + 3 n^2 γ_{3n}(u) ρ̂ κ_2(X)^3) * (4 √2 / π + ‖Λ‖_F^3 * invReSum)`. -/
noncomputable def termwiseErrorBound (n : ℕ) (u rhoHat kappaX normFLam invReSum : ℝ) : ℝ :=
  (FloatingPoint.gammaFactor n u * kappaX ^ 4 +
      3 * (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat * kappaX ^ 3) *
    (4 * Real.sqrt 2 / Real.pi + normFLam ^ 3 * invReSum)

/-- Definitional expansion of `termwiseErrorBound`. -/
theorem termwiseErrorBound_def (n : ℕ) (u rhoHat kappaX normFLam invReSum : ℝ) :
    termwiseErrorBound n u rhoHat kappaX normFLam invReSum =
      (FloatingPoint.gammaFactor n u * kappaX ^ 4 +
          3 * (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat * kappaX ^ 3) *
        (4 * Real.sqrt 2 / Real.pi + normFLam ^ 3 * invReSum) := by rfl

/-- Closed-form upper bound on `‖E_2‖_F` from Section 3.4 (Eq. (38)):
`γ_M(u) * κ_2(X) * (n - (2 / π) * logRatioSum)`. -/
noncomputable def summationErrorBound (M : ℕ) (u kappaX : ℝ) (n : ℕ) (logRatioSum : ℝ) : ℝ :=
  FloatingPoint.gammaFactor M u * kappaX * ((n : ℝ) - (2 / Real.pi) * logRatioSum)

/-- Definitional expansion of `summationErrorBound`. -/
theorem summationErrorBound_def (M : ℕ) (u kappaX : ℝ) (n : ℕ) (logRatioSum : ℝ) :
    summationErrorBound M u kappaX n logRatioSum =
      FloatingPoint.gammaFactor M u * kappaX * ((n : ℝ) - (2 / Real.pi) * logRatioSum) := by rfl

/-- Polynomial scaling comparison (Section 3.5): `termwiseErrorBound` grows quartically/cubically
in `κ_2(X)` and cubically in `n` (via `3 n^2 γ_{3n}(u) ≥ 9 n^3 u`), whereas `summationErrorBound`
is linear in both `κ_2(X)` and `n`. -/
theorem summationErrorBound_le_termwiseErrorBound_scaling
    {M n : ℕ} {u rhoHat kappaX normFLam invReSum logRatioSum : ℝ}
    (hu : 0 ≤ u) (h3nu : ((3 * n : ℕ) : ℝ) * u < 1)
    (hrho : 1 ≤ rhoHat) (hkappa : 1 ≤ kappaX)
    (hnorm : 0 ≤ normFLam) (hinv : 0 ≤ invReSum)
    (hspec : FloatingPoint.gammaFactor M u * ((n : ℝ) - (2 / Real.pi) * logRatioSum) ≤
      (FloatingPoint.gammaFactor n u * kappaX ^ 3 +
        9 * (n : ℝ) ^ 3 * u * rhoHat * kappaX ^ 2) * (4 * Real.sqrt 2 / Real.pi)) :
    summationErrorBound M u kappaX n logRatioSum ≤
      termwiseErrorBound n u rhoHat kappaX normFLam invReSum := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hkappa_pos : 0 < kappaX := by linarith
  have hnu : (n : ℝ) * u < 1 := by
    have hle : (n : ℝ) * u ≤ ((3 * n : ℕ) : ℝ) * u := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact lt_of_le_of_lt hle h3nu
  have hγn_nn : 0 ≤ FloatingPoint.gammaFactor n u := FloatingPoint.gammaFactor_nonneg hu hnu
  have hγ3n_nn : 0 ≤ FloatingPoint.gammaFactor (3 * n) u :=
    FloatingPoint.gammaFactor_nonneg hu h3nu
  have h3n_le_γ : ((3 * n : ℕ) : ℝ) * u ≤ FloatingPoint.gammaFactor (3 * n) u := by
    rw [FloatingPoint.gammaFactor_def]
    have hden : 0 < 1 - ((3 * n : ℕ) : ℝ) * u := sub_pos.mpr h3nu
    have h3nu_nn : 0 ≤ ((3 * n : ℕ) : ℝ) * u := by positivity
    have hden_le : 1 - ((3 * n : ℕ) : ℝ) * u ≤ 1 := by linarith
    exact (le_div_iff₀ hden).mpr (by nlinarith)
  have hcubic_coeff : 9 * (n : ℝ) ^ 3 * u ≤
      3 * (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u := by
    have h1 : 9 * (n : ℝ) ^ 3 * u = 3 * (n : ℝ) ^ 2 * (((3 * n : ℕ) : ℝ) * u) := by
      push_cast; ring
    have h2 : 3 * (n : ℝ) ^ 2 * (((3 * n : ℕ) : ℝ) * u) ≤
        3 * (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u :=
      mul_le_mul_of_nonneg_left h3n_le_γ (by positivity)
    linarith
  have hfac1 :
      (FloatingPoint.gammaFactor n u * kappaX ^ 3 +
          9 * (n : ℝ) ^ 3 * u * rhoHat * kappaX ^ 2) * kappaX ≤
        FloatingPoint.gammaFactor n u * kappaX ^ 4 +
          3 * (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat * kappaX ^ 3 := by
    have hpow : (FloatingPoint.gammaFactor n u * kappaX ^ 3 +
          9 * (n : ℝ) ^ 3 * u * rhoHat * kappaX ^ 2) * kappaX =
        FloatingPoint.gammaFactor n u * kappaX ^ 4 +
          (9 * (n : ℝ) ^ 3 * u) * (rhoHat * kappaX ^ 3) := by ring
    have hpow2 : FloatingPoint.gammaFactor n u * kappaX ^ 4 +
          3 * (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat * kappaX ^ 3 =
        FloatingPoint.gammaFactor n u * kappaX ^ 4 +
          (3 * (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u) * (rhoHat * kappaX ^ 3) := by
      ring
    rw [hpow, hpow2]
    have hrk : 0 ≤ rhoHat * kappaX ^ 3 := by positivity
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcubic_coeff hrk)
  have hfac2 : 4 * Real.sqrt 2 / Real.pi ≤ 4 * Real.sqrt 2 / Real.pi + normFLam ^ 3 * invReSum := by
    have : 0 ≤ normFLam ^ 3 * invReSum := by positivity
    linarith
  rw [summationErrorBound_def, termwiseErrorBound_def]
  calc
    FloatingPoint.gammaFactor M u * kappaX * ((n : ℝ) - (2 / Real.pi) * logRatioSum)
        = (FloatingPoint.gammaFactor M u * ((n : ℝ) - (2 / Real.pi) * logRatioSum)) * kappaX := by
          ring
    _ ≤ ((FloatingPoint.gammaFactor n u * kappaX ^ 3 +
            9 * (n : ℝ) ^ 3 * u * rhoHat * kappaX ^ 2) * (4 * Real.sqrt 2 / Real.pi)) * kappaX :=
      mul_le_mul_of_nonneg_right hspec (by linarith)
    _ = ((FloatingPoint.gammaFactor n u * kappaX ^ 3 +
            9 * (n : ℝ) ^ 3 * u * rhoHat * kappaX ^ 2) * kappaX) * (4 * Real.sqrt 2 / Real.pi) := by
          ring
    _ ≤ (FloatingPoint.gammaFactor n u * kappaX ^ 4 +
          3 * (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat * kappaX ^ 3) *
        (4 * Real.sqrt 2 / Real.pi + normFLam ^ 3 * invReSum) :=
      mul_le_mul hfac1 hfac2 (by positivity) (by positivity)

/-- Unconditional asymptotic dominance of `termwiseErrorBound` over `summationErrorBound`
as `κ_2(X) → +∞` (Section 3.5): for arbitrary fixed `M`, `1 ≤ n`, `0 < u` with `3 * n * u < 1`,
`0 ≤ rhoHat`, `0 ≤ normFLam`, `0 ≤ invReSum`, and `logRatioSum`, the ratio
`summationErrorBound / termwiseErrorBound` tends to `0` as `κ_2(X) → +∞`. -/
theorem tendsto_summationErrorBound_div_termwiseErrorBound_atTop_kappaX
    {M n : ℕ} (hn : 1 ≤ n) {u rhoHat normFLam invReSum logRatioSum : ℝ}
    (hu : 0 < u) (h3nu : ((3 * n : ℕ) : ℝ) * u < 1)
    (hrho : 0 ≤ rhoHat) (hnorm : 0 ≤ normFLam) (hinv : 0 ≤ invReSum) :
    Tendsto
      (fun kappaX : ℝ ↦
        summationErrorBound M u kappaX n logRatioSum /
          termwiseErrorBound n u rhoHat kappaX normFLam invReSum)
      atTop (𝓝 0) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnu : (n : ℝ) * u < 1 := by
    have hle : (n : ℝ) * u ≤ ((3 * n : ℕ) : ℝ) * u := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact lt_of_le_of_lt hle h3nu
  have hγn_pos : 0 < FloatingPoint.gammaFactor n u := by
    rw [FloatingPoint.gammaFactor_def]
    exact div_pos (mul_pos (Nat.cast_pos.mpr hn) hu) (sub_pos.mpr hnu)
  have hγ3n_nn : 0 ≤ FloatingPoint.gammaFactor (3 * n) u :=
    FloatingPoint.gammaFactor_nonneg hu.le h3nu
  let c₁ : ℝ :=
    FloatingPoint.gammaFactor n u * (4 * Real.sqrt 2 / Real.pi + normFLam ^ 3 * invReSum)
  let c₂ : ℝ := |FloatingPoint.gammaFactor M u * ((n : ℝ) - (2 / Real.pi) * logRatioSum)|
  have hc₁_pos : 0 < c₁ := by
    dsimp [c₁]
    have hspec_pos : 0 < 4 * Real.sqrt 2 / Real.pi + normFLam ^ 3 * invReSum := by positivity
    exact mul_pos hγn_pos hspec_pos
  have hpow3 : Tendsto (fun kappaX : ℝ ↦ (c₂ / c₁) * (kappaX ^ 3)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun kappaX : ℝ ↦ (kappaX ^ 3)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 3 ≠ 0))
    simpa using h1.const_mul (c₂ / c₁)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow3
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with kappaX hkappa
  have hkappa_pos : 0 < kappaX := by linarith
  have hden_ge : c₁ * kappaX ^ 4 ≤ termwiseErrorBound n u rhoHat kappaX normFLam invReSum := by
    rw [termwiseErrorBound_def]
    dsimp [c₁]
    have hsub : FloatingPoint.gammaFactor n u * kappaX ^ 4 ≤
        FloatingPoint.gammaFactor n u * kappaX ^ 4 +
          3 * (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat * kappaX ^ 3 :=
      le_add_of_nonneg_right (by positivity)
    calc
      FloatingPoint.gammaFactor n u * (4 * Real.sqrt 2 / Real.pi + normFLam ^ 3 * invReSum) *
          kappaX ^ 4
          = (FloatingPoint.gammaFactor n u * kappaX ^ 4) *
              (4 * Real.sqrt 2 / Real.pi + normFLam ^ 3 * invReSum) := by ring
      _ ≤ (FloatingPoint.gammaFactor n u * kappaX ^ 4 +
            3 * (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat * kappaX ^ 3) *
          (4 * Real.sqrt 2 / Real.pi + normFLam ^ 3 * invReSum) :=
        mul_le_mul_of_nonneg_right hsub (by positivity)
  have hden_pos : 0 < c₁ * kappaX ^ 4 := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le hden_pos hden_ge),
    summationErrorBound_def]
  have hnum : |FloatingPoint.gammaFactor M u * kappaX * ((n : ℝ) - (2 / Real.pi) * logRatioSum)| =
      c₂ * kappaX := by
    rw [show FloatingPoint.gammaFactor M u * kappaX * ((n : ℝ) - (2 / Real.pi) * logRatioSum) =
        (FloatingPoint.gammaFactor M u * ((n : ℝ) - (2 / Real.pi) * logRatioSum)) * kappaX by
      ring, abs_mul, abs_of_pos hkappa_pos]
  rw [hnum]
  calc
    c₂ * kappaX / termwiseErrorBound n u rhoHat kappaX normFLam invReSum
        ≤ c₂ * kappaX / (c₁ * kappaX ^ 4) :=
      div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge
    _ = (c₂ / c₁) * (kappaX ^ 3)⁻¹ := by
      field_simp [hc₁_pos.ne', hkappa_pos.ne']

/-- Eventually as `κ_2(X) → +∞`, `summationErrorBound ≤ termwiseErrorBound` unconditionally
for arbitrary fixed `M`, `1 ≤ n`, `0 < u` (`3 * n * u < 1`), and eigenvalues (Section 3.5). -/
theorem eventually_summationErrorBound_le_termwiseErrorBound_atTop_kappaX
    {M n : ℕ} (hn : 1 ≤ n) {u rhoHat normFLam invReSum logRatioSum : ℝ}
    (hu : 0 < u) (h3nu : ((3 * n : ℕ) : ℝ) * u < 1)
    (hrho : 0 ≤ rhoHat) (hnorm : 0 ≤ normFLam) (hinv : 0 ≤ invReSum) :
    ∀ᶠ kappaX : ℝ in atTop,
      summationErrorBound M u kappaX n logRatioSum ≤
        termwiseErrorBound n u rhoHat kappaX normFLam invReSum := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnu : (n : ℝ) * u < 1 := by
    have hle : (n : ℝ) * u ≤ ((3 * n : ℕ) : ℝ) * u := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact lt_of_le_of_lt hle h3nu
  have hγn_pos : 0 < FloatingPoint.gammaFactor n u := by
    rw [FloatingPoint.gammaFactor_def]
    exact div_pos (mul_pos (Nat.cast_pos.mpr hn) hu) (sub_pos.mpr hnu)
  have hγ3n_nn : 0 ≤ FloatingPoint.gammaFactor (3 * n) u :=
    FloatingPoint.gammaFactor_nonneg hu.le h3nu
  have hlt := (tendsto_summationErrorBound_div_termwiseErrorBound_atTop_kappaX hn hu h3nu
    hrho hnorm hinv (M := M) (logRatioSum := logRatioSum)).eventually (gt_mem_nhds one_pos)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hlt] with kappaX hkappa hdiv
  have hden_pos : 0 < termwiseErrorBound n u rhoHat kappaX normFLam invReSum := by
    rw [termwiseErrorBound_def]
    have hfac1 : 0 < FloatingPoint.gammaFactor n u * kappaX ^ 4 +
        3 * (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat * kappaX ^ 3 := by
      have h1 : 0 < FloatingPoint.gammaFactor n u * kappaX ^ 4 := by positivity
      have h2 : 0 ≤ 3 * (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat * kappaX ^ 3 :=
        by positivity
      linarith
    have hfac2 : 0 < 4 * Real.sqrt 2 / Real.pi + normFLam ^ 3 * invReSum := by positivity
    exact mul_pos hfac1 hfac2
  exact (div_le_one hden_pos).mp hdiv.le

/-- Imaginary-axis singularity comparison (Section 3.5): as `μ = |Re(λ_j)| → 0⁺` for fixed
`r = ‖λ_j‖ > 0`, the ratio of the `E_2` logarithmic spectral factor `1 - (2 / π) log(μ / r)` to
the `E_1` algebraic spectral factor `(r^2 μ)⁻¹` tends to `0`. -/
theorem tendsto_summationSpectralFactor_div_termwiseSpectralFactor_nhdsGT_zero
    {r : ℝ} (hr : 0 < r) :
    Tendsto
      (fun μ : ℝ ↦ (1 - (2 / Real.pi) * Real.log (μ / r)) / (r ^ 2 * μ)⁻¹)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hmul_log : Tendsto (fun μ : ℝ ↦ μ * Real.log μ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (Real.continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds
  have hid : Tendsto (fun μ : ℝ ↦ μ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto
      (fun μ : ℝ ↦ r ^ 2 * (1 + (2 / Real.pi) * Real.log r) * μ -
        (2 * r ^ 2 / Real.pi) * (μ * Real.log μ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 := (hid.const_mul (r ^ 2 * (1 + (2 / Real.pi) * Real.log r))).sub
      (hmul_log.const_mul (2 * r ^ 2 / Real.pi))
    simpa using h1
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with μ hμ
  have hμ_pos : 0 < μ := hμ
  rw [div_inv_eq_mul, Real.log_div hμ_pos.ne' hr.ne']
  ring

end TotalRoundoffError

/-! ### Concrete $2 \times 2$ nonnormal non-vacuity witness -/

section NonnormalWitness

open scoped Matrix Matrix.Norms.L2Operator

/-- Concrete $2 \times 2$ nonnormal non-vacuity witness: `A = ![![1, 2], ![0, -2]]` with
eigenvector matrix `X = ![![1, -2], ![0, 3]]` and eigenvalues `lam = ![1, -2]` satisfies `IsUnit X`,
`A = X * diagonal lam * X⁻¹`, `(lam j).re ≠ 0`, `A * Aᴴ ≠ Aᴴ * A`, `1 < X.l2CondNumber`, and
`matrixSign X lam = ![![1, 4 / 3], ![0, -1]]`. -/
theorem exists_nonnormal_matrixSign_witness :
    ∃ (A X : Matrix (Fin 2) (Fin 2) ℂ) (lam : Fin 2 → ℂ),
      A = Matrix.of ![![(1 : ℂ), 2], ![0, -2]] ∧
      X = Matrix.of ![![(1 : ℂ), -2], ![0, 3]] ∧
      lam = ![1, -2] ∧
      IsUnit X ∧
      A = X * Matrix.diagonal lam * X⁻¹ ∧
      (∀ j : Fin 2, (lam j).re ≠ 0) ∧
      A * Aᴴ ≠ Aᴴ * A ∧
      1 < X.l2CondNumber ∧
      matrixSign X lam = Matrix.of ![![(1 : ℂ), 4 / 3], ![0, -1]] := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), 2], ![0, -2]]
  let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), -2], ![0, 3]]
  let Xinv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), 2 / 3], ![0, 1 / 3]]
  let lam : Fin 2 → ℂ := ![1, -2]
  have hXXinv : X * Xinv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, Xinv, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hXinv_eq : X⁻¹ = Xinv := Matrix.inv_eq_right_inv hXXinv
  have hX_unit : IsUnit X := isUnit_iff_exists_inv.mpr ⟨Xinv, hXXinv⟩
  have hA_diag : A = X * Matrix.diagonal lam * X⁻¹ := by
    rw [hXinv_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, X, Xinv, lam, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
      norm_num
  have hlam_re : ∀ j : Fin 2, (lam j).re ≠ 0 := by
    intro j
    fin_cases j <;> simp [lam]
  have hnonnormal : A * Aᴴ ≠ Aᴴ * A := by
    intro heq
    have h00 := congr_fun (congr_fun heq 0) 0
    simp [A, Matrix.mul_apply, Fin.sum_univ_two] at h00
  have hcond : 1 < X.l2CondNumber := by
    let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let w : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have hv_norm : ‖v‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [v, Fin.sum_univ_two]
    have hw_norm : ‖w‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [w, Fin.sum_univ_two]
    have hXv : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) X v‖ = Real.sqrt 13 := by
      rw [EuclideanSpace.norm_eq]
      have h0 : (Matrix.toEuclideanCLM (𝕜 := ℂ) X v).ofLp 0 = -2 := by
        simp [X, v, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]
      have h1 : (Matrix.toEuclideanCLM (𝕜 := ℂ) X v).ofLp 1 = 3 := by
        simp [X, v, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]
      simp only [Fin.sum_univ_two, h0, h1]
      norm_num
    have hXinvw : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) X⁻¹ w‖ = 1 := by
      rw [hXinv_eq, EuclideanSpace.norm_eq]
      have h0 : (Matrix.toEuclideanCLM (𝕜 := ℂ) Xinv w).ofLp 0 = 1 := by
        simp [Xinv, w, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]
      have h1 : (Matrix.toEuclideanCLM (𝕜 := ℂ) Xinv w).ofLp 1 = 0 := by
        simp [Xinv, w, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]
      simp only [Fin.sum_univ_two, h0, h1]
      norm_num
    have hX_ge : Real.sqrt 13 ≤ ‖X‖ := by
      have hle := (Matrix.toEuclideanCLM (𝕜 := ℂ) X).le_opNorm v
      rw [hv_norm, mul_one, hXv, ← Matrix.cstar_norm_def] at hle
      exact hle
    have hXinv_ge : 1 ≤ ‖X⁻¹‖ := by
      have hle := (Matrix.toEuclideanCLM (𝕜 := ℂ) X⁻¹).le_opNorm w
      rw [hw_norm, mul_one, hXinvw, ← Matrix.cstar_norm_def] at hle
      exact hle
    have hsqrt_gt : 1 < Real.sqrt 13 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [Matrix.l2CondNumber_def]
    nlinarith [norm_nonneg X, norm_nonneg X⁻¹]
  have hsign : matrixSign X lam = Matrix.of ![![(1 : ℂ), 4 / 3], ![0, -1]] := by
    have hs0 : scalarSign (lam 0) = 1 := scalarSign_of_re_pos (by simp [lam])
    have hs1 : scalarSign (lam 1) = -1 := scalarSign_of_re_neg (by simp [lam])
    rw [matrixSign_def, hXinv_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, Xinv, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hs0, hs1];
      norm_num
  exact ⟨A, X, lam, rfl, rfl, rfl, hX_unit, hA_diag, hlam_re, hnonnormal, hcond, hsign⟩

end NonnormalWitness

end Papers.arxiv_2309_17228
