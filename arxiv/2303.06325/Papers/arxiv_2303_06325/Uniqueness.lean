module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksis Vuoksenmaa, "Dynamics of the
   infinite discrete nonlinear Schr\"odinger equation", arXiv:2303.06325 (v1),
   https://arxiv.org/abs/2303.06325v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06325.Defs
public import Papers.arxiv_2303_06325.FiniteSystem
public import Papers.arxiv_2303_06325.InfinitePropagation

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniqueness of Power-Law Bounded DNLS Solutions and Growth-Free Counterexample

Sharp uniqueness theorems for solutions of the infinite discrete nonlinear Schrödinger equation
(DNLS) on `ℤ^d` satisfying an a priori `X_{1/2}` (or locally bounded `U_q`, `q ∈ (0, 1 / (4ℓ))`)
growth bound, together with a smooth Tychonoff-type non-uniqueness counterexample from zero
initial data showing that Lemma 5.1 fails without the spatial growth bound, proved under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2303_06325.ballDiff`, `Papers.arxiv_2303_06325.ballDiff_continuousOn` — ball
  discrepancy `δ_n(t) = sup_{|x|_∞ ≤ 2nℓ} |ψ₁(t, x) - ψ₂(t, x)|` and its continuity.
* `Papers.arxiv_2303_06325.uniquenessLipConst`,
  `Papers.arxiv_2303_06325.norm_dnlsSecondOrder_sub_le`,
  `Papers.arxiv_2303_06325.ballDiff_duhamel_le` — local Lipschitz estimate for the quintic
  second-order polynomial `P^x` with sharp `(n + 1)^2` growth factor and second-order Duhamel
  integral recursion.
* `Papers.arxiv_2303_06325.integral_sub_mul_pow_two_mul`,
  `Papers.arxiv_2303_06325.ballDiff_iterated_le`,
  `Papers.arxiv_2303_06325.factorial_sq_div_two_mul_factorial_le` — iterated simplex
  estimate and factorial/binomial bound.
* `Papers.arxiv_2303_06325.uniqueness_of_solutions`,
  `Papers.arxiv_2303_06325.uniqueness_of_expBounded_solutions`,
  `Papers.arxiv_2303_06325.uniqueness_of_solutions_global`,
  `Papers.arxiv_2303_06325.uniqueness_of_expBounded_solutions_global` — finite-horizon and
  global uniqueness on `[0, T]` and `[0, ∞)`.
* `Papers.arxiv_2303_06325.counterexampleProfile`,
  `Papers.arxiv_2303_06325.counterexampleField`,
  `Papers.arxiv_2303_06325.uniqueness_without_growth_counterexample`,
  `Papers.arxiv_2303_06325.not_uniqueness_without_growth_bound` — smooth nontrivial solution
  from `ψ₀ = 0` refuting the unguarded literal statement of Lemma 5.1.
* `Papers.arxiv_2303_06325.nonVacuity_uniqueness_hypotheses` — non-vacuity witness on `ℤ^1`
  with the standard discrete Laplacian and a nonzero plane-wave solution.

## Source correspondence

* `arXiv:2303.06325v1`, Section 5 (`sec:uniqueness-of-dynamics`), Lemma 5.1
  (`lemma:uniqueness-of-solutions`), lines 571–670.

## Formalization Notes

* `dynamics-of-DNLS-arxiv-v1.tex:621, 628, 637`: the local Lipschitz growth factor is written as
  `n^2`, which vanishes at `n = 0`; the mathematically exact factor is `(n + 1)^2`.
* `dynamics-of-DNLS-arxiv-v1.tex:600-605`: the claim that every solution in the sense of
  Definition 2.1 (`def:solution-to-DNLS`) satisfies an a priori `X_{1/2}` bound on `[0, T]` (and
  hence the literal statement of Lemma 5.1 without an explicit `X_{1/2}` or `U_q` bound) is
  false, as refuted by `uniqueness_without_growth_counterexample` and
  `not_uniqueness_without_growth_bound`.
-/

public section

open scoped BigOperators ComplexConjugate ContDiff Topology
open Complex Filter MeasureTheory Set

namespace Papers.arxiv_2303_06325

/-! ### Ball discrepancy and local Lipschitz bound for `P^x` -/

/-- Ball discrepancy `δ_n(t) = sup_{|x|_∞ ≤ 2nℓ} |ψ₁(t, x) - ψ₂(t, x)|` measuring the difference
between two lattice fields on centered closed `ℓ^∞` balls of radius `2nℓ`. -/
noncomputable def ballDiff (d ℓ : ℕ) (ψ₁ ψ₂ : ℝ → (Fin d → ℤ) → ℂ) (n : ℕ) (t : ℝ) : ℝ :=
  (latticeBall d 0 (n * (2 * ℓ))).sup' (latticeBall_nonempty 0 (n * (2 * ℓ))) fun x ↦
    ‖ψ₁ t x - ψ₂ t x‖

theorem ballDiff_def (d ℓ : ℕ) (ψ₁ ψ₂ : ℝ → (Fin d → ℤ) → ℂ) (n : ℕ) :
    ballDiff d ℓ ψ₁ ψ₂ n = fun t ↦
      (latticeBall d 0 (n * (2 * ℓ))).sup' (latticeBall_nonempty 0 (n * (2 * ℓ))) fun x ↦
        ‖ψ₁ t x - ψ₂ t x‖ := by rfl

@[simp]
theorem ballDiff_apply (d ℓ : ℕ) (ψ₁ ψ₂ : ℝ → (Fin d → ℤ) → ℂ) (n : ℕ) (t : ℝ) :
    ballDiff d ℓ ψ₁ ψ₂ n t =
      (latticeBall d 0 (n * (2 * ℓ))).sup' (latticeBall_nonempty 0 (n * (2 * ℓ))) fun x ↦
        ‖ψ₁ t x - ψ₂ t x‖ := by rfl

theorem ballDiff_nonneg (d ℓ : ℕ) (ψ₁ ψ₂ : ℝ → (Fin d → ℤ) → ℂ) (n : ℕ) (t : ℝ) :
    0 ≤ ballDiff d ℓ ψ₁ ψ₂ n t := by
  rw [ballDiff_apply]
  exact (norm_nonneg _).trans
    (Finset.le_sup' (fun x ↦ ‖ψ₁ t x - ψ₂ t x‖) (self_mem_latticeBall 0 (n * (2 * ℓ))))

theorem norm_sub_le_ballDiff {d ℓ : ℕ} (ψ₁ ψ₂ : ℝ → (Fin d → ℤ) → ℂ) (n : ℕ) (t : ℝ)
    {x : Fin d → ℤ} (hx : x ∈ latticeBall d 0 (n * (2 * ℓ))) :
    ‖ψ₁ t x - ψ₂ t x‖ ≤ ballDiff d ℓ ψ₁ ψ₂ n t := by
  rw [ballDiff_apply]
  exact Finset.le_sup' (fun y ↦ ‖ψ₁ t y - ψ₂ t y‖) hx

private lemma continuousOn_finset_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ → ℝ) (J : Set ℝ) (hf : ∀ i ∈ s, ContinuousOn (f i) J) :
    ContinuousOn (fun t ↦ s.sup' hs (fun i ↦ f i t)) J := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · simpa using hf a (Finset.mem_insert_self a ∅)
    · have ha := hf a (Finset.mem_insert_self a s)
      have hs' := ih hs_ne fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have heq : (fun t ↦ (insert a s).sup' (Finset.insert_nonempty a s) (fun i ↦ f i t)) =
          fun t ↦ max (f a t) (s.sup' hs_ne (fun i ↦ f i t)) := by
        ext t; rw [Finset.sup'_insert]
      rw [heq]
      exact (continuous_fst.max continuous_snd).comp_continuousOn (ha.prodMk hs')

/-- Continuity of `t ↦ ballDiff d ℓ ψ₁ ψ₂ n t` on `J` whenever `ψ₁` and `ψ₂` are pointwise
continuous on `J`. -/
theorem ballDiff_continuousOn {d ℓ : ℕ} {ψ₁ ψ₂ : ℝ → (Fin d → ℤ) → ℂ} {J : Set ℝ}
    (h₁ : ∀ x : Fin d → ℤ, ContinuousOn (fun t ↦ ψ₁ t x) J)
    (h₂ : ∀ x : Fin d → ℤ, ContinuousOn (fun t ↦ ψ₂ t x) J) (n : ℕ) :
    ContinuousOn (ballDiff d ℓ ψ₁ ψ₂ n) J := by
  rw [ballDiff_def]
  exact continuousOn_finset_sup' _ _ _ _ fun x _ ↦ ((h₁ x).sub (h₂ x)).norm

/-- Explicit strictly positive local Lipschitz constant for the quintic second-order DNLS
operator `P^x` on `X_{1/2}` balls of radius `M`. -/
noncomputable def uniquenessLipConst (d ℓ : ℕ) (α : (Fin d → ℤ) → ℝ) (lam M : ℝ) : ℝ :=
  let A := ((2 * ℓ + 1) ^ d : ℝ) * hoppingSupNorm ℓ α
  let K := 1 + 2 * Real.sqrt d * (ℓ : ℝ)
  1 + A ^ 2 + 12 * |lam| * A * M ^ 2 * K + 5 * lam ^ 2 * M ^ 4 * K ^ 2

theorem uniquenessLipConst_def (d ℓ : ℕ) (α : (Fin d → ℤ) → ℝ) (lam M : ℝ) :
    uniquenessLipConst d ℓ α lam M =
      1 + (((2 * ℓ + 1) ^ d : ℝ) * hoppingSupNorm ℓ α) ^ 2 +
        12 * |lam| * (((2 * ℓ + 1) ^ d : ℝ) * hoppingSupNorm ℓ α) * M ^ 2 *
          (1 + 2 * Real.sqrt d * (ℓ : ℝ)) +
        5 * lam ^ 2 * M ^ 4 * (1 + 2 * Real.sqrt d * (ℓ : ℝ)) ^ 2 := by rfl

theorem one_le_uniquenessLipConst (d ℓ : ℕ) (α : (Fin d → ℤ) → ℝ) (lam M : ℝ) :
    1 ≤ uniquenessLipConst d ℓ α lam M := by
  rw [uniquenessLipConst_def]
  have hsup := hoppingSupNorm_nonneg ℓ α
  have hK : 0 ≤ 1 + 2 * Real.sqrt d * (ℓ : ℝ) := by positivity
  have h1 : 0 ≤ (((2 * ℓ + 1) ^ d : ℝ) * hoppingSupNorm ℓ α) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ 12 * |lam| * (((2 * ℓ + 1) ^ d : ℝ) * hoppingSupNorm ℓ α) * M ^ 2 *
      (1 + 2 * Real.sqrt d * (ℓ : ℝ)) := by positivity
  have h3 : 0 ≤ 5 * lam ^ 2 * M ^ 4 * (1 + 2 * Real.sqrt d * (ℓ : ℝ)) ^ 2 := by positivity
  linarith

theorem uniquenessLipConst_pos (d ℓ : ℕ) (α : (Fin d → ℤ) → ℝ) (lam M : ℝ) :
    0 < uniquenessLipConst d ℓ α lam M :=
  lt_of_lt_of_le zero_lt_one (one_le_uniquenessLipConst d ℓ α lam M)

private lemma mem_latticeBall_succ_of_mem {d ℓ n : ℕ} {x y : Fin d → ℤ}
    (hx : x ∈ latticeBall d 0 (n * (2 * ℓ))) (hy : y ∈ latticeBall d x ℓ) :
    y ∈ latticeBall d 0 ((n + 1) * (2 * ℓ)) := by
  rw [mem_latticeBall_iff, zero_sub, latticeInfNorm_neg] at hx ⊢
  rw [mem_latticeBall_iff] at hy
  have h := latticeInfNorm_add_le x (y - x)
  rw [show x + (y - x) = y by abel, latticeInfNorm_sub_comm y x] at h
  rw [Nat.add_mul, one_mul]; omega

private lemma mem_latticeBall_succ_of_mem_step {d ℓ n : ℕ} {x y z : Fin d → ℤ}
    (hx : x ∈ latticeBall d 0 (n * (2 * ℓ))) (hy : y ∈ latticeBall d x ℓ)
    (hz : z ∈ latticeBall d y ℓ) :
    z ∈ latticeBall d 0 ((n + 1) * (2 * ℓ)) := by
  rw [mem_latticeBall_iff, zero_sub, latticeInfNorm_neg] at hx ⊢
  rw [mem_latticeBall_iff] at hy hz
  have h1 := latticeInfNorm_add_le x (y - x)
  rw [show x + (y - x) = y by abel, latticeInfNorm_sub_comm y x] at h1
  have h2 := latticeInfNorm_add_le y (z - y)
  rw [show y + (z - y) = z by abel, latticeInfNorm_sub_comm z y] at h2
  rw [Nat.add_mul, one_mul]; omega

private lemma norm_sum_hopping_le {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα : HasInteractionRange ℓ α) (x : Fin d → ℤ) {f : (Fin d → ℤ) → ℂ} {B : ℝ}
    (hf : ∀ y ∈ latticeBall d x ℓ, ‖f y‖ ≤ B) :
    ‖∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * f y‖ ≤
      (((2 * ℓ + 1) ^ d : ℝ) * hoppingSupNorm ℓ α) * B := by
  calc ‖∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * f y‖
      ≤ ∑ y ∈ latticeBall d x ℓ, ‖(α (x - y) : ℂ) * f y‖ := norm_sum_le _ _
    _ ≤ ∑ _y ∈ latticeBall d x ℓ, hoppingSupNorm ℓ α * B := by
        refine Finset.sum_le_sum fun y hy ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (abs_apply_le_hoppingSupNorm hα (x - y)) (hf y hy)
          (norm_nonneg _) (hoppingSupNorm_nonneg ℓ α)
    _ = (((2 * ℓ + 1) ^ d : ℝ) * hoppingSupNorm ℓ α) * B := by
        simp [card_latticeBall, mul_assoc]

private lemma norm_le_sqrt_of_powerLaw_half {d : ℕ} {M : ℝ} {φ : (Fin d → ℤ) → ℂ}
    (hφ : ∀ z : Fin d → ℤ, ‖φ z‖ * powerLawWeight d (1 / 2) z ≤ M) (w : Fin d → ℤ) :
    ‖φ w‖ ≤ M * Real.sqrt (japaneseBracket w) := by
  have h := hφ w
  rw [powerLawWeight_apply] at h
  have hpos := japaneseBracket_pos w
  have hrpow : japaneseBracket w ^ (-(1 / 2 : ℝ)) = (Real.sqrt (japaneseBracket w))⁻¹ := by
    rw [Real.rpow_neg hpos.le, Real.sqrt_eq_rpow]
  rwa [hrpow, ← div_eq_mul_inv, div_le_iff₀ (Real.sqrt_pos.mpr hpos)] at h

private lemma norm_le_of_mem_latticeBall_half {d ℓ n : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {φ : (Fin d → ℤ) → ℂ} (hφ : ∀ z : Fin d → ℤ, ‖φ z‖ * powerLawWeight d (1 / 2) z ≤ M)
    {w : Fin d → ℤ} (hw : w ∈ latticeBall d 0 ((n + 1) * (2 * ℓ))) :
    ‖φ w‖ ≤ M * Real.sqrt ((1 + 2 * Real.sqrt d * (ℓ : ℝ)) * (n + 1 : ℝ)) := by
  have hnorm := norm_le_sqrt_of_powerLaw_half hφ w
  rw [mem_latticeBall_iff, zero_sub, latticeInfNorm_neg] at hw
  have hjb : japaneseBracket w ≤ (1 + 2 * Real.sqrt d * (ℓ : ℝ)) * (n + 1 : ℝ) := by
    have hadd : japaneseBracket w ≤ 1 + Real.sqrt d * (latticeInfNorm w : ℝ) := by
      simpa using japaneseBracket_add_le (0 : Fin d → ℤ) w
    have hcast : (latticeInfNorm w : ℝ) ≤ (n + 1 : ℝ) * (2 * (ℓ : ℝ)) := by exact_mod_cast hw
    have h1n : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hsqd : 0 ≤ Real.sqrt d := Real.sqrt_nonneg d
    nlinarith
  exact hnorm.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hjb) hM)

private lemma norm_sq_mul_sub_sq_mul_le {a b : ℂ} {R : ℝ} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) :
    ‖((‖a‖ ^ 2 : ℝ) : ℂ) * a - ((‖b‖ ^ 2 : ℝ) : ℂ) * b‖ ≤ 3 * R ^ 2 * ‖a - b‖ := by
  have hR : 0 ≤ R := (norm_nonneg a).trans ha
  have hid : ((‖a‖ ^ 2 : ℝ) : ℂ) * a - ((‖b‖ ^ 2 : ℝ) : ℂ) * b =
      ((‖a‖ ^ 2 : ℝ) : ℂ) * (a - b) + ((‖a‖ ^ 2 - ‖b‖ ^ 2 : ℝ) : ℂ) * b := by
    rw [Complex.ofReal_sub]; ring
  have hdiff : |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ 2 * R * ‖a - b‖ := by
    rw [show ‖a‖ ^ 2 - ‖b‖ ^ 2 = (‖a‖ - ‖b‖) * (‖a‖ + ‖b‖) by ring, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b))]
    calc |‖a‖ - ‖b‖| * (‖a‖ + ‖b‖)
        ≤ ‖a - b‖ * (2 * R) :=
          mul_le_mul (abs_norm_sub_norm_le a b) (by linarith) (by positivity) (norm_nonneg _)
      _ = 2 * R * ‖a - b‖ := by ring
  rw [hid]
  calc ‖((‖a‖ ^ 2 : ℝ) : ℂ) * (a - b) + ((‖a‖ ^ 2 - ‖b‖ ^ 2 : ℝ) : ℂ) * b‖
      ≤ ‖((‖a‖ ^ 2 : ℝ) : ℂ) * (a - b)‖ + ‖((‖a‖ ^ 2 - ‖b‖ ^ 2 : ℝ) : ℂ) * b‖ :=
        norm_add_le _ _
    _ = ‖a‖ ^ 2 * ‖a - b‖ + |‖a‖ ^ 2 - ‖b‖ ^ 2| * ‖b‖ := by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖a‖)]
    _ ≤ R ^ 2 * ‖a - b‖ + (2 * R * ‖a - b‖) * R := by gcongr
    _ = 3 * R ^ 2 * ‖a - b‖ := by ring

private lemma norm_pow_four_mul_sub_le {a b : ℂ} {R : ℝ} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) :
    ‖((‖a‖ ^ 4 : ℝ) : ℂ) * a - ((‖b‖ ^ 4 : ℝ) : ℂ) * b‖ ≤ 5 * R ^ 4 * ‖a - b‖ := by
  have hR : 0 ≤ R := (norm_nonneg a).trans ha
  have hid : ((‖a‖ ^ 4 : ℝ) : ℂ) * a - ((‖b‖ ^ 4 : ℝ) : ℂ) * b =
      ((‖a‖ ^ 4 : ℝ) : ℂ) * (a - b) + ((‖a‖ ^ 4 - ‖b‖ ^ 4 : ℝ) : ℂ) * b := by
    rw [Complex.ofReal_sub]; ring
  have hdiff2 : |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ 2 * R * ‖a - b‖ := by
    rw [show ‖a‖ ^ 2 - ‖b‖ ^ 2 = (‖a‖ - ‖b‖) * (‖a‖ + ‖b‖) by ring, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b))]
    calc |‖a‖ - ‖b‖| * (‖a‖ + ‖b‖)
        ≤ ‖a - b‖ * (2 * R) :=
          mul_le_mul (abs_norm_sub_norm_le a b) (by linarith) (by positivity) (norm_nonneg _)
      _ = 2 * R * ‖a - b‖ := by ring
  have hdiff4 : |‖a‖ ^ 4 - ‖b‖ ^ 4| ≤ 4 * R ^ 3 * ‖a - b‖ := by
    rw [show ‖a‖ ^ 4 - ‖b‖ ^ 4 = (‖a‖ ^ 2 - ‖b‖ ^ 2) * (‖a‖ ^ 2 + ‖b‖ ^ 2) by ring, abs_mul,
      abs_of_nonneg (add_nonneg (sq_nonneg ‖a‖) (sq_nonneg ‖b‖))]
    calc |‖a‖ ^ 2 - ‖b‖ ^ 2| * (‖a‖ ^ 2 + ‖b‖ ^ 2)
        ≤ (2 * R * ‖a - b‖) * (R ^ 2 + R ^ 2) := by gcongr
      _ = 4 * R ^ 3 * ‖a - b‖ := by ring
  rw [hid]
  calc ‖((‖a‖ ^ 4 : ℝ) : ℂ) * (a - b) + ((‖a‖ ^ 4 - ‖b‖ ^ 4 : ℝ) : ℂ) * b‖
      ≤ ‖((‖a‖ ^ 4 : ℝ) : ℂ) * (a - b)‖ + ‖((‖a‖ ^ 4 - ‖b‖ ^ 4 : ℝ) : ℂ) * b‖ :=
        norm_add_le _ _
    _ = ‖a‖ ^ 4 * ‖a - b‖ + |‖a‖ ^ 4 - ‖b‖ ^ 4| * ‖b‖ := by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
    _ ≤ R ^ 4 * ‖a - b‖ + (4 * R ^ 3 * ‖a - b‖) * R := by gcongr
    _ = 5 * R ^ 4 * ‖a - b‖ := by ring

/-- Local Lipschitz bound for the second-order DNLS evolution operator `dnlsSecondOrder` (`P^x`)
on `X_{1/2}` balls of radius `M`, with the exact `(n + 1)^2` growth factor. -/
theorem norm_dnlsSecondOrder_sub_le {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα : HasInteractionRange ℓ α) (lam : ℝ) {M : ℝ} (hM : 0 ≤ M)
    {ψ₁ ψ₂ : ℝ → (Fin d → ℤ) → ℂ} {s : ℝ}
    (h₁ : ∀ z : Fin d → ℤ, ‖ψ₁ s z‖ * powerLawWeight d (1 / 2) z ≤ M)
    (h₂ : ∀ z : Fin d → ℤ, ‖ψ₂ s z‖ * powerLawWeight d (1 / 2) z ≤ M)
    {n : ℕ} {x : Fin d → ℤ} (hx : x ∈ latticeBall d 0 (n * (2 * ℓ))) :
    ‖dnlsSecondOrder α lam (ψ₁ s) x - dnlsSecondOrder α lam (ψ₂ s) x‖ ≤
      uniquenessLipConst d ℓ α lam M * ((n + 1 : ℝ) ^ 2) *
        ballDiff d ℓ ψ₁ ψ₂ (n + 1) s := by
  rw [dnlsSecondOrder_eq_sum hα, dnlsSecondOrder_eq_sum hα]
  set A : ℝ := ((2 * ℓ + 1) ^ d : ℝ) * hoppingSupNorm ℓ α
  set K : ℝ := 1 + 2 * Real.sqrt d * (ℓ : ℝ)
  set R : ℝ := M * Real.sqrt (K * (n + 1 : ℝ))
  set δ : ℝ := ballDiff d ℓ ψ₁ ψ₂ (n + 1) s
  have hA : 0 ≤ A := mul_nonneg (by positivity) (hoppingSupNorm_nonneg ℓ α)
  have hK_nn : 0 ≤ K := by positivity
  have h1n : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hR_nn : 0 ≤ R := mul_nonneg hM (Real.sqrt_nonneg _)
  have hR_sq : R ^ 2 = M ^ 2 * K * (n + 1 : ℝ) := by
    dsimp [R]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hR_sq_le : R ^ 2 ≤ M ^ 2 * K * (n + 1 : ℝ) ^ 2 := by
    rw [hR_sq]
    have hn_le : (n + 1 : ℝ) ≤ (n + 1 : ℝ) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left hn_le (mul_nonneg (sq_nonneg M) hK_nn)
  have hR_pow4 : R ^ 4 = M ^ 4 * K ^ 2 * (n + 1 : ℝ) ^ 2 := by
    calc R ^ 4 = (R ^ 2) ^ 2 := by ring
      _ = (M ^ 2 * K * (n + 1 : ℝ)) ^ 2 := by rw [hR_sq]
      _ = M ^ 4 * K ^ 2 * (n + 1 : ℝ) ^ 2 := by ring
  have hδ : 0 ≤ δ := ballDiff_nonneg d ℓ ψ₁ ψ₂ (n + 1) s
  have hx_mem : x ∈ latticeBall d 0 ((n + 1) * (2 * ℓ)) :=
    mem_latticeBall_succ_of_mem hx (self_mem_latticeBall x ℓ)
  have hbd₁ : ∀ w ∈ latticeBall d 0 ((n + 1) * (2 * ℓ)), ‖ψ₁ s w‖ ≤ R :=
    fun w hw ↦ norm_le_of_mem_latticeBall_half hM h₁ hw
  have hbd₂ : ∀ w ∈ latticeBall d 0 ((n + 1) * (2 * ℓ)), ‖ψ₂ s w‖ ≤ R :=
    fun w hw ↦ norm_le_of_mem_latticeBall_half hM h₂ hw
  have hdiff : ∀ w ∈ latticeBall d 0 ((n + 1) * (2 * ℓ)), ‖ψ₁ s w - ψ₂ s w‖ ≤ δ :=
    fun w hw ↦ norm_sub_le_ballDiff ψ₁ ψ₂ (n + 1) s hw
  have ht1 :
      ‖(∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) *
            ∑ z ∈ latticeBall d y ℓ, (α (y - z) : ℂ) * ψ₁ s z) -
          (∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) *
            ∑ z ∈ latticeBall d y ℓ, (α (y - z) : ℂ) * ψ₂ s z)‖ ≤
        A ^ 2 * ((n + 1 : ℝ) ^ 2) * δ := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_sub]
    have hsum : ‖∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) *
          ∑ z ∈ latticeBall d y ℓ, (α (y - z) : ℂ) * (ψ₁ s z - ψ₂ s z)‖ ≤ A ^ 2 * δ := by
      have h := norm_sum_hopping_le hα x fun y hy ↦
        norm_sum_hopping_le hα y fun z hz ↦
          hdiff z (mem_latticeBall_succ_of_mem_step hx hy hz)
      exact h.trans_eq (by ring)
    have h1n_sq : (1 : ℝ) ≤ (n + 1 : ℝ) ^ 2 := by nlinarith
    exact hsum.trans <| by
      calc A ^ 2 * δ = A ^ 2 * 1 * δ := by ring
        _ ≤ A ^ 2 * ((n + 1 : ℝ) ^ 2) * δ := by gcongr
  have ht2 :
      ‖(lam : ℂ) * (∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * (‖ψ₁ s y‖ ^ 2 : ℝ) * ψ₁ s y) -
          (lam : ℂ) * (∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * (‖ψ₂ s y‖ ^ 2 : ℝ) * ψ₂ s y)‖ ≤
        3 * |lam| * A * M ^ 2 * K * ((n + 1 : ℝ) ^ 2) * δ := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hsub : (∑ y ∈ latticeBall d x ℓ, ((α (x - y) : ℂ) * (‖ψ₁ s y‖ ^ 2 : ℝ) * ψ₁ s y -
          (α (x - y) : ℂ) * (‖ψ₂ s y‖ ^ 2 : ℝ) * ψ₂ s y)) =
        ∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) *
          (((‖ψ₁ s y‖ ^ 2 : ℝ) : ℂ) * ψ₁ s y - ((‖ψ₂ s y‖ ^ 2 : ℝ) : ℂ) * ψ₂ s y) :=
      Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hsub]
    have hsum := norm_sum_hopping_le hα x fun y hy ↦
      have hy_mem := mem_latticeBall_succ_of_mem hx hy
      (norm_sq_mul_sub_sq_mul_le (hbd₁ y hy_mem) (hbd₂ y hy_mem)).trans
        (mul_le_mul_of_nonneg_left (hdiff y hy_mem) (by positivity))
    calc |lam| * ‖∑ y ∈ latticeBall d x ℓ, _‖
        ≤ |lam| * (A * (3 * R ^ 2 * δ)) := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
      _ ≤ |lam| * (A * (3 * (M ^ 2 * K * (n + 1 : ℝ) ^ 2) * δ)) := by gcongr
      _ = 3 * |lam| * A * M ^ 2 * K * ((n + 1 : ℝ) ^ 2) * δ := by ring
  have ht3 :
      ‖2 * (lam : ℂ) * (∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * ψ₁ s y * (‖ψ₁ s x‖ ^ 2 : ℝ)) -
          2 * (lam : ℂ) *
            (∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * ψ₂ s y * (‖ψ₂ s x‖ ^ 2 : ℝ))‖ ≤
        6 * |lam| * A * M ^ 2 * K * ((n + 1 : ℝ) ^ 2) * δ := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs]
    have hsub : (∑ y ∈ latticeBall d x ℓ, ((α (x - y) : ℂ) * ψ₁ s y * (‖ψ₁ s x‖ ^ 2 : ℝ) -
          (α (x - y) : ℂ) * ψ₂ s y * (‖ψ₂ s x‖ ^ 2 : ℝ))) =
        ∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) *
          ((ψ₁ s y - ψ₂ s y) * ((‖ψ₁ s x‖ ^ 2 : ℝ) : ℂ) +
            ψ₂ s y * (((‖ψ₁ s x‖ ^ 2 - ‖ψ₂ s x‖ ^ 2 : ℝ) : ℂ))) :=
      Finset.sum_congr rfl fun y _ ↦ by rw [Complex.ofReal_sub]; ring
    rw [hsub]
    have hsq_x : |‖ψ₁ s x‖ ^ 2 - ‖ψ₂ s x‖ ^ 2| ≤ 2 * R * δ := by
      rw [show ‖ψ₁ s x‖ ^ 2 - ‖ψ₂ s x‖ ^ 2 =
          (‖ψ₁ s x‖ - ‖ψ₂ s x‖) * (‖ψ₁ s x‖ + ‖ψ₂ s x‖) by ring, abs_mul,
        abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      have hx1 := hbd₁ x hx_mem
      have hx2 := hbd₂ x hx_mem
      have hdx := hdiff x hx_mem
      calc |‖ψ₁ s x‖ - ‖ψ₂ s x‖| * (‖ψ₁ s x‖ + ‖ψ₂ s x‖)
          ≤ δ * (2 * R) := mul_le_mul ((abs_norm_sub_norm_le _ _).trans hdx) (by linarith)
            (by positivity) hδ
        _ = 2 * R * δ := by ring
    have hsum := norm_sum_hopping_le hα x fun y hy ↦ by
      have hy_mem := mem_latticeBall_succ_of_mem hx hy
      have hx1 := hbd₁ x hx_mem
      have hy2 := hbd₂ y hy_mem
      have hdy := hdiff y hy_mem
      calc ‖(ψ₁ s y - ψ₂ s y) * ((‖ψ₁ s x‖ ^ 2 : ℝ) : ℂ) +
              ψ₂ s y * ((‖ψ₁ s x‖ ^ 2 - ‖ψ₂ s x‖ ^ 2 : ℝ) : ℂ)‖
          ≤ ‖(ψ₁ s y - ψ₂ s y) * ((‖ψ₁ s x‖ ^ 2 : ℝ) : ℂ)‖ +
              ‖ψ₂ s y * ((‖ψ₁ s x‖ ^ 2 - ‖ψ₂ s x‖ ^ 2 : ℝ) : ℂ)‖ := norm_add_le _ _
        _ = ‖ψ₁ s y - ψ₂ s y‖ * ‖ψ₁ s x‖ ^ 2 + ‖ψ₂ s y‖ * |‖ψ₁ s x‖ ^ 2 - ‖ψ₂ s x‖ ^ 2| := by
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (sq_nonneg ‖ψ₁ s x‖)]
        _ ≤ δ * R ^ 2 + R * (2 * R * δ) := by gcongr
        _ = 3 * R ^ 2 * δ := by ring
    calc (2 : ℝ) * |lam| * ‖∑ y ∈ latticeBall d x ℓ, _‖
        ≤ 2 * |lam| * (A * (3 * R ^ 2 * δ)) := by gcongr
      _ ≤ 2 * |lam| * (A * (3 * (M ^ 2 * K * (n + 1 : ℝ) ^ 2) * δ)) := by gcongr
      _ = 6 * |lam| * A * M ^ 2 * K * ((n + 1 : ℝ) ^ 2) * δ := by ring
  have ht4 :
      ‖((lam ^ 2 : ℝ) : ℂ) * (‖ψ₁ s x‖ ^ 4 : ℝ) * ψ₁ s x -
          ((lam ^ 2 : ℝ) : ℂ) * (‖ψ₂ s x‖ ^ 4 : ℝ) * ψ₂ s x‖ ≤
        5 * lam ^ 2 * M ^ 4 * K ^ 2 * ((n + 1 : ℝ) ^ 2) * δ := by
    have hid : ((lam ^ 2 : ℝ) : ℂ) * (‖ψ₁ s x‖ ^ 4 : ℝ) * ψ₁ s x -
        ((lam ^ 2 : ℝ) : ℂ) * (‖ψ₂ s x‖ ^ 4 : ℝ) * ψ₂ s x =
        ((lam ^ 2 : ℝ) : ℂ) *
          (((‖ψ₁ s x‖ ^ 4 : ℝ) : ℂ) * ψ₁ s x - ((‖ψ₂ s x‖ ^ 4 : ℝ) : ℂ) * ψ₂ s x) := by ring
    rw [hid, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg lam)]
    calc lam ^ 2 * ‖((‖ψ₁ s x‖ ^ 4 : ℝ) : ℂ) * ψ₁ s x - ((‖ψ₂ s x‖ ^ 4 : ℝ) : ℂ) * ψ₂ s x‖
        ≤ lam ^ 2 * (5 * R ^ 4 * ‖ψ₁ s x - ψ₂ s x‖) :=
          mul_le_mul_of_nonneg_left
            (norm_pow_four_mul_sub_le (hbd₁ x hx_mem) (hbd₂ x hx_mem)) (sq_nonneg lam)
      _ ≤ lam ^ 2 * (5 * R ^ 4 * δ) := by gcongr; exact hdiff x hx_mem
      _ = 5 * lam ^ 2 * M ^ 4 * K ^ 2 * ((n + 1 : ℝ) ^ 2) * δ := by rw [hR_pow4]; ring
  have ht5 :
      ‖(lam : ℂ) * ψ₁ s x ^ 2 * (∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * conj (ψ₁ s y)) -
          (lam : ℂ) * ψ₂ s x ^ 2 *
            (∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * conj (ψ₂ s y))‖ ≤
        3 * |lam| * A * M ^ 2 * K * ((n + 1 : ℝ) ^ 2) * δ := by
    set S₁ : ℂ := ∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * conj (ψ₁ s y)
    set S₂ : ℂ := ∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * conj (ψ₂ s y)
    have hS₁ : ‖S₁‖ ≤ A * R := norm_sum_hopping_le hα x fun y hy ↦ by
      rw [RCLike.norm_conj]; exact hbd₁ y (mem_latticeBall_succ_of_mem hx hy)
    have hS_diff : ‖S₁ - S₂‖ ≤ A * δ := by
      dsimp [S₁, S₂]
      rw [← Finset.sum_sub_distrib]
      have hsub : (∑ y ∈ latticeBall d x ℓ,
          ((α (x - y) : ℂ) * conj (ψ₁ s y) - (α (x - y) : ℂ) * conj (ψ₂ s y))) =
          ∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * conj (ψ₁ s y - ψ₂ s y) :=
        Finset.sum_congr rfl fun y _ ↦ by rw [← mul_sub, ← map_sub]
      rw [hsub]
      exact norm_sum_hopping_le hα x fun y hy ↦ by
        rw [RCLike.norm_conj]; exact hdiff y (mem_latticeBall_succ_of_mem hx hy)
    have hid : (lam : ℂ) * ψ₁ s x ^ 2 * S₁ - (lam : ℂ) * ψ₂ s x ^ 2 * S₂ =
        (lam : ℂ) * ((ψ₁ s x - ψ₂ s x) * (ψ₁ s x + ψ₂ s x) * S₁ + ψ₂ s x ^ 2 * (S₁ - S₂)) := by
      ring
    rw [hid, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hx_sum : ‖ψ₁ s x + ψ₂ s x‖ ≤ 2 * R :=
      (norm_add_le _ _).trans (by linarith [hbd₁ x hx_mem, hbd₂ x hx_mem])
    have hx2_sq : ‖ψ₂ s x ^ 2‖ ≤ R ^ 2 := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hbd₂ x hx_mem) 2
    have hdx := hdiff x hx_mem
    have hinner : ‖(ψ₁ s x - ψ₂ s x) * (ψ₁ s x + ψ₂ s x) * S₁ + ψ₂ s x ^ 2 * (S₁ - S₂)‖ ≤
        3 * A * R ^ 2 * δ := by
      calc ‖(ψ₁ s x - ψ₂ s x) * (ψ₁ s x + ψ₂ s x) * S₁ + ψ₂ s x ^ 2 * (S₁ - S₂)‖
          ≤ ‖(ψ₁ s x - ψ₂ s x) * (ψ₁ s x + ψ₂ s x) * S₁‖ + ‖ψ₂ s x ^ 2 * (S₁ - S₂)‖ :=
            norm_add_le _ _
        _ = ‖ψ₁ s x - ψ₂ s x‖ * ‖ψ₁ s x + ψ₂ s x‖ * ‖S₁‖ + ‖ψ₂ s x ^ 2‖ * ‖S₁ - S₂‖ := by
            simp only [norm_mul]
        _ ≤ δ * (2 * R) * (A * R) + R ^ 2 * (A * δ) := by gcongr
        _ = 3 * A * R ^ 2 * δ := by ring
    calc |lam| * ‖(ψ₁ s x - ψ₂ s x) * (ψ₁ s x + ψ₂ s x) * S₁ + ψ₂ s x ^ 2 * (S₁ - S₂)‖
        ≤ |lam| * (3 * A * R ^ 2 * δ) := mul_le_mul_of_nonneg_left hinner (abs_nonneg _)
      _ ≤ |lam| * (3 * A * (M ^ 2 * K * (n + 1 : ℝ) ^ 2) * δ) := by gcongr
      _ = 3 * |lam| * A * M ^ 2 * K * ((n + 1 : ℝ) ^ 2) * δ := by ring
  set T₁₁ := ∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) *
    ∑ z ∈ latticeBall d y ℓ, (α (y - z) : ℂ) * ψ₁ s z
  set T₁₂ := ∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) *
    ∑ z ∈ latticeBall d y ℓ, (α (y - z) : ℂ) * ψ₂ s z
  set T₂₁ := (lam : ℂ) * ∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * (‖ψ₁ s y‖ ^ 2 : ℝ) * ψ₁ s y
  set T₂₂ := (lam : ℂ) * ∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * (‖ψ₂ s y‖ ^ 2 : ℝ) * ψ₂ s y
  set T₃₁ := 2 * (lam : ℂ) * ∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * ψ₁ s y * (‖ψ₁ s x‖ ^ 2 : ℝ)
  set T₃₂ := 2 * (lam : ℂ) * ∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * ψ₂ s y * (‖ψ₂ s x‖ ^ 2 : ℝ)
  set T₄₁ := ((lam ^ 2 : ℝ) : ℂ) * (‖ψ₁ s x‖ ^ 4 : ℝ) * ψ₁ s x
  set T₄₂ := ((lam ^ 2 : ℝ) : ℂ) * (‖ψ₂ s x‖ ^ 4 : ℝ) * ψ₂ s x
  set T₅₁ := (lam : ℂ) * ψ₁ s x ^ 2 * ∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * conj (ψ₁ s y)
  set T₅₂ := (lam : ℂ) * ψ₂ s x ^ 2 * ∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * conj (ψ₂ s y)
  have hsplit : (-T₁₁ - T₂₁ - T₃₁ - T₄₁ + T₅₁) - (-T₁₂ - T₂₂ - T₃₂ - T₄₂ + T₅₂) =
      -(T₁₁ - T₁₂) - (T₂₁ - T₂₂) - (T₃₁ - T₃₂) - (T₄₁ - T₄₂) + (T₅₁ - T₅₂) := by ring
  rw [hsplit]
  have hnorm_sum : ‖-(T₁₁ - T₁₂) - (T₂₁ - T₂₂) - (T₃₁ - T₃₂) - (T₄₁ - T₄₂) + (T₅₁ - T₅₂)‖ ≤
      ‖T₁₁ - T₁₂‖ + ‖T₂₁ - T₂₂‖ + ‖T₃₁ - T₃₂‖ + ‖T₄₁ - T₄₂‖ + ‖T₅₁ - T₅₂‖ := by
    calc ‖-(T₁₁ - T₁₂) - (T₂₁ - T₂₂) - (T₃₁ - T₃₂) - (T₄₁ - T₄₂) + (T₅₁ - T₅₂)‖
        ≤ ‖-(T₁₁ - T₁₂) - (T₂₁ - T₂₂) - (T₃₁ - T₃₂) - (T₄₁ - T₄₂)‖ + ‖T₅₁ - T₅₂‖ :=
          norm_add_le _ _
      _ ≤ ‖-(T₁₁ - T₁₂) - (T₂₁ - T₂₂) - (T₃₁ - T₃₂)‖ + ‖T₄₁ - T₄₂‖ + ‖T₅₁ - T₅₂‖ := by
          gcongr; exact norm_sub_le _ _
      _ ≤ ‖-(T₁₁ - T₁₂) - (T₂₁ - T₂₂)‖ + ‖T₃₁ - T₃₂‖ + ‖T₄₁ - T₄₂‖ + ‖T₅₁ - T₅₂‖ := by
          gcongr; exact norm_sub_le _ _
      _ ≤ ‖-(T₁₁ - T₁₂)‖ + ‖T₂₁ - T₂₂‖ + ‖T₃₁ - T₃₂‖ + ‖T₄₁ - T₄₂‖ + ‖T₅₁ - T₅₂‖ := by
          gcongr; exact norm_sub_le _ _
      _ = ‖T₁₁ - T₁₂‖ + ‖T₂₁ - T₂₂‖ + ‖T₃₁ - T₃₂‖ + ‖T₄₁ - T₄₂‖ + ‖T₅₁ - T₅₂‖ := by
          rw [norm_neg]
  have h1n_sq_δ : 0 ≤ ((n + 1 : ℝ) ^ 2) * δ := mul_nonneg (sq_nonneg _) hδ
  calc ‖-(T₁₁ - T₁₂) - (T₂₁ - T₂₂) - (T₃₁ - T₃₂) - (T₄₁ - T₄₂) + (T₅₁ - T₅₂)‖
      ≤ ‖T₁₁ - T₁₂‖ + ‖T₂₁ - T₂₂‖ + ‖T₃₁ - T₃₂‖ + ‖T₄₁ - T₄₂‖ + ‖T₅₁ - T₅₂‖ := hnorm_sum
    _ ≤ A ^ 2 * ((n + 1 : ℝ) ^ 2) * δ +
          3 * |lam| * A * M ^ 2 * K * ((n + 1 : ℝ) ^ 2) * δ +
          6 * |lam| * A * M ^ 2 * K * ((n + 1 : ℝ) ^ 2) * δ +
          5 * lam ^ 2 * M ^ 4 * K ^ 2 * ((n + 1 : ℝ) ^ 2) * δ +
          3 * |lam| * A * M ^ 2 * K * ((n + 1 : ℝ) ^ 2) * δ := by gcongr
    _ ≤ (1 + A ^ 2 + 12 * |lam| * A * M ^ 2 * K + 5 * lam ^ 2 * M ^ 4 * K ^ 2) *
          ((n + 1 : ℝ) ^ 2) * δ := by linarith
    _ = uniquenessLipConst d ℓ α lam M * ((n + 1 : ℝ) ^ 2) * δ := by
        rw [uniquenessLipConst_def]

/-- Second-order Duhamel integral recursion for the ball discrepancy `δ_n(t)`. -/
theorem ballDiff_duhamel_le {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα : HasInteractionRange ℓ α) {lam : ℝ} {ψ₀ : (Fin d → ℤ) → ℂ}
    {ψ₁ ψ₂ : ℝ → (Fin d → ℤ) → ℂ}
    (hsol₁ : IsSolution α lam ψ₀ ψ₁) (hsol₂ : IsSolution α lam ψ₀ ψ₂)
    {M T : ℝ} (hM : 0 ≤ M)
    (h₁ : ∀ s ∈ Icc 0 T, ∀ z : Fin d → ℤ, ‖ψ₁ s z‖ * powerLawWeight d (1 / 2) z ≤ M)
    (h₂ : ∀ s ∈ Icc 0 T, ∀ z : Fin d → ℤ, ‖ψ₂ s z‖ * powerLawWeight d (1 / 2) z ≤ M)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ballDiff d ℓ ψ₁ ψ₂ n t ≤
      uniquenessLipConst d ℓ α lam M * ((n + 1 : ℝ) ^ 2) *
        ∫ s in (0 : ℝ)..t, (t - s) * ballDiff d ℓ ψ₁ ψ₂ (n + 1) s := by
  rw [ballDiff_apply]
  refine Finset.sup'_le _ _ fun x hx ↦ ?_
  have hduh₁ := hsol₁.duhamel_second_order hα t ht.1 x
  have hduh₂ := hsol₂.duhamel_second_order hα t ht.1 x
  have hcontP₁ := (hsol₁.hasDerivWithinAt_secondOrder hα x).1
  have hcontP₂ := (hsol₂.hasDerivWithinAt_secondOrder hα x).1
  have hint₁ : IntervalIntegrable
      (fun s ↦ ((t - s : ℝ) : ℂ) * dnlsSecondOrder α lam (ψ₁ s) x) volume 0 t :=
    ((Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.sub continuousOn_id)).mul hcontP₁).mono Icc_subset_Ici_self
      |>.intervalIntegrable_of_Icc ht.1
  have hint₂ : IntervalIntegrable
      (fun s ↦ ((t - s : ℝ) : ℂ) * dnlsSecondOrder α lam (ψ₂ s) x) volume 0 t :=
    ((Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.sub continuousOn_id)).mul hcontP₂).mono Icc_subset_Ici_self
      |>.intervalIntegrable_of_Icc ht.1
  have hsub : ψ₁ t x - ψ₂ t x =
      ∫ s in (0 : ℝ)..t,
        ((t - s : ℝ) : ℂ) *
          (dnlsSecondOrder α lam (ψ₁ s) x - dnlsSecondOrder α lam (ψ₂ s) x) := by
    rw [hduh₁, hduh₂]
    have hcancel :
        (ψ₀ x - I * (t : ℂ) * dnlsRHS α lam ψ₀ x +
            ∫ s in (0 : ℝ)..t, ((t - s : ℝ) : ℂ) * dnlsSecondOrder α lam (ψ₁ s) x) -
          (ψ₀ x - I * (t : ℂ) * dnlsRHS α lam ψ₀ x +
            ∫ s in (0 : ℝ)..t, ((t - s : ℝ) : ℂ) * dnlsSecondOrder α lam (ψ₂ s) x) =
        (∫ s in (0 : ℝ)..t, ((t - s : ℝ) : ℂ) * dnlsSecondOrder α lam (ψ₁ s) x) -
          (∫ s in (0 : ℝ)..t, ((t - s : ℝ) : ℂ) * dnlsSecondOrder α lam (ψ₂ s) x) := by abel
    rw [hcancel, ← intervalIntegral.integral_sub hint₁ hint₂]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_; ring
  have hcont_ψ₁ : ∀ z, ContinuousOn (fun s ↦ ψ₁ s z) (Ici 0) :=
    fun z ↦ ((isSolution_iff α lam ψ₀ ψ₁).mp hsol₁).2.1 z |>.continuousOn
  have hcont_ψ₂ : ∀ z, ContinuousOn (fun s ↦ ψ₂ s z) (Ici 0) :=
    fun z ↦ ((isSolution_iff α lam ψ₀ ψ₂).mp hsol₂).2.1 z |>.continuousOn
  have hcont_rhs : ContinuousOn
      (fun s ↦ (t - s) * (uniquenessLipConst d ℓ α lam M * ((n + 1 : ℝ) ^ 2) *
        ballDiff d ℓ ψ₁ ψ₂ (n + 1) s)) (Icc 0 t) :=
    ((continuousOn_const.sub continuousOn_id).mul (continuousOn_const.mul
      ((ballDiff_continuousOn hcont_ψ₁ hcont_ψ₂ (n + 1)).mono Icc_subset_Ici_self)))
  have hcont_lhs : ContinuousOn
      (fun s ↦ ‖((t - s : ℝ) : ℂ) *
        (dnlsSecondOrder α lam (ψ₁ s) x - dnlsSecondOrder α lam (ψ₂ s) x)‖) (Icc 0 t) :=
    (((Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.sub continuousOn_id)).mul (hcontP₁.sub hcontP₂)).norm).mono
      Icc_subset_Ici_self
  have hint_mono :
      ∫ s in (0 : ℝ)..t,
          ‖((t - s : ℝ) : ℂ) *
            (dnlsSecondOrder α lam (ψ₁ s) x - dnlsSecondOrder α lam (ψ₂ s) x)‖ ≤
        ∫ s in (0 : ℝ)..t,
          (t - s) * (uniquenessLipConst d ℓ α lam M * ((n + 1 : ℝ) ^ 2) *
            ballDiff d ℓ ψ₁ ψ₂ (n + 1) s) := by
    refine intervalIntegral.integral_mono_on (μ := volume) ht.1
      (hcont_lhs.intervalIntegrable_of_Icc ht.1) (hcont_rhs.intervalIntegrable_of_Icc ht.1)
      fun s hs ↦ ?_
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hts]
    exact mul_le_mul_of_nonneg_left
      (norm_dnlsSecondOrder_sub_le hα lam hM (h₁ s hsT) (h₂ s hsT) hx) hts
  calc ‖ψ₁ t x - ψ₂ t x‖
      ≤ ∫ s in (0 : ℝ)..t,
          ‖((t - s : ℝ) : ℂ) *
            (dnlsSecondOrder α lam (ψ₁ s) x - dnlsSecondOrder α lam (ψ₂ s) x)‖ := by
        rw [hsub]; exact intervalIntegral.norm_integral_le_integral_norm ht.1
    _ ≤ ∫ s in (0 : ℝ)..t,
          (t - s) * (uniquenessLipConst d ℓ α lam M * ((n + 1 : ℝ) ^ 2) *
            ballDiff d ℓ ψ₁ ψ₂ (n + 1) s) := hint_mono
    _ = uniquenessLipConst d ℓ α lam M * ((n + 1 : ℝ) ^ 2) *
          ∫ s in (0 : ℝ)..t, (t - s) * ballDiff d ℓ ψ₁ ψ₂ (n + 1) s := by
        have heq : (fun s ↦ (t - s) * (uniquenessLipConst d ℓ α lam M * ((n + 1 : ℝ) ^ 2) *
              ballDiff d ℓ ψ₁ ψ₂ (n + 1) s)) =
            fun s ↦ (uniquenessLipConst d ℓ α lam M * ((n + 1 : ℝ) ^ 2)) *
              ((t - s) * ballDiff d ℓ ψ₁ ψ₂ (n + 1) s) := by ext s; ring
        rw [heq, intervalIntegral.integral_const_mul (μ := volume)]

/-! ### Simplex iteration, combinatorial bound, and uniqueness -/

/-- Exact evaluation of the base-case simplex integral `∫₀ᵗ (t - s) s^{2k} ds`. -/
theorem integral_sub_mul_pow_two_mul (k : ℕ) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, (t - s) * s ^ (2 * k) =
      t ^ (2 * k + 2) / (((2 * k + 1 : ℕ) : ℝ) * ((2 * k + 2 : ℕ) : ℝ)) := by
  let a : ℝ := ((2 * k + 1 : ℕ) : ℝ)
  let b : ℝ := ((2 * k + 2 : ℕ) : ℝ)
  have ha : a ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hb : b ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  let F : ℝ → ℝ := fun s ↦ t * s ^ (2 * k + 1) / a - s ^ (2 * k + 2) / b
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt F ((t - s) * s ^ (2 * k)) s := by
    intro s _
    have h1 : HasDerivAt (fun u : ℝ ↦ t * u ^ (2 * k + 1) / a) (t * s ^ (2 * k)) s := by
      have hp := ((hasDerivAt_pow (2 * k + 1) s).const_mul t).div_const a
      convert hp using 1
      dsimp [a]
      field_simp [ha]
    have h2 : HasDerivAt (fun u : ℝ ↦ u ^ (2 * k + 2) / b) (s ^ (2 * k + 1)) s := by
      have hp := (hasDerivAt_pow (2 * k + 2) s).div_const b
      convert hp using 1
      dsimp [b]
      field_simp [hb]
    convert h1.sub h2 using 1
    ring
  have hcont : Continuous (fun s : ℝ ↦ (t - s) * s ^ (2 * k)) :=
    (continuous_const.sub continuous_id).mul (continuous_pow (2 * k))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 t)]
  have hF0 : F 0 = 0 := by dsimp [F]; simp
  rw [hF0, sub_zero]
  dsimp [F]
  rw [show t ^ (2 * k + 2) = t * t ^ (2 * k + 1) by ring]
  field_simp [ha, hb]
  dsimp [a, b]
  push_cast
  ring

/-- `k`-fold iterated simplex estimate for the ball discrepancy `ballDiff d ℓ ψ₁ ψ₂ n t`. -/
theorem ballDiff_iterated_le {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα : HasInteractionRange ℓ α) {lam : ℝ} {ψ₀ : (Fin d → ℤ) → ℂ}
    {ψ₁ ψ₂ : ℝ → (Fin d → ℤ) → ℂ}
    (hsol₁ : IsSolution α lam ψ₀ ψ₁) (hsol₂ : IsSolution α lam ψ₀ ψ₂)
    {M T : ℝ} (hM : 0 ≤ M)
    (h₁ : ∀ s ∈ Icc 0 T, ∀ z : Fin d → ℤ, ‖ψ₁ s z‖ * powerLawWeight d (1 / 2) z ≤ M)
    (h₂ : ∀ s ∈ Icc 0 T, ∀ z : Fin d → ℤ, ‖ψ₂ s z‖ * powerLawWeight d (1 / 2) z ≤ M)
    (k n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ballDiff d ℓ ψ₁ ψ₂ n t ≤
      (uniquenessLipConst d ℓ α lam M ^ k * t ^ (2 * k) / ((2 * k).factorial : ℝ)) *
        ((((n + k).factorial : ℝ) / (n.factorial : ℝ)) ^ 2) *
        (2 * M * Real.sqrt (1 + (d : ℝ) * (((n + k) * (2 * ℓ) : ℕ) : ℝ) ^ 2)) := by
  induction k generalizing n t with
  | zero =>
    simp only [pow_zero, mul_zero, Nat.factorial_zero, Nat.cast_one, div_one, add_zero, one_mul]
    rw [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_pow, one_mul, ballDiff_apply]
    refine Finset.sup'_le _ _ fun x hx ↦ ?_
    have hx_norm : latticeInfNorm x ≤ n * (2 * ℓ) := by
      simpa [zero_sub, latticeInfNorm_neg] using (mem_latticeBall_iff.mp hx)
    have hjb : japaneseBracket x ≤ Real.sqrt (1 + (d : ℝ) * (((n * (2 * ℓ)) : ℕ) : ℝ) ^ 2) := by
      refine (japaneseBracket_le_sqrt x).trans (Real.sqrt_le_sqrt ?_)
      have hcast : (latticeInfNorm x : ℝ) ≤ ((n * (2 * ℓ) : ℕ) : ℝ) := by exact_mod_cast hx_norm
      gcongr
    have hsqrt_le : Real.sqrt (japaneseBracket x) ≤ japaneseBracket x := by
      have h1 := one_le_japaneseBracket x
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have hψ₁ := (norm_le_sqrt_of_powerLaw_half (h₁ t ht) x).trans
      (mul_le_mul_of_nonneg_left (hsqrt_le.trans hjb) hM)
    have hψ₂ := (norm_le_sqrt_of_powerLaw_half (h₂ t ht) x).trans
      (mul_le_mul_of_nonneg_left (hsqrt_le.trans hjb) hM)
    exact (norm_sub_le _ _).trans (by linarith)
  | succ k ih =>
    set C : ℝ := uniquenessLipConst d ℓ α lam M
    set B : ℝ := (((n + (k + 1)).factorial : ℝ) / ((n + 1).factorial : ℝ)) ^ 2 *
      (2 * M * Real.sqrt (1 + (d : ℝ) * (((n + (k + 1)) * (2 * ℓ) : ℕ) : ℝ) ^ 2))
    set K : ℝ := (C ^ k / ((2 * k).factorial : ℝ)) * B
    have hK : 0 ≤ K := by
      have hC := (uniquenessLipConst_pos d ℓ α lam M).le
      positivity
    have hcont_ψ₁ : ∀ z, ContinuousOn (fun s ↦ ψ₁ s z) (Ici 0) :=
      fun z ↦ ((isSolution_iff α lam ψ₀ ψ₁).mp hsol₁).2.1 z |>.continuousOn
    have hcont_ψ₂ : ∀ z, ContinuousOn (fun s ↦ ψ₂ s z) (Ici 0) :=
      fun z ↦ ((isSolution_iff α lam ψ₀ ψ₂).mp hsol₂).2.1 z |>.continuousOn
    have hint_lhs : IntervalIntegrable
        (fun s ↦ (t - s) * ballDiff d ℓ ψ₁ ψ₂ (n + 1) s) volume 0 t :=
      ((continuousOn_const.sub continuousOn_id).mul
        ((ballDiff_continuousOn hcont_ψ₁ hcont_ψ₂ (n + 1)).mono Icc_subset_Ici_self))
        |>.intervalIntegrable_of_Icc ht.1
    have hint_rhs : IntervalIntegrable (fun s ↦ (t - s) * (K * s ^ (2 * k))) volume 0 t :=
      ((continuous_const.sub continuous_id).mul
        (continuous_const.mul (continuous_pow (2 * k)))).intervalIntegrable 0 t
    have hmono :
        ∫ s in (0 : ℝ)..t, (t - s) * ballDiff d ℓ ψ₁ ψ₂ (n + 1) s ≤
          ∫ s in (0 : ℝ)..t, (t - s) * (K * s ^ (2 * k)) := by
      refine intervalIntegral.integral_mono_on ht.1 hint_lhs hint_rhs fun s hs ↦ ?_
      have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
      have hs_ih := ih (n + 1) ⟨hs.1, hs.2.trans ht.2⟩
      rw [show n + 1 + k = n + (k + 1) by omega] at hs_ih
      exact mul_le_mul_of_nonneg_left (hs_ih.trans_eq (by dsimp [K, B]; ring)) hts
    have hsimp_int :
        ∫ s in (0 : ℝ)..t, (t - s) * (K * s ^ (2 * k)) =
          K * (t ^ (2 * k + 2) / (((2 * k + 1 : ℕ) : ℝ) * ((2 * k + 2 : ℕ) : ℝ))) := by
      have heq : (fun s : ℝ ↦ (t - s) * (K * s ^ (2 * k))) =
          fun s ↦ K * ((t - s) * s ^ (2 * k)) := by ext s; ring
      rw [heq, intervalIntegral.integral_const_mul (μ := volume), integral_sub_mul_pow_two_mul]
    have hrec := ballDiff_duhamel_le hα hsol₁ hsol₂ hM h₁ h₂ n ht
    have hC_pos : 0 < C := uniquenessLipConst_pos d ℓ α lam M
    have hn1_ne : (n + 1 : ℝ) ≠ 0 := by positivity
    have hfac_n : ((n + 1).factorial : ℝ) = (n + 1 : ℝ) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac_k : ((2 * (k + 1)).factorial : ℝ) =
        ((2 * k).factorial : ℝ) * (((2 * k + 1 : ℕ) : ℝ) * ((2 * k + 2 : ℕ) : ℝ)) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    calc ballDiff d ℓ ψ₁ ψ₂ n t
        ≤ C * ((n + 1 : ℝ) ^ 2) *
            ∫ s in (0 : ℝ)..t, (t - s) * ballDiff d ℓ ψ₁ ψ₂ (n + 1) s := hrec
      _ ≤ C * ((n + 1 : ℝ) ^ 2) *
            (K * (t ^ (2 * k + 2) / (((2 * k + 1 : ℕ) : ℝ) * ((2 * k + 2 : ℕ) : ℝ)))) := by
          gcongr; exact hmono.trans_eq hsimp_int
      _ = (C ^ (k + 1) * t ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ)) *
            ((((n + (k + 1)).factorial : ℝ) / (n.factorial : ℝ)) ^ 2) *
            (2 * M * Real.sqrt (1 + (d : ℝ) * (((n + (k + 1)) * (2 * ℓ) : ℕ) : ℝ) ^ 2)) := by
          dsimp [K, B]
          rw [hfac_k, hfac_n, show 2 * (k + 1) = 2 * k + 2 by omega, pow_succ]
          have hfac2k_ne : ((2 * k).factorial : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hfacn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have h2k1_ne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
          have h2k2_ne : ((2 * k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
          field_simp [hfac2k_ne, hfacn_ne, hn1_ne, h2k1_ne, h2k2_ne]
          ring

/-- Elementary factorial-binomial bound `((n + k)! / n!)^2 / (2k)! ≤ 4^n (2k + 1)`. -/
theorem factorial_sq_div_two_mul_factorial_le (n k : ℕ) :
    (((n + k).factorial : ℝ) / (n.factorial : ℝ)) ^ 2 / ((2 * k).factorial : ℝ) ≤
      (4 : ℝ) ^ n * ((2 * k + 1 : ℕ) : ℝ) := by
  have hcho_nk : Nat.choose (n + k) n ≤ 2 ^ (n + k) :=
    (Finset.single_le_sum (f := fun i ↦ Nat.choose (n + k) i) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))).trans_eq (Nat.sum_range_choose (n + k))
  have hcho_mid : 2 ^ (2 * k) ≤ (2 * k + 1) * Nat.choose (2 * k) k := by
    have hsum := (Nat.sum_range_choose (2 * k)).symm
    have hle : ∑ i ∈ Finset.range (2 * k + 1), Nat.choose (2 * k) i ≤
        ∑ _i ∈ Finset.range (2 * k + 1), Nat.choose (2 * k) k := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simpa [Nat.mul_div_cancel_left k (by omega : 0 < 2)] using Nat.choose_le_middle i (2 * k)
    simpa [Finset.sum_const, Finset.card_range] using hsum.le.trans hle
  have hfac_nk : Nat.choose (n + k) n * n.factorial * k.factorial = (n + k).factorial := by
    simpa [Nat.add_sub_cancel_left] using
      Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ n + k)
  have hfac_2k : Nat.choose (2 * k) k * k.factorial * k.factorial = (2 * k).factorial := by
    simpa [show 2 * k - k = k by omega] using
      Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 2 * k)
  have h1 : (n + k).factorial ≤ 2 ^ (n + k) * n.factorial * k.factorial := by
    rw [← hfac_nk]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcho_nk)
  have h2 : (n + k).factorial ^ 2 ≤ (2 ^ (n + k)) ^ 2 * n.factorial ^ 2 * k.factorial ^ 2 := by
    calc (n + k).factorial ^ 2
        ≤ (2 ^ (n + k) * n.factorial * k.factorial) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = (2 ^ (n + k)) ^ 2 * n.factorial ^ 2 * k.factorial ^ 2 := by ring
  have h3 : (2 ^ (n + k)) ^ 2 = 4 ^ n * 2 ^ (2 * k) := by
    rw [pow_add, mul_pow, ← pow_mul, ← pow_mul, mul_comm n 2, mul_comm k 2, pow_mul]
    norm_num
  have h4 : 2 ^ (2 * k) * k.factorial ^ 2 ≤ (2 * k + 1) * (2 * k).factorial := by
    calc 2 ^ (2 * k) * k.factorial ^ 2
        ≤ (2 * k + 1) * Nat.choose (2 * k) k * k.factorial ^ 2 := Nat.mul_le_mul_right _ hcho_mid
      _ = (2 * k + 1) * (Nat.choose (2 * k) k * k.factorial * k.factorial) := by ring
      _ = (2 * k + 1) * (2 * k).factorial := by rw [hfac_2k]
  have hnat_bound : (n + k).factorial ^ 2 * k.factorial ^ 2 ≤
      4 ^ n * (2 * k + 1) * (2 * k).factorial * n.factorial ^ 2 * k.factorial ^ 2 := by
    calc (n + k).factorial ^ 2 * k.factorial ^ 2
        ≤ ((2 ^ (n + k)) ^ 2 * n.factorial ^ 2 * k.factorial ^ 2) * k.factorial ^ 2 :=
          Nat.mul_le_mul_right _ h2
      _ = 4 ^ n * (2 ^ (2 * k) * k.factorial ^ 2) * n.factorial ^ 2 * k.factorial ^ 2 := by
          rw [h3]; ring
      _ ≤ 4 ^ n * ((2 * k + 1) * (2 * k).factorial) * n.factorial ^ 2 * k.factorial ^ 2 := by
          gcongr
      _ = 4 ^ n * (2 * k + 1) * (2 * k).factorial * n.factorial ^ 2 * k.factorial ^ 2 := by ring
  have hreal : ((n + k).factorial : ℝ) ^ 2 ≤
      (4 : ℝ) ^ n * ((2 * k + 1 : ℕ) : ℝ) * ((2 * k).factorial : ℝ) * (n.factorial : ℝ) ^ 2 := by
    exact_mod_cast Nat.le_of_mul_le_mul_right hnat_bound (pow_pos (Nat.factorial_pos k) 2)
  have hfacn_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hfac2k_pos : (0 : ℝ) < ((2 * k).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (2 * k))
  rw [div_pow, div_div, div_le_iff₀ (mul_pos (pow_pos hfacn_pos 2) hfac2k_pos)]
  exact hreal.trans_eq (by ring)

private lemma uniqueness_local {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα : HasInteractionRange ℓ α) (hℓ : 0 < ℓ) {lam : ℝ} {ψ₀ : (Fin d → ℤ) → ℂ}
    {ψ₁ ψ₂ : ℝ → (Fin d → ℤ) → ℂ}
    (hsol₁ : IsSolution α lam ψ₀ ψ₁) (hsol₂ : IsSolution α lam ψ₀ ψ₂)
    {M T : ℝ} (hM : 0 ≤ M)
    (h₁ : ∀ s ∈ Icc 0 T, ∀ z : Fin d → ℤ, ‖ψ₁ s z‖ * powerLawWeight d (1 / 2) z ≤ M)
    (h₂ : ∀ s ∈ Icc 0 T, ∀ z : Fin d → ℤ, ‖ψ₂ s z‖ * powerLawWeight d (1 / 2) z ≤ M)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    (ht_bar : t ≤ Real.sqrt (1 / (2 * uniquenessLipConst d ℓ α lam M))) :
    ψ₁ t = ψ₂ t := by
  ext x
  set C : ℝ := uniquenessLipConst d ℓ α lam M
  have hC_pos : 0 < C := uniquenessLipConst_pos d ℓ α lam M
  have ht_sq : C * t ^ 2 ≤ 1 / 2 := by
    have hsq := pow_le_pow_left₀ ht0 ht_bar 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    calc C * t ^ 2 ≤ C * (1 / (2 * C)) := mul_le_mul_of_nonneg_left hsq hC_pos.le
      _ = 1 / 2 := by field_simp [hC_pos.ne']
  set n : ℕ := latticeInfNorm x
  have hx_mem : x ∈ latticeBall d 0 (n * (2 * ℓ)) := by
    rw [mem_latticeBall_iff, zero_sub, latticeInfNorm_neg]
    exact Nat.le_mul_of_pos_right n (by omega)
  set K₁ : ℝ := 1 + 2 * Real.sqrt d * (ℓ : ℝ) * (n : ℝ)
  set K₂ : ℝ := 2 * Real.sqrt d * (ℓ : ℝ)
  let U : ℕ → ℝ := fun k ↦
    (4 : ℝ) ^ n * (2 * M) *
      ((2 * K₂) * (k : ℝ) ^ 2 + (2 * K₁ + K₂) * (k : ℝ) + K₁) * (1 / 2 : ℝ) ^ k
  have hU_le : ∀ k : ℕ, ballDiff d ℓ ψ₁ ψ₂ n t ≤ U k := by
    intro k
    have hit := ballDiff_iterated_le hα hsol₁ hsol₂ hM h₁ h₂ k n ⟨ht0, htT⟩
    have hcomb := factorial_sq_div_two_mul_factorial_le n k
    have hpow_le : C ^ k * t ^ (2 * k) ≤ (1 / 2 : ℝ) ^ k := by
      rw [show C ^ k * t ^ (2 * k) = (C * t ^ 2) ^ k by rw [mul_pow, ← pow_mul]]
      exact pow_le_pow_left₀ (mul_nonneg hC_pos.le (sq_nonneg t)) ht_sq k
    have hsqrt_le : Real.sqrt (1 + (d : ℝ) * (((n + k) * (2 * ℓ) : ℕ) : ℝ) ^ 2) ≤
        K₁ + K₂ * (k : ℝ) := by
      set u : ℝ := Real.sqrt d * (((n + k) * (2 * ℓ) : ℕ) : ℝ)
      have hu_sq : u ^ 2 = (d : ℝ) * (((n + k) * (2 * ℓ) : ℕ) : ℝ) ^ 2 := by
        dsimp [u]; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      have h1u : 1 + (d : ℝ) * (((n + k) * (2 * ℓ) : ℕ) : ℝ) ^ 2 ≤ (1 + u) ^ 2 := by
        rw [← hu_sq]; nlinarith [show 0 ≤ u by positivity]
      calc Real.sqrt (1 + (d : ℝ) * (((n + k) * (2 * ℓ) : ℕ) : ℝ) ^ 2)
          ≤ Real.sqrt ((1 + u) ^ 2) := Real.sqrt_le_sqrt h1u
        _ = 1 + u := Real.sqrt_sq (by positivity)
        _ = K₁ + K₂ * (k : ℝ) := by dsimp [u, K₁, K₂]; push_cast; ring
    have hrew : (C ^ k * t ^ (2 * k) / ((2 * k).factorial : ℝ)) *
          ((((n + k).factorial : ℝ) / (n.factorial : ℝ)) ^ 2) *
          (2 * M * Real.sqrt (1 + (d : ℝ) * (((n + k) * (2 * ℓ) : ℕ) : ℝ) ^ 2)) =
        (C ^ k * t ^ (2 * k)) *
          ((((n + k).factorial : ℝ) / (n.factorial : ℝ)) ^ 2 / ((2 * k).factorial : ℝ)) *
          (2 * M * Real.sqrt (1 + (d : ℝ) * (((n + k) * (2 * ℓ) : ℕ) : ℝ) ^ 2)) := by ring
    have hK_nn : 0 ≤ K₁ + K₂ * (k : ℝ) := by positivity
    calc ballDiff d ℓ ψ₁ ψ₂ n t
        ≤ (C ^ k * t ^ (2 * k)) *
            ((((n + k).factorial : ℝ) / (n.factorial : ℝ)) ^ 2 / ((2 * k).factorial : ℝ)) *
            (2 * M * Real.sqrt (1 + (d : ℝ) * (((n + k) * (2 * ℓ) : ℕ) : ℝ) ^ 2)) :=
          hit.trans_eq hrew
      _ ≤ (1 / 2 : ℝ) ^ k * ((4 : ℝ) ^ n * ((2 * k + 1 : ℕ) : ℝ)) *
            (2 * M * (K₁ + K₂ * (k : ℝ))) := by gcongr
      _ = U k := by dsimp [U]; push_cast; ring
  have hU_tendsto : Tendsto U atTop (𝓝 0) := by
    have h0 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 0 (r := (1 / 2 : ℝ)) (by norm_num)
    have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 (r := (1 / 2 : ℝ)) (by norm_num)
    have h2 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (r := (1 / 2 : ℝ)) (by norm_num)
    have hcomb : Tendsto (fun k : ℕ ↦
        ((4 : ℝ) ^ n * (2 * M) * (2 * K₂)) * ((k : ℝ) ^ 2 * (1 / 2 : ℝ) ^ k) +
        ((4 : ℝ) ^ n * (2 * M) * (2 * K₁ + K₂)) * ((k : ℝ) ^ 1 * (1 / 2 : ℝ) ^ k) +
        ((4 : ℝ) ^ n * (2 * M) * K₁) * ((k : ℝ) ^ 0 * (1 / 2 : ℝ) ^ k)) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using
        (((h2.const_mul _).add (h1.const_mul _)).add (h0.const_mul _))
    exact hcomb.congr fun k ↦ by dsimp [U]; ring
  have hbd_zero :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hU_tendsto (Eventually.of_forall hU_le)
  exact sub_eq_zero.mp
    (norm_le_zero_iff.mp ((norm_sub_le_ballDiff ψ₁ ψ₂ n t hx_mem).trans hbd_zero))

private lemma isSolution_shift {d : ℕ} {α : (Fin d → ℤ) → ℝ} {lam : ℝ}
    {ψ₀ : (Fin d → ℤ) → ℂ} {ψ : ℝ → (Fin d → ℤ) → ℂ}
    (hsol : IsSolution α lam ψ₀ ψ) {s₀ : ℝ} (hs₀ : 0 ≤ s₀) :
    IsSolution α lam (ψ s₀) (fun τ ↦ ψ (s₀ + τ)) := by
  rcases (isSolution_iff α lam ψ₀ ψ).mp hsol with ⟨_, hc1, hd⟩
  rw [isSolution_iff]
  have hmaps : MapsTo (fun τ : ℝ ↦ s₀ + τ) (Ici 0) (Ici 0) := fun τ hτ ↦ add_nonneg hs₀ hτ
  refine ⟨fun x ↦ by simp, fun x ↦ ?_, fun x τ hτ ↦ ?_⟩
  · exact (hc1 x).comp (contDiff_const.add contDiff_id).contDiffOn hmaps
  · have htrans : HasDerivWithinAt (fun u : ℝ ↦ s₀ + u) 1 (Ici 0) τ := by
      simpa using ((hasDerivAt_id τ).const_add s₀).hasDerivWithinAt
    have hcomp := ((hd x (s₀ + τ) (hmaps hτ)).hasFDerivWithinAt.comp τ
      htrans.hasFDerivWithinAt hmaps).hasDerivWithinAt
    simpa [Function.comp_def] using hcomp

/-- Uniqueness on `[0, T]` for infinite-lattice DNLS solutions with initial datum in `X_{1/2}`
satisfying an a priori `X_{1/2}` norm bound on `[0, T]`. -/
theorem uniqueness_of_solutions {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα : HasInteractionRange ℓ α) {lam : ℝ} {ψ₀ : (Fin d → ℤ) → ℂ}
    {ψ₁ ψ₂ : ℝ → (Fin d → ℤ) → ℂ} (hψ₀ : ψ₀ ∈ powerLawSpace d (1 / 2))
    (hsol₁ : IsSolution α lam ψ₀ ψ₁) (hsol₂ : IsSolution α lam ψ₀ ψ₂) {T : ℝ}
    (hbdd : ∃ M : ℝ, ∀ t ∈ Icc 0 T,
      (ψ₁ t ∈ powerLawSpace d (1 / 2) ∧ powerLawNorm d (1 / 2) (ψ₁ t) ≤ M) ∧
      (ψ₂ t ∈ powerLawSpace d (1 / 2) ∧ powerLawNorm d (1 / 2) (ψ₂ t) ≤ M)) :
    ∀ t ∈ Icc 0 T, ψ₁ t = ψ₂ t := by
  by_cases hT : 0 ≤ T
  · rcases hbdd with ⟨M, hM⟩
    have hM_nn : 0 ≤ M := by
      have hψ₀_w : ψ₀ ∈ weightedSpace (powerLawWeight d (1 / 2)) := by simpa using hψ₀
      have hw := weightedNorm_nonneg (fun u ↦ (powerLawWeight_pos d (1 / 2) u).le) hψ₀_w
      have h0_eq : ψ₁ 0 = ψ₀ := funext ((isSolution_iff α lam ψ₀ ψ₁).mp hsol₁).1
      have h0_le := (hM 0 ⟨le_rfl, hT⟩).1.2
      rw [h0_eq, powerLawNorm_def] at h0_le
      exact hw.trans h0_le
    have hpt₁ : ∀ s ∈ Icc 0 T, ∀ z : Fin d → ℤ, ‖ψ₁ s z‖ * powerLawWeight d (1 / 2) z ≤ M := by
      intro s hs z
      have hmem : ψ₁ s ∈ weightedSpace (powerLawWeight d (1 / 2)) := by simpa using (hM s hs).1.1
      exact (mul_weight_le_weightedNorm hmem z).trans
        (by rw [← powerLawNorm_def]; exact (hM s hs).1.2)
    have hpt₂ : ∀ s ∈ Icc 0 T, ∀ z : Fin d → ℤ, ‖ψ₂ s z‖ * powerLawWeight d (1 / 2) z ≤ M := by
      intro s hs z
      have hmem : ψ₂ s ∈ weightedSpace (powerLawWeight d (1 / 2)) := by simpa using (hM s hs).2.1
      exact (mul_weight_le_weightedNorm hmem z).trans
        (by rw [← powerLawNorm_def]; exact (hM s hs).2.2)
    let ℓ' : ℕ := max ℓ 1
    have hℓ' : 0 < ℓ' := lt_of_lt_of_le Nat.zero_lt_one (le_max_right ℓ 1)
    have hα' : HasInteractionRange ℓ' α := hα.mono (le_max_left ℓ 1)
    let T_bar : ℝ := Real.sqrt (1 / (2 * uniquenessLipConst d ℓ' α lam M))
    have hT_bar : 0 < T_bar :=
      Real.sqrt_pos.mpr
        (div_pos zero_lt_one (mul_pos two_pos (uniquenessLipConst_pos d ℓ' α lam M)))
    have hstep : ∀ m : ℕ, ∀ t ∈ Icc 0 T, t ≤ (m : ℝ) * T_bar → ψ₁ t = ψ₂ t := by
      intro m
      induction m with
      | zero =>
        intro t ht hle
        simp only [Nat.cast_zero, zero_mul] at hle
        have ht0 : t = 0 := le_antisymm hle ht.1
        subst ht0
        ext x
        rw [((isSolution_iff α lam ψ₀ ψ₁).mp hsol₁).1 x,
          ((isSolution_iff α lam ψ₀ ψ₂).mp hsol₂).1 x]
      | succ m ih =>
        intro t ht hle
        by_cases hm : t ≤ (m : ℝ) * T_bar
        · exact ih t ht hm
        · have hm_lt : (m : ℝ) * T_bar < t := lt_of_not_ge hm
          set s₀ : ℝ := (m : ℝ) * T_bar
          have hs₀_nn : 0 ≤ s₀ := mul_nonneg (Nat.cast_nonneg m) hT_bar.le
          have hs₀_eq : ψ₁ s₀ = ψ₂ s₀ := ih s₀ ⟨hs₀_nn, hm_lt.le.trans ht.2⟩ le_rfl
          have hsh₁ := isSolution_shift hsol₁ hs₀_nn
          have hsh₂ : IsSolution α lam (ψ₁ s₀) (fun τ ↦ ψ₂ (s₀ + τ)) := by
            rw [hs₀_eq]; exact isSolution_shift hsol₂ hs₀_nn
          have hsh₁_bd : ∀ τ ∈ Icc 0 (T - s₀), ∀ z : Fin d → ℤ,
              ‖ψ₁ (s₀ + τ) z‖ * powerLawWeight d (1 / 2) z ≤ M :=
            fun τ hτ z ↦ hpt₁ (s₀ + τ) ⟨add_nonneg hs₀_nn hτ.1, by linarith [hτ.2]⟩ z
          have hsh₂_bd : ∀ τ ∈ Icc 0 (T - s₀), ∀ z : Fin d → ℤ,
              ‖ψ₂ (s₀ + τ) z‖ * powerLawWeight d (1 / 2) z ≤ M :=
            fun τ hτ z ↦ hpt₂ (s₀ + τ) ⟨add_nonneg hs₀_nn hτ.1, by linarith [hτ.2]⟩ z
          have hτ_bar : t - s₀ ≤ T_bar := by
            dsimp [s₀]
            have : ((m + 1 : ℕ) : ℝ) * T_bar = (m : ℝ) * T_bar + T_bar := by push_cast; ring
            linarith
          have hloc := uniqueness_local hα' hℓ' hsh₁ hsh₂ hM_nn hsh₁_bd hsh₂_bd
            (sub_nonneg.mpr hm_lt.le) (sub_le_sub_right ht.2 s₀) hτ_bar
          simpa [add_sub_cancel] using hloc
    intro t ht
    obtain ⟨m : ℕ, hm⟩ := exists_nat_ge (t / T_bar)
    exact hstep m t ht ((div_le_iff₀ hT_bar).mp hm)
  · intro t ht; exfalso; linarith [ht.1, ht.2]

/-- Uniqueness on `[0, T]` for infinite-lattice DNLS solutions with initial datum in `X_{1/2}`
that are locally bounded in `U_q` on `[0, T]` for some `q ∈ (0, 1 / (4ℓ))`. -/
theorem uniqueness_of_expBounded_solutions {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_even : Function.Even α) (hα_range : HasInteractionRange ℓ α) (hℓ : 0 < ℓ)
    {lam : ℝ} {ψ₀ : (Fin d → ℤ) → ℂ} {ψ₁ ψ₂ : ℝ → (Fin d → ℤ) → ℂ}
    (hψ₀ : ψ₀ ∈ powerLawSpace d (1 / 2))
    (hsol₁ : IsSolution α lam ψ₀ ψ₁) (hsol₂ : IsSolution α lam ψ₀ ψ₂)
    {q T : ℝ} (hq : q ∈ Ioo 0 (1 / (4 * (ℓ : ℝ))))
    (hbdd₁ : ∃ M₁ : ℝ, ∀ t ∈ Icc 0 T, ψ₁ t ∈ expSpace d q ∧ expNorm d q (ψ₁ t) ≤ M₁)
    (hbdd₂ : ∃ M₂ : ℝ, ∀ t ∈ Icc 0 T, ψ₂ t ∈ expSpace d q ∧ expNorm d q (ψ₂ t) ≤ M₂) :
    ∀ t ∈ Icc 0 T, ψ₁ t = ψ₂ t := by
  by_cases hT : 0 ≤ T
  · let ε : ℝ := q + 1 / (4 * (ℓ : ℝ))
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
    have hε_nn : 0 ≤ ε := by
      dsimp [ε]; linarith [hq.1, div_pos one_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hℓ_pos)]
    let M : ℝ := powerLawPropConstInf d ℓ q (1 / 2) *
      Real.exp (localGrowthRate d ℓ α ε * T) * powerLawNorm d (1 / 2) ψ₀
    refine uniqueness_of_solutions hα_range hψ₀ hsol₁ hsol₂ ⟨M, fun t ht ↦ ?_⟩
    have hexp_le : Real.exp (localGrowthRate d ℓ α ε * t) ≤
        Real.exp (localGrowthRate d ℓ α ε * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (localGrowthRate_nonneg hε_nn))
    have hnorm_nn : 0 ≤ powerLawNorm d (1 / 2) ψ₀ := by
      rw [powerLawNorm_def]
      exact weightedNorm_nonneg (fun u ↦ (powerLawWeight_pos d (1 / 2) u).le) (by simpa using hψ₀)
    have hp₁ := powerLawNorm_of_isSolution_expBounded hα_even hα_range hℓ hsol₁ hq hT hbdd₁ hψ₀ ht
    have hp₂ := powerLawNorm_of_isSolution_expBounded hα_even hα_range hℓ hsol₂ hq hT hbdd₂ hψ₀ ht
    have hmul : powerLawPropConstInf d ℓ q (1 / 2) *
        Real.exp (localGrowthRate d ℓ α ε * t) * powerLawNorm d (1 / 2) ψ₀ ≤ M := by
      dsimp [M, ε]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp_le (powerLawPropConstInf_nonneg d ℓ q (1 / 2))) hnorm_nn
    exact ⟨⟨hp₁.1, hp₁.2.trans hmul⟩, ⟨hp₂.1, hp₂.2.trans hmul⟩⟩
  · intro t ht; exfalso; linarith [ht.1, ht.2]

/-- Global uniqueness on `[0, ∞)` for infinite-lattice DNLS solutions with initial datum in
`X_{1/2}` that are locally bounded in `X_{1/2}` on every compact horizon `[0, T]`. -/
theorem uniqueness_of_solutions_global {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα : HasInteractionRange ℓ α) {lam : ℝ} {ψ₀ : (Fin d → ℤ) → ℂ}
    {ψ₁ ψ₂ : ℝ → (Fin d → ℤ) → ℂ} (hψ₀ : ψ₀ ∈ powerLawSpace d (1 / 2))
    (hsol₁ : IsSolution α lam ψ₀ ψ₁) (hsol₂ : IsSolution α lam ψ₀ ψ₂)
    (hbdd : ∀ T : ℝ, 0 ≤ T → ∃ M : ℝ, ∀ t ∈ Icc 0 T,
      (ψ₁ t ∈ powerLawSpace d (1 / 2) ∧ powerLawNorm d (1 / 2) (ψ₁ t) ≤ M) ∧
      (ψ₂ t ∈ powerLawSpace d (1 / 2) ∧ powerLawNorm d (1 / 2) (ψ₂ t) ≤ M)) :
    ∀ t ∈ Ici (0 : ℝ), ψ₁ t = ψ₂ t :=
  fun t ht ↦ uniqueness_of_solutions hα hψ₀ hsol₁ hsol₂ (hbdd t ht) t ⟨ht, le_rfl⟩

/-- Global uniqueness on `[0, ∞)` for infinite-lattice DNLS solutions with initial datum in
`X_{1/2}` that are locally bounded in `U_q` (`q ∈ (0, 1 / (4ℓ))`) on every `[0, T]`. -/
theorem uniqueness_of_expBounded_solutions_global {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_even : Function.Even α) (hα_range : HasInteractionRange ℓ α) (hℓ : 0 < ℓ)
    {lam : ℝ} {ψ₀ : (Fin d → ℤ) → ℂ} {ψ₁ ψ₂ : ℝ → (Fin d → ℤ) → ℂ}
    (hψ₀ : ψ₀ ∈ powerLawSpace d (1 / 2))
    (hsol₁ : IsSolution α lam ψ₀ ψ₁) (hsol₂ : IsSolution α lam ψ₀ ψ₂)
    {q : ℝ} (hq : q ∈ Ioo 0 (1 / (4 * (ℓ : ℝ))))
    (hbdd₁ : ∀ T : ℝ, 0 ≤ T →
      ∃ M₁ : ℝ, ∀ t ∈ Icc 0 T, ψ₁ t ∈ expSpace d q ∧ expNorm d q (ψ₁ t) ≤ M₁)
    (hbdd₂ : ∀ T : ℝ, 0 ≤ T →
      ∃ M₂ : ℝ, ∀ t ∈ Icc 0 T, ψ₂ t ∈ expSpace d q ∧ expNorm d q (ψ₂ t) ≤ M₂) :
    ∀ t ∈ Ici (0 : ℝ), ψ₁ t = ψ₂ t :=
  fun t ht ↦ uniqueness_of_expBounded_solutions hα_even hα_range hℓ hψ₀ hsol₁ hsol₂ hq
    (hbdd₁ t ht) (hbdd₂ t ht) t ⟨ht, le_rfl⟩

/-! ### Counterexample without spatial growth bound and non-vacuity -/

/-- Recursive smooth time profiles `φ_n : ℝ → ℂ` generating a nontrivial solution to the 1D
nearest-neighbor DNLS from zero initial data. -/
noncomputable def counterexampleProfile (lam : ℝ) : ℕ → ℝ → ℂ
  | 0 => fun t ↦ (expNegInvGlue t : ℂ)
  | 1 => fun t ↦
    let f := counterexampleProfile lam 0
    f t + (lam : ℂ) * (‖f t‖ ^ 2 : ℝ) * f t - I * deriv f t
  | n + 2 => fun t ↦
    let f := counterexampleProfile lam (n + 1)
    2 * f t - counterexampleProfile lam n t +
      2 * (lam : ℂ) * (‖f t‖ ^ 2 : ℝ) * f t - 2 * I * deriv f t

private lemma counterexampleProfile_zero (lam : ℝ) (t : ℝ) :
    counterexampleProfile lam 0 t = (expNegInvGlue t : ℂ) := by rfl

theorem counterexampleProfile_one (lam : ℝ) (t : ℝ) :
    counterexampleProfile lam 1 t =
      counterexampleProfile lam 0 t +
        (lam : ℂ) * (‖counterexampleProfile lam 0 t‖ ^ 2 : ℝ) * counterexampleProfile lam 0 t -
        I * deriv (counterexampleProfile lam 0) t := by rfl

theorem counterexampleProfile_add_two (lam : ℝ) (n : ℕ) (t : ℝ) :
    counterexampleProfile lam (n + 2) t =
      2 * counterexampleProfile lam (n + 1) t - counterexampleProfile lam n t +
        2 * (lam : ℂ) * (‖counterexampleProfile lam (n + 1) t‖ ^ 2 : ℝ) *
          counterexampleProfile lam (n + 1) t -
        2 * I * deriv (counterexampleProfile lam (n + 1)) t := by rfl

/-- Symmetric 1D lattice field `ψ(t, x) = φ_{|x|}(t)` solving the DNLS with `ψ₀ = 0`. -/
noncomputable def counterexampleField (lam : ℝ) (t : ℝ) (x : Fin 1 → ℤ) : ℂ :=
  counterexampleProfile lam (x 0).natAbs t

theorem counterexampleField_def (lam : ℝ) :
    counterexampleField lam = fun t x ↦ counterexampleProfile lam (x 0).natAbs t := by rfl

@[simp]
theorem counterexampleField_apply (lam : ℝ) (t : ℝ) (x : Fin 1 → ℤ) :
    counterexampleField lam t x = counterexampleProfile lam (x 0).natAbs t := by rfl

private lemma contDiff_complex_norm_sq_mul {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ ((‖f t‖ ^ 2 : ℝ) : ℂ) * f t) := by
  have heq : (fun t : ℝ ↦ ((‖f t‖ ^ 2 : ℝ) : ℂ) * f t) = fun t ↦ (f t * conj (f t)) * f t := by
    ext t; rw [Complex.mul_conj']; push_cast; rfl
  rw [heq]
  exact (hf.mul (Complex.conjCLE.contDiff.comp hf)).mul hf

private lemma deriv_eq_zero_of_nonpos {f : ℝ → ℂ} (hf_cd : ContDiff ℝ ∞ f)
    (hf_zero : ∀ t ≤ 0, f t = 0) {t : ℝ} (ht : t ≤ 0) :
    deriv f t = 0 := by
  have hdiff : Differentiable ℝ f := (contDiff_infty_iff_deriv.mp hf_cd).1
  have hd1 : HasDerivWithinAt f (deriv f t) (Iic 0) t := (hdiff t).hasDerivAt.hasDerivWithinAt
  have hd2 : HasDerivWithinAt f 0 (Iic 0) t :=
    (hasDerivWithinAt_const t (Iic 0) (0 : ℂ)).congr (fun s hs ↦ hf_zero s hs) (hf_zero t ht)
  exact (hd1.derivWithin (uniqueDiffOn_Iic (0 : ℝ) t ht)).symm.trans
    (hd2.derivWithin (uniqueDiffOn_Iic (0 : ℝ) t ht))

private lemma counterexampleProfile_contDiff_and_zero (lam : ℝ) (n : ℕ) :
    (ContDiff ℝ ∞ (counterexampleProfile lam n) ∧
      ∀ t ≤ 0, counterexampleProfile lam n t = 0) ∧
    (ContDiff ℝ ∞ (counterexampleProfile lam (n + 1)) ∧
      ∀ t ≤ 0, counterexampleProfile lam (n + 1) t = 0) := by
  induction n with
  | zero =>
    have h0_cd : ContDiff ℝ ∞ (counterexampleProfile lam 0) := by
      change ContDiff ℝ ∞ (fun t ↦ Complex.ofRealCLM (expNegInvGlue t))
      exact Complex.ofRealCLM.contDiff.comp (expNegInvGlue.contDiff (n := (⊤ : ℕ∞)))
    have h0_zero : ∀ t ≤ 0, counterexampleProfile lam 0 t = 0 := fun t ht ↦ by
      rw [counterexampleProfile_zero, expNegInvGlue.zero_of_nonpos ht, Complex.ofReal_zero]
    have h1_cd : ContDiff ℝ ∞ (counterexampleProfile lam 1) := by
      have heq : counterexampleProfile lam 1 = fun t ↦
          counterexampleProfile lam 0 t +
            (lam : ℂ) * (((‖counterexampleProfile lam 0 t‖ ^ 2 : ℝ) : ℂ) *
              counterexampleProfile lam 0 t) -
            I * deriv (counterexampleProfile lam 0) t := by
        ext t; rw [counterexampleProfile_one]; ring
      rw [heq]
      exact (h0_cd.add (contDiff_const.mul (contDiff_complex_norm_sq_mul h0_cd))).sub
        (contDiff_const.mul (contDiff_infty_iff_deriv.mp h0_cd).2)
    have h1_zero : ∀ t ≤ 0, counterexampleProfile lam 1 t = 0 := fun t ht ↦ by
      rw [counterexampleProfile_one, h0_zero t ht, deriv_eq_zero_of_nonpos h0_cd h0_zero ht]
      simp
    exact ⟨⟨h0_cd, h0_zero⟩, ⟨h1_cd, h1_zero⟩⟩
  | succ n ih =>
    rcases ih with ⟨⟨hcd_n, hz_n⟩, ⟨hcd_n1, hz_n1⟩⟩
    have h2_cd : ContDiff ℝ ∞ (counterexampleProfile lam (n + 2)) := by
      have heq : counterexampleProfile lam (n + 2) = fun t ↦
          2 * counterexampleProfile lam (n + 1) t - counterexampleProfile lam n t +
            (2 * (lam : ℂ)) * (((‖counterexampleProfile lam (n + 1) t‖ ^ 2 : ℝ) : ℂ) *
              counterexampleProfile lam (n + 1) t) -
            (2 * I) * deriv (counterexampleProfile lam (n + 1)) t := by
        ext t; rw [counterexampleProfile_add_two]; ring
      rw [heq]
      exact (((contDiff_const.mul hcd_n1).sub hcd_n).add
        (contDiff_const.mul (contDiff_complex_norm_sq_mul hcd_n1))).sub
        (contDiff_const.mul (contDiff_infty_iff_deriv.mp hcd_n1).2)
    have h2_zero : ∀ t ≤ 0, counterexampleProfile lam (n + 2) t = 0 := fun t ht ↦ by
      rw [counterexampleProfile_add_two, hz_n t ht, hz_n1 t ht,
        deriv_eq_zero_of_nonpos hcd_n1 hz_n1 ht]
      simp
    exact ⟨⟨hcd_n1, hz_n1⟩, ⟨h2_cd, h2_zero⟩⟩

private lemma dnlsRHS_standardDiscreteLaplacian_one (lam : ℝ) (φ : (Fin 1 → ℤ) → ℂ)
    (x : Fin 1 → ℤ) :
    dnlsRHS (standardDiscreteLaplacian 1) lam φ x =
      φ x - (1 / 2 : ℂ) * φ (fun _ ↦ x 0 - 1) - (1 / 2 : ℂ) * φ (fun _ ↦ x 0 + 1) +
        (lam : ℂ) * (‖φ x‖ ^ 2 : ℝ) * φ x := by
  rw [dnlsRHS_eq_sum (hasInteractionRange_standardDiscreteLaplacian 1)]
  let xm : Fin 1 → ℤ := fun _ ↦ x 0 - 1
  let xp : Fin 1 → ℤ := fun _ ↦ x 0 + 1
  have hball : latticeBall 1 x 1 = {xm, x, xp} := by
    ext y
    rw [mem_latticeBall_iff, latticeInfNorm_le_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.forall_fin_one, Pi.sub_apply,
      funext_iff, xm, xp]
    omega
  have hmx : xm ∉ ({x, xp} : Finset (Fin 1 → ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, funext_iff, Fin.forall_fin_one, xm, xp]
    omega
  have hxp : x ∉ ({xp} : Finset (Fin 1 → ℤ)) := by
    simp only [Finset.mem_singleton, funext_iff, Fin.forall_fin_one, xp]
    omega
  have ha_x : standardDiscreteLaplacian 1 (x - x) = 1 := by simp [standardDiscreteLaplacian_zero]
  have ha_xm : standardDiscreteLaplacian 1 (x - xm) = -(1 / 2) := by
    have hn : latticeInfNorm (x - xm) = 1 := by rw [latticeInfNorm_def]; simp [xm]
    rw [standardDiscreteLaplacian_def, hn]; norm_num
  have ha_xp : standardDiscreteLaplacian 1 (x - xp) = -(1 / 2) := by
    have hn : latticeInfNorm (x - xp) = 1 := by rw [latticeInfNorm_def]; simp [xp]
    rw [standardDiscreteLaplacian_def, hn]; norm_num
  rw [hball, Finset.sum_insert hmx, Finset.sum_insert hxp, Finset.sum_singleton,
    ha_xm, ha_x, ha_xp]
  push_cast
  ring

/-- The symmetric profile field `counterexampleField lam` solves the 1D standard discrete
Laplacian DNLS with zero initial data. -/
theorem isSolution_counterexampleField (lam : ℝ) :
    IsSolution (standardDiscreteLaplacian 1) lam 0 (counterexampleField lam) := by
  rw [isSolution_iff]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x t _ ↦ ?_⟩
  · simp [(counterexampleProfile_contDiff_and_zero lam (x 0).natAbs).1.2 0 le_rfl]
  · exact ((counterexampleProfile_contDiff_and_zero lam (x 0).natAbs).1.1.of_le
      (by simp)).contDiffOn
  · have hcd := (counterexampleProfile_contDiff_and_zero lam (x 0).natAbs).1.1
    have hdiff : Differentiable ℝ (counterexampleProfile lam (x 0).natAbs) :=
      (contDiff_infty_iff_deriv.mp hcd).1
    have hd := (hdiff t).hasDerivAt.hasDerivWithinAt (s := Ici 0)
    change HasDerivWithinAt (counterexampleProfile lam (x 0).natAbs) _ (Ici 0) t
    convert hd using 1
    rw [dnlsRHS_standardDiscreteLaplacian_one]
    simp only [counterexampleField_apply]
    have hII : I * I = (-1 : ℂ) := I_mul_I
    rcases Int.eq_nat_or_neg (x 0) with ⟨k, hk | hk⟩
    · cases k with
      | zero =>
        have h0 : (x 0).natAbs = 0 := by simp [hk]
        have hm : (x 0 - 1).natAbs = 1 := by simp [hk]
        have hp : (x 0 + 1).natAbs = 1 := by simp [hk]
        rw [h0, hm, hp, counterexampleProfile_one]
        calc -I * (counterexampleProfile lam 0 t -
                1 / 2 * (counterexampleProfile lam 0 t +
                  (lam : ℂ) * (‖counterexampleProfile lam 0 t‖ ^ 2 : ℝ) *
                    counterexampleProfile lam 0 t -
                  I * deriv (counterexampleProfile lam 0) t) -
                1 / 2 * (counterexampleProfile lam 0 t +
                  (lam : ℂ) * (‖counterexampleProfile lam 0 t‖ ^ 2 : ℝ) *
                    counterexampleProfile lam 0 t -
                  I * deriv (counterexampleProfile lam 0) t) +
                (lam : ℂ) * (‖counterexampleProfile lam 0 t‖ ^ 2 : ℝ) *
                  counterexampleProfile lam 0 t)
            = (-I * I) * deriv (counterexampleProfile lam 0) t := by ring
          _ = deriv (counterexampleProfile lam 0) t := by rw [neg_mul, hII, neg_neg, one_mul]
      | succ n =>
        have h0 : (x 0).natAbs = n + 1 := by rw [hk, Int.natAbs_natCast]
        have hm : (x 0 - 1).natAbs = n := by
          have : x 0 - 1 = (n : ℤ) := by omega
          rw [this, Int.natAbs_natCast]
        have hp : (x 0 + 1).natAbs = n + 2 := by
          have : x 0 + 1 = ((n + 2 : ℕ) : ℤ) := by omega
          rw [this, Int.natAbs_natCast]
        rw [h0, hm, hp, counterexampleProfile_add_two]
        calc -I * (counterexampleProfile lam (n + 1) t - 1 / 2 * counterexampleProfile lam n t -
                1 / 2 * (2 * counterexampleProfile lam (n + 1) t - counterexampleProfile lam n t +
                  2 * (lam : ℂ) * (‖counterexampleProfile lam (n + 1) t‖ ^ 2 : ℝ) *
                    counterexampleProfile lam (n + 1) t -
                  2 * I * deriv (counterexampleProfile lam (n + 1)) t) +
                (lam : ℂ) * (‖counterexampleProfile lam (n + 1) t‖ ^ 2 : ℝ) *
                  counterexampleProfile lam (n + 1) t)
            = (-I * I) * deriv (counterexampleProfile lam (n + 1)) t := by ring
          _ = deriv (counterexampleProfile lam (n + 1)) t := by rw [neg_mul, hII, neg_neg, one_mul]
    · cases k with
      | zero =>
        have hx0 : x 0 = 0 := by omega
        have h0 : (x 0).natAbs = 0 := by simp [hx0]
        have hm : (x 0 - 1).natAbs = 1 := by simp [hx0]
        have hp : (x 0 + 1).natAbs = 1 := by simp [hx0]
        rw [h0, hm, hp, counterexampleProfile_one]
        calc -I * (counterexampleProfile lam 0 t -
                1 / 2 * (counterexampleProfile lam 0 t +
                  (lam : ℂ) * (‖counterexampleProfile lam 0 t‖ ^ 2 : ℝ) *
                    counterexampleProfile lam 0 t -
                  I * deriv (counterexampleProfile lam 0) t) -
                1 / 2 * (counterexampleProfile lam 0 t +
                  (lam : ℂ) * (‖counterexampleProfile lam 0 t‖ ^ 2 : ℝ) *
                    counterexampleProfile lam 0 t -
                  I * deriv (counterexampleProfile lam 0) t) +
                (lam : ℂ) * (‖counterexampleProfile lam 0 t‖ ^ 2 : ℝ) *
                  counterexampleProfile lam 0 t)
            = (-I * I) * deriv (counterexampleProfile lam 0) t := by ring
          _ = deriv (counterexampleProfile lam 0) t := by rw [neg_mul, hII, neg_neg, one_mul]
      | succ n =>
        have h0 : (x 0).natAbs = n + 1 := by
          rw [hk, Int.natAbs_neg, Int.natAbs_natCast]
        have hm : (x 0 - 1).natAbs = n + 2 := by
          have : x 0 - 1 = -((n + 2 : ℕ) : ℤ) := by omega
          rw [this, Int.natAbs_neg, Int.natAbs_natCast]
        have hp : (x 0 + 1).natAbs = n := by
          have : x 0 + 1 = -(n : ℤ) := by omega
          rw [this, Int.natAbs_neg, Int.natAbs_natCast]
        rw [h0, hm, hp, counterexampleProfile_add_two]
        calc -I * (counterexampleProfile lam (n + 1) t -
                1 / 2 * (2 * counterexampleProfile lam (n + 1) t - counterexampleProfile lam n t +
                  2 * (lam : ℂ) * (‖counterexampleProfile lam (n + 1) t‖ ^ 2 : ℝ) *
                    counterexampleProfile lam (n + 1) t -
                  2 * I * deriv (counterexampleProfile lam (n + 1)) t) -
                1 / 2 * counterexampleProfile lam n t +
                (lam : ℂ) * (‖counterexampleProfile lam (n + 1) t‖ ^ 2 : ℝ) *
                  counterexampleProfile lam (n + 1) t)
            = (-I * I) * deriv (counterexampleProfile lam (n + 1)) t := by ring
          _ = deriv (counterexampleProfile lam (n + 1)) t := by rw [neg_mul, hII, neg_neg, one_mul]

private lemma isSolution_zero {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam : ℝ) :
    IsSolution α lam 0 (0 : ℝ → (Fin d → ℤ) → ℂ) := by
  rw [isSolution_iff]
  refine ⟨fun _ ↦ rfl, fun _ ↦ contDiffOn_const, fun x t _ ↦ ?_⟩
  have hrhs : dnlsRHS α lam (0 : (Fin d → ℤ) → ℂ) x = 0 := by rw [dnlsRHS_def]; simp
  change HasDerivWithinAt (fun _ ↦ (0 : ℂ)) (-I * dnlsRHS α lam (0 : (Fin d → ℤ) → ℂ) x) (Ici 0) t
  rw [hrhs, mul_zero]
  exact hasDerivWithinAt_const t (Ici 0) (0 : ℂ)

/-- Explicit Tychonoff-type counterexample for any `lam : ℝ` showing that `IsSolution` without
an a priori spatial growth bound fails uniqueness even from `ψ₀ = 0` and with the standard
discrete Laplacian. -/
theorem uniqueness_without_growth_counterexample (lam : ℝ) :
    ∃ ψ : ℝ → (Fin 1 → ℤ) → ℂ,
      Function.Even (standardDiscreteLaplacian 1) ∧
      HasInteractionRange 1 (standardDiscreteLaplacian 1) ∧
      IsSolution (standardDiscreteLaplacian 1) lam 0 ψ ∧
      IsSolution (standardDiscreteLaplacian 1) lam 0 0 ∧
      (∀ c : ℝ, (0 : (Fin 1 → ℤ) → ℂ) ∈ powerLawSpace 1 (1 / 2 - c)) ∧
      ∀ t : ℝ, 0 < t → ψ t 0 ≠ 0 := by
  refine ⟨counterexampleField lam, even_standardDiscreteLaplacian 1,
    hasInteractionRange_standardDiscreteLaplacian 1, isSolution_counterexampleField lam,
    isSolution_zero (standardDiscreteLaplacian 1) lam,
    fun c ↦ by simp, fun t ht ↦ ?_⟩
  simp only [counterexampleField_apply, Pi.zero_apply, Int.natAbs_zero]
  rw [counterexampleProfile_zero]
  exact Complex.ofReal_ne_zero.mpr (expNegInvGlue.pos_of_pos ht).ne'

/-- Literal disproof of the unguarded statement of Lemma 5.1 under all standing hypotheses
(`d ≥ 1`, `ℓ ≥ 1`, `Function.Even α`, `HasInteractionRange ℓ α`, `lam > 0`, `T > 0`,
`ψ₀ ∈ X_{1/2}`). -/
theorem not_uniqueness_without_growth_bound :
    ¬ (∀ (d ℓ : ℕ) [NeZero d], 0 < ℓ →
      ∀ (α : (Fin d → ℤ) → ℝ), Function.Even α → HasInteractionRange ℓ α →
      ∀ (lam T : ℝ), 0 < lam → 0 < T →
      ∀ (ψ₀ : (Fin d → ℤ) → ℂ), ψ₀ ∈ powerLawSpace d (1 / 2) →
      ∀ (ψ₁ ψ₂ : ℝ → (Fin d → ℤ) → ℂ),
        IsSolution α lam ψ₀ ψ₁ → IsSolution α lam ψ₀ ψ₂ →
        ∀ t ∈ Icc 0 T, ψ₁ t = ψ₂ t) := by
  intro h
  obtain ⟨ψ, heven, hrange, hsol, hsol0, hmem, hne⟩ := uniqueness_without_growth_counterexample 1
  have hmem_half : (0 : (Fin 1 → ℤ) → ℂ) ∈ powerLawSpace 1 (1 / 2) := by
    have := hmem 0
    rwa [sub_zero] at this
  have heq := h 1 1 Nat.zero_lt_one (standardDiscreteLaplacian 1) heven hrange 1 1
    zero_lt_one zero_lt_one 0 hmem_half ψ 0 hsol hsol0 1 ⟨zero_le_one, le_rfl⟩
  exact hne 1 zero_lt_one (congr_fun heq 0)

/-- Non-vacuity witness showing that all standing and uniqueness hypotheses (`d = 1`, `ℓ = 1`,
even finite-range `α = standardDiscreteLaplacian 1`, `lam = 1 > 0`, nonzero `ψ₀ ∈ X_{1/2}`,
and a time-varying nonzero solution bounded in both `X_{1/2}` and `U_q` for `q = 1 / 8`) are
jointly inhabited and trigger both `uniqueness_of_solutions` and
`uniqueness_of_expBounded_solutions`. -/
theorem nonVacuity_uniqueness_hypotheses :
    ∃ (α : (Fin 1 → ℤ) → ℝ) (ψ₀ : (Fin 1 → ℤ) → ℂ) (ψ : ℝ → (Fin 1 → ℤ) → ℂ),
      Function.Even α ∧ HasInteractionRange 1 α ∧ ψ₀ ≠ 0 ∧
      ψ₀ ∈ powerLawSpace 1 (1 / 2) ∧ IsSolution α 1 ψ₀ ψ ∧
      (∀ T : ℝ, 0 ≤ T →
        (∃ M : ℝ, ∀ t ∈ Icc 0 T, ψ t ∈ powerLawSpace 1 (1 / 2) ∧
          powerLawNorm 1 (1 / 2) (ψ t) ≤ M) ∧
        (∃ Mq : ℝ, ∀ t ∈ Icc 0 T, ψ t ∈ expSpace 1 (1 / 8) ∧
          expNorm 1 (1 / 8) (ψ t) ≤ Mq)) ∧
      (∀ T : ℝ, 0 ≤ T → ∀ φ : ℝ → (Fin 1 → ℤ) → ℂ,
        IsSolution α 1 ψ₀ φ →
        (∃ M : ℝ, ∀ t ∈ Icc 0 T, φ t ∈ powerLawSpace 1 (1 / 2) ∧
          powerLawNorm 1 (1 / 2) (φ t) ≤ M) →
        ∀ t ∈ Icc 0 T, φ t = ψ t) ∧
      (∀ T : ℝ, 0 ≤ T → ∀ φ : ℝ → (Fin 1 → ℤ) → ℂ,
        IsSolution α 1 ψ₀ φ →
        (∃ Mq : ℝ, ∀ t ∈ Icc 0 T, φ t ∈ expSpace 1 (1 / 8) ∧
          expNorm 1 (1 / 8) (φ t) ≤ Mq) →
        ∀ t ∈ Icc 0 T, φ t = ψ t) := by
  let α : (Fin 1 → ℤ) → ℝ := standardDiscreteLaplacian 1
  let ψ₀ : (Fin 1 → ℤ) → ℂ := fun _ ↦ 1
  let ψ : ℝ → (Fin 1 → ℤ) → ℂ := fun t _ ↦ Complex.exp (-I * (t : ℂ))
  have hnorm_eq : ∀ t : ℝ, ‖Complex.exp (-I * (t : ℂ))‖ = 1 := fun t ↦ by
    have heq : -I * (t : ℂ) = (((-t : ℝ) : ℂ) * I) := by push_cast; ring
    rw [heq]
    exact Complex.norm_exp_ofReal_mul_I (-t)
  have hψ₀_mem : ψ₀ ∈ powerLawSpace 1 (1 / 2) := by
    rw [mem_powerLawSpace_iff]
    refine ⟨1, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hle : powerLawWeight 1 (1 / 2) x ≤ 1 := by
      rw [powerLawWeight_apply]
      exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_japaneseBracket x) (by norm_num)
    simpa [ψ₀] using hle
  have hsol : IsSolution α 1 ψ₀ ψ := by
    rw [isSolution_iff]
    refine ⟨fun x ↦ by simp [ψ, ψ₀], fun x ↦ ?_, fun x t _ ↦ ?_⟩
    · have hcd : ContDiff ℝ ∞ (fun s : ℝ ↦ Complex.exp (-I * (s : ℂ))) :=
        Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
      exact (hcd.of_le (by simp)).contDiffOn
    · have hlin : HasDerivAt (fun s : ℝ ↦ -I * (s : ℂ)) (-I) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-I)
      have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (-I * (s : ℂ)))
          (Complex.exp (-I * (t : ℂ)) * -I) t :=
        (Complex.hasDerivAt_exp (-I * (t : ℂ))).comp t hlin
      have hd := hexp.hasDerivWithinAt (s := Ici 0)
      convert hd using 1
      rw [dnlsRHS_standardDiscreteLaplacian_one]
      simp only [ψ, hnorm_eq, one_pow, Complex.ofReal_one]
      ring
  have hbdd_half : ∀ t : ℝ, ψ t ∈ powerLawSpace 1 (1 / 2) ∧ powerLawNorm 1 (1 / 2) (ψ t) ≤ 1 := by
    intro t
    rw [powerLawNorm_def]
    refine Iff.mpr (Iff.trans (and_congr_left' (by simp))
      (mem_weightedSpace_and_weightedNorm_le_iff (fun u ↦ (powerLawWeight_pos 1 (1 / 2) u).le)
        (ψ t) 1)) ⟨zero_le_one, fun x ↦ ?_⟩
    rw [show ‖ψ t x‖ = 1 from hnorm_eq t, one_mul, powerLawWeight_apply]
    exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_japaneseBracket x) (by norm_num)
  have hbdd_exp : ∀ t : ℝ, ψ t ∈ expSpace 1 (1 / 8) ∧ expNorm 1 (1 / 8) (ψ t) ≤ 1 := by
    intro t
    rw [expNorm_def]
    refine Iff.mpr (Iff.trans (and_congr_left' (by simp))
      (mem_weightedSpace_and_weightedNorm_le_iff (fun u ↦ (expWeight_pos 1 (1 / 8) u).le)
        (ψ t) 1)) ⟨zero_le_one, fun x ↦ ?_⟩
    rw [show ‖ψ t x‖ = 1 from hnorm_eq t, one_mul, expWeight_apply, Real.exp_le_one_iff]
    have hx : (0 : ℝ) ≤ (latticeInfNorm x : ℝ) := Nat.cast_nonneg _
    linarith
  have hq : (1 / 8 : ℝ) ∈ Ioo 0 (1 / (4 * ((1 : ℕ) : ℝ))) := ⟨by norm_num, by norm_num⟩
  refine ⟨α, ψ₀, ψ, even_standardDiscreteLaplacian 1,
    hasInteractionRange_standardDiscreteLaplacian 1,
    fun h ↦ by simpa [ψ₀] using congr_fun h 0, hψ₀_mem, hsol,
    fun T _ ↦ ⟨⟨1, fun t _ ↦ hbdd_half t⟩, ⟨1, fun t _ ↦ hbdd_exp t⟩⟩,
    fun T _ φ hφ ⟨M, hM⟩ ↦ ?_,
    fun T _ φ hφ hφ_exp ↦ ?_⟩
  · refine uniqueness_of_solutions (hasInteractionRange_standardDiscreteLaplacian 1) hψ₀_mem
      hφ hsol ⟨max M 1, fun t ht ↦ ?_⟩
    exact ⟨⟨(hM t ht).1, (hM t ht).2.trans (le_max_left M 1)⟩,
      ⟨(hbdd_half t).1, (hbdd_half t).2.trans (le_max_right M 1)⟩⟩
  · exact uniqueness_of_expBounded_solutions (even_standardDiscreteLaplacian 1)
      (hasInteractionRange_standardDiscreteLaplacian 1) Nat.zero_lt_one hψ₀_mem hφ hsol hq
      hφ_exp ⟨1, fun t _ ↦ hbdd_exp t⟩

end Papers.arxiv_2303_06325
