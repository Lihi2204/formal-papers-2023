module
/-
Source paper attribution (adapted work):
Authors: M. G. Cabrera-Padilla, A. Jiménez-Vargas, D. Ruiz-Casternado.
Title: "p-Summing Bloch mappings on the complex unit disc", arXiv:2308.03491 (v2),
https://arxiv.org/abs/2308.03491. Copyright © 2023 the authors; licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
Section 5). Adapted: AI-generated Lean 4 formalization; no author endorsement implied.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Analytic Tools for Vector-Valued Bloch Mappings

Foundational analytic and functional-analytic infrastructure for $p$-summing Bloch mappings on the
complex open unit disc $\mathbb{D}$:

1. **Lacunary Rademacher Bloch polynomials**: finite signed lacunary polynomials
   `lacunaryRademacherPoly`, their normalized Bloch bound on $\mathbb{D}$, and the
   $L_4$-$L_2$ Khintchine maximization bound `exists_lacunaryRademacherPoly_sum_ge`.
2. **Dual-ball embedding, $\ell_\infty$ injectivity, and weak-compactness pullback**: the canonical
   linear isometry `iotaDualBall` into $\ell_\infty(B_{X^*})$, norm-preserving extension
   into $\ell_\infty(I, \mathbb{C})$, and pullback of relative weak compactness along linear
   isometric embeddings of complete spaces.
3. **Lacunary vector-valued Bloch maps into $\ell_p(\mathbb{N})$**: the holomorphic series
   `lacunaryLpMap` and non-compactness of its Bloch range weakly in $\ell_1(\mathbb{N})$
   and in norm in $\ell_2(\mathbb{N})$.
4. **$L_q(\mu)$ finite-partition contractions, Littlewood interpolation, and geometric mixtures**:
   contractive finite-rank conditional-expectation embeddings into $\ell_q(\mathbb{N})$,
   Littlewood's $L_p$ interpolation inequality, and countable geometric mixtures of regular Borel
   probability measures on compact Hausdorff spaces.

## Main declarations

* `rademacherSign`, `rademacherSign_def`, `lacunaryRademacherPoly`,
  `lacunaryRademacherPoly_def`, `lacunaryRademacherPoly_zero`,
  `differentiable_lacunaryRademacherPoly`, `deriv_lacunaryRademacherPoly`,
  `one_sub_sq_mul_norm_deriv_lacunaryRademacherPoly_le`,
  `exists_lacunaryRademacherPoly_sum_ge`.
* `iotaDualBall`, `iotaDualBall_def`, `iotaDualBall_apply`,
  `exists_lp_top_extension_norm_eq`,
  `isCompact_closure_toWeakSpace_of_linearIsometry`.
* `lacunaryLpMap`, `lacunaryLpMap_def`, `lacunaryLpMap_zero`,
  `lacunaryLpMap_of_mem`, `lacunaryLpMap_of_notMem`,
  `differentiableOn_lacunaryLpMap`, `deriv_lacunaryLpMap_of_mem`,
  `one_sub_sq_mul_norm_deriv_lacunaryLpMap_le`, `lacunaryBlochRange`,
  `lacunaryBlochRange_def`, `mem_lacunaryBlochRange_iff`,
  `not_isCompact_closure_weak_lacunaryBlochRange_one`,
  `not_isCompact_closure_lacunaryBlochRange_two`.
* `exists_contractive_lp_approx_of_mem_Lp`,
  `rpow_integral_rpow_le`, `geometricMixtureMeasure`,
  `geometricMixtureMeasure_def`, `geometricMixtureMeasure_apply`,
  `instIsProbabilityMeasureGeometricMixtureMeasure`,
  `isProbabilityMeasure_geometricMixtureMeasure`,
  `instRegularGeometricMixtureMeasure`, `regular_geometricMixtureMeasure`,
  `integral_geometricMixtureMeasure`.

## Source correspondence

* `main.tex` (`arXiv:2308.03491v2`), Sections 1.5–1.6
  (lines 410–617): canonical dual-ball embedding $\iota_X$ (lines 418–421), $\ell_\infty$
  extension in Theorem `\label{Pietsch2}` (line 486), weak-compactness pullback in Corollary 1.7
  (lines 509–521), and $\mathcal{L}_{q,\lambda}$ finite-subspace approximation, Littlewood $L_p$
  interpolation, and geometric measure mixtures in Theorem `\label{Pietsch3}` (lines 527–617).

## Formalization notes

* In `arXiv:2308.03491v2`, Section 1.5, Theorem 1.6 (`\label{Pietsch2}`, lines 480–486) equates the
  $L_\infty(\mu)$ and $L_p(\mu)$ norms on $\mathrm{lin}(h'(\mathbb{D}))$, and Corollary 1.7
  (lines 509–521) concludes that every $p$-summing Bloch map ($1 \le p < \infty$) is weakly compact
  Bloch, and compact Bloch when $X$ is reflexive. The Khintchine lacunary polynomial bound
  `exists_lacunaryRademacherPoly_sum_ge` together with `lacunaryLpMap`,
  `not_isCompact_closure_weak_lacunaryBlochRange_one`, and
  `not_isCompact_closure_lacunaryBlochRange_two` shows that both assertions of
  Corollary 1.7 fail on $\ell_1(\mathbb{N})$ and $\ell_2(\mathbb{N})$ respectively.
* In `arXiv:2308.03491v2`, Section 1.6, proof of Theorem 1.8 (`\label{Pietsch3}`, lines 571–579),
  the intermediate exponent in Hölder's inequality omits division by $p$; using the standard
  Littlewood interpolation weight $\theta = (1/p - 1/q)/(1 - 1/q) \in (0, 1)$ in
  `rpow_integral_rpow_le` restores the exact multiplicative norm bound used in
  lines 591–608.
-/

public section

namespace Papers.arxiv_2308_03491

open Complex Filter Metric MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal

/-! ### 1. Lacunary Rademacher Bloch Polynomials -/

/-- The complex Rademacher sign `+1` or `-1` associated with a Boolean value. -/
def rademacherSign (b : Bool) : ℂ := if b then 1 else -1

/-- Definitional expansion of `rademacherSign`. -/
theorem rademacherSign_def (b : Bool) : rademacherSign b = if b then 1 else -1 := by rfl

@[simp, grind =] theorem rademacherSign_true : rademacherSign true = 1 := by rfl
@[simp, grind =] theorem rademacherSign_false : rademacherSign false = -1 := by rfl

@[simp, grind =]
theorem norm_rademacherSign (b : Bool) : ‖rademacherSign b‖ = 1 := by
  cases b <;> simp [rademacherSign]

private lemma conj_rademacherSign (b : Bool) :
    starRingEnd ℂ (rademacherSign b) = rademacherSign b := by
  cases b <;> simp [rademacherSign]

/-- Normalized lacunary Rademacher polynomial on `ℂ` given by
`z ↦ 4⁻¹ * (ε₀ z + ∑ k : Fin N, ε_{k+1} z ^ (2 ^ (k + 1)))`. -/
noncomputable def lacunaryRademacherPoly {N : ℕ} (ε : Fin (N + 1) → Bool) (z : ℂ) : ℂ :=
  (4 : ℂ)⁻¹ * (rademacherSign (ε 0) * z +
    ∑ k : Fin N, rademacherSign (ε k.succ) * z ^ (2 ^ (k.1 + 1)))

/-- Definitional expansion of `lacunaryRademacherPoly`. -/
theorem lacunaryRademacherPoly_def {N : ℕ} (ε : Fin (N + 1) → Bool) (z : ℂ) :
    lacunaryRademacherPoly ε z =
      (4 : ℂ)⁻¹ * (rademacherSign (ε 0) * z +
        ∑ k : Fin N, rademacherSign (ε k.succ) * z ^ (2 ^ (k.1 + 1))) := by rfl

@[simp, grind =]
theorem lacunaryRademacherPoly_zero {N : ℕ} (ε : Fin (N + 1) → Bool) :
    lacunaryRademacherPoly ε 0 = 0 := by
  have hpow (k : Fin N) : (0 : ℂ) ^ (2 ^ (k.1 + 1)) = 0 := zero_pow (pow_ne_zero _ two_ne_zero)
  simp [lacunaryRademacherPoly, hpow]

private lemma hasDerivAt_lacunaryRademacherPoly {N : ℕ} (ε : Fin (N + 1) → Bool) (z : ℂ) :
    HasDerivAt (lacunaryRademacherPoly ε)
      ((4 : ℂ)⁻¹ * (rademacherSign (ε 0) +
        ∑ k : Fin N, rademacherSign (ε k.succ) *
          ((2 ^ (k.1 + 1) : ℂ) * z ^ (2 ^ (k.1 + 1) - 1)))) z := by
  have h0 : HasDerivAt (fun w : ℂ ↦ rademacherSign (ε 0) * w) (rademacherSign (ε 0)) z := by
    simpa using (hasDerivAt_id z).const_mul (rademacherSign (ε 0))
  have hsum : HasDerivAt
      (fun w : ℂ ↦ ∑ k : Fin N, rademacherSign (ε k.succ) * w ^ (2 ^ (k.1 + 1)))
      (∑ k : Fin N, rademacherSign (ε k.succ) *
        ((2 ^ (k.1 + 1) : ℂ) * z ^ (2 ^ (k.1 + 1) - 1))) z :=
    HasDerivAt.fun_sum fun k _ ↦ by
      simpa [Nat.cast_pow] using
        (hasDerivAt_pow (2 ^ (k.1 + 1)) z).const_mul (rademacherSign (ε k.succ))
  exact (h0.add hsum).const_mul (4 : ℂ)⁻¹

/-- Every lacunary Rademacher polynomial is entire on `ℂ`. -/
theorem differentiable_lacunaryRademacherPoly {N : ℕ} (ε : Fin (N + 1) → Bool) :
    Differentiable ℂ (lacunaryRademacherPoly ε) :=
  fun z ↦ (hasDerivAt_lacunaryRademacherPoly ε z).differentiableAt

/-- Derivative of `lacunaryRademacherPoly` at any complex point `z`. -/
theorem deriv_lacunaryRademacherPoly {N : ℕ} (ε : Fin (N + 1) → Bool) (z : ℂ) :
    deriv (lacunaryRademacherPoly ε) z =
      (4 : ℂ)⁻¹ * (rademacherSign (ε 0) +
        ∑ k : Fin N, rademacherSign (ε k.succ) *
          ((2 ^ (k.1 + 1) : ℂ) * z ^ (2 ^ (k.1 + 1) - 1))) :=
  (hasDerivAt_lacunaryRademacherPoly ε z).deriv

private lemma two_pow_mul_pow_le_sum_Ico {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (k : ℕ) :
    (2 : ℝ) ^ k * r ^ (2 ^ (k + 1) - 1) ≤ ∑ j ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), r ^ j := by
  have hcard : ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).card : ℝ) = (2 : ℝ) ^ k := by
    have hsub : 2 ^ (k + 1) - 2 ^ k = 2 ^ k := by rw [pow_succ, Nat.mul_two, Nat.add_sub_cancel]
    simp [hsub]
  calc
    (2 : ℝ) ^ k * r ^ (2 ^ (k + 1) - 1)
        = ∑ _j ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), r ^ (2 ^ (k + 1) - 1) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
    _ ≤ ∑ j ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), r ^ j :=
          Finset.sum_le_sum fun j hj ↦
            pow_le_pow_of_le_one hr0 hr1 (Nat.le_sub_one_of_lt (Finset.mem_Ico.mp hj).2)

private lemma one_sub_mul_sum_range_lacunary_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (N : ℕ) :
    (1 - r) * (∑ k ∈ Finset.range N, (2 : ℝ) ^ (k + 1) * r ^ (2 ^ (k + 1) - 1)) ≤ 2 * r := by
  have hdyadic : ∑ k ∈ Finset.range N, (2 : ℝ) ^ k * r ^ (2 ^ (k + 1) - 1) ≤
      ∑ j ∈ Finset.Ico 1 (2 ^ N), r ^ j := by
    induction N with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← Finset.sum_Ico_consecutive (f := fun j ↦ r ^ j)
        Nat.one_le_two_pow (Nat.pow_le_pow_right (by positivity) (Nat.le_succ m))]
      exact add_le_add ih (two_pow_mul_pow_le_sum_Ico hr0 hr1 m)
  have htelescope : ∀ M : ℕ, 1 ≤ M → (1 - r) * (∑ j ∈ Finset.Ico 1 M, r ^ j) = r - r ^ M := by
    intro M hM
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hM
    induction m with
    | zero => simp
    | succ d ih =>
      have hd1 : 1 ≤ d + 1 := Nat.succ_le_succ (Nat.zero_le d)
      rw [Nat.add_assoc, Finset.sum_Ico_succ_top hd1, mul_add, ih hd1]; ring
  have hsum2 : ∑ k ∈ Finset.range N, (2 : ℝ) ^ (k + 1) * r ^ (2 ^ (k + 1) - 1) =
      2 * ∑ k ∈ Finset.range N, (2 : ℝ) ^ k * r ^ (2 ^ (k + 1) - 1) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr1
  have hpow0 : 0 ≤ r ^ (2 ^ N) := pow_nonneg hr0 _
  calc
    (1 - r) * (∑ k ∈ Finset.range N, (2 : ℝ) ^ (k + 1) * r ^ (2 ^ (k + 1) - 1))
        = 2 * ((1 - r) * ∑ k ∈ Finset.range N, (2 : ℝ) ^ k * r ^ (2 ^ (k + 1) - 1)) := by
          rw [hsum2]; ring
    _ ≤ 2 * ((1 - r) * ∑ j ∈ Finset.Ico 1 (2 ^ N), r ^ j) := by gcongr
    _ = 2 * (r - r ^ (2 ^ N)) := by rw [htelescope (2 ^ N) Nat.one_le_two_pow]
    _ ≤ 2 * r := by linarith

/-- Every lacunary Rademacher polynomial has normalized Bloch seminorm at most `1` on the complex
unit disc. -/
theorem one_sub_sq_mul_norm_deriv_lacunaryRademacherPoly_le {N : ℕ}
    (ε : Fin (N + 1) → Bool) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) * ‖deriv (lacunaryRademacherPoly ε) z‖ ≤ 1 := by
  set r : ℝ := ‖z‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr1 : r < 1 := mem_ball_zero_iff.mp hz
  have h1r2 : 0 ≤ 1 - r ^ 2 := by nlinarith
  have hderiv_le : ‖deriv (lacunaryRademacherPoly ε) z‖ ≤
      4⁻¹ * (1 + ∑ k ∈ Finset.range N, (2 : ℝ) ^ (k + 1) * r ^ (2 ^ (k + 1) - 1)) := by
    rw [deriv_lacunaryRademacherPoly, norm_mul, norm_inv, Complex.norm_ofNat]
    gcongr
    refine (norm_add_le _ _).trans ?_
    rw [norm_rademacherSign, ← Fin.sum_univ_eq_sum_range
      (fun k ↦ (2 : ℝ) ^ (k + 1) * r ^ (2 ^ (k + 1) - 1))]
    gcongr
    exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ ↦ by simp [r]))
  have hmain := one_sub_mul_sum_range_lacunary_le hr0 hr1.le N
  set S := ∑ k ∈ Finset.range N, (2 : ℝ) ^ (k + 1) * r ^ (2 ^ (k + 1) - 1)
  calc
    (1 - r ^ 2) * ‖deriv (lacunaryRademacherPoly ε) z‖
        ≤ (1 - r ^ 2) * (4⁻¹ * (1 + S)) := by gcongr
    _ = 4⁻¹ * ((1 + r) * ((1 - r) + (1 - r) * S)) := by ring
    _ ≤ 4⁻¹ * ((1 + r) * ((1 - r) + 2 * r)) := by nlinarith
    _ = 4⁻¹ * (1 + r) ^ 2 := by ring
    _ ≤ 1 := by nlinarith

private lemma sum_bool_sign_mul_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι) (g : (ι → Bool) → ℝ)
    (hg : ∀ ε : ι → Bool, g (Function.update ε m (!ε m)) = g ε) :
    (∑ ε : ι → Bool, (if ε m then (1 : ℝ) else -1) * g ε) = 0 := by
  let σ : (ι → Bool) ≃ (ι → Bool) :=
    { toFun := fun ε ↦ Function.update ε m (!ε m)
      invFun := fun ε ↦ Function.update ε m (!ε m)
      left_inv := fun ε ↦ by ext j; by_cases hj : j = m <;> simp [hj]
      right_inv := fun ε ↦ by ext j; by_cases hj : j = m <;> simp [hj] }
  have h := Fintype.sum_equiv σ
    (fun ε ↦ -((if ε m then (1 : ℝ) else -1) * g ε))
    (fun ε ↦ (if ε m then (1 : ℝ) else -1) * g ε) fun ε ↦ by
      have hm : σ ε m = !ε m := Function.update_self m (!ε m) ε
      have hg' : g (σ ε) = g ε := hg ε
      rw [hm, hg']; cases ε m <;> simp
  rw [Finset.sum_neg_distrib] at h; linarith

private lemma sum_bool_sign_pair {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    (∑ ε : ι → Bool, (if ε i then (1 : ℝ) else -1) * (if ε j then (1 : ℝ) else -1)) =
      if i = j then (Fintype.card (ι → Bool) : ℝ) else 0 := by
  split_ifs with hij
  · subst hij
    have hsq (ε : ι → Bool) :
        (if ε i then (1 : ℝ) else -1) * (if ε i then (1 : ℝ) else -1) = 1 := by
      cases ε i <;> norm_num
    simp [hsq]
  · exact sum_bool_sign_mul_eq_zero i _ fun ε ↦ by rw [Function.update_of_ne (Ne.symm hij)]

private lemma abs_sum_bool_sign_quad_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j k l : ι) :
    |∑ ε : ι → Bool,
        (if ε i then (1 : ℝ) else -1) * (if ε j then (1 : ℝ) else -1) *
        (if ε k then (1 : ℝ) else -1) * (if ε l then (1 : ℝ) else -1)| ≤
      (Fintype.card (ι → Bool) : ℝ) *
        ((if i = j ∧ k = l then 1 else 0) +
          (if i = k ∧ j = l then 1 else 0) +
          (if i = l ∧ j = k then 1 else 0)) := by
  set M : ℝ := (Fintype.card (ι → Bool) : ℝ)
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hred (a b c : ι) :
      (∑ ε : ι → Bool,
        (if ε a then (1 : ℝ) else -1) * (if ε a then (1 : ℝ) else -1) *
        (if ε b then (1 : ℝ) else -1) * (if ε c then (1 : ℝ) else -1)) =
        if b = c then M else 0 := by
    have h1 (ε : ι → Bool) :
        (if ε a then (1 : ℝ) else -1) * (if ε a then (1 : ℝ) else -1) = 1 := by
      cases ε a <;> norm_num
    simp_rw [h1, one_mul]; exact sum_bool_sign_pair b c
  have h0 (P : Prop) [Decidable P] : (0 : ℝ) ≤ if P then 1 else 0 := by split_ifs <;> norm_num
  by_cases hij : i = j
  · subst hij; rw [hred i k l]
    by_cases hkl : k = l
    · subst hkl
      by_cases hik : i = k
      · subst hik; simp [abs_of_nonneg hM]; linarith
      · simp [hik, abs_of_nonneg hM]
    · simp only [hkl, ↓reduceIte, abs_zero]
      exact mul_nonneg hM (add_nonneg (add_nonneg (h0 _) (h0 _)) (h0 _))
  · by_cases hik : i = k
    · subst hik
      have hcomm : (∑ ε : ι → Bool,
          (if ε i then (1 : ℝ) else -1) * (if ε j then (1 : ℝ) else -1) *
          (if ε i then (1 : ℝ) else -1) * (if ε l then (1 : ℝ) else -1)) =
          ∑ ε : ι → Bool,
          (if ε i then (1 : ℝ) else -1) * (if ε i then (1 : ℝ) else -1) *
          (if ε j then (1 : ℝ) else -1) * (if ε l then (1 : ℝ) else -1) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hcomm, hred i j l]
      by_cases hjl : j = l
      · subst hjl; simp [hij, abs_of_nonneg hM]
      · simp only [hjl, ↓reduceIte, abs_zero]
        exact mul_nonneg hM (add_nonneg (add_nonneg (h0 _) (h0 _)) (h0 _))
    · by_cases hil : i = l
      · subst hil
        have hcomm : (∑ ε : ι → Bool,
            (if ε i then (1 : ℝ) else -1) * (if ε j then (1 : ℝ) else -1) *
            (if ε k then (1 : ℝ) else -1) * (if ε i then (1 : ℝ) else -1)) =
            ∑ ε : ι → Bool,
            (if ε i then (1 : ℝ) else -1) * (if ε i then (1 : ℝ) else -1) *
            (if ε j then (1 : ℝ) else -1) * (if ε k then (1 : ℝ) else -1) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hcomm, hred i j k]
        by_cases hjk : j = k
        · subst hjk; simp [hij, abs_of_nonneg hM]
        · simp [hij, hik, hjk]
      · have hzero : (∑ ε : ι → Bool,
            (if ε i then (1 : ℝ) else -1) * (if ε j then (1 : ℝ) else -1) *
            (if ε k then (1 : ℝ) else -1) * (if ε l then (1 : ℝ) else -1)) = 0 := by
          have hassoc : (∑ ε : ι → Bool,
              (if ε i then (1 : ℝ) else -1) * (if ε j then (1 : ℝ) else -1) *
              (if ε k then (1 : ℝ) else -1) * (if ε l then (1 : ℝ) else -1)) =
              ∑ ε : ι → Bool, (if ε i then (1 : ℝ) else -1) *
                ((if ε j then (1 : ℝ) else -1) * (if ε k then (1 : ℝ) else -1) *
                  (if ε l then (1 : ℝ) else -1)) := Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hassoc]
          refine sum_bool_sign_mul_eq_zero i _ fun ε ↦ ?_
          rw [Function.update_of_ne (Ne.symm hij), Function.update_of_ne (Ne.symm hik),
            Function.update_of_ne (Ne.symm hil)]
        rw [hzero]; simp [hij, hik, hil]

private lemma norm_sq_eq_re_conj_mul (z : ℂ) : ‖z‖ ^ 2 = (starRingEnd ℂ z * z).re := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [Complex.mul_re]

/-- Finite $L_4$-$L_2$ Khintchine lower bound for complex Rademacher sums over `ι → Bool`. -/
private lemma card_mul_sqrt_sum_norm_sq_le_sqrt_three_mul_sum {ι : Type*} [Fintype ι]
    [DecidableEq ι] (c : ι → ℂ) :
    (Fintype.card (ι → Bool) : ℝ) * Real.sqrt (∑ m : ι, ‖c m‖ ^ 2) ≤
      Real.sqrt 3 * (∑ ε : ι → Bool, ‖∑ m : ι, rademacherSign (ε m) * c m‖) := by
  let s (ε : ι → Bool) (m : ι) : ℝ := if ε m then 1 else -1
  let a (i j : ι) : ℝ := (starRingEnd ℂ (c i) * c j).re
  let u (ε : ι → Bool) : ℝ := ‖∑ m : ι, rademacherSign (ε m) * c m‖
  set M : ℝ := (Fintype.card (ι → Bool) : ℝ)
  have hM : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hu_nn (ε : ι → Bool) : 0 ≤ u ε := norm_nonneg _
  have hu_sq (ε : ι → Bool) : u ε ^ 2 = ∑ i : ι, ∑ j : ι, s ε i * s ε j * a i j := by
    rw [norm_sq_eq_re_conj_mul (∑ i : ι, rademacherSign (ε i) * c i),
      map_sum, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, conj_rademacherSign]
    by_cases hi : ε i <;> by_cases hj : ε j <;> simp [hi, hj, rademacherSign, s, a]
  have ha_diag (i : ι) : a i i = ‖c i‖ ^ 2 := (norm_sq_eq_re_conj_mul (c i)).symm
  have ha_abs (i j : ι) : |a i j| ≤ ‖c i‖ * ‖c j‖ := (Complex.abs_re_le_norm _).trans (by simp)
  have hsum2 : (∑ ε : ι → Bool, u ε ^ 2) = M * ∑ m : ι, ‖c m‖ ^ 2 := by
    simp_rw [hu_sq]; rw [Finset.sum_comm]
    conv_lhs => enter [2, i]; rw [Finset.sum_comm]
    have hinner (i j : ι) : (∑ ε : ι → Bool, s ε i * s ε j * a i j) =
        (if i = j then M else 0) * a i j := by rw [← Finset.sum_mul, sum_bool_sign_pair]
    simp_rw [hinner]; simp [ha_diag, Finset.mul_sum]
  have hsum4 : (∑ ε : ι → Bool, u ε ^ 4) ≤ 3 * M * (∑ m : ι, ‖c m‖ ^ 2) ^ 2 := by
    have hu4 (ε : ι → Bool) : u ε ^ 4 =
        ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
          (s ε i * s ε j * s ε k * s ε l) * (a i j * a k l) := by
      rw [show u ε ^ 4 = u ε ^ 2 * u ε ^ 2 by ring, hu_sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
    simp_rw [hu4]; rw [Finset.sum_comm]
    conv_lhs => enter [2, i]; rw [Finset.sum_comm]
    conv_lhs => enter [2, i, 2, j]; rw [Finset.sum_comm]
    conv_lhs => enter [2, i, 2, j, 2, k]; rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ le_abs_self _).trans ?_
    simp_rw [abs_mul]
    have hterm (i j k l : ι) :
        |∑ ε : ι → Bool, s ε i * s ε j * s ε k * s ε l| * (|a i j| * |a k l|) ≤
          M * (((if i = j ∧ k = l then 1 else 0) + (if i = k ∧ j = l then 1 else 0) +
            (if i = l ∧ j = k then 1 else 0)) * (‖c i‖ * ‖c j‖ * (‖c k‖ * ‖c l‖))) := by
      calc
        |∑ ε : ι → Bool, s ε i * s ε j * s ε k * s ε l| * (|a i j| * |a k l|)
            ≤ (M * ((if i = j ∧ k = l then 1 else 0) + (if i = k ∧ j = l then 1 else 0) +
                (if i = l ∧ j = k then 1 else 0))) *
                ((‖c i‖ * ‖c j‖) * (‖c k‖ * ‖c l‖)) := by
              gcongr
              · exact abs_sum_bool_sign_quad_le i j k l
              · exact ha_abs i j
              · exact ha_abs k l
        _ = _ := by ring
    refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ hterm i j k l).trans ?_
    simp_rw [← Finset.mul_sum]
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
    have hp : (∑ i : ι, ∑ j : ι, if i = j then ‖c i‖ * ‖c j‖ else 0) = ∑ m : ι, ‖c m‖ ^ 2 := by
      simp [sq]
    have h1 : (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        if i = j ∧ k = l then ‖c i‖ * ‖c j‖ * (‖c k‖ * ‖c l‖) else 0) =
        (∑ m : ι, ‖c m‖ ^ 2) ^ 2 := by
      have hf (i j k l : ι) :
          (if i = j ∧ k = l then ‖c i‖ * ‖c j‖ * (‖c k‖ * ‖c l‖) else 0) =
            (if i = j then ‖c i‖ * ‖c j‖ else 0) * (if k = l then ‖c k‖ * ‖c l‖ else 0) := by
        by_cases hij : i = j <;> by_cases hkl : k = l <;> simp [hij, hkl]
      simp_rw [hf, ← Finset.mul_sum, ← Finset.sum_mul, hp, sq]
    have h2 : (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        if i = k ∧ j = l then ‖c i‖ * ‖c j‖ * (‖c k‖ * ‖c l‖) else 0) =
        (∑ m : ι, ‖c m‖ ^ 2) ^ 2 := by
      have hf (i j k l : ι) :
          (if i = k ∧ j = l then ‖c i‖ * ‖c j‖ * (‖c k‖ * ‖c l‖) else 0) =
            (if i = k then ‖c i‖ * ‖c k‖ else 0) * (if j = l then ‖c j‖ * ‖c l‖ else 0) := by
        by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl]; ring
      simp_rw [hf, ← Finset.mul_sum]
      conv_lhs => enter [2, i]; rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hp, sq]
    have h3 : (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        if i = l ∧ j = k then ‖c i‖ * ‖c j‖ * (‖c k‖ * ‖c l‖) else 0) =
        (∑ m : ι, ‖c m‖ ^ 2) ^ 2 := by
      have hf (i j k l : ι) :
          (if i = l ∧ j = k then ‖c i‖ * ‖c j‖ * (‖c k‖ * ‖c l‖) else 0) =
            (if i = l then ‖c i‖ * ‖c l‖ else 0) * (if j = k then ‖c j‖ * ‖c k‖ else 0) := by
        by_cases hil : i = l <;> by_cases hjk : j = k <;> simp [hil, hjk]; ring
      simp_rw [hf]
      conv_lhs => enter [2, i, 2, j]; rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      conv_lhs => enter [2, i]; rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hp, sq]
    rw [h1, h2, h3]; linarith
  have hcs1 : (∑ ε : ι → Bool, u ε ^ 2) ^ 2 ≤
      (∑ ε : ι → Bool, u ε) * (∑ ε : ι → Bool, u ε ^ 3) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun ε : ι → Bool ↦ Real.sqrt (u ε)) (fun ε : ι → Bool ↦ u ε * Real.sqrt (u ε))
    have hL : (∑ ε : ι → Bool, Real.sqrt (u ε) * (u ε * Real.sqrt (u ε))) =
        ∑ ε : ι → Bool, u ε ^ 2 := Finset.sum_congr rfl fun ε _ ↦ by
      rw [show Real.sqrt (u ε) * (u ε * Real.sqrt (u ε)) = u ε * Real.sqrt (u ε) ^ 2 by ring,
        Real.sq_sqrt (hu_nn ε)]; ring
    have hR1 : (∑ ε : ι → Bool, Real.sqrt (u ε) ^ 2) = ∑ ε : ι → Bool, u ε :=
      Finset.sum_congr rfl fun ε _ ↦ Real.sq_sqrt (hu_nn ε)
    have hR2 : (∑ ε : ι → Bool, (u ε * Real.sqrt (u ε)) ^ 2) = ∑ ε : ι → Bool, u ε ^ 3 :=
      Finset.sum_congr rfl fun ε _ ↦ by rw [mul_pow, Real.sq_sqrt (hu_nn ε)]; ring
    rwa [hL, hR1, hR2] at h
  have hcs2 : (∑ ε : ι → Bool, u ε ^ 3) ^ 2 ≤
      (∑ ε : ι → Bool, u ε ^ 2) * (∑ ε : ι → Bool, u ε ^ 4) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun ε : ι → Bool ↦ u ε) (fun ε : ι → Bool ↦ u ε ^ 2)
    have hL : (∑ ε : ι → Bool, u ε * u ε ^ 2) = ∑ ε : ι → Bool, u ε ^ 3 :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    have hR2 : (∑ ε : ι → Bool, (u ε ^ 2) ^ 2) = ∑ ε : ι → Bool, u ε ^ 4 :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rwa [hL, hR2] at h
  set A : ℝ := ∑ m : ι, ‖c m‖ ^ 2
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases hA_nn.eq_or_lt with hA0 | hA_pos
  · rw [← hA0, Real.sqrt_zero, mul_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun ε _ ↦ hu_nn ε)
  · have hpow4 : (M * A) ^ 4 ≤ (∑ ε : ι → Bool, u ε) ^ 2 * ((M * A) * (3 * M * A ^ 2)) := by
      calc
        (M * A) ^ 4 = ((∑ ε : ι → Bool, u ε ^ 2) ^ 2) ^ 2 := by rw [hsum2]; ring
        _ ≤ ((∑ ε : ι → Bool, u ε) * (∑ ε : ι → Bool, u ε ^ 3)) ^ 2 :=
            pow_le_pow_left₀ (sq_nonneg _) hcs1 2
        _ = (∑ ε : ι → Bool, u ε) ^ 2 * (∑ ε : ι → Bool, u ε ^ 3) ^ 2 := by ring
        _ ≤ (∑ ε : ι → Bool, u ε) ^ 2 *
              ((∑ ε : ι → Bool, u ε ^ 2) * (∑ ε : ι → Bool, u ε ^ 4)) := by gcongr
        _ ≤ (∑ ε : ι → Bool, u ε) ^ 2 * ((M * A) * (3 * M * A ^ 2)) := by rw [hsum2]; gcongr
    have hMA3 : 0 < M ^ 2 * A ^ 3 := by positivity
    have hcancel : M ^ 2 * A ≤ 3 * (∑ ε : ι → Bool, u ε) ^ 2 := by
      refine le_of_mul_le_mul_left ?_ hMA3
      calc
        (M ^ 2 * A ^ 3) * (M ^ 2 * A) = (M * A) ^ 4 := by ring
        _ ≤ (∑ ε : ι → Bool, u ε) ^ 2 * ((M * A) * (3 * M * A ^ 2)) := hpow4
        _ = (M ^ 2 * A ^ 3) * (3 * (∑ ε : ι → Bool, u ε) ^ 2) := by ring
    have hsum_nn : 0 ≤ ∑ ε : ι → Bool, u ε := Finset.sum_nonneg fun ε _ ↦ hu_nn ε
    rw [← Real.sqrt_sq hM.le, ← Real.sqrt_mul (sq_nonneg M),
      ← Real.sqrt_sq hsum_nn, ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hcancel

private lemma half_le_one_sub_half_pow_two_pow (k : ℕ) :
    (1 / 2 : ℝ) ≤ (1 - (1 / 2 : ℝ) ^ (k + 1)) ^ (2 ^ k) := by
  have h1 : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have hb := one_add_mul_sub_le_pow (a := 1 - (1 / 2 : ℝ) ^ (k + 1)) (by linarith) (2 ^ k)
  have hprod : ((2 ^ k : ℕ) : ℝ) * (1 - (1 / 2 : ℝ) ^ (k + 1) - 1) = -(1 / 2 : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    have : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (k + 1) = 1 / 2 := by
      rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
    linarith
  linarith

private def lacunaryCoeff {N : ℕ} (z : ℂ) (m : Fin (N + 1)) : ℂ :=
  if m.1 = 0 then 1 else (2 : ℂ) ^ m.1 * z ^ (2 ^ m.1 - 1)

private lemma inv_four_mul_one_sub_sq_le_lacunary_norm {N : ℕ} {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hN : (1 / 2 : ℝ) ^ (N + 1) ≤ 1 - ‖z‖ ^ 2) :
    (4 * (1 - ‖z‖ ^ 2))⁻¹ ≤
      Real.sqrt (∑ m : Fin (N + 1), ‖lacunaryCoeff (N := N) z m‖ ^ 2) := by
  classical
  have hle_sqrt (m : Fin (N + 1)) :
      ‖lacunaryCoeff (N := N) z m‖ ≤
        Real.sqrt (∑ j : Fin (N + 1), ‖lacunaryCoeff (N := N) z j‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (lacunaryCoeff (N := N) z m))]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum
      (f := fun j : Fin (N + 1) ↦ ‖lacunaryCoeff (N := N) z j‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ m))
  set r : ℝ := ‖z‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr1 : r < 1 := mem_ball_zero_iff.mp hz
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
  by_cases hhalf : (1 / 2 : ℝ) ≤ 1 - r ^ 2
  · refine le_trans ?_ (hle_sqrt 0)
    have hc0 : ‖lacunaryCoeff (N := N) z 0‖ = 1 := by simp [lacunaryCoeff]
    rw [hc0, inv_le_one₀ (by positivity)]; linarith
  · push Not at hhalf
    have hex : ∃ m : ℕ, (1 / 2 : ℝ) ^ (m + 1) ≤ 1 - r ^ 2 := ⟨N, hN⟩
    set m₀ : ℕ := Nat.find hex
    have hm₀_spec : (1 / 2 : ℝ) ^ (m₀ + 1) ≤ 1 - r ^ 2 := Nat.find_spec hex
    have hm₀_le : m₀ ≤ N := Nat.find_min' hex hN
    have hm₀_ne : m₀ ≠ 0 := fun h0 ↦ by rw [h0] at hm₀_spec; norm_num at hm₀_spec; linarith
    obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm₀_ne
    have hk_lt : k < N := by omega
    have hk_prev : 1 - r ^ 2 < (1 / 2 : ℝ) ^ (k + 1) :=
      Nat.find_min hex (show k < m₀ by omega) |> lt_of_not_ge
    have hk_curr : (1 / 2 : ℝ) ^ (k + 2) ≤ 1 - r ^ 2 := by simpa [hk_eq] using hm₀_spec
    refine le_trans ?_ (hle_sqrt (Fin.succ ⟨k, hk_lt⟩))
    have hck : ‖lacunaryCoeff (N := N) z (Fin.succ ⟨k, hk_lt⟩)‖ =
        (2 : ℝ) ^ (k + 1) * r ^ (2 ^ (k + 1) - 1) := by simp [lacunaryCoeff, r]
    rw [hck]
    have h1_sub_nn : 0 ≤ 1 - (1 / 2 : ℝ) ^ (k + 1) := by
      have : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      linarith
    have hr_pow : (1 / 2 : ℝ) ≤ r ^ (2 ^ (k + 1) - 1) := by
      have h1 : (r ^ 2) ^ (2 ^ k) ≤ r ^ (2 ^ (k + 1) - 1) := by
        rw [← pow_mul, ← pow_succ']
        exact pow_le_pow_of_le_one hr0 hr1.le (Nat.sub_le _ _)
      exact (half_le_one_sub_half_pow_two_pow k).trans
        ((pow_le_pow_left₀ h1_sub_nn (by linarith) (2 ^ k)).trans h1)
    have hinv : (4 * (1 - r ^ 2))⁻¹ ≤ (2 : ℝ) ^ k := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      have hpow : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (k + 2) = (4 : ℝ)⁻¹ := by
        rw [show k + 2 = k + 1 + 1 from rfl, pow_succ, pow_succ, ← mul_assoc, ← mul_assoc,
          ← mul_pow]; norm_num
      have hle : (4 : ℝ)⁻¹ ≤ (2 : ℝ) ^ k * (1 - r ^ 2) := hpow ▸ by gcongr
      linarith
    exact hinv.trans (by
      calc (2 : ℝ) ^ k = (2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) := by rw [pow_succ]; ring
        _ ≤ (2 : ℝ) ^ (k + 1) * r ^ (2 ^ (k + 1) - 1) := by gcongr)

/-- For any finite nonnegative weights `w` and points `z` in the complex open unit disc, some
lacunary Rademacher polynomial `lacunaryRademacherPoly ε` simultaneously dominates the weighted
sum `∑ i, w i / (1 - ‖z i‖ ^ 2)` up to the universal factor `16 * √3`. -/
theorem exists_lacunaryRademacherPoly_sum_ge {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (z : Fin n → Metric.ball (0 : ℂ) 1) :
    ∃ (N : ℕ) (ε : Fin (N + 1) → Bool),
      ∑ i, w i / (1 - ‖(z i : ℂ)‖ ^ 2) ≤
        16 * Real.sqrt 3 * ∑ i, w i * ‖deriv (lacunaryRademacherPoly ε) (z i)‖ := by
  classical
  have hexN (i : Fin n) : ∃ m : ℕ, (1 / 2 : ℝ) ^ (m + 1) ≤ 1 - ‖(z i : ℂ)‖ ^ 2 := by
    have hz1 : ‖(z i : ℂ)‖ < 1 := mem_ball_zero_iff.mp (z i).2
    have hpos : 0 < 1 - ‖(z i : ℂ)‖ ^ 2 := by have := norm_nonneg (z i : ℂ); nlinarith
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨m, (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ m)).trans hm.le⟩
  choose mᵢ hmᵢ using hexN
  let N : ℕ := Finset.univ.sup mᵢ
  have hN (i : Fin n) : (1 / 2 : ℝ) ^ (N + 1) ≤ 1 - ‖(z i : ℂ)‖ ^ 2 :=
    (pow_le_pow_of_le_one (by positivity) (by norm_num)
      (Nat.add_le_add_right (Finset.le_sup (Finset.mem_univ i)) 1)).trans (hmᵢ i)
  set M : ℝ := (Fintype.card (Fin (N + 1) → Bool) : ℝ)
  have hM : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hpt (i : Fin n) :
      M * (1 - ‖(z i : ℂ)‖ ^ 2)⁻¹ ≤
        16 * Real.sqrt 3 *
          (∑ ε : Fin (N + 1) → Bool, ‖deriv (lacunaryRademacherPoly ε) (z i)‖) := by
    have hderiv_eq (ε : Fin (N + 1) → Bool) :
        ‖deriv (lacunaryRademacherPoly ε) (z i)‖ =
          4⁻¹ * ‖∑ m : Fin (N + 1), rademacherSign (ε m) * lacunaryCoeff (N := N) (z i) m‖ := by
      rw [deriv_lacunaryRademacherPoly, Fin.sum_univ_succ, norm_mul, norm_inv, Complex.norm_ofNat]
      simp [lacunaryCoeff]
    simp_rw [hderiv_eq, ← Finset.mul_sum]
    have hcomb := (mul_le_mul_of_nonneg_left
      (inv_four_mul_one_sub_sq_le_lacunary_norm (N := N) (z i).2 (hN i)) hM.le).trans
      (card_mul_sqrt_sum_norm_sq_le_sqrt_three_mul_sum (lacunaryCoeff (N := N) (z i)))
    have hz1 : ‖(z i : ℂ)‖ < 1 := mem_ball_zero_iff.mp (z i).2
    have h1r2_pos : 0 < 1 - ‖(z i : ℂ)‖ ^ 2 := by have := norm_nonneg (z i : ℂ); nlinarith
    have h4 : (1 - ‖(z i : ℂ)‖ ^ 2)⁻¹ = 4 * (4 * (1 - ‖(z i : ℂ)‖ ^ 2))⁻¹ := by
      field_simp [h1r2_pos.ne']
    rw [h4]; linarith
  let F (ε : Fin (N + 1) → Bool) : ℝ :=
    16 * Real.sqrt 3 * ∑ i : Fin n, w i * ‖deriv (lacunaryRademacherPoly ε) (z i)‖
  have hsum_ge : M * (∑ i : Fin n, w i / (1 - ‖(z i : ℂ)‖ ^ 2)) ≤
      ∑ ε : Fin (N + 1) → Bool, F ε := by
    calc
      M * (∑ i : Fin n, w i / (1 - ‖(z i : ℂ)‖ ^ 2))
          = ∑ i : Fin n, w i * (M * (1 - ‖(z i : ℂ)‖ ^ 2)⁻¹) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [div_eq_mul_inv]; ring
      _ ≤ ∑ i : Fin n, w i * (16 * Real.sqrt 3 *
            (∑ ε : Fin (N + 1) → Bool, ‖deriv (lacunaryRademacherPoly ε) (z i)‖)) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hpt i) (hw i)
      _ = ∑ ε : Fin (N + 1) → Bool, F ε := by
          have hinner : (∑ i : Fin n, w i * (16 * Real.sqrt 3 *
              (∑ ε : Fin (N + 1) → Bool, ‖deriv (lacunaryRademacherPoly ε) (z i)‖))) =
              ∑ i : Fin n, ∑ ε : Fin (N + 1) → Bool,
                16 * Real.sqrt 3 * (w i * ‖deriv (lacunaryRademacherPoly ε) (z i)‖) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hinner, Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ by simp only [F, Finset.mul_sum]
  by_contra! hlt
  have hsum_lt : (∑ ε : Fin (N + 1) → Bool, F ε) <
      M * (∑ i : Fin n, w i / (1 - ‖(z i : ℂ)‖ ^ 2)) :=
    (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun ε _ ↦ hlt N ε).trans_eq
      (by simp [M, nsmul_eq_mul])
  linarith

/-! ### 2. Isometric Dual-Ball Embedding, `ℓ_∞` Extension, and Weak-Compactness Pullback -/

/-- Canonical linear isometric embedding `ι_X : X →ₗᵢ[ℂ] ℓ_∞(B_{X*})` given by evaluation on the
closed unit ball of `StrongDual ℂ X`. -/
noncomputable def iotaDualBall (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    X →ₗᵢ[ℂ] lp (fun _ : Metric.closedBall (0 : StrongDual ℂ X) 1 ↦ ℂ) ∞ where
  toFun x := ⟨fun φ ↦ φ.1 x, memℓp_infty ⟨‖x‖, by
    rintro _ ⟨φ, rfl⟩
    exact (φ.1.le_opNorm x).trans
      (mul_le_of_le_one_left (norm_nonneg x) (mem_closedBall_zero_iff.mp φ.2))⟩⟩
  map_add' x y := by ext φ; exact φ.1.map_add x y
  map_smul' c x := by ext φ; exact φ.1.map_smul c x
  norm_map' x := by
    apply le_antisymm
    · refine lp.norm_le_of_forall_le (norm_nonneg x) fun φ ↦ ?_
      exact (φ.1.le_opNorm x).trans
        (mul_le_of_le_one_left (norm_nonneg x) (mem_closedBall_zero_iff.mp φ.2))
    · by_cases hx : x = 0
      · subst hx; simp
      · obtain ⟨φ, hφ_norm, hφx⟩ := exists_dual_vector ℂ x (norm_ne_zero_iff.mpr hx)
        have hmem : φ ∈ Metric.closedBall (0 : StrongDual ℂ X) 1 := by simp [hφ_norm]
        have hcoord := lp.norm_apply_le_norm ENNReal.top_ne_zero
          (⟨fun ψ : Metric.closedBall (0 : StrongDual ℂ X) 1 ↦ ψ.1 x, memℓp_infty ⟨‖x‖, by
            rintro _ ⟨ψ, rfl⟩
            exact (ψ.1.le_opNorm x).trans
              (mul_le_of_le_one_left (norm_nonneg x) (mem_closedBall_zero_iff.mp ψ.2))⟩⟩ :
            lp (fun _ : Metric.closedBall (0 : StrongDual ℂ X) 1 ↦ ℂ) ∞) ⟨φ, hmem⟩
        have hnorm_eq : ‖φ x‖ = ‖x‖ := by simp [hφx]
        exact hnorm_eq ▸ hcoord

/-- Coordinate characterization of `iotaDualBall`. -/
theorem iotaDualBall_def (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] (x : X) :
    ⇑(iotaDualBall X x) = fun φ : Metric.closedBall (0 : StrongDual ℂ X) 1 ↦ φ.1 x := by rfl

@[simp, grind =]
theorem iotaDualBall_apply (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] (x : X)
    (φ : Metric.closedBall (0 : StrongDual ℂ X) 1) :
    iotaDualBall X x φ = φ.1 x := by rfl

/-- Metric injectivity (extension property) of `ℓ_∞(I, ℂ)`: every continuous linear map from a
submodule `S ⊆ E` into `lp (fun _ : I ↦ ℂ) ∞` extends to `E` with the same operator norm. -/
theorem exists_lp_top_extension_norm_eq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (S : Submodule ℂ E) {I : Type*} (T₀ : S →L[ℂ] lp (fun _ : I ↦ ℂ) ∞) :
    ∃ T : E →L[ℂ] lp (fun _ : I ↦ ℂ) ∞, T.comp S.subtypeL = T₀ ∧ ‖T‖ = ‖T₀‖ := by
  have hext (i : I) : ∃ φ : StrongDual ℂ E,
      (∀ y : S, φ y = T₀ y i) ∧ ‖φ‖ = ‖(lp.evalCLM ℂ (fun _ : I ↦ ℂ) ∞ i).comp T₀‖ :=
    exists_extension_norm_eq S ((lp.evalCLM ℂ (fun _ : I ↦ ℂ) ∞ i).comp T₀)
  choose φ hφ_eq hφ_norm using hext
  have hφ_le (i : I) : ‖φ i‖ ≤ ‖T₀‖ := by
    rw [hφ_norm i]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T₀) fun y ↦
      (lp.norm_apply_le_norm ENNReal.top_ne_zero (T₀ y) i).trans (T₀.le_opNorm y)
  have hmem (x : E) : Memℓp (fun i : I ↦ φ i x) ∞ :=
    memℓp_infty ⟨‖T₀‖ * ‖x‖, by
      rintro _ ⟨i, rfl⟩
      exact ((φ i).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hφ_le i) (norm_nonneg x))⟩
  let Tₗ : E →ₗ[ℂ] lp (fun _ : I ↦ ℂ) ∞ :=
    { toFun := fun x ↦ ⟨fun i ↦ φ i x, hmem x⟩
      map_add' := fun x y ↦ by ext i; exact (φ i).map_add x y
      map_smul' := fun c x ↦ by ext i; exact (φ i).map_smul c x }
  let T : E →L[ℂ] lp (fun _ : I ↦ ℂ) ∞ :=
    Tₗ.mkContinuous ‖T₀‖ fun x ↦
      lp.norm_le_of_forall_le (mul_nonneg (norm_nonneg T₀) (norm_nonneg x)) fun i ↦
        ((φ i).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hφ_le i) (norm_nonneg x))
  have hcomp : T.comp S.subtypeL = T₀ := by ext y i; exact hφ_eq i y
  refine ⟨T, hcomp, le_antisymm (Tₗ.mkContinuous_norm_le (norm_nonneg T₀) _) ?_⟩
  calc
    ‖T₀‖ = ‖T.comp S.subtypeL‖ := by rw [hcomp]
    _ ≤ ‖T‖ * ‖S.subtypeL‖ := T.opNorm_comp_le S.subtypeL
    _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left S.norm_subtypeL_le (norm_nonneg T)
    _ = ‖T‖ := mul_one _

/-- Pulling back relative weak compactness along a linear isometric embedding of a complete
complex normed space `X` into `Y`. -/
theorem isCompact_closure_toWeakSpace_of_linearIsometry {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (ι : X →ₗᵢ[ℂ] Y) {s : Set X}
    (hs : IsCompact (closure (toWeakSpace ℂ Y '' (ι '' s)))) :
    IsCompact (closure (toWeakSpace ℂ X '' s)) := by
  let W : WeakSpace ℂ X →L[ℂ] WeakSpace ℂ Y := WeakSpace.map ι.toContinuousLinearMap
  have hext (φ : StrongDual ℂ X) : ∃ ψ : StrongDual ℂ Y, ∀ x : X, ψ (ι x) = φ x := by
    obtain ⟨ψ, hψ, -⟩ := exists_extension_norm_eq (LinearMap.range ι.toLinearMap)
      (φ.comp ι.equivRange.symm.toLinearIsometry.toContinuousLinearMap)
    refine ⟨ψ, fun x ↦ ?_⟩
    have hx : ι.equivRange.symm ⟨ι x, ⟨x, rfl⟩⟩ = x := ι.equivRange.symm_apply_apply x
    simpa [hx] using hψ ⟨ι x, ⟨x, rfl⟩⟩
  choose ψ hψ using hext
  let eX : WeakSpace ℂ X → (StrongDual ℂ X → ℂ) :=
    fun x φ ↦ WeakBilin.eval (topDualPairing ℂ X).flip φ x
  let H : WeakSpace ℂ Y → (StrongDual ℂ X → ℂ) :=
    fun y φ ↦ WeakBilin.eval (topDualPairing ℂ Y).flip (ψ φ) y
  have heX_emb : IsEmbedding eX :=
    Function.Injective.isEmbedding_induced fun x₁ x₂ h ↦
      (toWeakSpace ℂ X).symm.injective <|
        (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr fun φ ↦ congrFun h φ
  have hH_cont : Continuous H :=
    continuous_pi fun φ ↦ WeakBilin.eval_continuous (topDualPairing ℂ Y).flip (ψ φ)
  have hHW : H ∘ W = eX := by ext x φ; exact hψ φ ((toWeakSpace ℂ X).symm x)
  have hW_emb : IsEmbedding W := IsEmbedding.of_comp W.continuous hH_cont (hHW ▸ heX_emb)
  have hrange_eq : Set.range W = toWeakSpace ℂ Y '' Set.range ι := by
    ext y; constructor
    · rintro ⟨x, rfl⟩; exact ⟨ι ((toWeakSpace ℂ X).symm x), ⟨(toWeakSpace ℂ X).symm x, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨toWeakSpace ℂ X x, rfl⟩
  have hnorm_closed : IsClosed (Set.range ι) :=
    ι.isometry.isUniformInducing.isComplete_range.isClosed
  have hconv : Convex ℝ (Set.range ι) := ((LinearMap.range ι.toLinearMap).restrictScalars ℝ).convex
  have hweak_closed : IsClosed (Set.range W) := by
    rw [hrange_eq, ← hnorm_closed.closure_eq, hconv.toWeakSpace_closure ℂ]; exact isClosed_closure
  have hclosedEmb : IsClosedEmbedding W := ⟨hW_emb, hweak_closed⟩
  have himg : W '' (toWeakSpace ℂ X '' s) = toWeakSpace ℂ Y '' (ι '' s) := by
    ext y; constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨ι x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨toWeakSpace ℂ X x, ⟨x, hx, rfl⟩, rfl⟩
  have hsub : closure (toWeakSpace ℂ X '' s) ⊆ W ⁻¹' closure (toWeakSpace ℂ Y '' (ι '' s)) := by
    refine closure_minimal ?_ (isClosed_closure.preimage W.continuous)
    rw [← Set.image_subset_iff, himg]; exact subset_closure
  exact (hclosedEmb.isCompact_preimage hs).of_isClosed_subset isClosed_closure hsub

/-! ### 3. Lacunary Vector-Valued Bloch Maps into `ℓ_p(ℕ)` -/

/-- Lacunary holomorphic map on the complex unit disc into `ℓ_p(ℕ)` given by
`z ↦ ∑' k : ℕ, z ^ (2 ^ (k + 1)) • lp.single p k 1` on `ball 0 1` and `0` outside. -/
noncomputable def lacunaryLpMap (p : ℝ≥0∞) [Fact (1 ≤ p)] (z : ℂ) : lp (fun _ : ℕ ↦ ℂ) p :=
  (Metric.ball (0 : ℂ) 1).indicator
    (fun w ↦ ∑' k : ℕ, w ^ (2 ^ (k + 1)) • lp.single p k (1 : ℂ)) z

/-- Definitional expansion of `lacunaryLpMap`. -/
theorem lacunaryLpMap_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (z : ℂ) :
    lacunaryLpMap p z =
      (Metric.ball (0 : ℂ) 1).indicator
        (fun w ↦ ∑' k : ℕ, w ^ (2 ^ (k + 1)) • lp.single p k (1 : ℂ)) z := by rfl

/-- Evaluation of `lacunaryLpMap` inside the open unit disc `ball 0 1`. -/
theorem lacunaryLpMap_of_mem (p : ℝ≥0∞) [Fact (1 ≤ p)] {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    lacunaryLpMap p z = ∑' k : ℕ, z ^ (2 ^ (k + 1)) • lp.single p k (1 : ℂ) :=
  Set.indicator_of_mem hz _

/-- Outside the open unit disc `ball 0 1`, `lacunaryLpMap` vanishes. -/
theorem lacunaryLpMap_of_notMem (p : ℝ≥0∞) [Fact (1 ≤ p)] {z : ℂ}
    (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    lacunaryLpMap p z = 0 :=
  Set.indicator_of_notMem hz _

@[simp, grind =]
theorem lacunaryLpMap_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    lacunaryLpMap p 0 = 0 := by
  rw [lacunaryLpMap_of_mem p (mem_ball_self zero_lt_one)]
  have hpow (k : ℕ) : (0 : ℂ) ^ (2 ^ (k + 1)) = 0 := zero_pow (pow_ne_zero _ two_ne_zero)
  simp [hpow]

private lemma summable_lacunary_deriv_majorant {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    Summable (fun k : ℕ ↦ (2 : ℝ) ^ (k + 1) * R ^ (2 ^ (k + 1) - 1)) := by
  have h1R : 0 < 1 - R := sub_pos.mpr hR1
  refine summable_of_sum_range_le (c := 2 * R / (1 - R)) (fun k ↦ by positivity) fun N ↦ ?_
  rw [le_div_iff₀' h1R]; exact one_sub_mul_sum_range_lacunary_le hR0 hR1.le N

private lemma hasDerivAt_lacunaryLpMap_of_mem (p : ℝ≥0∞) [Fact (1 ≤ p)] {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (lacunaryLpMap p)
      (∑' k : ℕ, ((2 ^ (k + 1) : ℂ) * z ^ (2 ^ (k + 1) - 1)) • lp.single p k (1 : ℂ)) z := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  set R : ℝ := (‖z‖ + 1) / 2 with hR_def
  have hR0 : 0 ≤ R := by positivity
  have hR1 : R < 1 := by linarith
  have hzR : z ∈ Metric.ball (0 : ℂ) R := by rw [mem_ball_zero_iff]; linarith
  have h0R : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := by rw [mem_ball_zero_iff, norm_zero]; linarith
  have hp_pos : 0 < p := zero_lt_one.trans_le Fact.out
  let g (k : ℕ) (w : ℂ) : lp (fun _ : ℕ ↦ ℂ) p := w ^ (2 ^ (k + 1)) • lp.single p k (1 : ℂ)
  let g' (k : ℕ) (w : ℂ) : lp (fun _ : ℕ ↦ ℂ) p :=
    ((2 ^ (k + 1) : ℂ) * w ^ (2 ^ (k + 1) - 1)) • lp.single p k (1 : ℂ)
  have hg_deriv (k : ℕ) (w : ℂ) (_ : w ∈ Metric.ball (0 : ℂ) R) :
      HasDerivAt (g k) (g' k w) w := by
    simpa [g, g', Nat.cast_pow] using
      (hasDerivAt_pow (2 ^ (k + 1)) w).smul_const (lp.single (E := fun _ : ℕ ↦ ℂ) p k 1)
  have hg'_bound (k : ℕ) (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) R) :
      ‖g' k w‖ ≤ (2 : ℝ) ^ (k + 1) * R ^ (2 ^ (k + 1) - 1) := by
    have hwR : ‖w‖ ≤ R := (mem_ball_zero_iff.mp hw).le
    rw [norm_smul, lp.norm_single hp_pos, norm_one, mul_one, norm_mul, norm_pow,
      Complex.norm_pow, Complex.norm_ofNat]
    gcongr
  have hg0 : Summable (fun k : ℕ ↦ g k 0) := by
    have hzero (k : ℕ) : g k 0 = 0 := by simp [g, zero_pow (pow_ne_zero _ two_ne_zero)]
    simp_rw [hzero]; exact summable_zero
  have htsum := hasDerivAt_tsum_of_isPreconnected
    (summable_lacunary_deriv_majorant hR0 hR1)
    Metric.isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected
    hg_deriv hg'_bound h0R hg0 hzR
  refine htsum.congr_of_eventuallyEq ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
  exact (lacunaryLpMap_of_mem p hw).symm ▸ rfl

/-- The lacunary series `lacunaryLpMap p` is holomorphic on the open unit disc. -/
theorem differentiableOn_lacunaryLpMap (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    DifferentiableOn ℂ (lacunaryLpMap p) (Metric.ball (0 : ℂ) 1) :=
  fun _ hz ↦ (hasDerivAt_lacunaryLpMap_of_mem p hz).differentiableAt.differentiableWithinAt

/-- Term-by-term derivative expansion of `lacunaryLpMap p` on the open unit disc. -/
theorem deriv_lacunaryLpMap_of_mem (p : ℝ≥0∞) [Fact (1 ≤ p)] {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (lacunaryLpMap p) z =
      ∑' k : ℕ, ((2 ^ (k + 1) : ℂ) * z ^ (2 ^ (k + 1) - 1)) • lp.single p k (1 : ℂ) :=
  (hasDerivAt_lacunaryLpMap_of_mem p hz).deriv

/-- Normalized Bloch bound `(1 - ‖z‖ ^ 2) * ‖deriv (lacunaryLpMap p) z‖ ≤ 4` on the open unit
disc for every `p ≥ 1`. -/
theorem one_sub_sq_mul_norm_deriv_lacunaryLpMap_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) * ‖deriv (lacunaryLpMap p) z‖ ≤ 4 := by
  set r : ℝ := ‖z‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr1 : r < 1 := mem_ball_zero_iff.mp hz
  have hp_pos : 0 < p := zero_lt_one.trans_le Fact.out
  have h1r2 : 0 ≤ 1 - r ^ 2 := by nlinarith
  let g' (k : ℕ) : lp (fun _ : ℕ ↦ ℂ) p :=
    ((2 ^ (k + 1) : ℂ) * z ^ (2 ^ (k + 1) - 1)) • lp.single p k (1 : ℂ)
  have hg'_norm (k : ℕ) : ‖g' k‖ = (2 : ℝ) ^ (k + 1) * r ^ (2 ^ (k + 1) - 1) := by
    rw [norm_smul, lp.norm_single hp_pos, norm_one, mul_one, norm_mul, norm_pow,
      Complex.norm_pow, Complex.norm_ofNat]
  have hsum_norm : Summable (fun k : ℕ ↦ ‖g' k‖) := by
    simp_rw [hg'_norm]; exact summable_lacunary_deriv_majorant hr0 hr1
  have htsum_bound : ∑' k : ℕ, ‖g' k‖ ≤ 2 * r / (1 - r) := by
    simp_rw [hg'_norm]
    refine Real.tsum_le_of_sum_range_le (fun k ↦ by positivity) fun N ↦ ?_
    rw [le_div_iff₀' (sub_pos.mpr hr1)]; exact one_sub_mul_sum_range_lacunary_le hr0 hr1.le N
  rw [deriv_lacunaryLpMap_of_mem p hz]
  calc
    (1 - r ^ 2) * ‖∑' k : ℕ, g' k‖
        ≤ (1 - r ^ 2) * (∑' k : ℕ, ‖g' k‖) := by gcongr; exact norm_tsum_le_tsum_norm hsum_norm
    _ ≤ (1 - r ^ 2) * (2 * r / (1 - r)) := by gcongr
    _ = 2 * r * (1 + r) := by field_simp [(sub_pos.mpr hr1).ne']; ring
    _ ≤ 4 := by nlinarith

/-- The Bloch range `{(1 - ‖z‖²) • deriv (lacunaryLpMap p) z : z ∈ ball 0 1}` of
`lacunaryLpMap p` inside `ℓ_p(ℕ)`. -/
def lacunaryBlochRange (p : ℝ≥0∞) [Fact (1 ≤ p)] : Set (lp (fun _ : ℕ ↦ ℂ) p) :=
  {x | ∃ z ∈ Metric.ball (0 : ℂ) 1, ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) • deriv (lacunaryLpMap p) z = x}

/-- Definitional expansion of `lacunaryBlochRange`. -/
theorem lacunaryBlochRange_def (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    lacunaryBlochRange p =
      {x | ∃ z ∈ Metric.ball (0 : ℂ) 1,
        ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) • deriv (lacunaryLpMap p) z = x} := by rfl

@[simp, grind =]
theorem mem_lacunaryBlochRange_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] {x : lp (fun _ : ℕ ↦ ℂ) p} :
    x ∈ lacunaryBlochRange p ↔
      ∃ z ∈ Metric.ball (0 : ℂ) 1, ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) • deriv (lacunaryLpMap p) z = x := by
  rfl

private lemma deriv_lacunaryLpMap_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (k : ℕ) :
    deriv (lacunaryLpMap p) z k = (2 ^ (k + 1) : ℂ) * z ^ (2 ^ (k + 1) - 1) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le Fact.out
  let g' (j : ℕ) : lp (fun _ : ℕ ↦ ℂ) p :=
    ((2 ^ (j + 1) : ℂ) * z ^ (2 ^ (j + 1) - 1)) • lp.single p j (1 : ℂ)
  have hsum : Summable g' := .of_norm <| by
    have hnorm (j : ℕ) : ‖g' j‖ = (2 : ℝ) ^ (j + 1) * ‖z‖ ^ (2 ^ (j + 1) - 1) := by
      rw [norm_smul, lp.norm_single hp_pos, norm_one, mul_one, norm_mul, norm_pow,
        Complex.norm_pow, Complex.norm_ofNat]
    simp_rw [hnorm]
    exact summable_lacunary_deriv_majorant (norm_nonneg z) (mem_ball_zero_iff.mp hz)
  have heval := (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) p k).map_tsum hsum
  rw [deriv_lacunaryLpMap_of_mem p hz]
  change lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) p k (∑' j : ℕ, g' j) = _
  rw [heval]
  have hcoord (j : ℕ) : lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) p k (g' j) =
      if j = k then (2 ^ (k + 1) : ℂ) * z ^ (2 ^ (k + 1) - 1) else 0 := by
    by_cases hjk : j = k
    · subst hjk; simp [g', lp.evalCLM]
    · simp [g', lp.evalCLM, hjk]
  simp_rw [hcoord, tsum_ite_eq]

private noncomputable def lacunaryRadius (m : ℕ) : ℝ := Real.sqrt (1 - (1 / 2 : ℝ) ^ (m + 1))

private lemma lacunaryRadius_nonneg (m : ℕ) : 0 ≤ lacunaryRadius m := Real.sqrt_nonneg _

private lemma lacunaryRadius_lt_one (m : ℕ) : lacunaryRadius m < 1 := by
  rw [lacunaryRadius, Real.sqrt_lt' zero_lt_one]
  have : 0 < (1 / 2 : ℝ) ^ (m + 1) := by positivity
  linarith

private lemma lacunaryRadius_mem_ball (m : ℕ) :
    (lacunaryRadius m : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (lacunaryRadius_nonneg m)]
  exact lacunaryRadius_lt_one m

private lemma one_sub_lacunaryRadius_sq (m : ℕ) :
    1 - ‖(lacunaryRadius m : ℂ)‖ ^ 2 = (1 / 2 : ℝ) ^ (m + 1) := by
  have h1 : 0 ≤ 1 - (1 / 2 : ℝ) ^ (m + 1) := by
    have : (1 / 2 : ℝ) ^ (m + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    linarith
  rw [Complex.norm_real, Real.norm_of_nonneg (lacunaryRadius_nonneg m),
    lacunaryRadius, Real.sq_sqrt h1]
  ring

private noncomputable def lacunaryBlochSeq (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℕ) :
    lp (fun _ : ℕ ↦ ℂ) p :=
  ((1 - ‖(lacunaryRadius m : ℂ)‖ ^ 2 : ℝ) : ℂ) •
    deriv (lacunaryLpMap p) (lacunaryRadius m : ℂ)

private lemma lacunaryBlochSeq_mem (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℕ) :
    lacunaryBlochSeq p m ∈ lacunaryBlochRange p :=
  ⟨(lacunaryRadius m : ℂ), lacunaryRadius_mem_ball m, rfl⟩

private lemma lacunaryBlochSeq_apply_eq (p : ℝ≥0∞) [Fact (1 ≤ p)] (m k : ℕ) :
    lacunaryBlochSeq p m k =
      (((1 / 2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (k + 1) *
        lacunaryRadius m ^ (2 ^ (k + 1) - 1) : ℝ) : ℂ) := by
  change ((1 - ‖(lacunaryRadius m : ℂ)‖ ^ 2 : ℝ) : ℂ) *
      deriv (lacunaryLpMap p) (lacunaryRadius m : ℂ) k = _
  rw [one_sub_lacunaryRadius_sq m, deriv_lacunaryLpMap_apply p (lacunaryRadius_mem_ball m) k]
  push_cast; ring

private lemma half_le_lacunaryBlochSeq_diag_re (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℕ) :
    (1 / 2 : ℝ) ≤ (lacunaryBlochSeq p m m).re := by
  rw [lacunaryBlochSeq_apply_eq, Complex.ofReal_re]
  have hcancel : (1 / 2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1) = 1 := by rw [← mul_pow]; norm_num
  rw [hcancel, one_mul]
  have hpow : (lacunaryRadius m ^ 2) ^ (2 ^ m) ≤ lacunaryRadius m ^ (2 ^ (m + 1) - 1) := by
    rw [← pow_mul, ← pow_succ']
    exact pow_le_pow_of_le_one (lacunaryRadius_nonneg m) (lacunaryRadius_lt_one m).le
      (Nat.sub_le _ _)
  have hsq : lacunaryRadius m ^ 2 = 1 - (1 / 2 : ℝ) ^ (m + 1) := by
    have : (1 / 2 : ℝ) ^ (m + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    exact Real.sq_sqrt (by linarith)
  exact (hsq ▸ half_le_one_sub_half_pow_two_pow m).trans hpow

private lemma tendsto_lacunaryBlochSeq_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) :
    Tendsto (fun m : ℕ ↦ lacunaryBlochSeq p m k) atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun m : ℕ ↦ ((2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ m)
    (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) ?_
  · have hr_nn := lacunaryRadius_nonneg m
    rw [sub_zero, lacunaryBlochSeq_apply_eq, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have hpow : lacunaryRadius m ^ (2 ^ (k + 1) - 1) ≤ 1 :=
      pow_le_one₀ hr_nn (lacunaryRadius_lt_one m).le
    calc
      (1 / 2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (k + 1) * lacunaryRadius m ^ (2 ^ (k + 1) - 1)
          ≤ (1 / 2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (k + 1) * 1 := by gcongr
      _ = ((2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ m := by rw [pow_succ]; ring
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul ((2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ))

/-- The Bloch range of `lacunaryLpMap 1` is not relatively weakly compact in `ℓ_1(ℕ)`. -/
theorem not_isCompact_closure_weak_lacunaryBlochRange_one :
    ¬ IsCompact (closure (toWeakSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) '' lacunaryBlochRange 1)) := by
  intro hK
  obtain ⟨x, σ, hσ, hlim⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hK (lacunaryBlochSeq_mem 1)
  have heval := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim
  have hx0 : x = 0 := by
    ext k
    exact tendsto_nhds_unique (heval (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 1 k))
      ((tendsto_lacunaryBlochSeq_apply 1 k).comp hσ.tendsto_atTop)
  have hsum_mem (y : lp (fun _ : ℕ ↦ ℂ) 1) : Summable (fun k : ℕ ↦ y k) :=
    .of_norm (by simpa using (lp.memℓp y).summable (by simp : 0 < (1 : ℝ≥0∞).toReal))
  have hsum_norm (y : lp (fun _ : ℕ ↦ ℂ) 1) : ‖∑' k : ℕ, y k‖ ≤ 1 * ‖y‖ := by
    have h1 := norm_tsum_le_tsum_norm (hsum_mem y).norm
    have h2 := lp.norm_rpow_eq_tsum (by simp : 0 < (1 : ℝ≥0∞).toReal) y
    simp only [ENNReal.toReal_one, Real.rpow_one] at h2; linarith
  let sumₗ : lp (fun _ : ℕ ↦ ℂ) 1 →ₗ[ℂ] ℂ :=
    { toFun := fun y ↦ ∑' k : ℕ, y k
      map_add' := fun y₁ y₂ ↦ (hsum_mem y₁).tsum_add (hsum_mem y₂)
      map_smul' := fun c y ↦ (hsum_mem y).tsum_const_smul c }
  let sumCLM : StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 1) := sumₗ.mkContinuous 1 hsum_norm
  have hsum_ge (m : ℕ) : (1 / 2 : ℝ) ≤ ‖sumCLM (lacunaryBlochSeq 1 m)‖ := by
    have hre_sum : (sumCLM (lacunaryBlochSeq 1 m)).re =
        ∑' k : ℕ, (lacunaryBlochSeq 1 m k).re :=
      Complex.reCLM.map_tsum (hsum_mem (lacunaryBlochSeq 1 m))
    have hre_nn (k : ℕ) : 0 ≤ (lacunaryBlochSeq 1 m k).re := by
      have := lacunaryRadius_nonneg m
      rw [lacunaryBlochSeq_apply_eq, Complex.ofReal_re]; positivity
    have hre_summable : Summable (fun k : ℕ ↦ (lacunaryBlochSeq 1 m k).re) :=
      Complex.reCLM.summable (hsum_mem (lacunaryBlochSeq 1 m))
    have hle_re : (1 / 2 : ℝ) ≤ (sumCLM (lacunaryBlochSeq 1 m)).re := by
      rw [hre_sum]
      exact (half_le_lacunaryBlochSeq_diag_re 1 m).trans
        (hre_summable.le_tsum m fun k _ ↦ hre_nn k)
    exact hle_re.trans (Complex.re_le_norm _)
  have htend_zero : Tendsto (fun n ↦ ‖sumCLM (lacunaryBlochSeq 1 (σ n))‖) atTop (𝓝 0) := by
    have h := (heval sumCLM).norm; rwa [hx0, map_zero, norm_zero] at h
  linarith [ge_of_tendsto' htend_zero fun n ↦ hsum_ge (σ n)]

/-- The Bloch range of `lacunaryLpMap 2` is not relatively norm-compact in the reflexive space
`ℓ_2(ℕ)`. -/
theorem not_isCompact_closure_lacunaryBlochRange_two :
    ¬ IsCompact (closure (lacunaryBlochRange 2)) := by
  intro hK
  obtain ⟨x, -, σ, hσ, hlim⟩ :=
    hK.isSeqCompact (fun m ↦ subset_closure (lacunaryBlochSeq_mem 2 m))
  have hx0 : x = 0 := by
    ext k
    exact tendsto_nhds_unique
      (((lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 k).continuous.tendsto x).comp hlim)
      ((tendsto_lacunaryBlochSeq_apply 2 k).comp hσ.tendsto_atTop)
  have hnorm_ge (m : ℕ) : (1 / 2 : ℝ) ≤ ‖lacunaryBlochSeq 2 m‖ :=
    (half_le_lacunaryBlochSeq_diag_re 2 m).trans <|
      (Complex.re_le_norm _).trans (lp.norm_apply_le_norm (by simp) (lacunaryBlochSeq 2 m) m)
  have htend_zero : Tendsto (fun n ↦ ‖lacunaryBlochSeq 2 (σ n)‖) atTop (𝓝 0) := by
    have h := hlim.norm; rwa [hx0, norm_zero] at h
  linarith [ge_of_tendsto' htend_zero fun n ↦ hnorm_ge (σ n)]

/-! ### 4. Finite-Partition Contractions `L_q(μ) → ℓ_q(ℕ)`, Littlewood Interpolation, and
Geometric Measure Mixtures -/

private lemma enorm_setAvg_rpow_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    {B : Set Ω} (hB_pos : 0 < μ.real B) (φ : Lp ℂ q μ) :
    ‖(((μ.real B) ^ (1 / q.toReal - 1) : ℝ) : ℂ) * ∫ ω in B, φ ω ∂μ‖ₑ ^ q.toReal ≤
      ∫⁻ ω in B, ‖φ ω‖ₑ ^ q.toReal ∂μ := by
  set r : ℝ := q.toReal
  have hr1 : 1 ≤ r := by simpa [r] using ENNReal.toReal_mono hq (Fact.out : (1 : ℝ≥0∞) ≤ q)
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hB_ne_top : μ B ≠ ∞ := measure_ne_top μ B
  have hB_ne_zero : μ B ≠ 0 := fun h0 ↦ by simp [Measure.real, h0] at hB_pos
  have hhold := ENNReal.lintegral_mul_norm_pow_le (μ := μ.restrict B)
    (f := fun ω ↦ ‖φ ω‖ₑ ^ r) (g := fun _ ↦ (1 : ℝ≥0∞))
    (((Lp.memLp φ).aestronglyMeasurable.eNorm.pow_const r).restrict)
    aemeasurable_const (by positivity) (sub_nonneg.mpr (div_le_one_of_le₀ hr1 hr_pos.le))
    (add_sub_cancel (1 / r) 1)
  have hfg : (∫⁻ ω in B, (‖φ ω‖ₑ ^ r) ^ (1 / r) * (1 : ℝ≥0∞) ^ (1 - 1 / r) ∂μ) =
      ∫⁻ ω in B, ‖φ ω‖ₑ ∂μ := lintegral_congr fun ω ↦ by
    rw [ENNReal.one_rpow, mul_one, ← ENNReal.rpow_mul, mul_one_div_cancel hr_pos.ne',
      ENNReal.rpow_one]
  rw [hfg, lintegral_const, one_mul, Measure.restrict_apply_univ] at hhold
  have hrpow := ENNReal.rpow_le_rpow hhold hr_pos.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one, ← ENNReal.rpow_mul,
    show (1 - 1 / r) * r = r - 1 by field_simp [hr_pos.ne']] at hrpow
  have hint_le : ‖∫ ω in B, φ ω ∂μ‖ₑ ^ r ≤ (∫⁻ ω in B, ‖φ ω‖ₑ ^ r ∂μ) * (μ B) ^ (r - 1) :=
    (ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm _) hr_pos.le).trans hrpow
  have hc_enorm : ‖(((μ.real B) ^ (1 / r - 1) : ℝ) : ℂ)‖ₑ ^ r = (μ B) ^ (1 - r) := by
    have hc_nn : 0 ≤ (μ.real B) ^ (1 / r - 1) := Real.rpow_nonneg hB_pos.le _
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hc_nn,
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hB_pos _),
      ← Real.rpow_mul hB_pos.le, show (1 / r - 1) * r = 1 - r by field_simp [hr_pos.ne'],
      ← ENNReal.ofReal_rpow_of_pos hB_pos, measureReal_def, ENNReal.ofReal_toReal hB_ne_top]
  rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le, hc_enorm]
  calc
    (μ B) ^ (1 - r) * ‖∫ ω in B, φ ω ∂μ‖ₑ ^ r
        ≤ (μ B) ^ (1 - r) * ((∫⁻ ω in B, ‖φ ω‖ₑ ^ r ∂μ) * (μ B) ^ (r - 1)) := by gcongr
    _ = ((μ B) ^ (1 - r) * (μ B) ^ (r - 1)) * ∫⁻ ω in B, ‖φ ω‖ₑ ^ r ∂μ := by ring
    _ = ∫⁻ ω in B, ‖φ ω‖ₑ ^ r ∂μ := by
          rw [← ENNReal.rpow_add _ _ hB_ne_zero hB_ne_top,
            show (1 - r) + (r - 1) = 0 by ring, ENNReal.rpow_zero, one_mul]

private lemma le_of_ofReal_rpow_le {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 < r)
    (h : ENNReal.ofReal (a ^ r) ≤ ENNReal.ofReal (b ^ r)) : a ≤ b := by
  have hp : a ^ r ≤ b ^ r := (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hb r)).mp h
  calc
    a = (a ^ r) ^ r⁻¹ := (Real.rpow_rpow_inv ha hr.ne').symm
    _ ≤ (b ^ r) ^ r⁻¹ := Real.rpow_le_rpow (Real.rpow_nonneg ha r) hp (by positivity)
    _ = b := Real.rpow_rpow_inv hb hr.ne'

private lemma exists_contractive_lp_isom_simpleFunc {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    {n : ℕ} (s : Fin n → SimpleFunc Ω ℂ) (hs_mem : ∀ i, MemLp (s i) q μ) :
    ∃ U : Lp ℂ q μ →L[ℂ] lp (fun _ : ℕ ↦ ℂ) q,
      ‖U‖ ≤ 1 ∧ ∀ i : Fin n, ‖U ((hs_mem i).toLp (s i))‖ = ‖(hs_mem i).toLp (s i)‖ := by
  classical
  let g (i : Fin n) : Lp ℂ q μ := (hs_mem i).toLp (s i)
  let S : SimpleFunc Ω (Fin n → ℂ) :=
    { toFun := fun ω i ↦ s i ω
      measurableSet_fiber' := fun v ↦ by
        have hfib : ((fun ω i ↦ s i ω) ⁻¹' {v}) = ⋂ i : Fin n, s i ⁻¹' {v i} := by
          ext ω; simp [funext_iff]
        exact hfib ▸ MeasurableSet.iInter fun i ↦ (s i).measurableSet_fiber (v i)
      finite_range' :=
        (Set.Finite.pi fun i : Fin n ↦ (s i).finite_range).subset fun _ ⟨ω, hω⟩ i _ ↦
          ⟨ω, congrFun hω i⟩ }
  let P : Finset (Fin n → ℂ) := S.range.filter (fun v ↦ 0 < μ.real (S ⁻¹' {v}))
  let m : ℕ := P.card
  let e : Fin m ≃ P := P.equivFin.symm
  let A (j : Fin m) : Set Ω := S ⁻¹' {(e j).1}
  have hA_meas (j : Fin m) : MeasurableSet (A j) := S.measurableSet_fiber (e j).1
  have hA_pos (j : Fin m) : 0 < μ.real (A j) := (Finset.mem_filter.mp (e j).2).2
  have hA_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m))) A := fun j₁ _ j₂ _ hj ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦ hj (e.injective (Subtype.ext (h1.symm.trans h2)))
  have hA_compl : μ (⋃ j ∈ (Finset.univ : Finset (Fin m)), A j)ᶜ = 0 := by
    let Z : Finset (Fin n → ℂ) := S.range.filter (fun v ↦ ¬ 0 < μ.real (S ⁻¹' {v}))
    have hsub : (⋃ j ∈ (Finset.univ : Finset (Fin m)), A j)ᶜ ⊆ ⋃ v ∈ Z, S ⁻¹' {v} := by
      intro ω hω
      have hmr : S ω ∈ S.range := SimpleFunc.mem_range_self S ω
      by_cases hp : 0 < μ.real (S ⁻¹' {S ω})
      · exact False.elim <| hω <| Set.mem_iUnion₂.mpr
          ⟨e.symm ⟨S ω, Finset.mem_filter.mpr ⟨hmr, hp⟩⟩, Finset.mem_univ _, by simp [A]⟩
      · exact Set.mem_iUnion₂.mpr ⟨S ω, Finset.mem_filter.mpr ⟨hmr, hp⟩, rfl⟩
    refine measure_mono_null hsub ((measure_biUnion_null_iff Z.countable_toSet).mpr fun v hv ↦ ?_)
    have hv0 : μ.real (S ⁻¹' {v}) = 0 :=
      le_antisymm (le_of_not_gt (Finset.mem_filter.mp hv).2) measureReal_nonneg
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hv0
    exact hv0.resolve_right (measure_ne_top μ _)
  set r : ℝ := q.toReal
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hr1 : 1 ≤ r := by simpa [r] using ENNReal.toReal_mono hq (Fact.out : (1 : ℝ≥0∞) ≤ q)
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hLp_lint (φ : Lp ℂ q μ) : ∫⁻ ω, ‖φ ω‖ₑ ^ r ∂μ = ENNReal.ofReal (‖φ‖ ^ r) := by
    rw [Lp.norm_def, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hr_pos.le,
      ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top φ).ne,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq (Lp.memLp φ).aestronglyMeasurable,
      ← ENNReal.rpow_mul, one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one]
  let Lₗ (j : Fin m) : Lp ℂ q μ →ₗ[ℂ] ℂ :=
    { toFun := fun φ ↦ (((μ.real (A j)) ^ (1 / r - 1) : ℝ) : ℂ) * ∫ ω in A j, φ ω ∂μ
      map_add' := fun φ₁ φ₂ ↦ by
        have hae : ∀ᵐ ω ∂(μ.restrict (A j)), (φ₁ + φ₂ : Lp ℂ q μ) ω = φ₁ ω + φ₂ ω :=
          ae_restrict_of_ae (Lp.coeFn_add φ₁ φ₂)
        rw [integral_congr_ae hae, integral_add (((Lp.memLp φ₁).integrable Fact.out).integrableOn)
          (((Lp.memLp φ₂).integrable Fact.out).integrableOn), mul_add]
      map_smul' := fun c φ ↦ by
        have hae : ∀ᵐ ω ∂(μ.restrict (A j)), (c • φ : Lp ℂ q μ) ω = c • φ ω :=
          ae_restrict_of_ae (Lp.coeFn_smul c φ)
        rw [integral_congr_ae hae, integral_smul, smul_eq_mul, RingHom.id_apply, smul_eq_mul]
        ring }
  have hL_bound (j : Fin m) (φ : Lp ℂ q μ) : ‖Lₗ j φ‖ ≤ 1 * ‖φ‖ := by
    rw [one_mul]
    refine le_of_ofReal_rpow_le (norm_nonneg _) (norm_nonneg _) hr_pos ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr_pos.le, ofReal_norm]
    exact (enorm_setAvg_rpow_le μ hq (hA_pos j) φ).trans
      ((setLIntegral_univ _ ▸ lintegral_mono_set (Set.subset_univ (A j))).trans_eq (hLp_lint φ))
  let L (j : Fin m) : Lp ℂ q μ →L[ℂ] ℂ := (Lₗ j).mkContinuous 1 (hL_bound j)
  let U : Lp ℂ q μ →L[ℂ] lp (fun _ : ℕ ↦ ℂ) q :=
    ∑ j : Fin m, (lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ ℂ) q j.1).comp (L j)
  have hU_rpow (φ : Lp ℂ q μ) : ‖U φ‖ ^ r = ∑ j : Fin m, ‖L j φ‖ ^ r := by
    have hU_eq : U φ = ∑ k ∈ Finset.range m,
        lp.single q k (if hk : k < m then L ⟨k, hk⟩ φ else 0) := by
      simp only [U, sum_apply, ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply]
      rw [← Fin.sum_univ_eq_sum_range
        (fun k ↦ lp.single q k (if hk : k < m then L ⟨k, hk⟩ φ else 0))]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]
    rw [hU_eq, lp.norm_sum_single hr_pos
      (fun k ↦ if hk : k < m then L ⟨k, hk⟩ φ else 0) (Finset.range m),
      ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt, r]
  have hU_le_one : ‖U‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ ↦ ?_
    rw [one_mul]
    refine le_of_ofReal_rpow_le (norm_nonneg _) (norm_nonneg _) hr_pos ?_
    rw [hU_rpow φ, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    have ht (j : Fin m) : ENNReal.ofReal (‖L j φ‖ ^ r) = ‖Lₗ j φ‖ₑ ^ r := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr_pos.le, ofReal_norm]; rfl
    simp_rw [ht]
    calc
      (∑ j : Fin m, ‖Lₗ j φ‖ₑ ^ r)
          ≤ ∑ j ∈ (Finset.univ : Finset (Fin m)), ∫⁻ ω in A j, ‖φ ω‖ₑ ^ r ∂μ :=
            Finset.sum_le_sum fun j _ ↦ enorm_setAvg_rpow_le μ hq (hA_pos j) φ
      _ = ∫⁻ ω in (⋃ j ∈ (Finset.univ : Finset (Fin m)), A j), ‖φ ω‖ₑ ^ r ∂μ :=
            (lintegral_biUnion_finset hA_disj (fun j _ ↦ hA_meas j) _).symm
      _ ≤ ∫⁻ ω in Set.univ, ‖φ ω‖ₑ ^ r ∂μ := lintegral_mono_set (Set.subset_univ _)
      _ = ENNReal.ofReal (‖φ‖ ^ r) := by rw [Measure.restrict_univ, hLp_lint φ]
  refine ⟨U, hU_le_one, fun i ↦ ?_⟩
  have hgi_ae : ⇑(g i) =ᵐ[μ] ⇑(s i) := MemLp.coeFn_toLp (hs_mem i)
  have hterm_isom (j : Fin m) :
      ENNReal.ofReal (‖L j (g i)‖ ^ r) = ∫⁻ ω in A j, ‖s i ω‖ₑ ^ r ∂μ := by
    have hint_eq : ∫ ω in A j, g i ω ∂μ = μ.real (A j) • ((e j).1 i) := by
      have hae_A : ∀ᵐ ω ∂μ, ω ∈ A j → g i ω = (e j).1 i := by
        filter_upwards [hgi_ae] with ω hω hmem; exact hω.trans (congrFun hmem i)
      rw [setIntegral_congr_ae (hA_meas j) hae_A, setIntegral_const]
    have hLj_norm : ‖L j (g i)‖ = (μ.real (A j)) ^ (1 / r) * ‖(e j).1 i‖ := by
      change ‖(((μ.real (A j)) ^ (1 / r - 1) : ℝ) : ℂ) * ∫ ω in A j, g i ω ∂μ‖ = _
      rw [hint_eq, real_smul, ← mul_assoc, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (hA_pos j).le _), Complex.norm_real,
        Real.norm_of_nonneg (hA_pos j).le]
      congr 1
      rw [← Real.rpow_add_one (hA_pos j).ne', show 1 / r - 1 + 1 = 1 / r by ring]
    have hnorm_rpow : ‖L j (g i)‖ ^ r = μ.real (A j) * ‖(e j).1 i‖ ^ r := by
      rw [hLj_norm, Real.mul_rpow (Real.rpow_nonneg (hA_pos j).le _) (norm_nonneg _),
        ← Real.rpow_mul (hA_pos j).le, one_div_mul_cancel hr_pos.ne', Real.rpow_one]
    have hconst_lint : ∫⁻ ω in A j, ‖s i ω‖ₑ ^ r ∂μ = μ (A j) * ‖(e j).1 i‖ₑ ^ r := by
      have hcongr : EqOn (fun ω ↦ ‖s i ω‖ₑ ^ r) (fun _ ↦ ‖(e j).1 i‖ₑ ^ r) (A j) := fun ω hω ↦ by
        have hSω : S ω = (e j).1 := hω
        dsimp; rw [← congrFun hSω i]; rfl
      rw [setLIntegral_congr_fun (hA_meas j) hcongr, lintegral_const,
        Measure.restrict_apply_univ, mul_comm]
    rw [hnorm_rpow, hconst_lint, ENNReal.ofReal_mul (hA_pos j).le, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top μ (A j)),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr_pos.le, ofReal_norm]
  have hU_rpow_eq : ENNReal.ofReal (‖U (g i)‖ ^ r) = ENNReal.ofReal (‖g i‖ ^ r) := by
    have hU_meas : MeasurableSet (⋃ j ∈ (Finset.univ : Finset (Fin m)), A j) :=
      Finset.measurableSet_biUnion _ fun j _ ↦ hA_meas j
    have hcompl_zero : ∫⁻ ω in (⋃ j ∈ (Finset.univ : Finset (Fin m)), A j)ᶜ,
        ‖s i ω‖ₑ ^ r ∂μ = 0 := by
      rw [Measure.restrict_eq_zero.mpr hA_compl, lintegral_zero_measure]
    have hae_rpow : (fun ω ↦ ‖s i ω‖ₑ ^ r) =ᵐ[μ] (fun ω ↦ ‖g i ω‖ₑ ^ r) := by
      filter_upwards [hgi_ae] with ω hω; rw [hω]
    rw [hU_rpow (g i),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    simp_rw [hterm_isom]
    rw [← lintegral_biUnion_finset hA_disj (fun j _ ↦ hA_meas j),
      ← add_zero (∫⁻ ω in ⋃ j ∈ Finset.univ, A j, ‖s i ω‖ₑ ^ r ∂μ), ← hcompl_zero,
      lintegral_add_compl (fun ω ↦ ‖s i ω‖ₑ ^ r) hU_meas,
      lintegral_congr_ae hae_rpow, hLp_lint (g i)]
  exact le_antisymm
    (le_of_ofReal_rpow_le (norm_nonneg _) (norm_nonneg _) hr_pos hU_rpow_eq.le)
    (le_of_ofReal_rpow_le (norm_nonneg _) (norm_nonneg _) hr_pos hU_rpow_eq.ge)

/-- Every finite family in `L_q(μ)` (`1 ≤ q < ∞`) on a finite measure space admits a norm-at-most-1
continuous linear map `U : L_q(μ) →L[ℂ] ℓ_q(ℕ)` that is `(1 + ε)`-isometric on each member of the
family. -/
theorem exists_contractive_lp_approx_of_mem_Lp {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    {n : ℕ} (f : Fin n → Lp ℂ q μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Lp ℂ q μ →L[ℂ] lp (fun _ : ℕ ↦ ℂ) q,
      ‖U‖ ≤ 1 ∧ ∀ i : Fin n, ‖f i‖ ≤ (1 + ε) * ‖U (f i)‖ := by
  classical
  by_cases hzero : ∀ i : Fin n, ‖f i‖ = 0
  · exact ⟨0, by simp, fun i ↦ by simp [hzero i]⟩
  push Not at hzero
  obtain ⟨i₀, hi₀_ne⟩ := hzero
  let S_pos : Finset (Fin n) := Finset.univ.filter (fun i ↦ 0 < ‖f i‖)
  have hS_ne : S_pos.Nonempty :=
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, (norm_nonneg (f i₀)).lt_of_ne' hi₀_ne⟩⟩
  set m_min : ℝ := S_pos.inf' hS_ne (fun i ↦ ‖f i‖)
  have hm_pos : 0 < m_min := (Finset.lt_inf'_iff _).mpr fun i hi ↦ (Finset.mem_filter.mp hi).2
  set δ : ℝ := ε * m_min / (4 * (1 + ε)) with hδ_def
  have hδ_pos : 0 < δ := by positivity
  have happrox (i : Fin n) :
      ∃ s : SimpleFunc Ω ℂ, eLpNorm (⇑(f i) - ⇑s) q μ < ENNReal.ofReal δ ∧ MemLp s q μ :=
    (Lp.memLp (f i)).exists_simpleFunc_eLpNorm_sub_lt hq (ENNReal.ofReal_pos.mpr hδ_pos).ne'
  choose s hs_err hs_mem using happrox
  let g (i : Fin n) : Lp ℂ q μ := (hs_mem i).toLp (s i)
  have hfg_dist (i : Fin n) : ‖f i - g i‖ ≤ δ := by
    have hae : ⇑(f i - g i) =ᵐ[μ] ⇑(f i) - ⇑(s i) :=
      (Lp.coeFn_sub (f i) (g i)).trans (.sub .rfl (MemLp.coeFn_toLp (hs_mem i)))
    rw [Lp.norm_def, eLpNorm_congr_ae hae, ← ENNReal.toReal_ofReal hδ_pos.le]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hs_err i).le
  obtain ⟨U, hU_le_one, hU_isom⟩ := exists_contractive_lp_isom_simpleFunc μ hq s hs_mem
  refine ⟨U, hU_le_one, fun i ↦ ?_⟩
  by_cases hfi0 : ‖f i‖ = 0
  · rw [hfi0]; positivity
  · have hm_le : m_min ≤ ‖f i‖ := Finset.inf'_le _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, (norm_nonneg (f i)).lt_of_ne' hfi0⟩)
    have h1 : ‖f i‖ ≤ ‖g i‖ + ‖f i - g i‖ := by
      simpa [sub_add_cancel] using norm_add_le (g i) (f i - g i)
    have h2 : ‖g i‖ ≤ ‖U (f i)‖ + ‖U (g i - f i)‖ := by
      rw [← hU_isom i, show U (g i) = U (f i) + U (g i - f i) by rw [← map_add, add_sub_cancel]]
      exact norm_add_le _ _
    have h3 : ‖U (g i - f i)‖ ≤ δ := by
      calc ‖U (g i - f i)‖ ≤ ‖U‖ * ‖g i - f i‖ := U.le_opNorm _
        _ ≤ 1 * ‖f i - g i‖ := by rw [norm_sub_rev]; gcongr
        _ ≤ δ := by linarith [hfg_dist i]
    have hδ_bound : 2 * (1 + ε) * δ ≤ ε * ‖f i‖ := by
      have : 2 * (1 + ε) * δ = (1 / 2 : ℝ) * ε * m_min := by
        rw [hδ_def]; field_simp [(show (1 + ε) ≠ 0 by linarith)]; ring
      nlinarith
    nlinarith [hfg_dist i]

private lemma littlewood_theta_mem_Ioo {p q : ℝ} (hp : 1 < p) (hpq : p < q) :
    (1 / p - 1 / q) / (1 - 1 / q) ∈ Set.Ioo 0 1 ∧
      1 / p = (1 / p - 1 / q) / (1 - 1 / q) +
        (1 - (1 / p - 1 / q) / (1 - 1 / q)) / q := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq1 : 1 < q := hp.trans hpq
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hinv_pq : 1 / q < 1 / p := one_div_lt_one_div_of_lt hp0 hpq
  have hinv_p1 : 1 / p < 1 := (div_lt_one hp0).mpr hp
  have hden : 0 < 1 - 1 / q := sub_pos.mpr ((div_lt_one hq0).mpr hq1)
  refine ⟨⟨div_pos (sub_pos.mpr hinv_pq) hden, (div_lt_one hden).mpr (by linarith)⟩, ?_⟩
  field_simp [hp0.ne', hq0.ne', hden.ne']; ring

/-- **Littlewood's $L_p$ interpolation inequality** for bounded nonnegative measurable functions on
a finite measure space: for `1 < p < q` and `θ = (1 / p - 1 / q) / (1 - 1 / q)`,
`(∫ φ ^ p ∂μ) ^ (1 / p) ≤ (∫ φ ∂μ) ^ θ * ((∫ φ ^ q ∂μ) ^ (1 / q)) ^ (1 - θ)`. -/
theorem rpow_integral_rpow_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {p q θ : ℝ} (hp : 1 < p) (hpq : p < q)
    (hθ : θ = (1 / p - 1 / q) / (1 - 1 / q))
    {φ : Ω → ℝ} (hφ_meas : AEMeasurable φ μ) (hφ_nn : ∀ ω, 0 ≤ φ ω)
    {M : ℝ} (hφ_bdd : ∀ ω, φ ω ≤ M) :
    (∫ ω, φ ω ^ p ∂μ) ^ (1 / p) ≤
      (∫ ω, φ ω ∂μ) ^ θ * ((∫ ω, φ ω ^ q ∂μ) ^ (1 / q)) ^ (1 - θ) := by
  obtain ⟨⟨hθ0, hθ1⟩, hpθ⟩ := hθ ▸ littlewood_theta_mem_Ioo hp hpq
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := hp0.trans hpq
  set α : ℝ := p * θ
  set β : ℝ := 1 - α
  have hα0 : 0 < α := mul_pos hp0 hθ0
  have hβ_eq : β = p * (1 - θ) / q := by
    have hm := congrArg (p * ·) hpθ
    have : α + p * (1 - θ) / q = 1 := by field_simp [hp0.ne', hq0.ne'] at hm ⊢; linarith
    linarith
  have hβ0 : 0 < β := hβ_eq ▸ div_pos (mul_pos hp0 (sub_pos.mpr hθ1)) hq0
  have hconv : α + β * q = p := by rw [hβ_eq, div_mul_cancel₀ _ hq0.ne']; simp [α]; ring
  set B : ℝ := max M 0
  have hφ_le_B (ω : Ω) : φ ω ≤ B := (hφ_bdd ω).trans (le_max_left M 0)
  have hint_rpow (s : ℝ) (hs : 0 < s) : Integrable (fun ω ↦ φ ω ^ s) μ := by
    refine Integrable.mono' (integrable_const (B ^ s))
      (hφ_meas.pow_const s).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hφ_nn ω) s)]
    exact Real.rpow_le_rpow (hφ_nn ω) (hφ_le_B ω) hs.le
  have hint1 : Integrable φ μ := by simpa using hint_rpow 1 zero_lt_one
  have hintp : Integrable (fun ω ↦ φ ω ^ p) μ := hint_rpow p hp0
  have hintq : Integrable (fun ω ↦ φ ω ^ q) μ := hint_rpow q hq0
  have hhold := ENNReal.lintegral_mul_norm_pow_le (μ := μ)
    (f := fun ω ↦ ENNReal.ofReal (φ ω)) (g := fun ω ↦ ENNReal.ofReal (φ ω ^ q))
    hφ_meas.ennreal_ofReal (hφ_meas.pow_const q).ennreal_ofReal
    hα0.le hβ0.le (add_sub_cancel α 1)
  have hfg : (∫⁻ ω, ENNReal.ofReal (φ ω) ^ α * ENNReal.ofReal (φ ω ^ q) ^ β ∂μ) =
      ∫⁻ ω, ENNReal.ofReal (φ ω ^ p) ∂μ := lintegral_congr fun ω ↦ by
    rw [ENNReal.ofReal_rpow_of_nonneg (hφ_nn ω) hα0.le,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hφ_nn ω) q) hβ0.le,
      ← Real.rpow_mul (hφ_nn ω), mul_comm q β,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (hφ_nn ω) α),
      ← Real.rpow_add' (hφ_nn ω) (by linarith), hconv]
  rw [hfg, ← ofReal_integral_eq_lintegral_ofReal hintp
      (Filter.Eventually.of_forall fun ω ↦ Real.rpow_nonneg (hφ_nn ω) p),
    ← ofReal_integral_eq_lintegral_ofReal hint1 (Filter.Eventually.of_forall hφ_nn),
    ← ofReal_integral_eq_lintegral_ofReal hintq
      (Filter.Eventually.of_forall fun ω ↦ Real.rpow_nonneg (hφ_nn ω) q)] at hhold
  have hI1_nn : 0 ≤ ∫ ω, φ ω ∂μ := integral_nonneg hφ_nn
  have hIp_nn : 0 ≤ ∫ ω, φ ω ^ p ∂μ := integral_nonneg fun ω ↦ Real.rpow_nonneg (hφ_nn ω) p
  have hIq_nn : 0 ≤ ∫ ω, φ ω ^ q ∂μ := integral_nonneg fun ω ↦ Real.rpow_nonneg (hφ_nn ω) q
  rw [ENNReal.ofReal_rpow_of_nonneg hI1_nn hα0.le,
    ENNReal.ofReal_rpow_of_nonneg hIq_nn hβ0.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hI1_nn α)] at hhold
  have hreal_le : ∫ ω, φ ω ^ p ∂μ ≤ (∫ ω, φ ω ∂μ) ^ α * (∫ ω, φ ω ^ q ∂μ) ^ β :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hI1_nn α)
      (Real.rpow_nonneg hIq_nn β))).mp hhold
  calc
    (∫ ω, φ ω ^ p ∂μ) ^ (1 / p)
        ≤ ((∫ ω, φ ω ∂μ) ^ α * (∫ ω, φ ω ^ q ∂μ) ^ β) ^ (1 / p) :=
          Real.rpow_le_rpow hIp_nn hreal_le (by positivity)
    _ = ((∫ ω, φ ω ∂μ) ^ α) ^ (1 / p) * ((∫ ω, φ ω ^ q ∂μ) ^ β) ^ (1 / p) :=
          Real.mul_rpow (Real.rpow_nonneg hI1_nn α) (Real.rpow_nonneg hIq_nn β)
    _ = (∫ ω, φ ω ∂μ) ^ θ * ((∫ ω, φ ω ^ q ∂μ) ^ (1 / q)) ^ (1 - θ) := by
          rw [← Real.rpow_mul hI1_nn, ← Real.rpow_mul hIq_nn, ← Real.rpow_mul hIq_nn]
          have h1 : α * (1 / p) = θ := by simp [α]; field_simp [hp0.ne']
          have h2 : β * (1 / p) = 1 / q * (1 - θ) := by rw [hβ_eq]; field_simp [hp0.ne', hq0.ne']
          rw [h1, h2]

/-- Countable geometric convex combination `∑_{n=0}^∞ 2^{-(n+1)} μ_n` of a sequence of measures. -/
noncomputable def geometricMixtureMeasure {K : Type*} [MeasurableSpace K]
    (μ : ℕ → Measure K) : Measure K :=
  Measure.sum (fun n : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) • μ n)

/-- Definitional expansion of `geometricMixtureMeasure`. -/
theorem geometricMixtureMeasure_def {K : Type*} [MeasurableSpace K] (μ : ℕ → Measure K) :
    geometricMixtureMeasure μ =
      Measure.sum (fun n : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) • μ n) := by rfl

@[simp]
theorem geometricMixtureMeasure_apply {K : Type*} [MeasurableSpace K] (μ : ℕ → Measure K)
    {s : Set K} (hs : MeasurableSet s) :
    geometricMixtureMeasure μ s =
      ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) * μ n s := by
  simp [geometricMixtureMeasure, hs]

private lemma hasSum_geometric_half_succ :
    HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) 1 := by
  have h := (hasSum_geometric_of_lt_one (by positivity) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
    (1 / 2 : ℝ)
  have heq : (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n) =
      fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) := by ext n; rw [pow_succ']
  rwa [heq, show (1 / 2 : ℝ) * (1 - 1 / 2)⁻¹ = 1 by norm_num] at h

/-- A geometric mixture of probability measures is a probability measure. -/
instance instIsProbabilityMeasureGeometricMixtureMeasure {K : Type*} [MeasurableSpace K]
    (μ : ℕ → Measure K) [∀ n, IsProbabilityMeasure (μ n)] :
    IsProbabilityMeasure (geometricMixtureMeasure μ) where
  measure_univ := by
    rw [geometricMixtureMeasure_apply μ MeasurableSet.univ]
    simp only [measure_univ, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
      hasSum_geometric_half_succ.summable, hasSum_geometric_half_succ.tsum_eq, ENNReal.ofReal_one]

/-- Explicit theorem form of `instIsProbabilityMeasureGeometricMixtureMeasure`. -/
theorem isProbabilityMeasure_geometricMixtureMeasure {K : Type*} [MeasurableSpace K]
    (μ : ℕ → Measure K) [∀ n, IsProbabilityMeasure (μ n)] :
    IsProbabilityMeasure (geometricMixtureMeasure μ) := inferInstance

/-- On a Hausdorff Borel space, a geometric mixture of regular Borel probability measures is
regular. -/
instance instRegularGeometricMixtureMeasure {K : Type*} [TopologicalSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] (μ : ℕ → Measure K)
    [∀ n, IsProbabilityMeasure (μ n)] [∀ n, (μ n).Regular] :
    (geometricMixtureMeasure μ).Regular := by
  have : (geometricMixtureMeasure μ).InnerRegular := by
    rw [geometricMixtureMeasure_def]; infer_instance
  infer_instance

/-- Explicit theorem form of `instRegularGeometricMixtureMeasure`. -/
theorem regular_geometricMixtureMeasure {K : Type*} [TopologicalSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] (μ : ℕ → Measure K)
    [∀ n, IsProbabilityMeasure (μ n)] [∀ n, (μ n).Regular] :
    (geometricMixtureMeasure μ).Regular := inferInstance

/-- Integral of a nonnegative continuous function on a compact Borel space against
`geometricMixtureMeasure`. -/
theorem integral_geometricMixtureMeasure {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (μ : ℕ → Measure K) [∀ n, IsProbabilityMeasure (μ n)]
    {φ : K → ℝ} (hφ : Continuous φ) (hφ_nn : ∀ x, 0 ≤ φ x) :
    ∫ x, φ x ∂(geometricMixtureMeasure μ) =
      ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * ∫ x, φ x ∂(μ n) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
  set M : ℝ := max C 0
  have hφ_bdd (x : K) : ‖φ x‖ ≤ M := (hC x (Set.mem_univ x)).trans (le_max_left C 0)
  have hint (ν : Measure K) [IsFiniteMeasure ν] : Integrable φ ν :=
    Integrable.mono' (integrable_const M) hφ.aestronglyMeasurable
      (Filter.Eventually.of_forall hφ_bdd)
  have hI_nn (n : ℕ) : 0 ≤ ∫ x, φ x ∂(μ n) := integral_nonneg hφ_nn
  have hI_le (n : ℕ) : ∫ x, φ x ∂(μ n) ≤ M :=
    (integral_mono_ae (hint (μ n)) (integrable_const M)
      (Filter.Eventually.of_forall fun x ↦ (le_abs_self _).trans (hφ_bdd x))).trans_eq (by simp)
  have hsum_real : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * ∫ x, φ x ∂(μ n)) :=
    .of_nonneg_of_le (fun n ↦ mul_nonneg (by positivity) (hI_nn n))
      (fun n ↦ mul_le_mul_of_nonneg_left (hI_le n) (by positivity))
      (hasSum_geometric_half_succ.summable.mul_right M)
  have hlint : ∫⁻ x, ENNReal.ofReal (φ x) ∂(geometricMixtureMeasure μ) =
      ENNReal.ofReal (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * ∫ x, φ x ∂(μ n)) := by
    rw [geometricMixtureMeasure_def, lintegral_sum_measure]
    have hterm (n : ℕ) :
        ∫⁻ x, ENNReal.ofReal (φ x) ∂(ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) • μ n) =
          ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1) * ∫ x, φ x ∂(μ n)) := by
      rw [lintegral_smul_measure,
        ← ofReal_integral_eq_lintegral_ofReal (hint (μ n)) (Filter.Eventually.of_forall hφ_nn),
        smul_eq_mul, ENNReal.ofReal_mul (by positivity)]
    simp_rw [hterm]
    exact (ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ mul_nonneg (by positivity) (hI_nn n)) hsum_real).symm
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hφ_nn)
    hφ.aestronglyMeasurable, hlint,
    ENNReal.toReal_ofReal (tsum_nonneg fun n ↦ mul_nonneg (by positivity) (hI_nn n))]

end Papers.arxiv_2308_03491
