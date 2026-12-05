module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seonwoo Kim, Federico Sau, "Spectral gap of
   the symmetric inclusion process", arXiv:2303.16607, https://arxiv.org/abs/2303.16607, DOI:
   https://doi.org/10.1214/24-aap2085. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16607.ReversibleGap

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Continuous-Time $L^2$ Contraction and Total-Variation Mixing Bounds

Transition distributions `jumpTransitionDist`, reversible semigroup symmetry, continuous-time
$L^2$-variance contraction `revVar_jumpSemigroup_le`, and two-sided total-variation mixing bounds
in terms of `revSpectralGap`, formalized under standard Lean axioms.

## Main declarations

* `jumpTransitionDist`, `jumpSemigroup_eq_sum_jumpTransitionDist`, `isProbDist_jumpTransitionDist`.
* `l2Inner_jumpSemigroup_comm`, `jumpTransitionDist_detailedBalance`, `revMean_jumpSemigroup`.
* `revVar_jumpSemigroup_le`, `two_mul_tvDistVec_jumpTransitionDist_le`,
  `tvDist_jumpTransitionDist_le`, `jumpSemigroup_of_neg_jumpGenerator_eq_smul`,
  `exp_neg_gap_le_sup_two_mul_tvDistVec`, `exp_neg_gap_le_sup_tvDist`.
-/

public section

namespace Papers.arxiv_2303_16607

noncomputable section

open scoped BigOperators
open Finset Filter MeasureTheory ProbabilityTheory

section MixingBounds

variable {S : Type*} [Fintype S]

/-- Transition probability vector `P_t^q(x, y) = (P_t^q 1_y)(x)`. -/
def jumpTransitionDist [DecidableEq S] (q : S → S → ℝ) (t : ℝ) (x y : S) : ℝ :=
  jumpSemigroup q t (Pi.single y 1) x

/-- Definitional expansion of `jumpTransitionDist`. -/
theorem jumpTransitionDist_def [DecidableEq S] :
    jumpTransitionDist (S := S) = fun q t x y ↦ jumpSemigroup q t (Pi.single y 1) x := by
  unfold jumpTransitionDist; rfl

/-- Pointwise evaluation of `jumpTransitionDist`. -/
@[simp] theorem jumpTransitionDist_apply [DecidableEq S] (q : S → S → ℝ) (t : ℝ) (x y : S) :
    jumpTransitionDist q t x y = jumpSemigroup q t (Pi.single y 1) x := by
  unfold jumpTransitionDist; rfl

/-- Decomposition `(P_t^q f)(x) = ∑ y, P_t^q(x, y) f(y)`. -/
theorem jumpSemigroup_eq_sum_jumpTransitionDist [DecidableEq S]
    (q : S → S → ℝ) (t : ℝ) (f : S → ℝ) (x : S) :
    jumpSemigroup q t f x = ∑ y : S, jumpTransitionDist q t x y * f y := by
  have hf : f = ∑ y : S, f y • Pi.single y (1 : ℝ) := by
    ext z; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hf]
  rw [map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, jumpTransitionDist_apply]
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Nonnegativity of `jumpTransitionDist` for `0 ≤ t` under `HasNonnegOffDiag q`. -/
theorem jumpTransitionDist_nonneg [DecidableEq S] {q : S → S → ℝ} (hq : HasNonnegOffDiag q)
    {t : ℝ} (ht : 0 ≤ t) (x y : S) : 0 ≤ jumpTransitionDist q t x y :=
  jumpSemigroup_nonneg hq ht (isProbDist_pi_single y).nonneg x

/-- Row-sum normalization `∑ y, P_t^q(x, y) = 1`. -/
theorem sum_jumpTransitionDist_eq_one [DecidableEq S] (q : S → S → ℝ) (t : ℝ) (x : S) :
    ∑ y : S, jumpTransitionDist q t x y = 1 := by
  have h := jumpSemigroup_eq_sum_jumpTransitionDist q t (fun _ ↦ 1) x
  simpa only [jumpSemigroup_const, mul_one] using h.symm

/-- For `0 ≤ t` and `HasNonnegOffDiag q`, `jumpTransitionDist q t x` is a probability
distribution. -/
theorem isProbDist_jumpTransitionDist [DecidableEq S] {q : S → S → ℝ} (hq : HasNonnegOffDiag q)
    {t : ℝ} (ht : 0 ≤ t) (x : S) : IsProbDist (jumpTransitionDist q t x) :=
  isProbDist_iff.mpr ⟨jumpTransitionDist_nonneg hq ht x, sum_jumpTransitionDist_eq_one q t x⟩

/-- Symmetry of `jumpSemigroup q t` in `l2Inner π` under detailed balance. -/
theorem l2Inner_jumpSemigroup_comm {q : S → S → ℝ} {π : S → ℝ}
    (hrev : ∀ x y : S, π x * q x y = π y * q y x) (t : ℝ) (f g : S → ℝ) :
    l2Inner π f (jumpSemigroup q t g) = l2Inner π (jumpSemigroup q t f) g := by
  let u (s : ℝ) := jumpSemigroup q (t - s) f
  let v (s : ℝ) := jumpSemigroup q s g
  let φ (s : ℝ) := l2Inner π (u s) (v s)
  have hderiv (s : ℝ) : HasDerivAt φ 0 s := by
    have hfun : φ = fun r ↦ ∑ x : S, π x * (u r x * v r x) := funext fun _ ↦ rfl
    have hterm (x : S) : HasDerivAt (fun r ↦ π x * (u r x * v r x))
        (π x * (-jumpGenerator q (u s) x * v s x +
          u s x * jumpGenerator q (v s) x)) s := by
      have hd1 : HasDerivAt (fun r ↦ u r x) (-jumpGenerator q (u s) x) s := by
        simpa only [u, Function.comp_def, zero_sub, neg_one_smul] using
          HasDerivAt.scomp s (hasDerivAt_jumpSemigroup q f x (t - s))
            ((hasDerivAt_const s t).sub (hasDerivAt_id s))
      exact (hd1.mul (hasDerivAt_jumpSemigroup q g x s)).const_mul (π x)
    rw [hfun]
    refine (HasDerivAt.fun_sum fun x _ ↦ hterm x).congr_deriv ?_
    have hcomm := l2Inner_jumpGenerator_comm hrev (u s) (v s)
    simp only [l2Inner_def] at hcomm
    calc ∑ x : S, π x * (-jumpGenerator q (u s) x * v s x + u s x * jumpGenerator q (v s) x)
        = -(∑ x : S, π x * (jumpGenerator q (u s) x * v s x)) +
            ∑ x : S, π x * (u s x * jumpGenerator q (v s) x) := by
          rw [← sum_neg_distrib, ← sum_add_distrib]
          exact sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by rw [hcomm, neg_add_cancel]
  simpa [φ, u, v, jumpSemigroup_zero_apply] using
    is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
      (fun s ↦ (hderiv s).deriv) t 0

/-- Detailed balance for the continuous-time transition distribution `jumpTransitionDist`. -/
theorem jumpTransitionDist_detailedBalance [DecidableEq S] {q : S → S → ℝ} {π : S → ℝ}
    (hrev : ∀ x y : S, π x * q x y = π y * q y x) (t : ℝ) (x y : S) :
    π x * jumpTransitionDist q t x y = π y * jumpTransitionDist q t y x := by
  have h := l2Inner_jumpSemigroup_comm hrev t (Pi.single x (1 : ℝ)) (Pi.single y (1 : ℝ))
  simp only [l2Inner_def] at h
  have hL : ∑ z : S, π z * ((Pi.single x (1 : ℝ) : S → ℝ) z *
        jumpSemigroup q t (Pi.single y 1) z) =
      π x * jumpSemigroup q t (Pi.single y 1) x := by
    rw [← add_sum_erase _ _ (mem_univ x),
      sum_eq_zero fun z hz ↦ by simp [Finset.ne_of_mem_erase hz], add_zero]
    simp
  have hR : ∑ z : S, π z * (jumpSemigroup q t (Pi.single x 1) z *
        (Pi.single y (1 : ℝ) : S → ℝ) z) =
      π y * jumpSemigroup q t (Pi.single x 1) y := by
    rw [← add_sum_erase _ _ (mem_univ y),
      sum_eq_zero fun z hz ↦ by simp [Finset.ne_of_mem_erase hz], add_zero]
    simp
  rw [jumpTransitionDist_apply, jumpTransitionDist_apply]
  linarith

/-- Weighted expectation is invariant under `jumpSemigroup q t` under detailed balance. -/
theorem revMean_jumpSemigroup {q : S → S → ℝ} {π : S → ℝ}
    (hrev : ∀ x y : S, π x * q x y = π y * q y x) (t : ℝ) (f : S → ℝ) :
    revMean π (jumpSemigroup q t f) = revMean π f := by
  let φ (s : ℝ) := ∑ x : S, π x * jumpSemigroup q s f x
  have hderiv (s : ℝ) : HasDerivAt φ 0 s := by
    have h1 : HasDerivAt φ (∑ x : S, π x * jumpGenerator q (jumpSemigroup q s f) x) s :=
      HasDerivAt.fun_sum fun x _ ↦ (hasDerivAt_jumpSemigroup q f x s).const_mul (π x)
    rwa [sum_mul_jumpGenerator_eq_zero hrev] at h1
  have hconst : φ t = φ 0 := is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0
  simp only [φ, jumpSemigroup_zero_apply] at hconst
  rw [revMean_apply, revMean_apply, hconst]

/-- Continuous-time $L^2$ variance contraction `Var_π(P_t^q f) ≤ exp(-2 γ t) Var_π(f)`. -/
theorem revVar_jumpSemigroup_le {q : S → S → ℝ} {π : S → ℝ} (hq : IsReversibleRate q π)
    {t : ℝ} (ht : 0 ≤ t) (f : S → ℝ) :
    revVar π (jumpSemigroup q t f) ≤ Real.exp (-2 * revSpectralGap q π * t) * revVar π f := by
  by_cases hne : Nonempty S
  · have hZ : ∑ x : S, π x ≠ 0 := by
      obtain ⟨x₀⟩ := hne
      exact ne_of_gt (lt_of_lt_of_le (hq.pos x₀)
        (single_le_sum (fun x _ ↦ hq.nonneg x) (mem_univ x₀)))
    set g : S → ℝ := fun x ↦ f x - revMean π f
    have hg_mean : revMean π g = 0 := by
      change revMean π (f - fun _ ↦ revMean π f) = 0
      rw [revMean_sub, revMean_const hZ, sub_self]
    have hsem_eq (s : ℝ) : jumpSemigroup q s g = fun x ↦ jumpSemigroup q s f x - revMean π f := by
      change jumpSemigroup q s (f - fun _ ↦ revMean π f) =
        jumpSemigroup q s f - fun _ ↦ revMean π f
      rw [map_sub, jumpSemigroup_const]
    have hvar_eq (s : ℝ) : revVar π (jumpSemigroup q s f) =
        l2Inner π (jumpSemigroup q s g) (jumpSemigroup q s g) := by
      have h1 : revVar π (jumpSemigroup q s f) = revVar π (jumpSemigroup q s g) := by
        rw [hsem_eq s]
        simpa only [sub_eq_add_neg] using
          (revVar_add_const hZ (jumpSemigroup q s f) (-revMean π f)).symm
      rw [h1, revVar_eq_l2Inner_of_revMean_eq_zero
        ((revMean_jumpSemigroup hq.detailedBalance s g).trans hg_mean)]
    let ψ (s : ℝ) := l2Inner π (jumpSemigroup q s g) (jumpSemigroup q s g)
    let γ : ℝ := revSpectralGap q π
    let h (s : ℝ) := Real.exp (2 * γ * s) * ψ s
    have hψ_deriv (s : ℝ) :
        HasDerivAt ψ (-2 * revDirichletForm q π (jumpSemigroup q s g)) s := by
      have hterm (x : S) : HasDerivAt
          (fun r ↦ π x * (jumpSemigroup q r g x * jumpSemigroup q r g x))
          (π x * (2 * (jumpSemigroup q s g x * jumpGenerator q (jumpSemigroup q s g) x))) s := by
        have hd := hasDerivAt_jumpSemigroup q g x s
        exact ((hd.mul hd).congr_deriv (by ring)).const_mul (π x)
      refine (HasDerivAt.fun_sum fun x _ ↦ hterm x).congr_deriv ?_
      simp only [revDirichletForm_apply, l2Inner_def, Pi.neg_apply, mul_neg, neg_mul,
        sum_neg_distrib, mul_sum, neg_neg]
      refine sum_congr rfl fun x _ ↦ by ring
    have hh_deriv (s : ℝ) : HasDerivAt h
        (Real.exp (2 * γ * s) * (2 * γ * ψ s - 2 * revDirichletForm q π (jumpSemigroup q s g)))
        s := by
      have hexp : HasDerivAt (fun r ↦ Real.exp (2 * γ * r)) (Real.exp (2 * γ * s) * (2 * γ)) s := by
        simpa only [id_eq, mul_one] using ((hasDerivAt_id s).const_mul (2 * γ)).exp
      exact (hexp.mul (hψ_deriv s)).congr_deriv (by ring)
    have hh_anti : Antitone h := by
      refine antitone_of_deriv_nonpos (fun s ↦ (hh_deriv s).differentiableAt) fun s ↦ ?_
      rw [(hh_deriv s).deriv]
      refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) ?_
      have hpoin := revSpectralGap_mul_revVar_le hq (jumpSemigroup q s g)
      rw [revVar_eq_l2Inner_of_revMean_eq_zero
        ((revMean_jumpSemigroup hq.detailedBalance s g).trans hg_mean)] at hpoin
      linarith
    have hle := hh_anti ht
    simp only [h, mul_zero, Real.exp_zero, one_mul] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_nonneg (-2 * γ * t))
    rw [← mul_assoc, ← Real.exp_add, show -2 * γ * t + 2 * γ * t = 0 by ring,
      Real.exp_zero, one_mul] at hmul
    simpa only [ψ, ← hvar_eq t, ← hvar_eq 0, jumpSemigroup_zero_apply] using hmul
  · rw [not_nonempty_iff] at hne
    simp [revVar_apply, l2Inner_def]

/-- Total-variation upper bound `2 * tvDistVec (P_t^q(x, ·)) π ≤ π(x)^(-1/2) * exp(-γ t)`. -/
theorem two_mul_tvDistVec_jumpTransitionDist_le [DecidableEq S]
    {q : S → S → ℝ} {π : S → ℝ} (hπ : IsProbDist π) (hq : IsReversibleRate q π)
    {t : ℝ} (ht : 0 ≤ t) (x : S) :
    2 * tvDistVec (jumpTransitionDist q t x) π ≤
      (π x) ^ (-(1 / 2 : ℝ)) * Real.exp (-revSpectralGap q π * t) := by
  let f : S → ℝ := fun z ↦ if z = x then (π x)⁻¹ else 0
  have hf_mean : revMean π f = 1 := by
    rw [revMean_eq_sum_of_sum_eq_one hπ.sum_eq_one, ← add_sum_erase _ _ (mem_univ x),
      sum_eq_zero fun z hz ↦ by simp [f, Finset.ne_of_mem_erase hz], add_zero]
    simp [f, mul_inv_cancel₀ (hq.pos x).ne']
  have hf_var : revVar π f ≤ (π x)⁻¹ := by
    rw [revVar_eq_l2Inner_sub, hπ.sum_eq_one, hf_mean, one_mul, one_pow, l2Inner_def,
      ← add_sum_erase _ _ (mem_univ x),
      sum_eq_zero fun z hz ↦ by simp [f, Finset.ne_of_mem_erase hz], add_zero]
    simp only [f, ↓reduceIte, ← mul_assoc, mul_inv_cancel₀ (hq.pos x).ne', one_mul]
    linarith
  have hsem (y : S) :
      jumpSemigroup q t f y = jumpTransitionDist q t x y / π y := by
    rw [jumpSemigroup_eq_sum_jumpTransitionDist, ← add_sum_erase _ _ (mem_univ x),
      sum_eq_zero fun z hz ↦ by simp [f, Finset.ne_of_mem_erase hz], add_zero]
    simp only [f, ↓reduceIte]
    rw [eq_div_iff (hq.pos y).ne', mul_comm _ (π x)⁻¹, mul_assoc, mul_comm _ (π y),
      ← jumpTransitionDist_detailedBalance hq.detailedBalance t x y,
      inv_mul_cancel_left₀ (hq.pos x).ne']
  have hdiff (y : S) :
      |jumpTransitionDist q t x y - π y| = π y * |jumpSemigroup q t f y - 1| := by
    calc |jumpTransitionDist q t x y - π y|
        = |π y * (jumpTransitionDist q t x y / π y - 1)| := by
          congr 1; field_simp [(hq.pos y).ne']
      _ = |π y| * |jumpSemigroup q t f y - 1| := by rw [abs_mul, hsem y]
      _ = π y * |jumpSemigroup q t f y - 1| := by rw [abs_of_pos (hq.pos y)]
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset S) (fun y ↦ √(π y))
    (fun y ↦ √(π y) * |jumpSemigroup q t f y - 1|)
  have hlhs : (∑ y : S, √(π y) * (√(π y) * |jumpSemigroup q t f y - 1|)) ^ 2 =
      (2 * tvDistVec (jumpTransitionDist q t x) π) ^ 2 := by
    congr 1
    rw [tvDistVec_apply]
    calc ∑ y : S, √(π y) * (√(π y) * |jumpSemigroup q t f y - 1|)
        = ∑ y : S, π y * |jumpSemigroup q t f y - 1| := sum_congr rfl fun y _ ↦ by
          rw [← mul_assoc, Real.mul_self_sqrt (hq.nonneg y)]
      _ = 2 * ((1 / 2 : ℝ) * ∑ y : S, |jumpTransitionDist q t x y - π y|) := by
          simp_rw [← hdiff]; ring
  have hrhs1 : ∑ y : S, √(π y) ^ 2 = 1 := by
    simp_rw [Real.sq_sqrt (hq.nonneg _)]; exact hπ.sum_eq_one
  have hrhs2 : ∑ y : S, (√(π y) * |jumpSemigroup q t f y - 1|) ^ 2 =
      revVar π (jumpSemigroup q t f) := by
    rw [revVar_apply, l2Inner_def, revMean_jumpSemigroup hq.detailedBalance t f, hf_mean]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hq.nonneg y), sq_abs]; ring
  rw [hlhs, hrhs1, one_mul, hrhs2] at hcs
  have hsq : (2 * tvDistVec (jumpTransitionDist q t x) π) ^ 2 ≤
      ((π x) ^ (-(1 / 2 : ℝ)) * Real.exp (-revSpectralGap q π * t)) ^ 2 := by
    calc (2 * tvDistVec (jumpTransitionDist q t x) π) ^ 2
        ≤ revVar π (jumpSemigroup q t f) := hcs
      _ ≤ Real.exp (-2 * revSpectralGap q π * t) * revVar π f :=
          revVar_jumpSemigroup_le hq ht f
      _ ≤ Real.exp (-2 * revSpectralGap q π * t) * (π x)⁻¹ :=
          mul_le_mul_of_nonneg_left hf_var (Real.exp_nonneg _)
      _ = ((π x) ^ (-(1 / 2 : ℝ)) * Real.exp (-revSpectralGap q π * t)) ^ 2 := by
          rw [mul_pow, ← Real.exp_nat_mul, Real.rpow_neg (hq.nonneg x), inv_pow,
            ← Real.rpow_natCast (π x ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (hq.nonneg x),
            show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one,
            show ((2 : ℕ) : ℝ) * (-revSpectralGap q π * t) = -2 * revSpectralGap q π * t by ring]
          ring
  have hnonneg : 0 ≤ (π x) ^ (-(1 / 2 : ℝ)) * Real.exp (-revSpectralGap q π * t) :=
    mul_nonneg (Real.rpow_nonneg (hq.nonneg x) _) (Real.exp_nonneg _)
  exact (abs_le_of_sq_le_sq' hsq hnonneg).2

/-- `MeasureTheory.tvDist` upper bound for `jumpTransitionDist`. -/
theorem tvDist_jumpTransitionDist_le [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {q : S → S → ℝ} {π : S → ℝ} (hπ : IsProbDist π)
    (hq : IsReversibleRate q π) {t : ℝ} (ht : 0 ≤ t) (x : S) :
    tvDist (isProbDist_jumpTransitionDist hq.hasNonnegOffDiag ht x).toPMF.toMeasure
        hπ.toPMF.toMeasure ≤
      (π x) ^ (-(1 / 2 : ℝ)) * Real.exp (-revSpectralGap q π * t) := by
  rw [← two_mul_tvDistVec_eq_tvDist (isProbDist_jumpTransitionDist hq.hasNonnegOffDiag ht x) hπ]
  exact two_mul_tvDistVec_jumpTransitionDist_le hπ hq ht x

/-- Eigenfunctions of `-jumpGenerator q` evolve exponentially under `jumpSemigroup q t`. -/
theorem jumpSemigroup_of_neg_jumpGenerator_eq_smul {q : S → S → ℝ} {ψ : S → ℝ} {r : ℝ}
    (heig : -jumpGenerator q ψ = r • ψ) (t : ℝ) :
    jumpSemigroup q t ψ = Real.exp (-r * t) • ψ := by
  have hL : jumpGenerator q ψ = (-r) • ψ := by
    ext x
    have hx := congrFun heig x
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢
    linarith
  ext x
  let g (s : ℝ) := Real.exp (r * s) * jumpSemigroup q s ψ x
  have hderiv (s : ℝ) : HasDerivAt g 0 s := by
    have hexp : HasDerivAt (fun s ↦ Real.exp (r * s)) (Real.exp (r * s) * r) s := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id s).const_mul r).exp
    have hsem : HasDerivAt (fun s ↦ jumpSemigroup q s ψ x)
        ((-r) * jumpSemigroup q s ψ x) s := by
      have hd := hasDerivAt_jumpSemigroup_backward q ψ x s
      rwa [hL, map_smul, Pi.smul_apply, smul_eq_mul] at hd
    exact (hexp.mul hsem).congr_deriv (by ring)
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0
  simp only [g, mul_zero, Real.exp_zero, one_mul, jumpSemigroup_zero_apply] at hconst
  calc jumpSemigroup q t ψ x
      = Real.exp (-r * t) * (Real.exp (r * t) * jumpSemigroup q t ψ x) := by
        rw [← mul_assoc, ← Real.exp_add, show -r * t + r * t = 0 by ring, Real.exp_zero, one_mul]
    _ = Real.exp (-r * t) * ψ x := by rw [hconst]

/-- Lower bound `exp(-γ t) ≤ sup_x 2 * tvDistVec (P_t^q(x, ·)) π` for `[Nontrivial S]`. -/
theorem exp_neg_gap_le_sup_two_mul_tvDistVec [DecidableEq S] [Nontrivial S]
    {q : S → S → ℝ} {π : S → ℝ} (hπ : IsProbDist π) (hq : IsReversibleRate q π)
    (t : ℝ) :
    Real.exp (-revSpectralGap q π * t) ≤
      univ.sup' univ_nonempty (fun x : S ↦ 2 * tvDistVec (jumpTransitionDist q t x) π) := by
  obtain ⟨ψ, hψne, _, hψmean, hψeig⟩ := exists_eigenfunction_revSpectralGap hq
  obtain ⟨x₀, _, hx₀max⟩ := exists_max_image (univ : Finset S) (fun x ↦ |ψ x|) univ_nonempty
  have hψmax_pos : 0 < |ψ x₀| := by
    obtain ⟨y, hy⟩ := Function.ne_iff.mp hψne
    exact lt_of_lt_of_le (abs_pos.mpr hy) (hx₀max y (mem_univ y))
  have hsem_eq : jumpSemigroup q t ψ x₀ = Real.exp (-revSpectralGap q π * t) * ψ x₀ := by
    rw [jumpSemigroup_of_neg_jumpGenerator_eq_smul hψeig t, Pi.smul_apply, smul_eq_mul]
  have hmean0 : ∑ y : S, π y * ψ y = 0 := by
    rw [← revMean_eq_sum_of_sum_eq_one hπ.sum_eq_one, hψmean]
  have hdiff : jumpSemigroup q t ψ x₀ =
      ∑ y : S, (jumpTransitionDist q t x₀ y - π y) * ψ y := by
    rw [jumpSemigroup_eq_sum_jumpTransitionDist]
    simp_rw [sub_mul, sum_sub_distrib, hmean0, sub_zero]
  have hbd : Real.exp (-revSpectralGap q π * t) * |ψ x₀| ≤
      (2 * tvDistVec (jumpTransitionDist q t x₀) π) * |ψ x₀| := by
    calc Real.exp (-revSpectralGap q π * t) * |ψ x₀|
        = |Real.exp (-revSpectralGap q π * t) * ψ x₀| := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      _ = |∑ y : S, (jumpTransitionDist q t x₀ y - π y) * ψ y| := by rw [← hsem_eq, hdiff]
      _ ≤ ∑ y : S, |(jumpTransitionDist q t x₀ y - π y) * ψ y| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ y : S, |jumpTransitionDist q t x₀ y - π y| * |ψ x₀| := by
          refine sum_le_sum fun y _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hx₀max y (mem_univ y)) (abs_nonneg _)
      _ = (2 * tvDistVec (jumpTransitionDist q t x₀) π) * |ψ x₀| := by
          rw [← sum_mul, tvDistVec_apply]; ring
  have hx₀_le := le_of_mul_le_mul_right hbd hψmax_pos
  exact hx₀_le.trans (le_sup' (fun x : S ↦ 2 * tvDistVec (jumpTransitionDist q t x) π)
    (mem_univ x₀))

/-- Lower bound `exp(-γ t) ≤ sup_x tvDist (P_t^q(x, ·)) π` for `[Nontrivial S]`. -/
theorem exp_neg_gap_le_sup_tvDist [DecidableEq S] [Nontrivial S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {q : S → S → ℝ} {π : S → ℝ} (hπ : IsProbDist π)
    (hq : IsReversibleRate q π) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-revSpectralGap q π * t) ≤
      univ.sup' univ_nonempty (fun x : S ↦
        tvDist (isProbDist_jumpTransitionDist hq.hasNonnegOffDiag ht x).toPMF.toMeasure
          hπ.toPMF.toMeasure) := by
  refine (exp_neg_gap_le_sup_two_mul_tvDistVec hπ hq t).trans_eq ?_
  refine congrArg (univ.sup' univ_nonempty) (funext fun x ↦ ?_)
  exact two_mul_tvDistVec_eq_tvDist (isProbDist_jumpTransitionDist hq.hasNonnegOffDiag ht x) hπ

end MixingBounds

end

end Papers.arxiv_2303_16607
