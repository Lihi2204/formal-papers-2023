module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Abel, "Simultaneous approximation by
   operators of exponential type", arXiv:2309.09099, https://arxiv.org/abs/2309.09099v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.ExponentialType.Moments
public import PaperLib.Analysis.Approximation.ExponentialType.PeanoTaylor
public import PaperLib.Analysis.Approximation.ExponentialType.PolyGrowth

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Holhoș-Type Approximation Operators and Central Moment Structure

Formalization of the generalized exponential-type operator class of Holhoș (2019, 2022) studied in
Ulrich Abel, *"Simultaneous approximation by operators of exponential type"* (`arXiv:2309.09099v1`,
Sections 2–3 and Lemmas `\ref{lemma-recursive-formula-central-moments}` and
`\ref{lemma-derivative L psi^m f}`).

## Main declarations

* `Papers.arxiv_2309_09099.IsHolhosExpTypeSeq`: positive linear operator sequences `(S n)`
  preserving constants and satisfying Holhoș's differential equation
  `(S_n f)'(x) = (λ_n / φ(x)) ((S_n (ψ_x f))(x) - (S_n ψ_x)(x) (S_n f)(x))` on `I`.
* `Papers.arxiv_2309_09099.IsHolhosExpTypeSeq.of_isExpTypeSeq`,
  `Papers.arxiv_2309_09099.isHolhosExpTypeSeq_stancuExpTypeOp`: canonical instantiations for
  operators of exponential type (`λ_n = n`, `μ_{n, 1} = 0`) and Bernstein–Stancu operators
  `P_n^{(a, b)}` (`λ_n = n + b`, `μ_{n, 1}(x) = (a - b x) / (n + b)`).
* `Papers.arxiv_2309_09099.IsHolhosExpTypeSeq.contDiffOn_evalOn`,
  `Papers.arxiv_2309_09099.IsHolhosExpTypeSeq.contDiffOn_polyCentralMomentFun`: automatic `C^∞`
  smoothness of `(S n).evalOn f` and `(S n).polyCentralMomentFun s` on `I`.
* `Papers.arxiv_2309_09099.IsHolhosExpTypeSeq.derivWithin_centerShift_pow_mul`: repaired
  shifted-product derivative identity (`\ref{lemma-derivative L psi^m f}`).
* `Papers.arxiv_2309_09099.IsHolhosExpTypeSeq.centralMoment_recurrence`,
  `Papers.arxiv_2309_09099.IsHolhosExpTypeSeq`
  `.exists_polynomial_natDegree_le_polyCentralMomentFun`,
  `Papers.arxiv_2309_09099.IsHolhosExpTypeSeq`
  `.iteratedDerivWithin_polyCentralMomentFun_isBigO`
  and `Papers.arxiv_2309_09099.IsHolhosExpTypeSeq.polyCentralMomentFun_isBigO`:
  central-moment recurrence (`\ref{lemma-recursive-formula-central-moments}`), quadratic-profile
  degree bound, and `O(n ^ (-⌊(s + 1) / 2⌋))` derivative decay
  (`\ref{condition-central-moments-holhos}`).

## Source correspondence

* `main.tex` (`arXiv:2309.09099v1`):
  * Eq. (`\ref{ODE-Holhos}`): `IsHolhosExpTypeSeq`, `isHolhosExpTypeSeq_iff`,
    `IsHolhosExpTypeSeq.of_hasDerivAt`, `IsHolhosExpTypeSeq.of_isExpTypeSeq`,
    `isHolhosExpTypeSeq_stancuExpTypeOp`.
  * Section 3 (`\ref{condition-central-moments-holhos}`):
    `IsHolhosExpTypeSeq.exists_polynomial_natDegree_le_polyCentralMomentFun`,
    `IsHolhosExpTypeSeq.iteratedDerivWithin_polyCentralMomentFun_isBigO`,
    `IsHolhosExpTypeSeq.polyCentralMomentFun_isBigO`.
  * Lemma `\ref{lemma-recursive-formula-central-moments}`:
    `IsHolhosExpTypeSeq.centralMoment_recurrence`,
    `IsHolhosExpTypeSeq.polyCentralMomentFun_succ_eq`.
  * Lemma `\ref{lemma-derivative L psi^m f}`:
    `IsHolhosExpTypeSeq.hasDerivWithinAt_centerShift_pow_mul`,
    `IsHolhosExpTypeSeq.derivWithin_centerShift_pow_mul`.

## Formalization Notes

* In Eq. (`\ref{ODE-Holhos}`) and Section 3 (`\ref{condition-central-moments-holhos}`), the paper
  omits the first-moment growth condition `μ_{n, 1}^{(k)}(x) = O(n⁻¹)` (which holds for Holhoș's
  operators and vanishes identically for exponential-type operators); see
  `README.md#formalization-notes` Item 1.
* In Lemma `\ref{lemma-derivative L psi^m f}`, the paper displays `(S_n ψ_x)(x) (S_n f)(x)` in
  place of `(S_n ψ_x)(x) (S_n (ψ_x^m f))(x)`; see `README.md#formalization-notes` Item 5.
-/

@[expose] public section

namespace Papers.arxiv_2309_09099

open Filter Set Asymptotics ContinuousMap PositiveLinearMap
open scoped ContDiff Nat Topology Polynomial

/-- `IsHolhosExpTypeSeq I phi lam S` states that `(S n)` is a sequence of positive linear
operators on `polyGrowthSubalgebra (closure I)` satisfying Holhoș's generalized exponential-type
differential equation `(S_n f)'(x) = (λ_n / φ(x)) ((S_n (ψ_x f))(x) - (S_n ψ_x)(x) (S_n f)(x))`
on `I` for `n ≥ 1`, where `phi` is `C^∞` and nonvanishing on `I` and `(lam n)` is positive and
tends to `∞`. -/
structure IsHolhosExpTypeSeq (I : Set ℝ) (phi : ℝ → ℝ) (lam : ℕ → ℝ)
    (S : ℕ → polyGrowthSubalgebra (closure I) →ₚ[ℝ] C(I, ℝ)) : Prop where
  /-- Constant preservation for `n ≥ 1`. -/
  map_one : ∀ ⦃n : ℕ⦄, 1 ≤ n → S n 1 = 1
  /-- Infinite smoothness of the variance profile `phi` on `I`. -/
  contDiffOn_profile : ContDiffOn ℝ ∞ phi I
  /-- Nonvanishing of `phi` on `I`. -/
  profile_ne_zero : ∀ ⦃x : ℝ⦄, x ∈ I → phi x ≠ 0
  /-- Positivity of the scaling sequence `lam n` for `n ≥ 1`. -/
  scale_pos : ∀ ⦃n : ℕ⦄, 1 ≤ n → 0 < lam n
  /-- Divergence of `lam n` to `+∞`. -/
  tendsto_scale : Tendsto lam atTop atTop
  /-- Holhoș differential equation on `I` for `n ≥ 1`. -/
  hasDerivWithinAt_evalOn : ∀ ⦃n : ℕ⦄, 1 ≤ n →
    ∀ (f : polyGrowthSubalgebra (closure I)) ⦃x : ℝ⦄, x ∈ I →
      HasDerivWithinAt ((S n).evalOn f)
        ((lam n / phi x) *
          ((S n).evalOn (polyGrowthCenterShift (closure I) x * f) x -
            (S n).polyCentralMomentFun 1 x * (S n).evalOn f x)) I x

/-- Explicit conjunction characterization of `IsHolhosExpTypeSeq`. -/
@[grind =] theorem isHolhosExpTypeSeq_iff {I : Set ℝ} {phi : ℝ → ℝ} {lam : ℕ → ℝ}
    {S : ℕ → polyGrowthSubalgebra (closure I) →ₚ[ℝ] C(I, ℝ)} :
    IsHolhosExpTypeSeq I phi lam S ↔
      (∀ ⦃n : ℕ⦄, 1 ≤ n → S n 1 = 1) ∧ ContDiffOn ℝ ∞ phi I ∧ (∀ ⦃x : ℝ⦄, x ∈ I → phi x ≠ 0) ∧
      (∀ ⦃n : ℕ⦄, 1 ≤ n → 0 < lam n) ∧ Tendsto lam atTop atTop ∧
      (∀ ⦃n : ℕ⦄, 1 ≤ n →
        ∀ (f : polyGrowthSubalgebra (closure I)) ⦃x : ℝ⦄, x ∈ I →
          HasDerivWithinAt ((S n).evalOn f)
            ((lam n / phi x) *
              ((S n).evalOn (polyGrowthCenterShift (closure I) x * f) x -
                (S n).polyCentralMomentFun 1 x * (S n).evalOn f x)) I x) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- Construct `IsHolhosExpTypeSeq` from whole-line `HasDerivAt` identities on `I`. -/
theorem IsHolhosExpTypeSeq.of_hasDerivAt {I : Set ℝ} {phi : ℝ → ℝ} {lam : ℕ → ℝ}
    {S : ℕ → polyGrowthSubalgebra (closure I) →ₚ[ℝ] C(I, ℝ)}
    (hone : ∀ ⦃n : ℕ⦄, 1 ≤ n → S n 1 = 1) (hphi : ContDiffOn ℝ ∞ phi I)
    (hphi0 : ∀ ⦃x : ℝ⦄, x ∈ I → phi x ≠ 0) (hlam_pos : ∀ ⦃n : ℕ⦄, 1 ≤ n → 0 < lam n)
    (hlam_top : Tendsto lam atTop atTop)
    (hderiv : ∀ ⦃n : ℕ⦄, 1 ≤ n →
      ∀ (f : polyGrowthSubalgebra (closure I)) ⦃x : ℝ⦄, x ∈ I →
        HasDerivAt ((S n).evalOn f)
          ((lam n / phi x) *
            ((S n).evalOn (polyGrowthCenterShift (closure I) x * f) x -
              (S n).polyCentralMomentFun 1 x * (S n).evalOn f x)) x) :
    IsHolhosExpTypeSeq I phi lam S :=
  ⟨hone, hphi, hphi0, hlam_pos, hlam_top, fun _ hn f _ hx ↦ (hderiv hn f hx).hasDerivWithinAt⟩

/-- Every sequence of operators of exponential type satisfies Holhoș's differential equation
with `λ_n = n` and vanishing first central moment `μ_{n, 1}(x) = 0`. -/
theorem IsHolhosExpTypeSeq.of_isExpTypeSeq {I : Set ℝ} {phi : ℝ → ℝ}
    {S : ℕ → polyGrowthSubalgebra (closure I) →ₚ[ℝ] C(I, ℝ)}
    (hS : IsExpTypeSeq I phi S) (hu : UniqueDiffOn ℝ I) :
    IsHolhosExpTypeSeq I phi Nat.cast S where
  map_one := hS.map_one
  contDiffOn_profile := hS.contDiffOn_profile
  profile_ne_zero := hS.profile_ne_zero
  scale_pos _ hn := Nat.cast_pos.mpr (by omega)
  tendsto_scale := tendsto_natCast_atTop_atTop
  hasDerivWithinAt_evalOn _ hn f _ hx := by
    rw [hS.polyCentralMomentFun_one hu hn hx, zero_mul, sub_zero]
    exact hS.hasDerivWithinAt_evalOn hn f hx

/-- The two-parameter Bernstein–Stancu operators `stancuExpTypeOp a b ha hab` satisfy Holhoș's
differential equation on `Set.Ioo (0 : ℝ) 1` with `φ(x) = x * (1 - x)` and `λ_n = n + b`. -/
theorem isHolhosExpTypeSeq_stancuExpTypeOp (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    IsHolhosExpTypeSeq (Set.Ioo (0 : ℝ) 1) (fun x ↦ x * (1 - x)) (fun n : ℕ ↦ (n : ℝ) + b)
      (stancuExpTypeOp a b ha hab) :=
  IsHolhosExpTypeSeq.of_hasDerivAt
    (fun _ _ ↦ stancuExpTypeOp_one a b ha hab _)
    (contDiffOn_id.mul (contDiffOn_const.sub contDiffOn_id))
    (fun _ hx ↦ mul_ne_zero hx.1.ne' (sub_ne_zero.mpr hx.2.ne'))
    (fun ⦃n⦄ hn ↦ by have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn; linarith)
    (tendsto_atTop_add_const_right atTop b tendsto_natCast_atTop_atTop)
    (fun _ hn f _ hx ↦ hasDerivAt_stancuExpTypeOp_evalOn a b ha hab hn f hx)

section HolhosCalculus

variable {I : Set ℝ} {phi : ℝ → ℝ} {lam : ℕ → ℝ}
  {S : ℕ → polyGrowthSubalgebra (closure I) →ₚ[ℝ] C(I, ℝ)}

/-- Within-`I` derivative formula for `(S n).evalOn f` under `IsHolhosExpTypeSeq`. -/
theorem IsHolhosExpTypeSeq.derivWithin_evalOn (hS : IsHolhosExpTypeSeq I phi lam S)
    (hu : UniqueDiffOn ℝ I) {n : ℕ} (hn : 1 ≤ n) (f : polyGrowthSubalgebra (closure I))
    {x : ℝ} (hx : x ∈ I) :
    derivWithin ((S n).evalOn f) I x =
      (lam n / phi x) *
        ((S n).evalOn (polyGrowthCenterShift (closure I) x * f) x -
          (S n).polyCentralMomentFun 1 x * (S n).evalOn f x) :=
  (hS.hasDerivWithinAt_evalOn hn f hx).derivWithin (hu x hx)

/-- Whole-line `HasDerivAt` formula for `(S n).evalOn f` when `I` is open. -/
theorem IsHolhosExpTypeSeq.hasDerivAt_evalOn (hS : IsHolhosExpTypeSeq I phi lam S) (hI : IsOpen I)
    {n : ℕ} (hn : 1 ≤ n) (f : polyGrowthSubalgebra (closure I)) {x : ℝ} (hx : x ∈ I) :
    HasDerivAt ((S n).evalOn f)
      ((lam n / phi x) *
        ((S n).evalOn (polyGrowthCenterShift (closure I) x * f) x -
          (S n).polyCentralMomentFun 1 x * (S n).evalOn f x)) x :=
  (hS.hasDerivWithinAt_evalOn hn f hx).hasDerivAt (hI.mem_nhds hx)

/-- Whole-line `deriv` formula for `(S n).evalOn f` when `I` is open. -/
theorem IsHolhosExpTypeSeq.deriv_evalOn (hS : IsHolhosExpTypeSeq I phi lam S) (hI : IsOpen I)
    {n : ℕ} (hn : 1 ≤ n) (f : polyGrowthSubalgebra (closure I)) {x : ℝ} (hx : x ∈ I) :
    deriv ((S n).evalOn f) x =
      (lam n / phi x) *
        ((S n).evalOn (polyGrowthCenterShift (closure I) x * f) x -
          (S n).polyCentralMomentFun 1 x * (S n).evalOn f x) :=
  (hS.hasDerivAt_evalOn hI hn f hx).deriv

private lemma evalOn_centerShift_mul_eq_sub
    (L : polyGrowthSubalgebra (closure I) →ₚ[ℝ] C(I, ℝ))
    (f : polyGrowthSubalgebra (closure I)) (x : ℝ) :
    L.evalOn (polyGrowthCenterShift (closure I) x * f) x =
      L.evalOn (polyGrowthMonomial (closure I) 1 * f) x - x * L.evalOn f x := by
  rw [polyGrowthCenterShift_mul_eq_sub, L.evalOn_sub, L.evalOn_smul]

/-- Automatic `C^∞` smoothness on `I` for `(S n).evalOn f` (`n ≥ 1`). -/
theorem IsHolhosExpTypeSeq.contDiffOn_evalOn (hS : IsHolhosExpTypeSeq I phi lam S)
    (hu : UniqueDiffOn ℝ I) {n : ℕ} (hn : 1 ≤ n) (f : polyGrowthSubalgebra (closure I)) :
    ContDiffOn ℝ ∞ ((S n).evalOn f) I := by
  have hdiff : ∀ g : polyGrowthSubalgebra (closure I), DifferentiableOn ℝ ((S n).evalOn g) I :=
    fun g _ hx ↦ (hS.hasDerivWithinAt_evalOn hn g hx).differentiableWithinAt
  have hnat : ∀ (k : ℕ) (g : polyGrowthSubalgebra (closure I)),
      ContDiffOn ℝ k ((S n).evalOn g) I := fun k ↦ by
    induction k with
    | zero => exact fun g ↦ contDiffOn_zero.mpr (hdiff g).continuousOn
    | succ k ih =>
      intro g
      rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by norm_cast,
        contDiffOn_succ_iff_derivWithin hu]
      refine ⟨hdiff g, fun hω ↦ by simp at hω, ?_⟩
      have hmu1 : ContDiffOn ℝ k ((S n).polyCentralMomentFun 1) I := by
        have heq : (S n).polyCentralMomentFun 1 =
            fun x ↦ (S n).evalOn (polyGrowthMonomial (closure I) 1 * 1) x -
              x * (S n).evalOn 1 x := funext fun x ↦ by
          rw [(S n).polyCentralMomentFun_def, pow_one,
            ← mul_one (polyGrowthCenterShift (closure I) x), evalOn_centerShift_mul_eq_sub]
        rw [heq]
        exact (ih _).sub (contDiffOn_id.mul (ih 1))
      have hrhs : ContDiffOn ℝ k (fun x ↦ (lam n / phi x) *
          (((S n).evalOn (polyGrowthMonomial (closure I) 1 * g) x - x * (S n).evalOn g x) -
            (S n).polyCentralMomentFun 1 x * (S n).evalOn g x)) I :=
        (contDiffOn_const.div (hS.contDiffOn_profile.of_le (by simp))
          fun _ hx ↦ hS.profile_ne_zero hx).mul
          (((ih (polyGrowthMonomial (closure I) 1 * g)).sub (contDiffOn_id.mul (ih g))).sub
            (hmu1.mul (ih g)))
      exact hrhs.congr fun x hx ↦ by
        rw [hS.derivWithin_evalOn hu hn g hx, evalOn_centerShift_mul_eq_sub]
  exact contDiffOn_infty.mpr fun k ↦ hnat k f

/-- Smoothness of `x ↦ (S n).evalOn (ψ_x ^ m * f) x` on `I` (`n ≥ 1`). -/
theorem IsHolhosExpTypeSeq.contDiffOn_centerShift_pow_mul (hS : IsHolhosExpTypeSeq I phi lam S)
    (hu : UniqueDiffOn ℝ I) {n : ℕ} (hn : 1 ≤ n) (m : ℕ)
    (f : polyGrowthSubalgebra (closure I)) :
    ContDiffOn ℝ ∞
      (fun x ↦ (S n).evalOn (polyGrowthCenterShift (closure I) x ^ m * f) x) I := by
  rw [show (fun x ↦ (S n).evalOn (polyGrowthCenterShift (closure I) x ^ m * f) x) =
      fun x ↦ ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (-x) ^ (m - k) *
        (S n).evalOn (polyGrowthMonomial (closure I) k * f) x from
    funext fun x ↦ (S n).evalOn_centerShift_pow_mul_eq_sum f m x]
  exact ContDiffOn.sum fun k _ ↦
    (contDiffOn_const.mul (contDiffOn_id.neg.pow (m - k))).mul (hS.contDiffOn_evalOn hu hn _)

/-- Every central moment `(S n).polyCentralMomentFun s` (`n ≥ 1`) is `C^∞` on `I`. -/
theorem IsHolhosExpTypeSeq.contDiffOn_polyCentralMomentFun (hS : IsHolhosExpTypeSeq I phi lam S)
    (hu : UniqueDiffOn ℝ I) {n : ℕ} (hn : 1 ≤ n) (s : ℕ) :
    ContDiffOn ℝ ∞ ((S n).polyCentralMomentFun s) I := by
  rw [show (S n).polyCentralMomentFun s =
      fun x ↦ (S n).evalOn (polyGrowthCenterShift (closure I) x ^ s * 1) x from
    funext fun x ↦ by rw [mul_one, ← (S n).polyCentralMomentFun_def]]
  exact hS.contDiffOn_centerShift_pow_mul hu hn s 1

private lemma choose_mul_sub_eq_aux (r k : ℕ) :
    (r + 1).choose k * (r + 1 - k) = (r + 1) * r.choose k := by
  induction r generalizing k with
  | zero => rcases k with _ | _ | k <;> simp
  | succ r ih =>
    rcases k with _ | k
    · simp
    · rw [Nat.choose_succ_succ (r + 1) k, Nat.succ_sub_succ_eq_sub, Nat.add_mul, ih k]
      rcases le_or_gt k r with hle | hgt
      · rw [show r + 1 - k = (r - k) + 1 by omega, Nat.mul_add, mul_one,
          show r - k = r + 1 - (k + 1) by omega, ih (k + 1), Nat.choose_succ_succ r k]; ring
      · rw [Nat.sub_eq_zero_of_le (by omega : r + 1 ≤ k), mul_zero, add_zero,
          Nat.choose_eq_zero_of_lt hgt, Nat.choose_eq_zero_of_lt (by omega : r + 1 < k + 1)]; simp

/-- `HasDerivWithinAt` form of Lemma `\ref{lemma-derivative L psi^m f}` (with corrected factor
`(S_n (ψ_x^m f))(x)` in place of `(S_n f)(x)`), valid for all `m : ℕ`. -/
theorem IsHolhosExpTypeSeq.hasDerivWithinAt_centerShift_pow_mul
    (hS : IsHolhosExpTypeSeq I phi lam S) {n : ℕ} (hn : 1 ≤ n) (m : ℕ)
    (f : polyGrowthSubalgebra (closure I)) {x : ℝ} (hx : x ∈ I) :
    HasDerivWithinAt
      (fun y ↦ (S n).evalOn (polyGrowthCenterShift (closure I) y ^ m * f) y)
      ((lam n / phi x) *
          ((S n).evalOn (polyGrowthCenterShift (closure I) x ^ (m + 1) * f) x -
            (S n).polyCentralMomentFun 1 x *
              (S n).evalOn (polyGrowthCenterShift (closure I) x ^ m * f) x) -
        (m : ℝ) * (S n).evalOn (polyGrowthCenterShift (closure I) x ^ (m - 1) * f) x) I x := by
  cases m with
  | zero =>
    simpa [pow_zero, pow_one, one_mul, zero_mul, sub_zero] using hS.hasDerivWithinAt_evalOn hn f hx
  | succ r =>
    rw [show (fun y ↦ (S n).evalOn (polyGrowthCenterShift (closure I) y ^ (r + 1) * f) y) =
        fun y ↦ ∑ k ∈ Finset.range (r + 2), (((r + 1).choose k : ℝ) * (-y) ^ (r + 1 - k)) *
          (S n).evalOn (polyGrowthMonomial (closure I) k * f) y from
      funext fun y ↦ (S n).evalOn_centerShift_pow_mul_eq_sum f (r + 1) y]
    have hneg_id : HasDerivWithinAt (fun y : ℝ ↦ -y) (-1) I x := (hasDerivWithinAt_id x I).neg
    have hterm : ∀ k ∈ Finset.range (r + 2),
        HasDerivWithinAt
          (fun y ↦ (((r + 1).choose k : ℝ) * (-y) ^ (r + 1 - k)) *
            (S n).evalOn (polyGrowthMonomial (closure I) k * f) y)
          ((((r + 1).choose k : ℝ) * (-(r + 1 - k : ℕ) * (-x) ^ (r + 1 - k - 1))) *
              (S n).evalOn (polyGrowthMonomial (closure I) k * f) x +
            (((r + 1).choose k : ℝ) * (-x) ^ (r + 1 - k)) *
              ((lam n / phi x) *
                ((S n).evalOn (polyGrowthCenterShift (closure I) x *
                  (polyGrowthMonomial (closure I) k * f)) x -
                (S n).polyCentralMomentFun 1 x *
                  (S n).evalOn (polyGrowthMonomial (closure I) k * f) x))) I x := fun k _ ↦ by
      have hg : HasDerivWithinAt (fun y : ℝ ↦ ((r + 1).choose k : ℝ) * (-y) ^ (r + 1 - k))
          (((r + 1).choose k : ℝ) * (-(r + 1 - k : ℕ) * (-x) ^ (r + 1 - k - 1))) I x := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using
          (hneg_id.fun_pow (r + 1 - k)).const_mul (((r + 1).choose k : ℝ))
      exact hg.fun_mul (hS.hasDerivWithinAt_evalOn hn _ hx)
    refine (HasDerivWithinAt.fun_sum hterm).congr_deriv ?_
    rw [Finset.sum_add_distrib]
    have hsum1 :
        (∑ k ∈ Finset.range (r + 2),
          (((r + 1).choose k : ℝ) * (-(r + 1 - k : ℕ) * (-x) ^ (r + 1 - k - 1))) *
            (S n).evalOn (polyGrowthMonomial (closure I) k * f) x) =
        -((r + 1 : ℕ) : ℝ) *
          (S n).evalOn (polyGrowthCenterShift (closure I) x ^ r * f) x := by
      rw [Finset.sum_range_succ, Nat.sub_self, Nat.cast_zero, neg_zero, zero_mul, mul_zero,
        zero_mul, add_zero, (S n).evalOn_centerShift_pow_mul_eq_sum f r x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hcomb : (((r + 1).choose k : ℝ) * ((r + 1 - k : ℕ) : ℝ)) =
          ((r + 1 : ℕ) : ℝ) * (r.choose k : ℝ) := by exact_mod_cast choose_mul_sub_eq_aux r k
      rw [show r + 1 - k - 1 = r - k by omega]
      linear_combination -((-x) ^ (r - k) *
        (S n).evalOn (polyGrowthMonomial (closure I) k * f) x) * hcomb
    have hsum2 :
        (∑ k ∈ Finset.range (r + 2), (((r + 1).choose k : ℝ) * (-x) ^ (r + 1 - k)) *
          ((lam n / phi x) *
            ((S n).evalOn (polyGrowthCenterShift (closure I) x *
              (polyGrowthMonomial (closure I) k * f)) x -
            (S n).polyCentralMomentFun 1 x *
              (S n).evalOn (polyGrowthMonomial (closure I) k * f) x))) =
        (lam n / phi x) *
          ((S n).evalOn (polyGrowthCenterShift (closure I) x ^ (r + 2) * f) x -
            (S n).polyCentralMomentFun 1 x *
              (S n).evalOn (polyGrowthCenterShift (closure I) x ^ (r + 1) * f) x) := by
      rw [show polyGrowthCenterShift (closure I) x ^ (r + 2) * f =
            polyGrowthCenterShift (closure I) x ^ (r + 1) *
              (polyGrowthCenterShift (closure I) x * f) by rw [← mul_assoc, ← pow_succ],
        (S n).evalOn_centerShift_pow_mul_eq_sum _ (r + 1) x,
        (S n).evalOn_centerShift_pow_mul_eq_sum f (r + 1) x,
        Finset.mul_sum]
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show polyGrowthCenterShift (closure I) x *
            (polyGrowthMonomial (closure I) k * f) =
          polyGrowthMonomial (closure I) k *
            (polyGrowthCenterShift (closure I) x * f) by
        rw [← mul_assoc, mul_comm (polyGrowthCenterShift (closure I) x), mul_assoc]]
      ring
    rw [hsum1, hsum2, Nat.add_sub_cancel]; push_cast; ring

/-- Lemma `\ref{lemma-derivative L psi^m f}` (repaired): derivative within `I` of
`x ↦ (S_n (ψ_x^m f))(x)` for all `m : ℕ`. -/
theorem IsHolhosExpTypeSeq.derivWithin_centerShift_pow_mul
    (hS : IsHolhosExpTypeSeq I phi lam S) (hu : UniqueDiffOn ℝ I) {n : ℕ} (hn : 1 ≤ n) (m : ℕ)
    (f : polyGrowthSubalgebra (closure I)) {x : ℝ} (hx : x ∈ I) :
    derivWithin
        (fun y ↦ (S n).evalOn (polyGrowthCenterShift (closure I) y ^ m * f) y) I x =
      (lam n / phi x) *
          ((S n).evalOn (polyGrowthCenterShift (closure I) x ^ (m + 1) * f) x -
            (S n).polyCentralMomentFun 1 x *
              (S n).evalOn (polyGrowthCenterShift (closure I) x ^ m * f) x) -
        (m : ℝ) * (S n).evalOn (polyGrowthCenterShift (closure I) x ^ (m - 1) * f) x :=
  (hS.hasDerivWithinAt_centerShift_pow_mul hn m f hx).derivWithin (hu x hx)

/-- Lemma `\ref{lemma-recursive-formula-central-moments}`: Holhoș central-moment differential
recurrence `(λ_n / φ(x)) (μ_{n, s+1}(x) - μ_{n, 1}(x) μ_{n, s}(x)) = s μ_{n, s-1}(x) + μ_{n, s}'(x)`
on `I` (`n ≥ 1`, `s : ℕ`). -/
theorem IsHolhosExpTypeSeq.centralMoment_recurrence (hS : IsHolhosExpTypeSeq I phi lam S)
    (hu : UniqueDiffOn ℝ I) {n : ℕ} (hn : 1 ≤ n) (s : ℕ) {x : ℝ} (hx : x ∈ I) :
    (lam n / phi x) *
        ((S n).polyCentralMomentFun (s + 1) x -
          (S n).polyCentralMomentFun 1 x * (S n).polyCentralMomentFun s x) =
      (s : ℝ) * (S n).polyCentralMomentFun (s - 1) x +
        derivWithin ((S n).polyCentralMomentFun s) I x := by
  have hd := hS.derivWithin_centerShift_pow_mul hu hn s 1 hx
  simp only [mul_one, ← (S n).polyCentralMomentFun_def] at hd
  linarith

/-- Solved form of `centralMoment_recurrence` expressing `(S n).polyCentralMomentFun (s + 1) x`
explicitly in terms of orders `1`, `s - 1`, and `s`. -/
theorem IsHolhosExpTypeSeq.polyCentralMomentFun_succ_eq (hS : IsHolhosExpTypeSeq I phi lam S)
    (hu : UniqueDiffOn ℝ I) {n : ℕ} (hn : 1 ≤ n) (s : ℕ) {x : ℝ} (hx : x ∈ I) :
    (S n).polyCentralMomentFun (s + 1) x =
      (S n).polyCentralMomentFun 1 x * (S n).polyCentralMomentFun s x +
        (phi x / lam n) *
          ((s : ℝ) * (S n).polyCentralMomentFun (s - 1) x +
            derivWithin ((S n).polyCentralMomentFun s) I x) := by
  have hrec := hS.centralMoment_recurrence hu hn s hx
  have hphi0 : phi x ≠ 0 := hS.profile_ne_zero hx
  have hlam0 : lam n ≠ 0 := (hS.scale_pos hn).ne'
  calc
    (S n).polyCentralMomentFun (s + 1) x
      = (S n).polyCentralMomentFun 1 x * (S n).polyCentralMomentFun s x +
          (phi x / lam n) * ((lam n / phi x) *
            ((S n).polyCentralMomentFun (s + 1) x -
              (S n).polyCentralMomentFun 1 x * (S n).polyCentralMomentFun s x)) := by
        field_simp; ring
    _ = (S n).polyCentralMomentFun 1 x * (S n).polyCentralMomentFun s x +
          (phi x / lam n) *
            ((s : ℝ) * (S n).polyCentralMomentFun (s - 1) x +
              derivWithin ((S n).polyCentralMomentFun s) I x) := by
        rw [hrec]

/-- Polynomial degree bound for quadratic profiles (Section 3): when `phi` agrees on `I` with a
polynomial of degree `≤ 2` and `(S n).polyCentralMomentFun 1` agrees on `I` with a polynomial of
degree `≤ 1`, every central moment `(S n).polyCentralMomentFun s` (`n ≥ 1`) agrees on `I` with a
polynomial of degree `≤ s`. -/
theorem IsHolhosExpTypeSeq.exists_polynomial_natDegree_le_polyCentralMomentFun
    (hS : IsHolhosExpTypeSeq I phi lam S) (hu : UniqueDiffOn ℝ I)
    (hphi : ∃ p : ℝ[X], p.natDegree ≤ 2 ∧ Set.EqOn phi (fun x ↦ p.eval x) I)
    {n : ℕ} (hn : 1 ≤ n)
    (hmu1 : ∃ p₁ : ℝ[X], p₁.natDegree ≤ 1 ∧
      Set.EqOn ((S n).polyCentralMomentFun 1) (fun x ↦ p₁.eval x) I)
    (s : ℕ) :
    ∃ q : ℝ[X], q.natDegree ≤ s ∧
      Set.EqOn ((S n).polyCentralMomentFun s) (fun x ↦ q.eval x) I := by
  obtain ⟨p, hp_deg, hp_eq⟩ := hphi
  obtain ⟨p₁, hp₁_deg, hp₁_eq⟩ := hmu1
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    match s with
    | 0 => exact ⟨1, by simp, fun _ hx ↦ by simp [polyCentralMomentFun_zero _ hx (hS.map_one hn)]⟩
    | 1 => exact ⟨p₁, hp₁_deg, hp₁_eq⟩
    | r + 2 =>
      obtain ⟨q₀, hq₀_deg, hq₀_eq⟩ := ih r (by omega)
      obtain ⟨q₁, hq₁_deg, hq₁_eq⟩ := ih (r + 1) (by omega)
      let inner : ℝ[X] := Polynomial.C ((r + 1 : ℕ) : ℝ) * q₀ + Polynomial.derivative q₁
      have hinner_deg : inner.natDegree ≤ r := by
        refine Polynomial.natDegree_add_le_of_degree_le
          ((Polynomial.natDegree_C_mul_le _ _).trans hq₀_deg) ?_
        have hd := Polynomial.natDegree_derivative_le q₁; omega
      let q : ℝ[X] := p₁ * q₁ + p * inner * Polynomial.C ((lam n)⁻¹)
      have hq_deg : q.natDegree ≤ r + 2 := by
        refine Polynomial.natDegree_add_le_of_degree_le
          ((Polynomial.natDegree_mul_le_of_le hp₁_deg hq₁_deg).trans (by omega)) ?_
        exact ((Polynomial.natDegree_mul_C_le _ _).trans
          (Polynomial.natDegree_mul_le_of_le hp_deg hinner_deg)).trans (by omega)
      refine ⟨q, hq_deg, fun x hx ↦ ?_⟩
      have hdq₁ : derivWithin ((S n).polyCentralMomentFun (r + 1)) I x =
          (Polynomial.derivative q₁).eval x := by
        have h1 := (((q₁.hasDerivAt x).hasDerivWithinAt).congr hq₁_eq
          (hq₁_eq hx)).derivWithin (hu x hx)
        simpa [Polynomial.deriv] using h1
      rw [hS.polyCentralMomentFun_succ_eq hu hn (r + 1) hx, Nat.add_sub_cancel,
        hp₁_eq hx, hq₁_eq hx, hq₀_eq hx, hp_eq hx, hdq₁]
      simp [q, inner, div_eq_mul_inv]
      ring

private lemma iteratedDerivWithin_mul_contDiffOn {f g : ℝ → ℝ} {I : Set ℝ} {x : ℝ}
    (hu : UniqueDiffOn ℝ I) (hx : x ∈ I)
    (hf : ContDiffOn ℝ ∞ f I) (hg : ContDiffOn ℝ ∞ g I) (k : ℕ) :
    iteratedDerivWithin k (fun y ↦ f y * g y) I x =
      ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * iteratedDerivWithin i f I x * iteratedDerivWithin (k - i) g I x :=
  iteratedDerivWithin_mul_of_hasIteratedDerivOrderWithinAt hu hx
    (HasIteratedDerivOrderWithinAt.of_contDiffOn hu hx (hf.of_le (by simp)))
    (HasIteratedDerivOrderWithinAt.of_contDiffOn hu hx (hg.of_le (by simp)))

private lemma isBigO_mul_inv_pow {a b : ℕ → ℝ} {p q : ℕ}
    (ha : a =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ p)⁻¹)
    (hb : b =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ q)⁻¹) :
    (fun n : ℕ ↦ a n * b n) =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ (p + q))⁻¹ := by
  refine (ha.mul hb).congr' (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [pow_add, mul_inv, mul_comm]

private lemma isBigO_inv_pow_mono {a : ℕ → ℝ} {p q : ℕ} (hpq : q ≤ p)
    (ha : a =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ p)⁻¹) :
    a =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ q)⁻¹ := by
  refine ha.trans (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hq_pos : 0 < (n : ℝ) ^ q := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity)),
    abs_of_pos (inv_pos.mpr hq_pos), one_mul]
  exact inv_anti₀ hq_pos (pow_le_pow_right₀ hn1 hpq)

/-- Holhoș central-moment derivative decay (`\ref{condition-central-moments-holhos}`): if
`α * n ≤ λ_n` eventually for some `α > 0` and the first central moment satisfies
`μ_{n, 1}^{(k)}(x) = O(n⁻¹)` for all `k ≤ K + Smax`, then for every `s ≤ Smax` and `k ≤ K`,
`iteratedDerivWithin k ((S n).polyCentralMomentFun s) I x = O(n ^ (-⌊(s + 1) / 2⌋))`. -/
theorem IsHolhosExpTypeSeq.iteratedDerivWithin_polyCentralMomentFun_isBigO
    (hS : IsHolhosExpTypeSeq I phi lam S) (hu : UniqueDiffOn ℝ I) {x : ℝ} (hx : x ∈ I)
    {α : ℝ} (hα : 0 < α) (hlam : ∀ᶠ n : ℕ in atTop, α * (n : ℝ) ≤ lam n)
    {Smax K : ℕ}
    (hmu1 : ∀ k ≤ K + Smax,
      (fun n : ℕ ↦ iteratedDerivWithin k ((S n).polyCentralMomentFun 1) I x)
        =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ 1)⁻¹)
    {s k : ℕ} (hs : s ≤ Smax) (hk : k ≤ K) :
    (fun n : ℕ ↦ iteratedDerivWithin k ((S n).polyCentralMomentFun s) I x)
      =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ ((s + 1) / 2))⁻¹ := by
  have hinv_lam : (fun n : ℕ ↦ (lam n)⁻¹) =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ 1)⁻¹ := by
    refine Asymptotics.IsBigO.of_bound α⁻¹ ?_
    filter_upwards [hlam, eventually_ge_atTop 1] with n hn_lam hn1
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlam_pos : 0 < lam n := lt_of_lt_of_le (mul_pos hα hn_pos) hn_lam
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam_pos),
      abs_of_pos (inv_pos.mpr (by positivity)), pow_one, ← mul_inv]
    exact inv_anti₀ (mul_pos hα hn_pos) hn_lam
  have hmain : ∀ m ≤ Smax, ∀ j ≤ K + (Smax - m),
      (fun n : ℕ ↦ iteratedDerivWithin j ((S n).polyCentralMomentFun m) I x)
        =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ ((m + 1) / 2))⁻¹ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm j hj
      match m with
      | 0 =>
        cases j with
        | zero =>
          refine Asymptotics.IsBigO.of_bound 1 ?_
          filter_upwards [eventually_ge_atTop 1] with n hn
          simp [polyCentralMomentFun_zero _ hx (hS.map_one hn)]
        | succ j =>
          refine (Asymptotics.isBigO_zero _ _).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
          filter_upwards [eventually_ge_atTop 1] with n hn
          have heq : Set.EqOn ((S n).polyCentralMomentFun 0) (fun _ ↦ (1 : ℝ)) I := fun _ hy ↦
            polyCentralMomentFun_zero _ hy (hS.map_one hn)
          have hzero : ∀ (k : ℕ) (y : ℝ),
              iteratedDerivWithin (k + 1) (fun _ : ℝ ↦ (1 : ℝ)) I y = 0 := by
            intro k
            induction k with
            | zero =>
              intro y
              rw [iteratedDerivWithin_one]
              exact congr_fun (derivWithin_const I (1 : ℝ)) y
            | succ k ihk =>
              intro y
              rw [iteratedDerivWithin_succ, derivWithin_congr (fun z _ ↦ ihk z) (ihk y)]
              exact congr_fun (derivWithin_const I (0 : ℝ)) y
          rw [iteratedDerivWithin_congr heq hx, hzero j x]
      | 1 =>
        simpa only [show (1 + 1) / 2 = 1 from rfl] using hmu1 j (by omega)
      | r + 2 =>
        have hih_r : ∀ i ≤ j,
            (fun n : ℕ ↦ iteratedDerivWithin i ((S n).polyCentralMomentFun r) I x)
              =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ ((r + 1) / 2))⁻¹ := fun i hi ↦
          ih r (by omega) (by omega) i (by omega)
        have hih_r1 : ∀ i ≤ j + 1,
            (fun n : ℕ ↦ iteratedDerivWithin i ((S n).polyCentralMomentFun (r + 1)) I x)
              =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ ((r + 2) / 2))⁻¹ := fun i hi ↦
          ih (r + 1) (by omega) (by omega) i (by omega)
        have hexp : ∀ᶠ n : ℕ in atTop,
            iteratedDerivWithin j ((S n).polyCentralMomentFun (r + 2)) I x =
              (∑ i ∈ Finset.range (j + 1),
                (j.choose i : ℝ) * iteratedDerivWithin i ((S n).polyCentralMomentFun 1) I x *
                  iteratedDerivWithin (j - i) ((S n).polyCentralMomentFun (r + 1)) I x) +
              (lam n)⁻¹ * ∑ i ∈ Finset.range (j + 1),
                (j.choose i : ℝ) * iteratedDerivWithin i phi I x *
                  (((r + 1 : ℕ) : ℝ) *
                      iteratedDerivWithin (j - i) ((S n).polyCentralMomentFun r) I x +
                    iteratedDerivWithin (j - i + 1) ((S n).polyCentralMomentFun (r + 1)) I x) := by
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hcont1 := hS.contDiffOn_polyCentralMomentFun hu hn 1
          have hcontr := hS.contDiffOn_polyCentralMomentFun hu hn r
          have hcontr1 := hS.contDiffOn_polyCentralMomentFun hu hn (r + 1)
          have hinner_cont : ContDiffOn ℝ ∞ (fun y ↦
              ((r + 1 : ℕ) : ℝ) * (S n).polyCentralMomentFun r y +
                derivWithin ((S n).polyCentralMomentFun (r + 1)) I y) I :=
            (contDiffOn_const.mul hcontr).add (hcontr1.derivWithin hu (by simp))
          have heq : Set.EqOn ((S n).polyCentralMomentFun (r + 2)) (fun y ↦
              (S n).polyCentralMomentFun 1 y * (S n).polyCentralMomentFun (r + 1) y +
                (lam n)⁻¹ * (phi y * (((r + 1 : ℕ) : ℝ) * (S n).polyCentralMomentFun r y +
                  derivWithin ((S n).polyCentralMomentFun (r + 1)) I y))) I := fun y hy ↦ by
            rw [hS.polyCentralMomentFun_succ_eq hu hn (r + 1) hy, Nat.add_sub_cancel,
              div_eq_mul_inv]; ring
          have hd_r1 : ContDiffOn ℝ ∞ (derivWithin ((S n).polyCentralMomentFun (r + 1)) I) I :=
            hcontr1.derivWithin hu (by simp)
          rw [iteratedDerivWithin_congr heq hx,
            iteratedDerivWithin_fun_add hx hu ((hcont1.mul hcontr1 x hx).of_le (by simp))
              ((contDiffOn_const.mul (hS.contDiffOn_profile.mul hinner_cont) x hx).of_le (by simp)),
            iteratedDerivWithin_mul_contDiffOn hu hx hcont1 hcontr1 j,
            iteratedDerivWithin_const_mul_field,
            iteratedDerivWithin_mul_contDiffOn hu hx hS.contDiffOn_profile hinner_cont j]
          congr 1; congr 1
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [iteratedDerivWithin_fun_add hx hu ((contDiffOn_const.mul hcontr x hx).of_le (by simp))
              ((hd_r1 x hx).of_le (by simp)),
            iteratedDerivWithin_const_mul_field,
            ← iteratedDerivWithin_succ',
            show j - i + 1 = (j - i).succ from rfl]
        have hterm1 : (fun n : ℕ ↦ ∑ i ∈ Finset.range (j + 1),
            (j.choose i : ℝ) * iteratedDerivWithin i ((S n).polyCentralMomentFun 1) I x *
              iteratedDerivWithin (j - i) ((S n).polyCentralMomentFun (r + 1)) I x)
            =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ ((r + 3) / 2))⁻¹ := by
          rw [show (fun n : ℕ ↦ ∑ i ∈ Finset.range (j + 1),
              (j.choose i : ℝ) * iteratedDerivWithin i ((S n).polyCentralMomentFun 1) I x *
                iteratedDerivWithin (j - i) ((S n).polyCentralMomentFun (r + 1)) I x) =
              ∑ i ∈ Finset.range (j + 1), fun n : ℕ ↦
                (j.choose i : ℝ) * iteratedDerivWithin i ((S n).polyCentralMomentFun 1) I x *
                  iteratedDerivWithin (j - i) ((S n).polyCentralMomentFun (r + 1)) I x by
            ext n; simp]
          refine Asymptotics.IsBigO.sum fun i hi ↦ ?_
          have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hprod := isBigO_mul_inv_pow (hmu1 i (by omega)) (hih_r1 (j - i) (by omega))
          have hcmul := hprod.const_mul_left (j.choose i : ℝ)
          refine (isBigO_inv_pow_mono (by omega : (r + 3) / 2 ≤ 1 + (r + 2) / 2) hcmul).congr'
            (Eventually.of_forall fun _ ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)
        have hterm2 : (fun n : ℕ ↦ (lam n)⁻¹ * ∑ i ∈ Finset.range (j + 1),
            (j.choose i : ℝ) * iteratedDerivWithin i phi I x *
              (((r + 1 : ℕ) : ℝ) *
                  iteratedDerivWithin (j - i) ((S n).polyCentralMomentFun r) I x +
                iteratedDerivWithin (j - i + 1) ((S n).polyCentralMomentFun (r + 1)) I x))
            =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ ((r + 3) / 2))⁻¹ := by
          have hsum : (fun n : ℕ ↦ ∑ i ∈ Finset.range (j + 1),
              (j.choose i : ℝ) * iteratedDerivWithin i phi I x *
                (((r + 1 : ℕ) : ℝ) *
                    iteratedDerivWithin (j - i) ((S n).polyCentralMomentFun r) I x +
                  iteratedDerivWithin (j - i + 1) ((S n).polyCentralMomentFun (r + 1)) I x))
              =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ ((r + 1) / 2))⁻¹ := by
            rw [show (fun n : ℕ ↦ ∑ i ∈ Finset.range (j + 1),
                (j.choose i : ℝ) * iteratedDerivWithin i phi I x *
                  (((r + 1 : ℕ) : ℝ) *
                      iteratedDerivWithin (j - i) ((S n).polyCentralMomentFun r) I x +
                    iteratedDerivWithin (j - i + 1) ((S n).polyCentralMomentFun (r + 1)) I x)) =
                ∑ i ∈ Finset.range (j + 1), fun n : ℕ ↦
                  (j.choose i : ℝ) * iteratedDerivWithin i phi I x *
                    (((r + 1 : ℕ) : ℝ) *
                        iteratedDerivWithin (j - i) ((S n).polyCentralMomentFun r) I x +
                      iteratedDerivWithin (j - i + 1) ((S n).polyCentralMomentFun (r + 1)) I x) by
              ext n; simp]
            refine Asymptotics.IsBigO.sum fun i hi ↦ ?_
            have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have ha := (hih_r (j - i) (by omega)).const_mul_left ((r + 1 : ℕ) : ℝ)
            have hb := isBigO_inv_pow_mono (by omega : (r + 1) / 2 ≤ (r + 2) / 2)
              (hih_r1 (j - i + 1) (by omega))
            exact (ha.add hb).const_mul_left ((j.choose i : ℝ) * iteratedDerivWithin i phi I x)
          have hprod := isBigO_mul_inv_pow hinv_lam hsum
          refine hprod.congr' (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun n ↦ ?_)
          rw [show 1 + (r + 1) / 2 = (r + 3) / 2 by omega]
        exact (hterm1.add hterm2).congr'
          (hexp.mono fun _ h ↦ h.symm) (Eventually.of_forall fun _ ↦ rfl)
  exact hmain s hs k (by omega)

/-- Zeroth-derivative specialization (`k = 0`) of
`IsHolhosExpTypeSeq.iteratedDerivWithin_polyCentralMomentFun_isBigO`:
`(S n).polyCentralMomentFun s x = O(n ^ (-⌊(s + 1) / 2⌋))` as `n → ∞`. -/
theorem IsHolhosExpTypeSeq.polyCentralMomentFun_isBigO
    (hS : IsHolhosExpTypeSeq I phi lam S) (hu : UniqueDiffOn ℝ I) {x : ℝ} (hx : x ∈ I)
    {α : ℝ} (hα : 0 < α) (hlam : ∀ᶠ n : ℕ in atTop, α * (n : ℝ) ≤ lam n) {Smax : ℕ}
    (hmu1 : ∀ k ≤ Smax,
      (fun n : ℕ ↦ iteratedDerivWithin k ((S n).polyCentralMomentFun 1) I x)
        =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ 1)⁻¹)
    {s : ℕ} (hs : s ≤ Smax) :
    (fun n : ℕ ↦ (S n).polyCentralMomentFun s x)
      =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ ((s + 1) / 2))⁻¹ := by
  simpa using hS.iteratedDerivWithin_polyCentralMomentFun_isBigO
    (K := 0) (Smax := Smax) hu hx hα hlam (by simpa only [zero_add] using hmu1) hs le_rfl

/-- All derivatives of the first central moment of `stancuExpTypeOp a b ha hab` decay as
`O(n⁻¹)` at every `x ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem stancuExpTypeOp_iteratedDerivWithin_polyCentralMomentFun_one_isBigO
    (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    (fun n : ℕ ↦ iteratedDerivWithin k
      ((stancuExpTypeOp a b ha hab n).polyCentralMomentFun 1) (Set.Ioo (0 : ℝ) 1) x)
      =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ 1)⁻¹ := by
  have heq : ∀ᶠ n : ℕ in atTop,
      iteratedDerivWithin k
        ((stancuExpTypeOp a b ha hab n).polyCentralMomentFun 1) (Set.Ioo (0 : ℝ) 1) x =
      iteratedDerivWithin k (fun y : ℝ ↦ (a - b * y) / ((n : ℝ) + b)) (Set.Ioo (0 : ℝ) 1) x := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact iteratedDerivWithin_congr
      (fun _ hy ↦ stancuExpTypeOp_polyCentralMomentFun_one a b ha hab hn hy) hx
  have hderiv_val : ∀ n : ℕ,
      iteratedDerivWithin k (fun y : ℝ ↦ (a - b * y) / ((n : ℝ) + b)) (Set.Ioo (0 : ℝ) 1) x =
        ((n : ℝ) + b)⁻¹ * iteratedDerivWithin k (fun y : ℝ ↦ a - b * y) (Set.Ioo (0 : ℝ) 1) x := by
    intro n
    have hfun : (fun y : ℝ ↦ (a - b * y) / ((n : ℝ) + b)) =
        fun y : ℝ ↦ ((n : ℝ) + b)⁻¹ * (a - b * y) := by ext y; ring
    rw [hfun, iteratedDerivWithin_const_mul_field]
  refine (Asymptotics.IsBigO.of_bound
    (|iteratedDerivWithin k (fun y : ℝ ↦ a - b * y) (Set.Ioo (0 : ℝ) 1) x|) ?_).congr'
    (heq.mono fun _ h ↦ h.symm) (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnb_pos : 0 < (n : ℝ) + b := by linarith
  rw [hderiv_val n, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_pos (inv_pos.mpr hnb_pos), abs_of_pos (inv_pos.mpr (by positivity : 0 < (n : ℝ) ^ 1)),
    pow_one, mul_comm]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hn_pos (by linarith)) (abs_nonneg _)

end HolhosCalculus

end Papers.arxiv_2309_09099
