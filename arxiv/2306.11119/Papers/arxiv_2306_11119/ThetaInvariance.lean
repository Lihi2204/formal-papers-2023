module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cellarosi, Tariq Osman, "Bounds
   for smooth theta sums with rational parameters", arXiv:2306.11119v2,
   https://arxiv.org/abs/2306.11119v2, DOI: https://doi.org/10.1016/j.jnt.2024.10.002. Original
   paper copyright (c) 2023 Francesco Cellarosi, Tariq Osman, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11119.Basic
public import Papers.arxiv_2306_11119.HeisenbergRegular

import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lattice Summability, Poisson Summation, and `Δ`-Invariance of `|Θ_f|`

This module establishes the invariance of the Jacobi theta modulus `thetaMod f` under the discrete
subgroups `DeltaGroup k` and `GammaGroup k` of `AffineSL2 k`, corresponding to Theorem
`\label{theorem-Jacobi-1-2-3}` ("Jacobi 1-3") of Cellarosi and Osman's paper
*Bounds for Smooth Theta Sums with Rational Parameters* (`arXiv:2306.11119`):

- Multi-dimensional integer lattice summability of shifted Japanese-bracket powers
  `(1 + a ‖intVec n - v‖²)^{-η/2}` (`k < η`, `0 < a`) and absolute summability of the series
  defining `thetaMod f z φ ξ` for `f ∈ S_η(ℝ^k)`.
- Multi-dimensional Poisson summation on `EuclideanSpace ℝ (Fin k)` derived from multivariate
  Fourier series on `UnitAddTorus (Fin k)`
  (`UnitAddTorus.hasSum_mFourier_series_apply_of_summable`).
- Invariance of `thetaMod f` under each generator `rhoInt m n`, `rho2 k`, and `rho1 k`, and hence
  under the entire invariance lattice `DeltaGroup k` and its finite-index subgroup `GammaGroup k`.

## Main declarations

- `summable_inv_one_add_norm_sq_rpow_intVec`, `summable_thetaMod_summand`.
- `poisson_summation_euclidean`.
- `thetaMod_invariant_rhoInt`, `thetaMod_invariant_rho2`, `thetaMod_invariant_rho1`,
  `thetaMod_invariant_DeltaGroup`, `thetaMod_invariant_GammaGroup`.

## Source correspondence

- `background_material-01.tex`:
  Theorem `\ref{theorem-Jacobi-1-2-3}` (lines 397–408) and invariance under `Γ < Δ` (lines 420–429).
-/

public section

namespace Papers.arxiv_2306_11119

open Complex Real MeasureTheory UpperHalfPlane Filter Topology
open scoped MatrixGroups RealInnerProductSpace

private lemma continuous_eChar : Continuous eChar := by
  rw [funext eChar_def]; fun_prop

/-! ### Section 1: Multi-Dimensional Lattice Summability -/

private lemma summable_one_add_sq_rpow_int {p c : ℝ} (hp : 1 < p) (hc : 0 < c) (r : ℝ) :
    Summable fun m : ℤ ↦ (1 + c * ((m : ℝ) - r) ^ 2) ^ (-(p / 2)) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  rw [← (Equiv.addRight (round r)).summable_iff]
  set δ : ℝ := (round r : ℝ) - r
  have hδ : |δ| ≤ 1 / 2 := by
    have h := abs_sub_round r
    rwa [abs_sub_comm] at h
  have hdom_sum : Summable fun m : ℤ ↦
      (if m = 0 then (1 : ℝ) else 0) + (c / 4) ^ (-(p / 2)) * |(m : ℝ)| ^ (-p) := by
    refine (summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_).add
      ((Real.summable_abs_int_rpow hp).mul_left _)
    simp [Finset.mem_singleton.not.mp hm]
  refine Summable.of_nonneg_of_le (fun m ↦ Real.rpow_nonneg (by positivity) _) (fun m ↦ ?_) hdom_sum
  change (1 + c * (((m + round r : ℤ) : ℝ) - r) ^ 2) ^ (-(p / 2)) ≤ _
  have hshift : ((m + round r : ℤ) : ℝ) - r = (m : ℝ) + δ := by
    simp only [Int.cast_add, δ]; ring
  rw [hshift]
  by_cases hm : m = 0
  · subst hm
    have h1 : (1 + c * ((0 : ℝ) + δ) ^ 2) ^ (-(p / 2)) ≤ 1 := by
      simpa only [Real.one_rpow] using
        Real.rpow_le_rpow_of_nonpos zero_lt_one (le_add_of_nonneg_right (by positivity))
          (by linarith)
    have h2 : 0 ≤ (c / 4) ^ (-(p / 2)) * |((0 : ℤ) : ℝ)| ^ (-p) := by positivity
    simpa only [Int.cast_zero, ↓reduceIte] using h1.trans (le_add_of_nonneg_right h2)
  · simp only [hm, ↓reduceIte, zero_add]
    have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
      have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm
      exact_mod_cast this
    have habs : (1 / 2 : ℝ) * |(m : ℝ)| ≤ |(m : ℝ) + δ| := by
      have htri := abs_sub_abs_le_abs_add (m : ℝ) δ
      linarith [abs_nonneg (m : ℝ)]
    have hsq : (1 / 4 : ℝ) * |(m : ℝ)| ^ 2 ≤ ((m : ℝ) + δ) ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) habs 2
      rw [sq_abs] at h
      linarith
    have hbase : (c / 4) * |(m : ℝ)| ^ 2 ≤ 1 + c * ((m : ℝ) + δ) ^ 2 := by nlinarith
    have hpos : 0 < (c / 4) * |(m : ℝ)| ^ 2 := by
      have hmpos : 0 < |(m : ℝ)| := by linarith
      positivity
    calc (1 + c * ((m : ℝ) + δ) ^ 2) ^ (-(p / 2))
        ≤ ((c / 4) * |(m : ℝ)| ^ 2) ^ (-(p / 2)) :=
          Real.rpow_le_rpow_of_nonpos hpos hbase (by linarith)
      _ = (c / 4) ^ (-(p / 2)) * (|(m : ℝ)| ^ (2 : ℝ)) ^ (-(p / 2)) := by
          rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_two]
      _ = (c / 4) ^ (-(p / 2)) * |(m : ℝ)| ^ (-p) := by
          rw [← Real.rpow_mul (abs_nonneg _)]
          congr 2; ring

private lemma summable_fin_prod_of_nonneg :
    ∀ {k : ℕ} (g : Fin k → ℤ → ℝ),
      (∀ i m, 0 ≤ g i m) → (∀ i, Summable (g i)) →
        Summable fun n : Fin k → ℤ ↦ ∏ i : Fin k, g i (n i)
  | 0, _, _, _ => Summable.of_finite
  | k + 1, g, hnn, hsum => by
      have ih := summable_fin_prod_of_nonneg (fun j : Fin k ↦ g j.succ)
        (fun j m ↦ hnn j.succ m) (fun j ↦ hsum j.succ)
      rw [← (Fin.consEquiv (fun _ : Fin (k + 1) ↦ ℤ)).summable_iff]
      change Summable fun p : ℤ × (Fin k → ℤ) ↦
        ∏ i : Fin (k + 1), g i (Fin.consEquiv (fun _ ↦ ℤ) p i)
      have hfun : (fun p : ℤ × (Fin k → ℤ) ↦
          ∏ i : Fin (k + 1), g i (Fin.consEquiv (fun _ ↦ ℤ) p i)) =
          fun p : ℤ × (Fin k → ℤ) ↦ g 0 p.1 * ∏ j : Fin k, g j.succ (p.2 j) := by
        ext ⟨m, n⟩
        simp [Fin.prod_univ_succ]
      rw [hfun, summable_prod_of_nonneg]
      · refine ⟨fun m ↦ ih.mul_left (g 0 m), ?_⟩
        simp_rw [tsum_mul_left]
        exact (hsum 0).mul_right _
      · intro ⟨m, n⟩
        exact mul_nonneg (hnn 0 m) (Finset.prod_nonneg fun j _ ↦ hnn j.succ (n j))

/-- Shifted Japanese-bracket powers `(1 + a ‖intVec n - v‖²)^{-η/2}` are summable over `ℤ^k`
whenever `k < η` and `0 < a`. -/
theorem summable_inv_one_add_norm_sq_rpow_intVec {k : ℕ} {η : ℝ} (hη : (k : ℝ) < η)
    (a : ℝ) (ha : 0 < a) (v : EuclideanSpace ℝ (Fin k)) :
    Summable fun n : Fin k → ℤ ↦ (1 + a * ‖intVec n - v‖ ^ 2) ^ (-(η / 2)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Summable.of_finite
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hp : 1 < η / (k : ℝ) := (one_lt_div hk_pos).mpr hη
    have hc : 0 < (k : ℝ) * a := mul_pos hk_pos ha
    have hη_pos : 0 < η := hk_pos.trans hη
    let g : Fin k → ℤ → ℝ := fun i m ↦
      (1 + ((k : ℝ) * a) * ((m : ℝ) - v i) ^ 2) ^ (-((η / (k : ℝ)) / 2))
    have hprod_sum : Summable fun n : Fin k → ℤ ↦ ∏ i : Fin k, g i (n i) :=
      summable_fin_prod_of_nonneg g
        (fun _ _ ↦ Real.rpow_nonneg (by positivity) _)
        (fun i ↦ summable_one_add_sq_rpow_int hp hc (v i))
    refine Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (by positivity) _)
      (fun n ↦ ?_) hprod_sum
    have hw_sum : ∑ _ : Fin k, (k : ℝ)⁻¹ = 1 := by
      simp [Finset.sum_const, Fintype.card_fin, hk_pos.ne']
    have hamgm : ∏ i : Fin k, (1 + ((k : ℝ) * a) * ((n i : ℝ) - v i) ^ 2) ^ (k : ℝ)⁻¹ ≤
        ∑ i : Fin k, (k : ℝ)⁻¹ * (1 + ((k : ℝ) * a) * ((n i : ℝ) - v i) ^ 2) :=
      Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ (k : ℝ)⁻¹)
        (fun i ↦ 1 + ((k : ℝ) * a) * ((n i : ℝ) - v i) ^ 2)
        (fun _ _ ↦ inv_nonneg.mpr hk_pos.le) hw_sum (fun _ _ ↦ by positivity)
    have harith : (∑ i : Fin k, (k : ℝ)⁻¹ * (1 + ((k : ℝ) * a) * ((n i : ℝ) - v i) ^ 2)) =
        1 + a * ‖intVec n - v‖ ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
      have hsq_eq : (∑ i : Fin k, ((n i : ℝ) - v i) ^ 2) =
          ∑ i : Fin k, ‖(intVec n - v) i‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [PiLp.sub_apply, intVec_apply, Real.norm_eq_abs, sq_abs]
      rw [hsq_eq]
      field_simp [hk_pos.ne']
    have hprod_pos : 0 < ∏ i : Fin k, (1 + ((k : ℝ) * a) * ((n i : ℝ) - v i) ^ 2) ^ (k : ℝ)⁻¹ :=
      Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (by positivity) _
    calc (1 + a * ‖intVec n - v‖ ^ 2) ^ (-(η / 2))
        ≤ (∏ i : Fin k, (1 + ((k : ℝ) * a) * ((n i : ℝ) - v i) ^ 2) ^ (k : ℝ)⁻¹) ^
            (-(η / 2)) :=
          Real.rpow_le_rpow_of_nonpos hprod_pos (harith ▸ hamgm) (by linarith)
      _ = ∏ i : Fin k, ((1 + ((k : ℝ) * a) * ((n i : ℝ) - v i) ^ 2) ^ (k : ℝ)⁻¹) ^
            (-(η / 2)) :=
          (Real.finsetProd_rpow Finset.univ _ (fun i _ ↦ Real.rpow_nonneg (by positivity) _) _).symm
      _ = ∏ i : Fin k, g i (n i) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [← Real.rpow_mul (by positivity)]
          dsimp only [g]
          congr 1; ring

/-- For every regular cut-off `f ∈ S_η(ℝ^k)` (`k < η`), the series defining `thetaMod f z φ ξ` is
absolutely summable. -/
theorem summable_thetaMod_summand {k : ℕ} {η : ℝ} {f : EuclideanSpace ℝ (Fin k) → ℂ}
    (hη : (k : ℝ) < η) (hf : IsRegularCutoff η f) (z : ℍ) (φ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) :
    Summable fun n : Fin k → ℤ ↦
      phiTransform φ f (Real.sqrt z.im • (intVec n - ξ.2)) *
        eChar ((1 / 2) * ‖intVec n - ξ.2‖ ^ 2 * z.re + inner ℝ (intVec n) ξ.1) := by
  refine Summable.of_norm_bounded
    ((summable_inv_one_add_norm_sq_rpow_intVec hη z.im z.im_pos ξ.2).mul_left (kappaNorm η f))
    fun n ↦ ?_
  rw [norm_mul, norm_eChar, mul_one]
  have hbd := norm_phiTransform_le_kappaNorm hf (Real.sqrt z.im • (intVec n - ξ.2)) φ
  rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity)] at hbd
  have hnorm_sq : ‖Real.sqrt z.im • (intVec n - ξ.2)‖ ^ 2 = z.im * ‖intVec n - ξ.2‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt z.im_pos.le]
  simpa only [hnorm_sq] using hbd

/-! ### Section 2: Multi-Dimensional Poisson Summation -/

private lemma rpow_neg_shift_le {k : ℕ} {η a R : ℝ} (hη : 0 ≤ η) (ha : 0 < a)
    {x y : EuclideanSpace ℝ (Fin k)} (hx : ‖x‖ ≤ R) :
    (1 + a * ‖x + y‖ ^ 2) ^ (-(η / 2)) ≤
      (2 + 2 * a * R ^ 2) ^ (η / 2) * (1 + a * ‖y‖ ^ 2) ^ (-(η / 2)) := by
  have hy_tri : ‖y‖ ≤ ‖x + y‖ + R := by
    have h1 : ‖y‖ = ‖(x + y) - x‖ := by rw [add_sub_cancel_left]
    rw [h1]
    exact (norm_sub_le (x + y) x).trans (add_le_add le_rfl hx)
  have hy_sq : ‖y‖ ^ 2 ≤ 2 * ‖x + y‖ ^ 2 + 2 * R ^ 2 := by
    have hsq : ‖y‖ ^ 2 ≤ (‖x + y‖ + R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy_tri 2
    nlinarith [sq_nonneg (‖x + y‖ - R)]
  set M : ℝ := 2 + 2 * a * R ^ 2
  have hM_pos : 0 < M := by positivity
  have hineq : 1 + a * ‖y‖ ^ 2 ≤ M * (1 + a * ‖x + y‖ ^ 2) := by
    have hterm : 0 ≤ 2 * a ^ 2 * R ^ 2 * ‖x + y‖ ^ 2 := by positivity
    nlinarith
  have hrpow : (M * (1 + a * ‖x + y‖ ^ 2)) ^ (-(η / 2)) ≤ (1 + a * ‖y‖ ^ 2) ^ (-(η / 2)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hineq (by linarith)
  rw [Real.mul_rpow hM_pos.le (by positivity)] at hrpow
  have hmul := mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg hM_pos.le (η / 2))
  rwa [← mul_assoc, ← Real.rpow_add hM_pos, add_neg_cancel, Real.rpow_zero, one_mul] at hmul

private lemma integrable_inv_one_add_mul_norm_sq_sub {k : ℕ} {η a : ℝ} (hη : (k : ℝ) < η)
    (ha : 0 < a) (v : EuclideanSpace ℝ (Fin k)) :
    Integrable fun u : EuclideanSpace ℝ (Fin k) ↦ (1 + a * ‖u - v‖ ^ 2) ^ (-(η / 2)) := by
  have hscaled : Integrable fun u : EuclideanSpace ℝ (Fin k) ↦ (1 + a * ‖u‖ ^ 2) ^ (-(η / 2)) := by
    have h0 := (integrable_inv_one_add_norm_sq_rpow hη).comp_smul (Real.sqrt_pos.mpr ha).ne'
    refine h0.congr (Eventually.of_forall fun u ↦ ?_)
    have hsq : ‖Real.sqrt a • u‖ ^ 2 = a * ‖u‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt ha.le]
    simp only [hsq]
  exact hscaled.comp_sub_right v

private lemma mFourier_neg_coe_eq_eChar {k : ℕ} (m : Fin k → ℤ) (x : Fin k → ℝ) :
    UnitAddTorus.mFourier (-m) (fun i ↦ (x i : UnitAddCircle)) =
      eChar (-inner ℝ (intVec m) (WithLp.toLp 2 x)) := by
  change (∏ i : Fin k, fourier (-m i) (x i : UnitAddCircle)) = _
  simp_rw [fourier_coe_apply, Complex.ofReal_one, div_one, ← Complex.exp_sum]
  rw [eChar_def]
  congr 1
  rw [PiLp.inner_apply, Complex.ofReal_neg, Complex.ofReal_sum, mul_neg, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [intVec_apply, RCLike.inner_apply, conj_trivial, Complex.ofReal_mul,
    Complex.ofReal_intCast, Int.cast_neg]
  ring

private lemma mFourier_eval_zero {k : ℕ} (m : Fin k → ℤ) :
    UnitAddTorus.mFourier m (0 : UnitAddTorus (Fin k)) = 1 := by
  change (∏ i : Fin k, fourier (m i) (0 : UnitAddCircle)) = 1
  simp

/-- Multi-dimensional Poisson summation on `EuclideanSpace ℝ (Fin k)`: for a continuous function
`g : ℝ^k → ℂ` with decay `(1 + a ‖u - v‖²)^{-η/2}` (`k < η`, `0 < a`) whose Fourier coefficients
on `ℤ^k` are summable, `∑_{n ∈ ℤ^k} g(n) = ∑_{m ∈ ℤ^k} ∫_{ℝ^k} e(-m · u) g(u) du`. -/
theorem poisson_summation_euclidean {k : ℕ} {η a C : ℝ} (hη : (k : ℝ) < η) (ha : 0 < a)
    (v : EuclideanSpace ℝ (Fin k)) {g : EuclideanSpace ℝ (Fin k) → ℂ}
    (hg_cont : Continuous g)
    (hg_bound : ∀ u, ‖g u‖ ≤ C * (1 + a * ‖u - v‖ ^ 2) ^ (-(η / 2)))
    (hhat_sum : Summable fun m : Fin k → ℤ ↦
      ∫ u : EuclideanSpace ℝ (Fin k), eChar (-inner ℝ (intVec m) u) * g u) :
    (∑' n : Fin k → ℤ, g (intVec n)) =
      ∑' m : Fin k → ℤ, ∫ u : EuclideanSpace ℝ (Fin k), eChar (-inner ℝ (intVec m) u) * g u := by
  have hη_pos : 0 < η := (Nat.cast_nonneg k).trans_lt hη
  have hC_nn : 0 ≤ C := by
    have h0 := (norm_nonneg (g 0)).trans (hg_bound 0)
    have hpos : 0 < (1 + a * ‖(0 : EuclideanSpace ℝ (Fin k)) - v‖ ^ 2) ^ (-(η / 2)) :=
      Real.rpow_pos_of_pos (by positivity) _
    exact nonneg_of_mul_nonneg_left h0 hpos
  let toE : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k) := WithLp.toLp 2
  have htoE_cont : Continuous toE := PiLp.continuous_toLp 2 (fun _ : Fin k ↦ ℝ)
  let G_R : (Fin k → ℝ) → ℂ := fun x ↦ ∑' n : Fin k → ℤ, g (toE x + intVec n)
  have hbound_ball : ∀ (R : ℝ) (n : Fin k → ℤ) (x : Fin k → ℝ),
      ‖toE x‖ ≤ R →
      ‖g (toE x + intVec n)‖ ≤
        (C * (2 + 2 * a * R ^ 2) ^ (η / 2)) * (1 + a * ‖intVec n - v‖ ^ 2) ^ (-(η / 2)) := by
    intro R n x hx
    calc ‖g (toE x + intVec n)‖
        ≤ C * (1 + a * ‖(toE x + intVec n) - v‖ ^ 2) ^ (-(η / 2)) := hg_bound _
      _ = C * (1 + a * ‖toE x + (intVec n - v)‖ ^ 2) ^ (-(η / 2)) := by rw [add_sub_assoc]
      _ ≤ C * ((2 + 2 * a * R ^ 2) ^ (η / 2) * (1 + a * ‖intVec n - v‖ ^ 2) ^ (-(η / 2))) :=
          mul_le_mul_of_nonneg_left (rpow_neg_shift_le hη_pos.le ha hx) hC_nn
      _ = _ := by ring
  have hG_R_cont : Continuous G_R := by
    rw [continuous_iff_continuousAt]
    intro x₀
    let R : ℝ := ‖toE x₀‖ + 1
    let U : Set (Fin k → ℝ) := {x | ‖toE x‖ < R}
    have hU_open : IsOpen U := isOpen_lt (continuous_norm.comp htoE_cont) continuous_const
    have hx₀_mem : x₀ ∈ U := by
      change ‖toE x₀‖ < ‖toE x₀‖ + 1
      exact lt_add_one _
    have hcontOn : ContinuousOn G_R U :=
      continuousOn_tsum
        (fun n ↦ (hg_cont.comp (htoE_cont.add continuous_const)).continuousOn)
        ((summable_inv_one_add_norm_sq_rpow_intVec hη a ha v).mul_left _)
        (fun n x hx ↦ hbound_ball R n x (le_of_lt hx))
    exact hcontOn.continuousAt (hU_open.mem_nhds hx₀_mem)
  have hG_R_per : ∀ (x : Fin k → ℝ) (m : Fin k → ℤ), G_R (x + fun i ↦ (m i : ℝ)) = G_R x := by
    intro x m
    change (∑' n : Fin k → ℤ, g (toE (x + fun i ↦ (m i : ℝ)) + intVec n)) =
      ∑' n : Fin k → ℤ, g (toE x + intVec n)
    have hstep : ∀ n : Fin k → ℤ,
        toE (x + fun i ↦ (m i : ℝ)) + intVec n = toE x + intVec (n + m) := by
      intro n; ext i; simp [toE, intVec_apply]; ring
    simp_rw [hstep]
    exact (Equiv.addRight m).tsum_eq fun n ↦ g (toE x + intVec n)
  let proj : (Fin k → ℝ) → UnitAddTorus (Fin k) := fun x i ↦ (x i : UnitAddCircle)
  let lift1 : UnitAddCircle → ℝ := Function.surjInv QuotientAddGroup.mk_surjective
  have hlift1 : ∀ t : UnitAddCircle, (lift1 t : UnitAddCircle) = t :=
    Function.surjInv_eq QuotientAddGroup.mk_surjective
  have hproj_surj : Function.Surjective proj :=
    fun t ↦ ⟨fun i ↦ lift1 (t i), funext fun i ↦ hlift1 (t i)⟩
  have hproj_open : IsOpenMap proj :=
    IsOpenMap.piMap (fun _ ↦ QuotientAddGroup.isOpenMap_coe)
      (Eventually.of_forall fun _ ↦ QuotientAddGroup.mk_surjective)
  let G_fun : UnitAddTorus (Fin k) → ℂ := fun t ↦ G_R (fun i ↦ lift1 (t i))
  have hG_lift : ∀ x : Fin k → ℝ, G_fun (proj x) = G_R x := by
    intro x
    have hm_ex : ∀ i : Fin k, ∃ m : ℤ, (m : ℝ) = lift1 (x i : UnitAddCircle) - x i := by
      intro i
      have hq : (lift1 (x i : UnitAddCircle) : UnitAddCircle) = (x i : UnitAddCircle) :=
        hlift1 _
      rw [QuotientAddGroup.eq] at hq
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hq
      refine ⟨-m, ?_⟩
      simp only [zsmul_eq_mul, mul_one, Int.cast_neg] at hm ⊢
      linarith
    choose m hm using hm_ex
    have hxeq : (fun i ↦ lift1 (x i : UnitAddCircle)) = x + fun i ↦ (m i : ℝ) := by
      ext i; simp only [Pi.add_apply, hm i]; ring
    change G_R (fun i ↦ lift1 (x i : UnitAddCircle)) = G_R x
    rw [hxeq, hG_R_per]
  have hG_cont : Continuous G_fun := by
    rw [continuous_def]
    intro V hV
    have hpre : G_fun ⁻¹' V = proj '' (G_R ⁻¹' V) := by
      have h1 : proj ⁻¹' (G_fun ⁻¹' V) = G_R ⁻¹' V := by
        ext x; simp [Set.mem_preimage, hG_lift]
      rw [← h1, Set.image_preimage_eq _ hproj_surj]
    rw [hpre]
    exact hproj_open _ (hG_R_cont.isOpen_preimage V hV)
  let G : C(UnitAddTorus (Fin k), ℂ) := ⟨G_fun, hG_cont⟩
  have hcoeff : ∀ m : Fin k → ℤ,
      UnitAddTorus.mFourierCoeff G m =
        ∫ u : EuclideanSpace ℝ (Fin k), eChar (-inner ℝ (intVec m) u) * g u := by
    intro m
    rw [UnitAddTorus.mFourierCoeff_eq_integral G m 0]
    let Q : Set (Fin k → ℝ) := Set.univ.pi fun _ : Fin k ↦ Set.Ioc (0 : ℝ) 1
    have hQ_eq : {x : Fin k → ℝ | ∀ i, x i ∈ Set.Ioc ((0 : Fin k → ℝ) i) ((0 : Fin k → ℝ) i + 1)} =
        Q := by
      ext x; simp [Q]
    rw [hQ_eq]
    have hQ_meas : MeasurableSet Q := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
    have hQ_vol : volume Q = 1 := by
      change (Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ))
        (Set.univ.pi fun _ : Fin k ↦ Set.Ioc (0 : ℝ) 1) = 1
      rw [Measure.pi_pi]
      simp [Real.volume_Ioc]
    have : IsFiniteMeasure (volume.restrict Q) :=
      ⟨by rw [Measure.restrict_apply_univ, hQ_vol]; exact ENNReal.one_lt_top⟩
    let F : (Fin k → ℤ) → (Fin k → ℝ) → ℂ := fun n x ↦
      eChar (-inner ℝ (intVec m) (toE x)) * g (toE x + intVec n)
    have hintegrand :
        (fun x : Fin k → ℝ ↦
          UnitAddTorus.mFourier (-m) (fun i ↦ (x i : UnitAddCircle)) •
            G (fun i ↦ (x i : UnitAddCircle))) =
        fun x : Fin k → ℝ ↦ ∑' n : Fin k → ℤ, F n x := by
      ext x
      rw [mFourier_neg_coe_eq_eChar, smul_eq_mul]
      change eChar (-inner ℝ (intVec m) (toE x)) * G_fun (proj x) = _
      rw [hG_lift x, ← tsum_mul_left]
    rw [hintegrand]
    let R₀ : ℝ := Real.sqrt k
    have hQ_norm : ∀ x ∈ Q, ‖toE x‖ ≤ R₀ := by
      intro x hx
      have hsq : ‖toE x‖ ^ 2 ≤ (k : ℝ) := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i : Fin k, ‖toE x i‖ ^ 2
            ≤ ∑ _ : Fin k, (1 : ℝ) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hxi := hx i (Set.mem_univ i)
              have habs : |x i| ≤ 1 := abs_le.mpr ⟨by linarith [hxi.1], hxi.2⟩
              simpa [toE, Real.norm_eq_abs, sq_abs] using pow_le_one₀ (abs_nonneg _) habs (n := 2)
          _ = (k : ℝ) := by simp
      exact (Real.le_sqrt_of_sq_le hsq)
    let M₀ : ℝ := C * (2 + 2 * a * R₀ ^ 2) ^ (η / 2)
    let u : (Fin k → ℤ) → ℝ := fun n ↦ M₀ * (1 + a * ‖intVec n - v‖ ^ 2) ^ (-(η / 2))
    have hu_sum : Summable u :=
      (summable_inv_one_add_norm_sq_rpow_intVec hη a ha v).mul_left M₀
    have hF_bd : ∀ n x, x ∈ Q → ‖F n x‖ ≤ u n := by
      intro n x hx
      dsimp only [F, u, M₀]
      rw [norm_mul, norm_eChar, one_mul]
      exact hbound_ball R₀ n x (hQ_norm x hx)
    have hF_int : ∀ n : Fin k → ℤ, IntegrableOn (F n) Q := by
      intro n
      have hF_cont : Continuous (F n) :=
        (continuous_eChar.comp (continuous_neg.comp
          (continuous_const.inner htoE_cont))).mul (hg_cont.comp (htoE_cont.add continuous_const))
      refine (integrable_const (u n)).mono' hF_cont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hQ_meas] with x hx
      exact hF_bd n x hx
    have hF_norm_sum : Summable fun n : Fin k → ℤ ↦ ∫ x in Q, ‖F n x‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun n ↦ ?_) hu_sum
      calc ∫ x in Q, ‖F n x‖
          ≤ ∫ _ in Q, u n := by
            refine setIntegral_mono_on (hF_int n).norm (integrable_const (u n)) hQ_meas fun x hx ↦
              hF_bd n x hx
        _ = u n := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, hQ_vol, ENNReal.toReal_one, one_mul]
    rw [← (hasSum_integral_of_summable_integral_norm hF_int hF_norm_sum).tsum_eq]
    let h : (Fin k → ℝ) → ℂ := fun x ↦ eChar (-inner ℝ (intVec m) (toE x)) * g (toE x)
    let S : (Fin k → ℤ) → Set (Fin k → ℝ) := fun n ↦
      Set.univ.pi fun i ↦ Set.Ioc (n i : ℝ) ((n i : ℝ) + 1)
    have hterm : ∀ n : Fin k → ℤ, (∫ x in Q, F n x) = ∫ y in S n, h y := by
      intro n
      let c : Fin k → ℝ := fun i ↦ (n i : ℝ)
      have hF_eq : ∀ x : Fin k → ℝ, F n x = h (x + c) := by
        intro x
        have htoE_add : toE (x + c) = toE x + intVec n := by
          ext i; simp [toE, c, intVec_apply]
        dsimp only [F, h]
        rw [htoE_add, inner_add_right, neg_add, eChar_add,
          eChar_neg (inner ℝ (intVec m) (intVec n)), eChar_inner_intVec, inv_one, mul_one]
      simp_rw [hF_eq]
      have hpre : (fun x : Fin k → ℝ ↦ x + c) ⁻¹' S n = Q := by
        ext x
        simp only [Set.mem_preimage, Set.mem_univ_pi, S, Q, Pi.add_apply, c, Set.mem_Ioc]
        refine forall_congr' fun i ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
      have hmp := measurePreserving_add_right (volume : Measure (Fin k → ℝ)) c
      have hemb := (MeasurableEquiv.addRight c).measurableEmbedding
      rw [← hpre]
      exact hmp.setIntegral_preimage_emb hemb h (S n)
    simp_rw [hterm]
    have hS_meas : ∀ n : Fin k → ℤ, MeasurableSet (S n) :=
      fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
    have hS_disj : Pairwise (Function.onFun Disjoint S) := by
      intro n₁ n₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨i, hi⟩ : ∃ i, n₁ i ≠ n₂ i := Function.ne_iff.mp hne
      rcases lt_or_gt_of_ne hi with hlt | hgt
      · have hle : (n₁ i : ℝ) + 1 ≤ (n₂ i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
        linarith [(hx₁ i (Set.mem_univ i)).2, (hx₂ i (Set.mem_univ i)).1]
      · have hle : (n₂ i : ℝ) + 1 ≤ (n₁ i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
        linarith [(hx₂ i (Set.mem_univ i)).2, (hx₁ i (Set.mem_univ i)).1]
    have hS_union : (⋃ n : Fin k → ℤ, S n) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Set.mem_univ_pi, S]
      refine ⟨fun i ↦ ⌈x i⌉ - 1, fun i ↦ ?_⟩
      simp only [Int.cast_sub, Int.cast_one, Set.mem_Ioc, sub_add_cancel]
      exact ⟨by linarith [Int.ceil_lt_add_one (x i)], Int.le_ceil (x i)⟩
    have hE_int : Integrable fun u : EuclideanSpace ℝ (Fin k) ↦
        eChar (-inner ℝ (intVec m) u) * g u := by
      have hcont : Continuous fun u : EuclideanSpace ℝ (Fin k) ↦
          eChar (-inner ℝ (intVec m) u) * g u :=
        (continuous_eChar.comp (continuous_neg.comp (continuous_const.inner continuous_id))).mul
          hg_cont
      refine ((integrable_inv_one_add_mul_norm_sq_sub hη ha v).const_mul C).mono'
        hcont.aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
      rw [norm_mul, norm_eChar, one_mul]
      exact hg_bound u
    have hmpE := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin k)
    have hh_int : Integrable h :=
      (hmpE.symm.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin k → ℝ)).measurableEmbedding).mpr
        hE_int
    have hsum_eq := integral_iUnion hS_meas hS_disj (by rw [hS_union]; exact hh_int.integrableOn)
    rw [hS_union, Measure.restrict_univ] at hsum_eq
    rw [← hsum_eq]
    have hcomp := hmpE.symm.integral_comp'
      (f := MeasurableEquiv.toLp 2 (Fin k → ℝ))
      (fun u : EuclideanSpace ℝ (Fin k) ↦ eChar (-inner ℝ (intVec m) u) * g u)
    exact hcomp
  have hG_sum : Summable (UnitAddTorus.mFourierCoeff G) := by
    simpa only [funext hcoeff] using hhat_sum
  have hhas := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hG_sum
    (0 : UnitAddTorus (Fin k))
  have hG0 : G (0 : UnitAddTorus (Fin k)) = ∑' n : Fin k → ℤ, g (intVec n) := by
    have h0 : (0 : UnitAddTorus (Fin k)) = proj 0 := rfl
    change G_fun (0 : UnitAddTorus (Fin k)) = _
    rw [h0, hG_lift 0]
    refine tsum_congr fun n ↦ ?_
    have hz : toE 0 = 0 := by ext i; rfl
    rw [hz, zero_add]
  have htsum := hhas.tsum_eq
  simp only [mFourier_eval_zero, smul_eq_mul, mul_one, hcoeff, hG0] at htsum
  exact htsum.symm

/-! ### Section 3: Invariance Under the Generators of `Δ` -/

/-- `|Θ_f|` is invariant under integer translations `ρ_{m,n} = (I; (m, n))`. -/
theorem thetaMod_invariant_rhoInt {k : ℕ} (f : EuclideanSpace ℝ (Fin k) → ℂ)
    (m n : Fin k → ℤ) (z : ℍ) (φ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) :
    thetaMod f (affineAct (rhoInt m n) (z, φ, ξ)).1 (affineAct (rhoInt m n) (z, φ, ξ)).2.1
        (affineAct (rhoInt m n) (z, φ, ξ)).2.2 =
      thetaMod f z φ ξ := by
  simp only [affineAct_fst, affineAct_angle, affineAct_vec, rhoInt_mat, rhoInt_vec, one_smul,
    sl2ActVec_one, map_one, UpperHalfPlane.denom_one, Complex.arg_one, add_zero, thetaMod_def,
    Prod.fst_add, Prod.snd_add]
  congr 1
  have hreindex :
      (∑' r : Fin k → ℤ,
        phiTransform φ f (Real.sqrt z.im • (intVec r - (intVec n + ξ.2))) *
          eChar ((1 / 2) * ‖intVec r - (intVec n + ξ.2)‖ ^ 2 * z.re +
            inner ℝ (intVec r) (intVec m + ξ.1))) =
      eChar (inner ℝ (intVec n) ξ.1) *
        (∑' r : Fin k → ℤ,
          phiTransform φ f (Real.sqrt z.im • (intVec r - ξ.2)) *
            eChar ((1 / 2) * ‖intVec r - ξ.2‖ ^ 2 * z.re + inner ℝ (intVec r) ξ.1)) := by
    rw [← (Equiv.addRight n).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun r ↦ ?_
    simp only [Equiv.coe_addRight]
    have hv : intVec (r + n) - (intVec n + ξ.2) = intVec r - ξ.2 := by
      rw [intVec_add]; abel
    rw [hv, intVec_add, inner_add_left, inner_add_right, inner_add_right]
    have hphase :
        eChar ((1 / 2) * ‖intVec r - ξ.2‖ ^ 2 * z.re +
            (inner ℝ (intVec r) (intVec m) + inner ℝ (intVec r) ξ.1 +
              (inner ℝ (intVec n) (intVec m) + inner ℝ (intVec n) ξ.1))) =
        eChar (inner ℝ (intVec n) ξ.1) *
          eChar ((1 / 2) * ‖intVec r - ξ.2‖ ^ 2 * z.re + inner ℝ (intVec r) ξ.1) := by
      have hre : (1 / 2) * ‖intVec r - ξ.2‖ ^ 2 * z.re +
            (inner ℝ (intVec r) (intVec m) + inner ℝ (intVec r) ξ.1 +
              (inner ℝ (intVec n) (intVec m) + inner ℝ (intVec n) ξ.1)) =
          (inner ℝ (intVec n) ξ.1 +
            ((1 / 2) * ‖intVec r - ξ.2‖ ^ 2 * z.re + inner ℝ (intVec r) ξ.1)) +
          (inner ℝ (intVec r) (intVec m) + inner ℝ (intVec n) (intVec m)) := by ring
      rw [hre, eChar_add, eChar_add (inner ℝ (intVec n) ξ.1),
        eChar_add (inner ℝ (intVec r) (intVec m)), eChar_inner_intVec, eChar_inner_intVec,
        mul_one, mul_one]
    rw [hphase]; ring
  rw [hreindex, norm_mul, norm_eChar, one_mul]

private lemma sl2_T_denom (z : ℍ) :
    UpperHalfPlane.denom (sl2IntToReal ModularGroup.T) z = 1 := by
  change (((sl2IntToReal ModularGroup.T) 1 0 : ℝ) : ℂ) * (z : ℂ) +
    (((sl2IntToReal ModularGroup.T) 1 1 : ℝ) : ℂ) = 1
  simp [ModularGroup.coe_T]

private lemma sl2_T_smul_coe (z : ℍ) :
    ((sl2IntToReal ModularGroup.T • z : ℍ) : ℂ) = (z : ℂ) + 1 := by
  rw [UpperHalfPlane.specialLinearGroup_apply]
  change ((((sl2IntToReal ModularGroup.T) 0 0 : ℝ) : ℂ) * (z : ℂ) +
      (((sl2IntToReal ModularGroup.T) 0 1 : ℝ) : ℂ)) /
    ((((sl2IntToReal ModularGroup.T) 1 0 : ℝ) : ℂ) * (z : ℂ) +
      (((sl2IntToReal ModularGroup.T) 1 1 : ℝ) : ℂ)) = (z : ℂ) + 1
  simp [ModularGroup.coe_T]

/-- `|Θ_f|` is invariant under `ρ₂ = (T; (s, 0))` where `s = (1/2, …, 1/2)`. -/
theorem thetaMod_invariant_rho2 {k : ℕ} (f : EuclideanSpace ℝ (Fin k) → ℂ)
    (z : ℍ) (φ : ℝ) (ξ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) :
    thetaMod f (affineAct (rho2 k) (z, φ, ξ)).1 (affineAct (rho2 k) (z, φ, ξ)).2.1
        (affineAct (rho2 k) (z, φ, ξ)).2.2 =
      thetaMod f z φ ξ := by
  have hre : (sl2IntToReal ModularGroup.T • z).re = z.re + 1 := by
    have h := congrArg Complex.re (sl2_T_smul_coe z)
    simpa using h
  have him : (sl2IntToReal ModularGroup.T • z).im = z.im := by
    have h := congrArg Complex.im (sl2_T_smul_coe z)
    simpa using h
  have hxi1 : (halfVec k + (sl2ActVec (sl2IntToReal ModularGroup.T) ξ).1) =
      halfVec k + ξ.1 + ξ.2 := by
    simp [sl2ActVec_fst, ModularGroup.coe_T, add_assoc]
  have hxi2 : (0 + (sl2ActVec (sl2IntToReal ModularGroup.T) ξ).2) = ξ.2 := by
    simp [sl2ActVec_snd, ModularGroup.coe_T]
  simp only [affineAct_fst, affineAct_angle, affineAct_vec, rho2_mat, rho2_vec, sl2_T_denom,
    Complex.arg_one, add_zero, thetaMod_def, hre, him, Prod.fst_add, Prod.snd_add, hxi1, hxi2]
  congr 1
  have hpull :
      (∑' n : Fin k → ℤ,
        phiTransform φ f (Real.sqrt z.im • (intVec n - ξ.2)) *
          eChar ((1 / 2) * ‖intVec n - ξ.2‖ ^ 2 * (z.re + 1) +
            inner ℝ (intVec n) (halfVec k + ξ.1 + ξ.2))) =
      eChar ((1 / 2) * ‖ξ.2‖ ^ 2) *
        (∑' n : Fin k → ℤ,
          phiTransform φ f (Real.sqrt z.im • (intVec n - ξ.2)) *
            eChar ((1 / 2) * ‖intVec n - ξ.2‖ ^ 2 * z.re + inner ℝ (intVec n) ξ.1)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    obtain ⟨m_int, hm_int⟩ := half_norm_sq_add_inner_halfVec_int n
    have hphase :
        eChar ((1 / 2) * ‖intVec n - ξ.2‖ ^ 2 * (z.re + 1) +
            inner ℝ (intVec n) (halfVec k + ξ.1 + ξ.2)) =
        eChar ((1 / 2) * ‖ξ.2‖ ^ 2) *
          eChar ((1 / 2) * ‖intVec n - ξ.2‖ ^ 2 * z.re + inner ℝ (intVec n) ξ.1) := by
      have hexp :
          (1 / 2) * ‖intVec n - ξ.2‖ ^ 2 * (z.re + 1) +
            inner ℝ (intVec n) (halfVec k + ξ.1 + ξ.2) =
          ((1 / 2) * ‖ξ.2‖ ^ 2 +
            ((1 / 2) * ‖intVec n - ξ.2‖ ^ 2 * z.re + inner ℝ (intVec n) ξ.1)) +
          ((1 / 2) * ‖intVec n‖ ^ 2 + inner ℝ (intVec n) (halfVec k)) := by
        have hsub : ‖intVec n - ξ.2‖ ^ 2 =
            ‖intVec n‖ ^ 2 - 2 * inner ℝ (intVec n) ξ.2 + ‖ξ.2‖ ^ 2 := norm_sub_sq_real _ _
        simp only [inner_add_right]
        linarith
      rw [hexp, hm_int, eChar_add_int, eChar_add]
    rw [hphase]; ring
  rw [hpull, norm_mul, norm_eChar, one_mul]

private lemma sl2_S_denom (z : ℍ) :
    UpperHalfPlane.denom (sl2IntToReal ModularGroup.S) z = (z : ℂ) := by
  change (((sl2IntToReal ModularGroup.S) 1 0 : ℝ) : ℂ) * (z : ℂ) +
    (((sl2IntToReal ModularGroup.S) 1 1 : ℝ) : ℂ) = (z : ℂ)
  simp [ModularGroup.coe_S]

private lemma sl2_S_smul_coe (z : ℍ) :
    ((sl2IntToReal ModularGroup.S • z : ℍ) : ℂ) = -(z : ℂ)⁻¹ := by
  rw [UpperHalfPlane.specialLinearGroup_apply]
  change ((((sl2IntToReal ModularGroup.S) 0 0 : ℝ) : ℂ) * (z : ℂ) +
      (((sl2IntToReal ModularGroup.S) 0 1 : ℝ) : ℂ)) /
    ((((sl2IntToReal ModularGroup.S) 1 0 : ℝ) : ℂ) * (z : ℂ) +
      (((sl2IntToReal ModularGroup.S) 1 1 : ℝ) : ℂ)) = -(z : ℂ)⁻¹
  simp [ModularGroup.coe_S, neg_div, one_div]

private lemma sl2_S_smul_re (z : ℍ) :
    (sl2IntToReal ModularGroup.S • z).re = -z.re / ‖(z : ℂ)‖ ^ 2 := by
  have h := congrArg Complex.re (sl2_S_smul_coe z)
  simp only [Complex.neg_re, Complex.inv_re, Complex.normSq_eq_norm_sq] at h
  rwa [← neg_div] at h

private lemma sl2_S_smul_im (z : ℍ) :
    (sl2IntToReal ModularGroup.S • z).im = z.im / ‖(z : ℂ)‖ ^ 2 := by
  have h := congrArg Complex.im (sl2_S_smul_coe z)
  simp only [Complex.neg_im, Complex.inv_im, Complex.normSq_eq_norm_sq, neg_div, neg_neg] at h
  exact h

private lemma rho1_phase_identity {x s r nv nmx imv ix1v imx2 ix1x2 : ℝ}
    (hs : s ≠ 0) (hr : r ≠ 0) :
    -(s⁻¹ * imv + imx2) + ((1 / 2) * ((s ^ 2)⁻¹ * nv) * x + (s⁻¹ * ix1v + ix1x2)) =
      (ix1x2 + ((1 / 2) * nmx * (-x / r ^ 2) + -imx2)) +
      (((1 / 2) * ((s ^ 2 / r ^ 2) * nmx + nv) * (x / r) - (s / r) * (imv - ix1v)) /
        (s ^ 2 / r)) := by
  field_simp [hs, hr]
  ring

private lemma rho1_fourier_coeff {k : ℕ} {f : EuclideanSpace ℝ (Fin k) → ℂ}
    (z z' : ℍ) (hz'_re : z'.re = -z.re / ‖(z : ℂ)‖ ^ 2)
    (hz'_im : z'.im = z.im / ‖(z : ℂ)‖ ^ 2) (φ : ℝ)
    (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin k)) (c : ℂ)
    (hcomp : ∀ w, phiTransform (Complex.arg (z : ℂ)) (phiTransform φ f) w =
      c * phiTransform (Complex.arg (z : ℂ) + φ) f w)
    (m : Fin k → ℤ) :
    (∫ u : EuclideanSpace ℝ (Fin k),
      eChar (-inner ℝ (intVec m) u) *
        (phiTransform φ f (Real.sqrt z.im • (u - ξ₂)) *
          eChar ((1 / 2) * ‖u - ξ₂‖ ^ 2 * z.re + inner ℝ u ξ₁))) =
    (((‖(z : ℂ)‖ ^ (-(k : ℝ) / 2) : ℝ) : ℂ) * eChar (inner ℝ ξ₁ ξ₂) * c) *
      (phiTransform (φ + Complex.arg (z : ℂ)) f (Real.sqrt z'.im • (intVec m - ξ₁)) *
        eChar ((1 / 2) * ‖intVec m - ξ₁‖ ^ 2 * z'.re + inner ℝ (intVec m) (-ξ₂))) := by
  have hy : 0 < z.im := z.im_pos
  have hsqy : 0 < Real.sqrt z.im := Real.sqrt_pos.mpr hy
  have hz_ne : (z : ℂ) ≠ 0 := UpperHalfPlane.ne_zero z
  have hr : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr hz_ne
  have hsin_eq : Real.sin (Complex.arg (z : ℂ)) = z.im / ‖(z : ℂ)‖ := Complex.sin_arg (z : ℂ)
  have hcos_eq : Real.cos (Complex.arg (z : ℂ)) = z.re / ‖(z : ℂ)‖ := Complex.cos_arg hz_ne
  have hsin_pos : 0 < Real.sin (Complex.arg (z : ℂ)) := by rw [hsin_eq]; positivity
  have hsin_ne : Real.sin (Complex.arg (z : ℂ)) ≠ 0 := hsin_pos.ne'
  have hsqrt_z' : Real.sqrt z'.im = Real.sqrt z.im / ‖(z : ℂ)‖ := by
    rw [hz'_im, Real.sqrt_div hy.le, Real.sqrt_sq hr.le]
  let w : EuclideanSpace ℝ (Fin k) := Real.sqrt z'.im • (intVec m - ξ₁)
  let G : EuclideanSpace ℝ (Fin k) → ℂ := fun u ↦
    eChar (-inner ℝ (intVec m) u) *
      (phiTransform φ f (Real.sqrt z.im • (u - ξ₂)) *
        eChar ((1 / 2) * ‖u - ξ₂‖ ^ 2 * z.re + inner ℝ u ξ₁))
  let F : EuclideanSpace ℝ (Fin k) → ℂ := fun v ↦ G ((Real.sqrt z.im)⁻¹ • v + ξ₂)
  have hshift : (∫ u, G u) = ∫ u, G (u + ξ₂) := (integral_add_right_eq_self G ξ₂).symm
  have hscale : (∫ u, G (u + ξ₂)) = (((Real.sqrt z.im) ^ k)⁻¹ : ℝ) • ∫ v, F v := by
    have hcomp_eq : (fun u ↦ G (u + ξ₂)) = fun u ↦ F (Real.sqrt z.im • u) := by
      ext u; dsimp only [F]; rw [inv_smul_smul₀ hsqy.ne']
    rw [hcomp_eq, Measure.integral_comp_smul_of_nonneg volume F (Real.sqrt z.im)
      (hR := Real.sqrt_nonneg z.im), finrank_euclideanSpace, Fintype.card_fin]
  have hjac : (((Real.sqrt z.im) ^ k)⁻¹ : ℝ) =
      ‖(z : ℂ)‖ ^ (-(k : ℝ) / 2) * |Real.sin (Complex.arg (z : ℂ))| ^ (-(k : ℝ) / 2) := by
    rw [abs_of_pos hsin_pos, hsin_eq, Real.div_rpow hy.le hr.le, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast (z.im ^ (1 / 2 : ℝ)) k, ← Real.rpow_mul hy.le, ← Real.rpow_neg hy.le]
    have h1 : (1 / 2 : ℝ) * (k : ℝ) = (k : ℝ) / 2 := by ring
    rw [h1, show -((k : ℝ) / 2) = -(k : ℝ) / 2 by ring]
    have hr_ne : ‖(z : ℂ)‖ ^ (-(k : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
    field_simp [hr_ne]
  have hF_point : ∀ v : EuclideanSpace ℝ (Fin k),
      F v =
      (eChar (inner ℝ ξ₁ ξ₂) *
        eChar ((1 / 2) * ‖intVec m - ξ₁‖ ^ 2 * z'.re + inner ℝ (intVec m) (-ξ₂))) *
      (eChar (((1 / 2) * (‖w‖ ^ 2 + ‖v‖ ^ 2) * Real.cos (Complex.arg (z : ℂ)) -
          inner ℝ w v) / Real.sin (Complex.arg (z : ℂ))) *
        phiTransform φ f v) := by
    intro v
    dsimp only [F, G]
    rw [add_sub_cancel_right, smul_inv_smul₀ hsqy.ne']
    have harg_eq :
        -inner ℝ (intVec m) ((Real.sqrt z.im)⁻¹ • v + ξ₂) +
          ((1 / 2) * ‖(Real.sqrt z.im)⁻¹ • v‖ ^ 2 * z.re +
            inner ℝ ((Real.sqrt z.im)⁻¹ • v + ξ₂) ξ₁) =
        (inner ℝ ξ₁ ξ₂ +
          ((1 / 2) * ‖intVec m - ξ₁‖ ^ 2 * z'.re + inner ℝ (intVec m) (-ξ₂))) +
        (((1 / 2) * (‖w‖ ^ 2 + ‖v‖ ^ 2) * Real.cos (Complex.arg (z : ℂ)) -
            inner ℝ w v) / Real.sin (Complex.arg (z : ℂ))) := by
      have hw_norm_sq : ‖w‖ ^ 2 = (Real.sqrt z.im ^ 2 / ‖(z : ℂ)‖ ^ 2) * ‖intVec m - ξ₁‖ ^ 2 := by
        dsimp only [w]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt z'.im_pos.le, hz'_im, Real.sq_sqrt hy.le]
      have hw_inner : inner ℝ w v = (Real.sqrt z.im / ‖(z : ℂ)‖) * inner ℝ (intVec m - ξ₁) v := by
        dsimp only [w]; rw [hsqrt_z', inner_smul_left, conj_trivial]
      have hv_norm_sq : ‖(Real.sqrt z.im)⁻¹ • v‖ ^ 2 = (Real.sqrt z.im ^ 2)⁻¹ * ‖v‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          inv_pow]
      have hinner_m : inner ℝ (intVec m) ((Real.sqrt z.im)⁻¹ • v + ξ₂) =
          (Real.sqrt z.im)⁻¹ * inner ℝ (intVec m) v + inner ℝ (intVec m) ξ₂ := by
        rw [inner_add_right, inner_smul_right]
      have hinner_xi1 : inner ℝ ((Real.sqrt z.im)⁻¹ • v + ξ₂) ξ₁ =
          (Real.sqrt z.im)⁻¹ * inner ℝ ξ₁ v + inner ℝ ξ₁ ξ₂ := by
        rw [inner_add_left, inner_smul_left, conj_trivial, real_inner_comm v ξ₁,
          real_inner_comm ξ₂ ξ₁]
      have hsin_sq : Real.sin (Complex.arg (z : ℂ)) = Real.sqrt z.im ^ 2 / ‖(z : ℂ)‖ := by
        rw [hsin_eq, Real.sq_sqrt hy.le]
      rw [hinner_m, hinner_xi1, hv_norm_sq, hw_norm_sq, hw_inner, inner_sub_left, inner_neg_right,
        hz'_re, hcos_eq, hsin_sq]
      exact rho1_phase_identity hsqy.ne' hr.ne'
    calc eChar (-inner ℝ (intVec m) ((Real.sqrt z.im)⁻¹ • v + ξ₂)) *
          (phiTransform φ f v *
            eChar ((1 / 2) * ‖(Real.sqrt z.im)⁻¹ • v‖ ^ 2 * z.re +
              inner ℝ ((Real.sqrt z.im)⁻¹ • v + ξ₂) ξ₁))
        = (eChar (-inner ℝ (intVec m) ((Real.sqrt z.im)⁻¹ • v + ξ₂)) *
            eChar ((1 / 2) * ‖(Real.sqrt z.im)⁻¹ • v‖ ^ 2 * z.re +
              inner ℝ ((Real.sqrt z.im)⁻¹ • v + ξ₂) ξ₁)) * phiTransform φ f v := by ring
      _ = eChar (-inner ℝ (intVec m) ((Real.sqrt z.im)⁻¹ • v + ξ₂) +
            ((1 / 2) * ‖(Real.sqrt z.im)⁻¹ • v‖ ^ 2 * z.re +
              inner ℝ ((Real.sqrt z.im)⁻¹ • v + ξ₂) ξ₁)) * phiTransform φ f v := by
          rw [← eChar_add]
      _ = _ := by rw [harg_eq, eChar_add, eChar_add]; ring
  change (∫ u, G u) = _
  rw [hshift, hscale, funext hF_point, integral_const_mul, Complex.real_smul, hjac,
    Complex.ofReal_mul]
  have hphi_w : phiTransform (Complex.arg (z : ℂ)) (phiTransform φ f) w =
      ((|Real.sin (Complex.arg (z : ℂ))| ^ (-(k : ℝ) / 2) : ℝ) : ℂ) *
        ∫ v : EuclideanSpace ℝ (Fin k),
          eChar (((1 / 2) * (‖w‖ ^ 2 + ‖v‖ ^ 2) * Real.cos (Complex.arg (z : ℂ)) -
              inner ℝ w v) / Real.sin (Complex.arg (z : ℂ))) *
            phiTransform φ f v := by
    rw [phiTransform_def]
    simp only [hsin_ne, ↓reduceIte]
  have hcw : phiTransform (Complex.arg (z : ℂ)) (phiTransform φ f) w =
      c * phiTransform (φ + Complex.arg (z : ℂ)) f w := by
    simpa only [add_comm (Complex.arg (z : ℂ)) φ] using hcomp w
  calc ((‖(z : ℂ)‖ ^ (-(k : ℝ) / 2) : ℝ) : ℂ) *
        ((|Real.sin (Complex.arg (z : ℂ))| ^ (-(k : ℝ) / 2) : ℝ) : ℂ) *
        (eChar (inner ℝ ξ₁ ξ₂) *
          eChar ((1 / 2) * ‖intVec m - ξ₁‖ ^ 2 * z'.re + inner ℝ (intVec m) (-ξ₂)) *
          ∫ v : EuclideanSpace ℝ (Fin k),
            eChar (((1 / 2) * (‖w‖ ^ 2 + ‖v‖ ^ 2) * Real.cos (Complex.arg (z : ℂ)) -
                inner ℝ w v) / Real.sin (Complex.arg (z : ℂ))) *
              phiTransform φ f v)
      = ((‖(z : ℂ)‖ ^ (-(k : ℝ) / 2) : ℝ) : ℂ) * eChar (inner ℝ ξ₁ ξ₂) *
          phiTransform (Complex.arg (z : ℂ)) (phiTransform φ f) w *
          eChar ((1 / 2) * ‖intVec m - ξ₁‖ ^ 2 * z'.re + inner ℝ (intVec m) (-ξ₂)) := by
        rw [hphi_w]; ring
    _ = (((‖(z : ℂ)‖ ^ (-(k : ℝ) / 2) : ℝ) : ℂ) * eChar (inner ℝ ξ₁ ξ₂) * c) *
          (phiTransform (φ + Complex.arg (z : ℂ)) f w *
            eChar ((1 / 2) * ‖intVec m - ξ₁‖ ^ 2 * z'.re + inner ℝ (intVec m) (-ξ₂))) := by
        rw [hcw]; ring

/-- `|Θ_f|` is invariant under the inversion generator `ρ₁ = (S; 0)` for every `f ∈ S_η(ℝ^k)`
with `k < η`, via multi-dimensional Poisson summation and the Shale–Weil cocycle
`phiTransform_comp`. -/
theorem thetaMod_invariant_rho1 {k : ℕ} {η : ℝ} {f : EuclideanSpace ℝ (Fin k) → ℂ}
    (hη : (k : ℝ) < η) (hf : IsRegularCutoff η f) (z : ℍ) (φ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) :
    thetaMod f (affineAct (rho1 k) (z, φ, ξ)).1 (affineAct (rho1 k) (z, φ, ξ)).2.1
        (affineAct (rho1 k) (z, φ, ξ)).2.2 =
      thetaMod f z φ ξ := by
  have hS00 : sl2IntToReal ModularGroup.S 0 0 = 0 := by simp [ModularGroup.coe_S]
  have hS01 : sl2IntToReal ModularGroup.S 0 1 = -1 := by simp [ModularGroup.coe_S]
  have hS10 : sl2IntToReal ModularGroup.S 1 0 = 1 := by simp [ModularGroup.coe_S]
  have hS11 : sl2IntToReal ModularGroup.S 1 1 = 0 := by simp [ModularGroup.coe_S]
  have hact : affineAct (rho1 k) (z, φ, ξ) =
      (sl2IntToReal ModularGroup.S • z, φ + Complex.arg (z : ℂ), (-ξ.2, ξ.1)) := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp only [affineAct_angle, rho1_mat, sl2_S_denom]
    · rw [affineAct_vec, rho1_mat, rho1_vec, zero_add]
      exact Prod.ext
        (by simp only [sl2ActVec_fst, hS00, hS01, zero_smul, neg_one_smul, zero_add])
        (by simp only [sl2ActVec_snd, hS10, hS11, one_smul, zero_smul, add_zero])
  rw [hact]
  have hz'_re : (sl2IntToReal ModularGroup.S • z).re = -z.re / ‖(z : ℂ)‖ ^ 2 := sl2_S_smul_re z
  have hz'_im : (sl2IntToReal ModularGroup.S • z).im = z.im / ‖(z : ℂ)‖ ^ 2 := sl2_S_smul_im z
  generalize sl2IntToReal ModularGroup.S • z = z' at hz'_re hz'_im ⊢
  obtain ⟨c, hc_norm, hcomp⟩ := phiTransform_comp hf hη (Complex.arg (z : ℂ)) φ
  let g : EuclideanSpace ℝ (Fin k) → ℂ := fun u ↦
    phiTransform φ f (Real.sqrt z.im • (u - ξ.2)) *
      eChar ((1 / 2) * ‖u - ξ.2‖ ^ 2 * z.re + inner ℝ u ξ.1)
  have hg_cont : Continuous g := by
    have h1 : Continuous fun u : EuclideanSpace ℝ (Fin k) ↦
        phiTransform φ f (Real.sqrt z.im • (u - ξ.2)) :=
      (hf.continuous_phiTransform hη φ).comp
        ((continuous_const_smul (Real.sqrt z.im)).comp (continuous_sub_right ξ.2))
    have h2 : Continuous fun u : EuclideanSpace ℝ (Fin k) ↦
        eChar ((1 / 2) * ‖u - ξ.2‖ ^ 2 * z.re + inner ℝ u ξ.1) :=
      continuous_eChar.comp
        (((((continuous_norm.comp (continuous_sub_right ξ.2)).pow 2).const_mul (1 / 2)).mul_const
          z.re).add (continuous_id.inner continuous_const))
    exact h1.mul h2
  have hg_bound : ∀ u, ‖g u‖ ≤ kappaNorm η f * (1 + z.im * ‖u - ξ.2‖ ^ 2) ^ (-(η / 2)) := by
    intro u
    dsimp only [g]
    rw [norm_mul, norm_eChar, mul_one]
    have hbd := norm_phiTransform_le_kappaNorm hf (Real.sqrt z.im • (u - ξ.2)) φ
    rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity)] at hbd
    have hsq : ‖Real.sqrt z.im • (u - ξ.2)‖ ^ 2 = z.im * ‖u - ξ.2‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt z.im_pos.le]
    simpa only [hsq] using hbd
  let α : ℂ := ((‖(z : ℂ)‖ ^ (-(k : ℝ) / 2) : ℝ) : ℂ) * eChar (inner ℝ ξ.1 ξ.2) * c
  have hhat_eq : ∀ m : Fin k → ℤ,
      (∫ u : EuclideanSpace ℝ (Fin k), eChar (-inner ℝ (intVec m) u) * g u) =
      α * (phiTransform (φ + Complex.arg (z : ℂ)) f (Real.sqrt z'.im • (intVec m - ξ.1)) *
        eChar ((1 / 2) * ‖intVec m - ξ.1‖ ^ 2 * z'.re + inner ℝ (intVec m) (-ξ.2))) :=
    fun m ↦ rho1_fourier_coeff z z' hz'_re hz'_im φ ξ.1 ξ.2 c hcomp m
  have hhat_sum : Summable fun m : Fin k → ℤ ↦
      ∫ u : EuclideanSpace ℝ (Fin k), eChar (-inner ℝ (intVec m) u) * g u := by
    simp_rw [hhat_eq]
    exact (summable_thetaMod_summand hη hf z' (φ + Complex.arg (z : ℂ)) (-ξ.2, ξ.1)).mul_left α
  have hpoisson := poisson_summation_euclidean hη z.im_pos ξ.2 hg_cont hg_bound hhat_sum
  simp_rw [hhat_eq] at hpoisson
  rw [tsum_mul_left] at hpoisson
  have hr : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr (UpperHalfPlane.ne_zero z)
  have hα_norm : ‖α‖ = ‖(z : ℂ)‖ ^ (-(k : ℝ) / 2) := by
    dsimp only [α]
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg hr.le _), norm_eChar,
      hc_norm, mul_one, mul_one]
  have hpref : z.im ^ ((k : ℝ) / 4) * ‖(z : ℂ)‖ ^ (-(k : ℝ) / 2) = z'.im ^ ((k : ℝ) / 4) := by
    rw [hz'_im, Real.div_rpow z.im_pos.le (sq_nonneg _), ← Real.rpow_natCast ‖(z : ℂ)‖ 2,
      ← Real.rpow_mul hr.le, show -(k : ℝ) / 2 = -((2 : ℕ) * ((k : ℝ) / 4)) by push_cast; ring,
      Real.rpow_neg hr.le, ← div_eq_mul_inv]
  rw [thetaMod_def, thetaMod_def]
  change z'.im ^ ((k : ℝ) / 4) *
      ‖∑' m : Fin k → ℤ,
        phiTransform (φ + Complex.arg (z : ℂ)) f (Real.sqrt z'.im • (intVec m - ξ.1)) *
          eChar ((1 / 2) * ‖intVec m - ξ.1‖ ^ 2 * z'.re + inner ℝ (intVec m) (-ξ.2))‖ =
    z.im ^ ((k : ℝ) / 4) * ‖∑' n : Fin k → ℤ, g (intVec n)‖
  rw [hpoisson, norm_mul, hα_norm, ← mul_assoc, hpref]

/-! ### Section 4: `Δ`- and `Γ`-Invariance of `|Θ_f|` -/

/-- Full invariance of the Jacobi theta modulus under `Δ = ⟨ρ₁, ρ₂, ρ_{m,n}⟩`:
for every `f ∈ S_η(ℝ^k)` with `k < η` and every `ρ ∈ Δ`,
`|Θ_f(ρ · (z, φ; ξ))| = |Θ_f(z, φ; ξ)|`. -/
theorem thetaMod_invariant_DeltaGroup {k : ℕ} {η : ℝ} {f : EuclideanSpace ℝ (Fin k) → ℂ}
    (hη : (k : ℝ) < η) (hf : IsRegularCutoff η f) {ρ : AffineSL2 k} (hρ : ρ ∈ DeltaGroup k)
    (z : ℍ) (φ : ℝ) (ξ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) :
    thetaMod f (affineAct ρ (z, φ, ξ)).1 (affineAct ρ (z, φ, ξ)).2.1
        (affineAct ρ (z, φ, ξ)).2.2 =
      thetaMod f z φ ξ := by
  let P : AffineSL2 k → Prop := fun g ↦
    ∀ (w : ℍ) (ψ : ℝ) (ζ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)),
      thetaMod f (affineAct g (w, ψ, ζ)).1 (affineAct g (w, ψ, ζ)).2.1
          (affineAct g (w, ψ, ζ)).2.2 =
        thetaMod f w ψ ζ
  suffices hP : P ρ from hP z φ ξ
  rw [DeltaGroup_def] at hρ
  refine Subgroup.closure_induction (p := fun g _ ↦ P g) ?_ ?_ ?_ ?_ hρ
  · intro g hg w ψ ζ
    rcases hg with (rfl | rfl) | ⟨⟨m, n⟩, rfl⟩
    · exact thetaMod_invariant_rho1 hη hf w ψ ζ
    · exact thetaMod_invariant_rho2 f w ψ ζ
    · exact thetaMod_invariant_rhoInt f m n w ψ ζ
  · intro w ψ ζ
    simp only [affineAct_one]
  · intro g h _ _ hg hh w ψ ζ
    obtain ⟨h1, hvec, m, hang⟩ := affineAct_mul_mod_two_pi g h (w, ψ, ζ)
    rw [h1, hang, hvec, thetaMod_add_int_mul_two_pi, hg, hh]
  · intro g _ hg w ψ ζ
    let q := affineAct g⁻¹ (w, ψ, ζ)
    have hq := hg q.1 q.2.1 q.2.2
    obtain ⟨h1, hvec, m, hang⟩ := affineAct_mul_mod_two_pi g g⁻¹ (w, ψ, ζ)
    rw [mul_inv_cancel, affineAct_one] at h1 hvec hang
    dsimp only at h1 hvec hang
    have hstep :
        thetaMod f (affineAct g q).1 (affineAct g q).2.1 (affineAct g q).2.2 =
          thetaMod f w ψ ζ := by
      rw [← thetaMod_add_int_mul_two_pi f (affineAct g q).1 (affineAct g q).2.1 m
        (affineAct g q).2.2, ← h1, ← hang, ← hvec]
    exact hq.symm.trans hstep

/-- Invariance of `|Θ_f|` under the finite-index subgroup `Γ = Γ_θ ⋉ ℤ^{2k} < Δ`. -/
theorem thetaMod_invariant_GammaGroup {k : ℕ} {η : ℝ} {f : EuclideanSpace ℝ (Fin k) → ℂ}
    (hη : (k : ℝ) < η) (hf : IsRegularCutoff η f) {γ : AffineSL2 k} (hγ : γ ∈ GammaGroup k)
    (z : ℍ) (φ : ℝ) (ξ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) :
    thetaMod f (affineAct γ (z, φ, ξ)).1 (affineAct γ (z, φ, ξ)).2.1
        (affineAct γ (z, φ, ξ)).2.2 =
      thetaMod f z φ ξ :=
  thetaMod_invariant_DeltaGroup hη hf (GammaGroup_le_DeltaGroup k hγ) z φ ξ

/-- Necessity of continuity in `IsRegularCutoff` for pointwise `Δ`-invariance: the single-point
spike `f = 1_{0}` on `ℝ¹` satisfies `BddAbove (Set.range (kappaWeight η f))` for every `η : ℝ`,
yet fails invariance under `ρ₁ ∈ Δ` at `(i, 0; (0, 0))` because its integral transform vanishes
identically for `sin φ ≠ 0`. -/
theorem pointSpike_not_thetaMod_invariant :
    let f : EuclideanSpace ℝ (Fin 1) → ℂ := fun w ↦ if w = 0 then 1 else 0
    (∀ η : ℝ, BddAbove (Set.range (kappaWeight η f))) ∧
    thetaMod f ⟨Complex.I, by simp⟩ 0 (0, 0) ≠
      thetaMod f (affineAct (rho1 1) (⟨Complex.I, by simp⟩, 0, (0, 0))).1
        (affineAct (rho1 1) (⟨Complex.I, by simp⟩, 0, (0, 0))).2.1
        (affineAct (rho1 1) (⟨Complex.I, by simp⟩, 0, (0, 0))).2.2 := by
  dsimp only
  let f : EuclideanSpace ℝ (Fin 1) → ℂ := fun w ↦ if w = 0 then 1 else 0
  have hphi_zero : ∀ {φ : ℝ}, Real.sin φ ≠ 0 → ∀ w, phiTransform φ f w = 0 := by
    intro φ hsin w
    rw [phiTransform_def, ite_eq_right_iff.mpr fun h ↦ absurd h hsin]
    have hae : ∀ᵐ v : EuclideanSpace ℝ (Fin 1) ∂volume,
        eChar (((1 / 2) * (‖w‖ ^ 2 + ‖v‖ ^ 2) * Real.cos φ - inner ℝ w v) / Real.sin φ) *
          f v = 0 := by
      rw [MeasureTheory.ae_iff]
      refine MeasureTheory.measure_mono_null (t := {(0 : EuclideanSpace ℝ (Fin 1))}) ?_
        (MeasureTheory.measure_singleton 0)
      intro v hv
      by_contra hne
      have hv0 : v ≠ 0 := by simpa only [Set.mem_singleton_iff] using hne
      exact hv (by simp [f, hv0])
    rw [integral_eq_zero_of_ae hae, mul_zero]
  refine ⟨fun η ↦ ⟨1, ?_⟩, ?_⟩
  · rintro _ ⟨⟨w, φ⟩, rfl⟩
    rw [kappaWeight_def]
    by_cases hsin : Real.sin φ = 0
    · by_cases hw : w = 0
      · subst hw
        rw [phiTransform_def, ite_eq_left_iff.mpr fun h ↦ absurd hsin h]
        by_cases hcos : 0 < Real.cos φ <;> simp [hcos]
      · have hneg : -w ≠ 0 := neg_ne_zero.mpr hw
        rw [phiTransform_def, ite_eq_left_iff.mpr fun h ↦ absurd hsin h]
        by_cases hcos : 0 < Real.cos φ
        · simp [hcos, hw]
        · simp [hcos, hneg]
    · rw [hphi_zero hsin w, norm_zero, mul_zero]
      exact zero_le_one
  · let z₀ : ℍ := ⟨Complex.I, by simp⟩
    have hz₀_re : z₀.re = 0 := rfl
    have hz₀_im : z₀.im = 1 := rfl
    have hlhs : thetaMod f z₀ 0 (0, 0) = 1 := by
      rw [thetaMod_def, hz₀_re, hz₀_im]
      simp only [Nat.cast_one, Real.one_rpow, one_mul, Real.sqrt_one, one_smul, sub_zero,
        phiTransform_zero, inner_zero_right, mul_zero, add_zero, eChar_zero, mul_one]
      rw [tsum_eq_single (0 : Fin 1 → ℤ)]
      · simp [f]
      · intro n hn
        have hne : intVec n ≠ 0 := by
          intro h0
          apply hn
          ext i
          have hi : (intVec n) i = 0 := by rw [h0]; rfl
          rw [intVec_apply, Int.cast_eq_zero] at hi
          exact hi
        simp [f, hne]
    have hang : (affineAct (rho1 1) (z₀, 0, (0, 0))).2.1 = Real.pi / 2 := by
      rw [affineAct_angle, rho1_mat, zero_add]
      have hden : UpperHalfPlane.denom (sl2IntToReal ModularGroup.S) z₀ = Complex.I := by
        change ((sl2IntToReal ModularGroup.S 1 0 : ℝ) : ℂ) * (z₀ : ℂ) +
          ((sl2IntToReal ModularGroup.S 1 1 : ℝ) : ℂ) = Complex.I
        simp [sl2IntToReal_apply, ModularGroup.coe_S, z₀]
      rw [hden, Complex.arg_I]
    have hsin_ang : Real.sin (affineAct (rho1 1) (z₀, 0, (0, 0))).2.1 ≠ 0 := by
      rw [hang, Real.sin_pi_div_two]; exact one_ne_zero
    have hrhs : thetaMod f (affineAct (rho1 1) (z₀, 0, (0, 0))).1
        (affineAct (rho1 1) (z₀, 0, (0, 0))).2.1
        (affineAct (rho1 1) (z₀, 0, (0, 0))).2.2 = 0 := by
      rw [thetaMod_def]
      have hterm : ∀ n : Fin 1 → ℤ,
          phiTransform (affineAct (rho1 1) (z₀, 0, (0, 0))).2.1 f
              (Real.sqrt (affineAct (rho1 1) (z₀, 0, (0, 0))).1.im •
                (intVec n - (affineAct (rho1 1) (z₀, 0, (0, 0))).2.2.2)) *
            eChar ((1 / 2) * ‖intVec n - (affineAct (rho1 1) (z₀, 0, (0, 0))).2.2.2‖ ^ 2 *
              (affineAct (rho1 1) (z₀, 0, (0, 0))).1.re +
              inner ℝ (intVec n) (affineAct (rho1 1) (z₀, 0, (0, 0))).2.2.1) = 0 :=
        fun n ↦ by rw [hphi_zero hsin_ang, zero_mul]
      simp only [hterm, tsum_zero, norm_zero, mul_zero]
    change thetaMod f z₀ 0 (0, 0) ≠ _
    rw [hlhs, hrhs]
    exact one_ne_zero

end Papers.arxiv_2306_11119
